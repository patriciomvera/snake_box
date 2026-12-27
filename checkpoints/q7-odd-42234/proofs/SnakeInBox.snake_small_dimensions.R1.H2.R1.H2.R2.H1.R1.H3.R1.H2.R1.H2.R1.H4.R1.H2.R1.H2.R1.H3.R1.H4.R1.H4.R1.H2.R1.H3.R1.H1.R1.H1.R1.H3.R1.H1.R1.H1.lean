import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1872228 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1053944579064430763) (lf 117661971955796) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013001) (lf 57731139051561)) (node (node (lf 1450129) (lf 524293) (lf 1450129) (lf 1450129)) (lf 99517816152213) (lf 14698602707) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 12080021521) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 119311307448473) (lf 136904835801273)) (node (node (lf 99517145063587) (lf 100067638165556) (lf 99517145063587) (lf 99517145063587)) (lf 15235326147) (lf 6778806339) (lf 3211529))) (node (node (node (lf 1122437) (lf 3506535) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 136353804124246) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 132506789388457)) (node (node (lf 29138736029715) (lf 15704563818) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091751) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 14832345243) (lf 786449) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 999920078253867210) (lf 16980476124)) (node (node (lf 56628540153895) (lf 12214337590) (lf 56628540153895) (lf 56628540153895)) (lf 117111478853827) (lf 57731139018789) (lf 3522841))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030849705) (lf 16912449632) (lf 132503030849705) (lf 132503030849705)) (lf 6375989319) (lf 131407546245323)) (node (node (lf 7822230218758660702340) (lf 12080701492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737953558553) (lf 12617996332616565440534) (lf 140203773452463)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 1135011022429913244) (lf 139103053717661) (lf 8523849841)) (node (node (lf 8486322024707295297670) (lf 117660227125306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630151028807) (lf 1892455) (lf 3424567))) (node (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 139653681234026) (lf 12550856883) (lf 12550856883)) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 7895918115861830975622) (lf 15301927012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 53332287348761) (lf 1085498367919390896)) (node (node (lf 15235063971) (lf 98967321215016) (lf 15235063971) (lf 15235063971)) (lf 140200551833759) (lf 140202699579599) (lf 8121098305)) (node (node (lf 8560118009301034123428) (lf 15435874368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933166964805) (lf 1071984270166769830) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 132506789404901)) (node (node (lf 82814444134824463330082835) (lf 14227767301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163571348) (lf 14698569875) (lf 9298240007368016167084)) (node (node (lf 120409073885339) (lf 12482723857) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 977398781112287384) (lf 136904768684216)) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 14161633475) (lf 6913024035) (lf 3244301))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 15302606948) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 136905372803273)) (node (node (lf 29139004497941) (lf 16644087928) (lf 29139004497941) (lf 29139004497941)) (lf 100617327796375) (lf 990910679573217476) (lf 132507192090831)) (node (node (lf 12684861589) (lf 15435874321) (lf 12684861589) (lf 12684861589)) (lf 35738221977629) (lf 999919527894007962) (lf 139104060407996)) (node (node (lf 100616656707747) (lf 14631223350) (lf 100616656707747) (lf 100616656707747)) (lf 125908377182403) (lf 13134550210374361710628) (lf 3408169))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1080961229026295952) (lf 131956697071716) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14027448519) (lf 131407411962059)) (node (node (lf 47830433718291) (lf 524295) (lf 47830433718291) (lf 47830433718291)) (lf 35737953542185) (lf 999917878962176198) (lf 9372022478413690945710)) (node (node (lf 12819095703) (lf 109961363914776) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 1135028616360984732) (lf 8523817057)) (node (node (lf 57727112241189) (lf 126456320278586) (lf 57727112241189) (lf 57727112241189)) (lf 127007083520195) (lf 13208337187768711561254) (lf 3359035))) (node (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (lf 941365585509941392) (lf 132507057873125)) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 66526963769429) (lf 1007699)) (node (node (lf 12013887651) (lf 109962437656616) (lf 12013887651) (lf 12013887651)) (lf 1144019321196232862) (lf 1144036915530088606) (lf 3187075)) (node (node (lf 8560118009301034107016) (lf 16912449600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135164195684672269221896) (lf 66527500755045) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 138552693194836) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 14161191059) (lf 1785861) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 51132995510293) (lf 9298240007367613317292)) (node (node (lf 837756402579759250) (lf 13422362641) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 122610379350219) (lf 8389615675)) (node (node (lf 8412490009117514285188) (lf 125356405981236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734143692867) (lf 15369789603) (lf 3211535))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 16644784248) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 9150666052579048063176)) (node (node (lf 117108257235091) (lf 17046741118) (lf 117108257235091) (lf 117108257235091)) (lf 855785096552431766) (lf 990910679573102740) (lf 132507192058031)) (node (node (lf 1302559) (lf 16107315312) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 53332555767837) (lf 140203773386943)) (node (node (lf 127005875314855) (lf 128655075131446) (lf 127005875314855) (lf 127005875314855)) (lf 125908377247941) (lf 130307497681093) (lf 3375413))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 3557187619) (lf 128658296356966) (lf 3557187619) (lf 3557187619)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 47832447049751) (lf 14227767303) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119913) (lf 999917328870719638) (lf 111225344864161882050265136)) (node (node (lf 53330676293663) (lf 10201333784) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705591) (lf 53332690001951) (lf 8523620417)) (node (node (lf 89464347826474012186542088) (lf 138550948364346) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023044291) (lf 131407277777095) (lf 3350935))) (node (node (node (lf 1695919) (lf 10201636888) (lf 1695919) (lf 1695919)) (lf 11363464596172608782356) (lf 5704933443) (lf 139104127639781)) (node (node (lf 84628054252200188107194376) (lf 16912449543) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 833265998702641304) (lf 66526963769417) (lf 679987)) (node (node (lf 29139809902627) (lf 11275075624) (lf 29139809902627) (lf 29139809902627)) (lf 35738356162593) (lf 6510338129) (lf 3326211)) (node (node (lf 102815948431523) (lf 14631370824) (lf 102815948431523) (lf 102815948431523)) (lf 119310502125765) (lf 62129454243881) (lf 3490133)))) (node (node (node (node (lf 73733) (lf 3359079) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 125358687682646) (lf 1433647) (lf 1433647)) (lf 129207314768067) (lf 136904835915945)) (node (node (lf 12013756563) (lf 15301640197) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 12544200349672429617172) (lf 62129856897103)) (node (node (lf 6241361941) (lf 14362001425) (lf 6241361941) (lf 6241361941)) (lf 855786745484361882) (lf 121510733373595) (lf 2072701)) (node (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 15772442819) (lf 3408153))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 15435874400) (lf 35737416605737) (lf 35737416605737)) (lf 15906480325) (lf 9150666052579047833768)) (node (node (lf 117110136316053) (lf 10200743943) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813353) (lf 12617996333166656897094) (lf 131407411994831)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 121510733455517) (lf 140203706269886)) (node (node (lf 127005875364007) (lf 139650191573046) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 1062977070778040484) (lf 3506485))) (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (node (lf 12282405043) (lf 139653412798566) (lf 12282405043) (lf 12282405043)) (lf 16040845519) (lf 62129722712165)) (node (node (lf 118209782161559) (lf 1785991) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023577) (lf 66526426882133) (lf 132507057856721)) (node (node (lf 2886000675) (lf 131951596797976) (lf 2886000675) (lf 2886000675)) (lf 140200551866551) (lf 140202699612375) (lf 8389533793)) (node (node (lf 128105521160359) (lf 14362001472) (lf 128105521160359) (lf 128105521160359)) (lf 8486466154191170060422) (lf 131407143297191) (lf 3375433))) (node (node (node (lf 401425) (lf 12080685108) (lf 401425) (lf 401425)) (lf 103916265447603) (lf 14430150867) (lf 139104396091621)) (node (node (lf 119309428007061) (lf 10200743953) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 136903762043093) (lf 1728691)) (node (node (lf 55528357437477) (lf 131952670539816) (lf 55528357437477) (lf 55528357437477)) (lf 5570601027) (lf 106389051217826615441096736) (lf 3482023)) (node (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013061) (lf 62129454227529) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 14631469140) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769540) (lf 66528037642313)) (node (node (lf 1712273) (lf 1089600) (lf 1712273) (lf 1712273)) (lf 103916265447573) (lf 14430134467) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 12080783412) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 136903762026649) (lf 16712007896)) (node (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 13624729795) (lf 6778806307) (lf 3227913))) (node (node (node (lf 1220741) (lf 3539303) (lf 1220741) (lf 1220741)) (node (lf 11879702699) (lf 138552827412566) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 136904835899593)) (node (node (lf 46730922074131) (lf 16107044869) (lf 46730922074131) (lf 46730922074131)) (lf 105015777091735) (lf 121510599237781) (lf 110621361578709332567638062)) (node (node (lf 10805813397) (lf 1187936) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 999920078253867162) (lf 16980476092)) (node (node (lf 56628540137507) (lf 109963377180726) (lf 56628540137507) (lf 56628540137507)) (lf 125907571876035) (lf 59930162274341) (lf 3195163))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030833321) (lf 17046683744) (lf 132503030833321) (lf 132503030833321)) (lf 7449731143) (lf 131407546245291)) (node (node (lf 7822230220957683957892) (lf 12214919222) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023607) (lf 122610110882003) (lf 8855513644349823500462)) (node (node (lf 10671579287) (lf 100065759117336) (lf 10671579287) (lf 10671579287)) (lf 1135011022429847708) (lf 1135028616763703500) (lf 8523849825)) (node (node (lf 1384489) (lf 14631256122) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 13208364209916567371846) (lf 3473719))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 136355548954736) (lf 12282388643) (lf 12282388643)) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 7896026202252887867526) (lf 15435874311) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107875993) (lf 66526426882121) (lf 1085498367650955440)) (node (node (lf 11476983971) (lf 100066832859176) (lf 11476983971) (lf 11476983971)) (lf 860289795624386718) (lf 140202699579551) (lf 8120967233)) (node (node (lf 8560081976655523119240) (lf 15704342592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 40136939708425) (lf 1071983720075411622) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 15906218155) (lf 128657088397396) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443753096) (lf 136904835916005)) (node (node (lf 10134659219) (lf 14228168788) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 8043744303020015894674) (lf 8855504637150434525356)) (node (node (lf 120407194820755) (lf 12483436602) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276699) (lf 1117012018962530456) (lf 136904768684216)) (node (node (lf 125906229469349) (lf 117659824472116) (lf 125906229469349) (lf 125906229469349)) (lf 15235375299) (lf 15504023779) (lf 3260685))) (node (node (node (lf 73735) (lf 3457387) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 15436824678) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 46731190542357) (lf 16912449541) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552530086) (lf 990910679573217428) (lf 132507192090799)) (node (node (lf 14832345237) (lf 15436226662) (lf 14832345237) (lf 14832345237)) (lf 68723839311925) (lf 1810525) (lf 2089087)) (node (node (lf 127004935774371) (lf 12214599734) (lf 127004935774371) (lf 127004935774371)) (lf 117111747322053) (lf 13134568224772871192612) (lf 3457321))) (node (node (node (lf 1286289) (lf 3473785) (lf 1286289) (lf 1286289)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (lf 14966989007) (lf 129207851638955)) (node (node (lf 47830836387863) (lf 1105984) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542169) (lf 999917878962176150) (lf 1974385)) (node (node (lf 14966579351) (lf 116558433779736) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 1826911) (lf 8523817025)) (node (node (lf 26940786647049) (lf 128655343566906) (lf 26940786647049) (lf 26940786647049)) (lf 127007486189767) (lf 13208364209916567142438) (lf 3440955))) (node (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (node (lf 6863008549520194945170) (lf 139654620758136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1080978823360118928) (lf 139104396091627)) (node (node (lf 84628054252200188107210772) (lf 16107233392) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614280873) (lf 53332287332377) (lf 1007667)) (node (node (lf 15235113123) (lf 116559507521576) (lf 15235113123) (lf 15235113123)) (lf 1144019320927797406) (lf 1144036915530023070) (lf 3195139)) (node (node (lf 58827831877675) (lf 17046683712) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527523827993837576) (lf 57731273498697) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 10403111059) (lf 1785989) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947558) (lf 12544200349672429731908) (lf 1957999)) (node (node (lf 981871590655615122) (lf 13422960712) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221082) (lf 122610379350171) (lf 8523833451)) (node (node (lf 8412526037914533249156) (lf 126455917625396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55530236715075) (lf 15772475619) (lf 3260687))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 16913219708) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 9150666052579048063144)) (node (node (lf 117108525670547) (lf 1187847) (lf 117108525670547) (lf 117108525670547)) (lf 855784546461073558) (lf 1761367) (lf 140203907735759)) (node (node (lf 6375612447) (lf 16643981329) (lf 6375612447) (lf 6375612447)) (lf 139100906021045) (lf 12839492374438441746460) (lf 17114710238)) (node (node (lf 100617059360931) (lf 131953610063926) (lf 100617059360931) (lf 100617059360931)) (lf 7822338331541218279556) (lf 130307766132933) (lf 3391797))) (node (node (node (lf 1417349) (lf 3375485) (lf 1417349) (lf 1417349)) (node (lf 3557187603) (lf 131956831289446) (lf 3557187603) (lf 3557187603)) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 100615582834835) (lf 14228185172) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119897) (lf 1777753) (lf 132507192107241)) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (lf 96114251527134608856825886) (lf 69825364418591) (lf 8389599345)) (node (node (lf 89464347826477860678582280) (lf 139650460008506) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023109831) (lf 131407277777063) (lf 3408193))) (node (node (node (lf 927837191354318982) (lf 11274616837) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363446580124630417428) (lf 5704933395) (lf 130307900350637)) (node (node (lf 101715094462613) (lf 16912539772) (lf 101715094462613) (lf 101715094462613)) (lf 1116994424628740264) (lf 53332287234073) (lf 1666398938913718322)) (node (node (lf 55528088969251) (lf 125355600674856) (lf 55528088969251) (lf 55528088969251)) (lf 4362477601) (lf 53332689952801) (lf 3350935)) (node (node (lf 129204227498147) (lf 13422559304) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147973) (lf 66527500755017) (lf 3539285)))) (node (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 128108608430249)) (node (node (lf 14161240211) (lf 15301910628) (lf 14161240211) (lf 14161240211)) (lf 105015777091763) (lf 121510599237843) (lf 62129856897071)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 122610245066955) (lf 8389501021)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 15772442787) (lf 3424537))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 15704342624) (lf 62126769446953) (lf 62126769446953)) (lf 15906611405) (lf 1925227)) (node (node (lf 117110136348821) (lf 10201653272) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 12617996333166656897046) (lf 140203773485263)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 139103053766861) (lf 140203706269886)) (node (node (lf 6715398561535624495238) (lf 12482773050) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412670172896167501956) (lf 1044961022799544484) (lf 3522869))) (node (node (node (lf 1679533) (lf 3506557) (lf 1679533) (lf 1679533)) (node (lf 12550840499) (lf 131957099724906) (lf 12550840499) (lf 12550840499)) (lf 8781650092566125297862) (lf 68727060930667)) (node (node (lf 100615985488019) (lf 786439) (lf 100615985488019) (lf 100615985488019)) (lf 66524279021593) (lf 48934106603545) (lf 1085498367919587536)) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 122610245099679) (lf 8389533761)) (node (node (lf 101716705222821) (lf 1785920) (lf 101716705222821) (lf 101716705222821)) (lf 8486466157489704943750) (lf 1071984270166999238) (lf 3408201))) (node (node (node (lf 663569) (lf 12214255621) (lf 663569) (lf 663569)) (lf 101716973740197) (lf 14698586323) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 10201735192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124558541550665770) (lf 136903762043081) (lf 15168323762)) (node (node (lf 55528894308389) (lf 136350717116456) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 1859683) (lf 3514795)) (node (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035269) (lf 62129454227497) (lf 3473751))))) (node (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 11879686315) (lf 14227865684) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 1204243) (lf 13422362629) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 14430134419) (lf 139104127590573)) (node (node (lf 32437539397651) (lf 12214255633) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648939) (lf 136903761928345) (lf 16712007864)) (node (node (lf 99517413499043) (lf 12080119860) (lf 99517413499043) (lf 99517413499043)) (lf 14161600707) (lf 7181492323) (lf 3178765))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 46731190509587) (lf 16107217008) (lf 46731190509587) (lf 46731190509587)) (lf 101717107859607) (lf 119311307415701) (lf 132507192090855)) (node (node (lf 12684894365) (lf 15301640209) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 999920078253801626) (lf 16980345020)) (node (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (lf 117111747289283) (lf 13134568226422340206660) (lf 3211559))) (node (node (node (lf 7379382255801213173892) (lf 3375481) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 797232803100295312) (lf 126459138850916) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449862223) (lf 130307900334283)) (node (node (lf 7822230220957885309060) (lf 12482723847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339772715033) (lf 122610110881991) (lf 9372026984762365821102)) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (lf 1135011022027194524) (lf 995415378645057692) (lf 8523849793)) (node (node (lf 26940786663461) (lf 12483035194) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883331) (lf 13208364209916567371814) (lf 3506487))) (node (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 138554572243056) (lf 12282388627) (lf 12282388627)) (lf 101553901283135817486237712) (lf 62129722662957)) (node (node (lf 7896026205551489900678) (lf 15436144742) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297257) (lf 48934106505241) (lf 1085497268139327664)) (node (node (lf 12013854883) (lf 102265856147496) (lf 12013854883) (lf 12013854883)) (lf 1144019321196298414) (lf 1144036915530088654) (lf 7584096321)) (node (node (lf 8560118005452542083208) (lf 16107044928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57729259970569) (lf 1908841) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 128108608659657)) (node (node (lf 10403094675) (lf 14362001413) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 1744981) (lf 9298240007368015970476)) (node (node (lf 120409073901723) (lf 524305) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 1117012018828214424) (lf 8523849851)) (node (node (lf 125906229502117) (lf 14631206964) (lf 125906229502117) (lf 125906229502117)) (lf 8338874188302428700867) (lf 15772459235) (lf 3326221))) (node (node (node (lf 188423) (lf 3342701) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 15705260138) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 132506789159081)) (node (node (lf 46732801155093) (lf 16912523388) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552530070) (lf 972894631594852500) (lf 140203907735783)) (node (node (lf 14832607389) (lf 15704662122) (lf 14832607389) (lf 14832607389)) (lf 95509714830349899919622172) (lf 53332555767885) (lf 8523735135)) (node (node (lf 100617059377319) (lf 125356540198966) (lf 100617059377319) (lf 100617059377319)) (lf 125907840344261) (lf 13134568226422339960868) (lf 3522857))) (node (node (node (lf 1417361) (lf 3506553) (lf 1417361) (lf 1417361)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 47832447000599) (lf 13422362631) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023605) (lf 972895731106496662) (lf 7584211053)) (node (node (lf 14966841503) (lf 117657945423896) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 53332690001999) (lf 8523751521)) (node (node (lf 57727649128457) (lf 131953878499386) (lf 57727649128457) (lf 57727649128457)) (lf 127008023060679) (lf 131407277777123) (lf 3178813))) (node (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (lf 1728595) (lf 132507057873101)) (node (node (lf 84628054252196339615170568) (lf 16643981319) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280857) (lf 66526426865737) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 117659019165736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9371806279240076607646) (lf 1144036915261587614) (lf 3219847)) (node (node (lf 102816082665643) (lf 116561655005256) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527527676485877768) (lf 57731273498665) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3506533) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906349229) (lf 14631485526) (lf 15906349229) (lf 15906349229)) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 12013723795) (lf 786437) (lf 12013723795) (lf 12013723795)) (lf 11437260579666835947542) (lf 12544200349672429731860) (lf 62129856929895)) (node (node (lf 1286173) (lf 14227767313) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 121510733439179) (lf 8523833403)) (node (node (lf 8412526040113556504708) (lf 128654940913716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412128323) (lf 15504007363) (lf 3522835))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 17047437438) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 8855486620552901755048)) (node (node (lf 117110136283283) (lf 1105937) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 52232641470535) (lf 140203907735727)) (node (node (lf 2080595991) (lf 16644186232) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 121510733455565) (lf 17114710206)) (node (node (lf 127005338427555) (lf 136351656640566) (lf 127005338427555) (lf 127005338427555)) (lf 8412634141899923931268) (lf 128108474179749) (lf 3424565))) (node (node (node (lf 1679493) (lf 3416479) (lf 1679493) (lf 1679493)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 100615985504407) (lf 14362001415) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 53332287348821) (lf 132507192107217)) (node (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309487) (lf 12913288357932668928030) (lf 8389599329)) (node (node (lf 89464347826477860678565896) (lf 13422362688) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7896134315035445444742) (lf 128108608413863) (lf 3440961))) (node (node (node (lf 1187857) (lf 11275378728) (lf 1187857) (lf 1187857)) (lf 11363464594523139899412) (lf 5839151171) (lf 139104127639757)) (node (node (lf 119307280507029) (lf 17046683655) (lf 119307280507029) (lf 119307280507029)) (lf 1116994424628641944) (lf 66526963769369) (lf 1859795)) (node (node (lf 55528894275619) (lf 126455112319016) (lf 55528894275619) (lf 55528894275619)) (lf 96716463925156082222497824) (lf 6510321745) (lf 3416479)) (node (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013063) (lf 57731273269289) (lf 3359063)))) (node (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 3154468903) (lf 128657222615126) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 136905372803301)) (node (node (lf 7748434236364146507923) (lf 15435874309) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 119311307530437) (lf 69826438324327)) (node (node (lf 10537361557) (lf 1785873) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 122610245066907) (lf 14020088513050138345532)) (node (node (lf 30239724216359) (lf 139650057355316) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 8634112179769926238370) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3473779) (lf 40134926082057) (lf 40134926082057)) (node (lf 91882494582086001678942224) (lf 16107044960) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1695823) (lf 67627415085163)) (node (node (lf 6641530511650192507012) (lf 11275395112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136309) (lf 12617969311018801217558) (lf 140203773485231)) (node (node (lf 10805829783) (lf 17046839422) (lf 10805829783) (lf 10805829783)) (lf 851282596235411612) (lf 139103053766813) (lf 140203706269886)) (node (node (lf 8486285992611741450374) (lf 109963645616186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 1062975421309026468) (lf 3359031))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12148170915) (lf 136355146301546) (lf 12148170915) (lf 12148170915)) (lf 1712209) (lf 68726792478821)) (node (node (lf 118209782145171) (lf 1106016) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974313) (lf 53332287348809) (lf 1085498367919587504)) (node (node (lf 11476967587) (lf 138548666662936) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 140202699612367) (lf 8389402689)) (node (node (lf 101716705222793) (lf 786496) (lf 101716705222793) (lf 101716705222793)) (lf 1646665) (lf 1071984270166999206) (lf 3424585))) (node (node (node (lf 1187977) (lf 12214902838) (lf 1187977) (lf 1187977)) (lf 103915996995749) (lf 14295916739) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 11274616849) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550665754) (lf 136903762043033) (lf 2039929)) (node (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 6913040483) (lf 3547567)) (node (node (lf 837765199746654370) (lf 138551887888456) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906181) (lf 66527500738633) (lf 3490135))))) (node (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 125358553464916) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 1812127763) (lf 13422862408) (lf 1812127763) (lf 1812127763)) (lf 846777897163571364) (lf 14698569923) (lf 9298240007368016167116)) (node (node (lf 1270031589472165906) (lf 12215001142) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103916399648923) (lf 1117012018962530504) (lf 16711876792)) (node (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (lf 15235342531) (lf 6913024067) (lf 3195149))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 12819243183) (lf 1785952) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 46732801122323) (lf 16643981317) (lf 46732801122323) (lf 46732801122323)) (lf 105015642841239) (lf 121510330671253) (lf 140203907735787)) (node (node (lf 14832378013) (lf 15302008932) (lf 14832378013) (lf 14832378013)) (lf 35738221977645) (lf 990912328639266970) (lf 139104060407996)) (node (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840311491) (lf 13134568226422340206628) (lf 3375401))) (node (node (node (lf 7379454313395251101828) (lf 3408249) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1080961229026328720) (lf 128658162139236) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14027448523) (lf 130307900137643)) (node (node (lf 1237015) (lf 12483354682) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 122610110881943) (lf 9372026984762097385646)) (node (node (lf 14966579355) (lf 10201071640) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 1135028616763703452) (lf 8523817073)) (node (node (lf 22542605918217) (lf 125356808634426) (lf 22542605918217) (lf 22542605918217)) (lf 56630687948871) (lf 108202919607636519910162470) (lf 3522871))) (node (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (lf 132505178595529) (lf 110016824881924623630434348)) (node (node (lf 7896026205551422750854) (lf 15704580202) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297241) (lf 53332287332425) (lf 1007715)) (node (node (lf 15235080355) (lf 11274813480) (lf 15235080355) (lf 15235080355)) (lf 1144019321196298398) (lf 1004422578034032798) (lf 3162371)) (node (node (lf 8560118009301034123400) (lf 16643981376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527527676485877828) (lf 62129454243941) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 15906250925) (lf 136353669906516) (lf 15906250925) (lf 15906250925)) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 12013707411) (lf 14362386518) (lf 12013707411) (lf 12013707411)) (lf 846777897163456660) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 120409073868947) (lf 1187904) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 122610379350227) (lf 8389615723)) (node (node (lf 6641602578041397330052) (lf 12080382004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 15369789635) (lf 3162383))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 16107913328) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 136904835670185)) (node (node (lf 46732801187861) (lf 17046683653) (lf 46732801187861) (lf 46732801187861)) (lf 828762948696850582) (lf 990909030104334484) (lf 132507192058063)) (node (node (lf 8117414157133615939732) (lf 16107044881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 68725987057749) (lf 14093884496544365527102)) (node (node (lf 127005338443943) (lf 126456051843126) (lf 127005338443943) (lf 127005338443943)) (lf 125908377215173) (lf 128108474425541) (lf 3211569))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 47832446984211) (lf 13422878792) (lf 47832446984211) (lf 47832446984211)) (lf 31339638497305) (lf 999917878962077846) (lf 62129856946225)) (node (node (lf 8191210140627843104918) (lf 14630977560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 69825498701911) (lf 8523751489)) (node (node (lf 89464347826477860678582308) (lf 136351925076026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007486173379) (lf 128108608643271) (lf 3277119))) (node (node (node (lf 1695903) (lf 10200743941) (lf 1695903) (lf 1695903)) (lf 11363464596172608782372) (lf 5839167571) (lf 132507057873069)) (node (node (lf 84628054252200188107210760) (lf 16644104312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614182553) (lf 48933972287513) (lf 811059)) (node (node (lf 1351717) (lf 14631108648) (lf 1351717) (lf 1351717)) (lf 35738356260913) (lf 6510338141) (lf 3227907)) (node (node (lf 129204361732267) (lf 117661166649416) (lf 129204361732267) (lf 129204361732267)) (lf 99135754527527676485861384) (lf 62129454243913) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 14362083414) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314800843) (lf 136904835915977)) (node (node (lf 14161207443) (lf 1089632) (lf 14161207443) (lf 14161207443)) (lf 11437233557518980268054) (lf 12544182333624451366932) (lf 69826572574823)) (node (node (lf 4093878293) (lf 14228267092) (lf 4093878293) (lf 4093878293)) (lf 846779546229620890) (lf 121510733439131) (lf 8255266875)) (node (node (lf 8412526040113757855876) (lf 131953475846196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042021443) (lf 15504007331) (lf 3375385))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 15301640288) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 9150634525732254580904)) (node (node (lf 99516339658901) (lf 1187975) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558581) (lf 47834326425623) (lf 140203773485287)) (node (node (lf 4228112407) (lf 16912449553) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 139103053766869) (lf 17114579134)) (node (node (lf 127005875298467) (lf 138550679928886) (lf 127005875298467) (lf 127005875298467)) (lf 8412670170696942895236) (lf 1062977070778040516) (lf 3473717))) (node (node (node (lf 1417373) (lf 3441021) (lf 1417373) (lf 1417373)) (node (lf 3691405331) (lf 138553901154406) (lf 3691405331) (lf 3691405331)) (lf 16040714439) (lf 1941613)) (node (node (lf 118208171548823) (lf 14362402902) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023593) (lf 48934106603593) (lf 132507192107185)) (node (node (lf 88521290514576) (lf 128653061865496) (lf 88521290514576) (lf 88521290514576)) (lf 105015911309471) (lf 122610245099727) (lf 8389599297)) (node (node (lf 101716168335525) (lf 14227767360) (lf 101716168335525) (lf 101716168335525)) (lf 8486430125394151096454) (lf 131407143526599) (lf 3547567))) (node (node (node (lf 139273) (lf 12080021509) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 5839151123) (lf 139104127639725)) (node (node (lf 119309428007063) (lf 17046757502) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424494424216) (lf 119311441764553) (lf 1859763)) (node (node (lf 29140078370853) (lf 128654135607336) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 53332555735073) (lf 3449251)) (node (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906183) (lf 66528037642341) (lf 3408215)))) (node (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 131955757547606) (lf 4228243495) (lf 4228243495)) (lf 1053962173398221003) (lf 132506789388489)) (node (node (lf 1220629) (lf 15436128358) (lf 1220629) (lf 1220629)) (lf 101717107957911) (lf 119311307530389) (lf 61030076833839)) (node (node (lf 12684861595) (lf 1786001) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 122610245001371) (lf 139104127525053)) (node (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 1876069) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 132503030849709) (lf 16643981408) (lf 132503030849709) (lf 132503030849709)) (lf 6375989323) (lf 109412288176133265261609034)) (node (node (lf 7822122132367603810436) (lf 12080021511) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558569) (lf 12617996333166656798742) (lf 140203773452495)) (node (node (lf 12819112095) (lf 92369177608216) (lf 12819112095) (lf 12819112095)) (lf 1135011022429913260) (lf 139103053717709) (lf 8523849849)) (node (node (lf 8486322024707362447494) (lf 116560715481146) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 47834058006599) (lf 1062977070777794724) (lf 3408183))) (node (node (node (lf 9961593105864873607174) (lf 3408255) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12148170899) (lf 138554169589866) (lf 12148170899) (lf 12148170899)) (lf 53331750412361) (lf 59930565189709)) (node (node (lf 6715326495144419672198) (lf 15301640199) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 66526963769431) (lf 8892402629997261095088)) (node (node (lf 12013838499) (lf 139648178307096) (lf 12013838499) (lf 12013838499)) (lf 140200551833775) (lf 140202699612319) (lf 8121098337)) (node (node (lf 6789194545579406164104) (lf 15301640256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453701) (lf 1044962122311188646) (lf 3457353))) (node (node (node (lf 1319057) (lf 12483338298) (lf 1319057) (lf 1319057)) (lf 103915996995733) (lf 14295916691) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 11275477032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559987) (lf 136903762026697) (lf 1693419987324829752)) (node (node (lf 95119098552483) (lf 139649252048936) (lf 95119098552483) (lf 95119098552483)) (lf 14161584323) (lf 7181475939) (lf 3383707)) (node (node (lf 1053937981860438178) (lf 139651399532616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595131529) (lf 66527500738601) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p1872228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c51d870f14820ddc3928ab50a320ddc3238a3b0e26290c3878a41144e248c46e8897066e0cd402e87390a4a104428b873c8e73191c51d8ab50a321c4c52183030e712b060fb8318956b191c51d87131486248c513851911ba2aa4555c35b0e692a6e34a8a388a330ddc3238a3b0e1e29045138923112e1c9419b833500ba1c8421785190df20c1c29345198c8e28ec3898a4311ba248c513851915521b0451c86b5147a1c3c52083770e6208bc3928337112e0cd402e87210d0628dc2f384390cae0ccc4c789dd0636156450b82330abe152c3498319021e147455a8a3f159a26ac15b8ad112e22b043bf87f515362b2c5554ac18dd61b9c3d8880d04e2169404f84af140a12445604ad1856e179c373823b034205ec2e281cf159f206442e87a6959b0acc15582e701c12b2e374862f0e061c14269850505ca12ec4a880cd13552ad63238a3b0e26290c28c8a2711ba248c55486b515132a2451e451986ee191c51d871314861c3c5208a271246237428c851708a6149418187248ec310bc39045198c8e28ec389873714850dde3238a3b0e26290c3878a41144e248c46e88970a7614f402e833506ee145c39b8aa90a2607b60f683148a2f0d741ad807286ef0ddc13488dd112e099c00a86f90c8e28ec51387131486157420a852906161cda1bbc64714761c3c5208a270a76248c44b853d00ba0cd41bb8a9106210dde28c864714761c3c5208a270a76248c44b853d00ba0cd43898a4311ba0d741ac835b13ba01cc4d58aa9156a0c5c28b810f068e1c4c52188dd112e0ddc00a876114722b2635f87328ec32b1c51b8713148629f451e85e70ec12b1e2c886fa8ec31c4c5218a7d147a19643b04a7d8d661cca3b0c43d0e1e2904513853b1246225c29e805d0a6e2814295871314861bac37387330d26115c3598a3d0e461d84109839714fa1694406877f0f7a206414a85c3018e0f142688a1686ef10f41a3870f1482289c29d8923112e14f402e8537140a14ac3898a4306ee1ccc34986bf08ae1acc51c876114792b164078abf90aa211a3b0c7230cae1a141098a370bce29f455f8761147d29f615a82b714f92afe375892111b6225455f81a112e22b043bf87bd052a031c2688a17158703440678ab695831ba437387e9101a16941ce89f30c5e1c0c38284d30a0a0bac24a8951015a263a55fc6eb0dce2af614985c515771f0c55cc835103d2ade0d181a50f231e440004ab583e20c3454a85288a33191c51d870f1482289c29d8923112e14f402e83350a320c5c548c20b0e451e1e22987328c8f2ad45208a910f0e191c0fa8923112e2adc19b805d085a1c8255bcab514822a443c386470e4e2a443c38ab5156e290255ac787152207e40fd81f51246237444b870d1486289c20c841708262a5400a807300ba2ad4087826906ba04b41894ab783ea248c44b842d00ba14f45134ab58f0e2a440fc81fb1246237444b870d1486289c20c8aa9002a2ace08785228f0f2a440fd88dd112e1e1c54a8a2695631de44094aaf819a0a52556c1a105252a8625d8495152f2a843fa4787952207e40fa892311ba225c54b878714861c345208a27021a043c0848073151619d402e864d0a7611642904787952e2a440fc81f51246237444b8a27021a043c0848aa90f0e2a2c02e852108761932555c3c313e52a5e54b8529144d2a5e54881f903f607d4513892311ba225c2938aa914861c345208a970a7a0172554c55f0aba01ca553c7750f6609c2552c5930df52a8e2498aa18efe1fa254dc6e90dce1fd440c84b90b86134c2f28702950b00040be8a84952f14ec2938a958912121c00a4a919246225c5488a950dea1bdc18b8a971536290c3868a41144e0cdc19a8527153f14ec02e4a9b952e2a4454a86f706321bd449188dd06ba0d6c0398a270aba14a254bca91152a1bdc18b83191246237454b8a4306ba0d6c0398417144d2a5646e8923152a290c54f87870caa2a4444b8a9b144e105c039835b15320c6254fca9514862a4446e889706ba0c6437c826704d2005454d8a270abe14a254ec3370ce92a56548892311ba225c3868a41144e2a5420c8a97062e2a66133826900292a5e3868a41066e2a5a54ac6530cea0cdc29e83170df2149a548c92311ba225c548811f144e04340878a8b15261e1c521870d152e290433a8a949527193c32a8215085e0172548ca93112e23745458a9904ce0054513892311ba225c0868109151a106433a865514821c345484a99912e237454589230622051454c864f0caa10bc54d8015144e042420b805d00e6084c118816c953710645134a99828a248c46e8897046a01cc35d845314862a543868a41144e042433a4a979246225c3868a41144e0cd4209805c952b237444b86530b32166c00a8a93821e289a548ca430f0f1af435d80728edb01243b68786951f1a542e24a8d8b3210643294a8b8b32166c00a4a898ec22772543c001150b01243b3884f0f092a0e42e87bc8cef20642e146758cee19d402e4a81882e15742904a778dee29da53fc39d13e529f6143898e8f23017c3b588510f2129ee3c8805e8eef1ddc42b4a7987020df432644858906121400a4a778362177a53ac2cd134129ce15e89a1059a260215ec2bd05862612538ca7114e6280426f8a0494e713a426c8a1694e3283c51084d5147d29be088800300b9) (ReplayFast.packedGroup 6 0x2e4e3728930972302b41384b8f873a16945c6cb0f0925145637d8389169214543904b8b9606169a1a0c37d08560ee219fc34100ae0cfa5c4c47b0a452e1e39287230a822d0a5c2c09501bd079e0d881e6970710d421885b696931d8420d43d387a62d225c0c43707652dfe4f984fb142d2db621b83b88c0b2db430289690bf627d2302c6050bf225ca5bec6b10dc52dee01a803909a2235a5bcc04d009e020c34786e496ef27fc3008a4e96db2db45244b7592621d3449e4b738bca009401388870bea180444f889b16e3162c2dd4b6f859e00f40784b6d93f618044bc4b6b96ce27dc300897496cf17ac2f6896896c31204294852109a2024c29e8110953f14f454f4b5b88a6111c37144678d66119c3714abf957e1bfa5abc6130bb91f7e41a87de96931abc2ed487b84220172410c7f10b561dec40a479d85da1c1200fc8a7003e1e721f4c8210b85007e1f4886f10e62b742f2801f0032134c281850509fa22244428895111a21ec5984b378efe1fd425c4873856a1c123cec8a707d221bc3ce887716ae2234439801f00321c142f2870709a614145ad8885112a21ee3f587ef0eea1de43ed881316920fba439c01d00360b9c177887b110221cc12682730f661ee43ba877b0f521fc459b870316b7134c2818b5a96bf1a9c3994b5787d221bc27e870707d221bc27e879d10ee007400d82e705de21ec4408873049a09cc3d987750f521c0c59bc01d0032179459b4b498f9e2d225a8c85d10191fe642487f896732a5c25c48af90ba1fd23cecb3907d221bc17680c716a21c1444a87070a061414444888516621fac3f787750ef222bc3ce887a96a30fa443784d3167f0bb43834b37966e074259ec23b03a92ce644683e910de2cd617684fd0e0d227656d880c8f9f1794308861d113a2d7c44c47938f2620c43e74b338d020ce43914ae386760ce45714b2f8786170a57ac58d0df50fa61f48b3895c719fc02e4803909e200a3d5cae301e11e763d587df165d0fa61f480cd10f62cf40638af50f392b8640c885d0fb11e7659e80c707d2033443d888115c2007c00d801901e21e643ce87750ef21fac3d587df165e21dc5a88b33063622ac392852b09322d844444b3386562d42431c7a703a10fa64468b3d018e0fa44408add09f6221444a82b5003e006416082d510f621cc4318705113a17943158625114622642318b5f168e0fba56ec2b50e0d0fa64468b3d018e0fa456e48af8fb61ea400f801d0032179459f81d107de21cc2318b3487d3225427c888909f62214440801f003600640aa80f10ea21e643ce88af0eea1de43f587df093215d444883e9090215645b34add9102031c59e888d15ba222400f801b003222540aa80f10eca1e643ce88a30eea1de43f587df0e0612642f286290aea0fbc4424add8036006456e87790f3a2b840784add8e06179423c84cd077a007c00c87ab0fbe0fac4428b5716662b7443d4b6986f60f5a5b3c3bd09a12d9619987268f5b043c18c477d8efa1eb25b1c6690dbd2cf659e888096c314dc4484b399672229a5afc01f003a2bfa59ccb3911012d0e33f8b4295eb220415a801f00320b2c16a887710e62b940d88705113a1794317888516be0f0c410caf510411dde3bb87ec96bf17940cc81b10c5e189444e888511320f0c5aec57d0b912d6e5988888965f007c00e801915ca0b840cc87050bca2ccc0e88b2f11092d66130835906252d5e00f801d00321c1c38182e50bca18a430b862310e62204451889d113208ec2be81d50b522d143d44b5588ae1b8a5a9c3cd0bb52d4600e801b003203c413b8b4f96961e6258ac735162a1cda5a6c23100e51f361708706865b1f341964b33803a00642f2862f16652d2e42a87b2967f007c00c85e5167e0fbc5a4c46311452b7627d8adc968f1f6c5a2c855101d2d0e340805c8f3f202c3cf4b3d967a229c2698703112a13cc44286290eca228a5a0c6290e052b76381819915ba2d0259fc6110c562cfc44e4b41913a18bc59fc1a110e52cf627a8894967712042ac852296731d8c44a47a390a21e8a59bc5e5003a00640d081d5113a08ec30888a2966b18ac4514b3383a221ca598c01f00362cb2597c3eb10e60f0c0d8889c965b11bc24b4b2b84b20b841564b298ef21eaa593c6f30f62217441b4b258d0a0172591c6ad0e69218e17281b10c320abc43183d114ed2c8627c847909992c7e54187b0963b0bac3824b1b8eea206a58cc2e50e091eee3be87ba962f1ab43994b158ac61ad40394b138ef61fc2588c497161f204c41a87ee961b09cc585c7f11613202c3dc4b078fb62c1642a87ea96072ac43db4ac5958a1bfa580c55909a12bfe2be85a895fb1bfc3ef88351095218e431801715f7099413180148f931dfc3e44af9803a006c1394af7875e102a57ac3eb0fc31dec3f04af38ce21c8a578c4ff0e052bbe27d8702888b0f1c25c84450b852bb625c872f0ff221244304aeb88f213dc2664ae98c262b9e35686e295cb096417082ae95c72204570c15511292b7e308870295bb0f3430b84fb0bbe1bd42664adb90ba206256cc43700b92b5e1ce85a895ab15f42d34761885a1d82569c47909f2132a33ec5bb0b7210e433e805c959b16ec2dc84390765191e22b8646959706ac30c85de956b1a9432a48258afe197431f473990ba2092323c23500e514662cb801486ef)) (q (ReplayFast.packedGroup 6 0x245c489846f073a180424b87e90fde1dfc3bc883710262f3c2d289070cae1964572893103321b8438286930ba622ca0e5c90f11fe242c0e2809f0392246c0b784d305aa2f8c3b980c7019a0a1c483831b055a0d1c43482d501e2072c1ba41c989a613ec27e8923122623ec0aa803d05aa03c20e2c16f00fe01f4145828f0496096418d8907057e0d2414a8293018e071407d837510d223ea042c90f177224d403a87750fb61f4c3df879902de134c15a870117be240c17582e105da23fc48388fb010a242c1a48255052a0a4c0668199039207140e381a1123624ac27d8bd11246244c1f58155077a0dd407885df0636027c37b828c810b2ee449a80750eea1efc4878bdf12060bb447d82e1120e1c0415a879902de096c5f0891b019a2f8c04f808505192f8e269886901d502162cf808101092f8603a87750f7e2ee449a890f17be240c12d82ed11f60bac47f8701056a1f6c3cc816f0b3e134c04084fb17a2248c48981550c0200f41f780f108c6027c498828d06662de25efc701056a05bc040807d02f623fc17282ef03c6241c47d8199049a0a5c14980cd068e0d3c48d893d17561cda5eecbd312612f6612a829497a71d644914bc1810201f40ef81e903321794315861912622a3c4954bb78eca248a5c9c69d0b8922ce2e2892a90d3055449147858cba1c723b9c24b04b2241c3b8c0cd0ed30d2414a47678cae1c8232fc527123d10fe5db893486f306842e4407580ea2eea055c25d04be0052054c57f0cbe0e7c2d24075815223fc0bd890302e605e441c880f0fd605bc496857f09a601d40558379123613ec27e84f9122623ec48b86010b4a195c32e865f12721c842958499092611c4051437989a624b41bc891709fe244c300843e8b471844382449f8f7a21743cb443f925a15fc2d2839b8cae197449c8bc10e410de62bf846f179a125c04f828a815724b42bf870105c2241c48782570b4a180448984ff09f6245c48d846f0155095e04180810cae19645c940ab925a15fc2cf84d30102125c5e6809f051a2f3c4858085866624e45bc875b126101d605488ff02f6240c0b9817910721fac0b7892d0afe134c459886900ea012c4368bd112360de448984ff0a0a245c49188fb073e0e5c23780a3092a14bc298893900921e143b487670002021405f8bcd05160a341708333120e242c12b87170de5028e459886900ea028c0558a8686f32f4448d85a3071e02a447f817b120605cc41c882702de24b42bf84d3116621a40418081073a0e6c1c989170a06248c47d803d17a624c41bc82b50e020b843718907121e1a4c066815501de1e5c3bf87bd0fea127c37586f104ae18fc25d8001087e1dcc3b8449f852e0a540d0834f12562b9c49e43799246167c0328061009e0134025849f08da0de448f868f0a6e1c94257833304fe02d40888527083a0e2c37d449f8b3e140c496857f00c6018445b804f009a2f645e6868f05160a1c24f80b50666038448587170de6095448382af0e0a1bec308816782ce06f25edc61115cd0de648f8bd506f12f66491892d179a0a2c251872117af24e45eac75d121d2f4e1ce89170b3e013c02686cb17931a2c5e44bcf8e2e09543794bcd8496096c379871712152f26491891f0b431d641bcc9390a6e1c820a9c765121d02a641c816f125a15fc2cf84d3116621a4040807d00ea013c02685a11256054c49a861903c607a40cc81b1056a0bac1778907121e240c47d817502fa09345e489310d1619645e6838f17a2246c0668bcf052e0de423784770f7a245c000877f09fe1d9c3cb89130ed202a41cd8ba897a313ec27c8913073a245a5e7c8fb09a6020c03e84b3019a0a5c37987c50e1e1dec49c891f0ffa1c8425e8537077a101c2844bcd901e1fac26985a50bf2244c27f84fb122e2cb448d4bc995ce24f43a8892290a32f3449847e58106020432b86e482a716845e4892a8153054c05480ea8ed721443b54773881e1dcc3f24bc9979224c430a8bcd95ce2f2e49e874912452ec606682968b43203c0b7892d0afe167c0328063009e01342e085a112621a2c36186590bce16945d8893517931d7c4914bb1871e24c403280611762244c1ce891709f2248c3ac8b7512721ccc3908bc78a6e159a5e2cae107cd19de42e86769763020c040807d00ca018c45b84fb0c5e078c0f4840705ca2ec22e3c24d052916863f58083010216842e386570dca18ac5dd4bc3922e2f0629b891e977f092c126824f120e242c1ac82b3098e1cda2d0c16f09a6020403e85e50bd217ac2d081e9126a244c17584ff09f614144818917123623ec596c0ad1659171e407892d0afe171c2d24bbd859a243a5d9c2d9121d171e496857f02de0e3c5d98913073a245c2e38bbb926a2ee64918bb78ec6243a5dac155121d2ade0508ab68b8f020c040807d09f2140c315891b11f61b8c0f181e907861a4c0cc82b505ca0bac2e389071206207c12680cd0ef21f0c14b4bb38b82134c041808100fa019403188b70c5a1b8c0f1840703d21a4c0cc83bd056a171c40c877f108a1bfc49a82e509f62ec60e0801307b52ebe349873495cf020c0408ae6975b1d2c49e4bab8ab2247a5d4c78500912e9e3ac8930974b134c27d8505123623ec5d1c46f174302b424a4b9f8eaa248a5cec61b05b623fa5cdc5fd17330e742d24b97962216925cac3c30971) (ReplayFast.packedGroup 6 0x240c3998bcd0516143c0c881610df50a0e03a892d0afe167c269804f009a0a0c27f891712461ecc5de862912621a2c32c85a710261de43f78776977b128c3d9828309fe245c237892300ea24b42bf859f09a6020c040807d009e013412b85a7101a204c3bf877910321fbc43484970a5614bc1c78939080e0ef4390868b15ce1b8c49586930b851ece141850511f601d42f284a30f66152c5e08ae70e0a1cdc49582b5068e17b447f82e505d6241c48180cd17792f062f284a305061ecc2a5850511f601d449885fb0bce23fc49581e7120e03343828737056a0bac1a38903177b09341398b1f0529079e040807d05ca079a3d9c5e509460a0c27f891708de141447d807509a61ecc4988ae70e0a24ac15a85ed11fe0b94175890712060334126827309761f9645787b08f67134c14184ff122e141447d892300ea24b42bf859f009e013436585fb0bce1a2c47f892b0f661bac38787171272242c391872106660c6c295890310d22c2c13a47b388de1f943bf87e90eef21a4295852f0b431c8449c44a3927a0f963d989228737122408842839226248c14185e50bf21dda141c9130506247c236892d09a601d42518917060e0e6c49843078a0623ec48981c500ea167c269892d00c2013c026804b10da0f943478537095e1c941da837d0702004429386fb060e04421f2c57f0106020437286e10c56184434988ff125600f41e185c310321dfc3ec880d07d6169c1c7865d095e14dc49c439b923e24b426980750946245c491859f009e0134365868b0b410a0e49684d300ea128c48b859f009e01341f28283179224c2141c92300ea24b42bf8283073624f45da85a7101a1dfc40c865f0e092ed6496808301020194031865704ae184436486e08737248c141807509a624b4382861112562e7c3bf880d07362b525cfc3c3125a15fc3fa88190972170c2a588b38d261cca141c075125a15fc04180810e02095c37185a70d2620343bf88190f6624f4573828287cb24b426980750946245c491850311f615fc2f285f90bd61804498892b11fe2b9c49e87130a9e095c3f2877f0f2e20342d583e50e0a0ad4410cbb501e11f963fa883709761bcc06380cd0496241c0d882e5055d128e2bf87e4838b01d4496857f09a6027c0e288fb0946245c5dd84fd0a0a246c48987e588de0e7424b87ef0ef2204c2d587e515ad128e04f8821127215fc26985030172140425189351206244c2fe88b3108e1dd440787670b4d22ce5de86fe904315fc32e8821122e140c4284821904221465cf89349043134c42885051246246c489852f073a208443441c5838a03d2434c46f0929214649184d309f22f4448b85ab0a5e0b4a286c04f009a167c347892d0afe020c0408b790dc218443498283965e24aa0e2c59f01d207141418851009e0134025886d0e461c9434584a3018a02fc00780110122097c37d859d15ce184c2864851809e0134025886d0e461c9434584a3018a02fc00780110122097c37d8bdb0b390a0e141891e8f671d44487465f8bca1844459892a8bef06dc2ef4283925a15fc03a80e9038a0a0c04f84d300ca0184027804b10da1c9429584a3122e02fc0088091011a1074294856d179624d45e885ab05a72c3c24c4285883a14a2141c1c50cae24b432e872312710716074809f125a15fc26980830102012c43681c5126a17dc32b865d0cb224e449882d3050a0a0c32f890f05b22114423877f0eea20643f5874b127a1c84370852b09461a4c3568917017e24ac24a80910116170c23783bd12362c0448f42d38bee071449a831b013e01d4269890305a609dc3d98775108e1bfc49687e58cb224c42f287e48bef071449a831b013e01d4496857f09a621a448182d304ee1edc3bc88130b4e17942f485f710a224aa434c92d0afe0a14141865f0b4e203c3ba884705b3243c16c86fe8cbf020403e85e50bfe07a447f41c581d2027c03a892d0afe134c032804f009621b40e2891b09f22f4448b80c5017e09fc00780110122023420e88690b56204c3bc87ef093214ac32f48698b3e24b404180810cae196449886e50c2207220e2c0e90b3e24b40418081009621b407a81c50cae196449886e50e42184425180c5017e09fc0078011012207262ce86fa838b248c074831b01ea12cc04f8075125a15fc2cf84d3009e01340e285e50b4e2034409877f0ef21fd440c87b70392244c28484a310d224ac308868b0e4121a62f283c30b92170c0cc86930d3a1a5449e89310e6618ac2a588ff097212fc0d086f1018e241c13a8ae51205072638085e500c622dc025886d09fe18bc3148617018a02fc47f8931125609fc007808b0d2a17140de81a1055e241a0e2c04b10da071403a892d0afe07242d388130ef21edc434870491670f0c34e85c290d30c6c04f82b5050609dc48141c983921dde2f5893112562b9c0e5c90f0ea224f20e4c5e5009621b42fc81c5922613fc06282830e0903d649c808597aa248a03ac92d0afe05bc03a87750f321efc3e9881b177224d44878085178223fc0bd890301ea096c1458287013e0c6c19981c91272246c387865d038a23ec16a8be3018e033448382ad06b21d1449e41c589a6140c28289171246244c237839d0a5e125c3bb871c81eb15fc0b78bc111fe05ec481890f09a6020c040890b038a027c0e4891b039623ec281850501ea))) (q (q (ReplayFast.packedGroup 6 0x1de64958065116e0ef41eb85c9070e207c37d877904961f0c1494b5196a21ef2069c04f0096034c25185590a892eb60bd85a8974b19ac04180810dc92e7604180810dc52cf604180810c221b8a59cc60b0d8d2cde32b85a496372b6c3f44aff810601f41e6861709f61022550c0ad04e520760d085c48feb068437987c18b8a1dfe58d88388ef721243e04777909220723b9c17b04de2c0c56b443f8cd61b22069c06500c215b4027804b01a615220c5c75f1261034e03080650ace1444491818b1782152c069843f122e246c49184d508de14ac03f807d00c222dc025886d0ee61dec007825d04c6030c481890701ce03ec47d87770a111dee38286f71236135429588b710da1dec49383070efe1adc495860712260fdc28283fd071a23ec55080148eff1bdc031804d0e6a195418481fc8ef718740a9c15312611dce37b89171236248c26a8063116e1c043b985050f3a0b9c177890f12261dec3bf81bb0fea249c2dc86790ee91fd62378607073a24ac24985df0fd20ef459b477f92261bdc48d891700ca22dc436801302ca0f5456685df124e181c495477b809a21b40af818e8ee70ad448b891b1246135423788fb0a121dec481825904b6241c485890f176a14643b9477b856a092c2378ba5015a1fa43f8877f0ef61fd43dc8bb504e2241c1308bc2954311bc12f82651206241c3bbc777174914663fe880b0f89034e5e0806100ca159c289818b0a9614ac06940f981f203dc04e44c1801e00442ce40e58fee215441c40d38df6246c48b8061116e243c5dc893501a62a942c584d9124e0714141809d060e1c1407b88fb01ca02b41708902860f179418340d38af6245c48d892309aa11bc03288b710da24ac260858f0b220f6c00a8519122614241e184b90fea1fec3bf87790fd2207c434809f013a03dc0698705120e179431285c9034223fa28cc083010201f431184070b621b943ba44c19256245c48d84d5124e181c48984c10a311dd63b289308c0f11bc1e1839d09722a5c2494519810601f428c83870702101a28cc08300fa019445b804f10da0f6c1dc84068a1b17942f385ed0e0a24c447f837f05de0bac14188fb015a240a26cc8b710da165428c418b97761c1c0c5891b122e152c295807f00fa012c43682b509b2240c28688fb01fa0b9c177809f0186241c47f8011049a1c0c48b891b010601f403288b7009e21b43038927077205ec13987b90ef61fc443484d71226185c1ed84048c0f11bc311860b122624ac26b83c30c072ce4434450d89b2240c15a846f09b602b443487e90fd61fbc3bf87750ef21fd43d48813176a241c172890f11fe1c0c25c85e50a1a24ac30b860b0c22244c4938931007a05ec59e450d8bca0ef4041807d0786244c3118405124e0e3c0bd8afe89b30ad423787cd05da0bac48388fb11fe243c06684db09761fd43fd877f0ef21e9c3f4881f0e061364489803d0c06143449346038bca182c30e892b1262068411d81d289b31794041807d0c46185c493892b0afa068424985c9071e0ef420244c18eca18a4498418b818e245c48d846f0a9614ac041808100fe01f40c58903098224d426c84bb17961fd404f80ad0efe23ec3f488450206124c15a838f0dfe179420589130c0617cc498892b0dc6243c3568bac8983245c295854b0316240c063891b08de130447d84db015a2a82260c90300fe01f4025886d0982034c17380c3020513060638917123611bc041807f00fa018445b804f10da241c073824d001e00440458093012a040c15a82ef11fe243c30387c50ef61ff425d84c109ae0ef448984090c460ee4202460780c6013414b829503420d1c1a78349125624f4485873506321adc0ff418b80fe01f403088b7179a062c49a87cd01ca0bb4081418b818e246c237808300fe01f403088b709b212ec3fa877f0fd22114249838f0316039408182b505d2181a0c5c38f123613645ea825f0022034c47d8bdf173a244c1ce89270516062c47f82db17912e76041807d00ca22dc20584050bca0f6c5ce86fe97bf020c03e82b505ba181e37f88ff0bca181c205891297ab01fc03e8061116e038407382df02052f36063891b00c222dc04f808b01ce1f3449a84d9179711bc5504bc98c0e1bfa5e1c90f063a242a5e0c50f123d2ef6030804b0136044a5dac0cd09751f96025886d0122030a3bbc7e9019a1dfc3fa84ba8a2b1f94138441b80ca018c02687350e661c8c390841b060207f40b4816b0a2a193220dc065009e194432785110716106a32fc06300c20ccc3e6836286ff020c04086a70cd61b8212bc92d0afe01d418382570b4e20343bf88371032128c141859f0106020403e804f10da2b9c371892b0d26170c1de83c3122613fc2828407122e23ec1dc837f08de02b41c08903179a1bea286c39d0925126e18d826e860f01d4496857f060e24f4491874d126218a45da89130b4e227432f4307860e24b42bf8075127219742d3880d0efe20645ee86290a1a244a183c075125a15fc3bb85a70cae196439089310c52244c56b891709360c1a3bbc4d3101a1dfc3bb86290c22244c4958b9f08da11bc48b8307860e247a3d9c46f09251dde026859f009e1a2c3908bc30a56204c3bc87ef101a1dfc41b8701038a24b42bf859f09a60194031804f009a012c436848d08de124c2a2839d1226185c3178ba50d86) (ReplayFast.packedGroup 6 0x1e3a24ec027071e09b452a89c90e061c1427f824f093a0ad41da801100260e0437d826b05ca25d45b5817b0b4a2ad6581826e954720bc33f865708da12bc1c7802716862a54255811f0a4e2a345158a99878617ac5454a9586fa1072546ca3109fe27c2545c5c3113b22742d2482f804604a45a147bd8d6a1a9c3568a4b11c2226c5228a47140e161439086d316861c0c19b811f09a613e427f89c7143227d438b824f07861ef43f6846d14522aa429147ed8de6039425c47bd8a962e24514479b8e421c943cd87bd08f21fb45a188118046009c25747ed88f204a419d84ab09f226623dec88f15c6262a3cdc98911162b8a3bcc84f105d1b160e58bba8d23093c137456b89262c3c2d4450d86b20aca0e5c1cb121d10fe55d8292861f179c1ce83e7160e124a0e5c1cb176e24c20e5c91f01ea14dc48b81cb125603745f98927087e0dfc18784a38a1a095a21fc91f01ea14dc48b8bf3124e037449184d5039624ac295893d087e153c314860712250c3e48f80f50a6e245c5f9892701ba11bc49184d5039624ac29587030bca18a4489839d15462e7a183c5e70b49072e0e580d31812072c1878923060e2e945ba40ab90da22dc055430f8946248c18381cb0b26247c06e80d30096013c49c854908f61bec1878af10b2612cc45b806507aa176c3528ba6861f164c026804f083214a4607830f151a2ad434844a383960c1c36289230b26247c031804d10da22dc3bc89390ce216e42b585930bba128c54c477983960c1c5ee86c5810602043528b628c8b21243f643078c22072c06987791245072e06e891f0a5624b40e585e50c16184430b89271262244c2bf8659060e14dc491891709ba11bc5c745cf961e16920e5c1cb0e05136613086fa8947056c54a430797a624e2169c8491021072e06e81cb05522b9c25142a982a6248a0e5c60b060e249a06ec91f01a6018443688b7123612045dc893501ea072c27e85cf09a2037437d8b850552302c169892b0bbe184436242d3923e03d429b891712362ee449a81cb09fa23ec24080dd0df622dc06985cf09a201845c28259120602b44368c0b125a14ac2c284d9124e01d416944d9916e21b403080d3123e246c07a8bb9126a120406e86fb0b9e13440e584fd170a302c2e08be11246018c0328bf30d861cf45ba42d389f6244c2698bd10bd60b4c2d440dd9236034c5dc8935123e12042e784d1039613ec48984fd11f6134c07a8537122e0184025886d116e0194027852b0af61bdc26c892b01ba305c57d80df017e163c1c589270f362d8206ec0d3123e246c24080f5177224d42e784d109b224ac37b857b018e072c27d891309fa23ec2698537122e21b445b852b1516163406e80930116249c483852917a217ac60986490c8a1ef456b816f1822240c12680ad05760a545f584989823034c5dc89350396248c041808105161c04372873316e91ef6406881310ba20d43de87ef09261bc414a8bf58582243a57dc48109a2136449586f70af613ec48984fd11f6134c48b8061009621b445b8065009e305c20e80df017e2d8457d89270f372f442f580750b52204c41a87ef093202b448182e106660a2226cc065009e13642c98c168b9f246c5dc8935039613ec48984d301ea248c45b8065077a1e6c2bd838707ae173c2c9858b126224b4493846317a217e432c83e7168e16923cdc91f1236120406986fb0f3614a4607830b1822128a3cdc0d3123603d45dc8935039613ec49188b700ca013c1c1841d07ae173c3bccc0916e915ae35b8b74854721243cd41cb81a6247c48d8bb9126a248c0e587030bca1c1c15a84810992132c39b8733068e0a8c2e889071256243c3b289310c5618a42b588ff03421de25d6c57d0bda2eb23eec8490fb92e762c2869d10391f1e3eb87c695331bec326864f083205a45fa45cf923e12040698063009a21b445b8065009e0f442e786fb1532303c294841d0cd61a94327816903f9173e2e785d717392bee43688b7002a2bec5634c178022024c1424af78bd217cc493891309ee2bda60ac7551271192e32583189827304c49e834f121d304e1a38c1181a61cda607c0610096303604c811095f721b445b8afa9817120426880dd04c2098c5b0841900291b1603180650df60aa415385e30e6e1b12604c6b70e65301e12c86fa980b15f43308b98980712e42e18c0195721fea5ffc08300fa22dc032840908160e841ed4bfd87ae0044009838717f709ac37d443f810602040318065173a10fc3724bf98106020432b865d0dbe1a944964bf7834200f40e84af78bca17cc489808300fa2bda5faca9903f92fce33c8083010218743724bf188f21322584c7f1157f2c2413847eb957e1faa5f3c65917cd2fbe06682c1176a0d3c28c829497db003c009848a97d72a0c3f44be986361c8a5f3c57f0b4d2f9614a8ac305252f8e34986e097c3018445b82a7170920264058808951b1be420c8a8d061e14a25eac07f00fa0bb42818bd4978f1b9c2e44bab925a1a9c370456b8d5a1a9c49585851259034e07a856b01a601940308bc68ad72eac49e856b12721d0c49143798afa0de25efc25b06252f5605c81028ad7034c03280610a6e15aa5e6c695179716142e14bc9849a09ba5d7c09f179120663de8819052617141a38bae85eb0bcc05c82f497930e3c2564bc389821bea5e0c17b15a9)) (q (ReplayFast.packedGroup 6 0x1ccc5bd85170d6a01cc1b0814915510116136865f098e0e4c0f186d90016003443388e10c3a19e438287030e421c8c27c812d1702011419a85450b7e10cc0c781db0dc91b6640980dd162a197c1c981e31026131c06e8517008a1c8c33c8a288cbf204c06e86ad162e2b7c30887350ac613142f0849d806e2d321c9c81301ba19ac35387230e6a127418085170ca200345a441e39026131c06e8a990cbe13e43818b2116761794315831b0fe20e4c42781e28cbf204c26380dd0cbe195c39186d90089197e40980dd0cbe1b6636c87f18d6a2aaa36cc8d903c5197e40984c701ba2cec022865f09a613f439287230c5614ac21d870508d20ad417286d90fe1204e2b08a7c8fe3203c46c826d00e6158c39b8149155211b4501881313e20e742f58493139225544f087f1015a0c7455f48139532204c59ec39d13e1204e2d28813106a1fbc24c80ad129d1b6612086b50dc5197e59d84f9098e011439186790cd6195c06e865f0d5a2c5c3088735098a1c142ed85e10b2e00dc11882a10375197e5b586d9167a1cdc53e83930f7a2dac1b0865e8db31ad436c8734967b158c2b087bc9677131c02287230cf219ac32b80dd15be1c0c2f2862b0da61ccc39a85590ac2158c59087bd0db30d7c407865f0db12c8623c8b8715c7008c01384ac8cbf197c4e1831d13b51b664e389df063a093c36c44c789f62d02022c49d0d6a1acc35380dd096601142638559090214ec39b8b7b00e605140a4852909a22ade1c1841c898f011438f812d098e037424e86b30d6a0e4c35386ad06362adc02d805304222b8c00688e511ce161459088e10c3a16fc38184a117012c865b3884e95c701cc2b1873702922b4c2a2484f806a00e446588cf109e22f255bc045025a09b419e47bd91b201ca2dfc61d0b7d011606e849d0d661ad41c98721042a19e433f86d30e0613f43de8044922b0d8439b47bd8ab2120439b8523028a047c53744c781ba127435986b5072609b431587050e060bbc27d8167098e085438f8679067a047c59d80448727092c127824d0f79011637e839314521ab40228a2a898f1c84372812d041a0cf20b3c6d502cd127618d80dd0e661cd42b08563098e1c1438184d309f213f427d849d05ca0d8c113889d8dba1b8c33f8468893b0ad413682f105220d7c24e8073049e232c46788dd117a234c45d803d02aa02b40788b4f04e1131e06e87350e6615842b1855906361794308861d0c5218ac26184c705220d7c24e8073049e00d401c88e51196233c47088bd0afa213e16487731642234a263c31b06c6089c37086570e3e19ac41784c70db2203e127824d133d1b66514865f953225bc32f82c90572268232fcb0714121dcc4fb44c788f213e425544c38db2059e23484330e410376259804b009a020404180dd17e60dfc3908725124e0c6c427890b101e1ccc39a8b3d0dc618ac19e84b301ba1c940318061116e197c1b18701098e130c12c82af02ce1bea407c657125a15fc35686d312561c1438182b509fa13ec5e8807511f6244c2f585ab101e204c42a88350f521edc348890305d60b8447f8bf7120d213e25980dd0e4a0c6c390865717e6249c1bf892d0afe0ccc4878903113a1b4c3828703056a13e427e84fb17a201d448b88fb122616ac056884f102e1eec138489d97e6249c04180810e6a2cf4371835912561794315890711fe093415b8b06909f093412786ef04961a4c35686b30d6a1ef406e872117e62efc4958657124e06641ce85eb113a17123dec49d03c600d401b850d1185078e039851703c51276463899f00e60d840f1c5630e6d011639086d30e0a0ad436b86570d5a1a9c54c831b093a17ac1ce87730b4a2034409885d106a1edc138826f015a05bc45d8871127e011417281e31286066440c449d8e4219fc35a86b30d4e221c4678b43023e213c4f843938d6a1acc35687bd093a245439086d3105e2adc38184f914361ab435986b5093a1ef448a8721105e2adc369870309f2223c5a183371382093c46b8073026213fc4f78503129a1a9c50e888d11aa246438282b50cae2a6418d869315c617ac583896d05ca269c1c98bce960f05ec55a8bc0956f23bc510807308f212ac55b84ae95c712743de89150e4220bc33f86d30cae1ab43538a9906361ad4359846d0de212ac257802716860cdc57184f9156e2bee477807295c7009c1c7826d14421c1427f83b513de004400983810bd61bec2d2826b10260b9441a896d0f6e05ec15a826e956f019c27b856316d21cdc0a484d0922b1ab43538a99063609b435a86b30d2628045078a0b11a6222c48a88d11112282403987210262158c32b86d316861cdc3828703066e0d840a482b509fa13ec4df89a5129627b41278393179e11b4554cbfd09a12a8e008801317f50e4e2f5883d106e20d442e8813103e1ec42d285c30b8a09c41c983c1156d127635387bd0d6a1acc24e88d311161c8433f8b43023e280c427caa90713148c29283890839127635686a715321acc24e884f0e412a662be857f14a1213e417867f08f612bc0138a9516861dfe08f8526893b1a4c35686a70d661c84551882f093a12c43bf8a2a81cb2f3c0728bb48eff224c5a18337145a270c5468717049e0f0c2f586f30efe170a24ec6930d5a1c8433f86d30cae0c6c1c7802716860cdc24e8a99151a1c0c518478f909e) (ReplayFast.packedGroup 6 0xfa020c02b008101ce4338072801b0034039400b801601ca004c00900e5005647580149187235c00a48c191a6005245ec8cb002922ee4618014916f23cc00a48b591ba005242ec8ef0029215647b80149093239c00a4843919e0052420c8c1002920fe45d8014907b239400a483b91c2005241bc8bd002920c646380149017236400a47d7916e00523e8c8b5002901a6034801480cf019c00a40398072005201bc037002900ce0198014805300a400a406b80d6005201ac035002901263e880488d2f20c434b4001908600023c1c8430f051e36424878c870f21541c3478b90ba1e2a044c7d701111e863eb87a08ffb202c3fe46f390821bca3cac83f0de51e3641d86f28f1720dc3794789907a1bca044c795011101263c680488edf1e2402446978f160122000c76f00010d4e34b83528ee718043b94a8b8afa2a2a0f1c5eb03c52b0e0168ac28137026404d4b218bde301258ac08116f11e4e1778792959b17b45e0423d80f208f20d3c02f034d2b2e2cb8aca807f006401f446580f61192020c01900812096387882484fb020c13e4abf80722da255bc0271701079e30c81e69553009c5b643db80720f6a1eac03907a90f6601c83d887af00e41eb43b7804e0eda023c033008d11a6041846888d7020c23540bd804602f2060c023018102fe01180be8187008c061424581020912124c0810491010e01980428c8f00e432340df806a037a070c03501c1038e01a80e2837f00dc0df41bb806e06ea073c03501cd0ece01383b2818b008c06242478102091a0cbc025032d055e03f8156838300dc0e041bd806e06f21dcc02707710ed601383b48777009c1dd4195804a06520c8c0250321064e0128192831f00940c74a9588562a521a0c02706812a4e20b8520913b105c329486388b2112c371484f8dba113437246b9882e164c35c864c906b105c22d482b85762aba413c83510551ed642487b48f1f2154413466d8cda19bc02e405f8f1e017a41cc20b03fd207e1e18bca90331bb42d248138eb22812402c24d019a0aec14b8519097d1f063c0876b8ed600023d3c62f0e091e4e31787928f3703344a547938a0a1c2234dc20706211a660d185890b890d4e34c869b00be1e4c1a946d98ab21cf2344c4810df51a1e31287048cbf0eb42db45f786320c4408f8a928a831a1c02d86888137026c5e1451780b2015c34544c388f614dc3928b8906cf148410a811f0ec201721b2c36700da0d92242c5970bed120e06684e5097910fe2a0853f00b910d602c805b06790fa626a87b287c30a2c1438129017d0f7e5668373804e16ea13ec43508d1078e2be8b8e808b078c46c804482cf0afc12a8349052503763158b1c808b204c06e8b151026131c06e81670d6a089c44e862b03c6197c51581e302ce0d7c4d480dd098e204c32f804503c6145c0b386b5044e0d7c44e827d09861b8433585e507be21fc4de89c5130625945a183730676092c3788725170e14ac4df84e7087d0f7e06e84c71026078c0b386b5044e227413e825506e625ba1c3c8390de50dce1b982b5057e0b1438384fd128d0dce0d0865f02ce089c35a80dd0e66204c263889d09861b843358a990cae17942a5835f00da0d1c0f180450dfa12cc14988190f86217441a880d100a1e9c40f85c9070e1e6c38f83df13ae222c1b943df89f22c821b9c657168604b41de85e5098e1c945c3852b025626244f68a0506e616b40b7828f051a1c0417686f9170a13321b9c3e107be0f8c2bc837303a50e1e59e85a484fb1874514416781ba204c28b8347008a197c26380730ac60d840a4873316be1a4c0b3827d09060f5c26784fd070e0fa424285e50c3a277c4d68a45148e271c4a9897305aa09540d085851579121632f804507d206fc37c86f510260374039856316be131c38282b505e21b6433c8681113626b452289f5148e271c4a989730402121412a81a1007a16142fa816d103205bc42e886287d31bd4315870505d621e44c884850cf2060c2dc438783c601141c3862b0e0a0bac4c6438790260374039856316be197c54c8149098e09f424183d7099e13f426987330d262b4c1b08517068e2dac1c389bf13ae28244d2894b12d60b5412a81a115790e1e06e84c70cbe078c40980730ac61ccc5af838707d22dac0df8a990df211b437a81670d26213c3698723025a151402a805b090a08040b6816f0ad60e744fb89f9137a25a44d181a10f822f3a427cb6b0e0a0bc421f86d98e461b9419c8244887f2a6432b871f0cfe1514095828d02de15ac2d3839d101a27e44de89a310ba20dc5e743e98a560e1e39087250da61c14178833b11262d0a13ec5630e661a4c0a48ad316be0d8406e88130a2e0d1c0f1865f098e2aa426584d109a613f41de8b6907ae0e1c37d824b0db21c8c13e82790b7e1c142f2862b07d2277c4a9897305aa10fa1f4ca99145625bc4278abf07d2275c55b89a4957f27544d18ab785aa0e4a1f4c39d007a0fa2427c943128e0afc1c946d98d26195c33c86d30e0a0ad4175843f15322dac4b7884f072628244fb86d912a9213e4d289a312861b661ce803d0b4a2d1c1f5443f935a29144fa8a4712e616142fa8393834210fc2e141e390260374259855909021cdc3998b5f16f61ad403981450292148c29484d10a762ada022c65f1026131c06e84b304da01142ac84810e6e)))) (q (q (q (ReplayFast.packedGroup 6 0x3286176858706760ccc29d81cb00ba000c010802316c6220c44b82590e0e13f43a888b1193a2d242af8c9f82ae03ea64ec7330e6e08d41b18149027e03ea2c3c8e50e4a072c54f40018342161c14b80cf00011a3e02c80570d1d2b8657083ec86e3068406683c30bea00f424187fb0ffe2ca43d087c703a603bc1b882988f230f141e3879099370ce419d805c95b31c8c390833906762b6243dc7230e4216e4096887a99331f1c3794c97898614dc3928721066a0cdc21c805c98eb11bc26d8c74992b11bc26d80ad1612125a649c4db1745324614a8aa7954e1efa647c31304120c621a9c24d0bce15f456688bd034220341958adb1506171414b8293026e0d4a41ccbdf062e08b441c401b8af61bd400d85a498fb15fc63e8be6989331f42d24ba19246002c004885c950b05d454244418b262e8209dc0310eda04ea10fc14301bd04ee220813b14f5079614a821f052d06c60d882e503c90286050825304e12a3e2c28a8e977f1bdc5df4af98016003401a401f899a115455f401b871e12a200cc01b0032007c57c8c4910dd32363d087fe99172c4c3ca4b9185962e42644c46f12d5321e10a833c990b0fcc1bd83b49907207c4434c818bf62f9e0bd8be698ff2c2c24b4c7d95621e22592c683164901e603c817b124931ee1cc83e698f300c401684bc98ef232c5144c75815a125a639c1a117d531c61be8c6f88560ed2636cc55095d1f663ec83e689ef11e427b84a898d710ac2934c698b7216f431183b298cf0b3c5c847d9915e1f62467c505119d319613282631159318e5bd852698b331642904c618cd216da62fc48904ca1bea62ec59b0df5316e0a3809c98b3051c2934c578372178a62ac11d011a02f2629c6710e4d0efe22f83bf07d931462148468826b240c004800d001620fa083c52f1405021e09a8087020d313e2be85ed0b51313600588309897002c42a47ab803600643d54c498f721e7c076417182e22a1a06cc48109fa0362239c473014e1252623cab90f1131162be8772872b017c1ca8a7a988715fc4ca4b1f8a560c6c39247838e4a1c8c3428a9e872b2ea41ca876a8aef160c2c0876a88e32c7c333822188e211cc3b5419b8f721e7c58987b70fbe2ac405684eb007a0e741108b6f0aee0fba015c783033600ac0e84c378a0a30da620c46f144930fe4f58349137130f65848868987713f4604407980ee01e40ea4221873a180424986ed15ad086e10d8221039d0e562388395092530e62bf8a1c986f188c3814c0f928e13f46074c358a0a247a619c46f09750c861278321186302bc1384c2f801a002401b46738b1a19cc2de446188c230b601e83ee985705ec2d643678e4a1c841b385228ec319d439144c38a6e1c94390821508f6204426187610ce21a0c02e811f0252149c257877f88a22a523b0c5370e4a1c8410a847b1022130c3bf812900ba1d84293808d16f51dfe10a847b0a6e204425584af09fe10e41da805d06fa1dfa5d0c6a50bb52c7e298852d0ed9123e13986ed091e16a2586cb1f119520b60568b0d0ccf13ac5d040498cce01244164c2989f21c0a613cb45169616a45d7827281b303642654c25833e066c3c84c2388ba1b92610c45d0dc1063e2dd85b70426063a5c1cb8308d1307e0bb826e983b04b42a24c1b9836281426b89f29837135426e89ec9833161460bc3c31805304e22b83d49823162c30585da981f1c1c17389469817140c604c2e70e0d247e30b87028f7b247c3de4c05849e0e1a3f1c2e70e090b5e38a8a3485a300043f142cd85a20b5c166896085a3259c168898491970c744654bfd8e2a270a5fbca35144e153c50a4beb84aa0a4a5f0c1ef0ca117de0fd85f697bb1d5c4564bd3819a12fa5e8c9b10cba26b25e7c22f046605b25e5c1b50bc52f0e336864c978301c42288bbf8caa230c0fe4ba78c26176a5d2c7110e1e272a5cfc06700d6159a5c9c039006a13325c7c45507b52e162c28b9286970d2c1a889a096f32de4530865d149d2e0634a863e96f7051c0884b7994c22d9c5274b75838a249a5b6ca990cba16925b4c843106e2d9e2bf85a48cb7196c52d865d14910dce012837286f3293c4bf8a5906f226e25b1c02500460a2a2b4c59b04ba1bea2b2c56900de15925b0c06b00ce15b25a7c14b01c12d3637486eb0976146414b4b498296039a59ec5950bb52a6e54d8a3a9677097437d8161050d010e03e8042960f23dc4b182c1127d23de16a82bf1285196e32d8661148d23ce001800504d523be4a780cd135123ae256812b0951236612f847f0df5034e069853511b1137e42e84df116d235e007825f11ad239e02c811091cb0094011828e91c300e401b85e2896f0e1c2e484b7052d23764a082e71301236628885391186017246bc0b511a70a2c14482110321233e30b87089197093c16488c782f609ba461c64d04161952460c17915a922f62f68b068c0f135c30348bb83961c8200ac8a5002922de44788c2916b222c46048ad910622f2449c87d1175219e45688b690bb225c45a485591522172424c8b110a9210e45088489083221c421483f90f2210241ec871107d20ee44f883c906f226c41d483190ea20da405c87f10611f5e449880a80e721b403947d190da1f5a023c86b0fa100ce01080328053219401440438042011a020c021008500ae03b802a807f01dc020402b8056) (ReplayFast.packedGroup 6 0x74e2be81a117d61efc3e18b4516521f7c55c85a503a60fbc2e28657046e11745f14c7f8eca220a0cdc17b033609ca24cc897000e000c002888309322fbe3b2801489330e4c0038003000a12644338883112e01145d6c75111612c86439801495bb0e7456b82730dda31fa55ac007000a000c308862b10762eb4418487585de1c1a439c8830eca225a352c23b039d12661258007000a000c352887309322104311862f0c2e18a444d8831107600543308bef1179126624c8007000a000c3838bef0726329c445887511360e7443986a50bca092c0038005000632e400a866115ba1864418817b156a30aa56ec007000a000c00a8393194e222c43a889b073a0f74352883b0c6a2c841778815107a2c4c0568cc690eb225c00380050006330c352449990e61a941c98ca71116092c00380050006134c27d84fd110e20f444b80ad0a5e1264661889a8933001c0028003073a12643f787f315621eec139817b10ea18ac30c8015164220ea439c87315b92bbe3a0801490e71a941c98007000a000c27e883d112e0b3c65f88748d4b21cc1c98aef0dee0dcc44d8393194e222c443839d193e1edc3dc8ab1162632843528875198e1c242698cba998f0e4c653888b000e001400182ef107a13bc65dc4990a5e225a352c6f706e6226c1c98ca71116221c1ce8007000a000c0e1817b16e630ac62785a90cae198432e889f0dda229442184970d4a134c32785dd0e1208ac14e81ba99430e4c653888b015a21c427e8702950f16042c18a86993f1bdc1b9889b0726329c445824b000e00140018c9f015a21c427e870905de220c418832b118d327e1258007000a000c1388bef865622b25e3c61d1972226a537c1a1178d21b61e18bcc8a2b11bc26d80ad0a2a2ed22e9c74f0029174626d8bee8b5b040c07f813d02ad0e4e1c98cb08b0f0e740bd856a8727223c44b8003000a001c65d886714de16b429586f700a2008c01080550726161c12d8261107e21f45a485d30ba2222c2a28a970aba157c438807306b6050439a80fd0d821c04282883b06e6221c303889a8ba316b40018005000e32ec2e888668ba7223c2c382610b5a000c00280071976219c1c98b49112e29bc2e8826110fa0014001800704b620fc295889700a2008c01080551116151454b855f193e21c22e8c5370fad161e44785ad000600140038cbb10ce0e4c37c805100aa21b439a84590b0e1adc36086ad00e6157c0a5854515c613fc28183d5107a174447987050ba60ac2479c6f7053a1c042ef45d18dee014c02a82790ba21c8c38083730d15161e0018005000e32ec433888f0726161c2af87d68b0f223c0038003000a20ec2d68cbb10ce0e4c5c7886d0e6a116443f889714de092c013802100aa01cc2b386b50d7a08cc29b846b1142222c38b858508de13542c383870fda1fdc1e18c331082031c20384050e020ac22c3c87f0496014c0038005000621f447982791942161c41e82b511060d24654486d911e16b40018005000e32ec4338393112e29bc1258053068e053443680730ace0d7c29b887d11e609e44458ca10b0e135441e82b5195121b60038005000615743eb43938dee014c0138055004a1ccc39b8235072621b435b86bf0d5a01cc1b082790e461a2c30585ba90db0e4c0038005000621b43eb43938e6e220c3998235068e1a4c12586f700a6009c003800500aa000c012825b04c20d7417f883f10fa01cc39182b70d7e1acc35d883b11421a2c2c285bb0c4618942f2888710620f0c1c94a6f8df2001c00280030a96153c45887d70e661cdc663823510da0d741858ccb00e521b63998737046a1be4436805300a20154664836100e629bc665c4530a51332639b8733046a332437c836304f201bc0a287230d8619042944cc78df2001c02a854b0a9e22c439987370d6e1afc3608cc699931be400380550e662d7c39b86b50d66331e20e8073198b05142944cc38c3a32ca660c75d115932fe3158cb28b5b000c00280070b5a32f64338cbb912e1d744414cb9800e001400186110c5618a441d8831188a221a65bc39f072e2a1a65ac62919671d6400a4a9789aa11bc5da8a970ccd32c64588caf995e225a2d6c8970b5a22c4657c7511105306660c88a099571614601481188a2149a2d6c05300a21c942d6825904c20cf22d6c72506361c8432b888f112e1be4408888b09aa11bc0288007000a000c43e8883195e09e412d82ff107e1cdc15b8b49028216b441e80cd02aa2ed465587fe8b5b092c37b80230042001c002800301fa03ec380850505de0dcc4438831113605ec5b9839d04de2c0c2d6427980a2001c002800311e609e464e85d1107932be39286f9000e0014001854b0e661cdc3eb82ff046a148c656c14506c532ae160824b000e001400187a10f8e03ac14a80ad069221e412d880a994f1be427c8ae28ba321fc43e824b000e0014001870709a6220c1a482c10ba2152c6548ca7116d32a64368007000a000c06682950f8a1ff461988b509861f5a653c007000a000c652c5590fad174643e888310fe0d24382870704961be4003800500061ccc39b823506c6225c0378149190622dc27d84d10ba20f5a641c7330d260b042f28007000a000c06682950f862ae43b288a5162e2d7c314883b19062282651c13f0e6d327638380230042000c64e84fd169203ec0a0c14102ad)) (q (ReplayFast.packedGroup 6 0x141c8883b10fa005c43c81d30046009414582eb1062068406b82ed107a033414c819d0ef61f543e2879f051a0c6c0b884d3110605541ba80ef0eba073443383331942152c5af873311421a4c3fa419d800e000c002801710f2220c0ce887c8723225c43e80d703a6008c012801710f20a2c1c8888f000e000c00282ed107a0e4c14688830eba219c1998b1710fe152c12a8ca087270d1c5914391800e000c002888303cb01142964171802e21e4441887d000e00140018171033b0954405852d03a6008c0128333051905c600b8879110621f40e98023000e0014001802502e20d244058897051a0ccc61841719106001c00280030a5a001c001800503a6008c012801710f2035c145849911520bb441e828d110621f419988970ea21d9445888a5008a1c0c4478c830a96328209dc4db1769035e00b887903a60ad45b140179106225c5d680d7111e225c09d88711106008c0108007000a000c0b8880b03ca0e4c00b87c50ffa0e44445819d08de13541ad835d00e6039c07e80fb0a0a0bbc380888703760e64399854b08aa2e5463e4399800e0014001827917dd0e460f2813b10e2140c1cc419d833a09b40018007000a05c440581d300a6014439a87370c86051c5d1419d802e1f143fe8003000e00140f2839301ae223c09d88710046008407380fd09a6140c282888b110e1cd439b846f0f46152c5f140178006001c0028171101607941c980d7111e04ec438887d049a220c15b81d300460084068839101fa03ec26985030a0a1c04177888b110e20c45b9843d0aee219c19580170e6a1cdc189831108b2051c4004017849a21ac4328027002e00940ce457780a201545e38725068e0d6c1ae8545052601cc2ae81a10e661afc44f443d84da000c003800502e2202c0f28393004604ec4388021072203ec07e850505de20c45b988870a06222c38084d310fa220c06b888f01a2093415b886b10ca014c0288027002e009418d8345178e06761a3835b06ba0a541498073019e06840ce843d113e29ec5b8889b0aee1dca5e3c88b08de001c00280030e6a1cdc34984590a96190c3d1807310761af460c464383a6014c028800500aa01b42af81470a8a0c64390864303fd0e4600180d707210e4e028839290e70c9c60f4171912e04ec4388883000e00140018171116a0e6428183728733035c09d887100a2008c0108003072603f41c8c0e71692052439b4171800e00140018171112e12644548883063a21f412682b70e062f1c5f74171912e035c44784d504da014c02882f9067a220c18e813b10e221f412682b7000e001400187631152141444388730f7e2c145a583290d2209c4053875d10ce32741778725106214ac3d98399072205c2439c13b10e2220c44b876311521414443831d10fa0d2417c824d056e01440138007000a000c0128beb0332327438082ef1062068444f8b7111361dcc439857b0bb907964418897000e0014001837281af225c09d88711106001c002800301ae13f41b940d7827621c465280d70006001c00280510042008c07e814103c9329644b8883194a2eb2657c6150bb932960038005000632946574cc98eca1d8c4528045115132be44b88830eca1ccc13c88a498631d7443347a38d7e1e8a400c22f00e50d360fc835b063105de0ff831681a3093415b834d01a20a520b8c86b10ca005c0bb817086530ca46184697868e1cda299c697100214ca09ec13d01cd04ee09d889697470d14189413b800e0014001813b0faf21543b188828277220c0018005000e04ec296c8670eba225a09dc8971106001c0028003027622dc65788b1008a2fba0f2c7d7099504ee44b8007000a000c654887d019a13844418155049a0adc4358017015a11bc07587990f2e2c145a58a83115e2e8c138829503ca30cc25e852d0a620c9c09d4b09815a136c5848ba2998f1c1c381862505e11f5e24087d69987195c5f4419b815a066a65fc4eb112d32ee3148aee900b06841e1880495bb05ec3008adc997306ec2f14ca9916a1f5c01380230a6e329e23d84ae95c711e457147f58b0a1fd2651c7c7052d32862708ca898fb178444f4be3972a20ea55ec55f0e6d23962fd8c7c884f17c421347f583422af40e982b505722d8c43c44278d2a16143fa4425884a109c3d94873800e0014001857f0afa210c35b889e8f471b0403945d3869e0a4a0e9c007000a000c0e9856390aa12664418763112d0e4e0a08ca302ad021e3d1808686e71d8c42a42798d6a1acc03941d38726126443c825b04b221fc43e827903a60d1c1a888b10e6a1cdc35a86b30ac601ca0e9c27903a6126443c825910fa096c43f8393194e222c003800500061c1438384c701ba179430e861109a613f44438831113620ec41e82c517c509e60038005000622b424c887904b2074c472825b00a2014c1a182791162001c00280030ba5074e00380050006220c44b8bef072621cc27d8887194e222c37b870106e6226c1ce8007000a000c24c887905d620c4176883d007a225c5b984d304b221f412d887f11060d2415a805300aa074c44f83d308d2328437185dd044a0912650c6ad1759327e2ed85df0d6206ea439c49910f2096443e825b10fe220c1a48007000a000c175883105da20f415a8393194e222c38185e5112e13ac43988a5098e18743088887113620ec5f1c03d073a) (ReplayFast.packedGroup 6 0x11e41e884a901562e7e55280748bfb0f9449e85fd0bf224d45ed89308ae703345e9857301dd106e1f2893d0cae2e7c20d89388eeb248c1f2893d121e2ee4356877497732ee449a890f1246066404285dd0c221dd25dbc08507ca24f45ab82a8879b0ef41e684bd1235168648b808507ca24f45ab859f0d8a01340278aff0c2e246c2ee85df08de1adc1de892d0d1612f42bf87f7070e1c3c2d04b578d5a2d5a258c4b1095611f41da482b849a20aa5d6c4ff123d1026204837b07712eae2be85c49747065c0b647d184c2018423d847f08fa2ef43e8831902c60aac15982e701c12e7e33089310c222fe25ccc38307ad2e4e3358720838318640e081de971f153c2708aaf0a322f4a5c5c6c70c9d2ace24386fa8aa7032c2a984ba8b07122455945818dda16042c180a3092d2e1e20c8520916317bc2c288b096e70a2c045831483b30acc0ec82ac89ef13dc1ed4b71821e0c5a5b1c39d1225138e2718c1696c311bc60b40c58a0a13fc0624b4f87020ee2454c5f911512d0e0878526964b020c04086570cba2eaa57cc3810769021657c808512722ee449a81cb0e4219ac1544b23857222f257ccaf905512c862b3873295f3021449c8bb9126a072c39086f517e60f9449e8af90da61c0c5ba84a3122e13fc58884ae89472f6c495804512362fcc251892695f3021449c8bb9126a0f9449e8bdb12562fcc022891b124e072c39086570dea15ec04180810e661b8c2a585e50c52244c1e18af91246137458884a9122e11bc1ce84b90b4a2d143fb4b118702035a57ccbb9126a021449c83e5127a011448d808101061b8c2f28bf304ae249a571c75d1245025e04b80e68203040c080808b01cd2b7605c84aa95b318040bd8b8b11952ad63158b18953f196431f4a9d94f231ba0cec2af033a0ab2542c1fb0ca50cc612d8287065f0cbc198805c91c3099c13488929163139460b48a98cb22e62452c5910b79228624484871125227e21d812d00b9226e19a8722912f1c94390833704e90cee0e9833b0e49223e30a81af0bb9222e483800b00120034449481188f620445c4488791f6002c00680091079220e12682b70525030637c82ab055e052407040918122030243fc129017921f639b8b4f056521ee4358293052a0684066895490f3265c438c9850eca263a435ca1b18e62702432c3fd156d200631582a88feb2edc48747d7809a012c1ac833c8fab018c03080650f0711ec3de400380062b623b0c003192d19f60018c9a8ceb000c57c466d80062c92321c0030ec117de001887a86cf000c1b3457180061e0a2b1c003185d151600185f680d3000c034448b80062e7a238c00316c1112e0018bc281a7000c06940678006019a01ac003006901ae001806a806f000c01b443f80062e4a01cc00300710f8600188e086a7000c21f4327800619b218ac00307c109e60018b8684eb000c5a1424780062a7a10dc0030cf90176001805c83a7000c33a40f180062a72003c0ad02aa001c19380f108e21e0401f41bd863609d20b8c12d02420c52089c2b906a5014637b805081af10e41da4073841a091a02ac20703f9014e090811280a31adc2f140278b26178a012c289051a0bac0c84023873e0e5c5424021833e086c2e24017800600dc01a824b049a093c449850d1015001e0ba825104e5001606680ea8007001c0028003115a005c06b88b0802f001c0028003112e005c2b88854802f225c01080170046014c012861711061d9445286ad0e6a01cc1af824508cd008600380050006225c3eb8897000e00140018021004e31fc00a4027802e008c32184b3037a074c0038005000618a435382790e0616741b084ff0df61cdc2af848a80431f540b880170046190c259805300a2009c010800700aa1ccc39a8b8f00e60d64225855d067a101439284ff0a89008e3ea8007000a000c6548887000e001400180230ac515c63b188ac804706f444d839d0c8611bc0118017000e00140018171107e1fd443887e30bca225c63f88a5156a18444068815107622bc3f083c3172a15c41f347f5800a000c0038171107e06f444d839d0c8611bc01180ad092e1fd441882cf08791fd63f78ab10fd22b6c00b81bd11360e743218007000a000c01282e510761c142be83c30bd618ac2d285c30d9a00523eac007000a000c65e47a3815a10f2321c007000a000c44b86431982219a321c003000e001445b889711061d4466488b08047001c00280030ac6008c43884d31812005a26fc75b0029008e0118cbf1115008e2698007000a000c57184df111e22a42698017112e138443882e7004516b635b87348aef050c070443d8c020e74588843c864f0c9c0be82768a5b0f5c2684239847205e40e74499863a093c45e443d82f62b743778ad680e701cc00b439982aa03aa011c051004600842d641b18a5e1eca012c0170042009430c81b0872711bc25e43918ea600520f2c52108b219320e6cbdd10cd06f60038005000606f42b1407386be0d8403941bd800e00140018b21004e001c0028003004a16fc44186790a59067611881bc82e3005c0e98023004a0b841454017800e00140018563000e00140018b21002e32c206bc751112d005e0e9888310fa014c00380050006005c1a3834910161cd43f8873704f21a9c0ff81470631005e0038003000a220c00b81e5116d005e44b80070006))) (q (q (ReplayFast.packedGroup 6 0x1bea031c0ad057609c2030c6250a060bbc384405182ca06ea027cca31045012e07a83e5127a2eec03a88fb05520dfc0258bd5167e128c48b404b97760f9449e82a9008a246c5ed892b06fe012c04286fb00ea23ec03f807d00c2014402788ff0bda095c604809701f901465dd83e5127a0aa4022837f03961c8402580850df6018403281c50fca1c0c23d86d31641013e5dd807511f60bbc0db404b9776072c025804f04fe014432b8727015224e2028c04b177601d447d8b3f00960974031823d009e0a0404081bb11fe027c03a88fb17762f5448b80ab04b60f9449e84d309fa14140e2891b122611bc300839d092e1fbc55885a50afa24ac35b805107062efa027c07511f62eec02582ed04be08f403f807d00c203ec08184fd01cd012e025890e809b0ae40bd8c2b16061a42025c0f51776072c1f2893d0e4a0c6c390865700ca018c0308135047a241c125859f009a012c02782b7067a099c17f8195010223fc45e892b17b616b43454081977601d447d808100fa018c17781c103d108f65dd81cb12460134025825904c2243c19e872503cf1d7449c418b82ba06420bcc501095505ce2408b0082a72c145a2818a82270d245ec4075924601d45eb40a987ca24f43308b251261020e330811280eb020c558884b02a624ac4918075126a13d42f482d880eb0f9449e86c50106205c3dd81531256248c0318061009a012c03287210e4a243c32b831b02f21d94498837f02e604d419e80a9120e093413788bd00ea23fc3158702815301940318061026a0c6c1f2893d0106205c3dd8ab50fae23fc0bd80a882e70f9449e8923121e1d94498804512360dfc362872502f2020c4068a8302a624ac074833301ba242c47f85ed04ae1f34483834904aa21ea054c08504de09dc125824d015a1bec483891708f21f42041c90f01062b8c49c40a38f5e08f2041c0a30fea24c40a9892b0afa0f9449e859f00c6018403286c506fe1c8432b8083122617ac2d2838f0f060b6a041c3e5127a1b14390865706fe24ac041807509fe24d42f48ad4810702a436287210cae24ac2be808300fa1c0c2058bff126a0e3c57b85a48153167c36283e5127a0dfc23087210cae24ac2be808300fa01942f28ad50b4a01d41c784f70809028e3628923122e13ac3fa893107ca24f40f38153125615f41418935176617a437f884d0f3e212c55c837f125a02a4041807d079a244c3b38ad50b4a01d41c783970816101431683bd11fe17244608173038e028c41043cd922e1fd449881e702a624ac2be8283126a1d9c5cd428387ca24f41bf88bb0946195c141870283cf245c3fa893102a624ac2be83e5127a24e44288b2503ce0a0e2f2862916c616920f3c3e5127a167c04180810dc61a9c58a41b790021c120bcc2b50e0a243c16a880111fd054e49181b7126a054c489850b02f1062e40c849282f306dc49a817902a6244c1f2893d01d2167c491848b0d5a062a0dbc1b702a6244c0bc83e5127a0f3435b8283013e079c481859f049610242b985d9176d15ce30b8085010601f4031804f0bbe101c1dc80130b0206ea0dbc40902a6244c0bc83e5127a0f3435b8283013e079c481859f0ae62edc0db82590b030b844694573879a054c4898aff1236185c4918179122e13ac2cf808300fa018c0278907019a16842ec81bb080e004c1dc43cd82f2054c48981e712061dd41f2893d0ae6241c5fa83cc8ae7185c20dc2e10e090f3630b80850bb6245c57f891b08de248c2758907019a0f343ff87c70e6a0d1c14c440982a6244c0f389030c2e2c720f3c92302f2245c275815312261dd41f2893d010a102435b8573126a2bfc30b891b0bb611bc20d88ff03ce241c5fa80cd049a0a5c28c83cc88370f9449e84090d6e02140a989130ae624d430b85db077a2f6c4988aff1236106c0bc89170eea0b3c0bd85fb0b021bbc2d388170efa1a94487458188de02b449184eb04e61ec445784b90a961cca2b9c3e5127a102435b81791246054c48980e90b3e1bf4245850b8c26062a245c085010601f402785db16a60f2428583b9081510260bc8917015a054c48983e5127a248c4968283126a122c47f861b15ce062a141c59f010601f40278aff0c2e246c14184090815122e167892302f2245c2758153122617fc562848a82f3054c48983e5127a248c041808102f224d43af8ae91261122e0bd857f07ca24f4041808117ce169c49886570d5a184c36f446188fa0e8416d43d1849a0a5a0bcc153175a244a0a9c92302f2054a16dc4a916ea12ba0bcc3e5127a2f6c49a86ad0bfa248c27983dd0eea167c04280830102018c02786e30dc2185432b88ff05b600f41e885e3158a122c0dd801302ca1bfc1da884710962c1459487df03a205e42b9891717360e7423085808ae70f9449e806100ca1f5423c847b1641122e040808307ca24f435686e30c2a23fc370865717b624d42fe81b70ae6169c2d28b9b02f60e3c48b890304b21f5423c847b08fe11f424587328ae70f9449e8bdb126a248c2bf892d06fe30521e8c03d05b617f449184f30eea0ef41e889070ae62bf41f545738bfa0e742b989168fab1b145cf84a88ae7021437f884b165207443ea817b180e240a1e8c3bd007a0b6c2fe892309e61dd436286ff109621144268b290fbe22bc3cf81d107da0fac0bd8573071e0e74481891b122e) (ReplayFast.packedGroup 6 0x2d4e390820296832994536874714d12c76133807100260d642ae887b04062c742c886230b6a182c31286fb037e11ec0b683b3061a10ac2924b1d8aba2c7423d8b258f0e148258ec0130aba21ec101835904ce01c41c785e507720d041db805b0a42149430b862f0dea11b4240830d037e05b40b7819712062c74590ca6513d21d945204b1d96222c065808b158eb61d644ee4b1196222c544a584e114092c5626a84db12a12c4650b8a0109d62532580ca531492283451e857d0a5e15aa43dcaff082221ea57fc52506061c9a2eac47b0df50f662da859104ce004c1d9842b0862149422d830d07b217540b6420384062994534875f14812bf629789dc95f7148423d83b9076e10c41f9845a95ef0fe421883b28127050c04980e68fc315fc62443e7878611bc1f387e10f292ba60bd82c903a12b9e2438b868d3f067c34f85c49257002c49545438b0a150a571c47b10222a542934ac58a6e11ec2b887210ce219b408f81291022149c54a84ae954f1b8436d8223040a18841224a9f8f662852542c6b70e7929de1318066927b1ad439a493986be0d8400648eb895a23ac05e49358c360f2453b492d8d5a32ba171c2e3008603f2493c927125924c63a98a66925b053422c8235125700240068848924f11640a682350015083e37186db041e0912491c00d0012002c45b491b8ec6065248bc9d90ec6285a0d6c25905ba06b2224c44907a906e60dc835f0555244e021850701fd243e23787ec884b109463d43bf8d3a16141df42898fe21cd43598560816f1c7c14480b704e9242e23d8b890a420424209805c920f121c244883a92071e7459f85050c69010617382e5008123fe27c8bf091831c5c4e148a984f222a446048fb89fe2d02460c7230e4214fc33e48bb84120802458c7250e4222a633f867c913f232c2be8b26912f177460985de911f1b0439a487b8e4e21ce19b833500b905e60bc85990b3620c20bcc64d0ca608bc35483c0816302c40bc404b8096227a198c04b066121b602588968007012c001476180961d8233ec04b0cf919b6025866c8c87012c32145f7809617da1b3c04b06cd15c602585708987012c261454580961512005c04b001500260258008801b012c006435380960d4a193c04b064d20be025882e84f3012c13c4275809609d2123c04b048d086e025821a8083012c02046478096191a02ec04b00b9074e02581d281e3012c0784053862e0c440a2805290bf012c04b8009001a002c01c85e087971ab45ab85db079602a2428c66b0ca1213602585390a6a0172410c2cb01411dae025867d0e46084c14646ef809600346254577809615742af8afa88bf1dac3b6825105050a5e56d8a83097e1bbc14b44439356068451c432f80960cba201c04b0c2e101c201850500810f06025800d18990dbe22984810a5205cc290832d824215da101c137147e1d6453141378ea61d5c4f241178116037a02fc3c108be0fb2010c2b9034217b42be817b0b52203440b8adb15061df43dd8bab0b920a4c14b8021039e09bc1398443026e080c1b7811700be0cb240cc6f70bbe2cf4405c2330375200653687f58e9e27a226ec4dd17291f9629a85268fb31d944dd47d78ca6193411781fc8fab012c0058009001a202a3e8c64d0fa21942225c04b0d4e112c32887350fa3166c3d7c22d03f91e46025853b0a7a19f4321433b80960cec39044bf834217d42e442578786139412b8105980212fa052c6f70dea052c62d40898eda1dac052810501111e0e360873c8aef050c2bb47758c1217723b4c69d13291c6e1b0835f026908fe11f86e088bb195c22e86da83bb012c0ee80408ae715cc4c7470988de262c2ac898c8dbf0e1c42f872e8d8b1d644c74675873a135c237857d172a19d43fb46a588320f5233acb45160a169438d84928c770e741e185eb151517fe23784d703c517f64c18255130117ee216841c8be70adc3b445b1938e05ec4b245a1856e0b244b1459f82920d8a2c0c499099515de04981108933012c39b84990e6515ce3ae89848ac717ac2f389fa8ac3012c0048674820f041c5134547872e2f922a1cc47179906b60d682aa873302b416583988a2b11bc26a87ed0de60f1c1e287c717c914061af85008a17158435d87328a031af439a44f789aa11bc2f383c3073a118c3ec8b9489eb08d436140eb856e135412680cd015a0554557849f01d5138e4be89fd0f262572251caa7155d1276025800b001a002443344998292191a245c2c91179118611980978096025a205c65d0cc228743538a1e80470b3c011437189ca0dc216dc24d05b5102631d8b6c87cb012c08e805c8337150c02c8546804718040cd401d803a008a1b8c2bf06e10f360188790805f00bc61243bf8be6138a1bfc69511610b6e15d851485b315fc54f42a985921262141c2c910e50a0626e83be84ff11645e042578bde21b211ec57f1151087e358888e83cf165c5e541d58b362a12013c6b7004d072e2278b98838b16c4588405582ba01520e0c093043d06de025800b0012003441d41958096002c004800d115903d604985768157012c004800d00160f82054c04b0939025e00585628097248c487804b03cd021615b8bc880970aa4487804b124e248c5f987631269020601e82d503a901fe381879d0a1101f61308359055501d612c831516e6003c0ce406597da)) (q (ReplayFast.packedGroup 6 0xf64049818116822e344004bcb8c3232e25cdc4e7142d2bbe4338aef10912e360c0809307b22e341a08b25076218a431583b70776121c006805b0a4211645cd4b8d96822eda5bcc73f0ddd2d061a08b25071e17941ac88e7111606540068009093a0edc42188370cba2da44068adb0eae1bbc31486170c5e00541e081b70e53068454743d981260d040c0823506b6089c57f852706061ca41ec4a7594ea26d415b89e694eb0af453a43d987621b8440040938302024c39083d88813299c521875f14d50f661a08b2505ea17942048b4117660f625a0c3410a4e14942438481091211c2204c34111ce0e3c402840891cf15742908813890e12240354409877e149c292800d001202a424e86f508da120439888b5116e2e8442188370bc613542978b8d08112016006800911ce0ee23adc3c3121d024e39080928cb7196c38a87131395196e4e9871714c1024e1a0818115fe149c29088050126200208ec08d0239024e5b1806d07b20ffc1fe8aff068e17941af85590406185c590806d071e196c3ad809b16822a64049809b0e0e1bec088811d056a092c08d80fd16f11d6e5cc875b10252de63798c490f8e26b450c8aaf12a51d6e5cc846f0eb627625b1cba513a21c5c52f442788de109a5a0c38100d12bfe243848900d124c65a0893114d61d045314805846a089c1d886e087b30edc1dd801111cd0ec61fd843107750d0e02c805b06850bd61f9837b076d060617a818117aa002c1d8880516f20f62402c5910b6a2bfa1ecc3b105ea06045ea800b06b62b8c1818727044e08d400983d9100218a4370843107690f661d8818115c60c0c39382f517aa002c1ad8bb687630bd40c08bd5001608b411a80a908f6004c5b185910b6a0ebc1d8864f02da2f2c54a825d04c62b8c29084d307b2047c2a5872717b2079c5eb861d0c4a140c27c825710f22c54402425793fa297c52b8a2314ca257412b89b6900b294c4bc89fb136625644028a1e97af2f5c00549318e7e24c212bc0cd04ad2f6626283d497af089c11a846916012f560a6814517112f2e23d800f095604745714bc78cb62f2c5264ba3844e08d43704b6396c62de62cd8bc296c701b40c0847b0026003c5718111023a186e02c860d90f60ed20c0c2f50026060430d85910b6a1fd457f800b021a05342928a95082607ec1d9864f0c1a187c3634aff84ce08c40fb816c8feb0d6c1ae800a8c37060413382f500260e3c2f283b906820edc02d81d515fe053400580a903ee0d6c1aa861b178e18bc31487f516ca2f245d147f596f22d8c3fa8a6496c71d045b14bcb94be19645324bc7829a002c1ad8bb70ada12045e34bc98dea2f1e39383030a4d186e0fb82670c2e165c30d816d032e2d945db4aff95fe1494086800b06b62ece5db8bad8c5220025bcc97f14da29645308a6713722de40d0880d15b62a3a0c0c013001e060437a85af07720d0402c8c630a41060617a8bb30302188c5d64bc3846a08b4327418185ea2ecc1fd83f307fa004c1c783b906822c9402c83d900b6002c11a864d03022f0c31781970f9a0d925e1c721176d2c0637082028303003c08885250016089c11a836d0ab2149c37081e708da1c840c081970c6718bc1014181953205bc2f281810c66240c5888b0113a229345328a5f0e2e19645e0cc4904aa26845dec76513552ece00983b7076616442da805908560f661ec8b25829a051429243d9801e002c0548111045a149c37c816c86db0d841af800a85eb0bd41ec836d07fa01bc23d800f102212ac08ec11d02210db617a8b2507b20db45d94bb980ae08021b6c47b00de01c41b6859104c61bea5d9c06f05ea0f64009800f076a0164088881086632de41988743146d2c961ec847b0aba2c9243dc3fd0955013652d89cd149229944bc89b30cba0c8c02644118bc6059437d43d980260f642c885b510f6104463483b3175b187c5a94b9f8b0a17125ccca0d08de287a5abca0b0b0a2822221c44312e12c7624084c895f71874400cb6d100121ee17a806f00e221ec1b44ac7938211bc4df487b87b216d42c882f500de004c00783bf0222016408f872718d218261d9861f04050f6617a807100de004c00783b9068201640888369077f157429242f584ce0efc23d8ac7077e2c7400982f50c520ed402d842b08620f6214bc9ff12fe29845368a4f144a29644dc895f078610240d080cd058a0a5c40643d988f6148422c862b17590cc654c85a9081226540bd897685eb0efc40883030e4e2c745db8811021211ec03780130aba2bec208844f076a0ff41ff862d09920d6402e815709560bd40808c55030a0cc21dfcb1d00260efc314861d076d0efe58e80131772164430f8609076610ac0ea83d910f6152c2ab872104ce1bec2368bb317322e7c53489fd14460efc52f487b963a2ee443d83d98c3e15743598b5707b12ee658e801307720edc02d84310c5a2ee40098b1d06822bec43dc87b176d2eee5348a410ec627a257dc55d0d662bea5dcc45917592ede5d98b9f14d21d245204bb3948629ac3aa8a6c975b01c45cd4b9f8e7e1d0c51f4b9b848a1b825ccca390e9229525c3ca4d11e224dc52b897d136e266c010c24d00412dd62cb86fa96e7294c1e189fa963b2c745b68721100320045324a999532291c2c28a4496db2d8c3a0875914852d8e533874513c92d5e2c882670d11) (ReplayFast.packedGroup 6 0x89c54c86e1178e18344e88a4d14ca2844511846f178102c60908145022101360c0804d016602c42d78bc3060204dc1d4847b17aa0cdc1858c1300d62edc30e860b0d8e1c34327433788f60c2c398864f06121bea185c47b17120c2c57a430198a60cd419b830100ba10ac3294137816204dc1d98623176d0ece1d980b3009a02c42d78bc3026e2fe439f84590fa22eda1d9c137009a02c42d785b501662b9c1d9841317f231a45ff4137816216bc059804d026e1cc439f864f0a361c361848af4826f02cc1ae804d016216bc5e185b503022b9c2c183b300d6219c2098bf918d2187c09b86ee86070cbc14640b181661d4c23d80b10e4e0cd419b830318d60172058c7af0ea62f5405987410162304c02681810bca1c341d0884910ce32ec5db470d97aa304c2a5847b068e31c439f85270d261164493830d001a1274386865310822edc2bd8593036e1cbc4308777165e2e3449147af8ea62f543a080b1009a1cc42ae819514f21c845d0861b8eba1272058c7410ea62f5423d80b3009a0604038823506b60d5430d873f18e20ff41f980b10956045c575856c8e831d4c5ea847b016601340c08ae70b062e24290806900d60c0c6388727093a1ebc4248741002a18a45bc47af83020134059858315ce01a40358bd517120c0c393849d121607d423d85210f5e192439947af8c9e1a9c3064753816601340c08341164a2d0c1d9861b0e7e1cc422c800d0ea62f2432983010e4d1d4e1db806b176e18a430b86c68e7f193432886f5061a149a30dc23514f201a21d9c5210a4a1bd4186865281671c8405983b3075206045ea804d0b5e2f0c30d827f0012219c39f8bb70c3a2db239fc3b317aa013405985af178606041d4861b04fe0024398864f08622e840fe82050dc232ca30dc47b17862e24290861b0222105c02b811f0f5e1c9c32788670ea6212439f88550fa3187459c47538c36148420b86a70c6700543ac8ba08767013405985af178606041d9814d04fe003400483a70c46187c00a86330e421272319c14d00121d4c37743b3809a02cc2d78bc303022b9c1d386230c3e0ecc30d87210721186e2448a9300110ece0a280670912148a1c8c867072221521d3cbf9074e0eca059c72101660604026880517aa11ec0c9861b002200244088459023a21ec319461b81660604026880517aa1f4423d87d707fa0e8430d84708faf31c4293811100b2015c57c87d68fa302cc0c0804d100a2f5423d8a81093a0604026880517aa02cc23d8a81001a00240c98731174218cc3e88cb510a91f460068be48c672a743e883b4832711ec290852318e2047443d40b383020134402847b046a0bdc53c8a9d082601a41fe83fb095602d4113822d046a1c8437080b30c66064a402c341164a0bdc40288130a4209fc22c8b4f0fa3016c3e8480586822014006852707721bd41d3c05b0fad0bde11a8be10fa10136390804d05ee16bc1d3847b15c6137e18586fa874f060402685b505ee0e9c5ee8b470c3a188c5fc88011686239c0ca800d09be12725a3c18105ee2d1c5db486f8b062fd21d3c071045a089c57f8a951686149c034830302120e9c4374c13801211445a1c48916852d1e5ee835b168e1574603c577032a1d5c24e4b4786b62f742c18b4711ce065424e87570ddd300626884c909fa0702456c8ad13a6298450989ff133a2964512824f0b0a0f9a5ffc61f126122b64568a1297f310ac1be83b297eb2d1c2904bf3934e21ac4b64be78dde2f963aa8ba085ef1c8417b40b3816a02cc19f886f842e017217bc2f7009a2bec43748ad93fe135c512486f85ee2eda3d5c7ab10dd0bde02685af03020bdc1d4847b15c62b1437d809911590bde5ee804d0b6a16bc0c082f70a96157439885590e422a5405486310bc62f9430e862317ce1bec2938099023a2dec02c811f18d224e4135828f04af0bb412b4be7890e1224306886697cb0bdc02685af0e622f742ae8431152a1c840c08be50df6149c04c8be704d60d7c49c849d17421d542bb4be78b5e301c1b18b01844e2c025f2c487091222b64568bdb10cd2f760378a9516490bde0c082f717ba121c2448aff00ce0d8a5eec5230a42051454a8bd780e20d8a17bc04d0b6a16bc0c0836117ae1be42438489006e00cc01a8b47055e149408e811100b2047c08d83b318d20a341fe862701fa0bda5ebc6fb0a46148404c8b4681271d0c42e404d812611ec026818115c6043c5a3852106061c9c1858bd517ae2f741b58069070217525f1c69d0e5d2f761ad88e7001a12740ca8bdb8eba21725ebc35908f62edc37d838108e22e3627c843e968f2a541be806a809b1c840264b4184b20a2a2d8c5b113052c565a38c2c8ed31da44c946c587862a2a30dc557001a002421f404d809a186c400463187e60f6230dc09317aa01341b484b1844e08d403883a487b30dec1ea43a588621b82026c09308f606045718145023a0f642a5855d0e6215640548431009a0034004861b022101360a2811d044e0d7c370804d06f60e841d283810bc618c4258850304af095c306cb1513ca1d7451e404d871e1794034809904061bec255809b0af60ff4380861911a601344e88a4d14be27a44cd897d0c1a2992026c6c5162a0132362c6c5132d18364fe865915b110c61fd843108d10f660498ae3028a047423d852108560df430640938e42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c28d838106fa03f40268437077618a417a81c900ae226c2a441c9848e20020c2c0fd012a013421b830d030a0d542d785b50c161894634847b109a072417f4355830a013421b80fd061a025464283b9076a14dc42683fb10020d6c1ae837307fe095e004824997422fbc0ca4185809a10dc07e830d012a06142d785b50c4a31a423d8537109a20040e4c35b0492095c37d4185809a10dc07e830d012a0be41c783b9076a11ec2538537109a18bc30b818510020d643068b86830b096c181818503910c3630e8629076903f604a804d01fa039c1d24217845a089c10b42f5890e0ebc1d8417786aa09840bb420387020df42438653178629e41868529029a0bd207ec04d012a137c07e8202875f0d6c2ae800c81fb01341d780fd012a013426fc89b048d0ec626f852881fb025407e837d06f60ec45db845b86b60d74006855d0d66116a28dc14d0a35102661c8a1881fb013407e83af8a6e0e961b48bba86e7157435d883486d30da44f3875d147d0da63aa875713b90c262ac8b1c8607096c18142ff978607d43278653082e1b1a13fc1490ac103f60268aa9156e187c07e809484af0c2417f821681fb2aa410180e7848e0cd42b840b38ab2095a04ac04d086e02cc2d785b501ce2f0c04a827f01fa18743eb8c6884ff004c09b827f029a00320efc4a110c903f604a80b3009a1c9c07e40338066077a07ecab70c3e060204ac0e7016616bc5e185b5009a10dc1028137012a1874312862318d2010c23d84a7094214dc37d837306d20d8c2cf813f01fa331a1d1c9c50fb227321b4c36906c50dce1b0873f0ba9081628887310c99025602680e7026e025405985af17860dcc23d83af0a6e21341d18409040a1884101420581ce02cc2d786390d4e19343278417040a0e92204c5af0d72183c55286b70c6201442f143a397860d8437d873f04ca31943778763174104de243813686e70254059804d0bca2adc313861f0a560dca1b4c6fb0ad2097c033409581ce02cc2d78bc3009a120437d813704ae128442684cb029202541ff8034826f004420c813684af2adc43283f31639039e059825701ce0a6e30e818183020a6c51e874f13b90a6e3a6828f8ea227920c0ca4314ce1d944f540e784ae06040a6836904ae039c0c0814d0aae00342188ba308120a3c531874d147d0a3e3a5874713c9095e05980e707520e8c1bd8013002206040a6804d0a1e152c2da85af086e1564398855d0df624e4054800d086209ac2f18ba300061524095812d051e095c10140e7809a02cc386853701ce2bec073804d0e4e1c32073c04d0e1a14dc25084a70a7202cc1d781810a1e16bc2ac855d08621fac312870700861bec14d814d0282039c1b147eb840605345d180091742246c377470d8302013428780b30b6a16bc21b852b0bca2adc4328c6907e6189c30f87eb12620d9438682f68fd714ac2ac837385ee080a0c0c04d0302004424383728f5f283c4e78a5d144229544cc846f0f6616141278c8a854f04ac096828c8303013415381810f5e1f5e29b88008f5f060402682a70a6e02cc30e8bb6830301341538539016611ec2d7851b0df630340c04787938203344a242a7816616d42d7804d0bca2adc43283f30c4e187c21b8c690a562c7415382f794e20e3c00183a105ee18ce51f8a630eca279a17bc917059a0bda1d0ca0d140a1d944eb42f78fd61eca153c43718d2080a0c0c5290f0e2a52059c04d016606040a6851105ee0a9c53c82f588b20032153c0b3009a060428882f7029a0bd442683ff0a6e10dc1da82a7100214dc0a6855d0c650c06659849c854f18a45db814d0aba0a9c1b142f5886e2aa45a7801304fe00320c0c04d03020c0429b82f5074220021ffc1f30016166c44e43a18a6e18a45db42f5809a02cc0c083010742129c1ff83fd05ea1eba319c49d001218ca3d7c53708f61ebc3eb862f0e6608d41b1859f0e0e04fc0a280fd05e214a42b4864911b2019a3ebc53704051f46191831f13091ebe1b0835f0e661aec2eac60d09390bd65af80b2854f0d841af849d00122f9a0c0c43703020eea059c2f50fa205341b4804d05ea02cc29b8801009a10dc64280b308f612843d784cd05ea18a457c85d5054e0d923e8c2f5009a02cc29b87af175a013421b80b3030311ec638818107691d163a28a410ea227a23a2c7450e8627723d7c04d01660bd4393c537176d0bd602680b30a6e10dc17a814d0e62157421887270f5e0034004849d00162e8465a83b48f5f089c37087538c1a2c82073c6fb01ce236404a874081cf01a4073825d0e8303f417847278aba1cc40a68b01180d0bd6059847b009a0bd4008837386fa04da17ac0b308f6146c0268539086e0ed417a872706e6185c39984530a52026c088473f84c60994035437386c60dcc39986bf08a6130409b47278a362a5400481368a3701bc0a28a950a510dce37d826304ca31941b9885c85eb08d439940b3809a10dc1a082f515522d3c1dd8011090e0ff405880b30a3614a21b4c56d00e20da228dc51b029a121c1b4814d00e215b41b2870d8d120a9c266451b890e004c008855d12720ece39183378cfa2fea059c04d086e0eec5a78aa907620bd41a0838f01662eca185c25518910c061a08aa9090e06060088137816214a2059cb63002202c424385e50a52053439885590aba02a400689390bc6) (ReplayFast.packedGroup 6 0x7340e041fb8c3a18a46388b430127219c049884883eb26c450e82db12ad07962f2861d0c52184441b884110761cd432e83c30d262a2a0eac43f08e1064602680b3016a06440e0cb4315dd06460ea804d016602d40a3802908a20704638861703221bea0eac04d016602d40a380290b5e182c0f2819115e9073628f831304d22bba05ac1d50a3e02d20e0c6f70a3e192a0c8c269060a01a45c540b584ce02d20bcc55f04d2043c1a68c12828f02cc5a9886d0749050e0868318810709a437d404784ce2dd2014c0b305f2006c026838f0dea1be423d84890286051c0bc83b7068218a4317819103aa0dac41f8037006a20dc014804700d6019c483801510620acc4458083004106463908190836324ec47a8a4f12fe267401089b8832311ec0a1819102f217320c8c14308f605e41db862f0c520ee402d8147003601341c78721032e11ec24484810df21bd42f28191036105e623d8143028e122424086f90dea02cc026838f0bca1874312862317f205e40ea864d116a00dc4208035120e22dc00a88310d26135c15983c310ba228423181a10ad105e6390814308f6051c311861d003601342f28179100218742da86f90dea064639b87350aba2f3c36141798912120437c846d107e00dc420803510ce241c45b801510860acc1e1870f114209342a141478c16185c1db41438e4201340598bb709121be439b81cd0a3a2b040e440fd87f6269a05ac1fb0631006e059804d04b6051c00d8437094e2134197869b0605006e0a3847b0166096c026838f0bca2d9417a828d00360ff425284f90e0231c41da82ff05161bec5a18c5900b605840c8884100d220dc433806b116e11c430c862b036e1cd400a83c30d261984545401b8166051c23d82f5051a2d9412d838f0bca12ac56e80b50036185c30886190df62dd400a88310b26210441b886710ba20f4330846309e62c545b4401b828e11ec25580b515ba02cc17a828d04b601340fa8c71076a0bfc3f2801b028603f423841438aae0f5c0a181c1099903f617a838f0166051c5b2847b051a2b7402684ab03ea0bfc638801b03aa200431580b50bca1aa45958745052d006e2a5847b18b212ac05a8add16ca096c2f286d90aba1bec0a1857b01fa210441b886710ba20ec41e88b70b3a224c27983c317a61fdc3fd8b451572006c25f80150c5605e207ecb6503aa03f43a941f581760a3412d83ab065e017418886fb03e207d42ce428d84b60a1e2d786fa842f096c37d41478166096c02685e5028e14ac21b81df15522adc19785b507e6189c311861f17be0a3414382a7021e144c05f80f3042e133c17b414781662d940a383b70eaa0bd20d8c8b5107620dc00a886710ba22dc2be866109aa173c0d841cd839a21520a3c0b316ca1d3417a414396560b840a1814685eb02cc5b283a4842f16d412d83ad065e0c0c1888bdf07ca07c41c840b386e6085c05941fd918a24244e38965139200844cf40b385ea02cc0fe861110011aa60a180e083fb02cc3a7847b06e60bd43f58629061a31c402c805b086e20d427c85210a4e31645bd856d001e026c03886a903f920d623d82ab095507f60fe86508fd70bd4400474f86e60bd405985cd975a0eda1b9c373158a0dcc0598623156e1c821b9c0b315f60bd6059804d0e9e0dcc305861718e20ed41db8059086e11ec17a86fb0b9a1cd23a7c0b309861c8439184371552091c10885af18d10dce059804d06e61d3c3f54811938a1d744dd4805948a25d44f088cb13251fae3a9847b0c520c3439b8c7100b21f9439a855f0aba1ad40c947d784b20b845a086fb02c2234a3abc7b11506059a1b9c0b306e60edc3aac6290ea50e9e0bd846f09aa15aa1b9c0b3009a16bc2da861d0c4631a455b8bf900b20bd437d87370e6a157c2ae83a706e61b0a3a7c0b30e9b18743a94747983627bc5cd8a0087030e04511473f94ca14bc51e4631851a0a1c17680be85eb1be42938c59181902ce17a8631074a14dc55b861f03020bd431883a50a6e2adc30f86270a56179405982f682cf06840b346d986121b6422b83d68e4f025c2b082b08e1b11541eb46c7987e274a35cc9d1138a14bc4df41438296050c29246399882284a0f2c41703c90b7612c82dd050d18c639083a48c1f148c293855d152917f651c8b2f13e5175650d8bb512a9172e5028a17131e2cb44a84569978a172a26ecaa70c9d12c61e184be88b727044d389d906922fca1fdc9a3172a26ba1d8c2550fd90ebe5048a01140a13744f643a78df22f3c57f4381942e14bc500437397f20e9c005836b8c9a08bc329401b8cc2006a0bfc17f02d907be35e81ef0c9d0d56085806684cb099453b418588de312209ec18515c604f425542bd93760d3c4cf41f38b3607cc32942ab8a4204f429341b3901e17f20a3c2ad055600d40d98560827b051c08e4103857a29d44c040ff8206235c09e80fe85ff31c41da84370a410bd61d282178e42080e29b8aa8839315742af8c068327002408841858a42064c0378a9481fb167449e800a812b0d244ef404d809a025407e8185090e0df41c082030a360bfc2da861d09b20bd40e4836b042e0cd440042ff812a061410184870a360e041be804d05fe14dc1aa82f510010d5604a8185090e0e0426c82030a360dec1be835509620daa1aac35b08b60ebc399844d00190bfe04a81850406)) (q (ReplayFast.packedGroup 6 0x265a1aac06f00da1b0a0f9c52903e60d5228fc58507350dbe22b836e800300043b7451d8b0a2e02158c2b10e6d109e39b8235084d0ac611a8481081e0ac4323836f0ac1076639380d504b20762252cb99094a26ca289c9d11422288c4db846f04aa1e2a1fbc2470a7608341fb450f894e1cd2278c3c307f913b61af873687fb059c55d84be852f0d740338489052d0f962c686a70cd20f941fe84dc89d30a1420e8cc4828326fc0a08beb1349051e5048141028d04765c48ca7028a047202ac58d1786193c02a85bc861b105c18644cf845a21442888b92896f02d425389b5068e09fc1be85e516be10fc29582471666266453a8a7114aa15f45108a0f08de273c12a8a5d0e2e0e1c40d87f70f7e24cc47688a70f5e11142a3432384aa0c8c59144a786c20d7c17a817887371c5c1cd44a584aa0e1a163c8451506212c55c8847058e068412a84b680ef24a403b89108873002c006883684ff156413f843888e311c44fa448f8022107213fc48107e60ac417a87370d6a09fa238ca45140e006c50c43fb848e1a041fd444b8d261ad40db800b00120034491884101ce20da221c06f00e21acc1b1873a850b064c0068284887f1ccc3698720887312042ac83f305ea1cdc35a840f016510c617a84308613134c5388309090215642c044318e661cdc35a842786c21272207c559029205142078528882725cc4ef81671359103e158810486630d6c198806887fb2d7c2ae846887cb016402d83e487f7091c29d824307ef11a437040bb80ae02ea1f9c5590e650f9602e841308950f5e053801c85a30b4420743c18a6e11ec3928721066619f421c842f0556329a1ddc57d077503c60e9853d01e21c921ddcad5003a16921dbc10f00d50eb638a8c0487571064034433b8f220cea186c8c3061904ce5d4876d10061e042aa803f02650e9e3708c510ca10d1612687130afa05ec15c8b9d068a206a1cdc24f0f150e46290839b0a490dfe5878acc86fb14dc13c8b930e4209d4417811f15c6329a1bcc46f13490dce0068ba086d70c9c3558be0868b2d145a5848f070d020e2608082868311ec25443379382093c4c5407b938a093c4c7407780f601dc48c83c307d90cd61ce89d68663166c1338544852f09a414b430d909a242a17bc0090781081e0cf86a11755062e103818a856313441fb84ca82730bdc4268c6c817711ec05d82b0826704e409940018b120002099c13301dd0c162d9800285ef21345c442f58aba29f2171c26916e10ac642684ae852f043c2c18c8f062614a4426812d085a15220bcc0090ddd043613088e0820b072c26840b3801a1584296402982f213a4014404d97be0c5c11681fe802b121c006810d0a51000e001804d0e6e005408280b3086e0bd2059c0b5009a02ca146c34b0d8d0a1e4b68a1b143a269c0d08b9e847f01a436141f7940a118c4f641e5940a25c451d8427135505064b581a113490416001804d0e6e0a32073c57d165d02ce39b8003802a10dc05981e501ce0bdc2ac800281cf182c30b83ba8007005421b80b303ca0a5c289850f0a5601341c785e505ee15742af8735020a2d3c1dd83b907fa18bc0088013001a1d4c35e824700061c8c54c86fb0e0e039c1d0831b066e092c15a82e7047e0c141158765128e32544c2410585ee15742af804d002a02cc39a84610d2610dc0f282970a26143c2a5838f0bca16bc2da8623050e31a43a3824b0022004c00686bd0ea6091c29e80030e46039c0a083a101860c6c19b81f706060ac406382e30eca27644ea810513c10b8e50b89f3020a28e2158c2b1056a1c0417183050eca27644ea894713c211bc1bf4305942e263c64a8950860728ec3b289e283ef07dc50f42f7802a10dc05981e505eb060414bc61d0c520eea0f2c0150a6e02cc21b804d051a1d4c0f2830c851b005429b81cc847f287450f8a1912da286c4c58659117908ae4bc8a0d149228f41d38996820b207c1e1810483ef296c5298b9916e632aa0f8c9bd12d227dc4d1816713a907b6117822b0bc502ce05981d483bf15742af888f0019075631981c995121d8c3af89e4816702cc05a40e7866a07b2059c015074a091c059855d0abe10c400686b5047d02ce00a804d016607240738202839310dc0e486090771072628981df0a1e21340ea8c8f04d207220eac26703e20c620e4c0690392075200ac015090e0df4390852103ee1d4a145ca0d143e26cc16d895883f707ec5b3899483f72d9c615897683ef1c8400a804d039a07962ae855f0e6a1ad400641cd8e8a29b4521875d13d5070626b84db129106464fa8a0714321d6c522417993da13c45024147934a2ec44a54095812a271a05ac0b514d6279c3a88a3e816b02d43a5874913b902d6521876313d5024e4c4817b12d500a627689f2803711bc5ca4015809a00a40a38721002a1484215830d0e6e200200ac0b3028e1c84014804d071e02d43bf8b4318b2006c2ae8559002a002c3f88752802b210c433885d116e1d640f2801480371c8440080b30052051c1c7801b0e4202d43bf8b430126099c5ba85270212316402685e50c3a18a4315830d00b605e41a2831082f30be40fb816b001613642ab8b870662203456d817914b227fc51283c306f105e63a18a3b08862e1451c40b5809a02cc05a819102f21cd442e88670d4e32ca0c8c04d016602d40a381fb0322) (ReplayFast.packedGroup 6 0x10fe39b8361046a1aec49c836d04ad0e4655484870221030e16e811d005203643998737046a18a40228b5f0da629f4021843f0e4614ec29e831b07220d8c2cf813f028a12cc06180fb0e021d0207dc70701f61422259c011091216d4294439195321c6c1b0893906da0a142b087d5001222d437c819d049e20dc4208831056a1dca16ec0d9023a1cdc399869d067613d4229829b0a76072c33e839105ba19021c8c11d0052036434e833b0e661cdc27a84530536072c481864105c201d214dc7370e42145c1c841cb8a76091c33e82130e450366014829b01b106162b884430cf90366014870f005212cc014857501b21a840d9811d0c6a072c0c2853d09fa1bbc13a872306361d2c5048a590e9228e23a5c6ef036615f4355874b0e921d364ce89ff12fe008c4af474b92e227cc4c789dd11ee1dca3a4c75113aa259c4c28023128d15d601485750e1f18ac0c04575805212cc2ba870e8e8b225449089f30232285a06cc0d90d960602147c5051811036601480d90c56299c1478a3c81b30364387ca59099727843a88a3881b300a438780d9096718a40c040d98052036424086a1023a18d40c283670a7a09d4391831b0dde15f435586c5096626744ff897f12be093c26544b389661c9c3a286b916fd1d163a28971131e27744a882d50ee51d163a88967130a008c607473b9916124a393c07b049e1d444c2470f8d4200a42ba8629139a299c524899712f22e6438a857d049e1e2c3d888cb13c915d608e86350d421794377870f0e4e1c941b38721063611b432b86770aea1b164e989c50ea226ea2bac65b0d561cb41ce86c5115a15d4521472d92d2261c15489d48d8b15f41ce85c50d8a312412787688e4f1bbc295853d0cee09d45f4470f8dde19ac5c987230a560c6c33b46ef949e1b664ef8751146d19de3a3857d0d56161c33b8ac7137a16c436c4587933a27fc4bf86390b0d1b661ce856a8cef19dc4f986b98ea2275233bc57d073a17143d9860707861fa439686768d57284c354ca050ea2275a1c8cb2507211a8608e81810d3b2ccc12388b08d370a1c55d8bf28d33311c597440f8902103a341c75d146d198e1ce8c4883971204291852103963002330ca1f141a29242ff89fa8ca3284c5128b0912bd192e50f8a0d16122562163c777058e0a1a320c7370e66105427a45c395c2170a207c737065a1ccc207850b046a02ca31bc39d13fd0466237839d09ae039c362881b0cca198c08c462d86c211842b08ae486170e741854439801210e2252c979136612944f287bf02cd04763a980ff823a2d7c0e640b981720bb428180fe8c43309c40d45fd8f62232a2e2c96d13b2262c29cc2c9049e1dca299c7fd0f29132e167877282b7056c01b418589020614265411d823a0732276c54f0c0d132612783fb863a1dca08ccb050f66046424b41858992072c0d4415393f21a744ff411d805218ac30e86290bca1cdc13f82f50e661a4c35a86d30006054c23d811d0a6a14e41428361028a14a420684e907f627045118185050d13a651c8a5708631d744f043fb95320fec20542c78ef61ddc163440b93a227f44be89e909e226da1fdca9907f6206c0c2878f139620944e343fb8bfa2cbc1c0c75d13a9061640d88230f1e1f1c2d788250825054e01487330d6a1cdc17a827f0c56187431485e502a610c4320836106da24e40048bda82a71d1c34981850702054a0c2c1850e8e2a645b183fb0de2102c4e589bf13a226f44e386b90cba078a205c1c904aa26dc4d689a317a20e74362418595322d8c4e48a51030a295a0a9c69313de288c5008a19050e102c1ce815310350fee166846f03922b1a166c7890de62ae43e382c7965e07c20e4c9d713da2694278896a805302d4014810396be18cc5af81c8811309542be846f0f121bcc6248ab9073e0e5c2e185c50d320f1c0d28ac3011229ea014c1d5074a02d4274861f02060e9425b84e90c3e2a6405a827f14e200a42f283fb087e245c1238b33059a06cc37f884716960de4163880486f327143b189ba858f211454188470b5e1c5c1638379070d13a605a83a5096e00a431b83050ae219e4221872114fa14f41238469041a084437085bd0d6a1bd42c784e90e6d12de23d853706cd00a6014862d03a900a601481d4865b1ccc196873688871a0c29d872080530e9405a86210052040e52584b70e6d00a605a802907f6040c51c876313c10fee276864114fa1cdc3b1836112722e82081c0b504fe245c05a83a50c422a642f2843f0886091c1fd8b330d26040c37f884b157217f4597876313a90b1e12a8847058e32241c34119823214ca0c2ca451412286c4fb8185135d1906276873705ea0d840ca41858cba0e7412a8184865b0dbc27a41a98a420cb4294417f835205fc45d8a9087af02bc1eb4627819e029c648451f94a62e6452d851f132d18264ba89770b0a25ac4b6897712c211bc1cd45cf93ae261455089468b9b27144df898313760e644a245b588a610722d9c9e51366059c4bc45af94a2278c4d8816712ed167602c841c8b37287455789568b1328ec0aa89568b07004c2c78bfa847f12242438813047d10560378bd6822301bc0088415022214a22c0c5250c821c822b4c72103a61904292811f0e4915564d589a51302199c4a14549932215f44c94547832a0d244454545920a0072296c9e5063a))) (q (q (ReplayFast.packedGroup 6 0x2ca044c7530052022438181cd077f1ccc39b82f50d6a02ca15dc2bb0bea17bc4bc42bb93f617c44b441879356059c4b8416f885e16da048c0ad0576128a044c1cd012202240b78b210e661ad43598427025e12720b7c1cd012227a452b8a41011200a43a989d113360c745118a1116be1ccc3818b6314be1ad435984270e6e1c142c2849d136e144c1a382b5028a1ec40758691064a25740b786f5090e14141ef4091812204fe2188a3881230734014813f01221c0c3f18508812320440c3875300521e740484187902204fc04483bf0ea61f4438881b300522d7c39986b50d661cdc382836305de051419286f508da12242438b8300ce0f7c0c382450dca195c33d83890a561c7442b877b0f1a16142d743bf827e02242848cc6867f0bbc382413f839a04fc3a9423f887e1cca0dfc4150e79060e4a38349128504fe04480290e661c0c35a86b30a0a1cdc1a38091137e27144e089bb0faa25141b0812f133e03ac4c140918e6e1ccc35986b5012224e41b0823f1741024639b808900521c1438184d30e661acc35a8b5f06c604fc0a28315012204be39b80290e0a1ccc35986b516be03740df812f0dea1be4244848700ce062410d8bb902d904be0a2851b0a4614a4216841d0b1e1bec13d85ba81232d8c19f87d105e20c9437a8489090e02440338183043616e42dd812f0cae0e3c295871d10b62c4c2368492864b148c294842d083a12cc2c14315940a1d744eb41c989ae11bc2be81c8861f095416087708383286c0e08a1b132625d44aa89f708de0b3e16787a28393311c0e44131856e0aec4a3408981121d4a082c9f70a0a2552044c1cd0e6e0bd439986b500521c0c05984d30e0a0ad41a38b5f15322d8c04489d114ae284452689e9084e288c4db846f04aa1e243798ab90f8e0724557816709c502260e6873705ea1ccc35a80290e0602cc38282b5068e1a4c5af8a9916c6041417082eb06c604c40448a05138a28e44ee8a17135625c423782dd84aa32640b3408988622a645b182dd0eba26ec4ef89d71102243446489e313b226844b3852f0cba17b438e832501110b7642b88530ef61ddc22d814108de1e2c158899f12ca20742f689c6856309540adc75d134104160e6873705ea1ccc35a80290e0602cc2698705056a2d7c54c8b63020a28dc50289c51472277451d807b142e263c3e8865d08de0aa43c589710fd2214c3d882ef0b961c742488270820b073439b82f50e661ad4014870301661a4c5af8a9916c6056c15840b3890213ec05981450292041429442b196c61d744eb852f03ed056e0ad8361047f1d740ca415b90ae06cc1b1815b0f1a0514206846d0a5107de4dd89df13c61f443c2415b90ae21643c6882702b611bc50c88251439056e50388251415030612c8489090e03040ad8314839311bc2be878915620e742f580e707ce1694349845c835326e44d189a709da26b20cec9bf140e28042be81c882ff28dc5028a43131e25c451d89ab023b17b41a240d9887610cc37240b18a121c0a019c5f512e500a6014811d0986047401480d90066187405880fb888615c439b873306ce1c8424386710cda16d427a811f077d02c601480330c46187406c840f0e8e04742b8831b030a189418287370e661a4c2f2852b048e1c7c1088673114a16f427a8641047e15ec37b8453052206a40ce82b505ce15d407d80b10cb1030e0fb8a1681631d1c05880c3138a05fc50b40c3818605fc0fbc76513b105fe127846f161225244ab87170d31030e4e08965137a030c4a240b18e8e27b44b58a0103ee252c1e180b081f7264c4b0898b130e263c46e80c38786118c058c03d0b8500ce16e811d005203643998737046a0d1c34987190bca030c317862b081e1d1c01981b30c820d8c2cf813f028a1604295853d0c860c6c058817f14a6282452289af1472286c4fb89e101d60adc61e839d08c6255404f83e905de03ec3f7803b0fbe0fba0bfc74702fe0e84039c07313be1d9451b40738e8a1d944ea807313b105fe51e8a1f13f62834524839d01ce2c6c1f440b18e8e264c4cb89891322262c4c3898f00e711bc1e18463061d00ce014862b023a1ccc01987210e4a10d410a85690d1500ce01482e5023a1cdc1b0862b0e6608d429d8247006613d404d8453016214a437a86f902fe08fa019c2470a7a08d435d813703a6190c1ff8097001201cc10880328407264c4c48991131617fc4c340c385ba047401480d90e661cdc11a80c30c6a0ac43a081b30c820d8c0a285b30b0214ac29e86430636080c43c850507b62c1c3b283a1080b285c584895087b7277c4ec89a113ae259c4ee894702f611bc15c882c8407047401480d901861d0432087370e6608d41b181450b0204dc1018635056210541ed853b08d60b742d981b30d26179438382b5074221c432c840500761d2c3b28a37138a25c450b89ab0afa2b44465846f164d16062c0873283e707cc37a86528e97277c4d089670afa06840bd81d1159e20722d9c979139a294c524899713ca2c342d9474181b204740148733018618d415882dd0e6e0a3c21f84f508a60a6c295853b013602c4294846d0aea122e18188710cb2122c387c7d91389196651c876513c1122e12786d30eca0c7451b89710cb2122a369c24f0d431c5c4ef88e512cd15d64bc89cd132e279429682c9049e192a04dc09b0965) (ReplayFast.packedGroup 6 0x195c154860881430c741278b91119624fa040cb930cd61a9c12382430db900fe212854b13ae284404d8a070d5615742af803f03920cfc4f6896b16d6232c56c87b70cae2ae4390872308960fda01fc09b140e281450089d704da2c444a5803f0a1227b438183c30bd618ac4b5809311962b6401e87b70cae2ca43ef8ab901020fb42258237184100fe4eb894b02aa0b2c04d8a07063a23444448a01049e0f74314843112d62ad44d280fb065a1efc3e28b4b0f3e1ff4050826f01de2ed40ba803f08ea1f02218c8cb05521ee432b88090e421c8c29582470af20834611409b8c3a026c381433f8c560cfa212c4250c1910be23983ba884f0044009826a884b2044388824f0a960c54202846f0f160e1c3f487b10fee006c212840f0702072631481c887030e044f9442584da1f441278b9115fa324a208cc3707c9103e4a8875d128d101650b875d13b10b6616c8401904e1e220f4c0af0a6212520bec66502fa2b52067c26d03d201044e780b513ce29c451f8a0f16be033a09ec47b027907de5d281f683b306b40ec43ef8cd20fba1fdc5eb0ce9030624080c081cf17ac07342e98be21ca2003c2cb000d04662fc8118827b04f425441d985d207621f7c58d09b90f9e26b842483e713540f9404d84b601321efc59708210f6e23785d08797016c3b543b984b620e21d9c2350c59081e2f68206859f13bc16743998b0a1a7a1cac4eb07310e46009881886d7184c1e5436780ae0daa00dc4d700350cc635e8330826f04dc573434b8bd21bfa1a0c47b0fc90a3617c828c856714dc1a0429b84da29d211fc45517b1012e10a804a84131d9453141f3815e14c461e41e9808218ca0d2c379139d03461b08284819f01044cc8a5514ba161438b824f144211bc3c687cb070e1efc1cd87b10fd20c7449988ed114e07a453a89b506520d2406888830be6145406782fb034a068c2a6856f03d60e520f4c4a70e6d07862ea89ae81f728044eb894b061e2692044c42f0d1501ce1ce81f080e31d34527404180820604020808900521a74038866b17261c8c29581d30636131c07d80e10fc61c1415a80730d8907763a889d280e70244127807281f7163416640e19726074c0e48b930cd61c8c123869d0366074c263820d04220c6c29580e1012201cc2d083da81c31b9407082b500e50386385840103d101c604480290e06026c0388481098e074c1b3409b8ae219e416687210b1e091c108820d0b7e2bdc37240718082022401480710e0a0ad43f1869d01f614ac29d853d048e09d4391831b041a1b7442786c9013601b411a823301c20acc12580738d56024432884050ea22764584894680e30224014807300e207240e940718e420d9c39282750cfe121c08f87050a4a0e2417785b500e2111c10741d38a7614f412382750e46083405941c98a0a1c0a0bfc17f147101ce044869d005201cc24084c70e0a0d9c178853b0a7a091c121827501671b94427846880e7022434e81b3008200a4059828d00e615c433c8721048e1c0c10682110a121b941fc85be80e72c4434e86fd01f614ac29e824704ea1c8c18d820d042201cc36e884f0d9208cc0f082b50d560244190865108de06764ec8751142d03ee39083670e4a09d433f8487023e1c1438183b90a4a0e242848b5b089e111c0ee8406816726fc4e289c1158e26ec4e98945133e153c2e8407381220f6c2d0807306961942048c98f130a1d444ce40738d562c441ed85a10ca20c843a8846f142d010604480290e0a0724020833b05c21902020c1c900e608fc04487370e6601cc1b0864700521c1402082e50fc61c0c0e480b309ea14242268407071e02442b8844301f61c7c29585f70aea15ec061870f0e06134c1d0830310f211bc38b824f0e7502463998453053614f41c84073811200a438181c90166134c38282b50e661cdc11a83470d261c641d98363028a1604295853b0a7a091c09b864303a60c6c10481f30c9217dc04882ef0a0a16cc0ce860500e61962048c1b3074221e432580c301222c244a14091874202444a3864b01221d944a843b38c82072604487330e6e08d4014804516be1a7417a81c90e0a0ad43f1871b12720d841b68923110e00240ca87d5036e005c45a846f015a210c18e858504e20c961cd87b08393022434e8b5f008a00a438184d30e0a0ad43998737046a0d1c34987190dfa06cc1b18145064a1bd423682cd03920fbc190ca99064226944d08981128626c418e83e886432a641ef83b3064227641f389468767262c4a0899507662aba190ca9900320c741fd8091064225521fdc31d143a25341f4c39b0f622e42190c0910c4e254447c88b912ae254c38b839b0a2a1fa43d8856f06421a4400e83e887bf28044c4894b07be282a0e4c2b505de14140ce81c91212272446289c71306267c4b28021073a26f2166c4430cf217da0e4c1b3153206740e482cd135a26044b183fb134507264f089df13b2278c4ea871703910b3654c81b3081e264c4c589950e2e0b32207ca9903660c741ff871707361bcc3d887c717e60b3440243ff948e27e43b98976859b0b343798b6b0f8e059c4b9419d833a28221f7c9bf138a27044dd8983128a03ac4cf43e793c60f7e41583b38e2e3262196c79b14010c9617a8b5f06ce14a4192853b0a7a026c20e827500260e2c1d940b38e660cb439b850b0d7a)) (q (ReplayFast.packedGroup 6 0x2204464890d1342095428a424384861d744d580e5147508de2058a22841306840668b4d0a2907be4c789850eba266a067c03f13120c54508869d074100fe01f8a550412161452e857d149615ec06780b50aee0e9433881ef048e1c82104c03f141e28fc51089cf13ce033c52a80b50eba29a4104857713ce093c4768933114e152c35a850f136a0a6c1a485150e2e2974102c4cf127907d63178702837b27ac5c8895e80ab277c5c88952807f033c01f8055147207d44f081bd03f6068a0fac4e900ab01540c080550afa073404d86ee80ab157c2ae805503ea15ec2be8585040a0a041b942058b0a15f42bd82bb046e0c84102830314b50c862be83058eca292215dc195001200340058bee850328dc1028a3a846f278c4ef82058ce21af45e1873483eb1d4c02ac0550abe15742a581fb03ea20444e841f58b0a15f42bd81f5040a1ad449e82270502293411b8a368503187461b827d8dc609f436e42378afa1d744ef4205801200340058843082220da0fdc57b01362a643538b930cd6081439a41f583e624f41af81f503f6288a0fac93d06be09b43e881f5033e088634189de83f727a44ae89b7063a0b6a0f9c195039f186c1b940558abe15742be857b16ae281c02a83a1033f0fdc49e403f819e00fc51c89e1033e06f63a88a58833f286c2af855d036e27244f0831d049e28e43ae819f03471964529419f94ae282449e834706be26bc07582b712aa026c19f81c9148a25d43b989f681c30024006800b043213dc41b40c39926257a02ac009001a067a01fc03f074600fc06784250a9609b412783a10ea606042ae855f01c201540618181049e11bc0de8c3703461d1c15d81cf032a27544b383c30036300c3f687fb0d262ae439a8a6f06be26820e7c76506e627cc4b883c318060ff454d8501135506f60e7876503e628dc14781bc839f27740e7819483e71d9451b89ab037a1e4c4b881eb8eae232a0dec5e713e61d1400d839d0d9a1fdc5a2830680ab287c4f28a3d173213540de8c3703460aec1108055060a1f8a0dec1750f260a3c2d941759492158c0ba40e1807e1d4c06783a10a96038406180cf0a9600fc1d08753030203842af855d049e11bc0de857108860c6c0fd846f03021d4c127876503d625441b9850117220c9451d41bd88de09b40de89dd128e06540ee81f3134106f6237826d0eca25441b981bd03e71404064848a81c309b44f2852d051603240f980e0839f11bc4ef84f70bce2754282828f0f261c1c4d089670da60ad40bd81a113c61af439a834717d61efc3e18b4516522ae456681cf0d9e2eaa02acb7318061fb434987170e6a296c3388054844326cc4bc89fb16e60ff210cc009001a002c4204175949227ec1ce801b0c0e05d43fb41fd8e2e14520fdc9dd128e06540ee89a1019214044b389e3064a319a0f9c24f04da25642ba8b910a561ec439086710a3d07ae588824f04da0a2c66385090c461c1415a8019037a254447c88b90306250c28a871703ea19c42c685f683bb0b6c58f8a9681c309b452489790aea038415441bd863a0b6c5de41a385de1a1a0cfc00b1169032617280810a121c1a040c62f163100fe0678425007e27044e889bf138a26ec04d8081019105d65a285a501c314ac3b340c983ba2712040c9c70aba157c3ea893d068e0d7c4cf80eb128a072419f89bd073a07f201fc0cf0a96093c01f8081039a026c0ce80c903921d1c07089d513d60f0c38a890e81c31d1c237809b049e05d43158ab501c2196c3f683c313fe1d444f94175863a09b4377817516d614ac33b40c9833a2c44064419d833a2892064c1cd049e11bc0cf89eb13ba2324486894713be1c541d680ad0de61e2c3fb87bb0fd212ec0f48c7519260324295801d037a1c920cfc46f049e0c7405182cb17222c243d8852b07361e2c5c9871514c1028e4a8875112bd0206067803f049e10942a5826d0aba157c196809b0102072419f83ed0e8e157c2ae824f0a9611bc051819513aa1ad449e83c3099e1fb438b89e2814711bc3a3809b0e56093c365831d03f628dc44c892508e227d44b987f70ff60f0c2fa82c9160a2d2c1c387df1572300c1f385c903e60a0c13787171752067c0e3877905021a8a040c0cf0a961094127803f0aba157c196809b0d9609b45888081111a235450b89d91246253418e82190d6a24f4165815517220d1c1af84cf0f622d2c4d38321143a2a0c3e487d310d61ba444182fb06ea068c0f5822101450206588809b0abe1574127854b04da11bc04081950d6a24f41a3835f099e2684098832081032c4404d824f063a0204315862903f608da040c31d08de093c1368705056a020417883e9172614042958b09110d0fa618e809b049e10c44a983e9148d10c6588826d01421ec41cd86090b1210c451d40818e0a0ad4588809b156a02041908347127a151a196ca4113d222ac49b8a2311e2127426a86b50e6a0d1c1af89b701d60adc4ae851503922d8c196858d07ef19a45e143ed93b228641eec9ef063a17120fdcb6b02ea14ac29d853d048e181c234827512d21c8c465820d0f6e1b8455c844a82eb2dac1368721172605d432b880d0e5a0e740fd432d9446127452689fd08de1ad41e1839d0bd6006c39a87ed0fee089c1168b63168a2cdc1d34243934203944f1423788e2254c3fb8b4b172105d613687211726) (ReplayFast.packedGroup 6 0x8f451d418d93a6284c521899d030b093c038417d8a5217ec291400789d6001a08cc2b7057e2582086c2b70b8d03c6078829a81db00d401b82ae8193322c333407f932e26cc0ee8958803b007403f869d03b101fe03f80c90dfa00fc00e875304b60ccc39187250a2e091c0e5820b05c618c2064c6fd007e0074064869d01da043c09a8b5f05ea157c0e7410988de180a076c01d0346032600e833b0ea501fe37e803f003a096c0c28133023218743f8813500fe0bd406480ed0b1e16440e7855f052d03b612d86fb021a121c0be80ed00ba10740c4800b054e04242af852482fb19ec32f40c98c3a1c0c0f780c90d4e2bdc1f7417580b2015c346410d80ae063410d40ed865e0174084804c812f025c006856111160434286401d803a1bf401f80ed13ba01f44f4874313d61d4c09ac7f105ea090c55e819481db007437e803f026a04cc03e80ed0ea5054664781fe826b007437e803f026a01f43ae875305ea1fc4040849c826b0074099c1cd0136060208cc6fd007e01f43a940ed8fe20bd404083728193187406440bf932e1fc417a81350103157c1ae873680fb15c42218872803b088400e8180807713541ca8c8d18650076110801d13be0c1451b401d844221e40fc86fd007e0a6c0788a990cae08841d0801d13c227644ee89e513c6179c34a863b13aa00ec4b38c81101a2b6c5d580bf033209841ac828f10fa130462f403b93c227944f186950c76275426a846f0bce18bc04087930e0a26844a382b5049a033405681dd172e152c1c787330e6e0d54323834709ea0a5422687c5080e1e7c01d80ec803b0e8454c872b0e32007451c8a1706ee225446d8921147a2a6c51d85e708de04643a2807d12e208ec64088e5101a2d14128825315b61ce44198bcd0a3a1b441e383c508460b4203eca1708de179c4908895038618bc04087930e0a26ac4a88b11056a0934066878b070e31242a1880d0f621e5c3fb839f078e05f419481331865007616e83a1003a201c3b28a9914a6296c03e852b0e4a0c6c0ba815112f20b240bd8acd117a205c12687bb136609dc14780ad12b105d60ba89fb0a9622cc31d415181021e4c4d98959051603ac2a5869680fb135423785ff00fa25e4566880d102a205c56d88af16261eec0f484730bda25e449788e911461354237822b073e0e5c222839908be29ec3f381510aa211942bc407d8cc20c5404087930fe626cc4ac87a1019a0e5200ec4d515320b4c32282a30f6a1f743fc877716620ba400e88e312522944640823d12ea27dc003879312a9007626a846f03d22cc456683070bce31e41ce85a7003a14ac248872506360cb448889f912d20eec0038a8f04a625240cc827105de0adc03e89a2865b0e74566832d11fa0eec0038253127e09c414785a0865b18bc0408705056a09c4129824d0a8900766498473003a01dc47e879311f10ba626a846f0c8a07a459887b505460b4c52988e9125e2b344bc83150a561c9418d832d0bd6158c00382e8865b2b344bc892f11d216941dd839d10420ba44fd431599261984174c79312b10a6e26f872083f308843a9410f83f209a4087834c84870d6c1ae8194802b106400a41f98d7a07e4198859908321952042c9b3125e0f5c04242218dfa00fc0ec81fb90da14ec29e887304ea1c8a0ecc1d9039907be2cc8ab283cb0f5c13741d98dfa00fc3f882f5033f06b43f8873706ba067c24e41ad8abe07ca0cfc7f10e6e0d74067c1950eba0dca03ac15505820c3c24f8004807f01d401f8999019e29a434e8632819f01d41b440c98b1a3182060c50512a501d601f80c9007e030403a803f019e21e43a9833b030a2a62067c0cf033e068e34e81cc833f073404d8548819f1614020854b0aba157c0fd80cf053603862c2857b0252038450e819f124504a62be8221149903862bd861d0e061e7426980e113c6067c0ca40e18dda15ec070819f13620aec4ab40e191160aec44340cf8af615244ca819f026901d601f80750193068c4c989e114721a743ae8a5680eb00fc03a80c1930627144dd80c10eca2732060c9c513761a743ae89d080eb00fc06781ef00ea060205fc96705d2268203ac1ef0082152c2ae855f04861c640f28075017e21e203ac98b124601d41af81ac817f0cec0c28075010203244f98175112a248454d8119146d01d60c2833b04b20b8448180750182072c37d87d70e4a130409480be8193106c04080c902ea07641af80e083cb21e419d818503ca285c4ec82dd8eca287a0f2c71905ba225449089ab03ca28f216ec46f09aa0b741928903062a1d9418189a101ca251a16ec1750eca0b720f2c25514762a6c51b8717023207944f9832585d61e9a190c953057626b218aca5b0e2e129216ec9d509ee277a15dcbb50a320c3a121c75303df07bc0e6869d0121082612a8533176907be020854b0aba157c0f7869d10ee240445f898b131e2614384813509aa24f435a8281068e133c0d98981132a1c5c072851512820afc19f896083df01042af855d0a9607bc06e829b0486082406e807f0c3a277c50c8973135a13c44fa429b8502158404b8ae485030d7c49e4243841208dc20283fb070108260e4862916221c1415a824314462904455893711e227a44be89b712ba09541a4820884871c44202840f08de090c3538735068e0a044ee897105ba26aa140c7110eba)))) (q (q (q (ReplayFast.packedGroup 6 0xdf417a88fb0d4e2d7c2af80750c5609f412081f280eb005c5af855f05ea0df403a87f1039d01d600b86a70e6a2d7c2af82f506fa01d41af81f280eb005c47d83e50d4e1cd40cf82f506fa11ec09e822d044e0e9c32b866f064e213407080bb095212bc269809f0a0606cc09482b100ea03fc2be823682532784094815a81ff0ac403a857d01fe04fc39640ff9382267c4b289bd03ee2512070cc71038a1952067c4b70ea5005e00b855d096e0bd43a940178266005c36187330abe02fe00680838012002c1244017826611ec365837d033e03842818875167e1c0c383861d056a033c0408135017e020c0db800d0016127417b8439002e0cac421865d1179033e0cf80e10a061c0c30e8a9910ea302c47d837d026603fc11b855f019d067e13f8c2881c30df409980e1035a0d840f940e186fa04cc0cf80e0839f073c09a41f7809e1bc41b840e186fa04cc23d813d01c2037409781ad835a1cda097c3630e620514294817d0022004c1c58bfa81c304cc09e88fb06fa086430e870505e204bc39b854b0abe06dc3ea80e103ed04be1b18731025d0866099813d0d260df45b188fb08f62a64019823703ee157c39b8029068e0514382852902fa0ad4206838b0d3613a437d82c7049620a40ad821917a20e04207875d009e25c210cc63f0eba28ea0fbc1b7110e0864491888b0faa0bdc12a804e827b1ccc39a855f06c504ce110837d11f61fc435a8281127a0fcc113827d0c3a18ac54c82370266140c59f813d0a6a11a45d1865703ee25d44f089c913ee291456c899283ef2a641c0813f1376259c4d089df0646261209fc75d146e25c44e28ad9131d04ce110837d11f61fc414086b507e624f4113827d0c56187454c82370e66152c036847b027e1bec125815b026604f426981f70d1e3034196809f05620e04202875d078626ac4b883fd138901d651b8953135a271c03a8a188563255451c8a1b139201d44d741f784fa11ec370800308d212bc21482aa82670df454c823716c614ac29a813308d2195c5d1415b93c2251c4ec89d512ce013c4d04133953204ca09fc37d0c56187454c82370bca2d8c260832f02b607dc295853508d22e8c32b81338702101409f840f09ca0f0c09988570e3a0b4c4dd89dd12ce2684158804e85a71d7418f89c483ef11ec25484af05561c041c58069083a0d0c59d415b89820df454c823716c611ec475833b09a614ac29a84691746195c1c08405081e056c16987b50eee084c2d385b1100a0f0c099415b90ae15cc0fb832b0e3904ce3bd87f902662f4c0ad4237846e295a19dc47b095e0aac05e838b0b390cc640289c8865f0714001422184421cd41ad83188443088428187530ec20aca117c3a9031e1c044754221846a08bc110875308f614dc1e087250ec221fc257422184420c620fac4ff03e90cb623d860f194d0c662618752862b157456442c5809e0f0c3768482809f0f0c0d082c5019a013c25f42dd8c220b72183c3d5051d0ba64df8ac7137a271c4e5839d0fc104ee4e089bf158e267c09d894484e309c44eb41118a5214840908110828708ec040823b003a050c30887f105ea0b76356885e828708ec00e82dd0ab215740a1861705d2079e009800b07aa1b040f342af855e26420a1c23b05ba157400e814305d30ba4182c2e30011099e17688ce8287165c133800b0fea1b040a142e984760b742ae801d060a0b8e1ad888e85bb08ec00e82e305ba2b2400542dd85d2007411d82e305ba0c16006824885d3007411d82e315920022171c35b0f050b7600e8ac90475062e0c5831685b7115422c85da82a3054418c4229845208942ee42d5943226b4415895285a328944ce89b91056257a061ca1301862892157ca0705360152151c487091200da01cc28f0152191c2ee4037806e00e42ef417f801a002c0bf429b932209344d641b5942627fc4ce897f12be0b3c52741858dce06120b1c57f0b0d050e2ee81b502c6050c42f429793ae27644ee89eb130a26844a3854f05b50a3e2ef84610bb509de30c83d5159609da145c5dd08ae177a0b7c525071210ac0b7427787aa00dc2ef415382a627da138c9d91342251c237813a844309a43d6403396d600cc4fa4213943227d452289ad096225ca019c0331489074e4f08967130a278c1a289a08383275c4f089d913aa18ec4ef41a396c2061e0e08a44830b1bac3898a0b07fe2652031c24d00c501062dd82130b6d007600e809b0ab2010413f83bf0e05010600e809b0ab201043a985590e6603c439b808106b213d43238453044105fe01c803509a104ce4e2818713b9026e0c081a3003a08ec0208557030204cc0d981cd013609c42638a9904ee14f40e982750bca18ac39186ef02fe061418d84fd0e0e0ad4355809107fe0a2c4bf877313fd0a2e3a889e113420d144b3427789021c94390843504ea047c293841d0022004c1c5826b0d1109c600e823b0082156c2ab81811726091c2888367048706541b98751125504ce099823b0302007455a84c71876061635580910486274c0c28a428487024435586ef0486271451c89dd12a225c44f9807b063a0b5462242438e921d4439389ba847706040fd81cc84571b9436d8229048908862408c010a51086e1338c5c83f307e44f684eb129107e627384f3129507be4e28a0513ba25444c7831d1721076651b8a3d13e6) (ReplayFast.packedGroup 6 0x1e2c133880d012d005e1d0807d10f214ac02c807f06061d944ec89a103ba11bc4a380bb186a005a03fc07d0a56016450f8b99139a296c524807f0e2e15fc61a8083817a027a02cca17138a042c2378c35026900fe2af8315111e077c041402980060c240ab81d50d3a016458b803f005229cc04c80d501a71ad43994099922e2a6404c876313ae278c4f080d313bd01660ea869d00060c240ab854b0aba157c0a886b500b203ac49e40d388de0d2c069884481d700fc1a3822701d6110c33c8ba30dba187c23440eb86f229cc48b81b3153202643b189d7119222044f1890d13c207f44d040999472281451d8a37131e0264422834a80b307542ae855f02a21ad42a581b300060c24447823101fe01644eb89d913ce278c4dd89df08de29cc2bf80d301d5016600181d50aba157c0a886b5111e08c407f854b03660c2402c857b02be1d8c5078a5d144226d45258999139e1c5c23786f307621eec1de88cb0bc218544bd415f8366281451f8a17138a26ac51d8a37131e0264161846f01d7211401c86ff077a17942f0405983aa15742af81510d6a223c11880ff068e000c2f1836b125a0f5417981a5090e01640758763122e2814237813482af000c0a181fb03a905460bc891b06e5052613289350792100a0a2c2a70c6104fe305858b0ae2110c0b7804b0bed042e4d58255021504de38b857f080218fa085c747142e28ec51b810b08de1c5c2bf873a80db1c84392806d164904ce4ec89e302662aba09aca17135628ec4ee8951146e095438b830f026715fc64c41238ffa12f204ac4810292051404a8172823700240bf4111960a2d2c0f2849281db0d8449c800901d9035653e869d059a1bd439b812f0e65018612c80d500c100c6018802d0726235204cca17138a28dc237809881d728fc0758a0e821f165c0d5828a81d728844f389b5133203ac4ad410b940a29fc51b410195722d7207fc58b0ee903d64ea823d13bd00e638b857f0fd9009e001801d0b261af42af855d0ab208c41168039004e195430b86a481e31af410240e195be178413e83f516f9034e4dd839b1309033e1ee898a80b3010c2ac80030a0e157c2ae810102ae046c0918059024e244c293848f169102f600b8604813f28f450f84d513f6005c1ce8979017a027c4d982550e76312429587670e7d02f64f2852d0a72265a05dc1b313761a844c240ab800600742af855d0c16162c01c888e813f0b8412c81b8802f186400b40998afe0e6a03ec72500fa1c8204bc1d91409010600880410509025604a852880f3240403c88fc811302244c84095889e0e0c0be400582aa0b04002408f87920e32044c9ad012a0b52040c5950b2e01a2030c2df0559000e030837d00060e9203ec517190d01b610a808880c3000c0ea4041821605f201bc5950b2e019a00bc6c1035e177409985e0802b15742af80aa8007000c27f891f002d000e001855915a6126447f4003802e11ec04b80030b261adc00a80410aba157c01b80ab07b207b460880e10c9d010635b8593150a04d409b83d5004e176c1ef8231179500de0018015002e11ec55286b70b2615742af80d303ce02ac25782ab011e0eaa00ac01708f62a9435b85930436043c134809f07c203c400a4003812e005c23d80f50006162c30586fb006e01041d48061026a05f41ec83070132177c036827700a101862ae855f060d010623d80410b76213413d815f095e023c135403788f6005c2c586fb0c16011c03e821704d200dc1d480410b7616dc0c7884d03ae0184257892d02ea02f2001c097002e020409f8081019e03d404b801708f6000c07f80bb05fe004400985950df60e44175826a81ff033c001808118e2025c00b855d0abe0f6414780ff15f22b8c41a805903261b040684081802e020456f80cf00060204381400380061d842a040ff8a6a14dc57c854100060a3a040c47b002e011c0678c7101ea1c04250831501022d0c43781510d821ab408840cf812e005c06780ff027f184435680d10e0503fe067831881a30c5439987350abe0d8c11880ff0071033e00b80cf05ea1844356808102a1033e06780f501a2157c2ae847b002e011c38081510d8204fa0a8caab10bd03d600b85a301e904d635f81be826716541ea40f58632005c07a855d0abe04cc3f882dc826703d42af855d002e0c1423d8017008e0b8c088c55f0aba03c412440ff8bc2165411f40f5802e2c5c06740d185661d4a04bc01708f604d404b85930d6e2a9462f84d907c210642808bbe812f11ec00b813501ea0b9c17282e1012e162c3058c5f045e00da04bc0f5002e11ec0688c71012e03fc2ae855f07b2044402c83410272064a088c3b515f203c43608c5681ff31c417f811112721cda04bcc7108f6005c09a829109b2165457c82ff0a6a15742af8b4300d2025a068c2e105ce11ec00b813502660c5409c80d10abe03c4004819506e60b745f740d1802e04e418a847b01fe1cdc02d805701a104ce1488017062a020409c809681eb11ec00b8c0b01ea04ca09fc0f104ad04e61af888e826704cc382413584c62dd2099c0170c220c6207ac35909b209842cb82ad037203d40a841298afe2b6207fc47b027103c62ae855f001902ee1bd82fe813f11ec2ae86bb082e0c342948599076d01d62be824d097e05ec3104017802e027c0788074813f130c03ac753002e)) (q (ReplayFast.packedGroup 6 0x91c06c866b009614ac13a867f05c2013406e879d01e21cac0228053017e1424012841f0dee1be412e825f00ce016c07f808e80b7017454c805a80bb2304516405b84961bcc3ca87c716261ff422d8147153e03441c783bd01090096153802502c20192020c35117c500de4c089ad118e258a007c0370e421c8c09687050e06016c15a805d0cfa21cc10686e50dba213c34980b309f6141427f83f502de000c04d84410d62177c00780410df60a8c565848505e1010614e816504d5003e0cc80030cb6003c62f8489008206ec05e854b000a1cbc430877b0176027a01bc7210e4604b437a870300b6017433e8873041a1b9436e884f016613fc06283f502de000c04d844101461ac401b80a50081016e096805b0a7e10cc115813101ba0cf206cc61d0cf2036438287210e4604b4106805d086e10cc2df81db0455036633c861d0dca1c0c390872301b204b4059805d07f208442df411b8236176a0b7c721183a1c8a0aec3d508922d52091c1230f29050e0098597112d00ae2f6876f005632da066c2b9015b09345668b5115590256556896e8077095464c8bea804f02542638b10802f21cc29f886c800b18bc0028af114250016192899d1486123400b82e505de009c4dc895f13d613ec0568a25000a033405e803b02862fda00bc48d002e28d2098c143144e05cc0a1819b02ba05bc0ba8ab502f226a40a18a150286066c026898d028614ac0984179867e05ba0bac04501e104465828175022221a20b7c14302dd044632b8be9022105d65a28b05085d05ce0a18a0282bb152c0a1815d0e661cdc11a835d025e29f40b7ca2f144e057e3b289da82bb050c51a814313b61d445134131952e253a06fc9870036262a035ca5913d626e44bf816713a501a64b58a07141215f42f685a680cf019c0358069025d028e35886af025d015e38a8a250006285200ccbfd00fa1cac05e880f0dfa2c445fb8057033a1aac06f809f0262006405188c9121a27844ee857d0a29028e39583db0145037e3958bf700fa18442d182b501be253c4ee83db1355055e4e489e1135e0c3c4aa4151929a25b44f78a01059e28620a2c9c104aa269a031cb9100c6268209fc361025d04f605f878b0f6201544ec808d12cd0156136831d04de015405080928273276c63b896e811b09b44ef89d702f611bc59385ce80ab015450340579432277c19089c680a7105439a84590e6d01360268053000608ea026c3330e461c9421d804d04b6003c012864300ba0ee404683ca804b015c095802480a70ccc39187250876013412d805304160d4c02e814502560574012404d84b60ccc391872515e619b43428121054e06240264137849e227a09ac1f70dda0dc2099c1a10572093406682c50a320f42097c24300061ef2083c27d020e083a08dc80b0bbd045e4dc8a251426257c4f589d309b60aea085c54f1372000c4d4410788d2016c12240818b2e00dc040806b10bd040e3ae89da81ff16541bd8c9e80db14ac00188b100d903d60e6869d01e3276c075ca270ea228d2070c25b10da0ccc3918275054e04840c540df929e02f44e18b1105ae037c4d089eb13b2003412a8441077a2e3a06fcbf7033a0aec4d440d5943225b44d389ef0812180418540d191de12f205fc639000601f205ec6c7051a0af205dcbeb0f0e0a62055c8ef142901f603e8a0281530a345f5409f93561d444d0401189f2022c008801e80df1c4c516401f89f211e400f8ad2802313e423c801100de052c55f88fe8023045c06f84ab002214fc1da40998c5630a2045c479095a23ac045801115a61c342664097892e02b419f895e812b07e44f984ef12a1001641584e1093e001201cc03914c1021637b86f90719020e2b380030ad901f62378a1480db041c5194059848a088c1138310805305ec2b5843d014e02bc5434027946a007456f8180802f00742d18180802b284c31b8a4e801b26844ef894704aa04ca005c94500c6260a004c3590e6d000e0018009001600742d686b70b261ccc01380148017002c00481030aba157c0a8400b874a002408180f103a900260018009090215643998737046a025408d836f05ea050c0ea40098006005c014801d062a0164004855f162e1d4a004c009001a002c1b982dd0601016644786c10462089c3a9861101c100a61d280178006005c0148059003a0c5409c82dd017d016600b802903aa0bd414081508053157c48a4017800600a400e831502ae005c3088adf162e1ab4068855f027a1cd4054822716fa00fe1fa85e0802f000c014801d062a055c1d080170e6e1ccc34986c106c632b409f806d0a56091c29e853b00b212cc01f81cb06721c8c31886570df2092c294840d00fa0c0c3b289d91376277c23787170afe0b6203ecb99139a296c09b8a48807f000c00e83a100b21b041b1803700fe0c5443c812f08da121c0d9803f13c626ec4ef89e501761c5c2bf82770f2603244a3403f83661d9450f89cd14b623a44d98a490a5a1c5c15b857f187a1bcc39d87bb0109005e0018029003a01fc18a81570a96157c01f8363015601f400b407f89a6247c3a3407d874201f44ec89e3137626844f289df0afe095438b846f0f160824406894704ce03d203ec3a100fa1d9450f8b99139a296c4d98a4905761c5c2bf895904ce020a03eca17138a26ac51d8a3708de1c5c12a857f026a) (ReplayFast.packedGroup 6 0xdf404c802517ee159437a847d08fe019c071814f00722a6401a8019138500e6087830680331e343798795007621843e387fd03320b442cd814300820782006c70309a61c1415a833f002622c44368ab50366003c392882f063619fc33580d900060114029805d00e6006400d88fb0d5a2a64012846d006a270c006834703060d2439b89e313b2152c0724035935e26ac4d389a30786042c3f64025895e035c57c8aa2801b01740d986f3001a1f1c01c40198e56011405f800300ba014c0d980d900e6006c3568a990de61e543dd87c70ffa002c07d8019068e060c39b80630a96262c5da8980803306cc02e86f30f8e00644c689a901560432005c99f001626fa00cc00d1375004e007868106a6004c36b8019008a1cd4399801b044e020c1228131156a014a00cc00f0d020d4c12380d900a200d40988ab5004a0cfc00c403581b2003c3358681048e01441a980130096195c02d8035004a14ac02c870300f62fdc51a8a9900fa01bc1c3881b00d226444ca8961132626042f68b9c80d30e1c3fb84d300d228dc503847101920302034c789156201fc049806880ff1e5458987891562134c649873b073a01fc566810480ff24fc282896880f728944c58a0112da286450d89a7023a287202cc24b00b206ca01ac03500b70364007866b0d02091c0288bf706a601f400986d704ea04ac090852b0b462b7c07a807f048a089c1128223045217840b8857b0dea1bdc2ca8081077a017404e80f9018e016c19b84b90ffe1e842e6824f0121016e091805a80f3310c4c8405b9316280450b894d08120322028c00f0d02091c0ba4013801e1a041a9824701b21c140128013067e04c4172805102ea006603e8bf7131a006408b4051801e19ac340824706a60364009813100ba009438282e503660cfc15a852b0e56011402d80bf00e6006c3568a99070e1e543df87f716261554028854b0e6e0d1c055829480a309c409d80398156044a00dc735029a1cca009c0250e0a036400780130072011400d81c900a101ce097808301a5014634083530e5619ac54c82b504ea0484123804b05e22d640284065932200fc4e3405180ba270c4c6803f849e04f200dc03900b6011400980250e06134c382800f0d020d4c06c866b009614ac13a86570a120b9c13e86b5025e006c4d789ad134a269c2ff89a28037011406c83530a56080c0198247049a014400d8a09140e03344b5401b8e5602fc54c852b00361cdc1ae805d070e1cec51487bf00e5006e2a5814d007e006a02dc86314f9006e0198a9900ba0e1c37982e90f7e1fdc3dd80d503e2006c198405186a6091c1a3893d0e6a1a4c0e08349007e0174174403f824205c4189816903fd00e6007866b01b2004c54c80250e06134c3408353048e14ac32b8035007200cc01f84fd00fa2fdc02882030d5601bc032824d0322016c1a781d280cb26bc0d489aa80b72a6436f81910e760e740a9403f85e21c1201cc7030e0a14141784035801e19ac06c8a99004a1c0c2698705056a1a041a982750242091c025852b0cae1f8c01a84fb007201bc4c68039145201f4265803f009b259c3a88970807f2fdc56685ed101a205440b8adb115e1e2c3cf877d040e094412987ab033a01e425c83cd0aa6253a01cc99d12fe293c52c837f018500d601a846d0de228d45148a270072029403289f7130e275415489bc80730984189831709b205ac0bb403589a628a451589f103c6280a009c0250e061c14007827502421a041a9824701b219ac02580130fc602cc01c86f100f600d427d8045036a1bbc35c80a5131a093c4df82cf128900d601c86f10496003c3358681048e012c13a81210e0a004c059805d0fc6009406c81970e0604ac09383530cfe14240628bf70aca013401f80bb07920fd43718b7d014617642eb8201006a053a01fc50909a60d1c150803f0d261b5439788610ff2067402d84b8809b274c127899c8073003c3358681009609d40908705002602cc3f18025056a1c0c095812706a6091c06c867f009a142401c80c585021ab458b8467025e053439a40398a1201f402e819717ee1594377803901760f241fa83f10dc62df405185d70bb208040a78149006b05b406d8034817723cc05d8ba70bc22cf437a8081054a027205dc6d50146100c0a78b4f054a177a01cc4d3068e0a8401f86930daa00e402dc3bd08062d3c2ef403980b6274c01c8a2480b7016c36f403f807e1b8a026c68106a6091c06c866b0a56195c022804c816709841898357062e05dc15080a302d61772026c4fb009a021435c8065011f1d444ef4065809a029402e8065011d02963a88966811f023c4c640658dda15fc0328a0a811f18040bd85a7102e1eec2e780551385021627d8a3b131e25c44f98a3713ba01c609489c480270094382800f04ea049c090868106a6091c06c866b0a56004c1784065931a01944bb893f0afe0322032c17b105a253a026ca4300e2284a023c57f0b35004e38184d30e0a13f461a80f700fa004c37b86f90496013402382690236019c1de83cf04fa1a4c35680a317ee15940a7834700a2016c03786de80b71b9c576840880a325fc5278a1314c22ddc0b1401380a2004c2ca86fb070a046a028c15d00a21bd42cb80f900cd014637d8bed0235013637b842702ba225c2ed823300a1009638184d30e0a0ad4007868106a6))) (q (q (ReplayFast.packedGroup 6 0x3642f2862b0016004c00a80191152004200cc9d9143227bc4d3896d143627040b380251152262a00ac6f10dda27c44b7894f1352013c51540018026036451480050c22004c51580d9000a18ac30886290002011400c8719004600a400a88c9121a259c4d081a1057202a44dd802100160cd200ac0230052004c4d480050c5616843088001008a18a406c8719005625fc0358167001600540d8402b849a004c002862b069e0252014c0131319008e009898d0f7e2d142be80d9000a179431586110c5200040228019004600a40158963036605ec0058ad71349008e3e18ab916521efc5a2857d12ce26840d084bf02f60ae401181d080571efc5a58b4501b2001431586110c52000402280190b4200a44b1803719862b32014c013000a18ac2f2896f004b1f0c55c8b290f7e2d142be81a1097e05ec574802387c6313a00cc9f5130e25a44ea89a313ee27fc126817b057206841a785d3015a1efc32b8b4b09361c8a000c013000a18a44f8801301b228a4000800b000a184431580191382262c4ec89a712da07ac50d4019800a18440098a2b002626a406c80050c56004c000800b001e0f0c2be84bf12dd003e40d8b4b131a04e44e14001800a184400986290c56179406c807d0002280450389ed12d628244d283af03420f0c08087fa80030064436852b000a18a43a382f9002601f400780e90c2218ac2f280d90d961c6400088cd110a27d44c389ef12d224444ea89a313ee27cc12682b9034200842be839f00461edc3d887b915622ca455c878b16262b3411c8bab0c7a07a40244023873e05ec141832904e6044405387a90055000600c886d0a56001431487470c2218ac2f280d90046226446f892513220a6c4b98a19135a277c522847105720f0c3fb87fb0ffe04245828b4b0fbe2ae43e380af07ce0a0c000821280470064436852b000a18a43a382f9002601f4308862b0bca1c641ce8a9f0fd21fbc3f988af15621f7c3dd803101fa01dc0118b9501be00844b64023800a1f3c1ce80130c2218ac2f2899313c225d41268c2b0506046432b8029084205ba00cc01300fa001430886290c5603640d98019004626fc4e089bd003a2722011ca0313e201f400c81b3145615f400e80cf13b1007626b857d0786181c3f6852b1726017200cca07138e28644fa8a4509ae104c28c8b94802f28644e0898b13b225b409b8a1a80270014308837d0039003e002862b05e21c1c00286290a12001431486110c56036437e800b036603c4029807300361a9c54c815b151a28544b7894f135204d4515400b802e09e2003c1511315001606c800f0cd6004c43688b1000a1c1438182b50016001c27d850500321cac32d86ef005a1cac0ce80230e561bbc01287511389009604886ab049e11bc59380a0804726144b389d91376093c0464019800a004c4588705001e1c0c003850505e213ec00582b510da1a04335865701b20064001828100ba09140628a9900ca276c4e1898d12de0aa451540198cb626745278a6113a615fc01f400780161c0c2698705056a00140078013116221b4335865701b2001c00c84fd05ce02fc011899d149e29844e989eb13fe04a44bf402383660364001805300ba01cc00d86930d5a2a6401981c10f161e241c3803505d21ec455c87bf06920cc4143821303e218ec0a040198a120364022818c800f002c3818005001e004c458886d0cd6195c06c8007010a13f435c808f014a1d444a3898513ae26ec1278022800f1c1415a80130e4a0c6c4588005001e19ac06c800b030a1cac13a811f10da19fc32b801905ce1bbc0d9802d000e00943c58987137a25a42fe89d4800f11b4003807c805b15fc4f187511475009602686a90c02198a00cc00b016100364b2824f12c1002e3818005001e004c458886d0cd6195c06c837d09fe002c002801311621c1400787250e06140c17884ff06fa0ad4417866b0cae0364514837d001a25bc1be88b1131a0df4392831b10da05ec4e1869100321edc4ea8ab10c02169a00cc17b0e4a0c6c3488b03003100362bd8a990afe298414086ad001a2c5a00cc2a902f616ac56c838f13fe27dc25782810d5a2c5c37a800d85b6041a005c04d131a1b644ed8751147601c44f94005956a003c0098725105e22c4436867f01b20014236800b03ea0092005c00508da003c13a80130e4a21b455a800d0cd622c408f867f01e2001e04d85270a46114420e85951545001600780130e4a21b455a800d017a19ac32d8705056a0cfc38188b103660c6c06c800709f613fc0028297013e002c3d8875103dd002e0d98a830f16011c0444007801e09d4009872510da2ad400680bd06ca19ac32d870309a61c1415a833f116206cc0e18125023e0c6c08a865701b20064284802d013e001c2bd8a9907a6087c097800b0f622a0c14a8293018e06640a784c50bbd002e03c82af0afe278c4ab8b911415001e0d986f30f760abc00385c1001500b64ce8a13002a06f45858096801702f40d9878d0de61f2c3dd87c70072002c14a829305fa0bec0ac821d034e021c3d24007817a06cc00e86f30f2a1e843dd87c716261eac0f78a0300720a54016803b130e2524488800713a900ee1ce8c490bd628aa01cc09f13710066007827500261c944368ab5001a02f41b2866b0cb61c0c2698705056a0cfc45881b3024a047c417867f01b2) (ReplayFast.packedGroup 5 0x5ec15c894f034200f402781d11382015c3be86f28013001c00286290c2218ac06c899112e627d45228a07135a254c00881331431001e24680150026001430880d9004a0114016800d0012001c029802f00da009c01880731452006c1ce86930d4e124c02e87e90e762b6c541814501ce055a003c0250502001c39b8a7d027d001e0128009001a00b4022848d002a004c00286290c2218ac2f280d90a9614243e6801d000d0026006802d004a01142468015000a18a4308862b0bca036407080270a1200c4003870705e200241ac854b0e6a1a4c0d1400d804a0114002862b01b2003407080290002152c39b8a7d06ba01ca006c02d004a011424680150026001431486110c560364015802f05ce1d1c01880170cd60174006401780261c8c21a816e801b003400b40318026001430880d90af62a645c9866b0d4e1934216816e801b0a042f28031078600cc34987330a961fb40068991049e271a019c5e516c21a642a5824b0e6e29f41b680ec8063264c52289e112ea272416484c8805f011400a8013000a184431585e501b200040d9854b0e662d7c3498a9900ba1e2c00b87b10d320cc2015c02d004a0114246801500260014314861101b201b4015874700a601cc00d86930d4e2a6402e8a29073a124c39d81450fd22b6c0738a2a805b004c002862913e100ae59988b105da011400980050c56096414080b7048a05bc21986e10d6601cc1d9806080530024173826106b20ab40a58288804b004c4ed801301d500760c384d7091a2e543fb8b4b001a26444e3895313be093c1658054801b135c5ca87fb15721f7c3fb8b4507860e742be801d16ba0fac56b81c70019008e514896f135228ac51a89db131a09340d082bf004a174a00ac013002a05d403e4015802a008c27c846d01b20014308862918161f34045800b0e0e007e00f829f04f21bec21a8af8804722a400a8c0b0016004c00286290c2218ac2f280d90046134c50a847508ee28a44f8896f112226344a7891d1386276c5158a270592232c01e81550f6e1ee459487df0f3e00a2011c0151816002c37886ed08da004c00286290c2218ac2f280d90e0e0ad4011847508ee28a44f8896f112226344a7891d13b628ac272817b007a309c51387990f521f6c0aa802981de2ba402f80cb005d008e37886ed08da276450c89ef12da27044a6898b02f6232c50b8c270f6e13cc0aa879915622dbc5d785a8802b002c2368013000a18a431580430c22179406c80150a06008400c80b9000228a44f8896f131a26a451584b5057201d2010c503000a036459a87070002152c5698bf101e612ac256853f1909005600286290c22)) (q (ReplayFast.packedGroup 3 0x36460588a9145225bc51589db131a28544a7813909ca1ec409b88af05ae01745ca854b16bd000600980050c5227c406c801314520044002862b01b218a40218009003602e4000854b0c22002c00b80130bca006400780e70d261ccc011400f8022001431580d90c52010c004801b0172002c009800e8037002423c8020802f001430880131455002600488a90023001c0098a028013001c0098009001b002c5014009802600143088a2b000e004c501801313520014009862b12de0014314801313e20014314861101b20044004857d036600344a0804f1315003600286110c52036400880090afa06cc00a80130bca) (q (ReplayFast.packedGroup 2 0x45188a270ec6276a000ca270002057c5174001944e00040818a32800b06040e680018002001c0098009000a1f3427c8a02800b002c00080091876001c00980050c52184406c8a0309f211e4383801f0115002e0038013001900260038013001a004c4e180070026280c0168001002a004c00286110c56) (ReplayFast.packedGroup 0 0x202d400280018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1872228 : (runProg 6 (evenMask 217) (s1872228,get4 s1872228 0) p1872228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  intro h45 h58 h59 h64 h96 h112 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1872228 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1054 u69 69),Z4113,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1843,Z2663⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3913 u96 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1303,(R u121 Z2102 121),Z2794⟩,⟨⟨Z578,Z3983,Z578,Z578⟩,Z1456,Z2264,Z3098⟩,⟨⟨Z873,Z4048,Z873,Z873⟩,(R u65 Z1676 65),(R u57 Z2496 57),Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1129 7),Z4129,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,Z2686⟩,⟨⟨Z424,Z3930,Z424,Z424⟩,Z1353,Z2154,Z2824⟩,⟨⟨(R u70 Z668 70),(R Z3999 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,(R Z2323 u125 125),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z907,(R Z4064 u96 96),Z907,Z907⟩,Z1721,Z2557,Z3439⟩⟩,⟨⟨⟨Z164,Z3841,Z164,Z164⟩,⟨Z1196,(R Z4145 u112 112),Z1196,Z1196⟩,(R u7 Z1976 7),Z2729⟩,⟨⟨Z471,Z3948,Z471,Z471⟩,Z1381,(R Z2196 u59 59),Z2850⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1530 u96 96),Z2374,(R u64 Z3266 64)⟩,⟨⟨Z950,Z4080,Z950,Z950⟩,Z1752,Z2594,Z3575⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3883,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u121 Z1255 121),Z4161,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z2022,Z2764⟩,⟨⟨Z522,Z3966,Z522,Z522⟩,Z1405,Z2230,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z828 65),Z4032,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1579,Z2425,(R u64 Z3282 64)⟩,⟨⟨Z999,(R Z4096 u96 96),Z999,Z999⟩,Z1801,(R Z2645 u123 123),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,Z2674⟩,⟨⟨Z391,Z3917,Z391,Z391⟩,(R Z1318 u122 122),(R u121 Z2109 121),Z2801⟩,⟨⟨Z616,Z3987,Z616,Z616⟩,Z1465,(R Z2271 u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z880,Z4052,Z880,Z880⟩,(R u65 Z1684 65),(R u57 Z2503 57),Z3375⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,⟨(R u71 Z1146 71),(R Z4133 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),Z2690⟩,⟨⟨Z433,Z3934,Z433,Z433⟩,Z1362,(R Z2164 u122 122),Z2835⟩,⟨⟨(R u70 Z676 70),Z4003,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1493,(R Z2328 u125 125),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z926,(R Z4068 u45 45),Z926,Z926⟩,Z1727,(R Z2565 u58 58),Z3509⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1214 u96 96),Z4149,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1991 71),Z2738⟩,⟨⟨Z478,(R Z3953 u96 96),Z478,Z478⟩,Z1386,(R Z2217 u123 123),Z2858⟩,⟨⟨(R u71 Z729 71),Z4020,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,(R Z2381 u112 112),(R u64 Z3270 64)⟩,⟨⟨Z955,Z4084,Z955,Z955⟩,Z1775,(R Z2618 u59 59),Z3589⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u121 Z1261 121),Z4165,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z2059 u112 112),Z2780⟩,⟨⟨Z527,Z3971,Z527,Z527⟩,Z1415,Z2235,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z835 65),Z4036,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1584 u96 96),(R Z2431 u112 112),Z3318⟩,⟨⟨Z1003,(R Z4100 u96 96),Z1003,Z1003⟩,Z1821,Z2649,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1100 70),Z4121,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,Z2678⟩,⟨⟨(R u65 Z403 65),(R Z3921 u45 45),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1322,Z2135,Z2805⟩,⟨⟨(R Z627 u69 69),Z3991,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),Z2304,(R u57 Z3112 57)⟩,⟨⟨Z894,Z4056,Z894,Z894⟩,Z1695,(R u121 Z2523 121),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1153 71),(R Z4137 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2694⟩,⟨⟨Z451,Z3938,Z451,Z451⟩,(R Z1373 u123 123),(R Z2169 u122 122),Z2839⟩,⟨⟨Z686,Z4008,Z686,Z686⟩,Z1513,Z2342,Z3257⟩,⟨⟨Z933,Z4072,Z933,Z933⟩,Z1736,Z2573,Z3563⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3868,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u57 Z1225 57),Z4153,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨Z493,Z3957,Z493,Z493⟩,Z1390,(R Z2222 u123 123),Z2882⟩,⟨⟨Z749,(R Z4024 u112 112),Z749,Z749⟩,Z1547,Z2389,(R u64 Z3274 64)⟩,⟨⟨Z975,Z4088,Z975,Z975⟩,Z1786,Z2626,Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3904,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1292 u58 58),(R u57 Z2072 57),Z2784⟩,⟨⟨Z553,Z3975,Z553,Z553⟩,(R Z1422 u96 96),Z2240,(R u57 Z2928 57)⟩,⟨⟨Z847,(R Z4040 u112 112),Z847,Z847⟩,Z1595,(R u64 Z2443 64),Z3327⟩,⟨⟨Z1035,(R Z4104 u45 45),Z1035,Z1035⟩,Z1827,Z2654,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3784,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1110,Z4125,Z1110,Z1110⟩,Z1895,Z2682⟩,⟨⟨(R u65 Z411 65),Z3925,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1347 u59 59),(R Z2143 u58 58),Z2812⟩,⟨⟨(R u6 Z651 6),Z3995,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1480 u125 125),Z2311,Z3158⟩,⟨⟨Z898,Z4060,Z898,Z898⟩,Z1704,(R u121 Z2531 121),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1174,(R Z4141 u112 112),Z1174,Z1174⟩,(R u70 Z1950 70),Z2698⟩,⟨⟨Z463,Z3943,Z463,Z463⟩,Z1377,(R Z2191 u59 59),Z2844⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,Z2362,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z942,Z4076,Z942,Z942⟩,Z1744,(R Z2589 u122 122),Z3569⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u121 Z1246 121),Z4157,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z2004 71),Z2754⟩,⟨⟨Z510,(R Z3962 u45 45),Z510,Z510⟩,Z1394,Z2226,Z2897⟩,⟨⟨(R u1 Z804 1),Z4028,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1573,Z2420,(R u64 Z3278 64)⟩,⟨⟨Z986,(R Z4092 u96 96),Z986,Z986⟩,Z1796,Z2639,Z3652⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1296,(R u121 Z2093 121),Z2790⟩,⟨⟨Z569,Z3979,Z569,Z569⟩,Z1428,Z2252,(R u121 Z2944 121)⟩,⟨⟨Z858,Z4044,Z858,Z858⟩,(R u1 Z1649 1),Z2457,Z3335⟩,⟨⟨Z1045,Z4108,Z1045,Z1045⟩,Z1836,Z2659,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1071 6),(R Z4114 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1846,Z2664⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3914 u96 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1307,(R u121 Z2104 121),Z2796⟩,⟨⟨Z579,Z3984,Z579,Z579⟩,Z1457,Z2265,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z875,Z4049,Z875,Z875⟩,(R u65 Z1679 65),(R u57 Z2497 57),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3792,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1139 71),Z4130,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),Z2687⟩,⟨⟨Z425,Z3931,Z425,Z425⟩,Z1354,Z2156,Z2830⟩,⟨⟨(R u70 Z670 70),(R Z4000 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R Z2325 u125 125),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z913,Z4065,Z913,Z913⟩,Z1722,Z2560,Z3443⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,⟨Z1202,(R Z4146 u112 112),Z1202,Z1202⟩,(R u7 Z1977 7),Z2730⟩,⟨⟨Z472,Z3950,Z472,Z472⟩,Z1382,Z2197,Z2855⟩,⟨⟨(R u71 Z723 71),Z4017,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1531 u96 96),(R Z2376 u112 112),(R u64 Z3267 64)⟩,⟨⟨Z951,(R Z4081 u45 45),Z951,Z951⟩,Z1754,(R Z2615 u59 59),Z3577⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u121 Z1257 121),Z4162,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z2028,Z2765⟩,⟨⟨Z524,Z3967,Z524,Z524⟩,Z1409,Z2231,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z830 65),Z4033,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1581 u96 96),Z2427,(R u64 Z3283 64)⟩,⟨⟨Z1000,(R Z4097 u96 96),Z1000,Z1000⟩,Z1803,(R Z2646 u123 123),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1093 70),Z4118,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1851,Z2675⟩,⟨⟨(R u65 Z396 65),Z3918,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1319 u122 122),Z2112,Z2802⟩,⟨⟨Z619,Z3988,Z619,Z619⟩,Z1466,(R Z2272 u112 112),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z886,Z4053,Z886,Z886⟩,(R u65 Z1685 65),(R u121 Z2516 121),Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1148 71),(R Z4134 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨Z434,Z3935,Z434,Z434⟩,(R Z1370 u123 123),(R Z2166 u122 122),Z2836⟩,⟨⟨(R u70 Z677 70),Z4004,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1494,Z2329,Z3211⟩,⟨⟨Z928,(R Z4069 u112 112),Z928,Z928⟩,Z1730,(R Z2566 u58 58),Z3512⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3862,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1216,Z4150,Z1216,Z1216⟩,(R u71 Z1993 71),Z2745⟩,⟨⟨Z481,(R Z3954 u96 96),Z481,Z481⟩,Z1387,(R Z2219 u123 123),Z2859⟩,⟨⟨(R u71 Z730 71),Z4021,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,Z2382,(R u64 Z3271 64)⟩,⟨⟨Z963,Z4085,Z963,Z963⟩,Z1778,(R Z2619 u59 59),Z3593⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1263,Z4166,Z1263,Z1263⟩,(R Z2061 u112 112),Z2781⟩,⟨⟨Z550,Z3972,Z550,Z550⟩,Z1416,Z2236,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z837 65),Z4037,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1585 u96 96),(R Z2432 u112 112),Z3319⟩,⟨⟨Z1013,(R Z4101 u96 96),Z1013,Z1013⟩,Z1823,Z2650,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1102 70),Z4122,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1886,Z2679⟩,⟨⟨(R u65 Z405 65),(R Z3922 u45 45),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1344 u59 59),(R Z2138 u58 58),Z2806⟩,⟨⟨(R Z628 u69 69),Z3992,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1477 u125 125),Z2306,(R u57 Z3116 57)⟩,⟨⟨Z895,Z4057,Z895,Z895⟩,Z1696,(R u121 Z2525 121),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1155 71),(R Z4138 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),Z2695⟩,⟨⟨Z454,Z3940,Z454,Z454⟩,(R Z1374 u123 123),Z2170,Z2840⟩,⟨⟨(R u7 Z695 7),Z4009,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1514,(R Z2353 u45 45),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z935,Z4073,Z935,Z935⟩,Z1741,Z2579,Z3564⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3873,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u57 Z1226 57),Z4154,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨Z503,Z3958,Z503,Z503⟩,Z1391,Z2223,Z2886⟩,⟨⟨Z751,Z4025,Z751,Z751⟩,Z1558,Z2401,(R u64 Z3275 64)⟩,⟨⟨Z976,Z4089,Z976,Z976⟩,Z1789,Z2627,Z3615⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3905,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1293 u58 58),(R u57 Z2074 57),Z2786⟩,⟨⟨Z556,Z3976,Z556,Z556⟩,(R Z1423 u96 96),Z2241,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z849,Z4041,Z849,Z849⟩,(R u64 Z1607 64),Z2444,Z3328⟩,⟨⟨Z1037,(R Z4105 u112 112),Z1037,Z1037⟩,Z1828,Z2655,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3786,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1120 7),Z4126,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),Z2683⟩,⟨⟨(R u65 Z412 65),Z3926,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1349,Z2144,Z2813⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2313,(R u64 Z3172 64)⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,Z1705,(R u121 Z2532 121),Z3434⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,⟨Z1181,(R Z4142 u112 112),Z1181,Z1181⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨Z466,Z3944,Z466,Z466⟩,Z1378,(R Z2193 u59 59),Z2846⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2363,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z945,(R Z4077 u96 96),Z945,Z945⟩,Z1745,(R Z2591 u122 122),Z3570⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3878,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u121 Z1249 121),Z4158,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2005,Z2755⟩,⟨⟨Z512,(R Z3963 u112 112),Z512,Z512⟩,Z1395,Z2227,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z821 65),Z4029,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,Z2421,(R u64 Z3279 64)⟩,⟨⟨Z988,(R (R Z4093 u45 45) u96 96),Z988,Z988⟩,Z1798,(R Z2641 u123 123),Z3653⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3909,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1297,(R u121 Z2096 121),Z2791⟩,⟨⟨Z574,Z3980,Z574,Z574⟩,Z1450,Z2257,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z860,Z4045,Z860,Z860⟩,(R u65 Z1670 65),Z2488,Z3337⟩,⟨⟨Z1048,Z4109,Z1048,Z1048⟩,Z1837,Z2660,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1086 70),(R Z4115 u112 112),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,Z2666⟩,⟨⟨Z368,Z3915,Z368,Z368⟩,Z1312,(R u121 Z2106 121),Z2797⟩,⟨⟨Z586,Z3985,Z586,Z586⟩,Z1459,Z2269,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z876,(R Z4050 u96 96),Z876,Z876⟩,(R u65 Z1681 65),(R u57 Z2499 57),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3801,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1142 71),Z4131,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨Z428,Z3932,Z428,Z428⟩,Z1356,Z2158,Z2833⟩,⟨⟨(R u70 Z673 70),Z4001,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R Z2326 u125 125),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z916,Z4066,Z916,Z916⟩,Z1724,(R Z2562 u58 58),Z3500⟩⟩,⟨⟨⟨Z189,Z3858,Z189,Z189⟩,⟨(R Z1210 u96 96),Z4147,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1978 7),Z2732⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,Z1383,Z2201,Z2856⟩,⟨⟨(R u71 Z726 71),Z4018,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1533 u96 96),(R Z2377 u112 112),(R u64 Z3268 64)⟩,⟨⟨Z952,(R Z4082 u112 112),Z952,Z952⟩,Z1760,(R Z2616 u59 59),Z3578⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u121 Z1258 121),Z4163,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z2034,Z2766⟩,⟨⟨Z525,Z3968,Z525,Z525⟩,Z1410,Z2232,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z832 65),Z4034,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1582 u96 96),(R Z2429 u112 112),(R u64 Z3284 64)⟩,⟨⟨Z1001,(R Z4098 u96 96),Z1001,Z1001⟩,Z1815,Z2647,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2676⟩,⟨⟨(R u65 Z399 65),Z3919,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1320 u122 122),Z2117,Z2803⟩,⟨⟨Z622,(R Z3989 u96 96),Z622,Z622⟩,Z1468,(R Z2275 u112 112),(R u57 Z3106 57)⟩,⟨⟨Z889,(R Z4054 u45 45),Z889,Z889⟩,Z1687,(R u121 Z2519 121),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1150 71),(R Z4135 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),Z2692⟩,⟨⟨Z437,Z3936,Z437,Z437⟩,(R Z1371 u123 123),(R Z2167 u122 122),Z2837⟩,⟨⟨(R u70 Z679 70),Z4006,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1505,Z2340,(R u64 Z3219 64)⟩,⟨⟨Z929,Z4070,Z929,Z929⟩,Z1731,(R Z2567 u58 58),Z3515⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3863,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨Z484,Z3955,Z484,Z484⟩,Z1388,(R Z2220 u123 123),(R u64 Z2861 64)⟩,⟨⟨(R u71 Z732 71),Z4022,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1540,Z2387,(R u64 Z3272 64)⟩,⟨⟨Z970,Z4086,Z970,Z970⟩,Z1780,Z2621,Z3598⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1269,Z4167,Z1269,Z1269⟩,Z2064,Z2782⟩,⟨⟨Z551,Z3973,Z551,Z551⟩,Z1417,Z2237,(R u57 Z2926 57)⟩,⟨⟨Z840,Z4038,Z840,Z840⟩,Z1586,(R Z2433 u112 112),Z3320⟩,⟨⟨Z1032,Z4102,Z1032,Z1032⟩,Z1824,Z2651,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1103 70),(R Z4123 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1889,Z2680⟩,⟨⟨(R u65 Z408 65),(R Z3923 u112 112),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1345 u59 59),(R Z2140 u58 58),Z2807⟩,⟨⟨Z633,Z3993,Z633,Z633⟩,(R Z1478 u125 125),Z2307,(R u57 Z3118 57)⟩,⟨⟨Z896,Z4058,Z896,Z896⟩,Z1698,(R u121 Z2528 121),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1156 71),(R Z4139 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),Z2696⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,Z1375,Z2181,Z2841⟩,⟨⟨(R u7 Z697 7),Z4010,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1516,Z2360,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z937,Z4074,Z937,Z937⟩,Z1742,Z2583,Z3566⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3875,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u57 Z1229 57),Z4155,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨Z506,Z3959,Z506,Z506⟩,Z1392,Z2224,Z2888⟩,⟨⟨Z758,Z4026,Z758,Z758⟩,Z1571,(R Z2406 u45 45),(R u64 Z3276 64)⟩,⟨⟨Z977,(R Z4090 u96 96),Z977,Z977⟩,Z1794,Z2630,Z3616⟩⟩,⟨⟨⟨Z315,Z3906,Z315,Z315⟩,(R Z1294 u58 58),(R u57 Z2078 57),Z2787⟩,⟨⟨Z557,Z3977,Z557,Z557⟩,(R Z1426 u96 96),Z2242,(R u121 Z2942 121)⟩,⟨⟨Z854,Z4042,Z854,Z854⟩,Z1608,(R u64 Z2449 64),Z3331⟩,⟨⟨Z1039,Z4106,Z1039,Z1039⟩,Z1830,Z2657,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3787,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1122 7),Z4127,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2684⟩,⟨⟨Z417,Z3927,Z417,Z417⟩,Z1350,Z2145,Z2817⟩,⟨⟨(R u70 Z664 70),(R Z3997 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,Z2315,(R Z3183 u58 58)⟩,⟨⟨Z903,Z4062,Z903,Z903⟩,Z1707,Z2537,Z3436⟩⟩,⟨⟨⟨Z161,Z3839,Z161,Z161⟩,⟨Z1186,(R Z4143 u112 112),Z1186,Z1186⟩,Z1958,Z2702⟩,⟨⟨Z468,Z3946,Z468,Z468⟩,Z1379,(R Z2194 u59 59),Z2847⟩,⟨⟨(R u71 Z717 71),Z4014,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1528 u96 96),Z2365,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z947,Z4078,Z947,Z947⟩,Z1746,(R Z2592 u122 122),Z3572⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3881,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u121 Z1251 121),Z4159,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2011,Z2758⟩,⟨⟨Z516,(R Z3964 u112 112),Z516,Z516⟩,Z1403,Z2228,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z824 65),Z4030,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2422,(R u64 Z3280 64)⟩,⟨⟨Z994,(R (R Z4094 u96 96) u112 112),Z994,Z994⟩,Z1799,(R Z2642 u123 123),Z3654⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3910,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1300,(R u121 Z2098 121),Z2792⟩,⟨⟨Z575,Z3981,Z575,Z575⟩,Z1451,Z2259,Z3052⟩,⟨⟨Z863,Z4046,Z863,Z863⟩,(R u65 Z1673 65),(R u57 Z2490 57),Z3339⟩,⟨⟨(R Z1051 u69 69),Z4111,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1839,Z2661,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1089 70),Z4116,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,Z2667⟩,⟨⟨(R u1 Z379 1),Z3916,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1317 u122 122),(R u121 Z2107 121),Z2800⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3986,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1460,(R Z2270 u112 112),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z878,Z4051,Z878,Z878⟩,(R u65 Z1682 65),(R u57 Z2502 57),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3803,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1144 71),(R (R Z4132 u45 45) u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),Z2689⟩,⟨⟨Z431,Z3933,Z431,Z431⟩,Z1360,Z2161,Z2834⟩,⟨⟨(R u70 Z674 70),Z4002,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1492,(R Z2327 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z921,Z4067,Z921,Z921⟩,Z1725,(R Z2563 u58 58),Z3508⟩⟩,⟨⟨⟨Z190,Z3859,Z190,Z190⟩,⟨(R Z1213 u96 96),Z4148,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1988 71),Z2736⟩,⟨⟨Z474,Z3952,Z474,Z474⟩,Z1384,Z2203,Z2857⟩,⟨⟨(R u71 Z727 71),(R Z4019 u96 96),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R Z2378 u112 112),(R u64 Z3269 64)⟩,⟨⟨Z954,Z4083,Z954,Z954⟩,Z1763,Z2617,Z3579⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u121 Z1260 121),Z4164,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2043,Z2777⟩,⟨⟨Z526,Z3970,Z526,Z526⟩,Z1411,Z2234,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z834 65),(R Z4035 u96 96),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1583 u96 96),(R Z2430 u112 112),Z3317⟩,⟨⟨Z1002,(R Z4099 u96 96),Z1002,Z1002⟩,Z1820,Z2648,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1099 70),Z4120,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1874 u5 5) u45 45),Z2677⟩,⟨⟨(R u65 Z402 65),Z3920,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1321 u122 122),Z2126,Z2804⟩,⟨⟨Z625,(R Z3990 u96 96),Z625,Z625⟩,Z1471,Z2303,(R u57 Z3110 57)⟩,⟨⟨Z892,(R Z4055 u112 112),Z892,Z892⟩,Z1693,(R u121 Z2522 121),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1152 71),(R Z4136 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2693⟩,⟨⟨Z440,Z3937,Z440,Z440⟩,(R Z1372 u123 123),(R Z2168 u122 122),Z2838⟩,⟨⟨Z682,Z4007,Z682,Z682⟩,Z1512,Z2341,(R Z3237 u59 59)⟩,⟨⟨Z931,Z4071,Z931,Z931⟩,Z1733,Z2570,Z3546⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3866,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u57 Z1223 57),Z4152,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨Z490,Z3956,Z490,Z490⟩,Z1389,(R Z2221 u123 123),Z2863⟩,⟨⟨Z735,(R Z4023 u45 45),Z735,Z735⟩,Z1541,Z2388,(R u64 Z3273 64)⟩,⟨⟨Z973,Z4087,Z973,Z973⟩,Z1784,Z2623,Z3610⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3903,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1291 u58 58),(R u57 Z2067 57),Z2783⟩,⟨⟨Z552,Z3974,Z552,Z552⟩,Z1421,Z2238,(R u57 Z2927 57)⟩,⟨⟨Z845,(R Z4039 u45 45),Z845,Z845⟩,Z1589,(R u64 Z2438 64),Z3321⟩,⟨⟨Z1034,Z4103,Z1034,Z1034⟩,Z1825,Z2653,Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z1105,(R Z4124 u112 112),Z1105,Z1105⟩,Z1892,Z2681⟩,⟨⟨(R u65 Z409 65),(R Z3924 u112 112),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1346 u59 59),(R Z2141 u58 58),Z2811⟩,⟨⟨(R u6 Z650 6),Z3994,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1479 u125 125),Z2309,(R u57 Z3123 57)⟩,⟨⟨Z897,Z4059,Z897,Z897⟩,Z1701,(R u121 Z2529 121),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1163,(R Z4140 u112 112),Z1163,Z1163⟩,(R u70 Z1949 70),Z2697⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,Z1376,Z2185,Z2843⟩,⟨⟨(R u7 Z703 7),Z4011,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2361,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z939,Z4075,Z939,Z939⟩,Z1743,(R Z2588 u122 122),Z3568⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3876,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u57 Z1232 57),Z4156,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨Z507,Z3960,Z507,Z507⟩,Z1393,Z2225,Z2889⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4027,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1572,Z2419,(R u64 Z3277 64)⟩,⟨⟨Z979,(R Z4091 u96 96),Z979,Z979⟩,Z1795,Z2632,Z3620⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),(R u57 Z2080 57),Z2788⟩,⟨⟨Z563,Z3978,Z563,Z563⟩,(R Z1427 u96 96),Z2251,(R u121 Z2943 121)⟩,⟨⟨Z856,Z4043,Z856,Z856⟩,Z1640,Z2450,Z3333⟩,⟨⟨Z1041,Z4107,Z1041,Z1041⟩,Z1833,Z2658,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3789,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1127 7),Z4128,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1902 u69 69),Z2685⟩,⟨⟨Z421,Z3928,Z421,Z421⟩,Z1351,Z2147,Z2819⟩,⟨⟨(R u70 Z667 70),(R Z3998 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,Z2317,Z3204⟩,⟨⟨Z905,Z4063,Z905,Z905⟩,Z1710,Z2541,Z3437⟩⟩,⟨⟨⟨Z163,Z3840,Z163,Z163⟩,⟨Z1193,(R Z4144 u112 112),Z1193,Z1193⟩,(R u7 Z1973 7),Z2721⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,Z1380,(R Z2195 u59 59),Z2849⟩,⟨⟨(R u71 Z720 71),Z4015,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1529 u96 96),Z2372,(R u64 Z3265 64)⟩,⟨⟨Z949,Z4079,Z949,Z949⟩,Z1751,(R Z2593 u122 122),Z3574⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3882,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u121 Z1252 121),Z4160,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2016,Z2759⟩,⟨⟨Z521,Z3965,Z521,Z521⟩,Z1404,Z2229,Z2908⟩,⟨⟨(R u65 Z826 65),Z4031,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1578,Z2424,(R u64 Z3281 64)⟩,⟨⟨Z998,(R Z4095 u96 96),Z998,Z998⟩,Z1800,(R Z2644 u123 123),Z3656⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3912,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1301,(R u121 Z2100 121),Z2793⟩,⟨⟨Z577,Z3982,Z577,Z577⟩,Z1455,Z2263,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z872,Z4047,Z872,Z872⟩,(R u65 Z1675 65),(R u57 Z2493 57),Z3341⟩,⟨⟨(R Z1053 u69 69),Z4112,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1841,Z2662,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1872228 ok1872228)
