import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 9298240007368016167084) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 14630821978) (lf 15503646887) (lf 15503646887)) (lf 69823350956091) (lf 122609976533143)) (node (node (lf 1187857) (lf 9445818464107210014928) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 14362484822) (lf 12684992677) (lf 12684992677)) (lf 14161584323) (lf 69825364418591)) (node (node (lf 3246771085906328846344) (lf 141304224653533) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 29140480991253) (lf 125356808634426) (lf 29140480991253) (lf 29140480991253)) (lf 119311039013063) (lf 1876069)) (node (node (lf 3468267126628559306774) (lf 3244303) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 16711622809) (lf 16644915306) (lf 16711622809) (lf 16711622809)) (lf 14027448519) (lf 16712016101))) (node (node (node (lf 565253) (lf 69826438324271) (lf 565253) (lf 565253)) (node (lf 12416589989) (lf 1187975) (lf 12416589989) (lf 12416589989)) (lf 140200686117051) (lf 136903762043033)) (node (node (lf 12013723795) (lf 1007699) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 7969822190145161576584) (lf 4686022498755334094910) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846776247694688404) (lf 138551351017536) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262142083443753096) (lf 130307766132901)) (node (node (lf 106113677910169) (lf 3227943) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 14027448525) (lf 131407546245347))) (node (node (node (lf 13490135177) (lf 140203773485263) (lf 13490135177) (lf 13490135177)) (node (lf 58827831877675) (lf 14362402902) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751483038) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 8523800679) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 100067638165556) (lf 16174686383) (lf 16174686383)) (lf 56630687883331) (lf 17248788689)) (node (node (lf 120409073901723) (lf 141304358969537) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 15704342612) (lf 105015642841239) (lf 105015642841239)) (lf 981897982156300482) (lf 131407277777095)) (node (node (lf 11476983971) (lf 3342673) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 5839151123) (lf 62129722712109))) (node (node (node (lf 1679533) (lf 508967238280806448) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 17046757502) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 12839492372788972978204)) (node (node (lf 118207768879251) (lf 8523849851) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 109963377180726) (lf 3959840787) (lf 3959840787)) (lf 8486466157489772093574) (lf 6778806307)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297269) (lf 131956025983066) (lf 136901614297269) (lf 136901614297269)) (lf 15906480331) (lf 62129454243913)) (node (node (lf 125906229436579) (lf 10201636888) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 4280059004650550493204) (lf 139104396091627)))) (node (node (node (node (lf 1597573) (lf 9298240007367613317292) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 15436128358) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 999917878962077846)) (node (node (lf 663569) (lf 9445818464106941382832) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 15302008932) (lf 1433647) (lf 1433647)) (lf 15235342531) (lf 17114587355)) (node (node (lf 88520954929301) (lf 140754468831452) (lf 88520954929301) (lf 88520954929301)) (node (lf 4279914871868140961828) (lf 16644522042) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 119311039013061) (lf 59930162274341)) (node (node (lf 14966595743) (lf 3227925) (lf 14966595743) (lf 14966595743)) (node (lf 4501284810151336230938) (lf 138554572243056) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 14966972619) (lf 16175145161))) (node (node (node (lf 1613957) (lf 132507192090855) (lf 1613957) (lf 1613957)) (node (lf 15637880997) (lf 12080701492) (lf 15637880997) (lf 15637880997)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 7748434236364146507923) (lf 679987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 105563317338136) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 14967087313)) (node (node (lf 50031738724379) (lf 140203773386943) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 119860189937736) (lf 34638441930775) (lf 34638441930775)) (lf 58829979607107) (lf 1062977070778040484)) (node (node (lf 10805813401) (lf 3211569) (lf 10805813401) (lf 10805813401)) (lf 855787295844155546) (lf 14027432137) (lf 131407411962059))) (node (node (node (lf 630801) (lf 9372026984762366017742) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 15301927012) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 2398355985748246003744) (lf 999920078253801626)) (node (node (lf 810733705035423876) (lf 7986798647) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 132504104607917) (lf 12080283700) (lf 132504104607917) (lf 132504104607917)) (lf 118210990497987) (lf 14564335777)) (node (node (lf 981886983818403986) (lf 141304224751857) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 828762948696850582) (lf 17046683732) (lf 828762948696850582) (lf 828762948696850582)) (lf 1679437) (lf 131407143526567)) (node (node (lf 15235113123) (lf 3342687) (lf 15235113123) (lf 15235113123)) (lf 68723570810925) (lf 14698569923) (lf 68726792478797))) (node (node (node (lf 647185) (lf 132507192107217) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 12080783412) (lf 4094009387) (lf 4094009387)) (lf 106115288670369) (lf 139103053766861)) (node (node (lf 100615985488019) (lf 8523833451) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 125356540198966) (lf 12148170899) (lf 12148170899)) (lf 57729259987013) (lf 7181459523)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (node (lf 12416639129) (lf 126459138850916) (lf 12416639129) (lf 12416639129)) (lf 14832738501) (lf 128108608659657)) (node (node (lf 125906229502117) (lf 12214902838) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 65426915254295) (lf 130307900350669)))) (node (node (node (node (lf 1335443) (lf 69826572574823) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 16107217008) (lf 11208532105) (lf 11208532105)) (lf 69823216705583) (lf 48934106603545)) (node (node (lf 1712273) (lf 958563) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 15704662122) (lf 3154468903) (lf 3154468903)) (lf 1613893) (lf 14967038111)) (node (node (lf 88520954912905) (lf 1153060608667254972) (lf 88520954912905) (lf 88520954912905)) (node (lf 4279914871868140847124) (lf 12885590080) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 119310502109321) (lf 4280113054993776934948)) (node (node (lf 12819095703) (lf 3277083) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559987) (lf 139654889193596) (lf 105016045559987) (lf 105016045559987)) (lf 16040845519) (lf 61030211084387))) (node (node (node (lf 581639) (lf 140203907735783) (lf 581639) (lf 581639)) (node (lf 15637815433) (lf 12483354682) (lf 15637815433) (lf 15637815433)) (lf 140200551866551) (lf 122610379350227)) (node (node (lf 46732801122323) (lf 1728691) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 1026932878448541828) (lf 17248805081)) (node (node (lf 10404368998033204142098) (lf 1153061708313116862) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4353683833214512447510) (lf 131954818023496) (lf 4353683833214512447510) (lf 4353683833214512447510)) (lf 129206509478091) (lf 1892455)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 8855378520966094717072) (lf 1071986469458690218))) (node (node (node (lf 1286289) (lf 9372026984762097385646) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 292766964886405152) (lf 51133398294605)) (node (node (lf 47830836387863) (lf 141303956054201) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (lf 127008023060679) (lf 1153043565163249824)) (node (node (lf 2214830101) (lf 141304224686273) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558581) (lf 128657222615126) (lf 35737953558581) (lf 35737953558581)) (lf 6241787981) (lf 1071984270166999206)) (node (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 51133264076869) (lf 62129722662957))) (node (node (node (lf 1695889) (lf 132507191877809) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 12483436602) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 1135028616763637916)) (node (node (lf 6715326495144419672198) (lf 8255266875) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 16644489270) (lf 12550824099) (lf 12550824099)) (lf 3246987285079943315464) (lf 15369789635)) (node (node (lf 1302559) (lf 3178765) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 138553766936676) (lf 106115288703129) (lf 106115288703129)) (lf 1695823) (lf 16175145191)) (node (node (lf 56628540203047) (lf 12885991488) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697964) (lf 4353827965996922093590) (lf 139104396091621)))) (node (node (node (node (lf 1089541) (lf 69826572574767) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 16912523388) (lf 15637815463) (lf 15637815463)) (lf 96111964126363120197550110) (lf 16711885015)) (node (node (lf 10403094675) (lf 974947) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 2031761) (lf 7449600047) (lf 7449600047)) (lf 55531042021443) (lf 140202699612375)) (node (node (lf 6789122479188201341064) (lf 572024230805094462) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447589) (lf 126456722931776) (lf 103916265447589) (lf 103916265447589)) (lf 7969930299079227113608) (lf 128108474425541)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 62127843418185) (lf 4501501009324950700074))) (node (node (node (lf 1630343) (lf 140203907735727) (lf 1630343) (lf 1630343)) (node (lf 1044936279761125512) (lf 13422878792) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 140200551833759) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 8389566517) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 131951596797976) (lf 11879702701) (lf 11879702701)) (lf 56629748359235) (lf 17248805025)) (node (node (lf 120407060603027) (lf 17249067261) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 14362001492) (lf 105015777091751) (lf 105015777091751)) (lf 120410416439491) (lf 4353900032388126785574)) (node (node (lf 11208532131) (lf 3227975) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 5704933443) (lf 1941613))) (node (node (node (lf 1417349) (lf 62129856913457) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 2031751) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744825) (lf 68725718605853)) (node (node (lf 84022336846697872777953286) (lf 140754200232120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (lf 127008023109831) (lf 1859683)) (node (node (lf 6241624093) (lf 17249018049) (lf 6241624093) (lf 6241624093)) (node (lf 1405158271937331224) (lf 139652339056726) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 7315628109) (lf 1071983720075411622)) (node (node (lf 12148056227) (lf 1106053) (lf 12148056227) (lf 12148056227)) (lf 103916399665309) (lf 3394597273064513765396) (lf 68726792429613))) (node (node (node (lf 1433759) (lf 132507057660081) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 13422960712) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 7896026205551422750854) (lf 563017031416119356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638579237) (lf 109963645616186) (lf 31339638579237) (lf 31339638579237)) (lf 114912455614661) (lf 15504007331)) (node (node (lf 2080595991) (lf 3293453) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280857) (lf 16644882534) (lf 136901614280857) (lf 136901614280857)) (lf 6375989323) (lf 136905372803301)) (node (node (lf 12282290339) (lf 1089620) (lf 12282290339) (lf 12282290339)) (lf 9298023808193998979228) (lf 122610110881991) (lf 139104396091565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8855504637150434525356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 15301640197) (lf 100617059360931) (lf 100617059360931)) (lf 35738356211743) (lf 999917878962176198)) (node (node (lf 139273) (lf 9445818464107210014896) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 14630469649) (lf 15906218149) (lf 15906218149)) (lf 15235326147) (lf 12913148743045081579550)) (node (node (lf 3246879176145877778452) (lf 141304224653501) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 33538930286629) (lf 126456320278586) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035271) (lf 59930430971973)) (node (node (lf 10805829787) (lf 3260687) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 138554169589866) (lf 1531963) (lf 1531963)) (lf 14966989007) (lf 15638241481))) (node (node (node (lf 1122437) (lf 69826438291535) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 10200743943) (lf 11879620745) (lf 11879620745)) (lf 106115691372719) (lf 16711885001)) (node (node (lf 14161207443) (lf 1007667) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 98966247473176) (lf 11745452199) (lf 11745452199)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 7969822190145161560200) (lf 141304358887647) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163456660) (lf 139650862661696) (lf 846777897163456660) (lf 846777897163456660)) (lf 1663051) (lf 128108474179749)) (node (node (lf 10805829785) (lf 3309863) (lf 10805829785) (lf 10805829785)) (lf 102816351084699) (lf 14027448521) (lf 131407546245323))) (node (node (node (lf 7379382255801213173892) (lf 140203773485231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 14630469639) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588483047582) (lf 120410684874907)) (node (node (lf 702645114753925252) (lf 8523800663) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132504104607919) (lf 102266661453876) (lf 132504104607919) (lf 132504104607919)) (lf 56630687948871) (lf 14832771233)) (node (node (lf 120409073868947) (lf 17249067249) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 16107044948) (lf 105015642742935) (lf 105015642742935)) (lf 1053955576194228418) (lf 131407277777063)) (node (node (lf 12013854883) (lf 3277149) (lf 12013854883) (lf 12013854883)) (lf 68723839311925) (lf 14698602707) (lf 68726792478821))) (node (node (node (lf 918828892453732484) (lf 508967238012370992) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 10200743953) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557105825) (lf 14832853197)) (node (node (lf 100615985504407) (lf 8389615723) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 12214501430) (lf 12282405043) (lf 12282405043)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 10805813397) (lf 3195139) (lf 10805813397) (lf 10805813397)) (node (lf 12953526455) (lf 16644784218) (lf 12953526455) (lf 12953526455)) (lf 14027432133) (lf 62129454227529)) (node (node (lf 12148121765) (lf 12080021509) (lf 12148121765) (lf 12148121765)) (lf 106115557138589) (lf 1761367) (lf 132507057873101)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 15704342533) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 34638576148527) (lf 999917328870719638)) (node (node (lf 1187977) (lf 9445818463007429755056) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 15435874321) (lf 3288719399) (lf 3288719399)) (lf 14161633475) (lf 14967070879)) (node (node (lf 84122774184073) (lf 140754468831420) (lf 84122774184073) (lf 84122774184073)) (node (lf 4279914871868140961812) (lf 138550948364346) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 128107132035269) (lf 4280131071041755430980)) (node (node (lf 10671579287) (lf 3211543) (lf 10671579287) (lf 10671579287)) (node (lf 4501284810151336165402) (lf 139654083887216) (lf 4501284810151336165402) (lf 4501284810151336165402)) (lf 16040714443) (lf 16712016073))) (node (node (node (lf 73735) (lf 140203907735787) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 12214255623) (lf 15637717129) (lf 15637717129)) (lf 140200686117023) (lf 1117012018962432152)) (node (node (lf 1220629) (lf 4501537042519412064306) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 109961363914776) (lf 16040452263) (lf 16040452263)) (lf 918844288368394372) (lf 17248805085)) (node (node (lf 32437673615379) (lf 140754603065566) (lf 32437673615379) (lf 32437673615379)) (node (lf 31339772698647) (lf 125357748158536) (lf 31339772698647) (lf 31339772698647)) (lf 12175256455500821782594) (lf 1044961022799544484)) (node (node (lf 12953329821) (lf 3309873) (lf 12953329821) (lf 12953329821)) (lf 846779546229620890) (lf 132505178579145) (lf 131407411765419))) (node (node (node (lf 630789) (lf 9372026984762366017710) (lf 630789) (lf 630789)) (node (lf 96218878664867) (lf 15435874311) (lf 96218878664867) (lf 96218878664867)) (lf 292768064666533936) (lf 990912328639266970)) (node (node (lf 1237015) (lf 7986667575) (lf 1237015) (lf 1237015)) (node (lf 16174817457) (lf 117659824472116) (lf 16174817457) (lf 16174817457)) (lf 127007083520195) (lf 17248690337)) (node (node (lf 981886983952621714) (lf 17249050873) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855785096552431766) (lf 119861129461846) (lf 855785096552431766) (lf 855785096552431766)) (lf 5167996997) (lf 127008828350631)) (node (node (lf 8338730055520019054755) (lf 3342701) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810909) (lf 14698569875) (lf 68726792478765))) (node (node (node (lf 9961593105864873607174) (lf 132507192107185) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 12214255633) (lf 3288703013) (lf 3288703013)) (lf 7121298999747529801888) (lf 139103053766813)) (node (node (lf 118208171532435) (lf 8523833435) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (lf 48933703852103) (lf 7181459491)) (node (node (lf 14832345237) (lf 3178761) (lf 14832345237) (lf 14832345237)) (node (lf 16711622839) (lf 128658162139236) (lf 16711622839) (lf 16711622839)) (lf 15906480325) (lf 15638257893)) (node (node (lf 8412526040113556504708) (lf 12482723845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971885) (lf 52232641372183) (lf 130307900350637)))) (node (node (node (node (lf 1597587) (lf 62129856897103) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 2031621) (lf 15637733541) (lf 15637733541)) (lf 69823216705567) (lf 48934106505241)) (node (node (lf 1812127763) (lf 958547) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 16107044881) (lf 4228243499) (lf 4228243499)) (lf 46734143692867) (lf 17114587343)) (node (node (lf 119307280490633) (lf 2089087) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447603) (lf 117660629778496) (lf 103916265447603) (lf 103916265447603)) (lf 128106595131529) (lf 4280131069392286416932)) (node (node (lf 14966579351) (lf 3178785) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 8781650092566125297862) (lf 61030211084331))) (node (node (node (lf 1122439) (lf 132507192058063) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 12885426183) (lf 828759099600830600) (lf 828759099600830600)) (lf 140200551866543) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 15168323762) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 125354526933016) (lf 62126769446959) (lf 62126769446959)) (lf 1026932878649892996) (lf 14967054497)) (node (node (lf 102815008792731) (lf 140203706269886) (lf 102815008792731) (lf 102815008792731)) (node (lf 4353710855362368028694) (lf 16644636744) (lf 4353710855362368028694) (lf 4353710855362368028694)) (lf 120410282221763) (lf 61029808365607)) (node (node (lf 2617548835) (lf 3277119) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 1728595) (lf 1071986469458493610))) (node (node (node (lf 1417361) (lf 9372022478413690945710) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421857) (lf 68725718605909)) (node (node (lf 47832447000599) (lf 136904835801273) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (lf 118211393151171) (lf 1153043565163184288)) (node (node (lf 4093911069) (lf 17249050817) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 131955757547606) (lf 31339772813337) (lf 31339772813337)) (lf 7315529805) (lf 8781695141208057757862)) (node (node (lf 10773132750418740527108) (lf 3187075) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557187741) (lf 51133264076821) (lf 68727060930637))) (node (node (node (lf 1302663) (lf 141303419347177) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 12885426193) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 1826911)) (node (node (lf 7895918115861830975622) (lf 8255135803) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 138550679928886) (lf 12550824083) (lf 12550824083)) (lf 3837319124235667931144) (lf 15369789603)) (node (node (lf 2214846487) (lf 3195149) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 139653278580836) (lf 136902151184565) (lf 136902151184565)) (lf 5436465223) (lf 136904835915977)) (node (node (lf 10846928735012479320070) (lf 13422362629) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9298023808194401697948) (lf 4353854988144777674774) (lf 132507057823949)))) (node (node (node (node (lf 73733) (lf 69826438324327) (lf 73733) (lf 73733)) (node (lf 12416508041) (lf 17046683653) (lf 12416508041) (lf 12416508041)) (lf 106115691405495) (lf 14564384921)) (node (node (lf 12013707411) (lf 974931) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 572024230804963390) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163571364) (lf 128655746220096) (lf 846777897163571364) (lf 846777897163571364)) (lf 8560226109437932765320) (lf 128108474425509)) (node (node (lf 35736342749209) (lf 3195173) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 12396576851988690042896) (lf 4058770143806306730026))) (node (node (node (lf 1122313) (lf 140203773485287) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230536) (lf 688135) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 7084410014100092207262) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 7852564565) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 16644243480) (lf 106114751783085) (lf 106114751783085)) (lf 47834058006599) (lf 14832836817)) (node (node (lf 120409073885339) (lf 141304359002305) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 14630469716) (lf 105015777091735) (lf 105015777091735)) (lf 129206509461699) (lf 4353927054535982366758)) (node (node (lf 11476967587) (lf 3195211) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 5704933395) (lf 62129722712165))) (node (node (node (lf 1679493) (lf 62129722695761) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 16912449543) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 68725718556749)) (node (node (lf 84023517438318590189256710) (lf 136904768684216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 139650057355316) (lf 3691405347) (lf 3691405347)) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 10805813403) (lf 17248952513) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719541) (lf 125358956118106) (lf 106115288719541) (lf 106115288719541)) (lf 14027432139) (lf 1908841)) (node (node (lf 15369281699) (lf 1187845) (lf 15369281699) (lf 15369281699)) (lf 139100906021045) (lf 4280059004650550607892) (lf 110016382146554406048989228))) (node (node (node (lf 1695903) (lf 141303419314385) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 688145) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 1253401) (lf 563017031415988284) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 12482936890) (lf 31339638579221) (lf 31339638579221)) (lf 119310502125765) (lf 15772442819)) (node (node (lf 4228112407) (lf 3326221) (lf 4228112407) (lf 4228112407)) (node (lf 12953526425) (lf 138553901154406) (lf 12953526425) (lf 12953526425)) (lf 6375989319) (lf 132506789388489)) (node (node (lf 15503515811) (lf 14362001413) (lf 15503515811) (lf 15503515811)) (lf 1564735) (lf 119311441649815) (lf 139104127590605))))) (node (node (node (node (node (lf 1204357) (lf 9298240007368015970476) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 15301910628) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956087) (lf 999917878962176150)) (node (node (lf 270353) (lf 8892402629997261095088) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 14630920282) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 14967070935)) (node (node (lf 3246879172297385738248) (lf 141304224522429) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 31339638464533) (lf 128655343566906) (lf 31339638464533) (lf 31339638464533)) (lf 114912455614601) (lf 59930430971941)) (node (node (lf 10805829783) (lf 3293455) (lf 10805829783) (lf 10805829783)) (node (lf 2287666513556575436826) (lf 139653681234026) (lf 2287666513556575436826) (lf 2287666513556575436826)) (lf 16040730831) (lf 136905372803273))) (node (node (node (lf 1220741) (lf 69826438291503) (lf 1220741) (lf 1220741)) (node (lf 15637815461) (lf 10201653272) (lf 15637815461) (lf 15637815461)) (lf 106115691372703) (lf 14564270233)) (node (node (lf 12013756563) (lf 811091) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 100065759117336) (lf 12819226795) (lf 12819226795)) (lf 125907571876035) (lf 9371950412022486253726)) (node (node (lf 1269787) (lf 141304358887615) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 13422461000) (lf 1499191) (lf 1499191)) (lf 58829979623499) (lf 130307497435301)) (node (node (lf 12953329823) (lf 3195179) (lf 12953329823) (lf 12953329823)) (lf 855787295844221098) (lf 132505178595529) (lf 131407546245291))) (node (node (node (lf 237585) (lf 140203773452495) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 14630838362) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 999920078253867210)) (node (node (lf 810731505810817156) (lf 8523800631) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460909) (lf 105565196386356) (lf 12953460909) (lf 12953460909)) (lf 98530627489893313900199942) (lf 17248788641)) (node (node (lf 837756402579759250) (lf 141304358904001) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530086) (lf 2031700) (lf 855785096552530086) (lf 855785096552530086)) (lf 1053962173398221003) (lf 128108608413863)) (node (node (lf 15235080355) (lf 3342685) (lf 15235080355) (lf 15235080355)) (lf 68723839311917) (lf 14430134467) (lf 59930565189709))) (node (node (node (lf 253969) (lf 132507192107241) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 10201735192) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728433) (lf 16980353243)) (node (node (lf 118208171548823) (lf 8389615707) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 117659958689846) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 6913024067)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719513) (lf 138553095848026) (lf 106115288719513) (lf 106115288719513)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 15369347237) (lf 12080685108) (lf 15369347237) (lf 15369347237)) (lf 139101174472885) (lf 52232775721031) (lf 132507057873069)))) (node (node (node (node (lf 1335431) (lf 62129856929895) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 15704563818) (lf 11879637157) (lf 11879637157)) (lf 34638576148511) (lf 1777753)) (node (node (lf 1319057) (lf 974965) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 15436226662) (lf 4228259887) (lf 4228259887)) (lf 15235375299) (lf 14967038159)) (node (node (lf 101715094462613) (lf 140754468700348) (lf 101715094462613) (lf 101715094462613)) (node (lf 4279896855820162596884) (lf 139650460008506) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 114912455598217) (lf 4280131071041755430948)) (node (node (lf 12819095707) (lf 3227927) (lf 12819095707) (lf 12819095707)) (node (lf 4501275802401721630746) (lf 16913465468) (lf 4501275802401721630746) (lf 4501275802401721630746)) (lf 14966972615) (lf 9150666052579048063176))) (node (node (node (lf 188423) (lf 132507192090831) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 12214919222) (lf 12416589961) (lf 12416589961)) (lf 105015911309487) (lf 1794139)) (node (node (lf 46730922074131) (lf 1859795) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 10201235480) (lf 16040583343) (lf 16040583343)) (lf 8412634141899923931268) (lf 14967087265)) (node (node (lf 50031738740763) (lf 140754603065534) (lf 50031738740763) (lf 50031738740763)) (node (lf 4353710855362368127014) (lf 126457259802696) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 113813212455107) (lf 1062975421309026468)) (node (node (lf 12953329817) (lf 3178809) (lf 12953329817) (lf 12953329817)) (lf 855786745484361882) (lf 16174948557) (lf 129207851638955))) (node (node (node (lf 630829) (lf 8855513644349823500462) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 292768064666533920) (lf 999919527894007962)) (node (node (lf 47830433718291) (lf 141303956185305) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497320592) (lf 119858847760436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118211393167559) (lf 1153043565163249872)) (node (node (lf 1286173) (lf 141304224751809) (lf 1286173) (lf 1286173)) (node (lf 855784546461073558) (lf 125358687682646) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 981902380672499858) (lf 68727060930661))) (node (node (node (lf 1302673) (lf 141303419363561) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 12215001142) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545776) (lf 16980353229)) (node (node (lf 118209782145171) (lf 8523833403) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 128655075131446) (lf 12282388643) (lf 12282388643)) (lf 48933703852101) (lf 15504023779)) (node (node (lf 14832607389) (lf 3211529) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297241) (lf 131956697071716) (lf 136901614297241) (lf 136901614297241)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 4353854988144777773126) (lf 139104127639757)))) (node (node (node (node (lf 1597603) (lf 62129856897071) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 2031749) (lf 12416589991) (lf 12416589991)) (lf 69823216672815) (lf 48933972287513)) (node (node (lf 3025491222364862709779) (lf 958515) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 17114587295)) (node (node (lf 119309428007061) (lf 69826438225983) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740197) (lf 119859653066816) (lf 101716973740197) (lf 101716973740197)) (lf 128107668971721) (lf 4280131071041755185188)) (node (node (lf 14966841503) (lf 3244321) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 1712209) (lf 59930565173291))) (node (node (node (lf 1237127) (lf 132507192058031) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230564) (lf 12886007872) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 140200551866527) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 8389566565) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 126454038577176) (lf 62126769446957) (lf 62126769446957)) (lf 1630279) (lf 17248805073)) (node (node (lf 120407194837147) (lf 141304359002361) (lf 120407194837147) (lf 120407194837147)) (node (lf 4353710854812276670486) (lf 138551887888456) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 129206375243971) (lf 4353927054535982596166)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 5839167571) (lf 1062978719843958954))) (node (node (node (lf 1679505) (lf 1974385) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 16107233392) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744829) (lf 51133398294557)) (node (node (lf 47832446984211) (lf 140754200363224) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 131953475846196) (lf 3557187619) (lf 3557187619)) (lf 127007486173379) (lf 1153043564894748832)) (node (node (lf 6241394717) (lf 17249018097) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558553) (lf 16644751446) (lf 35737953558553) (lf 35737953558553)) (lf 6241755205) (lf 1044962122311188646)) (node (node (lf 10773348923200854310916) (lf 3219847) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139101174472891) (lf 48933972254741) (lf 68727060930605))) (node (node (node (lf 1433735) (lf 132507057856721) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 12886089792) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 52232909938767)) (node (node (lf 7896026202252887867526) (lf 2072701) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6863008549520194945170) (lf 139650191573046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 3837319128084159971336) (lf 15772475619)) (node (node (lf 4228128799) (lf 3244301) (lf 4228128799) (lf 4228128799)) (node (lf 12416622745) (lf 128658296356966) (lf 12416622745) (lf 12416622745)) (lf 6376005711) (lf 16712016103)) (node (node (lf 10847144907794593103878) (lf 13422862408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9298023808194401632412) (lf 4353854987594686316566) (lf 132507057823917)))) (node (node (node (node (lf 172037) (lf 61030076833839) (lf 172037) (lf 172037)) (node (lf 15637880999) (lf 17046741118) (lf 15637880999) (lf 15637880999)) (lf 106115691405487) (lf 136903762043081)) (node (node (lf 14161191059) (lf 974899) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 7969822190145161576596) (lf 572024230268092478) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163571348) (lf 131954281152576) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262138234951729288) (lf 130307497681061)) (node (node (lf 10625473221738958618640) (lf 3227941) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276715) (lf 12396716465226540220432) (lf 4501501009324950503466))) (node (node (node (lf 9739988966106397196292) (lf 131407411994831) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432214152) (lf 1106004) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 9371810785588751548590) (lf 122610245066955)) (node (node (lf 99516071190675) (lf 7852564533) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 138548666662936) (lf 132503030849709) (lf 132503030849709)) (lf 56630151028807) (lf 17248788697)) (node (node (lf 102815008776339) (lf 141304358969585) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 15301640276) (lf 101717107859607) (lf 101717107859607)) (lf 129207314800843) (lf 4353927053985891008550)) (node (node (lf 12013838499) (lf 3293515) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 6107619411) (lf 68727060930667))) (node (node (node (lf 1417373) (lf 508967238281003088) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 16912539772) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744801) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 1153058409375531192) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (lf 8486430125394151096454) (lf 7181475939)) (node (node (lf 10537361557) (lf 9482770506747171700928) (lf 10537361557) (lf 10537361557)) (node (lf 12416639157) (lf 126458467762266) (lf 12416639157) (lf 12416639157)) (lf 13758980293) (lf 62129454243941)) (node (node (lf 99517413499043) (lf 1187973) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 4280040988602572242964) (lf 110016824881924623227781164))) (node (node (node (lf 1695919) (lf 141303419314353) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 1187924) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 4612235521360850026556) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834789) (lf 117660227125306) (lf 33538661834789) (lf 33538661834789)) (lf 128106595147973) (lf 15772442787)) (node (node (lf 6375596055) (lf 3162383) (lf 6375596055) (lf 6375596055)) (node (lf 16711688377) (lf 139653412798566) (lf 16711688377) (lf 16711688377)) (lf 7449862223) (lf 16175145189)) (node (node (lf 12282355879) (lf 14362386518) (lf 12282355879) (lf 12282355879)) (lf 35738356244535) (lf 122609976631495) (lf 139104127590573))))) (node (node (node (node (node (lf 1335429) (lf 9298226494919463764140) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 15435874309) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956079) (lf 972895731106496662)) (node (node (lf 401425) (lf 9445818464107209818288) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 15301640209) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161600707) (lf 14967070927)) (node (node (lf 3246879176145877762056) (lf 139104127525053) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 2213861519564692815892) (lf 131953878499386) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 128107668906183) (lf 57731139018789)) (node (node (lf 12819112095) (lf 3326223) (lf 12819112095) (lf 12819112095)) (node (lf 4501284810151336230954) (lf 16644964464) (lf 4501284810151336230954) (lf 4501284810151336230954)) (lf 13893198023) (lf 16712081641))) (node (node (node (lf 1351813) (lf 110620845065368920025317422) (lf 1351813) (lf 1351813)) (node (lf 12416491657) (lf 12080021511) (lf 12416491657) (lf 12416491657)) (lf 140200686117047) (lf 16711884953)) (node (node (lf 14161240211) (lf 811059) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 102264782405656) (lf 16040452267) (lf 16040452267)) (lf 125907840311491) (lf 14967087321)) (node (node (lf 32437539397651) (lf 141304358756543) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638441930791) (lf 117661166649416) (lf 34638441930791) (lf 34638441930791)) (lf 58829979639883) (lf 1062977070778040516)) (node (node (lf 106113677893785) (lf 3309867) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844221082) (lf 16174948559) (lf 130307900137643))) (node (node (node (lf 368657) (lf 140203773452463) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 15301640199) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 999920078253867162)) (node (node (lf 810733704834072708) (lf 7986798679) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16174686381) (lf 109963242962996) (lf 16174686381) (lf 16174686381)) (lf 113812943986883) (lf 17248755921)) (node (node (lf 981871590655615122) (lf 17249067201) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552530070) (lf 16912449620) (lf 855785096552530070) (lf 855785096552530070)) (lf 1053962173263995074) (lf 131407143526599)) (node (node (lf 12013887651) (lf 3318163) (lf 12013887651) (lf 12013887651)) (lf 68723839311901) (lf 14430134419) (lf 59930565189677))) (node (node (node (lf 385041) (lf 141303419363565) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 12080021521) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 14832853149)) (node (node (lf 118209782161559) (lf 8389615675) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170915) (lf 119858981978166) (lf 12148170915) (lf 12148170915)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 14832378013) (lf 3227907) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184567) (lf 139652607492186) (lf 136902151184567) (lf 136902151184567)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 15369412773) (lf 12214255621) (lf 15369412773) (lf 15369412773)) (lf 139101174472877) (lf 52232775720983) (lf 139104127639781)))) (node (node (node (node (lf 1597575) (lf 69826572574827) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 16107044869) (lf 12416508069) (lf 12416508069)) (lf 69823216705591) (lf 48934106603593)) (node (node (lf 1450129) (lf 1007733) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 15704342545) (lf 7449485359) (lf 7449485359)) (lf 8338874188302428700867) (lf 17114587351)) (node (node (lf 119307280507017) (lf 139104060407996) (lf 119307280507017) (lf 119307280507017)) (node (lf 4279914870218672078868) (lf 109964048269376) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 128107668906181) (lf 3984965149814424109092)) (node (node (lf 14966579355) (lf 3277079) (lf 14966579355) (lf 14966579355)) (node (lf 4501284809600976371738) (lf 17047683198) (lf 4501284809600976371738) (lf 4501284809600976371738)) (lf 16040714439) (lf 1925227))) (node (node (node (lf 319495) (lf 132507192090799) (lf 319495) (lf 319495)) (node (lf 15637881009) (lf 12482723847) (lf 15637881009) (lf 15637881009)) (lf 105015911309471) (lf 52233044189267)) (node (node (lf 46731190509587) (lf 1859763) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026930679425286276) (lf 14967054545)) (node (node (lf 50031738707987) (lf 140754602934462) (lf 50031738707987) (lf 50031738707987)) (node (lf 4353710855362368126998) (lf 128656283091016) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 7084274890716363292816) (lf 3211577) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 16174948553) (lf 1071986469458690250))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762365821102) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 292768064398032928) (lf 1810525)) (node (node (lf 30238650343447) (lf 141303956185273) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (lf 127007486189767) (lf 999920078052524192)) (node (node (lf 4093878299) (lf 17249050865) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (lf 5436448837) (lf 1071984270166999238)) (node (node (lf 55528894275619) (lf 3342703) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 51132995624981) (lf 62129722662989))) (node (node (node (lf 1433745) (lf 132507192074449) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545760) (lf 16980353181)) (node (node (lf 118209782210711) (lf 8255266907) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (lf 3837319128084159971396) (lf 15772459235)) (node (node (lf 8117414157133615939732) (lf 3227913) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526453) (lf 16644866148) (lf 12953526453) (lf 12953526453)) (lf 8707854109071898132676) (lf 132506789404873)) (node (node (lf 56628540137507) (lf 12885426181) (lf 56628540137507) (lf 56628540137507)) (lf 7084401006900703232156) (lf 4353854988144777773078) (lf 139104127639725)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 16912449541) (lf 11879637129) (lf 11879637129)) (lf 69823216672799) (lf 14564384969)) (node (node (lf 10134659219) (lf 1007735) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 2031633) (lf 7449468967) (lf 7449468967)) (lf 55530505150531) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 572024230805094494) (lf 101715631349897) (lf 101715631349897)) (node (lf 99517816152213) (lf 125357211287616) (lf 99517816152213) (lf 99517816152213)) (lf 8560262142083443769540) (lf 130307766132963)) (node (node (lf 8191210140627843104918) (lf 3277089) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 62127843434569) (lf 4501501009324950700106))) (node (node (node (lf 1368199) (lf 140203907735759) (lf 1368199) (lf 1368199)) (node (lf 1044931881714614408) (lf 13422362631) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 140200551833775) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 8389566549) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 128653061865496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 47833655337027) (lf 14966988961)) (node (node (lf 102814874558611) (lf 141304359002353) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091763) (lf 139651399532616) (lf 105015777091763) (lf 105015777091763)) (lf 129207314784459) (lf 4353927054535982596134)) (node (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (lf 68723839311931) (lf 6107603027) (lf 1071985919098699946))) (node (node (node (lf 1286277) (lf 62129856946257) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 2031623) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389089) (lf 68725718605901)) (node (node (lf 47832447049751) (lf 140754200363192) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 16644472884) (lf 3557187603) (lf 3557187603)) (lf 127008023044291) (lf 1153042465383121056)) (node (node (lf 4093878293) (lf 141303956250817) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 138552827412566) (lf 35737953542169) (lf 35737953542169)) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 11611185315) (lf 1105925) (lf 11611185315) (lf 11611185315)) (lf 103916399665325) (lf 4280059004650550607940) (lf 68726792429645))) (node (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 13422362641) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 69825364451415)) (node (node (lf 7896026205551489900678) (lf 563017031416119388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (lf 3837319128084159954952) (lf 15504007363)) (node (node (lf 6375612447) (lf 3260685) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 131956831289446) (lf 16711622837) (lf 16711622837)) (lf 7449747535) (lf 15638257865)) (node (node (lf 11745419427) (lf 688133) (lf 11745419427) (lf 11745419427)) (lf 9298010295745849426076) (lf 119311441748167) (lf 139104396091597)))) (node (node (node (node (lf 303109) (lf 69826438324303) (lf 303109) (lf 303109)) (node (lf 15637733513) (lf 1187847) (lf 15637733513) (lf 15637733513)) (lf 106115691405471) (lf 119311441666201)) (node (node (lf 10403111059) (lf 1007715) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 7969822186296669536392) (lf 572022031244836926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 828761849185206420) (lf 16644571200) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560262142083443769480) (lf 130307766132933)) (node (node (lf 10805829789) (lf 3162407) (lf 10805829789) (lf 10805829789)) (lf 105015911276699) (lf 114912858317001) (lf 4501501008774590709802))) (node (node (node (lf 9740205138888510980100) (lf 131407411994799) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 9371810785588751548574) (lf 122610245066907)) (node (node (lf 99516339626131) (lf 7852433461) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 139648178307096) (lf 12953460911) (lf 12953460911)) (lf 56630687899719) (lf 14832836769)) (node (node (lf 120407194820755) (lf 17249067257) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841255) (lf 15435874388) (lf 105015642841255) (lf 105015642841255)) (lf 129207314768067) (lf 128108608643271)) (node (node (lf 15235063971) (lf 3178833) (lf 15235063971) (lf 15235063971)) (lf 35738221977645) (lf 5839151171) (lf 62129722712141))) (node (node (node (lf 1679517) (lf 508967238281003056) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 17046683655) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 12839352759550854397980)) (node (node (lf 100615582834835) (lf 1153058409375531192) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 105565330604086) (lf 3959840803) (lf 3959840803)) (lf 8486466154191170060422) (lf 6778806339)) (node (node (lf 12684861595) (lf 3162371) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974297) (lf 128657491050586) (lf 101717107974297) (lf 101717107974297)) (lf 14832738507) (lf 57731273498697)) (node (node (lf 125905692565667) (lf 10200743941) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 4280059003001081724948) (lf 132507057873125))) (node (node (node (lf 927837191354318982) (lf 132506789224625) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 14362001425) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 48932092846103) (lf 563013732344234044) (lf 48932092846103) (lf 48932092846103)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (lf 110514274869385) (lf 8634112179769926238370)) (node (node (lf 6375858207) (lf 3211535) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184537) (lf 131957099724906) (lf 136902151184537) (lf 136902151184537)) (lf 14027448523) (lf 136904835899593)) (node (node (lf 15503581351) (lf 14630469637) (lf 15503581351) (lf 15503581351)) (lf 35738356244511) (lf 122609976631447) (lf 9298240007368016167116))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a67cc7b90e4d33de405891699eb081c1a44cf38d720482678ca0b0f86280a677c28100c533b6202891899d70de446b4ce98dea1d3a673c62111b53396202832c99c720ac5fc49b3918a26ca66dc37911b532d61bc88d89367101448d441980d610644c189cd136532c60f3877d0e5132ae200891a99431fe4643c3eb121531fe25f873498f31bbc45940198032284a62cc1e70efa1bbc3ef87288aef15d42bb49f786de31624f3c2bf08d5278e17283cf063527261b782cb08d5261e4e4896980d625a44c345e987720e2200cc5e901a6279c00c8c7f13ee31e44f188bf190131fe6438c7e983322e460c4c63915e1ec2620c3fb123527ee2e18cb08bd327ec30c85e893df22a42ee45e9819600644fd89ef13ee23642f488bf06ee278a61fc47d09b92e764608ca093df27ec30c89fb0032032c4fb894b142e22dc2f449d786c2236a2f4c021003a318a00cc60d0032034c2f48c4113cd006600c8a1281ff0f6c4874019973a228c44780ff0c1a00644f78c3f1969006606589fb173a336c4f9860d192e18344ed89d7003224fc50d88ed11d623a465589eb13fe282c1fd84050b86279c303860505d6163434d88b3069a01fc5e282a319c3050c1d64cab9956281c44b860d11c223ac50b89ff1292170c5078605102219cc48f4b9d973a284a66fc7f300c532a61f2890c9943208c48b4b9d973a27bc3068c9f92b232b264cc8c118f7204448b4b9d9932279c5ce860d199d2e7664c89e713f603fc065801f003a2e741fd8c7513c6327c50d893918f5327e1fd840113d6320e175836b068d2e766508c830c1a275c00c8c2506c2236c65488c1140e1d141038b9d0c0d326664f8c9899471a3c4974c9f81fe328c2028c9e9947328c64f4cdd87861132651cca31907278c4a58c83142d328e6518ca98c1a311c3c38775195131065098c41199d32ae66d89f30c1a32ac2688a1b0c0e23ac2e189fe99b718544fb4cd98fee222a66bc7f3111533563fb8cae99a7109c62e4cd19022333636d87348e2b1b6c39c470f8e1e224438a4c8b8836322a644c2010ea131e66448c7e8bd3034c4f380cb003e007430685e90bce03fc5098ccf12b2252c66689ef142e0fec63a8c78999f0dac46c4ccd927e246c50d4ccb8b1e2222664c6a1198f21144954cc589a21d3a661c825123133061008c4a997f0aa403f4cbd896a1cd265dc8bf181932e61b088d88aef15dc48b4cb786e6236265ac01f003a0c3446c837313c532ce339891698c7177463185b313fe32c63428604995718346554caf8ff2018a656c37d11b132ae4fb861513e61a3c64e4ca9941e281c653c811123132963c288d499472314650ca13193f24fc50d4c9d89a2182239ec81b0e79326e16c832c993318344fb861513e6325e3c588d4992b1e2c6234c93832a110a2f0c91b0afa24622ecc5d911261782648c817122d323e1658472991b0f6c1d34c8b85d60d1a644c36111ae27dc45d87811405321e4a58a17116e27da63ccc7913c5321633b891a9907007c00e8c789903008400e8c7698ff008400e8c7713ed31f60f387830e5131ee50b8c7987860c1a63bc5b50bb931d61718361068d31ce1db88fa98e31a5c29e864c98df1ff40314c6d8eea31ae1be88d698d320c44964c678c3231964ac88d498c7008400e8c2a98c30dcc46b4c5f8ce6181262ec2e306b60d1a62dc68f0c093166165847498af202c3a84c558a7e1932629c37d059608ea628c8311255313e3398920989b0f9c0314c4b85c60d741a44c49929a236261fc941129a30fa623c37711b5311634c860a988712f439a4c41927e252c61fca1b11c2285a4d0c9d113410c461b388d6860f0c1c44a8310987b253461dc36711b130e63b388d4986f1f9c4854c35898617b42be8734986712d42f64c3186e6255c46b4c2f8c322352616c4d10ea926e64e889b8985716dc2ee4c2990622222613c3e508e9309617183610691308e30c8c218eda307e4aa88d4983b0f944854c1b89a21dcc30e8755115a181a60cc2d307720c2260bc56900c5305645d849f0e21304e36d870c982324fc607c62711b130364778c0b8b6e22aa5f9c55f17e5302639587290ad61fd40314c078e561ca42b584aa97f7163c5fd4c05908e163c03f4c0384ba1eda600c6dd0f761e625ffc1fb0eea1d525fec7c3175d2fee156807e97f324f44954bf78df2005a5d7c8b9175d2fd62b0827900c52fce2b0890897e322c41cc864697df09341d44bed8df222ca5f5c83717d324dc4954be78f761c2a5f2c0d701aa2f8e0f781f1174b2e940014be18286191a5efc49f0ec61c2a5eec0d3065d2f6e06985ee97b31bd44594bd7893e2f5630785d697a71e043934bbf800607445df4bd18b96172400b4bcf8cd2018a5e6c3df17752f2e3d887b7050a1584031497f92fe25ce027896592ca25ca5e4c80d0e6d257e4af8002978f1bec29f87b4978b1bec37e8016978702c405b8bc180062efe027895f13a625c25dec97d13a626fa5ddc7ef0fda018a5dcc53d0d3a19125dbc2e5079e0e9a5dac8af172d2ece462840f12312ec63e68baf878623e25d6c4d10c052eae46387349753131c5d3c539091d2e96035896313aa25fa5d1c97f00d52e8616c88aa973f120c23f87ae973b17142e38016973707ec3aa4b9981ce181a5cbc2010ea92e560ec831e97272dbc5bc875d170d) (ReplayFast.packedGroup 6 0x235c48381e10ef21d9c38d8d3b04be1ed44264e4b8ef6222a724c6dd0e19391e3b58726930326040354e45897e17c2721c7650e4d390602880550ce138fe21389309c7b35945464d9d8fe2367271dc81b122d38e6207891a9c6f0fec1974e3592763452719c0130286367a718c51914f123fe1e188b911fd38be47188fa9c5b193c6394e2b839a1c32714c8e511f5389e3e688fe9c4b2504047808d084e388e1b384729acf239c6b34c7391ce31ca710c3b911f9387e47188fc9c2b2384048808f1c2938763e688f69c372a54038806f0f721f343de8a8915221d9c3778e1990a21eba70bc2e5074d38564458e138f7223da708cc7b1519383e1e18e0d917223ea705c08d0116039c1b681209c132034703c6e30e69381616883089be737944594dd59baa1a3c6f94e038122023c4a4876d111136ee4748dba9c031d9c4284dff8f721c2a6fec091011613443b9861d0a3d37ee30e88da9bf302d41864df39542375453e86730c9e1a9c3558685150a2a6446c88d506ee29a46f98a8907021e2c5328a79016a37de30a849f0bb137d616888aa9be722fc2db877f14f237d4536836d1be537d645f88eb0b6e26cc53a837f1be7299405a86150bb537c64d98a6c9bdf127c3874ded8db622aa6f5c811101e2a3454886f50f5d37a605585de9bcf01444ee80e701da030a6b2c8c71ac9379600880130dfd358e3ad8d629bc712442eb4de1918e16d46b24ddf8122022c0388a2100aa277427184b10a352fde51089dd0dee2fda6eac6a715321aac6ea88d89bbb25845344ddb97b629b26eaca8114fa19cc32786ab1baa0e045324dd98efe29e43078dae9bab37546e98a6897b7232c5ed4dd58b6a32e46ea837914da299406986110bdd375e05580b5063a29a26eac8cb15320d845364dd38c2237326e8c06d00a2029c0a34dcf80da288405180f29b9b22fc4b04dcb8122023c41587e1110d36ce3dd8db31529372624f85d69b8f2a446b18c290dba35f454a8db30e19371634486d29ac730a454886dd0e1a1eec54a87851ac629e26e1c5b50bad370640587349b7f023c0458dbd86d635326ccc6231b3136ee40789169b73172c0a24d998c1a36626bec6dd1ad71eec3864d6398522a4436e8d630e1a2a44048808f00e201bc3dc8db3119a1db442988869ac7358c3808d7d18522a44048808f127a235c3b68a8d097e304c3dc8887101635aa6dbc80b1255358e6148a910dba23444698d630e1936d61b583489b671f0c6b18949153936c61bb88d69b5f16d42ed4dad98fe2a326d5c2d91b5316d44554da7840e1d626d2c2070ea9368e332890c9b4316dc2ed4d9f8a8619326cec9371215366e49b89089aff1bfc4594cbb90361cd2614ca910dba073454c8c29197635fa6ccca7d14f236462da849f0bb932ee54c8a911852364453a8cbb1b270ddc5344cbb91a623441a781cd0dba023c045836b070208dc5368a6503da0b44198832d01a60fec2028a81154229f4497869919762a126c8ca9906fa30a454c81cd15221b746bfc08f011608cc11e81ed0eb61e1c3ba8a9517922a32614cc291532073454886dd1b222a543dd8d931afd365e3118a789b2b0d84171831a9aff22346bf8a6d11962a046bc870a9b271dd454688c71b1d364654c87011afa363e30c8a809aff023c045836b047930a654c81cd0e02023c045875b1afe2a546be8a810c3a29e43af8a8d047a30a41b58aa1118a29b26bfc75b011e022c3b18a79047a18741b58d7f1501363640d87369b170d6c23a4d89893a1c2a6c3c3fd065d36164a789089b071f0c47c4d8185ce0ba400b4d638122023c3dc87bb1ac535fe4658a6c9afb230c4638aa1151a1db46144d7b91e22e826bcc61d14f2127c53e496393aa258a4bfc97f00d535de25a85f098530244047805500a620c46148d75900e22126b9c0d3066135c6168832e8a9b1e7c3cc854d0a5531de05a8c769adf0ec42264c298122023c49b8c289adb08041a6497192e2013a6b5c6dd0122023c3dc87bb152a222c418875b0e6a2a326b4c3af11f5359e1dc88fa92c316d405a85da92bf25844af4d65897e17b26b1c88b1529358621384729abf02d41854d5d91c61ef447b4d5b97be29e26acc49f0e1531c62e18c709a7722cc2458d3b0c6e24226abc401123935563e1870a87e711fc2ae84b087e30fcc02e83f09aa71b6c36e8b7910522e026a8c8e111f5335e2d68cd69a9f02840784d4d840208ea626c3e91899352e2b385630e4d35262e186709a8f20d410287509a8b0d8c1a24d4396de21543b18b9309a22cca69ecd3d1a8319b43fd89089a7b31bc69e4d3f835619bc3684d3d9212242c3378c4c9a772fcc2a04d39925624bc2158bfa99f7136467d4d378ada018c33788069a6b15a42554d338c322d32698c6230c322c9a697c569096134b641a88889a5702340488a810c321b52694cb4d0eba2d3a691cd1f0ff61ff46914d278dda1caa692cd1f0ff21fdc691cbcf00c634861f4890c9a3f242448583e7179d140630285010c1534760c2819108e12f3e3358bce9a37162c2bf88889a3310a468bc83912613456213892e9a270dec0d681209a23189436a4d0f87ca0c72686c4cf0e9d32be0b3856d195d342e252872a9a130b044444d0791160a844404d0583ee08e2681c1f906913406458834699ff23b448d4cfd8d1a13343044cfb9066)) (q (ReplayFast.packedGroup 6 0x17c02e88029dbf1914142815f17e6018a21fc893111a3b6221ec43f00f210f276ec4171db71a0448d4da58df2369276cc0d30c2617c276bc8a312313b562178bfa9da719b433780629da3118422a83449d9f017c03083ee9d9b0c7c18d816901853b2e21280e3068d3b264648ec78dc622aa762cb05076e2c6a603cc0700521caa761c6db1ab139961f28e649d831b8c39b4ebf85b20ff41964ebd8f0e36c275dc1db0e513ae62db8d3a9d6f232439a4cbf806e32fa75ac839086624b2759c8c911553ac6160883911113abe30e8ca49d5b1de43974eab887224ba754c5c30c8d3a9e13e83ee9d4b1a3c4954ea385a60b4456e4ea1917e22f459e4e9f94b201fa74ec75f0e153a6e0c8860a9d3316f44554e978c8e192424585429d2b1b6c36e8b749af7232c6bd497d93a625f2749c2d311553a4623f8542931f01ac06c8983139a263a747c0cb0be13a36218834c9d17231c2f64e87926a24aa741cde114f10c562e68665062939fe1688bdc9cbb24f446a4e3191c223da70dc091011612d425f8e309c2b1d743854bd1897e397218aca9d0dfe0c5454688c70b9a3754048808d0c9e29f470a86d50c1a189c3118a6514f212fc73f8a950ec23a0c39a86d90b6a024404686d50c1a188c53c8e1b15121e045e84e83901620444958aa09cff2a3446385b5097e386c544877911ae17c4069836b14d9386e45b8dc89c2b22dc37f83150bc602440458a2100e2193c35e893f12b225545508a75152a238470a8a791cfe1dfc290851f094a138a70ac315151a2a8454a88e1116e1bfc2da88c70b9a193c25f860f0ec2334454485d71aba23dc7078c7309222a443dc8a6914e21bbc3938e1b05ca225631b88b2862b385444a86f50b9a3754048808d0116277402a864f0cca2a7453e88b71d062a844708e8714f2188c28f852109961b5418a84b09d0f1bfc6ea88950b9a3a0c5508665153a238453e88b70b6a385437a85e300de014c51080710c9e13943078e8710522a547448a8917a21af418ac95911b629d44ee8a2111ee383c3dc8a69062a1ca25e8c8b70122023436a862714ca235c4ee8a210bb6175c05a849117a229a2744c8b71c393a1e37a874f09b600542e4853f0f6e193412f8e85874622ca741c93f1ce5385637f864f0ece1dcc5448a791cd22a7445a8a7d0b6a2f5a6f3c5b51a75225654888950eb61d9c3b6877315122a5453c86dd0f7629f46c0c8bb1ab1225644a88d512aa36026c7c2eb1165360653e8a911cd22a7454a87bd11c6193c6b1c8b711ed22562e686651ac622543768a890dfe2a7445a86bd0c46363c53c8de71529358e37f8d8114f9225637f8e69153a22543b38a89116a358a44ac6bd1cd22a746ea805300aa235c6c788051c2a24ac44a88b714f922564ee80550c46225454487270e5212ac23e820f0ea92256311889514f1385602a80531cd2201454a8a9d00de01c4427874f0dfe178c51080710c4629f453c84db116e11f43938a891bcf1d8c6e34d8f953a0244047864f111220c45508a7d116e38525e8c72b062b0c540f08bd1116536063b38a891176358a695c80d0f2d2fde1a9832e978b23b45d947ad8eb61cd237fc5cd0cca1bfc6c78a988e371eb432646ff9baa2a0454c85cd0b86180c37f8a6d153a0244046864f0daa255449f8959154229d447088c5080a383c5348919152a170c4088e79151a135c6c046ff95022a642e685c31baa193c30c8d2b0c0a180c49f895901da379c5508a75153a27745108e8114d20d84171831f11b622cc5fb8bc509121c6c0df86fe9d0323847074e7f9c3a2a226cfc013013e367a73ec8e9123139ee3d683ac9cf320444078a8d0dea2a4273bc0a5028939d600984d701e2182a739c83b125539c617188b29cdf1b6c736c7cd1ab136064ee8a211b0222ca735c37b08d539a633285cc98a324dc6284e6785ea22ca732c3db0875398e2de8dec9cc31d744608cd09bd7202c6f54e4183f61d422e6c5cd1c81384e70987289cbf202c48c4e5d8ec21cd272dc2e518f139663b387509caf230c72aca991ca724fc55045cd8b9a2a62728c3411165393e048808d0da917362e68dd5012202344a586d49bbb23046dd4ddb85ca22ca6ecc94b11a9375e17488b29ba31fc4048808f12921de444545cd9baa1af42e68dcf9a562a626d6c6ed03ce1dac3954d7d880224622e6c60d150a193c2de8a990c4629f453c85cd151234ee45d8dc8912b20c441d8a95152230a43b18d7c8b9b2a6402a80510ce2188c53c862714ca29f435e860d150a37542e6888f111a224444a88bf14d2309c53a8d3b154224ac49783fb1b5a29b40698355065d36b6405836111ae1d6c3b38dac9a7716f433b8bdb14da0d8446b87790ece384454a45cd9532015402886710c4e299453e8a850b7a1af4306864f0b9a2a8433b896114d2376c6138a650bc601bc036864f06c20b8c46b8dd90156375c18f83db0e3622cc2208dcf18e9173654c862714ca0154028867114fa1af4306864f0b9a3774613c08f011a0dcc61345cd8d7a01540288a990ce23754495862714ca29f42f1860d00de014c038864f1a7629c44b08a6905ca0f6c48587f10fce213437688b31ba20eac1308011002a173269dcdd5125e1834037806d0c9e0e0c21d8d3b1b5d3936169830a9a773754495806f00a601c405580b514d20d84171831d063e) (ReplayFast.packedGroup 6 0x27d44e949d193ca27424e6c9e11399271e50489c6937b28144de49bb93da26ea4daca01136901fe4ee807e934b27744d24033804600ca51ec0271e65276614d8fa48087008c021403d810600f201fc083007d00f6015803c807f00ac01f407f93b201fa007c00f00fd0036006807e8017002c03f401794aa005a51cca41002d28d651e8016946328d400b4a2d945a005a514ca5d002d289652c80169443298400b49d594a2005a4e9ca39002d27465148016939b289400b49c7949a005a4deca49002d26ee5188016936b291400b49a59442005a03ac075002d01ce0398016807300e400b4037806e005a019c033002d01de03b8016806b00d400b404f936a013a035c9c700d5267e4e389bc92ef27344bb4967939a259a001c9d1000526764e8899c931b27444c6498993a226224b7c9d112dd266e4ea89ba930b27544d2498393aa266a4bdc9d3133d01ae4c2806a92ef260c035404f92f6013a4bac975009d259e4bb804e8007259c0014c038dfa300a7d8c8c90e753ebe36e8c0c9df7231c77d4fad8ebe3b0a61ac8c718692f960168be497c700bc5f14caf811a32ba76bc89d1dad37ce0528df29b3f172c6cf4e6f8ec239ba73ac00f1ce938ce2e58e329a7300e469c4d2592a234925d8c8b517612ff64718bfc9dbb231476e4f698dde3da27d5c8cb1db1355e4768d569b0722d46c1473d8dc61cf246ec38111b93bc63ae8ef09dab00e476a4ee385da3b8a795c3811e553b2e1b28eca9acf22e46b34c8d85ca323268cc9451a31351e37c8d469a7f254c69f4c058072301206dc02d01b50676042819c856f021c15b41d3803e074a0eac01f03a9036601680d883eb00bc0fa41f3805e07ca262c0310989166e044859a97ff1be45ff403d803600f22cec0890b3900fe00d803e8173007405c4fa991c22eba799c2751e653cee4a68f3a9f4f0dcc4f14fa5811e3e9277ac36f1de9309e4a68c269c1718847054c3f807230fa6e5c9371b9534d60148d349b7f1dd46df4d2f805234ba6a7c0351a9d138e01c84e289b700e426d44df8072137a270c03909c1137601c84dc895f00a425745b1812216c2062c0250189030e01280c2818f009406341af811a06ba021c03300852fee01c8bfa81e300d407840f3806a03ca07bc03501ed03d601a80f481f300d407c44ab805212aa064c02501910b3604782cc841700dc10544b1805212c2256c029095912ce01484b283d7009c0f54f35804a3cd2748c55d1d210fce01483f29aef0ccc19781ed115235dc3ab4fa584e60b327d1c2eb1ddd3e8603083f89f3f01040904f9d8a7a19127cdc59f0a313e661fd8918935326a45a24f9789b21d62786c6d30d9a06b431549a993523c346364f95897e19dc2de8e8a935326a47868b451e170df47854f938a7a1eba7c8c1a708e93e3e2c8858311113e364418585111526a659f8b43168a3c341be8a7d13f226a45a383d51e7623644868ed30d7e09fc23a49a9935210845a4881108362b8c4628f8b87f63e0a7c4c53d0dea20f43d74f878082147a7c2c53d0b253e0e47089189eef0df44ac8f049e8711f43aa49a9968a3c347bb8b251e8626a43b0875f16862d1459e837d12ae3c127c0c4d10c2e145a7bfc6730d9d3df602081229ef7079411e4f798cee245a7bbcf0d13521d6c5a28f7586fa188c46f4f7386fa3c127b8c67716753dbe0f287289edb056c2374f6b89521cba7b4c7e90f5e15743934f67831e0e9a7b2c5ad0da532be4858caf12193d8e3f187e500c53d8612a83a49ebf13642c9497d92fa01aa7aec27904c126a64d48b449eb712fc7034f5985320a5c1964979809e271c4bc4f578cee16f42f64f5582d61b3a7a9c8b1074d3d464718f4f8f7a23e277fc6c9111537064418567111126a64d48cd192b231aa4d4c9591dfe2b8c7a78b39119626a459287810eea1e1c59e8b3f168612fc6e08cd11691370625f86db119637044964f2d85a2232c0698f2c9e9f25647a6c37d1e97186446c4f49896a180a7a3c78111b53d163e6885c9e8731b459f4f41835611c279cc8e111f1258e4b1800293533ce41be8b4492cb0adc02789651351318e63183a49e7f096c1d24f3d9da6243279dc3d512153ce65a28f0d1e6f1e2c46b48dd8f1618a446e4f35813205740634f33837607aa798c1c303820e92797c4b50e9d3cb61a983309e57010431481209e53034c5564f2780821482792c811167d3c8e41d89329e4323240f786e70e6d3c7e3c5861d11b92ef65de806a9e3b09741d24f1b8992181a78cc78b11b53c5e25287269e2b13243014f138d3224ca788c5c311653c3e0208d129df73bec39a4eff86c60bac1a28201167e2d1477f875b1e1a3c1446e8b3d0ebe188c5924f0d92b22d1277fc363168a25647828eff16863c2e3c388d69e0b1e0446b4eff85d60d8c645834503da080459f8b4514fa28f40fe8eff1e0a2d22784c7cd11f13c1e3e6885e9e0b3bc459e4f038f1637ea780c78b11b93bfe4a0892d125e16440c9807e9dfb16f459d4efb914a17c277cc95b0b5e222277bc7e30f5d3bd60f389e29de712a43934cdf875a0e940af8bca90031fd466f47ff8ffe01844004df3814e37ca778c6db1182204439b4eef84020d12776c2d9081e0e22775cbb312323ba62008ade9dcf3b9c46288cb16b13b9e57288c315e93b965be88c3169d3b8e103834c9dc3))) (q (q (ReplayFast.packedGroup 6 0x6ba89cc431074944de0f387eb0fd20c6c18f816900c544d637082d511552efe0e78bbea0671bd48195133916a0f243ec88f8937f1b6c3ae88c1102226fc39a513186c20d12891c031224526fe47088111182245c2bd913300622464898817f0eba1b6c3e688b521ba21744be89bf0e1615ec2a7859aa24725cc891513390221d7436d87cd116a2174273870aa2630a54778512f917e0ee4185512d86e2278a895c6a1108a24ca894c9471945449e0c580f0a24b1bdc37c89d4a24715ec890c17f1745447e197829506614476100836b047141f64ab907ca2371e0c020851c97931b8c5e451198e421c8c2b74fe1915e3f8288bc00d001e00d288ac1ad0245444e33d8b9ca22320a43a8510f8dae117c46c4d9193fa36444fa510d8b6e3b1a885c089010613dc53b51098cf6245a883c66d0cca17344fc8c4d1621441633b8b4ca20716b436b510188fa12aa87fc2c9110d43f640890dc820b02d4082508f9166423c32250fb92b230ea784cf0916dd40ae0d68365205543e6159844aa1ef0d5c6af50f5850a0fba879c4fd08fa12b24c3c40f194d1a0e4c38682a1e312142c384daa1df19bc48650ed8da21b5c2c185b09b2302d46c850eb92b2393c3f38315121143a64ac90e78c464072872c7b121c708fc1c350d99ffa19bc86c50e18d221a3481e50df8156177286ec089010e218a208c8ed0822431a637c7fb18dd436e7278b5f141a348a868cdbb1701393e86886ef0fce009c014872c9bab393c04680911baa1b5a65dc6e3197543667fe903707ce3b4a86bc031005a17c286ac6650d0a1b42869c04f1381434661b83e91489433e36e8be6a1131bb484450cd8ca2175a865c5370b61432605a85dc975b185c5d650c790322462845c2ed211543161dd90c38faa23e2860d0af158942fe30f9026a17b11fc2ae84aca17712fc27750b38b6e175a25bc4b7216542e63148a54a16f1ca4396877f095542d625e873aa16716fc2f650b18ece236a857c40119fd26de4db84c494bb18a452e50ad85de0bb451250ab8db232f2854cfd10c95429e2c38542a123424432250a58fbe1c9a851c0b71b5d428636c8736a13f172c17788b2a13b1d9437687f10e51426e5c086dd16dd4266065832ea12f16643df885ca12b0bb4849c6fd116542460c7864aa11f0bbc176853f144942361048758a117080c1a250898ed23312680c0e71a02409a843c7e7121d42161d88388a1071f9c3965081882610445d149c385b240620bccc3b158104c6534800b001e00344e8409382f2024c098465f8cbe259c4e1507f801a280283ec779062141ee40d8b788037007400d8019020941e6073811ea0ef19fc5ce50758dba2b4a839cad510222b42838cad3101e2b52837c80f123141b6486890b0ffa2f3a835c76f198941a637086df12c5419e248872aa0cb1bbc39450638dda405426b8c06a0c3070412f4c5f865e246c0658c5ea0bf34845dd8d1ea0bb16d45ac505b96460ff457a50598c3e13443035057840e136481e5055824a0e22829ca6d14ca382c54050518c3a401a827c811163141365b6880f16d5412e58d880f1639412636e8b50a08f07b46c64d218cd63482822c5b90dd222aa821c6fd04a61ec2820c0b7061540fe0c48470a07b003c0058036a0771bbc3f5872ca0731bb43b287289dbf24344848edf0c8d40de5dd890aa06b1624748503390521d3a818c80f178940be4088bc4a05b16e42dd895e9ff718847fd502b81ce0472814ca8b149625fa813c0e70c0940960738346a04717741868491039a349a810c5b50bd9407e3bc8728a03b1dfc46a501b86fe237a80cc40f065d405e2c784daa02b1bb43b3874ea0271bb43935011882610444bf500f8eda235a806c36d11b1402e0658346a01304bc5e040d992c6262c06c50078ee62352802c6dd11552a16542800f001600344da50039692230c59c500196e6230c5a64fff91da23cc5b34ffd921224341f48bba9ff70dfc46c4ff997e6123c2b5856912113fde25085d69feb23b44758afe9fe7093c3d94ff18d421a8c0074fef8b06163428f4fed84ba337a7f5caed0f862ba27f4c2a70556072a7f3c2050eb13f9612e8f630f613f8e03e85891fc31edc528825e9fbf1dbc3a74fdd91ce238c5824fdb807200d43034fd98c262f6a7e6c8e511c62d7a6c6c6e311823632774cfcd1dd238e44608aea9faf10042078ade9dd3246c71c8ee89f9f3f3c7eacb850f862dca7e9cb85171634ac5be4fd1831e05127e7cb851f922dca6aace951aa93f3657b89b315b93f2e4ea89bd1f931b743854fbb9f762dfc3e18b6c9c73231471c4fc7804e009418f4fc58dfa0b9c4594fc390da21cc3d74fc191ce23845864fbf832603ca7dec6f70e9d3eee3de87cd16d53ee6002800705e93ede55880d315cd3ed637d86fd002d3ece07683469f5f23944738afe9f5b09cc3d84fa585ea00d401b834a9e67017c0a24e75804e00941914e6f807200dc3ac4d838f5e29444044d3d95e228040e0834494c32ba41b68ab294bb1dcc46d4a598a7e123a52ac77f11b529463d782790f6d293645d8fae949322ec7d64a4592a634f2520c8b71cdd28e62e28e74946b183c6f04a3191c6360a39ec8c10e79005e5088016945b27f451c4a2993f228d2512c9f1146128864f48a2c943328645144a01942a28924eeca1d1441275650689d493a7) (ReplayFast.packedGroup 6 0x286460e89e4a37f0cdc0048007000a0b6416889bb13ca46f61e783a4a377251c49751b98b66002400380050c9a26d42db8a28a36f23cc4554da18012001c002864f0cca36844da4153889e054c2254daf927224aa0abc54f0aa2370a0aac157089a05540a88dae82af05640ab8daea36b0e5c12f51b3945a1a644da43378012001c00283371401324633f8c90a3631a2449751af83fa108c1a551ad84b61ec28d5c8ed1af946a6414906a9f73008c0138fb8a34f16bc29051a5832a063c1d44beb8d262faa8d1c1910231467634a807ea0f341e45164fb9859608f273ac64f11f5379e5ee89cc866f379c4f282e5233a39d419b8fb900b2015c4a4895707e93ee619b8de71d7a279219bcde713ca0cdc0048007000a3ee451291a18c32467e4ac8cb69f73379c4f282e313d2467473a82e500ae016422383f51f7228744f68009000e001400b91990eea40bc4e3519d9bce0ddc4f2518f918a317a6f3c009000e00146f38a191296463a8cdc6df0dc2257a8ccc0590046009c8cbc239047a0a74166518f866e30bc8c7878b13ea0cdc4fc849f0eb6001400380091bce286445f8775138e1b6c8cb89cd016a185438587b91212193c2ec51978c4246361c088d89bcf002400380051bce46343c589d2a32b238470e519391c22ec28c6cde70f0e1dd40048007000a005c4fc9193231a28128c9c7811bcd4646408885ea31f1e045025079804a008c83c516ba2d6005a8c6ca41138d379e19b8de7069e462e30c88daa30f0f0c1854de7866e27e46f380b513c240663108ec38702236a6f3c33713f222fc1678009000e001418583c318ce289219bc009000e00144fe8337143227e445b8ec313a240644e69187140a379c50889550f0e2354311918993ea127c8a75187915e00a401387810e5545c636988cd0d9d379e003800500123b0c4e889f92032273405a8337143222dc6f382cf061600140038009066e286476189d1078645c45128a09230b25646365171800a0024003833714323b0c4e883b913760f0c5128959075e26fc50e917908420df434a869308da0afc03f50198702189c003800500120cdc50c88d91822236c4aa918514393b0e19b802500463b0c4f0862722e20de488a4ec393fa0b8c4f488cb05ca27b46f382cf01a63b0c49f901914393b0e16789fd05c627a406988cb1bce0b944f68ec306e6361c4f84ec3800a001c004833714320b944f688e705c627a44fe82cf11ae236431189f913ea16d47618a050ece455c4e34ec3916e16d4761877514113b0e4658dec9bcf00140038009066e286402c8057069e3b0c4f282e51cea0fd44ac8cb70c4627e44fa8f0518da3af45028de7138d3b0e1a78005000e002419b8a191d8627846088627143a236446d8955230b005c3c08775140a45ae4df89c69d8700140038009066e28641a7835306ae2884512895906223c14636878b0f0e27e450289c713ea379e5208016866f27f402c80570012001c002894b066e242448689f90f72379c46b88d90eb6189c31189cd13ea45ac51082e305d627441f788bf1e0a31b45028ec3138d460605a917b917e0c2a8b0c4bf0dc645828b5c90d059e0c948b589f106aa45ec4f282e5230227b28bdc32513f20024003800505ee3adc17a867317e245ec4da867714393ade2da91829bcf379c339894b066e243400280071d6e27a44fc800913fa16d41c089cd230718445ed4de7800a001c4a58337121a0c4c75b82f50012379c5f889b49d6f0c4c02c805705d60d9c1f74de792960cdc486831313f227f42da8009000e00141b5838113d20bd44e6917b0c2228746e6c67717b50cde4a58009000e001419b89d317af188c64b490791d626ca19bc9f913fa252c0028009000e19944da8907066e281445d85b50c9e2f5a19bc9f90b6a22bc0148009000e016c0028027216e1cac3bf87670ef21f9c3ad89f5138e005c506860f097e1b8c4068e8b0ce619dc50e892f066e3adc4f4490793fa27e40028009000e193c4a588af00b6009c46c860d0c4e188c4e689f51bce281485b89071cea37344e84de791b218346f3518187fa45928bfc7510eb245f63b984daa2f724d44978e87055a202c457805900520024003805b000a009c1758435072227a403f890b108a20dc42089c7141a200c371872b0efe1d6c4fa84bf1d6d45e62108941125d45de3af91758db62eae25f8baaa2e71f3400b517180b2015c172837907ea39d28b7c4a109322f028b4c83d1fc13ee60048007000a3ee41898c1122d227328b6c18d087545ae003800507ca0f5417a51699f7227b44f482cf0012001c0028e7507ca27c41fe835522d245943478a2ca2d327a47dc8e7507ca27c44f683fd126a235c46c82cf1162002400380051d0e24bc156843b00f606448b38a2d0c3a182c3a084dca2cf0d548b2c8cb17b9458e0d786b3030e24ba8b0c80d175539260e88e48a2bf1fac3f48062a2bb017c02e8806a2b7231c2f851598f0a14828abc4bf1f55455626084c31749454e1f583ed00c5305e485890907d60fb460b4cef92162424394816d19dd454625f843ea28b0a048a2514f8b6a1844864514d8b5e147a8a5c47d09c545262d786d6a28f0f0c184514582be0fe28a1c3a704ee0eb28a0c1830d9d44fe70b83ab054a3d7288fc1e70e51100e197911f080625f289ec70d2277229c18441898312)) (q (ReplayFast.packedGroup 6 0x481643486d2a4071dc4644520192964452012c009000e001402b802506d628028ffc3bf03a20c1a8fec69b0c09467626e860aa313032c1a64d918d7a191a50ec0ef069928164df801693f3188c6b94337853a11ca012c009000e00140128a00804f16f450e4025866e00240028007004e27444ac89f9004a281445e918911b10cde0048007000a0cdc5004a1d8cee17ba508c5a7110127c62bb859c93db25ac01e4337804a28144fc88bb0012001c002802713a20cdc50c894b11b2189c31186191b22273219bc007000a002401389d113f227c419b8a1d142225544f68016942327c44fc8337143a001c0028009004e27440128a051176462400380050012009c4e888df142227b647080251762281219bc007000a002401389d1004a281445d893f066e27b4473918911be1e1c5d88016866f015c19b8431125a0d1449782ab233932164758c84a3f724dc49751f9804a28140048007000a25344a08a19137e2872508c78714213f1e4a688d6804f0cdc7e3402380ae008c013911d8eea44728fbc5b50be147d632281778b221eba0bac17502ee246a8f9c29f059947c61dc88f8942b24cc436892e80b70d940738c8a8053039c30d89fa804b00a40138a15004a016c50887f11d59016e50a802510aa016c8f888d7129a46628f8ca1506d6015a02dc7811429016630a8104804b2854012878100b1009602d8a1d000a001c0048a19142a00944e880570052009c83e8ead13e247be3dc8fa880b7015c50a805b142224f43bc91ed86d6235a02dca1510aa47b202cc0590052016c013872f0e561bbc40251ed80ae0dac7828781128246628f5c8e711f147a60d286cea3cb0a548f251e7836e06cc18451e58516112a841c6ef21052f062498bc0a3c716d48ab4d77919635da8f0c6731365477e1ed8320a33b1a4c8ce4e29916e194c714405780ae28524f2c5b70ca6176a02bc05713ca009619b8025004e0ddc18f51dd88660e928edc3bf061209ae135844aa3ab1dc43a8509985a20d446c34fb991de22aa4f4c99d03a926d62bd873480af015c4f889e923aa287420288c505a20d4484c89b513c2001400480071f7228b430d80250046047c0028009000e26d44f08381140147664d081f4a3af0ab422151d5936a27840028009000e28048e2c38118213ee64da89e10bc6471431383811f71474e12d8433075947463c388d4a39f194c74050418786112a2f6c8bf0782410225dc67f097617b26b7c35107fa35ba8d3c80f1cf943ae01480230f12469a7dcc0250046001408f8123030a03e27d3c77511b5368624c80029413246c2f08682936b00140038009136a28024fec3c31172357a4dac9e905a2015c4f883511bce22fc05a830b136a27f47d38de70c2202d445f805713e236845044fa7800a001c0048a1900ae27c41e188b913d20b441a88d5f13f126d64fc89b50c9e02d445f89e905a2015c4f8835114120c2a506c78111a928260048007000a0ebc1e18a1913eb252c48649b580ae27c40028007001226d450c83c3117227a416883511abd26d630c894b1bce235405a87810f1628146fb89f480af27a40048007000a009c02b8a1d141a28547d389d105a2282450c83d5129a24343278de71b463ee44da89cd11d616dc6e98a2d0c3243aa8b5c77322d5282650a8a091eee281288ac62311a9282650a8a0913c23ee631391149ae7255c3c288de941327a400380050012009c5068a151f4e274402b8a1d1f7228241a982d1118a008c013837d0eea08e40f6895911be18646b989fca39b22e447c4fb9937e28441be87871f71472e40f897ca393231420b832f02fa246a861c3c92185033e4628417019e0cba8e3c77d0e5d47160048007000a28028e1c40f05b24592875c007000a00248e489d11bce22fc46288ab000e0014004894d238627548758a050db631b450451c38dba1b8c5028c39141144561bf9114a313002400380050c32189c31189fd231227326f3c009000e00145144a0d93da015c4f48de713ca283450a51bf8cb623da6f3c009000e001450091bf143a103c16c88c50012001c0028c9f0c32189c6f389fca22b00940119114a37f0094011834f06a6278450a89b18c4e445223dc47b0a55015e00280070012015c4f48a01000a001c00486730d1e259c4fe89cd1d6e28a202bc057238624aa4b3c37f18210f364b389b1079946ee34f864480af015c8d9c42b128e1a544975107816a44ba506c337004a009c8e2407f885646ea02bc9e900fe01f441c82a71086211c506800900b6150c02b8009000e00148d98a28941b28348e591bf0012001400389c71192016402d91c3220e20148e489d11d8e22fc5145107a39646fc0048005000e271c46484471d8e471c50c890b239224244e888bf220d472e19b8009000e001447188f11432472c4dd51b38012001c00285b70b6a46ca03fc07f2386002400380051ee628028e5c42107aa0e928e4c337004a009c1f28320a38f232419b8025004e238c50a8ec7117227948e2c373063d46fe0048007000a0b648df84211375470e0048007000a250450051b991c622aa02bc94700ae00148dc51c1884224ba03fc07f108228340038845001200144e388370b1616444f4805900ae016c5028803142a25048e091b9925e46e42108144a38325040048007000a24bc21089ed05b223c476488b5117a) (ReplayFast.packedGroup 6 0xc54048808d0c321b4c54086731bc1014e45d8749151a014c28d8a951ab602440478d751502371c6b587a112aa222a6b5c091011e35aa6bac6191ab535ae442874b8f7229223a4c0530a362a546ad86d90dea1db45488c291b6629f445d870c80a71d6c3808d5b0122022c02a92ad00a62a343af8a790c3a377a029c75b0a362a543808d5b011e022c37a86f900a61d2495188d10475014e048808f00a601547018d748a371c046ad8091011e022c02a8d6b0eb61d743b18a8d14f237f43148a8114ca29f495688bb0a3636643a580b51b2608ea6b5ca7d1af235ac54e87cd151a373c5248a789bbf377c244851a9b9f188c6ad4d6b9af22a3442a87011ab60c540298055255e242440187a11ad62a846e78e869ad7386c5348315255e24341ed8a71184e29d46b58a811af22a344638e7923554abe6bc92aba5562a326bccd6b1502356c37a8a7d1176371a6b5cd5b0db229f445d8d79151a1bd46b54d799ab629f445d861d14f235e470d8a69062a1b643858a410f722a74484890f184e24d41ed8a75154229c473c92a7918246aa70dc7011ab60c5436c808f0116014c17b88bd1ad61bd437e8e1b151a07ac30e8d7914f229f43858a410f722a7448488d1119a08f26b5ca91185235aa70dca81151a231c17b87011ab61b6402986fd0df607ac70d8a79097e48dc729c1ed0e71386e380878b1bbd356e6ad8a7c9bbb1f343854d55916a35526adcdd5254e377454488bb0db2386c7298d5aa557252c49f8a9d137e2a82729c0551bba4ab45448dd52556394a956c48309614aae048808b0a42146439f84b51cc22a32934c8bb0ec649a270dcddd1512375402a87cd0f762a74548894d126a1bd437e86fb14ea2a8454689a5096239e473088c1115a12d470d8a810c06181c33980ed14da4aa6202891e9bbb37546ee92a792aa2a526eec6ef15221bb45468dd5062a024404686cf127e19cc6ee8aa09d07050c3254dcf8ce618343118dcf1d0629f2952c8311c054a8e0298ebd03d648da950c67715094a7e30c8dd49b9f2a043478dcea53b048c090809701f14a6e048808d1efd4a6632785d6a52f147c8a58520a52b1fa425387af0b1e123a949c35b06394a4617282e315be0edc56e528f8596220a922c76b24894a361f48bbaa5171e1c8f6528987b60b941d252878f761e5a942c8c11cf94a0e0b58d352503004c061527f84ba1ed293ac31f063605a493a527d85ca0c6c93dc3d707b2018a93cc2e70de649de18f831b0e521cac0b4856b24eb0a14031527385e20bcc51052718866210c499428d851a431a937c775188d49b647b88fb0fa60ef44b8526b8c263592934c7bb1ab1499e379872ca4cb15b40b68062a4c71a342c95261a4be19bc7698cd507ba242a92fc90d12120f7c66a525d97760fb4486513ba2761c4292dc77124b307fc3a84d89916a1f5c6c452578d464956215892ea4a724ec928c847085224b2927c94118d94936536800d0016003c510524b92a24926165888aa48f0ba437a82e71cde0b947f0856108fe12143a78dad248b1dc440452438b5e256c36b47db809e272c3ed4fbf81463efa920ca65001a003c00589cca47f0b441a8832ca47b22c41a28349032203ca91dc09d018944ee448913aa4730c7c04e8ecca46f023c045823711a608ca60bc2b512fd00160028c16a2a700148a950e1800a438288bc005222d31be0028c6ea2bf00148af5037800a40da89bc005226d33be0028cee9dbf001476f506d800a41b282fc00520bd347e0028d1ea0af001482b503d800a40f27fec0051ff93f960028fe49fdb00147f64075800a01d2039c00500e500d600280349f4b00147d24077800a01da01bc005006d3f6e0028fda8073001401c4e6f800a39ba657c005195d200600288009da700147694cdf800a337a7b1c0051ec53b360028ecc9a6f001469b4cd5800a3352691c0051a4529160028a44989b00146264d25800a34925e7c005179d2fd60028bf4981300146044063800a018a5e5c00517952eee0028bba979b00145e64dc5812202346e2523582da05841d45233897e3982918c76122c13de64758f78a45f15742a051b584ee46d2916c27d059948ae0af8144a45309d412f521d800a4872910c95306de4882913c0c306414886002922724420f944d28ca912163cf413f856d00c6200c0b581e70645489e1f2890d000a0f941b78475134a489c81b9221121631bc2b6880305060c8c0d680c2a44f00144d2805d1da632a2912c36f08d948861b79220a44705840a35221859600144a883e5195e11d2890c5752241487e37a883b0eb13cf679e8a00a43b202c4088e6f138d486e1bb831c9e7b00143f789a51776252c00283ed1e79486637a8758a1b3001486c5217836a07d290ac6810812247a909c93912112efe2508499177d1d4e37a88290ea547e62f8857b0bdd43664a990d8a3330d8c20d8fa2a1d7001401b8035059e0b441698a211d1a26ea83cc1cf05aa0c32803c3630695379e3c2911493c3188c80340578c4e4032012c619199d008e1b580098f0e237a003c427225100160048007000a28046f380250c1a015c0048007000a008c1b589c713c2274c875878b002e46648fc88de93c3183402b8009000e001430a860f20f22782908c787183d483e37a883f2359483641d892ca41724dc4965209831603ca903c6771b75)))) (q (q (q (ReplayFast.packedGroup 6 0x22e41e18e0586a23812712cf430955386e24084aa9c230bc44594e0b929a2422701c5f711a937f617180e706be0d226fcc8bf1bf130c63bc8c309bbf239c6ef4df185a63b1a6f5c375063d377e45c91f09bab0dbc18d4dc5880a48fa6dfc2eb18f1315e0f68c569b67070c1054c9981560c8a622c25d0f6130ee2e18c44982f07e41a24aa18022031a54ec93b19512a661688330952b22d47364a8d8dc206cc3864a89884e3512540cc3b1ff603c253ed1592296147a53cc6db0e6d29d61b680f294e30b8c8984a6d8b86363a534c7d112e129964628e5e943f08f411d81b903d5269624284dc92c3171c459449b8fc22422028c05114f90c561e182d106150c4e14b8ba2812319dc6b2408d897e3bea037c8510f610156008814480a3015403780508117246c040c17b0bdd01460288a7515023752038c8b7078e01b632e88fa80a722dc32d849b0bad014654c8081154201541898a9d00a60244046808b00da01c418a86270d9e19cc0288379024602f44b083fb080a10045368a711c160b8c1a286a5116618fc2e483ad038226924b0c0811542015407d86271baa25844628e5720a5258604680550c4e0c4c54e808115420c5404886cf0f4319cc37fc8e112350146470805106da37c2028c08d011601440918121012e031a2e6c36d11b5020664c8080811f0acc60b408180aa3754037c6271531015637f8a6506262a7445b8091011a01546ea8081154201bc46388cb15322a3453683150c461b4c53c87a10b6a18442e6406f9532020455080550dfe16d4532861106262a7445b8091011a01bc0368071062a1b4c6e286730f422a144728bdb0bde29b4065808e8b9b175c4b0849f14d22a241b084038ece235a047ce2514ea383c6398a6914e210c463a408180aa1bfc1898a9d0122023c04688c311c2020454a84030da619cc48b880b11121e1c54c4403862a2a62040ca9906262a7447086ff118601545328091011a0c54369867318f636ca02ac6ff0b6a29943088313153a014c037806d00a201c472b80550cba194c32d8a850b9a2a6449f895912aa2a8453a8a95080629b4221897914d202041d783b714e20b941d383a50286030c19081bb134a276e2e488b2810310141aa80d30666112c5ed85f123f224648f282b5102202024bcc35505a22f72201ca99080636fc546440386262a7454c893f1542255454a86ff1cae20444df8a890dfe023c045836b0f023d1c11d862303da29e425f87610e7502060408a1f13b625c420182db12f2268c89181f50665374605a83069867034434085ee97c30d8c7774a918b962f822e6c3130b9a2a7202ac313153a01542e6c8e11ca9015602a8a9512aa2a6202ace550dfe395c02a8a790b9a2a643bf877325562a222e6c6ff0b6a2994308809101162a6418a8623253630cc28f405580da01bc03885cd150a1bfc72b8313153a22dc2728e8915322a2418a8dd111ee014c02a87b90f7a2a4439384ab0b9214fc3228deb1965374618a88cd0ece4a6c70845cd8b9a395264cc93f153117362e68a8192b22a622e6c313153a23942e68a891ba22a622e6c313153a1bfc53a91cf14d2023431685cd0122178c038806d12261a94367867711ca2a6437f8e570bc6014c038862312aa2a5463d8a8d1366245c536880b05c64054459848709b51bfe1898a9d01220234037806d00e22a0437f8a990c324a7c367893f12b225543398685154229d454a8a850ca6377c54488e1239e29a46fe876719322a326fec8e111b60d846f84cf9892233e26efc313153a4a7c49f8aa111c237464aa8e891529373e4738dcb876e23e26e3c8b10b8e489a6ccc5750afa2172189c31312962a625eec40517b930a629f864486270c4c54c4c2784be1eda5cbc76b172d0c4e6cc8091011a39a436986731baa183430c86230c4e2a0453e8a7914ca16d4613890d185238f41d78a7900a64a9454a8dc71b962a243b3831311ad372e9528a9514fa1ee45efc8bb17bd371e53e8a790f7201bc0368071026222fc6e38bdf1511371e53e807100de01b409888bf1502014c3b388d7069e371c3958491229d371e53e807100de01b409880b5039a0c1a614ca6514f229f454087b918522a243f38a910dc636ce5468eb71b7e29b2189c31906261cac6038481116530a653e849f0dba1b6c5488a8d1b96483454a876314ca1c3c0e6806f00da01c46df923714da39940f68f2d0261309e6ea8a7d0c322a042da862714ca188c53c8d990f7202440468e690da619cc036807115421a946d18db3151222ec24f8c290fc22a543b1870b118601bc0368071113e309c8a78130984f309c1ed8a75195629c2614ca89093e22ec3dc8a9118521b743894db394f22a04029806f00e237443f3884f1b6649ac54690150ea2136c46b847d041e1caa6d9c76724d62a326ccce691211365e3ac821d0e9d364e4c9819c80a7014c54c4d79863e025c7664d7589121372136c26d089535ae1a6821d068d358e0a183aa9ab722bc1b183468f4301bc03680710ca61a2454240539ab6014c6cb47498f7a358a029c05315121bb454686ef00aa01c437885431ab6183418a88ad00de01b430c8a7d150216d43d084bf1d161ac449f864525422a8228dc65311ed014e3a4851b152a1c046ad80910116015453e92ad00a629e430e87851bbd014e0298d5b119a1d2454687a18c1a) (ReplayFast.packedGroup 6 0x211c49653a998de243a9d3c87b0da14e961e983d100c54e8e48793a187be0f74031539f921a24241ef8c6ea73b22b460187b1179a0a142b08808a4c3253c930427191d62462137c3c31e9d09b6138826c84d709bc135539b84a20e929ccc8b511722b3a9cbc3a126b54e56416882f00154a364568bac80a30144946526580a2499293ac05124e949f6028927ca4bb014492e526180a2498292fc05124bd49e60289278a1b3014486c400580a200128a9c05122a5438602890e0a22f014488b4c6f80a231ba86dc05121b5457e028915ea06f014481b4e4f80a2393a89bc051226d33be0288cee9dbf014476f506d80a241b268fc0511a3d415e02890569ffb01447fe4fe580a23f927f6c0511fd90036028800c80170144005400f80a2003a7f8c0511fe1200602888009dab014476a4ed380a23b4a66fc05119bd3d8e0288f629a6f014469b4cd580a23352691c0511a4529160288a449a73014469c4c4d80a23132692c0511a492f3e0288bce980b01446024bf580a22fd2604c0511811010e028804297f701445fd406380a2018a5e5c05117952eee0288bba979b01445e6522387560e940c69222a7271dbc41984cf0ead4e465b28c8517214e3e028903d0016003c00680390ead4e363f087b2a7170c7c0ec8034a7130a040f5538782be051a9c2c36920494e0e37886f314014e06028915312164dfe1418320a0ff0144007907e9d3f014434e869f1d3d4df649692a3069949de02881e724ed4dee5c5840516394de6446888f194d4dde36886d50aca16c29bac0510d1e328c495843517f6180c30485c701e14dce4aa8eaea4f7014493d5371850a0a0c191536f80a22eec3d8536d8c06182c30f80f0a40b219c90252af80a20d243aa92af0ea14dae2c585c30c9a30ec322816125b13d9e0ca8f6698b7186462d5369a6ce172c2e48a1911c227729b3d367172223945b3536791c223ac5b25365971223845c5536380a2002c0078f3ca6c31ed43d782a704bd4d7e028800d0016003c4dd535980a24d549ac83eb1da54d763d787b30dfa4d6e152825ea6b301449aa866f206d4d5e02886690cd6454c81b535580a24974484505f80a2253482f400986fa255c00453538b0e12142a05351802a14ec130412780a214dc0318667026a191a057c7750ea102564b98963015e049c04a4c2d8eee30b29a7c0ed06994d360ed8fe8a697136c9a4c01301e54d1e4238932a68b1b4436986170b614b660c592d890ef1b4443b86cea68306549a053438eca1d429a0c18d0c8d4cfe09d83aaa67b09543d8533b899a180a99cc95b251d4cde3dc8dce92f725ec4cc5335887210dc0985333835a1b52998c693265f20dc495532d8f12222a995c6ad08e14ca633b8920a64f0654369532580a2220c44082c90b5a3b4c6268910a64703ac0395321832202a298fc7b90b2a220253ec22d14f94c763278e30a63729245635319881e0b6419a531781ba01ca98ac5b10d994c4e1fd891ca623231448b530f937e2b52986c8c1122d4c2e02886b703563d8c443530983fa3512983c23f0f314c160fd8238a6071864301530184121d4297fc40f12414bf6340891b02f617d297dc81b199931064708c40a5f3183c6b252f78ca638c297ac6731b754bce4708916a5e3359456852ef8ca6370a976c4bf19994bae311837d1ae545668ac851f08fa34ba974c4bf25cf1d7c66652e59aba2b4a971cac305b22b02970c55f0a854b7e0c8843aa5bb1934322816102894b6e58387cd16014b6604f8144a5af014449792af12554b563af875d16614b4e56a8ac915a2290456352d180a2002c88b4e158db63852967c0e1018e048a54ac6db15294b360fe8344a5971b6c6d452c983da29e2963c43725814b1635092c3908224aa960c84312594afe156884ca57b2cd446e8abca577188c3c58516a5730144006800f0016286295bc4e3256b147428f856309614ace3dc87af1f754ac614f823aa55f06445fd52ab927e24aa952c04104794a8e155903ca54303bc302529f95be4a6c552503d80a240f294ac8c11c75453e37d914e97bb0d545ee50298ece40a26aac78f1aa939fe1a98e7e9c931f1c7244cbb918232ea7d9c2ef1f65212e028815d00c52126424807d10951d2647187489bbb22d46ee4bbf803e2efa8aac03122a944be169912e9c7723a471d514f8a5a4a525eec8c317b9441e1699106a27b22f489e5063917e453a814d08920c5281e50390289dd723b477552878dba4a1a619c8c3186533964628ce49cff232c73f529b86ae27f225dc8c30975430e45c90c29c4f22d47135135917a44d2862c8e72189392645e8e489fc716447f152858dba49a293fc81b2509496e41a925a990b230c64249e5916e279291bc8c3004d41e645e9078a2430224890511391d6444a7f3c6f91fcd38e64768e389ddb23b477652298dfa49fa8d7c363235d44e61759138a0c30a8c83049a58b0e26928dac1c7236948260dd9228a24f027c89351258dea44928f8c051001a002c00789c6a3131f346e7514b80a20034005800f144934366869122a263027c904512380a2002c007800d1cdd414e1008b78997f014465f503d801a40f27a1c36d217137461e183571ba13cb61ea890c9df70734248872e9cf30d6c21383449cdb3e641a24e69881e326a732c1ed1935395e8c485f09cab00440f08ecc9c7b)) (q (ReplayFast.packedGroup 6 0x72aa76c439086e0032a75c15d028953a6a658ad4a9cf0b4c2f454e596f22ccc5c0923116a9532e5688acb15a648c4563445d802a532c22e852f0f0612aaa71c11f0242058c06354cfa99e2d52a70cb430b6a2d4aa6fcb410dc62cfaa6bc5c30c05117622e868729ad5376626890ea9b74f2c1ad831aa9b32bf42da8afa84c70bb400a84ab03f2098aa6bc07b002a0044a6ad4d30c91098e0e5806104c5534e0a2805f02b612aca68c50f0a161b3aa67c8c716f1532e22e807b07e6004400a84b100be0514a6554cd8d3a1922a65c6870c9153265c28b911aaa2dcaa63cb6b169a2da459584bf197552ee9cc8fce9dcb52ec7728b58a98b23844748b82a9872e0493f8b78a93f246483dd07b1701117622e877d0d0e005422e83f30962158c257850f293e21b436654c186ee4edaa4ecb3529822e22a4cc37706354bee5c58b7716fe2db45a994bf1dca4bea22ec45d29321dfc343949ca97352e45ac54c196ae2e0c9188b7a9d172d4c5bb8e8b297f2ddc25f8b30a9732cdc5be926b157d526622e9499002a12c41f984af0ac613f43b9868729713b964608ee49d2b3a545b586e316d152f64df8acea95f23844718b8488bb1a1ca579499293a143c27e850b0ed21174a5c54bb918e3b92a5cd229294f21242c9549da93a1c8c379949905e2005425594a70aba48a4324884907421d0c0e5549d8de60bc4788445d8d9a1b3c22e949ca95f1a1ca4c8015095e12c42878563295e1b34367845d12b952de3438644a96b0c6c19083750185528637c8e10a93352843c080150d3a528425883f3095e158ca4f850f0ee65262a59c8b5116e2cf2a58d4b1119623245a754b195ca231c57554afa95214bc9d154a98c920e5448754a1a9421a74a548cc70f0610c400a875b0956157491486450b86528c5bc8b3317022e1ca56cb55295712fc70454a98de61a7417889251166170c3c194a78e461bcc1788015095615742b186490b260e8426f87450395528634e94a1198e1e34a52c50b0a1e1b32a51caf111962d52a50c69d002a24941f9949f896212bc2b184fd0b255276297801509621dfc9d1895ca9370f7c0315499855a508c36786cd030e249400688490a7a48a2a4bc509243b158c2555125a43a20444079125138d52565f1832c940b28144de54938ada1eba99fd27b267d52460c8818b0759523e1548442a91b062c04f80f8a633231498c548b96f6194c5ae548980be01841fb548792b64cca614c5c91851102e205840d174543be0f3836f064529164a990ef1489521630386050b1a35d2a41c6910d1a50960069424a207256c88154818ac615a436b547f857e51f62118472a3bf0b948ef547b91761c2aa3cc77d110151de6e185d70b6e2d2a9e7c06327964f3aa3ac1d9260934462d78d10a8e71df493b547191660b9c1748038a8df1ef428d546d928e24aaa35c8af063d51a6376876b0e9d50ae376942aa8cf0ba4173943ca8cb078c19154638dda1dac3a85009825240229f5c4d127d5518630d80f0a8bb1a8ca2e545f8df21bdc510545d8d4240f2a2dc68f18a1516621c8695126550ee35186a128b20824a1d88af05da50f43ac543b84120d34a1d86011fcd5166177800b04124d3aa2bc037069951561768072a8a7039c30d8609194624ac21c8bfaa41720e49055451886e10e4007544f83fa0d2aa26c77709962ed2a22c3692889512e3498daea8930afc1195447a20e2ad2a22c4392887038c1a551d590624752a20c53f0f5d50fe3de8ddea25f02d457b912f164150f626b8038a87728741a6934f27c64fbca1a8034943b10e450e540589b23b54216842f280950e69518754972f1bb45cb5437a1c2182aa1ac4d70eb150ce20d83a6a86308041b18771285950be07693eea85b4abc5f0542b8ed650a60ed8c06a84f0a7c44354258016003c4ee54238b220654156800ca84303b42e3860aa83f109465f82e306b6108c9688348a83b4fbc3ac541b907e20f49685419906620d49685417933a25d27f8c6a301de10e403c8ee30e9a3fc430585c700e5505641889451261504e29f9360a8234c1c1d2540f85c60d74777540d89ae13640058038a81705940d75409876e38a2a03c00f001600345165405a71e448c39f88ad0c15500e10490570c1514b629685930ac6123aa00c1d91d994ffe3298d5ca7fb08ec11c827b05994fee21b93f985c60d7496653f782d6030a9fac05f02c64fc29f9c16502da4fc62d886cea7df1be437b8034a7db1d441048d0ca7d71ddc3ab53e9876e3d3a9f3c58109b54f964a38930a7c7211442392d09fe33fc42e2860aa7c3186c81353df886224ca093c68b024d4f7641793db858222129ecc37b035a04729ebc2e905ce27729eac5b5118622aa9e9c37d08da11bc162816700c5097e3d987af0392097a8e5c82123954f4675a892d106e4b429e7c0c106394f361008348a7970f8c1f08062a793191c322813b278f14dc031497b8786479445c830923b607d44bd81d48e67238420288c50e6624629e2c8ad0f6e294483053c38b92172c4e34f6187ba3d829e0c93919454efe1ae82e324e9062636b81890d994ef647888ef15fd4eee91e81f9006d4ee60ed872aa76f076418d53b5921a24243fb9152a02f1d4480b8754a767096400653b1925624b40ca8693085200329d7c1c104c601f47f493ad8eb21d443b484daa757) (ReplayFast.packedGroup 6 0x191a705d4d51c1612aa799c0a508ba3cca7f9cb6f171e2e34a8c8b789e670fcca7889271e66550c3228fe30b224ab4030935c9e670fcc799800f0c9612c44568e0b80c24d82493c2ad1fe64d72052c45d1c161c8cab380a52ae254d4484890f07ba0f7c1c883d500c6157425484a71d0652a401b8035124e110c1a488cf2b1954d6705878108ba382c39180a52ae2559c1fd9589295e563c20d957b2a6a19ccac8953f2b2b246c4ee559395225584322558fab12559cac78442aae301f4152829f2a4a3a44741864b00ea0e5409d84a72ae1563e3c1958eab23002c2c48e82ab1f1c6417589db2b1b5354ac5ca011d07172c741553595225584a9a55898d1210ccab38a912ac2551483f497ba3ce25eaa1fcb09170250fc5c640a59c161e040525587ab0e2d1c45f8ad8ab0f22e445b8ac8ab0b3b24581552b95862b045698ac92a562b42ac1c60b0c0618848935581961a2e4456d957faada377a052c0a51c160fec3b594c2aafb182c301861b224d55ee8548b8eaaf3213c89155778b9255d62e58a00aadf55bc5a45071a0e22b6aa6ac55d08fe12aaa1fcb87287e2b5a052ce0b08ba559c38c80a50b92172cab0868929a9029634480a4aae72c2456b82d3071155c61438062aadf2cdc3078b5893bf0b8c6bc83488037006c4ef556d970a1ef45c5556b96822ce45928b3f24622d0aab4cb13161e2c649188b1caacf01ec74894f0a10b0b4c8425565972223045bd556380fa10ea052c8b30c8e191405295619d2211fc03b555f8d621912aaed43d0c0d5556171831ea7334e64aaa555b95e6556656c8b572aaf39fc55e555596e222f456c554f88fa136aaa5c09f01e555065848ddf15ad54ce5c1881b16f5541e9188b4ca2d70dd418e4e0ba2d624244a58e0b07e645aca8394a929e2552a8b5d5071c160fcca78845d2a665504aa7916b2a7e554e3c584aeaaa3002c00b516b87e62a4432285c9095e28644ee916b1379553e22e8e0b2a0e55041f98785095e1724241864b2a9b0e7c459554187e653c4aa0954b8d0e5526005907eaa830fcc54895358c8a17245005533a9660fcca7884910eb65514007800b257227544de87c31f95541e70583f308ba54943258143073e54cc03a54bb95e20d4458f541d8ce61a1477394af2a51382e1f994f108ba5074aa094bb088a1104a838f332a86191433986971c1654dc1fd9534aa8f0b8c68754bb87e653c4aa28f3329761922aa0c3f329e2543c3ad9541088a1104a838f332a8652daa83d51507e6192c45885c90b9612bc01a80372a0d55061f9954509223cccaa055458d3a1914aa1c5c90b9601daaa0d4cd0c961924007800b197e4ae4456892913aa26f43ac8d549e67003c0058f33096154fe343800eaa7b0b4c9ea55078692143ca83549f92a2221aa0ec3f308ba5494325949f00f2545ca0e87731be654ee915890ea83b01e41f9845d2a4a192ca4f8645297654dca8b867305520ab41fd941d2a1a54a2a0ed5370a1e543ca0e9534aa7322ec5b75537aa6e23b44748b04aa6f2c344788b84aa6b548ca94c91b171d548ea9b8b8eaa1b2de44608b8ea977249c484549f80f20fcc22e95250c96545c32295290d1252ec3c5952d00f2545c289850f053e0aa4a8a83fb09221d6c34295072a1a527c0e68232aa1b01e43bb9516aa0f1164a9154eb813253aaa0ec607013e5072a5dc3f32a4a192c322868900f2545c33983fb09221d6ca5d87732a0e1a14772952d123552ee21e952d07e6192ca8b85130a1e1914339951507f612443ad895d171a54d436b815b035e051496c8099023e0d7ca5d950d2a6f230c5aa55358a1e0fcc325950f0c0e027c1a080352a67120c4595531969a54be8b28ab2aa5b3f7458588f1170554ae16c85b51d9154a603c87892a2d549e04f912729d6048aa92c5c90b9601d2a91c4570dad54865a4951f966e2df451a8b58aa3b0ebca8dcfbb11f154664df8b86aa2f12bc25980131e65545628585630965544e3c484b2aa23017c03083f4aa1f13f423e84aeaa1b246ca5d550b962e0f0c56754f9a9f22bd44648b7ca9cb53945c35509971a22e456b45f98bf2136aa83cb73172222d47e75501917a1c42a62cfbb2a022dc2854c8c515e1117622e801521525314379872329e654140068141032a1924748853704ba12ac3d887690ef62142a82c2f10552540e12b81caa9e710cc21a800ca98b42a422e801509220fcc25784fd298a0654a11800d1fce1e2ca79550197061eec5c454f3832a003421994f2a9ff2d145aa8af11d6e2aeaa79d22929df0feca6154c5a4520bc41fd875b2952192432294b302820e84456800d197e0ab421981cb1fce07347e78e950e222da493f8b6a9f9f3f3c5c854afa95e5312854c015002253bc456871909620fcc02f90a90c8953be22e94f30f0653baa7ecfc111da2c2aa7dc2ad054a1ec2a7ac8b7168953be22e94f309fa005424884b107e653c402f94ef002200340a282ad0f5e53d432585c31fce1e2ca7d890f1212254c0ec8ecea9f707341fd875b293e3f04a62d4c5172153e646088c515d5527e74a94b3293d53de4ad8886a987530c5c7549f8e223b94a4f8b72a9eb00440a286890c9152cea598b7111762d1a5f3cb7117122f9c5c154f3802a12bc25586f30e46017c2ae94efa9de53c60ca818d0c9153be008800d197e0514152864b1162))) (q (q (ReplayFast.packedGroup 6 0x581ca945417a82e074ab17cb1d07fa2bbaafed62f15c554a68a084b100c2017c1f985cb115a34bca9487af0f6a588c9b05529abfa45041f98d2f0b9612c402f81450c9219cc484890f0b8622c4052868912a61a1c76795292caf0d74b04565585b22bc2b08d1231fce39ba8a0cd2f2c22424485e850f0a161a2c8a08646aca722f41855611abfa34bc05284b1095e0fcc02f850f0a26191432596111cee4b6433986870d0a242488b86b929ff046ca7f5651812e00d2b17c3fd162154a6a919537171e54a4578840f161158b63bb84aeabfb58b4afe88ad0b9634bc25884af2a2a0fcc02f80610a1e1ebc3da93612c46581e3459606ac4705149d985910c9157f6afe96232c5e3fcab27c7af054e1ed2b17d62f2c5959365808bc515d1588e6979622ac972c0c71c8aea940b002c95c91f1001a2814a125649849e01d4b23c1f7039559165ab8b4715b231dc55e564383ae072ab20c07910a158fe421824f0f6158f609f8072a8ab0bbca2a563b8f9a377ab17c6f51f1234bc25883f300c21ed484893b326c158b6afe952d2c5e170c2e58d2f096212bca8a83f300be143c3bb94cf2c0e19cc344962ca22f445caa5c1fd068a0d341b4954aac4f24ccb138644ac5f34bcb17563996de3f245c0563792ba1b4c0c181aeac6b2ba44df8aeeac6726fc58e5631a9762b5ab17c4b1095e0fcc02f87770c8a192c6f98fd0ac5b2e3cb15d5f1122d58a61738becac4f162c74856258d0e0032b11c3f30d121912b10c94f0935587e57b840515b958765848af11c722e3ab0dc3b90719586637e93b30f61585e37e82530f69583e09a813f2c1e018ab0ac18b027e0d340e08072ac271a2ca5256118c8a53ac325560fa08601cab05cb09171a239cb05560d96ae2dec6b28b34ac170e341c795a316420ff457952e39d464b8ab04c347068a00d410192d0ac0f19248a08144ac0b103c57154eb831e53aab01c835058653da88bc00b222e40f41a656019616103c57955ffab123f3aafec789095d57ee5808401162d12b685e84ad0ad21912afccb0b08022c82afbcb09163e1004a6155d3960a100458d4e0196122bc420794c297cf0b0c4434b9f801605121c8c3fd162d0296052856917ce574c2e4847f09062e7ca9a8e010e460e42afacb7716622d4c57794e122ae2ae2af9c9192be357c4408880f16e957c65bb881b16fd380670080a50ad257be3c584b2abdb1a1c2c955eb91ee2e42a9fc7790f0a12b2700d5d31c021c8c5f385c9173e54d4241847f014a15a41c8c66700c622cc1cf83910c9a54fcaf4c2a5053e0a1aad0cb4517022e1c3a48b8caa9b1ef458e4e0197ce574c7008b9f890611fc2e487b529f62e7c1d0864d032a5682700c0a50cca2f9cae985c92a6a0294a8a848308fe38042e4954ca9532dbc5c086dd2951579ea6295890e162dba700ce0108661a7400755e584aa1ed2aa6d54d0c9938060ca94af0d0e380400755e38efa1e242565535832a54d2af0c8b305e60bc47ed5049a0922d32aefc719116557765c08b872bb735745c655d98d3257545fd892aabaf1a744208f84abab1a64a6b558d85ca5632ae9c0a52b7f56ac69755ada9f609543d887b50a7a21427f1c19125a12f9e0528be70e3256fca7d95ad002a0e747f18195001d574631987af0b222142ae7c941196d57365848d6715ad572ea038e7f2481572618d832305d2030a1cec5c90739571e4598fc505d201ca1cec0130a7e0e72adfcbe70f0256faae2c94d1a4556feadf94ef0ed62f9aae1c66700c556fe34495beab830b9c1748fdaab7f0294ad680130b9211fc1ce55bd8d76164aaddcb4316924de459f55b7968256dc5a452e5a5ca2b52adcc32106360d7c06155b7a4fe2cfaadac16b02da0c82accc07b2b3155561ae9554ab672bf40698aa6ab634f2c87755af855a24aaad6cbe7014a56ae3c18d3488b3115c22c86d4a9b70b8ca6d55a9839601d2999c9472665555eaab8ad8ab4f0b6476455a18b22003a5f3cbe7014a56843198927032a15a469792ad002a3f8c00755a1ab420292ad2cb6f16f21b6ca5455a387720edc5624ddd8db63772ad0c3f31a5e004c2e4839cab3f2c046398b16ab3b15a4259559ba7960c72a13c2ad284d566603e8444ab2f37941ce558996de22d45c6556796de2e046aa8b8c873b0e74326553580f60634748864ca9532dbc5c68ddd170d2f9e052866517cd3cce164949e9c032e3414f82ad2966193c355888708b92f9e24880a50ad212cca9694b30c9e1d6c70087850ee63a545f34e018c9e2e34a9694b30f1211725f3cbe708bb531447b439d82c206340a240a5814a3ccca9a8719073a421c1ee83df0726018c2ae87b4873b0294a9a871929f63ccc22e83fb073a52a40ca95911c021da43bf84a52a1a56244ee4e01a952065479980a52a6a1c64a7d839d29aa559c2c88e012a910e76a9a87191e660294a5489292ace1ec431e839d18f152a679980a52a6a52a4ac7c78329a9563693d8320ab131e8450c55359e66029422e83f329e23a0ca5495352ace24a42c8800f095e01dc83f95718f0a1dcc42855678f5e1ecc45683a10c9554d61568b9f00e952a63228649115a0e843da4e018ef23802799c0a51e661c64a7d845d295206547f1800f1c161dfca8cc1952a9152a60528f330e32117461487831c153e762e58f9d00154d760c680730b96) (ReplayFast.packedGroup 6 0x5af61ee890ead7709440e556b585e25ae2491c9232aa61e0449154e596fa2cdc5ac8af522ae2afa491c2632d7a498413196bd121e2424b5d94e507e6172c45696bf0f5e1ed476589232d695afeb5d94e504c6543c1f995150b96212c0528a012d7e2124b1195ed2cae003451e82252d83084c15756bfa4265af6b5d94e504c61d6c1f985cb2d7a48a450056bd8922559ab5dd4e52c595ae603a807700e655e2a72c76b29c957fe9bd8aeea9cb172c50095ff0a1e1df4a724f0d92b63c32b5bcb19080a2baaaffc76b2bfd5ad61cd8648abff1c8c2e587832d6a280413194d52c4612ac2b1806100be170c26f88b1115a212c05294e52d6e0fe44ad8f0d0d0e57fab5bd623116222b41d38f310c7e540c366886d2bd95396a6a82632452170ca7256b58f0612ac2b185c309be535439185cb115a098c93092132c463b2c42495ed2d672804b2bc8b1115a5acaadfc25d075950764058ccca44f0b94aef4e01962e1f0c58d484bab7e380428784af0e46098c052884b1d060b9491388d30c4e3b32913c0a504c6212c700850f095e12ac02f872300c21c643be961b0c5603fc741922705ca52d41ba8deb02265074b2b56b3801a07dca815657875e581cb53541da452593c01b82cd0465380670084af0f1638042578777283957fe00695031fd20a7444355d78c7e0eb2a0ece01095e1e2413180a51096588c70084b100be03fca8795151d060b94248875b2bae5a8c91481d9298a2124af68a052d66095c0fb88ad055e489cb2b8645056257fca0e95f115e2217c9bd56238282588ab59d50303ee2812aebce8301fe1a243228649115a0504aeb95e79d2a579aaebd5d72c9e41fa700c7811c015ac65c888b7169138063b58e00ad5f170c7385503aa060032700c77d1c015aa65788b1f080a530a913c2e5079e44b49134e0184c603fc3918719014a212c17284910f0612ac77a805f0ac65aa47004ecba45201dcb554e01aa1a2574b038ecb0d9a062433986871bd602ac70096ab2d5b57c4a578916ad571ebcb278850ad53098c3c184ab00be02944258e830e460b94a5a83af01fe581c38c86890c920e6c3da96a797022e1c7a88b8c90970b942ae83f324f61c8c1d28e172b1a050c425825504a25582b52d61301e55a8e03a807700e62812b50c9bf16015a7e1048344a5f726fc97d426384c65a5caa9569d92962422b4dcadd2d3320446764e19ac9e47d470c56978f02098ab4ac95908d95a4e313919ead231ea4459568f95f22c0c5838afd24622c12b46c32106360de40614e779162192c8488e76a36324fc8d8568b91625702b44cfc111f55a1e26e8608abef3f0447d95a3161a2b0c7408af6ab57568cac78ac2a2830ba4500426384c656ac8a04ec598e62c7a705c0e325a11d0e47d88f71d8a1ef45838c731639098e8a0876b0e86382c13195f712115a168d58b1eabef2e3c4a995f6ad072c7cb40c811235559fe47690af209e245a131d1410efa098ab3ec6e31b5155be48d956f2ba559ee81e92d1069555be40d96749c032d24ab7905d0bb9098e70587432282098c700563797662bc2b0dc5c30d0a1912765c95d0d0a1924366861b2c6d098e705874322821c8c38c80a51d961e0ca6a84ab0ac6586c1b18fb32cc2422c131561b80be1a1401496370c913b2e3a18ecb1c164504052961b0ed62e3caf884df1092548ca9694d50956017cb3d967d25b232cc324567d8ac653548d790072bda40f2b3dd5f7171d59e62e594d0acef027c01a4ecba2821df4765505ba0b62c32b3acb0308022c62765ce0b0e8645040528ecaac27064cb09567384ee072ab38c40515ed59be5868b91164655b46e74ecb9d9638063b58e01171d584e0c58648a0bb41745a451e9875e3d3a765d45500f21c8c38c961323d212ac131805f00e63b2c2e5813f01d202a462e80c8a3d3143c28591e8ac2701ec74880790e461c64b09826300e604fcb11c68b0c91584e4ae96129f8721b443786d29c174504b11877b0e3253542558e0b0f5e1ed47e18563105a59b49d95623a2821dacb11566bacd62c22b36c68b0c92060c369566b978a2bc2b34d1270c1547d629e91f4accf093cb32c2bb050d598e9d995a8acc300d401b900682ef14f40bb504fa09e2c72b2fc2e306ba0c6ab11c74322821c64b0d94d50956382c3d787b52c9e017c008962300f62142b2dc15f1ced586e3c19140ac2b1a14a6b54b78a7a52daad4c7b1254656a442851e98d1647a23a1d2130e85582e5a78bdb1569534e5ed8ab6a9a322c41a6903d2cb600da8ddcb3115722bbca5f8faa8e87450405294d30d3e597c3a191bb1162172c49789470f0653421c6cb55168a184455d4249871a0e241498248a9a345043918719014a12aca6a805f2a221ed432494b5047e0494b0a92e32c151eae3d582530c9204d403153af91ce586a8ddd4d30d3e191c8dd818329a253523a1c69f00f201ec39187191d22191445885c30b9624cc039884d0ed21d0c25581cb00c24ebab2fc69f2cbb029450a563f801604e4b1f8062ac4f1a24b13558f87862bda7d2ce7105de0d8c7d24f6d82be3db2a94cae11aca2baaa69d1410d1254a42e594d32b1e1922a94c68922821c64322864729aa143c28586cf02b654a2b2dc8b104060d32b2cc6e31741581ea7a8b8caa5339dc45951419a5e45042e584b1095e54541f9805f0a1e)) (q (ReplayFast.packedGroup 6 0x1724af781410d82489c327954c8d8311f402e8569274a578c162800f0b261b04b66c6c308e15536a579607171a4b9647d88f725ca5b241e1954cad932e145698e8116353d6e42484df0b26509400691f1280e57c47ad54a9ab1a0b9413a94a8ad8320dc498887b0b253d6e4e98f5b13a95afeaf282550c7614f425691432da20ea2b5ec039006a1822af7c64d095a450c179956084c70ae42b482632bde1e0413156a7a74a0ea2b48c8c71eb55996a628e950e15589e7508ac911762b3aaefc94d1a3d098e15c866504c554fe153953eaa27044423554ff85c656e2131c2b90c9e53fc13195a0a9ff0ae42b4877d2a25098e1318483057218ccb2796388a2754e45a242638572098c2b486310962577c17994fe895b0bc412883ac857312b400985c908fe120c28982b90c89562e4aa966c8a27243c325909111660e6491542b9857202948d8958b095a11fc2418513057219cc34287810f1652cca6284910eb61dd4a908e952c4d598e2c8884eac731a1c345800eaad355a458d562d9dca58aca9056278e16531ab12c3a5053611b2af1c723094e3f2e9d28fcb00c556fe1618470ab171e1c15c5571aade2c9c30a8aaeaadf183c3088aaaaa770d7418e53a785960d8c23542b9857212b423f85c90c89248e9d386ce857312b423f85c900260ae4491864b212254ea7e8cb450b6a2d52491c68912450e461c88b00924712b423f82b90906144c052956f1fa21244ac4875b12453f463c480a5095a0ae42e4847f0906144c32580131fa255bc02f84b2aadf0054009847f0b92192c7e8805d04ca056c848922b0efa1dac4248687001e55c4a86952d0ce655bc5c75571857e11ac10e82aeaadf55bc48b51f5968a28d45aa42b9857212b4241847f0b92192c67b890e92472e045b78b870f7658e215cc689095a11fc2418513124647d415c55538eee12caa54d27b074947d63ad84910ed652a2631c91b18c636ecaff4fcb849a599215cc923095a11fc24185130ce612443ad8fcb095a11fc2418513124621242e4864b0276424405284a72c0e1a1c031800f057247d41d796a6aa7f0a8c3ac54c995e2101458f539b962e26cc57451f5849a5b0414349238ee2248a67bc3991165248e256847f0b92192c8488923095a11fc241851309221d6cab34c63963626cc57649238276172439184a700c61a1c007824d057a0a1c1cc95de8a27172484891f52c9e003a256c5131246318c3c0878b0959318e1318cf71246318c81a864b0732144caef9552a17b24f475a4fcba95e5324af889172aca23045ba8d5516d13a165768b511d6e2ada67bcc630a26248c131884b014a243c67b95932d9a0bc49cd4cf7a06a42443c38cf705e2589267bd0351d0612443ad89d513a2286400b88b90f7a1e047e54c638a26248c13180a518c633dc54886450c8e4f24b5e8bf102820e6c1408e852d2224ca742c55d2a7e14f41318e850dfa5afcb314e858aba54fc29e80752ae21ec438c958a99ef144cb4e80a519ee318c28991b1014a098cb6d89231d0a42f474195bf2b171bd4b5150bd9d0a029413196db0a26248c2c48e7b217a1dccb6888b29d0b029413196db0a26248c38c876723ea5b4463c4c638a26248c13180a51e3a33dc4878e85152219149e4807500ee095463191b12ae32144ab8876721793a160528513236233dc05282631e3a144c491958b2bc63a0c32596a30dea3a143da55e38c8242f41d3877305e65a8aac5ccf70a26248c38c87670efe535470c4cf78f0e144e289962d1246098c0528cf72db6578cac596d92da5562e05282630a2633dcb6d958b0a2602941318cf72db65b22af1d5e3014a098c2898cf72db6589c49196d6adb748a432095a8adaf5b5cb6cd58b1cf722bc3208e7aadaf0fccadf55e38a26098c0528f1d2bc61574ac54f1d85e23c72b13ccf70a2658b44918263014a1c6439191f50efa589cb69d5bf0aba1a24938d5bf0c8256a48fa96d1075a095412d806302d228049389590ada30bcc1cb806f80ea01bab13d6270d125b3eb5596c98c820e9c1798a00ac4f0bc412e8f31039556fe325839b0f6956a617895bea4e3064c0544cf78a2658b44918263014a2a44322864727925af42ae853d04aa33dcaf1962704aa05045488bf1050249c4ad486fd2d4549c60a0927120fd33de289826312464f2412a8a91014a1c643918cf72c4f0e94a7fc2f1140133de322853d0c8e05049e48a9117e2592483f45138a26098c930892304c653fc81a90912d920bc405296250a26578c2b180612d9e589c4258263124653fc81a864b027619ccb1684910eb60fe416594c9295e543467b94f6a9ff144cb6789230f1212b2289d62d2d9e589c13196c91246212c05296d1206a4244b69890f04c6248c052884b2c5a5b3cb6496272da240d4325813b0f1a4244b6983d50736144c287884905e253fab6ac1f9068a08a40e554ff8022031c33986870d0a003488b81f7291a0abc11794e3035e53fab69c2f1273252bc5c6951b075e58961d282572c495b4617896cd04a20e941ee8ff297cf20e44a28be6ac4f248c0529626a9ff5234a7f56cf9246098c38c8e112d915b3632286470aba04ec03156cb95da101458d56c99246098cac990352b155b1e0a083acac5b1dacb1656bd9246098cb5e93c8ad8b0bcc459551daa3a0e92b61c2f12d7f1be4a8182050019) (q (ReplayFast.packedGroup 6 0x2a5c52b8a1329fa246483b9081278e0ee479c53c78dde1ee43ea87d30e5a25cc0ed81e5029a4f1c9b04fa586c65a1269ed6e70b8642ac377832516f21df45c3881107422c24a7e80a52a1a24648d5891707f62c7c3398fb32da23e9469e96d52cc15b46377853f2da230a4868c64d02c2457a855d6e716f21df45c38811074254343ad8b810f062ccc868943f246242ac5aa56e796f21df45c38811074259aa89bc1e70dde44dc39656af81be00d2855c5c32d5e42acab056e581820c8ab71c6e50e69141e30585070c093e961768fa52159535e2e194d70c0a2694b6fc6450c9a199c96c56b38dde39c298ed3c31bae271a8d2c1390c8d153e4b489c10a9d35461dc82d3070d153e27984f50a9e167238fc6811241029638f80a48e430ee46a843a1aa1a05dc39083a10fd2457c3f5931d234956569d29432a63b04ec172927b2b6a0eaca6187a70ce656528d2c1770742457c3f587e92a1204ec3dc950d171e2e3456b931d2d664e94a6186732b2a1e9c29e96a7234a1074aa456b3971e3ea458f55959d06192c45885c907560e9c12e83fb26d25652a61d3c90c9222c43d383aa94db1c5c9b288e116f62bcc590881125511c5e48d89172bfe2044b5b43a18efa05dc39087172d665b7c3c18a6d05ca54343ad93bf0ac215b42b38e8321a2530c32283a107f61724b6a8a00adbf5acc77a96a9171d5ace3c196b2ad9f0f4413c83a4ad671df4b5990d18ce654345c390d1171d5ace3be884902ee1c84b6788050ac215b42b38e830c9219140a085c90b86137c2c996b2ad9f1df4b67950902ee1ee41e882792dbd5b863278d5cadbf2e045c38b8d295e357432794ef16f21b8c5c3880d074a22c43228f5b8a461e5a1d0ce8305d6192432281410b920e84aa58f5aad9f1df4b6756dd87f657cab67d509295e2e1c5c68b8129ca3d3aa19c2eb28655326a648b8ead7f059436955b982760fe2aa2d5b92a89597634e932ea4e32cd425f8b56a23320dc4434641906e24c20bbc2b902ee4464377872d0efa19049388bcf210e0f7c03185371d063b2a938c6ef050256b4b5f9086a3eb0f745e75119971e49c40bb950d22322e1c5c091f5270555de1fd8e7ca3eb199497a8a90a23305dc15c872d16f21e0c0ed81e516662f3c484890f07be018c88c8a01152219cc34291f4aa3310bc216800ca60f0bcc2e588b2a233172498385330d6a4462938d26102ed47a617883ad055e05040064d6385e6358a0bbc2b90efa47a4377957702ed19062e496d082ef49c40bb864129f65462abbc6ef05e248a412e96970a6e14f43d881df00c6214409d94fb2b5149c6abb96d12cba2802320c1772d5614fc320863d0c6614dcad492712d9d597617981432d822a4432695ad29f614dc29e80632cba002ab68c53f091e1ebc2c796aaad2f48a412e81cb0a7a1ec41558850a3d32e3ca57877d2a1a47a4b6e96d105ca57c4b4b56dda3d20ae40f3872cadb7193c47b56d98992123a8f4d4af0efa54348f496d1115e57c4a57950d2d2f4e0c7cc96c0a3d31df4af894af2a1a5a5c7cc82b923d222c417882f30e5a079450095c3260d5b5eae18644ada71724983c6470c8a04ec2998062a3d32de45c086e30efa2e1c5c687bd2a1257c4a57930723d20e92b68c6732c555b060a18a912286570ab4bc6732a1a5ab25d4cba900ed119e36684670d9d145636985150da14f3e1b893ceacbb0644b2e5683ab864f22b2ec16b015157be1a68a20abcf22c41d6527385d649ca8d6c82f23593cfea7d8f3eab87198cae155e38c36521aaeec9a50c15467600792d12339575629e882d0f5d56fe20e95beaac35084ab055b98a7201daad2c539001d5686ada95b8aac3345c30555539c2e0eac1528260aa9b43fc03152e585020fe2879c5c30c9a050c128824d0072134c2564d178de21bcc01a450f96f232ec5c044ad8b92003c0a0864c8573029415c84ad0ad2554a256c76b0149098e301861b1471029615c8665057215a425684b30f1612b415c85690962172400984b30a1e54541f9826309221d6c326866725ca02940a281830daa250cad240a5814a0ae42b484ad0962172413190f325ca199c03183f30c9a4ab4248875b02825794af396c11286345c00754e5963e0f0c56b52e5857215a425684b30f123fca256c781095941fe03d818526ed12b615c866509593b16b418b088e333f5c82d44ad895a5a5c23f85c90026098c15c85690c9e02943268161028a018c03d807903061c64762907f178e09dc13992e5128e11c2972d607244f1c8c5c6507fac0e54b44268931128e1d0c5c64ec584c6597438cc4ad2d2e11fc2e482630c9a004c15c8161028a01ecb0387190c9e1df4b5595dc8e473b1458444ad814a12b48d887229f9722c431c91428e471c8c33282b890972de44648af08e471e0c3be871904c60ae42b4864f29aa12ac2e4864d02c2018caf295a08d83328c35e95d4895b1e04256450ba0ba539227ed27b05ca5a32256c2b90cca098c15c8569014a12b4031813b02da48d41d388b105e20bcc32695610a7e14f412d807320fd12b63be871904c60ae405286c109fa142c25296bf109212b42c986370c7657ba256c0a505721c643be86c1094a5afca57884b00ba581c39182630ad2193c7198b8d25ca3f2c83f8141095a01ca360c0a50572098c2b494d509561df438c95e51092) (ReplayFast.packedGroup 6 0xf941b7949b121e5cf44f1965f2cd55aa62e193baa6c708bc5c393632d525cbc58f8b7910225434ba0965f045e2e1c5c087bb0eb65cea9b1cb1f16f208bc5c388112e5e05dc3c6950d2dea4d8cb9f5739ae5e5cdcb9c573d8f725ceab9cc177045e1e345bc8b8710225cbca86875b163e5ce4b9e974187b65cfe8d58b08ae7b2e1c5c087bb16f25cecb2f94c924fd5cee5bc8e2b8db638aab9cd7332de95cde1f28f3cab930dbc1f28669179e078c162944129b60c6c173820b05520a8c2368901050d526e1b783e5179e19ac0f195c89e7b254c6d1421d9852017cb8383ed06360c8410e80bf02ba3cf432486fd0f4e072a9b1c66500be5c1c1f6805d05ca04eca4d933f29860a9412e86870d164d8ab9ac52f0a66138ab7ac66517760ae4b7a890eae6718941ba80c103523df2b7ac66526aa454c481954b8b525bd29abd35726a95126211954a938b07dca244661809e271433053bb8b92172c9dd573184ba072ab97c22f02ee3fcaae0cb8916425a045854f159e2a5702b96c6630b521b32b95cb43137e2d1ab8dcb53137e2d5ab8bc951122211d40d38cd4845f08bc5c756bb85e25aeab8ac2f107555afe43a96bf19a95c16332925ea07f065481f570388022482b7dc2a5074d5a262918648a6170b0c417930a9b7319146dc8648accf073460a5661a74a107423856218022030aa20c36f03c608ca860cde52d8908be11790c117022de4a8694411612206c8d59716aa9b46ac58b5441845e1994a20510b94f6127c8855441929e497a27bc96d09ed46964768e92a18358841174c1786c613d47d9966090e72bf41698aca845f543411788732e2a2e3227ac2ed182d02268608ac2810702240418a7f097e13d26b4d3a52e0921ce11787892a1a2de45c688e1122e246c40583fb10e62c248578e39163e2bc41b182cb0f1235a44ad847308da06ac0d281ad00c6553402182810b4e08cc821c1fd207921ce1fd8b451666410c6f08b552e261a144399440a0870fec30686150c1e2aec5aa80292e261a14a64944110ea521a7e1c375157536266c488a500a53e76165836f12b64f2c2364d698b5a5c0a117c1770f121d6c599822f1ad22d12754c2e3068935a65c08b6f171a248e24f8d54849f1ee46ef422f971a23840bb8b6f16f21e2459995892a1a1d6c5a2822f049e2b5c89988e116120ee424f86db2d12196c3888a9700da284c4b882d30db6295c0e7902d1155093e3c4867310e608bc339824f28260ae4ae18922849f08bc5c681772b1219cca8681e3058e017458488e11ad230a47ce8b1f049e2804821874b901646aa117cb8d0f1219cc117874b10e721cc43a87e51d523d8a3a5c74b1f8529e64128a79052a24627e1d72105725becae1806327922a4409d88ad140256a412e972b030e3f0c3d8474bae422b5c47082c7234a0f4458f8e0f2e42193c5488bf11402410cb95886d10de05043698187228508be5a28789166605dc5b78b790e9608ba9cac7e52e35469612a8d63272a2802491d6fb00c6248c8d28a00845f19cc1174d698c9e35a46399667163d5ca656983b916093aa6ae186cd0da606a40ad8ea90c55248e3c481d905ce5cac0cf81351246191c2e19728ae571bf4aea9727ae4e003264cc1cd1931504e00a86fb282546962e591a4ae5318ac0608deaae4f20bcb0c571d92b627dab33c36f12b627dcb9283232e4e030a9cac1d704a60a1a7cec1e3058e0174030836f12b64f2cb8e97252cce0c8c7ce80c2849f078c16385cb0c8e52dc04c813f00164e5412787b128d6555410e843d055d13de01e84f6ae4f0694361939529ed5c961bd81ad08e95c8e37d853f14a15c764ad81a513ed5b0609d95c32d7e530a43ec537245108be15c96fb045e21f44ad971ca6430bccb60932100155c8637d853f2baa46b4256533f85ca4cfc031571f915a18dcaf2422f85725becb8d927b00c608bc0d589f6adf716b4b7d422fae3a0894117927cae370f5c163971aae3b0b94b85927b2e36018cae1813b18522a441d5825d054a4d7401a80371896110ab8dc25503c60a1ab8ccdcf163d5c5e6928b1eae2b2de45c0881b25e551067f68a010df65102b89c14305e65b0463883ad0d36096c0054fed8dfa0bc47f65711a4523c7429b93a4ae1f0bccb60570d9046130c39a56d98df614fcb6c570b85ca49ecb825709810a021c22745738ae61cd2a4dd7051ec2526ab83d153121d40465ce9011123555367b1954cae0b0e9c1d2813b2df95c0e3f182b92df55c063ec83c51e715bfe1ad82e3099a1324a0f8fb32c11296637d8a58adfb095403156fb8fc614dc331856eadf300c40178738adef2f3c9e456218cca5882b7ac5370add01b61e5806cade712843eb870aade305dc28956efa3562c0223dc57908f55bb64ad96eb835a3442b74c3d512215b9e0c196d182b606baa84c5af0c2e1b329e3c0ed099200e2855d41f068d0e86581881b160905de5c783a12a1a42ac0bb93c716f22e1c40890d92d0a2c22a77d1550e694f1e1d08d2302ee2c2485595f12a1a5a12691c9531a4544de03d868b1d2d05de1d0817718de0f7c09d87e7226e0baca7783a6a26f2914b5450ab87423e963f886651b090e861d08b8e9a7b197432d897087430294b7390ab07420b8c1ae913687432de4a8680a50efa2e341d08b09170e2044b7390ab2a122b5c7d28d3d16aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c287878d1ad64d5c7e287a9120203aa6b5d78f28b205cc5bc8b6f0a1e2c245c3974f299e2d543328b1f15ae0ec41698843108255240b8880b152e284c3ad8c290c8e4d043d4818b036235ac57894bb07fa43e4bc5915519991ea6614963d0c8d03ae0b982b91082210c7e280eb299e55244058b790eb62f3cbc887a8a9df2bc4a5d83fd2f1643e4a774d6ba8aa35aabc8ccbd05155d3ea2c850f0f1a05ccba793c0af1f2c7c5b7850f16122e1c5c695892311576e5c38b812b12576ab44c8f1210a34ac0929688af1b2dbc5c087bb171a56246e7578b81aa0cbab1fd60f2c7e5522a2cd4591b5e05cabc4d71917195e1e45686372926360aa36c42908565522a2ccb6f0a1e2e1c5c687cd161256240b98dcf28da2c7a9e8d45927a224cabc2d4cf2f0736a45aa57818ffa077c396577f96222b146fc8aa8aefb162c2a1577b83ce5552bbcc0150de2399abbac9390cca36bcbb397790b96368c497922b2eea4afabbcc66512723b7abbbd2bf0b1636e2bbac58b0c91558e03d9562aee701ec0098539028a1932bb8d0870c8e5dbe140976382be018ab6cc7a324255b562e1835d2e9a4eea3d5c8410f562eec3d18649026a057c88b892512191eae42188411212243c4928ecf1ad64b4401a87ab2da91ea6ae387a92ec503ae28396d901d64b42b6cd6d9006a141abb6d14b07fa4932bb5c1e32cbd5da62c7858b091e01dabb3c07b00f22132bb2c9471a295d7e8af87a30cce5d7abb1c64d2c2e58f27c9c8411f255d86ae181270c895d7e09a8648a6d7163c9b54d9f813e367c326855f0c8d2f1e13a8bc6aebb1ee48af87a311ee04d43278648a1a314fc61490d128255d6e0f2903aac7f5864b1f8074aeb307840394d2b8dc634aababc53d14a15d56ba7892eabbb24bc15695dcaea714f46c15751adb61912ba7c2ad0b861a642838bfb26d64b42ba6d67b01c60b8c6b54bcb979609dc1fa5749830e0644090559fae92567aba5c6470d9e4b640d49126ae9323dc47d92db0f9a0edc58e5173801600348b989bcae8f0dbc0ec8322ab370dbcacd54938a6e524aba2c42b12654ae6214842b25715d0e162846aae73017c2b68db8ae5f2d1c5ab8dd315b1575621a970f00e52e7e37795d48307191c369818302b62e7a287c77d0a1d5bc60af83f49d3f061c21d4d518abe193252cc13107724d7a319c82b0fbe18ca50ac8e71aa118ce37794fb0f624824396450f82e61a240b98a1502e6143c21984352a922964b2e450f82e65ce42878a1524163a7a287c1732e7224dc2878b55168a16d4a67851316122de45b786db2e5e2bc416c96f11d3e24a43198b81271b23c44554633854a4e34319849aade305cc49b96f0ae8320e4496573f9ec65752b9ccb8d2b122c245bc8b6f0db605cc34489430a1e533c5aa8b450b6a2854473972f17422bc2b97c439086e5974aa453d1886e5522545c2eb27a1020e545808314ed4f4621893d126f95cb6006800f13795bc633296f0adef2cfc59c92ed16495bc649588651b35143e34485c31946143c34c95d92cba20e430b919cac6f10dc49655dd88724ae234cc6990322063432685072bb9552e344866726c706ac36951eb86f611ca762c4331fda01d271dd5a323d52fd612a85ea94b3250c0b9471b915a050c38d8d62912b1bf43d887af038e22522f5c7b1115e0eb2115c375024608ac191450f8d3224aa145c5c914b108be34f935c82ef038401a417380522e3a081c173033900a6b78817716de0a2c5c08b792a1a38ecb978bf512a600a455d936315ae2d1405a8665045e2e1c1458b810f7605dc3c6950d0eb619cc28a81991d8a2d541c685b5170223a45bc86db1156304c28782f90bd6040a762c6650b863b7a5fac0292e5e19941178177051658dc7708b8717022de4408950d1d8a49fc1fd94c917ea552c6dd4bf5915a22c42e485cb140235acb6a8bf52d493b164748ec4ac6f08bc5c3828b2e5e05dc3c6950d05722e044748b7910221994b7b8953122258dc62656f796f2204458f973f0cca2e044748b791022243c9d096378b5258dc2b7554b970223a45bc88112e593b16b1b961a977f1b6c5df4d3f977619ac5e6890c977f304c5df870a85172de41178b8700525cbc0bb878d2a1a552c5dd87ef1a7e2d545dd814d0f722aec54b8a5714261d6c5a2838d0516436458f428b8db616d4a3d84a1102230cc778885f05160ad44b8970d12f934fe2e186850c2e5bdc69f8ec4aa975cbc3328b79045e2e1c0bb878d2a1a0ae4aa5890f21b24e847624c0184aa358a014d72f02ee08bc3c68c0100515cb633986452c6f148c94350d5828601da600c37b008219944a981ad0c4a344c28a90d50d0e1a2c94e947f25a100a61178b872c6e2e0458f8b792be205dc3c680412e5e54343328625235638ec93f8b090ce60feca64802905d630041d293a10b525cb448182b90ade5cd428c4c0191d208fc6005637ae5e05dc117878d2a1a2de45c38b1f2c6e5ce2b9ec8112e7d5cee3348908ac6f204402086252e762eec5e681a902d22c2409188ed06d258dab9dc66510220ae4aa593a12e7d5ce658f822f170e2de4408972f2a1a1994b9c8bbb0fde5cfc0d4813b298605bc343868b0176552412d83ab11620bc4325853f00e95ce6b978665121d5bd6140827d046559ae5dd890ea6c75cbc117875b16f22e1c408973926c6) (ReplayFast.packedGroup 6 0x27c677289f12e76434eaa68b7293e33f047728b531716283c5498b4316da2cc430786db093e1c2cafb90bb0fb2154c32e90d313e1060e1b5895900ae4eecb8c8647296e16c40c180792891508661485c30c8a22cc4d286fd0c16508401a4ed98c4643ea0e3c7a927321c8c052875b0c9e071ca9694c50f162f9447b975c867f3b645b941c78c9e1ea439180a50eb61e2c5f2978906fa0cfcae1875b0e461ea432780a50f162f94bc482c512b259240e386fd11b2189c35f804308ea11ccb7a97918552082abc4d3992f115e3e5c4881117215e365b6881116e55a56313811d0d8a2362b20c07b2c81071e052878b0e46570c16289591166236431386bf008611d423982852dea53ec0e3820aac93570c3279399115a22c42e585c92f0e18dcb51880b03ae585cb24827f050a2144acc96952bee22565b88b3522ea2d5a0e3c1c7037a22540e187b50b1608cc1508850867f02943c5864f0f524e64391875b067e2f94bc4d5f72ebb2e245b88b3517222d5c4089174a1430bb417796a29f0b22b445885cb0b925a8c0fc82532c850cfe052836b0f161c8c3ad95c317ca199c4ac82c51dca236402b86bb0d7e010c9dd947f08e611d4bae84252dea137c50281ed067e3e14459880b21414b4e9698aceaeef15b4404572fae5e2af2bb9cadb16922d646e98abeaebb0a2cbb984e0aeb724bc4959563257d5d56b268b72ae9f57c44068b84ab770294a6b88cd0f19552e5a0954b1649565e0069550aa9748c459c47a9814a1e043d44e5585ce3952a63c37925f7189c7a34fc5916e35acadd4699a9ae2334497878d12561a6496282ad23391ea6052878b17ca1ea25dec49f166d1ea6052875b0f522dc45ab8fc5127e24ac4058bbc9f8b2dc43918b89014a1d6c5c88811177b45d43c58b348f531c8c052875b177a1ea47e28b730f16531a7e7c62319711ea605291b1127e24acbb392bf0f5216142c58377182223647e795632796552c0318db9058a1afc23a4fcf85c64eec45995970c893f165de8723014a1d6c3c592fb1db352cc5a48b37093e3f3a5dec0a5177a2cf45a688c70b6a3f148d8893f1256210c42092fd15d21e2c1bb8b2b182212fc76c8ab29f8b2d34463872316da02945b988112a9a3f14b26554d902255345804bbda9660294391875b0f160ddc5de91b1127e3044495880b1086210497e94b100fe10ec0b895f52dee5d1457e92ed15f15d163e68a4113e628dc53b8b2715c22c3c04a8f07856a3c1a03fc07f001e0034005801713a6290451452fd88724a8c9688c24977b02943c586db29661c8c3ad8ee51f825cec5a98b8b14a62a4c5a194e1166252fc24f860f20ee1c2c85d92ed25fa1f5c2ce882517795cee4df8b4914822cdab96c7cd137e2d246ac8b36ab372bbc16c95cc9f8b25641bb82e300ae4eec7e288b30df65a8cb8c94db2b36078c05f8062ae33017c03085370cc65d846dc55dbabb62c32b6acdcf16454ae64a0892f1256210495c56a1928224bc495842908562104b33c00b2e5958fe5a98b2714822ce28b9c941125e24ac214842b1082002c006800f22e6274c5248a28ac0b250468a55dbad422c1aae6c8ed115553be97188aaa95b189c65a54598c1e184c5564c99893e305464c85dca7cb599c18d5341837200da87cc01301e135aeb028afa97cb1864a6b4a0196b2206c5a849258c9e374a3d5cb4110362d223d4c07b00be198c2978db88e471e1c052450f8fce24221c2c84128d9087613d828108e1025616c86db0b6a1c2c25084990e6a1cdc79084c303e22f9404a8ba281d71fecb9d40a582e61d6c28780eb014a2e1c5c083850f062ccc10e8b8717022e343de96070e461e364958ca326d64afa391cb09128e5c621c2c0a50a1e5dd40b9428783ca0a1a10ecb79299e52b209fc2d3117e5e12052c0eb014a04fc37787e70e5a5d6c0ed8bcf282628049b085cb0a6e5dc209fc13f0b92172c500960716122e3447380eb0dde02940b981db0e5a087442088432eba552210ec0eb014a04fc37785c90b9628040ed872d0f72581c58481731256251cbc4413f81d602940b9838518522ee432386450a6e08744219549027e04d4391421d82e60e1432285370c8e2ee4614821d01d61bbcb1f915f026a1e34aa44385843a05cc1c2884110865524215864f171a03ac05287830f52138414595cd0dde571a3d4d12902e50e16075821d02e60e143d497452a911ea60b9878d88524f921c2c6ef2eae570a10ec0eb014a05cc1c288411086552410e8c290c8e191409f81350a6e1c8e500806303be40ea1c2cb1f171a03ac3778b0902e6581c10e8c291772191c32285371b9e1ee4b1f421dac0e2e34327872281d7143c0b9878d28b203ac10e9767070a576c32789470a2a24bc0d59776870b2dbc287821d17022c2447880eb28b22de436d878d02e624ec71a975510962bc42898b451b562d5210ec0eb28b205cc420884300fe5522075c50f16122e1c0b98b1f01d65dd4bc640eb963e51645b7850f16122e1c5bc81731082210cbc780eb115a22c42e485c30b96533c50087a90f564d5c0ec8925043a5b545dd94b515e25c1c1d782d907fa14dc3da8649047e04941c247ab940206c45aa8843108255240b88b1f10161b6c5848a9714261d6c56b82d307621eaca7747a9979e18dc3f7961681d75e3ca2c817310862104aa48b7916de)) (q (ReplayFast.packedGroup 6 0x25640528f74912b25647ba43919fae27c45b48b6d169a231c98f862316561d841c88ae9112a24fc86943918c4e2acc58b8b0105b20e441aa9158a63f2da44638b011fae239c98f893f16e65e34afd8918a63f029446f836b069e2c0457482d907220e04a9749f19fae02944f88b032bb62bf449f892b101645dc57c86231606576c6e5c93f11a927c67eb94b32f36372c7eb94b3014a538496a8895127e0dac4f888db0d7a189c98f48959fae52cc052953113e20294a9891b1112a24aaa98c36111ad538636d8dcb1fae52cca589531127e5ceca70959b171554c66e595311fae52cc05297452f3b189cb245745a9621b6c47395f5137e1d74b7a91b11256202c156974502e210eabcdcb7723122c62bccc8e7115559261c088de9b97239c7eb94b32c922ddc6e58b18af2f0edcbcac2d321ed592631180a52c925e4e1b588daa9c353844df905cac93239c7eb94b32c922d4c6e58b12ac9352c436d86232a6252cc0528c472c915dbe05288d4ac9316d447394eeaa633f5ca598afb167a2d0c8c48b109b971f346e54fd7ac920df44aa80a5185e59241b596491fae536456e838115fa2c0c4aa80a5154e455c57c86230b5e29f436a91b117f259740c3883926bd3f5eb24834f1fae2c645758b4f07fa0b648b2838115693f5eb248fd7162e2ba41fe82d907020d3ca9851598c4e54ba7ebd4b32c925dbcbc98fd707022b9416c8b13076e5e545574fd7aede0e047eb411792aa16bc68886cd022e45627ebc6db11ce52c41a78955014a397453e956f1fae593253ec9550b5e1b5436681672b8606bc03d807914fa222c44487e510a55e4ea5894b32c925dbc4aa80a50c1a188c313964d2f262c4c57283b705b25e5687b837715955e4ea5989550c1a188c47386272c9a1b6c1a797951faf5bd47eb9792af2b0d3c4aa94b323620fecbc9d78906ee4b8abc4d16525da2b82bb7c37d15f6255405288d50c32189c1b595fcae73255446f86270c46010cb954eff859608ec11e81b9271207ac23a82831dfd5cb68f18b2aae570b2c11d823d0372082c15582a911121b2423956f5a0ba2e8457a56f1893e418ab24c0a52c91459e1fe9166ad7f2b045519507159559b61a883531551593655592ed155d59264aa88d6abfb2c4455695fd15c62ce48b3c2d922cd4b6e5818afb16022be496d8a48ac7f2c4c6e98aa8ab931f348e655bb978a2bcaaa6d72b1679552e3af8d549ddb0494776531f9d9a4c7aa83c2d917b9526e0ae831d063e5444bb7531f85c648f632388b302ba51ac18e81e32de13b3617185cb0b9248f49a08ecca5db1b6c24f875f25da42ec385880b263d057604c815d01855086169929aa803374c553531d8ada1594445531b95a22b2498d8ace8a2b37cc0c1c0130b965df432640a5814a060c28a894b0cca368c07589090fce31bc974c15f02ca3a5c324857f0da54b2e59288bf158d467683680eb22a514560528183233a252c3328da312125afc1428d211d9e0fbc401815f02ca1924369853d0a2a16c2690cda30cca34846268bf30ace59b46dc52ab8c9e37da8cec183014a456e4a586651b4624248a985610ace59b4b9c50a186ee577c4a68ca9293657245e78cb502264dc2805c94b26ad1c8e14193710e460c6a7e7c94b1f9d248eaf891aa919f23b44d947a9929232845e793b48e47026c061418383061ea45688183014a1c8c3c08b688e47060c5bd8b030e4658ec5bb47a9814a1e04052818316f61ea45ba8b3f0eb62da43c5892316591ea6052878103062cfc5b480a50e462c0c5bd88b70f162cb424f8b770f9a239c3ad8e890e16193c36c87a9185202940c18377263a5a4c00882e728011ea66e78b188d334b4400594e2830702943c081828a0f3b5c1fd81c7a016456a0c1c723014a060c0e3878b0b861a6405241c7814a1e2c0c180a50eb6071c5b88b3516ae24fc6db9174838f1c8c28394b10f524b8c0c180a50eb6071c5b68b3d16022cac5748acf169a12fc1dc8e0916d65a8458b8351236224fcab1892b108610ec0c393770c4e460455941c78a0e52c40c180a50f524e64391875b2142233c0e38afd15f2467497648cf919e467640592aaa143141ca588183014a2504495880b21422bf49748af8a1431d6c39187a90306029428394b125c6239c850517391ce4b2a850d399128224ac40588cf0db645ccaa58da92c7d141e0c180a50f521c8c3ad96050a0e46c449f892b0f1622564059399112a10e421b90a116da2cac5a684bf118e38245b5884128a253b400589bca143202c46781c715fa3e168bb8af8919f2d4c8ba8b308a0f02942e18f850a0e187407680ef0c06133426492d725a25af4467843721153e162e180a52b76535c466892f258e4b1421c919c838f1f3471d4183830602943c590a10cc6071a0c1c0a50f161ea49cc87230eb6060ca628f850b864c0c30c84b521f650845b88b352aca5e3c97354219c76576a7c2d5072eb9060e391818328423e14ae155079dca0cfcaf894bf16d62db4a838b2aa97f5c6c4df8b31297e4b9aa10c0a50f16060cb8c81c78966071a850c7a927321c8c052875b21425d743ad9449284227c2a24d44916e65e34b2654498db65cb2a10c75b16a62d0c5b68b310c1e127cafa90bb035a16548b850a18b86191c32289a52b05060e61480a50f161ea49cc87230eb64284a1081832eba) (ReplayFast.packedGroup 6 0x3ca603f8cdb8cca456c6d18909050a348476792e907dd2f3e03f8949179e199424d4bcf80fe34943d489490cca368c4848ecf19aa05940af86d30b4e3a5a08bc94920da1fc408b89090de22f3c140827d1d5a525c4454be595fa500456141bd893e2be208bc0eb0fe233ba050cf29167101fe05281170c32236c1bb8117014a186446d836b022e170c30c860500fe029446a895518ce11649818cdb0dde2f9445980a105ea06f4395872909f21facae1974a99b753e49bd8cdb16f54dee9bd93bb15ee2b0c5838b050f7a3ea29ddd5f129f23baa9bdcadb2afe2c3299ad01b03ce08f411c82bf04154a9e5828b0d16062b74202927ea4f32564630508f8ac21c9a827c1e72cbd406e0f092789f8b079c93b872b094a4f5a7c2c9590621045e08b8f7700fd296652c8b488a131bbc3ef90d10a121c9a52ccac915c635ac73f8aac8a13255c00482cb0a12222a4e6cadb20c62afa491c40f1cfd045e03f80a5022e2c2c5bd8b4716ae2c8446385b5124627345c88a592f1e46aa52ccb5716f6255452c953119d6338e59a92a715e5248e08b8b5716422d1c58580a52b0e2b6416983b11246338c2e690f71579338e5bd88c700fe3e1466dd5c11721248e4aa811715b2561c5a380a516422c2c1d897952f3a2af208bc0a5022e248c1b082e32a62173476688db29363642491c07f022e273466d8ee51f82248c5818af7161a5a6c583492380fe045c4e68cdb2892029403f8117139a336c671892306ee406c7a7c6231929338e7e296b092473b944914cdb814a255463fca5919d654c40218c7783ce0ddc93c823d04720b0410549cd814a24fca9881831f09045e03f80a52b0e045c99a8fc126f6173467189cd154e2bec57b8ac306ae0f0c63f86ef016a184463b8cdb060d31fe5838f4f16092736ac393351dca02949bd85cd19c6045c4e68b19163a2c8c827836b2776236c46b86230d7a2c3c25f87611c1231fc58d86d9211d2736ac393351dca029403f937b0b9a338c08b94e1139a566c56849cd8dde427c2e6836b2776236c46b88b30d7a0bb46148a2919f22732ad1cb4919f22afa2e6c6270b99538677295871247248cb37537b822e4cd47728fc12b0e01fc971937b29c22c0ca6c8af7161a2b0c56e84052be9538677294e11646413c77554e19dca0294ad194e116a65a045ac55a3ab461bbc9718b3f15a22bacbcb8351156a426431383810196381418581cd01561ca408e81a922bd538677294e12b372b54b408adaa9c3029477292e329c216d43778cf92a5f3f04acd84012a5e5a8655295f591561ccc91f559b957e54be3138ec2a9c32d24b408b42a6f74b8c99a8ee51f82561c9bd8b0329b23b1c582537b822e4cd49bd944995be2c8c8278bc4a6f7045c99a8ee52b0e4dec4918b7ca6f74decba791ab2cdd4dee5c58aef26f649fc5bf5335822e01fc052893f11ae0dac7c2531f8da65b443244f85814a24fc46a8623236224ac156975b08761bbcbaf87270e5253547c24117ab0e01fc4aa928b022d338e59c8afd16262b2cbcb8aae822f029408b8a591dca2554971931f19c62c0c59f8b1915a2568c87b979d15694c7e9718b3915fa2c4c56595a321ee5e7455752ed86a6460295cd66d06aa2a8a671d2e312aa235c46a834f0c4e43446718af716222aa456295a32301338e9718fc119c62c345618add12f22a9a671d5a319c64ae456090f715494ae62da9167222b3b1c55b4ce395922b8c55680d3213129664aa9114822f255405291b119c62fe472e965d1072188c3138117087253b499a945114b249048a5800b145243ac87b41178876063408b88ad0b961724a148072a0371bbc80d52a7a2ae2af28b9d067180d434e37787df0e4e1ca4a6a81e903c24d82868c6ef0fbe42e6393872929aa07940ed936081b312fc2da88c711560c3c6f085f10dca1b9c058817d01b133e68318cf91bbd419e0e68e04a037079c93b911f180e22c43f590d09faf593c7c2d2090f69336e0e6906693e30e0485c4183927a3af208bc6470c9a157c2a181832ef101fe03f811708b2170c98184b50c322dc45bd80a5183e2e447308b88822f01fc5b88b4716f652cc0528b570b6a045c4ac89f1112a2cd43af8a7d2eb927c64ac88c716e21b6c95c8c612c0a54b4a77411780fe2d1c5ab8b7b118e52cc05289f1172257045ab8b7116f6255408b8b3514fb183c46392ec822f255431188df022e29f24f8c07f16f62dc4052893f1256202c46a8623072345dc59a407f814a01fc633807f08b23f5c2e193030c3218144f8839116d22c5c5b9978d254d11662e186190c0a116498149f19606576c22cc93f25ad0e467eb94b32f3601fc2e186190c0a032c7eb94b3014a0e4449f979329f211644df87cd2da911665c58b1d15de116455c909919b62b5222cc35513850e4603f86192edd01fe7eb94b3014a0e444ac807f16d222541888b4d165612fc5b68761118e512470496a116d501fe1c889591fae029403f8b032bb62bf4495889510163e1203fc07f167e0e444f88b2d093e029422c8f7592b2189c80d4459969e2cfc4ac80a5156a418c6308ad080ff0e444ac80a506220e444ac8fd7296602947ba92d521a6237c1bf95f5289246c4495842908b2161403f50d3a5aa52c436d88e712b2029431395f5137e5bd4495880b18c24b8cb7b9173148234c27bac39113e3))) (q (q (ReplayFast.packedGroup 6 0x1e1cb8c574b85a636a2b8cc70105ee4bac0218efe94b32d2459c89592e3255343c0831114b15c6659c9719167a41f43bc8a599eea2962b8cd2eb2e325cf63c38f74ae331c0402187871dff0df477f800888170bdcac38ee52aea102c5ac90af16255bae59190f7157d102e2da82d31dca5e642054d0792aa1e142d78d06ad130a84445560f962e43dc559412b858204aaabacb11215e2d229c6cc7b160d4b06ae2905f1d2948ae51a8b2aa1b710a49604df38c9637cc9154d7386fe18a46b94d218016003c6904fa58016003c00689d29df72c4c87b8aae9ceb0d5c5524d2387023c12690c00d1451344e4068b40979f0ec487b450d8dde1f7ca7d44e395c229f4574440b964242bc5c8411792921de408b88d4861f252417ac7872f39093e009801505e904ae3c3888281b301fc05294cf16f2138c095830f170e2c2431686db16de1b8c86d8b8d17021b6444f8b55168a102c5c7898715e2143412788bf077239d407d8a13130e2bc41b1881105a6295c5e78b330ec2183c25f80d90e7607340f6872f0472124401d84f2979f30a40d683630c4a01043678f7d1a26168c071965125a25864176934c8a1b0d8c58496a91ace5c643278c29296e191c89891af10a25524b07813522bd102e58483b9168a22fc205430f8db61b8c5c08b6f0fbe256c584862d21b62e341dc82d3168a0c3cb7590d0861f22fc55d80b506160c3c1a781cd05961cbc11e888b0a1a010a095c4e300fe04ac5b78d23179d347e16281e52549102e4a38b0911ce23e43dc8f9328da24ba189c8bf016a418c77d830e8257138c03f8b09014a04ac4a98d211a3d04ae38082d316aa2d142da88bf16f2295ca678a9714262e3447383b906262e1c7f98b930f9a596cb79870b11fa5d9432e85d115e225cc5df8c350816035419a81f129ce04ac5d14313968a22fc5aa85b512b629f459996eb0b5e2aec1c680b520c6374c185830f0942193c32e834f039a1c1c18982cb0da6033411e819900760402271c07f16f2029417b84e30cca3e9436d86e316de2e04832908718523b3cbb881db2ae93e96271866500fe2c7c58482d316aa2d142da88bf16f2533cb448b6f1f4a2e1c9c68b810fce484cb408b8ea71b4e34584568989c6199403f8b09163e0ec41698b55168a2de4a6780a52e962e1cb448b812e7a2e3c2a589391016210c42091752a922cccba690f715755d3631281a30da15cf6b9e8b86ad132e1c3328b0916f21e3c3dd97752d1210045c7574b8cca0ec4169894f14fa2ccc2d790f70d9a189455d44e380fe2de45e786db0dce1b945848b8d11ce2c7c5a288bf09c62e1c8628071171a239cba5865b1c1d5d2e1d882d314ae2a5c509974489c701fc5bc8bcf0dc62e0436d8b6f0dce1b945c68b09163e0ec41698b45117e295c54b8a1309c631cc32d865d2e8915d62be857510c12e7e32e85da89c71f7c03f8b09014a2d14a108abb173e099ca0984e321a23e1e31285af1f0d5d1645f897112ea257c4ce80b103aa0c3a5e7c07f168a22fca678b09171a239c5e74cd98b563362b79c7d103a2304a04ac8bb0129036630780d8a4db431493656b5a7f25bca766c5c31d99098e2e28262ab370bccb5a543b886e50ea9a7c8552b353506177934e9943253c6508ed3276929164a98a451a823132b86c83b127e24ac34486f50d2624b40ca8cbf0eb2448c15287b729f615849a95495918e0cbc06b80d529290256465809481b322fc06c51758ec645d285dc60f21752efe45e8bbea4db239c9364a7d917629f277fc95b1dfd5c06465978a98c7244c631532182864c82b7ac8c318f5570646095c0ade70dd4ba656c180ba5b02b22d5872c891d0e7ee87429923230c648426389ae098aad0c2e32b415ad645796b484df238c1375625883a5892aa9c2e52aa5549e0c59526940b003c502543b908e50ea9cec25d27394fd60b593f4a70301849c0513b917a44ea4bcc8cb12f144fe172913e9e53230479450f7917e43da985c6b926155b46345975ea5fb0ab497e569b91865c32b3cc8b52e012ea6aa18ba8acb722d4b79406d917201b2a54c06129514d760ca935cac171724b3c550385e2540aa15c015285557d645b92f6a64b256c99252a9918a4aa290ac8c324293c564588f149d8b210c7625441858a5102acdc7312e9d558645695609e671fe479953af85a64ebaac8d59115210e761ce8c28a9cf239ca7354c185ce53029d8c9472761369e37c8da6a8ff0d8ca3f502b8c3640aaa29c68f28a54d36379934c938723144e150db92a6436a82bc20920ad3f9637e8fe48e330e0c38c52b9888e4ae222cc68508b155fe37997808a971a246d7447b8a9611eaaa3c35b2a8d17e62c685f8a9071a3ca41535180fa4d42727c9531c9d53f61cc965a9f7f244ca7e45ff8bfe3efa917c47f245d49961429264862730d454b8a57142607340e781d112e625c4165895f254a130455d87390e6a17c40688312a54b0dec9524451810a021c22850658fce4192a70c81317453ca62038825123d207640e81f11d812f3e1699782973f1f7c5cf407f814a01fc5e78f2920be252c332915b1b4624247678bbb02be059446a86490da6188ca4dc53d0b6142e637787e721713ca603f894b1e51512645685c9180d4f5e4818f6b22a54f1eb058aeaa7772d645868abf16464dee8b38af4a5d3187430293c70c05) (ReplayFast.packedGroup 6 0x52cc8878ee51e7a36a27e7c60f16613f16b1a8af291bb4284a59910f1dca417446e4df3aa9a2d223d4c07f0d161a1c3d4833786e6256487d82e3283e0d1435983372cf51ea61b987a8995728d457048dd96e62bd436d8ba08f531e1cb9c450980fe1a24772867315b623b43d4850920e6245a284c0892b8a561c5648acb15a201fc3448ee520fa1424971967d15a51ea603f868915b623b45658ad1011219cc56796270f522b5483989bf22ea2b64563905f0c4643eca9547a995922b2c568973d25d655bc6f08ac6811301fc3448ee50ce602245818ac315ee2c343d48c7f1f7e4e3403f86890f5225543bc88cf2a62434c95347a980fe1a245868afb16062bf43398b0111ba1ea4332894b12122c1c486881122a645dc2b585671cc22be425a92ba91bb2c0c57e8b0b2bb62804467c7851be5022603f86891dca19cc04488cf18fe443c46e8b1919562df263fc94b2339237646e807f0d123b943398c7f2cfd3b363c0911e98ff25543bc8c7e9be72554311837711bd237603f868911ba1b643718b851d9a0d846f94ecd86ee1e048088fc5298e010a46ec07f0d125ac45a48b591dca19cc46e83611b5654826f9c7812d6617347664dab8c46295246ed10f1b562bd2467c08900fe1a2433988dd16322df47e78b7b1be6233c5754fcf967e2da445d807f0d161a1c8f88dcf0f721f343e18b7716ea2554417812a91bb022403f86891dca19cc85287a90cca252c9aa953711ba57c47e78df392961994486915317e64d5403f868b06c2015c7668df29f9f1c6449048dd929654847e788dd2775429603f8689214a443e47388ed1721429603f86891dca19cc852967f221d4506b198b16a21f01fc3448b9116e62e2c7a7973aa14b01fc3448ee50ce625549458719123625549dd878719d5022603f86891dca01fc3448adb0ce602221c2c92f070a24aa80ec1e70f061cac80d9277094a4502808c1e720363cde11e8239053a082a780c6ef21492986a698aec94b3356459643a186ee3cda09fcab317b62ba206cc2ef01e500a606c8673022e2d14a678b7916121a2c34386892a922e3c01488ed074204fc36d86e316de2e042878c7b170d143e4ad82c30fbe20bc441413f8d122e3c476813e8743045c06c86891612533c3398b8f215e2c7a0e3c369289d045e06c86730d161a1c3448ee5038e227c08b8b03161a4d7c36d86e316022c141d0938d0a131de428443a196022c1458683a12719102e332894b0a1d0e861d08a60822f224436c889f0d121a1c3458673022e4b042058b7b07723bec52c8b7711f23d443dc87cd16ea5aac5b494d517a529668f88b4f167e2564339973d05862ad475b8aeb06ce41f42118e95261611ca205d2c105ee1b6c3718a5908163bec7808f771e7b1b6c44f901d16993c06b9e8f0120fa1de48688e849e0348ac5a64efb92b23a863118cf986fa3c02205c2f72582296436d895916b22dcc8738cf8822f1a2477286870ce60bdc20586651296368c48483af050a3b3c1f78165022e3a84b3f8b7c9d43252c44f86db0dc63a8479e90110b621b5c3138efb221e1f9cb7a8b7ea21f1b6c44f901dadea2db208bc11709363a52808cea11296188c808901d2f1a355c58b4f3da9be1f9c59e4ea196e61f9c5c2440b913e1a24772867308162df4b3a891a881719cc3448ee5113e1b6c371840b14c259fcaba8b5919f328d459b4a6194c233e43bc90d12ba6246a67cd5fb123529865b98b850ef24342205c6db0ce61a247729575114e229444886d90d0e1a2c205967f1dca2d645918b9116e61dfcad18cf91e8654ba205c6230dc61b6c44886d912aa1e1446f840b14c23a843dc87df1706373c58d4ea18c4625543c288df0b5e222c110872894c30d3c36d88a716e22c5ca108a610f571ccc672440ba84a2dcc5c283a18fbe341a0e3c0d90d12071c59f8b4f0b6a3b9445f8b03234a2df20e3c0d90d123b94343868b0ce6102c57e8b0d26be1eac4ac81c70cca571482f95df1e7a2c041d08c4d22ee159c8878af8838f2bec45f935f29b22bf417b8fbf1d422be425f860f27aa0b3c97183670846071a750cfbf25d64e323d5cb0d15f60bdc3d5866512962424486828507de059450087b912962c3431190110dae2c1c2ca8811122e54dc3f38b010eba21723d5c7ab140328d457c47ab9f7e4e3457b8b0b23de341a205c0d90d123b94343867305a6102c332894b1212243450095c520be34946268ea12a6e159c3d5910f1b522c9c5a98b4d250a2d42887c623221d1eaea9b8ee516921eac8a486232ad5452687d8d6b124128064a586651212243414283af05a63b9417b8ecf07de059450091492b9a16c436b86271df65c6447696ea9df70b4c77d5719917e5d2aae6c94b17ad45265888b49168623b420088111241283e3b08baa9403252c332890905a63b9408b87e11d4254dc5078da916b22c4c5009702a023188c8a44a0f96222d243d5970288170b4c06c86891dca19cc17b9587081629645078b57172216d4ae64a0f91ce0bdc34586870d1219cc2058a592b0e3b94b8c8a0f20225d2c3c08b4cae973b94ba5501191ce25647728f7506fa237c359862300865d2ca0382bf08e632fc11d4a0f91ce359c0368ddf2266196c3e68a53141e2a4c8088b8aae33239c17b840b14b2561c1698ee52e7a5c646d48b59169a41f471c8ae4ae33)) (q (ReplayFast.packedGroup 6 0x17aca2b86f111660b943c081e50e521ee4b658b4917162e143a48b90ad97561ca578ee52be257ccb5b95ff2d961b8c47b8b57141e2cd2ac9c06f0a162a44ac988ad2eba0fec9e197870886076ca82578795220fec9e185c909be22c445688492a325e1c09d86432bda1684255953500c55e1e54891d30c9253542bf852f2f0e017412881df075642dc27e967eaf0f018c40287270e5a45c40dd816507554f0e2e493c313aa49fc4ee575dab26172426f88b1152201bc424850b23a6515cbae813b0c865e1c1d2825104ae018c00685a12bd95e1e2e488ad2f0e0fe4972967f00c242dabc3c8b1115a4e32baec64922860eb4a6a825703760034933852f10095826458960929a25c7e1b69130ab2701bc70895931522515c37896d32a6b1e046b1545793aa274c00b89c7145a277425f8bd38ec232ea2f5ce1105d6363c3788d1728ad01be377806f0cce570c8af971f2bca0954ad68e110a7a18ec29f85eb2e1e01d4428406f8dde2a44614806f17a604ec321915f1d952f4e03788b1277630a42558a910dde142c8e986490a7a16c41d18bd323ae110ca7d95252df6457c0b286cf0c4e54d2865c17508992f4e37783ad0f4e2f4a1d1c8b1074654641b5964a874756a401a94d080df30a454886ef296e191c9e48e1118f20e8c3f5806e9ac71cac14187268a17474c0a08ee50a1652cc5fa8d631f7652bc19f95f12a3638c41d7864f0c8e22c47cc83a6867f2df419f92d516e5358e285807b00f221448e991492892432cbae97870cc6199cae1909304aa5a8c6b1932124f60322baed14902822a44a78864726ba3cf4458939d0755432e8e994492292142c5fa807b00f2214431390cb0c9e5e1cae1909304aa5a8c6b18e27875e389a865c18700f653c486586ce97eb2dec5b892d517e9389ea598e26a61f2bd47e28aea9c4f23ec47093651c4e2dca5fad75d16f5142e8e9930f1dca5efc5fa97c3295e5f141fd95f30a155f160a0970f01ea065c35f96230c8e44dca6a85331162158403983ad0376499abe1d1d3261e5efc03d807910a205048a4953500e6172cbe0c2f318f154d628586ef05e20974849933f0f620eac2d995870f720ebc79c8ce396ae338c5bd5449a2920504b8795a900e5452603c807b22912fd68e9930f2f7e2fd40a0807b0f022354b5286c50cc6570c71981e501ea51240cb864d2a6a150c378872aad4b0504b118647226e5354456908e97eb01ec03c885102824eecb52819f030e457c5fa8062af7f189cbdec3811e8d5a9603d807910a2050437793bb0b621b3c33395c322be0954ad685eaa61f0504175842f19060eb48a1970f074e038cae196d32d4a01cc79e81c1226e29c402f83f8a3a7252c3328da323a63cb41ef93a10ace2fcc36986cd2c46189c0d74a8f95a22b6c56c930f159d282e02f805d101125fe5058a4f151e25fa501ca03148e2a1c4bf57bb8ada2012bdcc039006a182abdbc61d0b86180c30284cd0992424c2e196bd2ca25c4c20e93209bf32b6457982d115b22bcc55e83531bf159d6073836d2cea4092bdac4412cf55ece16097b183fa08eabd1cb7b16e21b6cbd157af8f0e4062708c6f31c215beeb7d83aaaf5b181430180e10992345c7088fdaab0712342449582ae0b2524b8257ab8f862b4abd4c0ef25a13c6e7ed80f11e35560e2e195830c995e9e16884052f4b0d448c7509385e2424abd1c75f18295e064a4928aae77170c30186052e761334bc057a18b86180c30289a52e715e7e168929a99cf0de46735671865e270cb38579b8f164062bcccb11155a0d5457157978f020ddc8085795984a32fc63a578ba07a4ff278cc36b1e315e0e1b58f04af03449c970c64d25c2191a78fc36b1e3d5de628e8483256950463dc890328215dc66dd8b6aa59b0bac21692ccaedf243c2b793a09ae30d446b8575f95d22bb43dd8aeeaeb70794397574f82d20322aa6d54d2d6e553494a96caae972bb494a8aeaae77170c3018605090a5ce6893864cae3710b42178a04ae33170c30189a50c89325e30e8c96adc753e447a8a6cad2f0a8411d567f850a0fe2681c0e71a0559f62b584b29a7f34fc8e95675997e0d22b25c035006e0d22b1ac4051f05577e58c8ad125362ad270cc6ef1c32575432555d38db61d7c9f24f0b92ae3c2a9ddd5d32775575609d915ea7771bbc3f485372776550cb5555d38fd221f2ae8d0bd127a59749539406ab47079ca4c4da19156175c16e82db1b4155d621884f4aa9b57c448f552f817a03740544df39be62cfaa95c7f31de5534e02f805d1009513e02e81e918114eee37787e90a6e593cb558e192ba2453c32681431d954e363c0837724ed4cfe37782e503c20974b4b87eb0fd24cfa985c72d05721ca2939c40724fd3a3681e800f25a249349398e8ca5d7450c13052c185d60d1295dc8c709825b8a780c7791e011eae16883510f564292953c69f086a24ba915c0eb274147d61758db4a3df0b4420283512929474e48491f51215469621a91a49d8b3b14179814323a546960a095a900f21a7c8a495d4a33b18a4761c78b1d85452629f84ac9d8b210c12d8ec50df614fc3db50d39236245c1fd880b1fd942964708df493b71bec4ed4f3d8a7e097403948dd8c461dfc46f47a980fe1a2c34383370d1219cc3d488dd2c962df246ed0a111ba3cf482fd71b16993cf67e282d91be6) (ReplayFast.packedGroup 6 0x3b5e3068bf51d970b445518ac715a232ae0698e4497eb577c306895522b25e24b2649dba9662b945718aeb15d22a9476b97888d93050403d89550f0e5e74945970f289203d4429819711aa1afc364958b226e15844404635853e2222284c6350d161a1c284806f0ef22554bce80432f2e29b41608cd717ea199c09d89db075e5bec17988d5018a1acc0b749db80de498428486350ce625543bc979d00865e5c345868714da276c7e98f532b0e3b9476587b91f62229c4548cab15c642945644cab99560b44568929515a532ae5728cab15d53f4e5a48b5915ea3adc55f4fb1a95e561c7a98fb1162226cc5714fb19dca5d2c7d891cd15953f2e75b8aa89f6316d475b911515693d4e5908af3080a556a765c2c112aa1de444586af1419276e3ef86ef235918d6284806f0c6a276c03e84430b4e1de44aa979d1c4e199cae188011cf70b1c7c64e278da65b9c0d7864702ca3d4a4edc06f0c6a14244ed4e199522095c12696d300e935a6a038fa51a4247c492691e32481276e4ed877912aa5e74021979714da0b0466b8bf50cce04ec74b4bf585821de4400806302560794951823694db452ca039425249a49044bc813093b7255478087df29aa5c8469a84ab0b5a1b34313931e8c6b1de44aa807b00f2235431a96a510a6199c35d8801110118d678091492892535469a94f08a1301bc19bc9552f0501be037811700fe0224343868b067e0cdc28487a9214218c65808b03161a2c1c4df8b0a8a13045c044833f0c6a0e8e0219796867f1424561406f80de1a1c345833f12b20e8c35686630cca570c15d874914090aee15d9660874701bc343868b067e0e8c4ac86731e5a18c45028df3261e10745fa951f13a616d44ed9183138d276e4ac8f7506fe06b4313929d046211ca31ac7811ee918c67bb833e8747256487d841b06ce1acc23992c1053a59ea19fc06f0d0e19cc19f86350cca570c1d18df317ea547cb7182eb2e36450a1d1c33f0cca570c03786ab0cce18d431886a70ce60e8c24695208e671bbc12a915f0f690e8e175900d1972236463c914301920cec0548732867f01bc3398ee5067e0e8caa6952087470cfc1d1806f0ce63b9469f8df314da547a19fc06f0ce63b9419f95212d5a0cfc037894b121a242402b93a10ac2276a52cc2eb06d647d465f834693b70bac345868714b2192c1ca9116867f0bac1d1806f0d0e276c69f971b067e39ec37e8e832d4534fe4a58d3e990739fc55f448d9dca29b21d1c45700de1a2c3398ee52f7e12341d194af2c564174a5c43a3a7760e8c172933f2e1631e4a92844294b317242e585ff2c165464a2b473385d622cc3788e1128ad12360378457091a52bc339962c891b1bbc19f4457929648ac48643a3874631e48498e1905e614fc24643a38b92172c31f863d091a300c8eb95a8867f01bc345868705d6363c84f89db0c7e0e8a037d1d308ae52bc39994b3298a2fd4b6d806f0e6630048e98df317ea115c19f89591dca0df446b875b19064c3c74a94c5296635a452c8b689ad3274c4e395f1297e5cb2641d6a9191644c43234c0192b229d6313918c8e930df43c082c503ca3dd4021823c89bf358c393856100c5119ea6f8bab1649115e03791d30e66115c5fa86632b864e946008467083e10745028749115a1bf426f474987f63b94ab6975288cf570c6008f1d1f96137a22bd1d30e662fd40378959152230a4b5182f10e924c3c23383fb083e1074502853d0c92300c1ca880b0b0a4f0c36981ad08ae05744e3831d13a639fc5638acf22ee2b424e9d05f169d119e5488c292d46097437e82f11be62fd46b4971119be3c742b3880b075e0f3c23393c30c4e271c96989d185a24bb24e3cab5157226fc559474988360d9c27a47339eee01ba285cc2915221bbc76595d50c9113860f484fc891b561c77289d11452286451089d3002e271c5168a2513ba1d8440884bf0b6a42943998fb080df142c8e98ee500de2fd4246930f09c252bc19f871b2be51386a598bf509c222b445885c90b965a8c12e874923ae110c3db939d0c865bea3a4c5cb0b9222b4ad48fed1e3a190c40583af1d961ee479c93c28e375adcaff84051fa513865fa909309be0bcc54888b30c9e389c38d44dfad461bec29f8c290cc612cc6c1828b2ed21382246d1d300de52cc5fa850b1dca1d24a578849067e12342e485cb2d465b742e58a750c8618e426f4a7585d60eb40e08c8314ea4b0226fc5c909be172c175864902765824af685a100c60944a8e448d8e92474c037833f295e3b94b6e8d8f0e9201bc86091d3295e0bac5fa848d2d4607240e283ad069a5c7c960448da98a52cc24697508e930bac8e9806f17ea3b944ed85eb115a172cb51825d0e920fecb8d853d0f6e55b64058f8327872df45ac8b3722ee2dca8a0d14116313f4e4df8b168e93172cb5188ad2b523c7409d86431d9659fc0fc8a708bd70bac4ed90932d46050cb87864d0a7a5c6a037c50b2b26570c2f58749088601bc456952503be5412037d5930cc601bc28585eb0e92110c03e8e332b863844a2b86f111660e7c326878129aa358a3a4c06f0bd60fecac995c30cc60bac3a488ad0b92172c31c93c304a2077c1d59265216d1d262f583fb23a601bca578ee51c22363c36c86f128ae050c32685232be62e44ab68fd28bd7564cae1864f00de474cb878fcb1c22)))) (q (q (q (ReplayFast.packedGroup 6 0x50c30c97192b8643cc8e98089096a424c2f596a329f24c3cac187b7101603dc08b8b7d166e4b9c5b94117a9f236ca07bcb3516f64b9c5b840898b861a1498186191c220224bd684c925d25cecbe080388113170c7088685260618643029719134a570c32681432d7a345c23e953480df01bc07b811701120cfc4ac83732142233c46e87a90c6103de07b89591d4201ba31ac9c7157903de037862301ee2554652450b830e1b5222bd1d70c6a110a095c6e30f3103de07b8f4f00dd03de03780f70a161b2c22b850b02551b261d78f3888af115c037850b01ee0fec77286cb0d9252bcaf98c828d9303dc1fd850b08ae01bc365871b1dca1bbc36494fb0fd6457cae1813b10a2191c33986ff1fa5214603c807d2a4a076cb2b46c9a7761bbc07b83fb0a16115c03786cb0e36561c221807b0d16050442886c90f721facae194c3075e3ce464146c98d1656b4ae186c88e373d4c5c846cb8c4601041c09749088601f436546c5ac662c6207bc0f70a161b14095c06f025637cc987871b16462e4456d979f157d1c6e4e9930f19c2271c38d8e7f15aa52f456846c58d8a01e403e850b00de1b2e311878b00825e741c092970d964a72362c06f0f1601bc5d4812b0a1603dc3118bb710921b1450286870b465c3c5f896a305e23b2c1d383a52dce0944ae186ce9d9752bca62962728161b3c32795eb261e3b94af88ce11b671c6c7c14ce196421014aac4bf18b46131cad295ec8d8b188c03d868b02825c3c07a819711aa1b143658649226e3a446704bb780de2ea409580f7176e2814343853d2e1e36ccb518f1d2b522fc49144db38a7a1a1c037812b01ee589c37d8c290c9e570caf287b92e5e38c4bb94ba9a33a01ba285c06f091b188c78c412b8c46252c332890d07be4e842d4818881ef04ac22b806f0efe188c78c850b00f203dc24685cb05e6050c054974f2df5123624686f10de601d2246c07900fa123403a81f703b6540a246c4a51ac6570cb698673091a3f4a536cb131f962b7a285c06f0c463c6409584570efe142c6d98a6d0d0e5c3c76b8ba91d96076ca698de10e563cc425496bb00c53b5e37886f300ed3b2e75d8ba89bc3534cb3f4ba99752129403b4db38efe188c34581412e1e03d40cb88d50d8a1b2c89b962309523386b9a85168a172edc53686870a152ede3459448825704ac0374a0185e6338222bc66508ad142e29e850b0cce1cccae1412b9e861dfc31180412f3a0e040958079253a1ae4b8780f929c504ae9fe820b03b63cc4916823c80df01bc095811700fe022419f867318621ea457e8b0314022bea095c06f12aa04ac6f082e5079e0dcc18e8bb708365cf402187871b652ede1e78bb708de06b40ae446992aa0b24ae186d308d2235a6f0c06f02563784713c9550f0e3bfcbce80429bc341f43bc8f75008636ce4aa837d2e560022672d27b072a49942b0864897fb44c41d64bf58d7623525f8c13b2cfd1b260a08a912c4644dc3238f3d115a1ec2284cb1916262c3c8bb8b1686632d5c5bd839116e104ae03789550f0e5e7402183310ce61a1c34586c9058204ac1bb88df04761abc1558888825701bc930895525161e1cbce83310ce61a1c34586c90582010c2848ee517e20fec8eb812b11121ee42ca8fd317ea2c445a38fa915912fd6a598bf52ab23ec4ab785b51d962ff458c8b0f14fa2c5a5fec5b511c23adc55a96a115452fd6572956f20bd2fc6160868b0d0e1e1c930895511aa1abc444888b2546276c11b82f117df0a0c0f546c9a80e3e9469091f12ade3782198c06f12aa1e1cbce804325161b2403c82c106620ddc11d823d291e07dc0f1970f00ea138eae196d2866301bc36482c100f225543c3979d00864a2c28492611dca0cc41fd91d7291e04ac4448dc1046e08ec2ca81cd05060d3cae18807279216cc46a8ed716fa2d2459b8b7315b6127c3af86db2a010cc603786c9058201e403e89550f0e5e74021928b0a12498446a88d7069e2fbc09d96e717e23d8cb3f83312546481411b82832b850cc644485950d7638641d282af059e07b45fe84e306622df45ac8b3716e6127c3af90ba86633b945fa8ce50662034c5544bf1858201e403e89550f0e5e740218ee50256202c41792a313b608dc16781cd27862fd45f88bfd96222d045a38b3d17fa2b225facb5116262b2c5a68bfd16ad2fc64aa84e3296637e4bbf840517e9138e57284e315d52fbe5f88db32b8649945f74db39c32579c3234bf185821e1c4aa812b11160a9c4ed86bb17e20ea24edc07900fa0a9c95183ad074a08dc09d92e48d9301bc4aa8ebd00de25543c3979d00864a2c93086c9088629b42d38e270cce570c1638f8d04f20a0cb3f82371b660e92364c06f0f0e255403d81410d92061c4ed8853242244543698881111209fcae151158b5a1aec89b49db80de1b240c383fb12aa1e1cbce928b0a12498477289db0fca3d8cae197612d821b442d9859511ae0d3c6418ed78c1a52cc76b905f95ca2b8c5758ae115d212fc24f875f09dd276e03786c9229201bc4aa87872f3a4a2c284926111aa235c1a789db058e088410a95c32ec22a44b11935d115a22c479e81ca93b70fec0a089551dca220c445880b0d76191c2d989db19072d6457a8c8315b5276e30694b312aa276c76bd5591dae2cfc59e8ac90db6429276bced71f632c4c565979f155d) (ReplayFast.packedGroup 6 0x1dcc26d8fe69e7b01fca50846980fe1dd42344f2b91f61f34a854e75a5d60eb2234c07f044e045c34588cf1dae35442348e13907e096c3db8a010a7e00e26a8c68b2c72002c746446980fe045c34582272af207142344ce585420a743a84c838d5e1ad446a4c6396e64a1459b4a2d85460a9c3a84469822e1a1477394af0ce628b4bce8468945b1a1477394af0ce61ac446d838108d3318c7e943398d4e1aac46a4227822e01fc2c685910eea1d3a08bc07f022e089c78589550eda2354311861911ae474c37a94af0df21bdc45788ad0672354426d93ef006e27745128a2d0eae230c405891907f61014af7433980f601f403b970f08860ce419d91f4844f01fc8c2807f022e1bd437c86f7115a089c6a8807500e6213c3ba938e844f01fc08b86f90dee22b403d807d00ee050cb878a910c9a110c2c585870eea1d5c19c88d70d7a236a08bc07f022e089c3b689551066169c3d48889110209fcae186d30d9a192431384692dcd089e03f8775044d2ede5d7904a844f089c03f81170e9307ec28a471b976e2d0a15cc4d92605089e03f8117044e1dd4aa1807f0f52191432686632b86050c03b84d5091e3bec3a484b2844f01fc08b9543044e474c38d87670ffe0ae45d3959b11651c6e8e9807f022e550c6ed822700f614543d486450c9a198cae181431e6a01dc79584d5091e1d3c2c2864f2b0e52bc10080f919ca1c6c5f884b303ca384a5fad56f1b852fc6311851f0436236a271c713060222aa256cb3d1ad2583a113cf3d0a7a20f4bab95432dad045e03f81170eda255411384ad002200546a3800d02824b842e188d50c460cc2256c07f022e1db41138eff1aa23a342718e7517ea12b42428bf097eb25543b682bd17ea34b25f8c07f022e1db477f82271aa239d479591d31bb652bc4aa874f119e202c0a088b305d6235477385eb0d7e03d40cb83fb1232320a113c9550eda20a481989db2d06138c2e1822693b709543f287b0822f01fc8c28116844f235431184da822f01fc3ba8f4300fe170c5f88015022e345c26d862311b6474c1bb82f103f602bc42782a11fd23a8411389da9e873d0c5f8c07f0eea2fc2795d43d26052fc608b807f1dfe345c6ed8d51287a00e473a847d090a198c33395c3095a193406380791dae358c5f88959274a4f4a5f8d1d3298a01fcae1824d0c9e3bfc6ed9587295e2fc41d282eb291a339447b871a99cb0e04b4a4bf180f253f4459487d9662203c5974637a09a2dca08bc07f0eea01fc8e981171f4209741788bf10b863b5c217841f02820eac31b880b1e56339443e927a9e5701fc76b818703220fec00a801120be3b9c7958fcb0e35417e198807e9f973e0c641463784ba0bc47d08ed702820eac0c385c3002a300c3a78751273a18dc26d81b91a4e188c7d8c4f90d9d3e86a248ca497e33d0c08bc07f0eea474c03f8eff022e5a0c7d08ed72e1e2fc474687eb0a7e003c41f8d829f4301fc77f91492d8a01ca6a8c1431aa22a427a9c05f1f413cf629e8f3c9e870bc45f6807e9e7b20f46014f398b16161c6d34e3384a20eaa6a8cd511c653bfe2e485cb1d193b5e4678cbf17f61d42765d6fb26413a86156884e9d2f203c47492869d1b00dc01c87549ceb19143238141119e121401c4ba789aa2e9a71bc94d18d937864a68f2c9b67003c00697b89ad32b3c1688ae897e35c3ca24920f001e003401c8bf09a2f1d543a782ab109d33863ba81ff0ea932967f6883f00192fc6a1c9610976f203c5a04ba98ea208140e096c7271d29663ac961103825b1a502c36b1f45233e3aa92a30e9d0cc63ba84db17fe0cc227ec6ed09b613f460347a98b16161c3a745158ea2163c3aa450989524e8227ed3410ea90e7e3248e970aba423a198c4db006e1d5203fc06f127e2f5c037868900fe24fc495880b236210d42198459073e0cc4b2e95d11f4a599c8bb91f0866301bc344807f23a60e7c49f892b101646c421a917908b229d419885091082162c2c2931f0cc6199cae1851503c613f2284c43508663e94b3391f122ee501a198c6891256202c21a86cb1082162c2c294c5263e1424198864f11fe4c6a270d2b91ce90e7e037868900fe46c449f8459073e1ea4b2e87790d96189c72e439f80de1a2403f91b1086a10c42199179127e24ac22c88511ad2162c2c2931f073e198c33395c30b961382428c37918211ea6037868900fe474c8d8843522f224fc49584590d8a189c36588410b16161498f95c3073e22c42e495430c7234d40ef825124ce37841d5439f8c9a050c1cf8ed711651b2e21a843307f604c4ae58e8c8d8b24fc5064631838a4b4452c45eb92aa0bd219fc6c52a1507161b592cc822f018433193c881130e04a71406f80de1a1430c807f011225647fd90fb2f425edcb9d408980de1a1403f85c30c324c0c07b808905ca22cc2448c950d0a01fc17285c326061864b8c89a50cc6199cae1864d24f6050cb4681dd007103de30c9210811301bc342807f23a6170c30c86052606022454780f7099a132408b8849218200e417888b303920714a4892d1067e10b4bcd80f0867f0bc48f483a5075a09f4adc41178196170c84985eb2d4653e4987971301c259b41688e3681ef01bc342807f23a6561c04485c3260612d430c97190c9e045ca5794c511ee55945c8953301ed045e037868500fe170c98189a50c9a)) (q (ReplayFast.packedGroup 6 0x10c4a3049d5801e002c00689d4a37f1f4c8df53dfa96a534c88f4d2182821a247a88d5d075e193c69088b10c8d478e344892f0cca152c2c594cd072a368a89bc689125e19940c694f117e644da360c43127be162c2c786c12c353f76ad38b089c3337e45a34be98d123864a9a951f2a42533c5f494f523c63f745a28b8116aa2de45788b090b6a5962a9ac437125d5486ad78ca297d3478c5f48b8caa3f211c4954be98d12152c5f488472ee9478e70c868923c538664a189471272581c5c08b8d170e2c7c3de951d12722e344a18b871702251cb038e18a563170c344864725621af43014e199c323d4417294e4a8e31bb4a3854618b861a2461d94610c0554766e78b08aa172de437188e3059e5e1270cc6891aba3d4432783af1c3147ae0d091ea9d5710a4ba0469f8d3e3aaaa79c8392c6d4f0e9e18b52a5c31dd46d852dd890a136a0a2c00b25c24b7400581450a85537e8b28b12a98757f457d4ff18772383250ecff114391fd63fa8884a6d71bb43b2874e9e274dacab18f12a4db0dd411a50c58b8606440c692b1187536ce0058db29a7b431469e926ca2473c8c41d86f50872448a952d2a50372082aa5fc3af1c5d09d66638275125d43760f3872e9a43050421a83a69903078477f427588723482130c27504c1055e86e8c8110be21740ab808ea8a310e4a7694512aa149661719258a88b2e5c10094bd288a3012a5ec20128c549660719258a3ef00c401691f7147d39961fe8e648e931be43a45159970e456459954b99666127c5b754af802652ba9a1c6ed268552be264936ca9433024a47c1e500c52fa641c8be887675c2404789730766112a802c3b312e523c64789004a75b1bb49d6545f8ece1bb446754579d122c5a4c7c02d131d512637a87751e7950e62368473274a4f2c142816507ed4f265ed8abaa787232c57753bb95f24a1458053b9875e3812849c777212543d648690f51211458659c8b43164a458459f4fc396123f0c58f539d83f20d32958d2b10c994dfe1b480412f654d760209296a67f49949bf532196e233345bd531f8f064ee2983c2e906394bb60f28234a563161c24292e0a4cf5d9c9584f9f86f63e7a0a2c05f0a6601cc0a251dd83c2499a70cce1923b945e637688b28f3b45e4581479b8f361e72975cb830dba2dc2974c6f70df201d2973cad315aa3d4456c52d38eee08d2960c429108624c2958c18d126546968d29548a50f35d461f8726a4b30d7c1a34fc395e2459c7e14f7b858a3dea915c2c703c608f28fac6f303be1ca28f4cc6f00c6243c1408728a3c710cc49751d3858e08f41418884a2ff0bc4006825729e60e928bec37524ed45e656883b916f543d677090f48f37227c3cd4e918dda1ea4748872729a6137a8acc76316dd452637b86f900e5445e590916715e544563228a910f521be4aa24e6b834239aa879cb8116de1f0c5c650c183fe518a85dc7731b9542862658516a12707fc3ab508f890a3ef283ec4db0e9d417e37b88b2a09b20c45fc4bed85da2fb2805c20127f93f9e21b89329fa71d847044fcbaeda4d7a7a1d78b25465a5a21dd563087632fc95848ff91fe53a234ec69d198d3cf641f92589d07136c4674e1384020dac6a8d2af1ddd2fc628a84cf0b462fc26a3cac315ee2b744bc8aa699b7252c66d4d3f8f5212144674a258eea08041b580af1d1a3bfc3aa8bfb090a0d2c51296de9a5b52cc805962699ef2bec57c8b01160a127c7e44ba9916e373a536cafd15f6536456e9183154d29765368b10944b235c35888da94033e9c35888d693bb20fc3db44ad895a2b3a365c37914b9115e21993aa854701fc3ba8227236201fc344893f198e116446b88d50c4e0ddc365422780fe045c11386f70df21bd41518141032a1632151c2a3022e1a1c31842a385463c2c03f811705461db464189550d0e115c4ee800b14020a6c69649dd854601fc08b82270d0a3b9cb8286f90dee19cca2f89dd144a286420286fe8547296403f877500fe089c37a86f90dee045c34286871752136c1518cbf1d421d5a151ccf7271e1d5c03a82a3140133deb3182a7140201d25d4c07f022e089c64183390d0e1bb437a86f90dee22bc31188d511b6252c5d4874700724e3c0a18e832df6150c1bb8f529753147c28b803307e63a0a113c1170d16089a2c6c07900e60bcc73a422780fe045c2c6876d044e255c5d44ca59a8e00325d4c469175200346a84ba9906a0b0c6968dc10d6e59822c6c1170d16163252cd18500fd16362c6811700fe1dd43438ed7119e32943438e131aa1163603f8775022e01fc23495791dae28b42c688b12bad163603f94a100fe045c2348ed72af228b45008ce5119e089c01c848512b2163423886b311a9163611393a50cc633dc3254227822e01fc113876d08d216346a3868b001918fe590840515e5163603f8227022e1a2c3b684691dae1634746800b145a28022c6c76d08d2003c41a8ce512aa320c44444698b1a16443a74227822e01fc113930708d200541788bed1e2218fc7a18079032a56a44278ba922fa2962234c07f08d24c1c79e85c91a7e5ae279ec469022e1a2c79e4fa197162dcc3b18b369e7b34fc03f930711665ae44a586651b464e84a7e85330c9511a6113811700fe3cf445885c90b8618fc2348f4300f206541d695a90382213c8bf4f43801a095c1d68ed7055a) (ReplayFast.packedGroup 6 0xafc11d4d87841a1d526accc3b047611ac1a1820a987701f403c82bf047632fc2354be986f601047be851f0a3a069c2b18bcba79651940314bc793a62d625dec03501f22ee60ec81f90471239e37687690e4d238e5b98b49021e51ea3c6c5850b221b52360c5b716cd1a7e1f2894d12151a764a5890b12121a2633691528a972dcc5c58b670eea37645c8936709e7194c74444598c0a03946d9443b878a3e9c03f43c586ee2b6c5a4836b15ea0b441c08abf06fa2c8c6ec929b17210e7e37687670a2a4eb213ac6531ba5070e0e188b1115e14543a8883f0f464244006426f978e504a117c6372ea9043e5a48bbd16e50296a5c8b448053043c0148689127e24ac03f869d2a3e4134151970d19b646c4052869f2bba5564a28827513aa4d7c3de8ba8821f00a4927807e814b00a403f893f0d3a1a24a8f904d05465c3466d91b122da09bc117826f005246c41518689127e01fca8f916d014a043c1fd970d19b6413422c94b3298a235c46a834f0c4e373c1c2cadf15520b64a6f426f80521dd403f410f80521a2449f807f0d3a4134151970d19b61dd4117802900fe0a8c344904d127e2becb868b05160e1dd446a86232775029601491b10d1224fc03f951f054645b434e970d19b6413422c8b21014a043c117cc390dda3a441cf86230c9a198cae185c90956358a087cb0b15e62d5c5a38b8917062dc49429167257902965a3875b0ece1dcca5994c525d62dc46ac8b3480531a24137802910823c4c2a58b092c0e2e34495894717722c7a014c10f0d1209bc7398c3b16aa2d141c2892b125e2c7c421882b2a9210d421c8f93161202940148af1171a13cc56b410f92723b145848b8d2c0e251c4a1826f0d12043c9e886c10f1a2fa4052954900522b5c11796d111c508be58f83b711ce3c245c3410f9d8a2c244a38b1f04de2bc416c810f2a9210ec425822f078a032c0728d87073b0d5455d422f928624e47628b8d128e10ec34480a5021e55245848af1163e581c5a2826f16aa00a456b84f312660e748b691671f862aec6c88647045e22b445881d9063637ac0b48bca9b2324e45c689471c5a2c7a279c171170e202c6c88b6f17263c1c2794d91ada21bbc88f44f396f22e1c54b8a5714262dbc5c987cd012910ee0878ec5128e09bc3448f2322da4b7c21d85c31b2227ea21dcec51612251c58f8af104de0ff441d810f0d123c8c8b6839d0dea55245aa94a322ce2aec21d875103da07ec91f8eff1cde2b5c174952e887709bc49c8ec50d123c8c1ce8b8d1612239c4a18b87168a1ddc3b584db16de3a2490f864f03f608ba087cec516122bc416c8947163e250c137868900f2210c4998cbf053e4354052884b09e60f140658d87069e0d5421d8abb0082043ca6b44f396f22bc45848b1f168a2d54014916715ae2aec7e1926d0876079c01d8041172652e459984bf0c1e13ca86ac9391d8a2c244a38b1f171a09bcb0388430d1224cc37a933729f53b161378ec523493eb63f28fad1105431613f828508e13f9e0f4872898771a242e18ca32a4236cc0c8818d13f630ec326861713493e4e332854b2db253c25dccdcf18e61ee43278f93115a2ee2793c5a31e4d3c4e29e88410d12300caa196830c9a5c8c86a4d21801e565a5f4c6890f1a1b042e183c501de36ca471c6ef2d6617242e597590e511e364218fe68d833c8c21b9122878b1a244fd8c3b0c2e1af461484dc85bb1dac88f426f84de348416e965d170d0b76690826f0d3a01ec344885505ba170c651892b0f1a57642c5858f29ea554216ecb811a4209bc42a86c1171a1ef4b03868905ba5d94a7a951d163d0b765788b4516aa16d4690826f0d3a533c5c088550d822e34471960716f21b8c16e8ba116110b76137868905ba470458f42dd968a2e04690826f10aa1b045c696070d3a533c5aa8b79222a0b4456b82db05ba348413788550d82581c5c08b45171a1a74a8594cf16aa238c5bc807b152e295c50983c48d831a7434491e32ee909be6908b811286251c49c8b87163e581c5c687bd04de2fa4360951c97d309bc9588b8112862e1c4a38d2100f61a24789814328c2533425a84cd16f2212c7e98b3284df43145788939171a2e044a18b870f7a581c4a38b1f1a4201ec5f4826f1aba373c56b864f16120d74ac895752a8943165098a97168a2e046908943170e251c58f89392c0e2e345aa90c516f2533c88a82d115ae0b6458482db05ba0b3c471807b14ae0f165f48d5d1ea246fc038864f075e0f14ac889712a8a257c0ec84c11c121d6c5c9938327bd445637185b5237143165c08939171a250c5c387bd2c0e251c58f8d210d12211449990c508625472862cd21218a1d2469089470d122114499956312722e34b038943170e2e04aa196e1222943163ad8b45170224e45c68943170e1ef4b03876b0eee2dbca5c8fc89a432fa434495491a4244dc8628ca2a26f2fa4aa48d21254e2c2434f8af105b244dca9694a3168a2d542da960717024fa47638b78a7d32fa4aa48d21254e2c2489b952d171a581c5c08689125646cc4188b1f27d22e1a690cb8112722e344a18b870f7a581c4a38b1f1a425472abcc2d321ed34865c08939171a250c5c3960717d23484aa4556d954e274456155598d125d9434f914aaaa330ec30d9738aa9b1f243e58974a9eb10c449746c18d121b02a66c4d92256))) (q (q (ReplayFast.packedGroup 6 0x4dba99ec7eb2679327630b8c9c947b158c2b486d293b328f44ec8232aa170b8c93b54ff81ca03846528034a9e318040c988cea9bf11a446781930c0d535e05985da9c670b8c1738d4f287a38caa17d3671d114d363ba82e3198250bc7094d41972e135c100876b0dda1454a5e8d411d1a0bb4771934d2f51533694b807b1fde52d636686d5295f059c0d754658b1e147aa30c36b1e8d5146932816d0df61cb42b4847f00c609dc3da54138cee5bd2814c20f20514fa65528adf15822b8c3089421016a351c4f282a315cd4f7e8dc89189e63070417284431e620eb41ec8146a7a31bd46ed5005876a40129ddc2a316cd4e3e9c992d0a0fb423c8a487a920f9452637c914925d201dc9c7538b915a172477f8207202d4db645685c90b963a340fd9016a57b2d3445d8b38a0bb417495bc0291df94ac624f9476a54f2af4a838b56a54b0eac1d2818d23ad49b61fd83a50e31416e5718b391692028491b8b3a9dfb3bf46828b388e33416c38c961e9fd73fac5794fd59faa2e42931cb5b16ca1f0c5af4fb79f6e2d2a927c9e50bba488659a849f16e1478e32988fca3732b9c2028b14a36325548d84efd9a0a3bf28d8c76d1b6146965908653162145b638c8c9aa26f4dac419945e866723142028332a25b23146c4512392aa30ba88ac6910c32181286ac8c5123141363c38c469f272b1c6ef8af8951307f45444f0f9bbe563c8e64e338326180a6c4ceeb2c3e24625e1c4051ae129a647488eb16bd286e1788e328a97152c5c749ef8f9e29a22a5c54b09ca0bdc7878e271645152e2a584e5021e2d245b988bd153e297c50d8b8b1f4227bc5c88d890f9a1c2c38788a50dc21b7c0e88bc30bb927be5a48b73250a2e14272810f117a43645918f9313de3f0e3138f9a9e271ee470a454b9e263f0c2a58b909f872d2430a8abf0c1a3e6a789cb490c2a2afc272810f16e63c3c7898b2316fa1db47ba454b969218345b98b8b14822df43ba843b0a953e6e4a5918c9f272dcc5a48b8f075e0f0c1d88b91161a3c3c5c59285170a252c7628f15921a1fbc7694f0f9e1e13940878b4916e622f422385eb13df2afcb7580b50c2a27ba789cb49117a1cc403f8b670b6e17ac55f80b50c2a1772787c3c307622e449308b0c9e13080461644c5897212f45d2447988f21312783c8b10b8a4d0418d4ec5929639be485890907ba3b4a716c77511ad36461d78e289ab31bd45dec7751c25271645d8c988b3f13ec25545838f52150a28ec23b04720b140f545038dda32245cb842517f5131e0318c6f1de5128e4ad847488ab22bc458848e855302f491040dd8c4a03720b9c37b00824a9411d40dd81ba3c3a07cc9bf16c1037631284c701c2039c0728d9101f22ef401a84c90b8a4db431280dd098e364407c80e1177a00d426483e501ca039c020817325a20afc4a9972482e701f42c1820b0a325104251806281f3140c28e84c701ca038406e80f90f1605cc3128d91028e039c1bd804108aa27146ac82bf055208cca2081d900c600d425185350992167c2474d59a5a2111426683cf05ca0eac12a825d00c600d42518f9a938b039407380e106f6171401a81d9138a44b4222445588524b4426686a11b664b1478a85c508aa4edc01a451d8a06189407c80dd098e1e0c07280e10f120dec02087ff1ab200d428e81d92a2a543c1f989c525a238b435093329c5b21249314db38d42180a6acc6251b22131c07380dd01f21e2c0b987830082005426485c50b3e356428c84a32796018c0f194412bd2082a6c8c37b0182069c7be4d59aa2a123c2ad857f0a89167e26385c5099203940738625008222bc24194af0a32160c65f94410b524f3a281c4c701ca0384312837b0082140c28e84c90a3216a42cf4bc9970e2de45e48b808b3f18941bd859f1efa069c5e5459f86f603040848db28a3b5a2c01a81d9138a4b4426685190b3e4f2c18d4503898e039407380e101ba18941bd80410a0604240d3851d25a22f2c251803503b2271228ec07d0a3a0054251820b17d35104031451dad164e2a281c4c701f21e0ca8780e50c4a0dec0208f7d018236cc251965103b22714968868d17d1131e1bd850301c614740608109098e168c2d492d1084636ca263c04106f6189407c850301be14740608109098e1e2c3c4878301ba3fcc99984270d265ad2263c3e5177a53fcb2881e3044a018c23584a3283e131c7cd451d8c4a0dec28e45038c4a0dec0208503035a4a720b9c02902e5140e07c878b0f061e2406e862506f601040c881a103263df40608db300c235642818d911da64ccc7f94d9183261b3a6acc1911b663564b2884a30b5214626acc1911b66064c3c1801517d134162db85b516952fa62d485191a5e1b3a5dec1d905ce0f94a5a40f981ba18941bd804101f201ec07280e3266a2ef400a92b6977b03e4312837b03423df402080dd018201ec072929701c63cdc0f185a900c503e6312837b01f214760d68f7c81f30374312837b008202f40608109177a59445f4851d098e132496880f9057e5ec25dec01503b2406c682800d177a133495a4be9aca2128c9e58063058a356206ec62506f601043bb94751b22037496884cf17d2147c28e80bd2ca2161425297791912331407c40dd8eee0dec02094750c4a03740c881a100e63df426580c10a3e14742b18db3a7965d0c0314d9183fe) (ReplayFast.packedGroup 6 0x4d4c9ad87b6a15b1a8c35081309a9f5184bc18781172e52f43768e13101622c417782ed215a50f423e84851626358c4618d4f1ef22c526a7d5c32abd247e3c08f47069e518456f82cf1162372c6ec8d4f16462c84470930d1626247c38c918e923f37645908dcb164622bc17982f1044e247c58a847d16221c9c3dc95f4a61b3d1c3c08dcb16465184bde8aa9069e2b7c069930d118a0b3cb384d4f9e8e1e046e58b2315be2314bde8aa9069e0b3c6a78b1301a659c4986cb231552089c58a92370c222c426a7c8b12606181c3488d4ea5a300b40178a9914550a6648b82991235323e1bd8c8ea58726144b1812f04914aa68d9893f21b6495e09886932585493605a89e4a4831a440785223a4364f043479521148a558c74fce9f26ed486e7378c6f0cde0f7c48651f195ea2b947738f78a2ff0dcc4ac88dea2e7111c17b861927d22b92712c7290e4e083c2b48e24a29b1bbc3f389090e4e452e2b48ceea26f0dac57650eb9296003c7519037075e436487551258c323762875d0f713a22b7a81ec439026140de486866f206d3f6e33b8a349f97583c59e4fa589363b4c3f0890b04ee19944158beb24261ec43d9866d0df61502689cd13168504fe09f8b4c9e2b558c4968591125d28a64a58a28995701f42214c77893e2aaa542c8c1123a2a1448d40a196762b8c050923698a732145584c1b8b8a1812542c8eb10222d82514ca2905462a12514c3db121624342b682e5002228a481b8063227e02649c04a8587b6242c486856d05ca488c13c8063145305ac90d491f80ee01d4039800a923b247c44b891c94330b941ed890b121a30dc63787fd02c256d40f0955293ab405c2438754937b2acc6c08aac8ea72c9c5558b2523062b82365c94121b64b1492b800a8d1304c4178868922fd1a6634795208d1300a412b843307be051c1d6451d8cb61f2471843ff9272484c344890a80731dac01c400f801e39ba0a2c273046d04c60059548811316bc3c4851e80731bb43aa403385961e2477c40178ee21d4a007cbcd1e29002e006800b001e00e409880331432252c970801718365092019c8f5007204c400b851d028a003c006800b00660ddcbc587810eea5a8a01cc039249a0bdc006800b001e00cc968808924820e0431394e28113005ca12851d229610143658e7f280d00e600b851d0d31005e3659407001e00340058029150a02243138623145249047d283ff04ea286400b91f10eea00e200bc00d001e002c5148fa50d96501c0a28017118e1d8425f8e0913aa26ecb7889bc93771e043f38ec521710ffe04486231f4a189c92086cb280e00a454285bd127e04c4365940725a25e5492692e118a5022649f8089026203de1bb88d88113003c006800b00664b4417b80f70112490207bc6cb280e00a454285bd01ee236446a836b0f161dd492694b11f4a32ac8f84181825a066c1ff867901a2060228ecc9f0a3a26eca128775183526ee28e88d30d96501c006800f001628a42da86231f4a189c92092d1207a26ec926877518a7455c8f8451d92b2147260dc6cb280e0034007800b028a005c8f8807f150a288647594128a3b003c006800b006640f46308f7306fa147201cc00d0016003c0a28017007240f490f945f0eaa27544de86d924d11b2e30c86ca9377109c1a546cb801a003c005803925a2182434786cb193e452a365c00f001600347ed85c3150a50944758145002e449401c92d10c1219cc3658a2126265342365c00d0016003c0a28017284a449401c92d10c1219cc9544145828a26ec7d241458f0e25540a28a85001e00340058c53137a28a424f88bb0b6e03dc75e813111ae0e048649240828b0034007800b18361b2c9268039207a00a403f8227284a1d5c81987551f9654dc462880b115a313c0a24c53801a003c00584e50d9600e401991370ef2314c63b813098a70034007800b007244dc03f8a851452314c327865314322524690c7f11211314e006800f001628a401c913700fe2a142db86cb249a1de460d914b01ee314c50c89490fe222fc2eb84910e5e07349dc890a98a70034007800b145222fc01c913700fe2a142db86cb249a47c446487791836452c1e18c530db245ca629cc1b22960f0c45f86cb249a0b44852942521ee39743139240983740f4007800d001600cc3c38c5293770034007800b007200cc4dd46cb9e160034007800b14521b2c34cc36b0d312a2e3bc91229377188c69046cba5a240f4612813122961b2c920800f001a002c49e8a8b21d62f3c4dd46cb86da304434cc00f001a002cb2582eb2f690c5645c8351062903deaa4860d001a003c005803325a228a407b94070c1e18447d292411836048434c81ad2f2a1b2c8a5924d00fe214454289072849306e006800b001e552451480f7280e184460d49078cee241a690c7852299306e1c0924081ef552460d80f71a41306ea8a800f0c1a002c00695491fb6170c54296bd0ce6520c89288eb1836452c1b393112499306e007860d00160034aa48fdb0b862a14b5e948311d622c43398c1b1f4a185492096751366493260dc00f0c1a002c00695491fb6170c54296bd290623ac892867325a240f460d930d23e15456007860d00160034aa48fdb0b862a1445896bd25a240f446c8349249a2564a41914b118a44944758cecaa1f25545064d9b8fe2366a9b7c05d04aa)) (q (ReplayFast.packedGroup 6 0x24fc4a58b2126ce2e44ab28bc7157a2dec4088917123219cc1fd84051a023f124b0c2f312c14f3e5988b35165626fc59653b79e06010a2a5c54b166d110e1d583a5031a110a9cbcee112151a8e66486a326d310d421981308d47332449793ab0d4604c29b1ca491a654cc69d2894d27a54c1e1d396cf02c2018a6f0c07f167e374c3278de129152a466148a9100e50cfe1e1833e978301fc5918b6701670f0c71440ad916e16dc30a89e50bae014c05980ad178131562e48c54a56b0974b8a524792b64d8a91cc42b085204c28d1c94326613d0e229940a83af4ff403c8f42828b075c0a29642a2fb1be41028fe90ea145a637b84d71fc3537c3014f7f8c0e53c43014dd596aa2aec3098b328e8306143674097871a1d0429d8dd5012d38ce55f880f156d37562e385c500e622b43bb8b9a9aaf3b4c36693551212343e2b38802812f14ec1c687410c1a181c301867303263754342868d0d1e025c09893ef01e2343c467953f211a1dbc405883f1d425a7c1ad8b8716de2d145c78b63163e2e043dd8d57161257d49448b8c812f14ec3bb809684371f34afa40978c1a1d041c6853b0c06181c0c98013012e38cc04f80ed05d2375433988cf256a1bd410d82111efd086e0098741071a14ec30686030c0e064c6ea92b5119e1bd404b8e33013e03b417486731af2086c7bfd3eb0b224f8c0988ea1054e0eb4b0e4e339baa1dbca7188cf256a1d5c10d821128d537563768769119f11a44674d878ed6564a687ce332ab9309e458923892031bd441d917d243d1d061c684d10a772aec5a2861516650c5e37a807d107a309a154cb912d6223da145c77524f1088e7d788f882972e245b089e5168500de1b78223017a00dc03982e7276d00de01b8223090e052c18b8bd88433064c94e414b806e135403a8485090e135c11181090296457c1b78219101620ec41f87410e9a3b9c0988239046a068408982c5188e2024bbb856721223dfc9b382a884330dbc01b82230dea08643a8831b090a135400a86f502120dbc17287b714a23f848b49247057e544a10cc037090a00540ff8dd505ca3f8201bc223017a0374084814b22be59f437a836f043220f49ad875903f600dc29d84550635086611180bd01ba04240a5915f2cfa1bd4480874f0eb21dd40ff81fb006e0864098828b08562d145c693672345240603a822301ba04240a5915f2cfa202c3d1883b107e04c437a836f12020c6c45884552b8d24060d080bd0dea0dbc0ec831700e622cc9b485c51dce361c23583fb1a1e0fec3ba89009b0f08946c34e6b883e0e924d8c83d0bf720fc0984223835a0dbc084814b17961584191915f26e25ddc06e967d0dea39ac15f8225041a088c3a887550a2a0464091880b10761e9403a81312c2617ec0c8818b075226c47739367171a24045c791a31ad539ae1b793071cd54d6e3a782130eb1468e5c38b6f2a2a3a22735c36f08d65d1c735831ca2d34d6c1528e9b883e04c2735c07307f61bd417282e31cee11549ad943d0f6e202c3a0883b26ce3b9c687cf75120324645c742a9922e2e3a0a5c05f00ba0f8c06090ef101104261b783e527ee0aa468781090fda2eec3f781a701824f3c19197472a8e0b9417480731cd624ec480816f1d3611ac9cb818d088a052c29f89dc9d370afc112822322d2062c08c4e6b88ea11bc15f82250446468c8b44d0f87ca0dbc165895119aa27dc0b397168213254c084421983fe08647358130995350f43ac8e9b197d04261b793f705520f946878ca905c60804660940f2a8e597c08492af044a11d2687c3e5153a15b4687816b21de3b82687c063058a5c92654d3f707ca0dbcad2876b1dc2343c1728ca90ada2f2c03182c508ea11b408881a12b3232fca204d0fab4a0dbc9fb83e506360894b9242a9915e1bdc37c82a91a1d56969fb95a70506079cad28802ab4f0f941b78323018232a42b68063058a08f40888474a7ef0f941b7895327ee0ba4687831b017e0a0c03195a58ada32a2acdc7510a2a213a9fbc95306de4fdc9b88ed319514fde4a993f71951557645882e72ab9565e2e585c900e53a6e0ca8e9aa2d31bd40988d3f22d1564e3769276ab233b843918802ab1f1dd44a68c60a64f254c0d2932708dd562e4078b86a83f1dc4165823480eb507ca07407380e601d203bc0d3246d01d603b80750261491e3b587710ffe0dbc3a2874104660afc923558392a632a2abac6771c7155662ad87aea2db45b458655518ca6383aaa4c7e30b5a2202aa2cabf220e2d22a97d3a5083e11c2a96c1ad0c4a3e7aa90c2010ee24442a8ec627184154565a2865316c5538e41a88330261534636986d10b5e18aaa57c67716c91c7e840871f17453e264a98c4d08dd31c6638853d0d2e170c3228161107a1bd47c48a512e7e2eecbbb4fdf899e3f7a888c6f52221520e47688f316b200a45a5545f8dba1b6c55b970d156951565818b1915d6459c55a5425971a4bcc5c75413928e4942241c483002a01842b59360827f0d8409f540786be40929f4c46929e141ae418906aa773250c3478930811318940208088a70352bc366535381820fd2989c8ed11e62c8c0148b14a2fb41843db4e8d86ea01043c181e722fa406c8088d2705d212947465311a97a35041008b9717f606441a484d728a94c36014930d0f621ebc9ad806126a54c3601487e90fd6) (q (ReplayFast.packedGroup 6 0x2d141458b41101e0cdc446888f235636ec48c8afb080a0a8c5718b3b0cee2ce430c8fc52b0e52cc3b389d69f8b449451487672c4d2a7642a8b45066e0a2c5a0888d111e2a745a4880f1f8a2ce48da876712b2318418895872b8a486c59d8d6b265146d65a283372966563cb134fc5968a3f148d096269f8b2d1419b876718cd2a765a2828b0d3e0cdc8da8b448d3f52ccb13885106e60f9454e8fc50d3d46d64a0876718c22914ac34daf819648da19bc3371689328e49f8ca30c321a3c21c88d91b5e0cec8a8cbfb0c11131eac394b30ef254c219bc3372966589c2638a5d8f0e25246d844c7851646d419b94b32c4e131c1bb8db10742236452e9150a36b0cdcb1394b32f02131c1d08cb9167e2cf45a1875d164a0a2c59f8d132b5e454630c8b38898f252ca59433780fe2cec59f84c72f06518419b8b4320b724fc30c8b491203288459c4337866e131e263958712021e049004901898e561c3c08b3f2f7e24048928b3892032ab4592915115c5131e3c083772022572c3c080430bd6339cab5828b898e46d4ac394b30dde0a2c93d95ad06ee3b349c681e70f024efc7a39265050a457c458872b180e057ca6a847d0c96240431392d29203183448086190c4e416aad6d1b52b0e572ca59428ba36a52ccac395ad0516572e31195c786ee3d1aad6d1b52966531cac3428ba36a52cc3779587008656b4ae382e32b961d9c1bb8ecd03ce0a2c79e823d0fd60b32ae5d4b32f2e561aae3d1b52b0e568ca5955ada36a52cc37795870fbe32c280fc6ef0fbe407a969c78120223d1c3958511008546d6263894b216e589c8a99036a16f1bbc3f38c37121205b4031828128a242da625c7752031131e26395ad189626ecb134c4ba5a656b2263d5ad236a01fc59d8b3f098e1bbc59e96272b8e0d84bc08f1907423c0c5a1860d126a4af45a48ef1246e07b40658c4aab8f56b43f684c70dde589c34f8a2915f60ddc781919d2bf9131ead687ed00be0184263869d2c4d56e600a848b26c1131e3bf84c6ab5b52ccac386ef2b5956d634a8130a6f310049bc55af91222eaa8dac6f5236a561ca5995ad8fd23b32ad3c6192833321459c51b58dea223444787ed28321d9c7b48727229a202c41f883b0aba15a44a68b490f6a243c58891b51ab233b45715419ac4e4b4e3f6869c85e70bcc0394ccb89b64f9c66540df84021dc477793cd03224abca0c93ef0df21d5c07680df25a64f9c02191d303d608e2969c2010ee21d5c9c9813105825ecc969850517de2212a21c3692885569600a86f9202d564e4aa928aaabb0974377872729be48bc91451ff82be56a2417c82d105e04c21e0c12721210c3645d91ff061a41e418382d7078245baaa2c94b00ad54fe4a68f72aa274fac8bc4185830e06141a652f78eee0dac31188da8ae71d74409857310b907d636d86e103e9478e6428b52995701ec6554867959a2b6c97b8ac890cb3ea458a449792c6125c4b9406f8fbe1f841fd880b105e1e94416882910ce21ac3d1882b026206340ca951300de53e443291e3087a0eac458864d26ce54fa8f1c18708ea0df45c64fbf85ca0eaa432c82b10521f843ef882f105a04c4a89806f030e0634435886710ca1e947df91e32aba10f44fb8b0d087a0d3c56d837b2a8955763f0882f0f4a20ac4168131031a1e8ca8981950f72107c1d588b105ca19349b3954795b62ebc59151e388ea10f495a83ab04160b945f782349f7f20ac41487e10fbe20bc416813100de53e44058f8a80df219c432880b0f720fec212842f2a8e3efcaae950d2a6201bc4608b191f522b42037c06f1f822c8c5868b4916ce0edc8f1555d87f6202c2178fbf2aba10bc7e0880b07f62464586555d885e0fec3dc880b10ca219c2128fbf2a8e5b542178fc110163e627dfcb912aca3efca9f5547ab1254c49cc553f92322e42a89c187032a53c69329204a9bf22b4a4cc7b10b161ed27cbc83d1f2d510645685c50b86502e3d887b70ac215029fbc3a50756110c0c6912702621a8442092c511a2181430488ad0b0e1eda9f5c5c70b8a01ca9f1c195026145d61b18c8a993301ec03e8440976b2ed49e648e391a20f12466c7750f0e1e04466837711c64d6452ec627119a309452e8ed30cde0fac3918c86984b2db45958b6924622daa52ece950bc601fc313875b145218346128a5d24261ee46c0956a94bb326452e8af515ce3f6c5754c998bc655aa52ece950bc63bf445d8c9907ca29745b08b5d269e45d252ece950bc64f8c9f58a5d1fb65a3ca838ab4a7c72df45c5934f175530962f18efd16524f4c57048e38eea01fc3138781119a0ddc306832505c64bf44718d79042630949f18b2a91c71dd42f18781119a4bf477282e300fe1e1c3ad8a2906ee31d41a483fb042652648a9866d26aa3a54a9b88e32be24fac49048e397162dcc5c287bb11c54fae33b95f116c2502c5944c258bc61dd403f8efd0f0e1e041bb89df184a078c0658ed326aa4fac9fb86772be22d84a05cb5d27f745d45ad53f78bc63b947228b7ca7d7178c77285eea7c71dd43c3860d16622cb45948ae1166e3bc491b81ed0196309297ec78706ee45c4349869527f6002a8b8c69d0c4e58146d7892f25fa21042c28ee122c645c49328fc4a7a72aac5148af917b619dc59b9167161e1a7454e92a907ca3f1633695909a033e9c42a870112b2) (ReplayFast.packedGroup 6 0x34b43fc87e1134e34da8cbc8ef207541d683a8acea2b724b40ca892aa29710ac23840e99016248201ac0e9006944169de8b0511e62d7a360c6c1169140ee05f88aa9bc3378455a4ead969e19dc5ae4d57a20a2d6a696c9491212242c0b688d50cda018c13e86bb1115269e4a487790fe2269c46b8909121605b413e80630ad208847564d15a2962422664cadb15462b345658dcd1581269e3f889490ef2222c46a86bb1211267e155829d110515e65639285159111ee2bc8247134e267c035867d08f532de9bb805f02ce4c5263bc92f085604c2251c1ad09452f463bd952a943315b41418f631002201a448d4f30a25223e161842908e51c762b69265260d1b2e6c8846e8d3f0b0ca3e4305982a0c142ee45139a2a46cc34f44c7884e38d48d9892d0d260a84098428b835a189436b417998ee2ab209fc3752dc902fe14588bf027e2b5cb0385130d962c2444780bf03d21c7476980fe817f131c14588bf027e2b5cb038513298605e444793830d962c2450c895307b62e045c7888d017e31bc07f91a705ca0f6c19083fb2992323404c95a0911f0a2c45f813f15ae581c3658b0907b60b94289888f01fe3b4c0f4831b0cca2d8c3378a1912a605e45c094c3171e131c44691a7240e53245aa835f1b8e363a447c13f2c0e144c14588bf15ae1b2c5848a1905ca131ca618b8f02f22e044078891111a223ca0883fb234d224e1f2895312211b2e14588bf027e2b5cb038513098e530c5c781791702203c4468a452d0905e6145813f117e2b5cb03851329862e3c26387e70dde436458f8179210e199476981e9199240ec3658bd111262c225e8d5e526de162c9174893911a46aa365c6ef101620445288b790ed253520bcc13f0a26581c14588bf15ae1bbc3f3817905ba2de20bcc28b117e04fc56b85132c0e0f6c26394c3171e436458f9379161104fe0bc94b32c4e04fc4a5843e87471a749329354827f05e414588bb07462c5cb1394b314522c042638855111a04fc5b98637235504fe0bc828b117604fc5959627296624d41d046a387da4e5a1d1c179051622ecb1394b3027e2cac4a6822f8c4632da09fc179051622ec1d18b73296604fc3398e871016589c49a822f257a131c448888d25c22f445b4413f82f2589c42894b3126a0a2c11792bd0c1e139445d8893027e236446688d68d3f1a4c09843a382f2589ca598a29098e0a2c45d888d07462d6c8ad8d2d0ce65dc21d1c28b117605e4b1394b314520e8cafd822f190a4af21d1c28b02f208bc95e88bb2c4e52cc263973716b62884ac78b68845f05e414588bb0746178cb1394b31452131c42a8d33129632e4117843fa6aa40dc932869c874705e414588bb29660e8c6518ae8874705e426394b32c4e0e8c34f843f126a28a442a83251e2a4f0434792bf1d0d1a7e49a88550d4510fe0bc828b1176589ca5989350bc6131c42a8d330d3a1a3c6ab8285206d0e8e0bc84c710aa1b2c34f4179898e21541d19587087e05e4733c935224a1864651877f244505e614588bf07462b6c21f828b117e0e8cac384c710aa22344a5921b0c3230e4561907323562f140bc8ac4887f0a2c45f83a31596465c55186112b0e224c3c094712f064534560921b087e2b6c5ed86730cee336c566443f87460a2c45f958728e2486cbc18ac10f02453456591971546184426388551126372c7828f730c463c549658bdb0ce610fc743892f096a4afc01c8bff0dda083c603872b0026120473354718746252cac351978746561c3c0901192965e721d1d5cb098e21543c083a31d5f3f14745d2e1008625648c143a3851622dc63f8e8b16ae1e04757953107453abe14588b700fe2d945bd84c714423aba745c781098e215467380432342465c1bb81e7202208f4745827d2cbd465e8d0878119ce010c263885523071bb41bb81e705ba08f413f8e8a9fdb18646e54fcf9fda4faa757c93f2d613a2e0f3919699df135ca384ceb894e018a63fc94b0d3a3f9c1f68c6e898f0a2c45d88b7117e224c2638b8715aa2db45c48c7f1296530c5b08b8b14ba2d4c33b8cef19d654c455c918315dd33be5a987670efe3f3c7454a5d8f02449246ec7811b6115965778bdb16a5131e263828b117652ccb138a5d16dd131e14588b70aca2e34ac384c712aa0ddc46e44c7851622dc5c68955051622dcac38b8d23621de426383a399d60e8a2b2c28b117e328456b89490ef25e7414588bf15ae1de44a487f10aca3abc4f088dd0b5e33bc116888a99df1de44a490e90b5e188ca664565851622fc56b877912921fc4484890b19de31342b2924a99df1fc44a4890b24c21fc44a4890902da1de476783ef19de0a043788d351d59390e3768e42ab5f4fac6c755ad85ce0ba403954c3a9860fac1f68c6f2439530e49c8fe6a36b03048da521d9da6484a8dac35f063902fe17480bf06413f9e485890d0ffa3b4a74fc0bf00e533263fe8fe6866f13e490e428b968a0cdc1458b43199246c4ac34cc9968a0a2c5a18f0b168a0cdc1458b4324c21db4891951d2f02530a54ec6932b691a8e4f093c10c321a3c34c86a31992328c74f428b968a46d4ad69587224a0a2c5a495ad2b0e2d1449a962724362d141458b492b5a561c49a9627153a348cbc194c2ab5b2d148da828b169224fc6d853bf82ba0c728dacb450eea0cda7e2c3790c4e42c2145ca9d1622))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c97090f497ff2e2c5838b531572541c57749f59c6e01fa27ed28515f1030e03f8e3700fe2e544fa8029044e030c3b384fd18de39dc8f4890f0e5222cc6408ece89fb01fc0618767172a00a411384fd08d2336a27ec07f13ea030c5ff801500fe1d9cb0d894b13c213f25ffc767172a2ffa27fc30f00fe1d9c01484ff17ff3bfc325815f129641b227fc767002a4de40ed874903f62ffc98f80af09fe213c672823681870c3c01482270186252c87a4b958dee1be403940c393ea0c3c03f8029044e36d40618e77172a34fa6dac05f1dc25c1a69fc0730b92417a5cac377172927d6b4e830f00fe00a42b0889f0ece200c14289f4913f227c84791490b0529a626b8fbc913f162c427977d00f24ba469f445588aa00a4151953688ab4414534889f126a115465e8db527562a726f2c3811c5936d68828a69113e24d422a8ffb197b24bc663951f12c310d4098489f9f9a50445c1445594d2441449a921b113e29a41879105126a027c5768db514522b4c7628a751dc2115455b83fb086a10cc0d7813128961e3430c8e7f16a1227e8828a6911de24d459d921b061e24d404f8ae71b6a3b1453a8ee11562227c49793c10ce63adc5a5489f956228a4566893507f610d421981af0262512c3c68e7f0d1318645a54455a20a0c3c534893516ea2584a14889f112e24bc496859110165d9c0988689054e01cc6f2939f121a2dac77093a10eba051c5f9856b075a32f422a4de5a4ca48d40a383a89b6b24d47968f3b084215b4998496192c20c3ca148b5f16ba20346da4961a20a29a449a88ef16ea486c6f28b6b12c22d4483f880b22ee5734597507fa20a29a449a8e87125a3fee2198a9c9b6b44144778b5d14d224d490d8de516b625845a591772b9a2ca204fc2eb086253d449685912ece21349be82a722720eb41ef809f028d29a65348b8511de2d9a608c94b2435152e2a58ada978300944718bc1004a188405f85c527d616cc6088db511925ebc8c685fd15aa24fc5b6894b17161b6c8528b889b6b304466f80252f5e2bba66fc02527d622c41b68d0298232f04398802510aa304431085c527d622c48c685fd0702340c4a5893f261d304601286211f363042625c8c92d3130465e080250c42170c2e293eb10aa1cc48c685fd127e4d9c547854b11922154398969918312f06012862101f6170c2e293eb0bc65ebc8c685fd18960e045b48ad116ee30444ac894b1a024d9c5d88b1891c725647fd45ffa7d62ffc2fb8fa68bfb1e049bc40258c32327c012433fa20e2c32125cab915aa441c58340258c3222b401285fd0d22092c8919125119e236c2e293eb26f20dac19f424b804a1a3434881310bfe18649f588b1115a1dd43c0878703ee36d419f894b11b208a40e596572766092c76990f4828b170c2e393eb277a508cad493871e3900964718145004a18642e385c50f021e1c19f894b272e182483f80f0867f4dd46f98a8f067e2f045c8433fa61e4ae42e19367067d238e9ba8025028a18642e185c527d6448c89288d511b64d9c1a7937911c64c3c19fc33f1832101431a4c19a2822c8231ad4f927d622c445695f31232097440594411956337a19fcdf30c6a2a3c9b380bf225e0b3419f93b711f50b36ae08b7a828b009430c93750b86171c9f588b1115a45443ba9123224a235446d834f03f602bc471880b028a3a844278a2d22fa073489683a5183105169f580250c321dd446d81fb115a02bc40588d526ea238c4588043028a0d3c89291230b8e45442e19449059a08dc0e681bb225a4fdc60cd12f26ce3064add8b0aa25b3d4c9f992e4983302fc971912d183253b494d8acca25b44b457154ed8ca657da8a8c07b22a100965de8024a7031e342c29380a8e351c4a3ec18726ed2ef645888ad1779009630c937500864fac45888ad004a25544a5836b03f251844ec81cb1be60734a3e97a3166951f65478df30c6a02d45e09141067e0d5c18346358c6a2afa60ccaa318322a9aa38d377196e06ba9dbc653159a508457f539789ba160403d94b4a6eb17149f58a81272e4edc49f86190d1e1a64495937529da163ca3853758d1e4dd496f95632d0d51c6304833b11b1517636d8d80a8532d844778b7ea65f1a84997541191de2d929dbc68f276d44be5888aa9225e2b129ded3eb276651029dbc93f125d4ed609983aca76353b426c8da6a72f24fc701515189b203c43044e03a7d61dd47018bfe8af32b542bc8ace950325042e393eb236644a430c868f27622a048a84f1b8b8a00540098f030c3a13241b586030c0e064c78d53838f025e5c1bb950aa6f31bcca1452b9a57259b456253558f024064bcb8377276d4c560fd8c2c94734c54427807b14714c56a2e9662a60f1bd4152908d25ba2772965c8bd1d25488e30685daa3f7242483ac66d18990c3e3c3830e9a5b2d6c2db8b3c9a1335ac5a44bf980f601e44294beb97d647eca79903c92931bdc69f40a9815201ca187c30f12922354911925f1a5a1f8430c8efd19b61a2c03f86871906269ea718d0902610c3e6968cd51292488c48683e924be4a2c5fc87e111aa0c3c9da83af134e1864a9b80bf1dce4b8c4559075095a1b7458d8ab721ee2d025fcc949244634b466a890d02ca2fe2905c8bd11552fe6905920517f1482e54e8c831d6147ee9058a9d23f54af656e956d15f50e161c28af6a447) (ReplayFast.packedGroup 6 0x550c29e864d02c2050c031914f00e515fe34285c32c36191cb7386d30afe156c9a242f385e20bca654c4a52141306e0d686250d9d2fc6098883d1a192f7630b8cfc96ff106c1ea8f2d04fe242a542c31b03c63b4a365c345053a144a13fc56d08de11b40b3827f00c5171e1f28109121503863138f9b0d9603845ee807f16c246745988b770b8e2d4c7ca8dcb1715171e07085c68d9703845a1919d1662183c5a985c79eea339c56a8dcb17e10386070831f927e4632070c0e1063e0fec1bf8b8916862f7403f8b6112b206b4365431f97162f7403f8b61190a238c5a940e197161d143ad8bdd19522a1438b8bdd233a02fc5a1807f16c22e2465486530eb62c746708a8516fe2e2c6428b5317e22b543a28673063e18140708fb51bb631cc583431f915a22c42e293eb063e137430480e502624ef40ec8fe8863f4fac1bc85c7063d2dfe5c587452be50c7e4588b7f04a606ec12e831f26a60c6a5bfc8b1115a07640e545c780fa01ec2e393eb0b8a22c403f934103823cc47839511123249d4a6f95f0950b2f745bb919d00fe2d845c58ce1190a2d4c5f88ad501ce37f45428673204e306c30488ad27d612d44d284dd0b1e070465d87b716fd2a165ee8b7700fe2a145c54ce197e22b545c5874516862f7403f8b610b6e46745988b7707f657fc63a80cb01ce2d4c25f86770be92fc658e8b8b17ba01fc5b08bf11685334636886d70d2616c2654cb8911ca4d940148b6098e31b6c9654c238ca62d0a5f8d1cf17112f7631384e2974f03849f748978c4249ba446c7731cbe33123a2cb871716230446188c516ee2d4c577874506db0db4073888d116233d49f5488d86da18848138b9909b2225c0ca888d115e59d244bcfb317b922363108b9909b2409c0ca967517f60bb41778ca88e8b2e2c4628aef11862d4c4608b77174e2e1c3a2888d004a31c43768767112e03bc88a48979dae14542348343280522365c588c116ee231457788c316a62e1c171836116862e9c5988899111a225c30c89d7197242c43ad894b16da2e249f283af2a361bd45c588c515de0b8c5a188c316a638a47888b608e8b2e2c4618b53170e18643a28b8b11862d4c4608b77174e2e1c937802518e2180c30386ed0ece4fa23a2cb8b118a2bbc4608b77170e2fc461189d70e8a29c2611cb8b184631c65c38b8b11862d4c5d38025118a2bbc46084e116ed308e4628aef11862d4c4608d4116ed2fc65c588c316a618645c34bdda87a18047714bb7832a3b5a5d3cb87174e2e2c4618b530c3a2eda5d3cbdd16ee231c5d38b5297bb2e1c31190bb170d2ede5c388c51e322bba5d3cb87192e24fc5c342278c425ef403f822701e631c4a248130972b073488e4a39a9c61d5a3a8ce5f0ea10ba63ba836b05d1289695c8aa515820d5c56f41eb847608e4ad282c703d5227e562840515b5138e1c08fa6844f170c31080e523f903ce079838100fe189c7d340f381e63c2c03f8227184603ca270c77506d63c0c5f6804305d344742718d4c844f0ba403f87750052089c0618455113e010c270836b040244746a695a509c709ec0f544e1a5c6138458884e3169113862708ac515b65afc56144e18e323b9c2708abf021e17e68318b5889c34b8c05f85f909c22c44271cb39155a2f7457144e1a5c62894270929b156e2aac5598aaf230e1b743e1849f0b6a138a512cadf2cda0e1244fc0f300fe188c61045f994722af210ac751042a2222079c2e900fe1dd401482270186115452c80f30bf24bdc44f86230875227ea628a25113e28e65858b571642541c579489f9e1e28e22fcc0f314b2030ca6282e90052089c22a85f914722e545d3889f144b289455c4ba796222d2457d90030e3635f25cacb73162e18dc80096ee944b2afc7198aa7155e2894554489f9f26127c44f4a39958a41c456d8ac31596289646191aa913f418c6ef8afc8bf353145b892eb168e2e2459a922105731d8ca3d40f381e6172c03f86190d0a27ec15c8d9e8b9331b403f433188d217e468b40f388aa00a4113807f01e60cc400a8a250eea17247de84cb18c63b9c061889f17062e24b00906e913f00a411380f3002a01fc2e4833108aa28943ba8fbd0996318c44f8cd11a7d227e17480c3298a01fc3ba80f30052172422a8fbd0996318c8388cd1176d1726014807f01e60cc400a8a251dce089c5ca877508aa202c2e48ce103fe3394265804318c608ec1be8d888b9301fc3ba889f0b922e5401482272c72213c03d8ba717e25674a8b8648944b01fc5ca87750052089c5128c8900f601e44274331802a2e543ba943d14d233843aa8201147103ce03f8b950eea00a422a80730e9207ec3a8884f05423a8403c807f00e607ec5ca877501e6186461689fb008603c41b5823a81e701fc3ba8b9500e607ec3a8880b0e9200a4113833101e63bec3118ee3087634fe38c8ee712310ba6174837700fe49bc3ba8db123621ac431186bd0c32010c9b6947500e6191444fc0290a66227a174c37700fe49bc3ba8db10052089c06185cb05d21ac435e89592479336e311804281871994187807f0052089c061894b0c4e30e446c8cb506fe43d2640cb8b017e3e845b9810f219d030e4a580c297ff2ffc58e4c63969213fe5c28c63171503ae1b58fa68187030c009807f121232043b386ed01d631bc2c184fe99030c3c03f802913ea)) (q (ReplayFast.packedGroup 6 0x39464e4edb88123b6a887c819080e2462876c76b0a062f82867c0292a6d42ee49c8d3f258e429654e892e98a331443b8883118d23c548ad868f153a2edc65f8eb10dee1d5c2d793e6892f22f4834870d0e16073c24b4d758dee1be4b28473f8e7e35d2850c193283513ae5c380bf2a2a3572273c4e709d6175a84fc0bf0bb623f45a3508f926a24b245fc8bf230d368645d8da0a0ff22e48a3507d9172461a67bc0bf19ed1eae46487aa911b2314446471f91861c7a839c8b92149027e014809e90cf02fc4334d7d8bc635f22b9c6db0ae541be48996ac9a7b22dc69e506da7d650da0c7c18f24cd417e16897008bfb00542fe5001802a4de2733c30f1ccd3f364619206887700a421d451d916e14727dac5c327153ece2e1936c9f6322dc8df4d0385da340a2c6c13d0b1933d63ae96f285cf0b9c67a4fa185c646d27bcc5c522d120764618f788817232440e42ef85c6501a0a4c40b018504dea2680c585da0312039c13700e504f609e807281db03b403940bb817601ca05ec0bd00e5050e0a180728137026c03940a7814e01ca04ec09d00e5026604c8072818b0bbc03940a3814601ca009c0130189031e00980c6828f004c0a340f5802603d2008c01102913e4e008814681e300440784f3b955a2ac47148abc9e63469458a4e7783321b3a6dad3671e762e42620c63f1231247e2d184cd0a2d1c5e0f093ea8c27251c9638512814300348af87e90fce1f7c3dc8a910c6a247c77280a116f62d945ab8b912f1e3de2050c0bf0f0202847ba886726ce02fc1118baf162a4694718422396ce2d24aa88b2281434d9c05f80a11df6219c1118baf15522c5458991a51ba5088e5a48fa9162102869b380a12f0651844ac822316862cfc82d8b3a844702fc28d8acd175e2c52050cee526ce0284798822312b2375c6208717162620446768ae481432d2459c8aad164a184c05042239e6236d411195f51695088e1fd80bf0e2e0df40d5846f075e4e941114db59e623b9473b8db49e632d9c32997729cef39dc6298aae9cef57d45a58e7f15cd36d673b8ada923f1ee43f3800d152218d405f87811b9624fc9548ce519fa189cbc183fb1e62556a31ac781152200348af87e70fbe1ee47f68c670c324d9c8c59461078a247c45893eb1f423e4c12e8db50c693e86a7c8b7b1e772bccbc78ced1641247e3c08fed0c321f9c3ef8c6723160f1480c8f3b1e36058448f82cc9f2702fc798491f8f721f7c0068a910f023fb463387e726ce1864a30918b123e0f1279dc7810c323fb43f387df18ce462c1e29461001a4d9c80c8a910fd21ee43778f3b0e56073470c891f9f2631e45d7891e9f2753e444f8e769e771864255801308fa4c0c92086069e6356ac11147178e2e19dc4328acc8e2f52c438b4f1181c22ae2783cb670a362d2277fc0b51d9718544f24e77a0e6246271bc1ab21d918fe31f8b90913f227c5604dd79712038456a8ab915de2c74bcf8b429b6b0fec8ff926c9b3f2c542db8b108017250486d892b125e2104215800a9afb52c49e395290bde35940698aaa9a7f4b1c21c92568acb159455c4cfd927e339421a843324ad33d60f081ca99cb24fc497892d10862a72670cb1916262aa456f9157161d315633b8ae5080a2c4a468c6cf11a21b4a620c0bf16f62fc659f948b1c611e9e3d38b8a95231bbc54882e306ee079c97d92d295231bbc9c6495da9162cfa3d3d1e316c11ae64088d888783427c84a807284b314f418b41d79e7a2fc20e1c51503ad049e7d984f500e5045eae183c0801b070c3ef8b87017e049c0e18029001a54343f3811702b62e3452b8b8f16122d145bc8b552dea104454b8a1300522e3c340867f12fa34f2093c7eb2b86457c2e1961b0d0a049c323853f027304e4039415ba21e3f045854127838600343f595c3022e00a48af87e90fce1f7c2e18685296e191c0ad934512ba049c12c45cb83b6591a12cc5c30d0a191c00a8205224e186cb8c86030d9e14141bd9526840b1814305861709b9049e37782ed1e21003610282590a7a1e8c09390c10019049e12c87a30a7a081400a87eb024e170c0fd93ac89f313e427d86ce84b308143f581170dde09642e587b720c2518a2e5c205107a5b44006425984b227721cfc7a7001908160e187eb2b8608140398c292c7219cc41f94bd022e00a4b0e42058fd6570c2e594b722be04e432587a30272570c2e586470d16430409841c38fd6570c08b915f0fce1bbc0e180130b9604e432394b70d0a1a2c03f87671bae3a0c45989e10136256435c83f102dd070e3f595c30dde070c0398c290a7e58e403f8767145a27720e1c2050fd6570c08b915f0dde04d403f8767038622cc3218a91107a4f1428a42058fd6570c8af86ef073e170c03f87671882192429e87a320fa396480a82050c4606e40068d27033e3ec2620c68b0d0e18f4548c00b0f4f4ecc4ee439f8fd6570c3258647296e049c3d18685026201fc102c015040a0e7a08bc2a300522e3c08b868b0d0e457c09d87eb2b8604c454880290d0a548c3f386730f4e2e32548ca912a4a192a548d5a92846300a3d3c53f0f4e0bcc62083ac82c30bcc63c4117a2be04ec0b092b502da192429e80290fce1f7c08b87e9274a25740b28c550dde5b0436885b1292e4c7a0b0d15f0276315417987eb15220584039926502d6172c76541619522) (ReplayFast.packedGroup 6 0x144cad588fa8c5318a4610831e8c53189c57d8513063e2a9c8d886190c510f0637a83c083130c7cb8681888a27144c57d46b1826e3562289c31f0a261ac4311926e92cf2b74462831f1b12202c6bb46b98c3249ba358c31f0a2646c4327926f06ee1dd497086270d62252c0218e8b161651d43298aff01e6565c37a8c290b9f56b44594513863e1dd4561831f0a262bf430c8fed224a3de45868b0b0ca62bfc4fd80cb18ce2bdc2e78add0e3223146b845cf863e031407686f91c25144e2898af712b231b418f45138a26189c55385cf15f2183c2da8ac3088e0d5c35c8b0b1296235c1b58add25c646041d790371b46062457f8dcd16191ae655384470086194c57f8029161a351c561831f172a3742289c5b5158606f418f8dd91616194c57f8029161a230c63289670b9a2b7438c86b920e607b42894967af26351a2e7c31f0b9e2bdc4ac89e08b9f188c6ec8b0b037a3c642e7485189a258522e7c65315fe00a45868447158602fc18f8add0e324b8c4628315247e173c0f688ab0a271b643a8431f863e2bec03f8aff0a261dfc428865324022c2a428c96714da0c7c289877f160606f43118dcb161a2304408885113ae3622428c96715ee0c7c289877f037a21445538afb1586374c57e9125145d214618f85130efe3dd44284a6d960e144c506c9551bcd18a64fc8afc8a2718a403f8aff15f60c7c50686530a262c2a506ca0d160e18a403f8aff15f60c7c5818a6d06c22a041d78e291616530c4a58b0d11b2288430c8afc950318a453682e32b460c7a536c1bd0c52259c57b831f1586144c517ce0f16152836314807f15fe2bec18f830f0ef22c2c329895522461734a988be493f3374c561462992ce21444b389f90c320c7ca878b07037a2c0c3148a0c93f32b745538af915f6185458188c900fe2bfc2db8afd2b6639124f5c37f181d259e7bb831e928334fc67246b995ba2bdc38c923e8c5324fc56e88c90d722c32246c93d25150c7e3148add063e01fc57f8b03091a0d9c76c8b0d15f62be47ed8afd0c3246846248b0b1c4e576a246c62915ba01fc18f8b0d16062bfc57d80bf091a2be47ed8afd0c322504aed8b0b1296333a4a0c30f12aa2c2c65c94ec8c5318a45538afb064a2504306861515f2325495e8efb0f1656ac6ec8b0a92832c0c03f8aff063e2c347fa8629160202fc57d88c10b6e1b6c4f58a6f145e27e44b3830f12822c2c57b865311ee01c4b3c87d71b4225d24b3c325161a230458395db10222c2c4b38d8893f30c9458188c10b6e1b6ca77496796022c1c3ae8afb0b6e1b6c8d0837307ca2bf44e2914f0c464f4a4a0d1a106e62bf44fc8fdb15f118a603f831f15f62c0c3148850926b2554806431f863e24d4311894119f124d603f8aff15f624d458586530afa0c7c05f893f1bce567a49ac31f126a2f5a18fc07f15fe2bec5808af912ce0c7c96d8b0b126a47145538a6d0c9e242411790bb24ba43ac5614a6d9d722bea18fcaf90c1a185418f8aa692cf2c044b3860d0f0e39724b3c07f15fe2bec1878b0b0ca63ae457c462995fe0dfc586862915f23f6c57e862118922c2c00495da8c530dfc6b986292bb6312458549299fae4c2a428cb03037a17ac58391c5161a23044088851161655146c448518bd6189c5838b0d2bb6230440894610e323e0a289c07f1606144c49a97828a272bfc1878b07161a29745108afc89fb031463c422f80522bfc49c8189045e494c34c842916062bf42de8b0912ce24bc553867324d63bec57c4339835a0d94239422f83122c144288b071272144c54e8add06722c0c27e880d16122914580893912ce24bc5538d3907f608bc57e8619150236ca117d1771cfe2be41178ac290a30c3c58444fd92722a7491c892e86732a7466391b326bd06265848af700522bfc49c830f03122c04a618e6715fa439c2de8af90672484c4868c6f0ff60ebc0b28cd10c4e2a9c27e8b0324d619cc743892f0da6161495f44fd95862a9c57d90f70ece1bb41678e131d450ce649c81891602530c5618e6715fa193c57d8d23280106261878b07160a0624743885106722bec3c584fc90a306248478e87153a10dc347867312721c0418790f510a229b20c4c30f0e0224e44058de51dc2328c87a890d22a621442b381890c4618648b18af915fa1b4c8bb8a9d12524eac5814ca39bca1c04187856d24ca328c561885106ee5642651c30f160e2c143dd870112720bdc6518add25c633da651cafb0c9e24e46514de59272242434e864f15862bec6f28add1947015c6518aa71ba62bf26f2c69d158624e41878b07160a1eec38082d119ef37944f08af90ec633da6f2c02915fe2bec2db80bf160a56140dec57d037a15fe86791048afb2c2c0ad80291f5d06f60de8b0d127215f20dec1bd1fea1994b4e8b08837b43643f78ed30fce2c043f08de521762c347fa8b09129655149ac8aa70afe2bec03f8ac315fa27840de90629bcb2c244a59359158645446728b0d1fea2bec03f90eb1bca2a9a8a8c43d00523ebc585857da1764d645618b0914ea2a9c8758afa851f15f4147897ca1c34fac6fe93e103fa43828a7c3731892573caed8b0aa2930d8c236503f859616bc3c4803311161f843f887f919aa34dc92381ab0b2240fc23882ad0261451e66b87f1189a40e4488914183ca3b4a89ccbad251a4c549f5512d8d22))) (q (q (ReplayFast.packedGroup 6 0x229e5978ab722ae2bb2056c65301591ace313893f14e254c41b082e318ea084c6bc46a78306215467286190c46323ca4e8bd7191e060c67289130c32417431186270c1a24fc847892f0ce62a7435386b305420aac6be885514e2388cbc190f4830724fc0c18c3118fe2dda125cab91686062422a80bf18d2100c3b38ba1069e229c125953106e62bbcb17916498d32d843298b3125622db25d0cb43031202fc2018767069e092ca988aef27862e82618c62316622d0c5eb893f125e19cc51a4183831233943118627127e0c3c6348c3117062dd45978b41156e32f43bc88d7069e441c0c18ad2997b33c45b54c31997a31a449f862717ae06240148b5d1c022b44187895d16f6339422a80bf18622c641db87c30ef254c4a2a47c38f8623f2618cb3f0c462cb41878b7b127e3184618875b1d2a2da43e18d809c030c3c7004c69927e31a2700cb7b167e09d455a4cbd97ae339422a8619091a32f2683cab1016a2cea678c22d149132f637188c71226417405f8cbd115533b65798aa515c6441c6d88ac0997b060c9714cb7927e42f48524bd78c3233943118b2716722f5c6478b4f05b6189c557860d127e32dc46e8aca996f00a49268b4a97af339430c8b51191e2d3c3718627155e2ce43118b27127e2d5c187892f16a61a9c3b08bd7121a242456583af0f722744572809f10e636046998a4521ee2c4a647c93f18ff4eac8524c65972a06243138619155e2ce449f8403069e441c9708aca97af18645eb818316a50b6e16d936297af24fc9708ce50c322d4459c8623164e2d3c5eb8b5718fe4a146994bd78c32188c5938ce516a22ce449f87bd14922ee646e8d32835f24fc46c8a75196e4ddc1be81ae972b24fc22bccbd08ae2a7257dc6230f16372a4b0cc85159924f63ba8c888f0b1bdc07641eba3620dac10081ea8e732584497422d91ea43cc1168c6515f508b639c8b951f7623d4879878519da1ee449e8bb90c3a25542d78d0711be222c440822d28ca214a5dcc8f521e63eec4aa8c8f11ea43cc67680fb0e722e547dd87b9173b1e142d786231116237c11694cc927b23d48798fbb127a1ce46f38b948cf316f433c80d10bdd2bf60208bb90b5e18947c3852108fa02f4b57811e950f1a44950473991ea0b6c87942978e720a5c39a49358812432a16dc8f51cb2498c5ce86530f8624d47f588c908aa33c405f85b718ca2bec7008a8719da3a545238b6b0f960b6a49ac9351c8a18645eb49359f7624d472e8afd11ea39649318afb1dfe2e7272ecfbb12aa32e2722c8f51c8a498c72ccced00fd39162de88f51c8a3fac3e184bf1f7617ac7d58afa9c8b564c7dd4e13953a4702700c6151a7534e64ad82cb0b5e4cb23e1c7c319db33b47008c8f91ea323c8794ced91ea34e47f58fbb1c2620c47ea88c5101643cc22a8cec9c2723d48798fbb12aa23d48798e1303123eec3b687b9110246c42d78b9d05462bf45ca92631c8a3bfc57d4e4591ea43cca8e8fba9c273eec47a90f31c26547457d4e1391ea43cc7dd91b115fa2e7469c8feb1bcb0d4c8834dcd92863ad454e892a9b6706944ad88710b5a54ba63cc69518f136864618f569adb03bc6b64d739b4e03b41a186f70eb135863b88d4784021d5a69ccfbb1a7225541b58e2c9a7323d48794cf98dee5abc6604cf7a9c632fc3ab450584024e4c09b876f1dde4f340c8813129c60a7cbd990930a0a2212668c9452231328e4418f8d10a51f0e5b487c316e9323e7858fba85b722ac16d80ac98cb17ac7dd4a1192b6538c5088c6498f310aca0a4c65a9c604c4161888298872e6c3034c218d2204c25d3cb9b0c0e180c0728ba7119d2e6e4568b9b27d5303e26b84d929fd2f96312924281171a040454bd796a21f0c5a64b9d96821f0c59e4b95965e1f0c5954b05884610940984b0385c642aa580d0df06452bf6bd58ace95f72adc3e18ab295f3256c9e5846f08da06ac57bc2c900c52b7654e893095871dbc2d2888083172b0c0c58f92958759dc0c58146954f2d04afa8b5e9503251c6b049b5834a452a2acc2c7265915464b889ef03a21c3a27bcb9d104626d224bc04d0ab2154424b84f6945f186c5cc49f99046310a4b3c67d0812246a289c1ad12b6323a18fd239215a24ba0e1c94b13c106260c4894b12ce070a0c4c1c3063e0624586893f13c106264898b0b0386062456e831f0ee602fc289862313ae43ecafb41c383122b7418f81c30c3203aa270d34d09c118a61b5931083872bec57c8afd0c1e536405f85130386372458041c383860624bc18adc838706f457d818915ba18a45838513063e25644a58b0b1d122c043b386ed0b9a010c1b58201038632224b3c9e1063d09be00683c104de1ca21d1c7751c261ac42e682ed05c6010c1744189863e1dd40c483a312ce31821d1cafb145e2a9c1d18afd0a2627e24b3c95903111d0e4ac90508747319c0c4c189161615f41d189670e86462c18f86ed161a23141928d89101640a472c49678c522c1c57d85131d122c023a1cfed074718a40c48b0b017e144c18f83a32e1a1d0a1d1cafb145e2a9c57e86112b660c940c4857d15ee0d54586871912cd06265178aa7064a2bec8928afd2b6618444a58189161a2a0481b90eb07462b0a540c0c3246e2bfa536c94b11ad28be5178ac306f2189c46d4a2f945e40445854a2f9eea23d42be82f7017e) (ReplayFast.packedGroup 6 0x119c014878714ea124c339868f1dfa52c445e86db031200a42568ae7030622aa256c6db117a12b449f800b11b20d3c1fe8675164e45945554675917a1b6c33a94831d6519d6014920b11e63f6455844ada6263acc56f44939262558ca38448d927e119c12592e288cf24b47fd892a886724acb1b8a9c8723512c8ad963702610e1600587751b9503de07b82db801624fc65642b9834a04c207bc0f7049724fc0058cce81ef02fc0148b5b01ee060e22a88f319fa06f207bc0f715d202546b48183172a33f45b48e951d65060e04a8acf162e002c49f81890762463404a84ac81ef00a46964095801624fc07b403da2ce0622005c93f00164b840058095127e00f421b8439153a331c098403d807a060c005809507f618643118627127e092c15c8ae515c62b8456096f115d10ae6971818918da4ae41c2916500362ce2125c9130c32417405f86230c4e18340148ab1155a2acc0bc824b0bae2ae4329830f1579092e005970d0c46189c5558ab328be2adc3b187bb137905f624f86dd057100f6005970d030602541fd89130c32417431186270c1a24fc0148403007a31b4ab1817d2ab63194359824a82fb1bb43b3883123aa4054107954f1a4d00f600586ed0ece24fc2018183012a188c1878a452ac63b5c5db8187007a234476987fd1c4900f66a585b08017060c0c489130c324174313800b16722abc5a79483007a52c4572817d15960d4c8838b5718e234cc522801b162505f630c800b169e2ce40148b4b0c462c9c489905d127e05f45ab830f29861a745a98d331a521ee4a2e417d8c1a194c69d8bb8807b18640058b4f1672188c593893f128200f45ab978305b500f649f8619012a060c0c4800b1672189c55784271626006ca9894c325f9006e5658873179d002e0c180950c46189c49f800b084e250421b8a9d00360c3c495880b2f060dac46b91710eb643d401e864f02fa3a545d58b7516ee49a45b4417d9556374c563403d88ce2cfa00dc095001624fc4a0842703061864311845503125e0c24680bf005255a4a4e83b7003625743e1401b876e006c5958a31165d006e00d917719e2344a00dcb6b24622db2005c183031202541fd89130c32417405f86230c4e183449f8029001635f4339817d07220b6446e8f732572556ca2a95fd007a006c33c8a63156219d432994950926175a1c8c8dd0f023dcc5128cec82fb060c04a8623127e0c3c4958a451e2a26ec95f40838ca631ca01ed16719c1002e30c891320ba188c313800b16562da457491571565002e30c81830312188c313860d00160e44187885512264174014803d15562b848b38f0b161d00f6a5890d71afa1b6c05f84bf0ebe17c414b8083186a3edc0be89810a9e25bc01e8ae313e62bca01ec4bf1f5600f21c8c30f1226417405f8029165a2cfc4ae8dc8801718640c1809507f6244c82e80bf0c46189c306893f0d4e0e445968b3f156a2bac3b1849f28aa39fc6be8ad10ce6318400588cd2cc90e460c18189005224fc30686190c4e188c489905d296202fc35392d507220b646be86730db610cc8db8b28886736dc8bb43918db62b8c570849f097e13bc8bb88571b01060e04a89130c3241743118627127e2e54219843508622a74098892b106e1a9c67e8b9511fe3a540c18095086a10cc098893f153a24ac41b880b08620fec31186270052234c612839114523b143dc931b14e22cfc5078b2494e32f7c5558e7f15c10e461c88b7a91ff060c04a8431172a244c30c905d0c46189c6088ce291a71864a588b4b16722d445728b57145230445658d330f3b0b4452646a7a3762d4a0c1c095086a10cc098893f153a24ac41b880b086233f45ca83fb0c46189c30c818316a62ddc55c8b3115de39fc8bb94e911ba2db20c1c623172a186404a8421086a10cc098893f153a24ac41b8cfd2ad2202c01488a70f3a2c9c5a881830f7a1a9c47f48a7967e2d04592876122c11e763118b950c320254219893f153a24ac67e80290c4e244c82e8431101602fc3ce81831aba229c5ba479d8c4633f422a80bf00522cbca378b288d4f2d3c46e82da830723d44ae86530ec22d2cb488b5e812b244c30c905d0c46189c306893f19ca2f5c04a8b95125a32dc49797670ce62a7434982a71afa0bac5fe937c812b2f5c67284551226186482e80bf0c46189c306893f005206240c186a711ea025464788d314e225743ce97830f8529c6a6588c714e223d422a83b917422cbc5928aab0f7a194c05a909e9743231c5d084bf1c1230c4bc18cbc94e32ca45d08a70986338245a04ba18ec61d84bc18b6891a70624489905d2962234c33c8ba10ec230c25d0c679174230c65689447167d2e86a5588a694e32d74a558b5e91a752c447a885503121154489905d017e00a41a78a251e0a3a547dd8c251afa532c33983b9126223f4635880b12ba1d6cb7b8bab0ca62ca2359c8f510aa062405f8029069e234c6768c6d2b5644bc97383fd11ea39fc79d4679958e2c948838aaa812b19e449f860d0c320254353802925c21aca4f9c65325611ace47a80bf167e257495888dd16d119e604a8623127e4b8459640958d4e060c42a818917ae3394489861920ba02fc31186270c1a24fc0148731118e1acc86b8d7d0ce624c440588a70f7a48c44f98a77164a2ca45558ae10ca619e470f88dd1b620eec612875b0129)) (q (ReplayFast.packedGroup 6 0x2c54f4a958ee24a3a1d1c6f5074529d6161895b035a128c2399265284d29c61af815c9463483c0984a0f8e4e358c40249f3ad3e382c1a349bd850205a403149bb818a22ca3d3c7a705462ffa4b7d1b915ce2ac47db86111aed2346468891692bb355c5598ae91d6e2d324a0c2a31b1124fe773815b188124f65e38d571d5a19dc47fc9bf16c9238e40892f282b74d9c151815a91a73c445a18b6104ea2d4a468c91918aa46e23d3d5ff0f4d225e2d484a90a4121f67b88b3890af0bcc45948158312056c7f8474596920a8c3a1ce2916cd13ce5a482a309e62d9a359c1a52a5d0c461888fc08c6f0e9427fc42f085a04c222ec6232a1d0c4615193668553101486a40d185522d22066c0d1019a2e92154c2a917220c443c08b850f163202188d20109fe30440c48311224a2d64591894b20222afcbc1937a8623252c0e1831118ce2d64a9f8b731df62cdc636917716f90c464a581c32a7e2dcc7a68b590eea1e2c5be9177166d0aa65c28b8b0f7a23d405f845511ee194c5b3807f054659bcac0895924f227843b38c6283871154188845d00162e1401e88f50f7a18dc05f8b4903860aa231bc31100162e144ac8efb1ee632020e1d66f0ca64eea01ec31100161acc40a880b172240444a581c3008631b401e86c515e900f60058311172220548088abf0c6e2d645918743145200f23a1c31100162c8c40a86b31722404455f894b11ae0d3c0e18b49170a41c4168918119020ec490d81888e372d5c59c8e8916991b1688e893d04020dac6a688af068a09ec8f946b98c3242c231bc8152316002c40a83110c320f1222ec6c50623244c1888f110e8a052c5c480c310ae117457786370d722d4c06980268d730c440a58b89102a449231bc31102962e2440a860d1bb11176188814b171220541bfc94b23d9052e38d83111e22244c1bf9071016a57c422e814b15de18dc15188570ca6374c5a987431d9621f231bcf111bca06220a5c71b06223c44489837f20e202d447a95f1101603aca5e860d01e6052a22ec71b06223c44489837f20e2412ca1083c3160e0a8c714885686ff0c44788837f15de11745a980d30e36184440a8637054648dc42b463781c2244c93c8bfe88bb1ae4af8437f902a275c30c88152be2202c6a3831101c257c41bf881513ae0d84a9889590c46010c26d807d20150dfeaf8880b0dee24f2188c37f101e0c445c1845d2f7a53140798aa688bb189c1bfc80f06222e0caf88913102a115438d837f24de188c745863701e63a24329885686ff1c6c40789131c660c445c1907106fe194c5af82a303125ca4abc904b1eee53146ef437f9226203c1888b832d9202fc4078311170657c422a895906fe30e422e437f901e244c71990710e3618646e98b508623252c06188570622412c407881508aa235c1bf8b510cee26cc89b437f902a30ba188c0c310ae203c40a894d1f8e0c4446a837f0c1a1c6c44b8c6716a1225e2db867714c121ce076860690af2d844078b5e90871eec6c048158eea1aca3e1c65323291d4e20b8c848e73230c76d46b38e7257c4359800b269d1ce6af886c580162e2a359c00b16f91a9ebc78b7a8d3b252c00746798c32171498186070d2243e233ac7672025138631484e083ef01f40fb95028c631ddc6a6450b928e494485244ad92ce25f48e59108892703f46b7448d8eee322222bc68f2689087e49c8456812b2a7439c40838c325ef404a8ce70eea020c151809519ce1d6c30c8cb512960de447180e101f6002c16694f9261e060c60c8405043e12345b4978d1f05123615180bf01c226fc3e68bf083072e445b98b7d021e3772041c09519ce1d6c30c8cb51296038400581831be6020c5c88b73166e2a545be40838312002c0c18619012a32d44a58379059a53e403f80bf11c6038407d8c190802087c7c1881101050b3668190e0843f252c30c85e31a022dc20c1c897012b3f0c80c818311c603840058775151e02545c88b2316e61f345d7800b00fe4d9a04ac183001640644718775151e2f0404a821f261e0b44a7c861918320d44202918f065e4d9c06589fa843f186454393e10d1a18c204ac00b2032238c3ba8095059a2e4204ac1890306002c80c88e30eea2a3c1c08619231a4e645e0848d261e2a1c0738a2f27c202544d2868d043e1cfc1a58bfb256638ea246c18905a6056c07083250e321234bd28c18891b2c8c0d78b7285b73de437a95e083071864bde409599e61812005c00b0d8a025207bc81529c1025657d8095001624fc07b8831108e21146478a9d026201eca3e40f7812a002c49f8dcb01ee24bc1568183106e21bc2858130830724fc00588d915f602548e2837d28e201ec9c040f7953a471449f800b11b20dac3398095108620e457d818301ee4adc16d4385828e0bca16dd56b0d4e1d4c9428e8484970ab47f1418395f624fc00588d90d1e0ddc5e08c5b25ae4c0a04ac095030506be45a918881072d7459f80831631060e1258385127e119c0058dcb15f6060c16d848d169e1a3c5e08c5b12620644ab18787035d12361c2818305b62bec596824b15d600a45ae800b1b9624fc23385bd0f0e29d42498ab50ce63f620c1c93f001623641be800b1b96060c3c38afb158e092c5608029159a24fc233800b14ea2a8c24986730d1e2b2c2de8fd8830703dc57d893f0016372c125848d070a) (ReplayFast.packedGroup 6 0x33049578d750639238e7d788f316c916ae12e8255027a04cc29a80628a9301e403d863708850e263f089510a92238c1c485ab1215238e3f08951121620a43f086f50f5e25445f98c4c8a9325441878b6f0efa45321c4c30f0fc22544599890b0a920b2c1c445498b5a31321c4c045061e0f545848855189a349446888f312a22d143f08c1d15ae0b4c2a483af16f21d7c24f86db0f1e284c52b88e3293e2e3ca86880b13f21cd439b9501097206cc0e89009258642041c445ab989a1f842d587892495238e1f38c4d07aa25443f0882b17ce2fcc12f48d196c20c3c5b143559e62194c5a58ae715620d544b748b5880a515c31f46c5a95e2d5a360c6f50e9e5d4c96e8d828bf3103c7c1404980922bca232c46508a308ec11e81fb2711021e7738066810b01a47988bb1160d01a67958e3080cf250446840658e5611f460340499d122ba2023c8b50cb63fda022ca97010e011403f8a82808b0194033804700d201140248087140e021453f8a9700162a7c33b84510c4629ec51a8a7688a3114454d85f90ca629ea2fcca9700162a7c2fc86c114f517e654b875b0f0e17e2360ca9700162a7c2288a9b00ca019c0238069008a01240438a070d8a29ac1b5946111be280c4aa86c08d8b1b140428a7f152e002c54f8dd3190a299c202917f14e51b162288a9b00ca019c0238069008a01240438a07010a29fc4638a9714c601fc54186c5153e19dc2f588e315251b160058a968bf32a4c0328067008e01a40228049010e43f45034451952e021c03f8a83010a0c3c5498a7f00ca019c0238069008a0124503800b14422a7a042c06500ce011c03480450092021c5038a97010a17e453986c506ee0dac5338a6b11920b442288a9b14ba280c53d807f150635bc537869d149a25fa228ca970d8a0ddc533834f0bf2114453946c58d8a2a5c0328067008e01a40228049010e281c005894b12aa186454f8a9b15263d1c4df8a028d8b3d2c54b45f9952e2a9c54b806500ce011c03480450092021c50385f9153618647bb800914061b064df8a928bf32a5c1be86191891021e54b808714ce46c45498775188e01a403380650092011402386270c463a2c53b8a030ec617e2043ca970eea021c535836b01d60804716862712b2188c4aa80431b7a1b149fe4087979e29cc4fd8a7f0d822a5c3ba8a7b010e2a0c1518a6f081e39fc5f8408793f629fc5e78a73010e2a6c54b87750ca6374c5f8cf7514c52f3e360808715360214202835119b927ee53d86c1152e18640758a6b118a1dd46238a67010e2a6c4898bcf0ca62a0c4fd82a30196319c38c8d7114e52f3e54b87750c32311c53386c1010e2a6c4708c671c1e29ca043ca97010e1dd453646c585421b12043c6c1152e021c042834f06fa0dac5398bcf14d52f7e45693eb03721ca25ebc5a71f1e1b325e7c405089d275645689d4977324e468a88e6936b1e242d78eb1153a00cc69c82cb106e04c40d289b524ca1b4a04ac9431b9a3ad441b809497171e0c0f3831b115e342cad64b7d9a7240fc3fb8c4c96e701cc0314b59927239ba59bc6531bc52c3609b8d5095eb06b41b186250f0654b40208f7d1a3e038c44b806302d205ac61d81310b463fbc60d4adf9af2180c0ec93ea95a30d74166488f8b5a256c447842b153a04c4369856d19a12afe419807494831df466b49fd826e43b24f1c7832a1527361718e7888a30f0c2284745845a23da0c5cf6d03151d0e3ef86f510521ec2360caa7152d17e653b860d2215161e13b8ed28a9703bca0d44db8dea135c3ac86032142181a18bc8b327d6121c26d858714a20c5a279cb651b422d5a21dc0d1171d0f161719292867f1bd48d44223834a1b0c41794f683070dbc4f1410f858a018a068c0d11df62c8cae68b91021e0f0c3118b4917721d0a087c0d10c46325456d40d1821e1e041e2895501a2060c56d8eaf1521060e08783c512b2060c0ad8b91067e2afc3138bb904450cfe1e289591646043c0c18b9107862d241ab8745067d0f16087878108762cdc568979d2f06186455f8af516b20f14201915716f90f16087978315ea1e04bce8abf03062e445a4834f06ee0df456d8b2305a227f20c1c78112960c3c8a680d0821f2d2408781830eea13cc1bb83810a960f12279c1830eea043c5a48a6d09e62e2c4aa85eb1d7a29042a5cabf15b618642fc44f389e6152a21dc6c120ba186421d44f39722056c5b987cd139a010c55f818310aa03441d18af528921dd493792790c322c8c9fe8ee706aa07b4279916c939b060c3ba86271eea49bcaa3418396e62cdc5be875f0db627345ac861914822e2c068818311b22d2459b837707020dac56d8abf1b0243ac3e68b909483255456f49cd821e2d2452089550bd63af44e64a4196fa231c59b8b4900fe1b045b98b8b01a2060c5208b910d3a10fc5868adb1ffe31c20c1cb73166e2df43af894b03052ee603f87750875214630b8850976f186c7e84ba5835a128c5d0c5a71f1a22247c794f0972b03b40544b6b928e436c5b54b678d1e251c9608b668a17251c2858429108a51b25c2c94716ef20ec2144b6b928e10a48d9884102612d9e4a392c5236604c2583cb3d0ca62d6a57dca5714262e92214c92d125610a454e4aeb98f22842572c77d251d2b7e3c38ad1878a237a234c469176d2ade1be8f46956b2d0c87b8f10954f)))) (q (q (q (ReplayFast.packedGroup 6 0x22fc0218239047a0a7446b91b1203e48ac5ae8f3727062d7c460977b05c6597c378881b02ba3a7c1fa8f8307f639d246bc1e70f020ddc11c823d053a460c9168d951e6d22fe28394c71599141ebdf8b3b0ef22ca43c0840316ca111c1998ab10086341c30a8357062a2b9c4aa836b16c2462c5a58efd117e50841678189038a402c5ae8811097e141a3bcc40316ca4674ae58acd0ada3074573456d86d636aa201c94b066725fc58a800b01a23024462840506662d7420188d10ada329a201cd23181225fc58a8b6508062d843bc88d7183a0ddc5664c1d9a0e0c52201c00b01a225fc58a936706662d746258c088667348c5588c09001603444bf8b1508060ccc5a5837712c13026bc18ae697ff134cb55497f9ee62d8a2b6cb630a171154005800f1fea03421c2c2e52379063e28590d912762434485818f0842109c578802916c602fc5a285b712fd063e5c08b790dc600a42b6893b1da619bc9e08279218a02fc77e8b55031e1ab41178e351af62bc20c7c0292d4e0e940c7838497fb26044d081f28237068c98b811a97f71fdc48849b993722602105c07b00f2137400a820a97e30764aaa410987ca04244874be78dea20f43db4be59336289a19ec1fb2b4902a6062833d01512f8e02e87f504f6302221bc43720792f3e67d94e3260204c25e3c8e9102223046cc8916971f070c5c74bc38de21bcc05e49e780fa0d8c58289e697470bac5d1813092af079c1ae895724f92efe93d96fa8cbf056432f4bb58de222ca5d1c42f1ce92e3eac58b80971723049648348960f251471f4afb8f961f244b84add93422602173c131197e0a9417347ab91721eaa553ce8916d12a7e3e18b689537257c4b84a97955a2ce48ab8b2495272db41878b7092c310144bc896095072ab44bc8ac894ff0344202956f199239fc629493da6ce5bd43edcbc70cee24f45b04045808a2bea24bc0450fb500ae0158045092d03360158045019915460228550941300ac0228a08895b00ac02284ac81ef00ac02280f6851f0114015828e883300ac022841888f700ac022847a94f7011480249ef808a27ba38fc04500561c7a262c02b008a1312186c04500560c32056c02b008a02b253bc02b008a45ba533c045282d0ece01583b282af00ac0ab4a5f808a34f252dc0452a99263e022898e94af00ac022974492cb01144b24a53808a47ba047c02b008a023a330c0450cc1293e022802b177d0f3602283cc8d07011401586828a9f0114015854e949700ac0229008948f00ac8cd4a43805601148e54a3f8056448251dc04522a928de015902c946700ac8344a2b80560114840465f808a197a4b1c02b12c5000e015800292bf00ac4af4a27805601145d14981805601144c0497d808a00ac4be4969805601144b44977805601144bb406b80560114035404f808a013a4bac04512e925ce022897292e301144b84a23808a2f8a503c8eb2651280e41c93b891c720ac9638d3f15b92356b2a8b088a2f1e2428b48cb9f9e376a0ebc7770dea075a2fdcf970bf51a860d6861f0d42490a2bec8e30af906860d080e5023917d64a2932f0be9231e0bb86048f0b308c5b04093870e0e3c0a780928d73251c34786d08d4316bca438a750c6b1a346104629835a2f922facd19026100ae0158a56820b13443bb83631e122ed46d2878480b30d8c98840318d22538a017c2cb0ee2451a016c77709a2187c5d3402b805a28dc0158efb146500ae0188a2b005a28dc015800b0c46297c0178c95144d00be51f88cb005e3712018c031149600b497b8a36805b00ac51f8a3b0016297c4618a02805718a42fa8a230062292c0829051146e00ac01692e11c0613845138a2500b228ea314c0311496041463645f58062292c08286210eea5922082c105148e002c4aa894b12b2186452f8a5314b628cc3e68031149649bc7d48a26820b00c4525862902090cce30c8c38820b28ac082834f0666289c0058a5f118a4b42199ca07020a0dcc519834f005e00b4199410580621ae4525403194ae290c52b88c70bea28fc0188105148e1d7c64b8a36820b17d451f8a57118e00c43ad8a3b005600b446b88d5069e18343108a2311ba041451340318bea28fc52b88c70e6200bc01896f90db21b8c36d8a4f148e18d439d880b0d42297c4088a668d4324b449594fb21591906350864094e74fac537c3691a05231e4638a5693931cac39788af0de61bc44008e9f064104460f3836f05961df480d823d046a29ac877965f17165e440218111139129ae1b7877d03ce0b2c11e901b27960f8c3f98c090e5e1bc4a3584a9017a010a4abc7f31ed5231e01788c7148e002c52f89571de2294a4abca6b0016231c52389571466297c460802f00621c5446085f5147e00b43ad875f146e37ec1b58bc3145529ae0058a5f1182231c52385f5147e00bc0188a270e2a1d7c51b861d1929299e5458a5294872304503c00b14bd231e2fa8a3f118e289c30c95c6918f17d451f8a5d14b6231c52f87810e6228ec03f8a430ca6281c6338a32940f29747408a5a918f17d451f87811fd900160f380050e5d17d65038a430b7a231c016803114ae17d433b8a6380160342503ca570e6201fa501c5e30c1e47da4fdc7690dda134466287550a2e349c0dc858527d63dfa4bfc57f16f23f745c0496f99321104156930692830b8c100940f06ba) (ReplayFast.packedGroup 6 0x9bc9108b35017e2af430a836d21922b62174cd5905da0ba21b6c2cd00ee0b8c6ac807706c20b8c59a8b47157a1854005859b01f209bc5b88b912aca2dec3af95d31f2a2d5c1b6955513be35e40b4962103da07f438a84b520d90db6005859b01f22e4459a8b47157a18545bd807706c23e545ab956505c6056c30c89d7209a084c3538e6c859b2e0c2cd8b47166a002c5c882cd16ae1b14461836d09c646c46dd8b8886db2cd45a382cd16ae183c0058b910b361b1413780f90b6e01dc910960d2c8a189c07542cd801601dc59a826f16e22e441668ad919be13841b68621173255945bd9533096a1d7c99044e180ee09bc5a39221166a2af4270861511a10b3603b800b04de2cd45b88b91269a55945bd95330ebe0b3446481d927d6333425a861926064134339906e91930b8c1b595551b2a05a46139621250235fa166c07706d60b322cdc26f00ee066e03f83a301e501de03b859b03361834579800b172218644648b650546062495391851641232655e8af316ae034c0059237172101de2cd819b15e601fc30c807716ad166e313819a89c728d45bd419b8336138c2cd44f389e606722cdcb35168e166c3078b57033619462f580828b37066c4648b47001601fc07c85b704de2dc45bd8b9124422cd450b859b1a7619442f597a3171207440e78e6109721aca0cdc26f168e488455e8b350c2a066c46f88c995b2327c82688c891bf2d1c468c0b50b352326005807f16f622565c88af3118a36d203bcb47001603e459a8abd0c2a01dc5c8419b833649bc56c456d903243520cdc00b15e62af464f863f16422e44462815b0eea15b431682a30312307c5c48e7f221e35bc0cd8a088adb09bc59a8b47157a02d430a9221017e15b22cdcb47017e01fc2b6cc2b01f113ce4bb899688bb166c02789c087eb32cc813426f89e61bb43b3800b172211745ab88c307ea15b444a88c9054623447da826f1706235e0e18e7c91a35efc55e88c90546062422e8b571eee445a464c89508ba2d5c0059390912b3ddc279800b112a2e422b6c4f31eee002c5c8856d112b0fecafc8a050c7d15b6279951d2362255422e97832ab513ce5bd845d16ae002c5c8807f01f213cc306950f14422e22279c45d001601fc5c883f516f649c4279445d95160fd4041861908ba1d9c3768f79180e0734a3095c71c31117630c800b2aca2dec03f9461156e36d21fac00b08ba18748748b210efe37ec1a787011722285c05f8b4702b627c41b5837715e618fc56c88c505a221441fa856d0caa19448ed8df912ea26740ea81b127d6317a428c85100fd15b63bf845d1bf6002c1b58af306ee2b641688b91118a2d1c4f88abd016a1874874863f02b602fc590834f07ea16dc2ef8df90922073439588ad18bd117622e856d11921dfc4f88895001618fc288955a919315b43bf889500162e44311950f0d4e24fa2b9c8c90eba3334790857312c626da45fc6f108fe1c9a45dc00d125121964c28a268a23079c3ba8c472306349c28881128d6702c405b8a9a8d13017ca4985371b724f14848442b885647aa2d2c363026e0804a16450b86d25abc1a443a1899e169428f423b847209ec11d43678f122bf21aad4f70b4e16b4359813083170d9c645841b031650ca199c0d108aa4d9c34e8ff48623205c51341eb97da0ba207cc0f90eea07ac59d833316b6252c6ec901113c218646d88ab1165222ec5a540f983d623441998b5d01f2002c6ec86230c3203441888b2881f32d741aa80f903d62344005894b0a16034446c88c110220dac9ef43558f162ca40f588d10666002c30c80d106232d2c40893fa81f307ac4688b3b01f2193c1998b5b06fa25347e38ffd0f162d7c9428b2883d71a245ae918516ca0ccc5ad81eb16c21f3407c800b0d122d743ba831101a22cec32e865b13fe2c544328acd074249bc30c862316962ca402187390ec632440478def10be0734405911d06a9219658a81eb16c20ccc5ad8b6500160c445d841eb8d122d743ba800b01a20ccc8d885eb159a2ac443286190c462d2c02181eb1c4e2b9c4bc8b1490cb1a245ae91b1159a17ac5b280eb00122b9c60e8b148d13002c0688b6516760ccc5ad89bf16c21e1c4aa85eb1b622ac456680b510ca2d2c30c800911be2c541b5868890cb002c0688b6506662d6c4df8b6112aa1e1c6d88acd0bd61cc42f188bf16523bec5ce87b910c922fe59d800b01a22d941998b5b137e2d842f58ab112aa1e1c6d888bbade22b32344c31515cd03e607c8b3a8c233a0406840f981f22ac43138f9b01f22ac42f58b6100160344313838106662d6c5b289bf1f4e2d721d0c5eb16c2002c068862706662d6ca56926f129623fc5ae40f981f22b341bb861116ca252c53683a111b22334344461181f22b343088b611143255475e461191ea0ccc5ad800b285d03e61998b5b016a228430686150c222ca45a5878b00163bec89280d1162a2d9418a8ae71e3e03ac4aa80f916b9228605a833316b622846fb8b28914322845b2878b1ba644945a548a1816a0ccc5ad88bb1ba6176c5a588a11e060df470683c316291de620a90c68a0f12145ff43338666141c4ac8b148a0f0fd453141138f0217f41bb81e72b8e235c02181131f8a37aca3583232b5a3b343958285094e2a444024403918a48fa1fac40316ca111c3c087790bfa141c566837703ce)) (q (ReplayFast.packedGroup 6 0x188c64a81491df656ac0c48ec3043622dc1378ab323122aa2137c21b2842002c47a815b2b922c5a10dc0e11572508458e41498c4623d4151826f141a3254154895902920ba476c821a85d3002c4f08a8e8437002c07c80d111a6086c4ae4149855223d4005826f141a0a8c07c80d11eea03843b989d314420522154c00b01a223d45068623192a0a8c07c865302b60ba456a82a9163901a645b806885d322dc32980688553002c308426fa6e623d47a782a301f2194c00580d11df60aa41378a8e85531e2c77d8f4f0c464144268802d188644e40758f791736449c35a868d0d220bcc4598f8102624ab47a996fa84df3a0460c41ebaaba4faa0c5d1b10a2105f6a1d90ac82f34ec426c93eb1ae6182a061c07f0dda030a0a4c8b7153d030e151800d1176535433a4091977a07aa00dc03d04de02440bc801b001603440c484011296030c563843f165e052493f8b2c8293252c97040c3801603440c484011f8605245518ac90c2a05f456585b50186321407c40c39f862a8c223894b061e199403f80c31b465a747678bbb02be05940c582a90da6526c32442a9ab2e1bd4343868b0c7a0e7a0c5cedf0c9619cc29f8bdb07822b020bec94b0c3223641a78fc3004a449400580d103121004476877506d653e49718c5f158105260c48149129610fc65c861900160c3c0e180d123564b8477241498016252c21f830f038603440c488ed088e0ddc46c8619010d006e0bc8091007a09bc0a4800b01a2062417b8fc3061e29743c090b9038646ac461900300362aba0a4c09102f200f4137817d03120ec416984471f863f2c0c4800b01a20c3c0c581c305523a548d588c129f22cb459f8b750292210a154c00b018603e40688401190a0aa459c877522490aa63ba9125164e1d8c5a88b272092210a0c5c18903160aa417483a30016034420088ed00fe3b9407c8d05190a31c45a742e983120bdc7e1800b21d62a9455785b505d201fc53f42e9801603444a588ed0eea26cc483867301f219947d98ede8553062c2238fc316720aa41d195fc8553002c068807f167e288407c418b801603444a591250c3223640c5836b15c623143ba8f252355062e4a5861911b20d3c17b8fc3004a002c06883b105a6100447690f706d6463c552417d812205e40c483b105a600f41878ab482f3024401e826f00160344187869d1d8a304422a81c30f7205f4154817882fb002c01e894b054603e4608869d04de03441758149031605f4005894b054603e418780d116860dac71688d9167e1864480418b861e070c595836b1c5a2364596860d09c234c20bec00b007a252c15180f918220524068817d15260dac71688d916d22884699417d92960c9476287b90d3a30446c086dd1d2a44dc71641498eb60dfa048c03d04de252c18780910d3a3b1460887b9029205f45878b1d16362c5c3b182ec82fb0a8c1ea818a82933b143dc869d182228a4187817902920b44174417995de2bb45748ae102fa2b8a0a4c00b01a2231415180f90d3a3044514817902922b4c5268ace8293304434e817900160344462894b054603e476287b91f8605241b98b0f15563cb4327837d1ba634c446c437392960c3c1b9875b0ec629b41be8b1c8293252c6088fc3162e05246998cac86e736045268e9518da2c6a0bcc5271621052658b8ab3124a3cb2048c03d04de252c0a48f4d007a09bc0a489f51dfa00f41378189029205e41b9800b1f8603440488f77159e2acc5a6892315d1024601e826f029205e47bb80908acb24841fd8daf068d024601e894b187a1834137800b13ea03e40688b2b169a0244271cc6d16d10dce8cf927923423ddc4668b4c82f327d407c90d909c6467c93c91a106e60f9477e8179234249e43ad919f07ca0dcc86c82e3119a1c04593904927ca2ce20bcc75b0c1a1c040bc8b272092271459c417980163b9c3ad860d017e0c3c0e180d1031223b47e1867714c2159436e87bb124215e46b580210a4a05e22bcc70111da1c2c490840f2ebd138e0c484e30a4f43641878b4312960df463688d90c32229a271c00b13ea03e42db8701061e436406888ed12960df463688d91d2a186477292cb0e020ba62bc8ad282933f0c4a58aa905d2052403f80c326ae2c4456283a321d50ba64a582e909c6237458b452591da1e5c3cc85270a4a090c120859b12e61954a6b459b91da28ac490867d144d138e4a5843f0b362c6a174cfc3061e2c74587804305d22c6c2718189158a0b4c00580f91552034458b80bf1b3e2c4405a86150c3a44945368b13069e19dc9359023163118763c08b168b370c3c58e8b0f09c71d8c3dd82ed8dba360458842e9958a2aa400580d1031223b44a590371d9e42dc6cf8b11162e43ac1748b19118231c2137d5cd007901de05a82ec807b01dc5068077007a187478c826e85db1d7436d84f71de2443c4b3907917f909be03b803d1df61e2c005885102b62e44579863f118a22545bd84d122720bb4627403d807a2d5c137819b0546002c5c8960115e601dc3118c95233a555a01ec0771df600f2270cdaf171500f60058b910d8a2d5c590800b01f22e4403b815b1366207457986a70d6200f21b6c13d074d0bb64058ce900790b364b38299144d01de1b682ed16ae0b34005859b00ee09bc5c88b89074624f45bd42ed8ca20bb21b6c5eb05db2d1c2cd80f90b6e) (ReplayFast.packedGroup 6 0x169c2d6895b1f3a4f2c4fb8187035632fc5f442598c2e0962137c61b035a1ae212cc4d10ede36947bc93eb10e5042677a81e7223e542c93b872b0f7215ac45895ad2b621294940847f08fa05740219283266a08f432581091f7a0b2c2be94d3101620ec13782591a122b8c86a8b4884df2bcc5858bb31721096605f8f072bea2b9c5d98afe849f2f0ca3542278046006a10acd390a2618aa0f5c2c92a5d066e9d09087228241920b0c37b1f21056e1ad85ad0b4e2c1457c414992a233541f48066822f3ccc76940f3abe2202c07987f70b5a0b2ca4f40f3abe22544070cc4d00cf0b2cb924057881249fa011c00d162201fc59f805700ce008a061c4050805019e0068b3b0016034403387851022030c571978320b65182061c8c12c69019e3c0800b01a20bdc00689552a1e17ac945912322e62a0c59c402380ae002c068800d167e230403f8b3b1622238447a8b3d1be61b6c0118ae320e618bc4d9402392aa002c06880230c1a188c30c8b2516723bf443e8d6480af002c068800d1d022c42024c7a925b900360068057022e012445781490c4e5a4c1bc80e10106236c0ad80c30dfa1bec37a80bd00fe51ac03382130a15030e11680f30016030c06841498092056c0b086f50292056c02481610dea08b400595f501a1058602b83770016034408b815b001a23d49e789c70c2a01fc07c85b700ae012445788b71c520ebc0b0831c82b70124376807f01f2364402488af2b46015a024c04912b23dcc024895902b6172402b91a1169a045c5b689590016034407c8a2109c5056e02b8049001a4684b498117001603440ad80f91dfa194cab888b72bea1f346e48b3082b72964024c057009218640ad80f924de01fa0adc65300ae045c02481eb11ea002c0ad88b71c52567c1d78ddb29824faa024c1eb022e002c068804916a62d340cd87cd018757d407c404983d6045c00688b7009203845b68b312ae2127c0cd878528ed012602b804906c20b8c0f5821507f60d1c06580c30016034400688b7044e183c3e18b2a844f002c91b80d0833701240f5819a842b002c068804903d63214061c19b01f1019e07c8653001623d40ad80d11d12030a024c21500163b9c0f588f502b6034403380f90ca61c6c0248677116a246a033c1eb01e60a8c005871900fe3b9c0f58117001a23d40ad80d100ce202c48d867304371dd405786890d81019e0058ee711ea056c03380d0842b002c08b80e10f4d07ae08b8057001a23d408941c3915a52120b0c0ab249d052e098868d2969045e45080568187355c9cd40918346038c09040878262169c34695e280d3031c0bb405780ae564c0344057801a015c02180690186002c06888b711ea066c04880f9138e4f3c54785b7016a1854927405780d2030c00688f50016056c068862700ae25540708083033603ac07c89d30ca62884553406980d225644f5806912b2030c00580d111ea021c1be8c6d11b201fc547861901f2234c4e98653102a28846f04087818601a40068e26810b155c2eb4069801a002c0688069010a255404391d10c32086c07c807f0dea1db4807882920663eb410a95c3190630a49f340878bd6021604380c311ea002c0ad80d1116e375c08b82a30109045e00680c300d2021c08b80830c4e23d4005815b01a20e047d38ee900fe1f6a08bc8f50016375c0ad80d1144a052c03f82a30dea0624971871902c2231419681171789058657487cd1e1d052e47a800b02b6034445b8084822f202c0f680ae810f030c56788f50016021c6eb87cd116e219c1518e3b0311021e4aa82f5010e202c4aa8069001a002c06891d10f0e186410d80f900fe0a8c7d990330dea0cf47d68317022e09641278e82810f002c0688ac1118a227c47a815b123101a6034800d11ea002c0ad80d102c2020c0a5808682c317ac034c0c300160344034821b029101a60618619242201a4329814981e603e2034c8f50016375c0ad806901a1030e47a800b116e030c07c86530292070c30c950f1eee375c1138161029200340e186192a1e020c7bb8bc1018603e4329800b116e07acafb416191ea070c30c950f001605247bb8dd71e8e00342fe87811782030c07c86ed1ef23f840b0874d04de17ec991911484df194c45b82279aba5b220f5c6192a1e002c37780a110ae141c33c41c38292030c07c800b01a23ddcbdf821a82931e040a4861928c105267c285cd018603e432985b7001a002c06888b702922b1c5658aa30c2a19dc5fa8e3109221ee433a92f0829303e432980b32c7d030e03f8767001a030c47a8f771f6605240e18e9103d6089c07586bd2abd089e00580d1118a3b9c560822704dd07ae00597831872186477341c380162554891928b1dcd05267bb82a3031201fc006800b01a205244aa928b201e05844058eea82c31bb43b39463202a083c032414985463ddc0c4800d018601fc47a800b02b603440e18d892356353a006c8f50016056c068862302922954a8790e91e32058407c807f10a23b9c03386ed1016052ca31800d041e4c2a0b0c8f50c46002c0a490e92a1e325478c8dd701a246743bf88b70c5a194c10d8f1b2bee38c46ae87b92d9207ac0b0426f913a231494f421b8c5a086c5628acb15462584560421b8436473c554421b8ca602cc6e98b12829328343118c950292062477d821b159e2b540d78ac48437))) (q (q (ReplayFast.packedGroup 6 0x1c66004943e8e2f0024a9c438d80120e3237fc00929451a7600494ce8c83002482946338012350a315c0091aa5189e0048a128c47002458f461980122e022ffc00915e117ae0048b868b570024599450d80122d52275c0090c55124e0048b44887f002456b442980122aea201c00916f10db60048b6e862f00245c94261846e0dec021404980921d3a113c82b128624b404a800904c220ac4a182db044e558c5bc802980521bd47398195153a32fc152921f13ba1214a0542619056250c1138261062e4da47d2836c873b1e249ae43778f120104312929686db3a941b64373825225c21b6c009005203e4ac480d1294623545aa8e6316dd0d860048af1073a2c7a199c00915e24f245aa43179056250c349892a85b7250c4158428854700245998b4514922dba130c9430dde20ac3ef87af005251e42d3922f04c2143409884350c6509864a1882b1259091e06888fa844f250c471421b953a5d92107c0092acd062e04a807f005200242758b8083131bc4240872c81a3002406880f911ca2e320b3c20f0e5104f6179836c82271ec42d587ae81fb2a7479140eb92d2273a068c00900522e34470843a80ff00245c6403d907204c2011c68f06c60b2c2138a811a32190415c401b80821e2401485af0c4a2a7436a86cd0a42059c2b48670801b080409b86ed1aa10026011895918da0022005c71b0e31002603f803d0c32002400d88f50016008c4ac88551ee60032004c317004600245a1403d862e2cfc07c800b01a20c5c59c803d00463e546009458807b00f418b8b24807b3bec011400d807a00346f94083805203e2012c12d0715008e00d800d11ea002c068802303122c44200802515920ddc04191b10eea062c9378a010c32188c80191ab0dfe202c5c7887d0dea086a041c01b001a002c068807f01f2569c00d800d11ea002c90895c71be5009600d800d1622002c0688227004a2d0c0418aad0c4e5ef48c98b3c8107006c0118189001603443ba83b7080203ec1ab844b089a0ac4041836101d6336c6de408386ae270c07e8314804b006c0118189001603440068b112b2617ac1b09799155a270c24983148047009400d800d1622300400d800d0106044c011836105463bf459f8efb152d02be0dd826081432194123402594c6006c0898361080a00344898083004a56da011c0a101060c5c4d4800b0036186401188f5159241346f940a1814226a452e843e8143020c0898a5d26aa00f4006837281070c5c00d800b02260d844d48b1101a2101446282a301061db4891887d0dfd020e089836113522c4420288c5004a235c5a04025803600344d480af01421bbc00d800d00160344151833301f2044c1b08b11080a100c0128c9513e22a0c4468b38804b044c1b082a301f2100c05780a1027a1d9c37785ff01063de416d8c070e2e00922ffc11306c20a8c07c800b01a2101400d800d2831100e00580d1080a006c00695a6827b1bbc41487df12aa3c046f3813c814302bc05086ef003600344d48ecd06e502be00d800d0d3a002c4d480af1be6008c4aa8ebd159102be08983610016034400d800d13522c4420288c505460ccc37a85ff1592100c0f68e5f015d17fe00d800d1352044c1b0800b01a22c4420282a301f24f441bb85ff283117362c885850d9d0bc637e82f086e7008c564436b80f601e45d141c581460d32089c3732b26044c01e800d135207141b5800b1be603ac3ba900b0b9a336a089c03d001a26a40e294612f0600f4006862312aa1d740898ac88ebb1e04a30978306d6173431189550046010c805454d83122c220f9cf3f0f6a1ec4221858b0c6d06d637e8c44800307cc0da80010a9904f6a6a87ae822b0bac6c78bd90df21bdc2c680ed28060d32054c0e701524fac77194051b4d02a607382eb204e182c26b9405204a0d347718115015204f482b474185ae000a38dd2532159024e90b80928e3324ec9298cc718ed1b7637a82011f2e2c145f09007018a03bca0d9434863f24ec96290db063d0a5614a84188d8b290c5e245f5928a17d475590ac8beb251492a85f48d83136451c46b986b63aa235ad3eb0d630974a6f46a785c61bd49e893eb040e09747cb86368d13095476946798b2e204c42e4675a8ce180a328ca7327c118fe2d786172969153e4be89ed0a9d18be1e1840305a225ea310c36505d627ca30ec86910d6256c3fb8cd5189a19bc0d584710da6185615681950b2204c2308c95b1eca53722fec2cb148117ee2d7877b110117264ad85c9189a19b42d687f70da6118c44345c992b617242fd8cd510f23d022fdc5ad12b64c94a6e887f2d9917264ad81171222491c66a45ab84b609542d581310a624d445b9459b8ace5562087c953189a3e2423681ab021d15f620e8e9a8af30b2c91245278fae25ca288cda71ae641b2285c9470852504c8d988450261138e208897d14bd138653780e727d646bc31a93e088ff0b2c25144678f06079c127950b1d19027e49c90bb08ce027c4978847153903e607c8b6285e30bc4b984455a62a13449f5860a887f003401e43c1a9c64d0a1d1c42308e10d0e1a192ae82130dbc084439f8f6a1ec4b20858b25450e060ed876b26090dfe414888486fb064c3a043798db61c5414b8bfc86e723d400d436195c60c5e006801a861f0b8c5ec42f5900243fa176c0bf11f10ba64f489748553) (ReplayFast.packedGroup 6 0x79c539903908061e143718a77181a020a53bc6230c32100c1fe927f087529ce2ff854d0c460ff430c895d0bd601fca61843b0eda469a52dd039137d26760ea899d14b529be8ab8402846f256c033877d05962b940218ca3055608da536c76515d5299e74c850c94c71e14455493382f224ca530c6ed0ed61bcca5e8201172e1c9c422847d180a10dc0628a5f806a0d32516c6310c8e157c2c149f585e604c46528a2d13e92976883842894b325343224a558402566a130c2cb04c2507a520c76b0dda1d3c3b68a378a0608045e780ef200d28be3b687811cf928ae2ff878121a928a60f680c285831dac376883503fe0b043ab8885066e1c9a1d4c77d1116328c44182ad054e0ea41d2813b115e352c2e247f5858e1fd2512c3af0762413c21f46398b860bac6c78e110c725bec5d189d32ac218c426689a4943b49fc30c4a19978a17fa379c6f31d75028614980a0942f40c42ff4a13a4621432506c6ed0ed63dba502cc850a190f0e1d783c3121e01fa500c14301f127fe8d5854c93f331cc2a649f582860eb24f8c5c322f127b672189be93d7469c2f549e98316153231cc1430c722ed24f1cfbf2df602ba4f0c079015e03324eec3db191a0574a9d49d992a25ba24ebd40f19821dc41008c9901de092c652890101d9274e34d8697026119a648589090cd231324e7c1250e35271e51b88aa938b46ac31149bfa4fe100a4dbc64529d603e24dac6f92bc126a694a8402932f10fc1a784890ecd00964748793004a290a4c3c867115505f6260902082f310dc422817d02f11eee30c85eb0f760db24bfc93918fd25ee3dc82dc92cf028c1a449618df233e2499c17d225624cc9a38a1d0261257630c87bd0bd5256645d80fc92af1da43768bb8805320ec49c944b00524832282c97d13dd0f063c18726823b0dec23a816902390c7665f83c081e703cc490400d8ede0b8c1a4834527260d040c88d7502620c742168505001a1fdca88455390be154c431400d86ba5484006850526e2018c40383ed12811b063b882010d81238630b86350262133456f47338352199c36745198c6a1942025c6250082146488d85a90b4627649d086368057012c015472391c2261a2b6c35b0ad9119626b8464861b227c18647178b6e1c5a218c05d0e45044e0da811286830cec1a0409f8862027a352c05d0e6518b631686a48ce318b433840118c5a0042325c62d1f25051e31681468a8f18b42a345458c5a15122a0c62d0a8103e632580f88c8b191407c46478c8e03e24aad63d01f1050e0a180f8827304e407c45398a7203e2335c66b01f118ee31d80f8826b04d407c413b827603e20a0c14101f1190e32180f88c7b18f407c46398c7203e2299c53301f119a633480f88d371a6c07c468b8d1603e2343c68701f11a1634280f88ccf199c07c46658cca03e2331c66301f114f629e80f88d2f1a5c07c452f8a5e03e229fc53f01f114de29b80f8929b565c07c45c38b8603e2365c8f501a22ec2123c8f5048d155647a80d11c1d00ae2aa802a8adb0b8c36542cd91d60b32283c4150ad9119637d850688c3118423244ad91d212b227bc8c109ed022e461808a861b250c628402180420c3238bc717249d252e4ad8ba4927f017c71b471f91da1c7a462c6ef2619037e06280de8e470a14391459f88fa167a359c7731b1119e646290728b8b1df4a5043438ec219e21a0c3410685007600e86b28a931dec4ab44db8b8a136a066ce6b0a91006600c80cc927b23044fc436791d6259a1afc35f06cd24b645695b89257008453b401f803e299a494c6251e4d248e21193088c432c14310409fa4c2027a1d0c76f07410b9e37982e68b4b1ddc2d2491f86ba278a480c6f7286923fe4628e6891f725144da463785d618da0fbc07903ed238e1ad8b0291bf20cc561427fa4ca09fa46ec7691951172e37985ca91b7185c48f48d992a62df2263c939098d235e4198fde91ab1bd47cb48d386ba542a241c55d090522464a2889091a31e0c68f48cd86de2f2a281c76b0a0523263c4937e917b1bcc98f42bb80c20aea45dc6f51e7922d645e8cf48c2b0da430a446786ea119a453c83126850e4649c839091431be498a489f926e2faa44eccd514310b7637682dc866f11f419b4187830e3d0a44ac4a52235223653793eb145d193602086250122193243fd4e30911193610080410c9918560738a6f27d61852152c0410eee0a92324c64901f1193609b8777279a0a94bd9938e8c2b08049e6834b115e031426b94350c2a182a318c64d01f116060fc834a854b080409b8631047647cc77741c781ce29bc9f593e1145e18d40fe81c710fe0a9415688af018a12143db401b8f124dfc4a1801a89131dc41008d6128c6322424488af01bd140630585810a02137243fc0e706d20d2243ec403252a1862439c6f10de603b2004c00920f50856004821490d70024b18418f8012063a433c00911a90116004804490cb00245db48518012426a425c009244d210e00494d090570024a12481580124562409c0091ba914ee004853a812f002404b47db80122f223e1c0092a81029600480a48f4f0024a5c4797801243ca3c5c00920391e1e00497848f0b00244254781801253223bfc00929c91dd60048f0c8ee70024854476d801255ea3b3c00929751d8e004950c8ebb00247f9474f8012548a38dc0092ae5)) (q (ReplayFast.packedGroup 6 0x441c24946b780ca1ee44ad8a7f13a2295c09882c311161adca3f4a7f8b4e16444404a5792b61a545fc8ae493a31bb4508846903261f2610090068f2b1d943bd84031aca16aa2fec58b0c8906ee4ad85fc829f1ee44ec80650f2e27640c582eb12b643b43be82cb1246328a061c765142102660a3809880cb019406181bb1dea053a1c7c6630cce2bdc3ca414f818601940a781bb148a01fc4ae87b9071e198c33393a500c60b243be879592b63e34445857d2d990e3e2ff843f029e020c21d80c300ca06ec522807f071e18644ae84930f721f241fd879514ae274421444dfa9aa137a52dc95b02821a2c0d286470b86210a52bc95b035a27ac52b81310d16271c36985ad2749295e31485ab035a256c16196610b5a440c66b96030c361d6c20189edad2214324f5c5a70d0e1b4a3cac14f010610ec2ff87c9082e105421f80c300ca06ec522807f12ba186431387b9075e0f2c57d897d0ae21e524e3c1410d16229e1d388b10c8d1e564ad88a70f2a04c2453c08305860b041d447c9818606ec0a78a4500fe020c21d838f0c321db473e455d887e256c2ff83530efa0b2c2148f8d0afa144a1d5c6e9114d06ee061814f00ca1ee43cb87bb0cca2762061c619029e020c21d88e90eda124c05f85ff0f72188c0dd843f10d60b44061879706da21443dd86650f8a1f1c4a78911075e17b4168862712e22a0c4e340c38bfe06ec435814f01061e0430c843b0eda019424980bf0e02030c03f926113d5030e21f82d10c4623a431387cb0f921dfc0618315208a479c05b8a568377053c041878108761db403287b908861e5c03f895d0376198c333806303d240e40048f82837706ec3dc8065029e110c03f895d0f2e020c3c0843b24f627b41d580830f021db421d86190aba129c52d814303c240e40048e7c94b70b9404183ad01f21924456894d19260784a8249eda4f6020c21d839b0756157407c8649115a2534345868703c20704a8143ab93da18620ddc7b900ca053c221807f12ba1e5c172808314b606ec1d280cd075632ac173813b0286018c29985ad094e15ba0ddca5b0f7201940a7844300fe25743cb82e514fe40e472181bb13c604ec675814294ff053c04187810c3226fc21d4a5b8f7201940a7844300fe257404187970f02186421d81e914b5110e33280fe829f019430c87b9029e01fc53f84430bd62d6421d876d151f1e048d3444380ca053c930807e84e709cc15e844294ff01940a7807f0f720f544a9890a94db56fc0984a4b815a16aa4cec5af1c951e4629d85da8dd70f2c05b917a871f25744ad822d0c32189c3dc880b00121d945088883110205c416485ad1486018c0a68afa846f01c457d414f829e10ec11684930b6e17fc30c87b9046e00243c882dd0cf210fa11bc38f0a1a2574116877d029e1db421d80650f7208dc37682c119f604c437587958efa256c16581a519ae54ba11bc95d045a1df40a780650f721e544ad82cb1a72335c65193a52b7e08dc0d5948e8f2b1db421d86eb8f023e0a1c7c95d045a053c3b6843b0926186447780650bfe19dc3ca838f08061bac21f8ef50f022482375c6770ca616dc3d58dd31242188c21483fb0a250e3e3b685ff0f720b7421f82d10926194c3e487cb0b6e23bc05f87b9208a22ac375801d071d1e560a7876d0876124c11685b70c3223bc05f85ff0f7200243c882dd0d8b37d421f414f92ba0254032c493017e18643dc857f10ce01944ce8a4b0f2e053c0418a6d0b6e29fa0a7c619149601fc3e487cb10ce15342bf8493017e17fc313843b0eda103c174876d0876292c03f8797133a0194433854d0afe17fc30c8a8f153640ec3ca87b90eca28440b88627029d0e3e24980bf0bbe1244721414f881e0e3c1c3814f0d8a2bea54dc54d0bfe10ec20789bf0c312a5e9e585ad2bc52a3e24985ff08761db4525807f0f2e267403288670f722a5c2da850d0d0a16cc4ad8a8f0c62191c331866700c61214164860b0c06347430d86bb21f25df487f4a8f8b6a143434285b312b617fc547805f0356199c36886450c361214b344a8f8a9a103c54792d9087e182c6778110952f124c2da850d0b661534207857f075e4154342854d081e18c432386632796121421f8a918c162a443014a9386a610a2548c61b01962fdc2144485890a429a547c54d024a539a525c065133a256c433857f092602fc3dc8a4b10a229cc605866894e71db42fa86fe87cf0f9c90e4a4b948a01924cec0650f762574522807e914f1bac00e42e98b6e411445586eb0f2a292c1c740658a9a17fc30c87b90c460ff4539886b00ca1eec4ae85eb00fe1f043df88a705d2469c21d42e9914e1c042a6843f076217fc1fe8493017e189c18684031c9a326c05b81ef05d23812453c76d0f0a0c36506921c80cb29cc435843f0bfe153431183fd092602fc30c87b9061a1e5c03f87011516250c4ce87850dfe20c43768765114e41ac9b58883041a01924cec7cb0e020ec42ff83fd0c4e48fc0f688a7080607bc72680b7133a38f2545c07f0c4617fc21d927f0c5d0c363dc894f061a19944844a83839e3812186c8670afe124c05f86190b6e0c3453fc4030f0a3b1a186c4930b6e219c2bf80bf061a1db4455854d0c4629cc21f83b10bfe0ff4433857f0c3229de3ca838694e729cc3cb8ca10f7529ce2ff854d10ce124c05f86190f72) (q (ReplayFast.packedGroup 6 0x2bec14c85190a750a66313824d13ca10a405b82ef087d09362db86e311d222ac05685d7036e3634274873c8413207428640b9804a169c03287b91286227c41b94790f2d009601286a90d5619cc01186230c321ee405c86850d1e18d434888ef0876082476982bd110e202ca7187630531082621d80650c321e5c0a789a88173009403282c70172227c54e88310f2e08249a140b98c3201940118623004a19cc05f824d11de0b1c249850d0b6a1aa4355864f0f7210ec3a7862d02e206540c080b910a23ee4930854d08020b4c17082df087e4964490838d1016208440f8881008a1dbc25b85aa8303186447780bf0046188c0c0807e849b193c041866510e210ec3a7824c858f02fc01286a90d5619cc32780230c46019434e82c701061994438824d08750b1e30c84030d3a124c28686730046188c3dc88ef04f610ec316800917f222047ed85ab0ef61e5c14cd2612e06153213dc4930b6a19cc03287b9113e2a743cb88390bf64be42d54025804a10ec4a18065086e24ba042c06100ba19c2012c085004a02e403f80d10a1a02fc32780230c46019419286190302198c4388e811c5e31cc21f83af252215340f484ff2b1a0c6c5389142849b01fc4898c730a9a0bac27f9143028204c412682bd1056202c0048209055d060646186270cee38bc1e38afb053212b205cc4930a1a16d405f80230c46019430c889f129e199490d843b0e9e23bc2a68401194210fc1d882d314ee3ee2012c493010a14342da80bf0c9e008c31180650c32189c3cb836d10a2227c33287c50f8e10ec3a788ef0cee3ee4930854d08020b4c17082df12421e4c410881f01720e2c0128372817316d41da8a7b12ea24ac51389890bbe060405c4085892602fc011862300ca186431387b9010a1e5c1b6889f0cca19b43e287c7087623bc2a281870ec64984650854d087e1004133c2d305d108561638886840716ac29d8d3a830f124c33285b71da6253c05f864f04b20294ace8117018a061c9f0853b0bad061e45693eb1216081c1409672822f005437b84d727d6123a042c0650f72045c7698085141a04c40778ed3129e227c42985fb030e221c35d8a870c12121c26e418784fa3f9a042c065113e10ec0118623129e486c2a684011da6099c24986650b6e186447788f50e0202fc327885500f20a240a787630012061c3068084830f227c03c814f0ec60a2421d8ed30cca253c32787b9030e4f8407388b127d6080c304957f066e509a0c3c623129e486c2a6840104ce124c2db88f50e0202fc42a94b50b5e14ec042c9210cf619f44b489cb010a1f7208bc0650926008c31186190f72034403f818710e20854098814f0512045c21d87630012189c48b82378cf619f44be823684070d3410182ab053a4fac30286bd0d76221a10ac065004602fc32780ef00fe186442582eb09fe0d1c717835d0efd061e327806100ba3524338818701de2a1c30586bd0d76185c10a876509ae222c69a827b0e5d08560418bf928f1061e03f80bf0c3204c442582eb09fe0934a5f83a4829f1bb43b28bce822f10dc50140238046124a061cbab0a19008e356895b00ca1ee40c38023122201fc06186d302b6169c21f8b0508de0d3c1b28429029e441c2a640c3830e1ee44ad802312221e5c3568065034a030c08b84270846116c3be8ca2822f06ac4ad81170d9a117c10a41178356256c2d6806305924522011c1870046045c4ad8cae822f008c76982c90cca16dc032864f030e02fc356895b08e2362c23a8b05087e0d942d384290daa02d49114023830e01943dc87970046045c3b28a11160a06949d340238f2e061c356895b00ca1ee431085ab0d6e008c3be82cb1116328c36183a28d6f100c286860f0f2a1df435b48718cc6199c031479592b616b42d386c3160a11c4164887100c62c1c3338f9508751ade4ad92488c431ee469c43138a3e163c94b41878d5a01943dc8313030e41d43cb816d08bd17f6926843e88bf19441b1877d1a7206ec0218f7b00c5061e0328313030e117c2fe86ed146d17f622f83130d5a256c03287b9004619441b182cb0b9334e402197b31945008e4ad802288bf1df40c3c06506261ab44ad87b90f2e0db444f83d507ca3134308857f0a9a10fc2d681a5035a061c22f84630d9a172430b94e30086100c3b184f518e24e249f585b7046617f495143138d5a256c3dc83130b4e1adc31087750da61e5cb76818708c6313466c85c9294a162c2b746b78f720c4c35b877d20ea1e5a35bc95b05963e3208bc5a712b61ee4419811711021d943cb43138a1a124c2da83128ad30694a71431380ca224428686ad00ca1ee4189843f07ca056c9e587970c4215a43069487071918864ad86d30eea118c72545698876256c33185690cee390c3ca8cd711020b0c4294313887614343568065062615349d28621085224940a746218b5a256c31081ad1a22100c36985ab1fb6198a189c2f70a1a0ebc0328b050d5a256c3dc838305a61adc3cb8313085206b41b283390d3e0b2409883f701c63db40cb43138efa0c4a35bc95b189a16b433682150d991ab603286190f721adc3cb836d10a2227c21d88e91942124c21f8a570a1a1d3c2da86ad07aa4b2c2a646ad92b6244476986ad0d52045c1648591160a11c252bc95b0c6a108c1618a572656244252bc95b23f51ade3be86b693a3) (ReplayFast.packedGroup 6 0x1534175834d01de21cc09882571b1d02b6512957880af0094032895d00fe00e421d86190f760fec7508057015a26fa0b3c1e706ba277a056c6ed0eb235cc6d3908d20d9028e3c186f327d6181c4398f1701d9015e01c83fb0876015c26889be80af12d401c843b0bd616ac5e994bd080500e621b93c0804b019401c81b9042a124c012894302cd009601c843b00121ee40328023004a028c6c287630372186410a8403036e015c03280230c46009401c8403014602b43dc8d8501a206e421d876300120822110c6170b55082630c91ab1232245c2a683fb0af60bac39e81ed069a21cc45941b7887601fc3e580d1041216dc45b93e108521b8c31388ab04422a1c30181b70262133452542218ca622dc313860d0c2e09342d5420980fe10ec31180d10c4e0a2411b8208842b100c30c86730d1e082694a843a837306e4104843a837306e401c850d0806250c13d4209807206e4339887c837300e430c87b9004600946c286230372250c24984030a1a10ec93f843b0812101c03f80d10c4e082457d907712f9082603f80d100e106e601c87b900ca008c01280a3015a06e42a6820902ce10ea104c69d0c46071600491aa83731a742868d850806062c21d80090372207430c8647027619142d584bf29aa381c3ad872f03ca076c0318533030106e621d80090b5e1dec2fd86d30d9a222c5fc862505425b9c098858b103a19220c0c1430c8d059e4978433106e10da061ccbb087502b60568796815f10fc2a682d321ee124a051c0250f7236143cb86190f7200e403281810876002401180c301460a6c05740a381861ee4011802500ca060430c8039087600243b188ad0806169c05181670e521cb4436877b0b5601f437194d50e6a5a4425a850d0c6a164a0b3c0650072060421d800903b625349f58208814706046c2807f0876002430c88e9115a1d6c393848102ce1bcc0514167915a1d6c39481810ec610ec3118167037232c44a6843f030b473c2494167830210ec4588f990699030e3dc8023004a01940c086191b0a01fc3e58039087600243b188b1115a100c0c280af01861d6c39487271946120410681db0442259a061c5a70302361403f843b11d222b465986d30d9a183406185ab0ef60b1c2fd8625017e124c393850d0b165b9c24892ef0c91030e37180c30c1a189c2e1861b017e124c2148653049902be3dc8065030210ec45888ad0072100c30c8167015d06160c08763087607142014167826206540c98347069a07b46c6875b02cd02be01c8065030210ec004861911d21d8c4588403004a008c31187b9042a253c14d8131053a0aac3ad887b0ef646ac2a680af2922411c1a640af916202bc0c4858d03820d3407188b1030a0d3436780ef09d50c6671484928557060421d88b1115a1ca405789c50a9a2784a48828107460ed214ec1811f3210ea14dc1810ec610ec311829b085a27fa14dc18108761d8c20186e30c460a6c2d591ab0a9a095c28684bf0f5a253c45888ad0e520c6415382ab053a18da18cc8ad0e4e12049ed85ad09550a761d683450632451214dc8b1115a16bc3bd872709020df4442829b053a0cda1bec8b1054e0aac19bc34d0b96028a10ac03900ca060421d80090ec6100c01186190f7208540e2c337038a16ac2d7877b2d1217ea0e2c6e30c4646ac2a682570a1a22c44568bab0eb61ca4393899f03b612040e2425791624fac12b85ca866f0604abb843a842b060421d80090c3223a43b181311f3206043be88b1115a328c3948727090208340ed8a5e8303250c8d194f3086e429201cc7b9015a1e5c03286ed0eca08541f888311c8600e421d807b004a0cdc45881810e9a061422d954f17a213ec1be84690d9d116e34885f70d9d060624987b900ca02b43cb86ed0eca01fc3aa8da517be06044a643378f72019405687970dda390c5cb847d137500e605687b900ca1e5c1008039066e390a1fcc0ef0d22386c305859f0da10fc6376920283030604286437d88fa0cdc3a684ab069a13ec1be43d78eca1bb4a71936b2602343488041818ca606021dac07b07e20fe417584ff27690e8e18c8346842b538c90140b9a1ee10a2056c7b91b0a00963dc80250b4e02b44a78ed3017220cc10a42e997aa143205cc0ad0cca124c2db80bf1da6186405c843b11d2100c3b186e324c2153417483eb07173a4c21f42e98f7202b44a7890a853323a4b8140ad817210ec01280650f2e0a6400480ad0d0e1a341044299906652f20f4c75b197502b630c80650046009405c84030ec610ec00482990d7a0ba42d586e300fe1f2c474807d0c4e02fc24981e90b6e22ac7ed850d036e02b428c8428836f06c40db93eb1e921cf20f4c619004600942b880b90876100c249864f0ec6002405f884b0f2e0194331887107160f5c0f486390eb627b21c5c07f0876188c313843f10563e0c20384090d0625f430790a315f50ba605c80230f2e0ba403243739ba610a20f4c64f03d20f5c31c89c92b1a143424880ab0b6a177a174c64f017e212c2a4807f0876188c740843e85331b8c21d85a70f72124c14c850d05d216ac40e855910e10ba63078bab1f2a1d6c73d8870853310ec2b882c70b560a6402bc5e300fe10ec311882b1f06015c2038682858f01ec5ee80e70c7d0a662b8807d09ca189c311807f0f96124c05f864f06ce49fc1fd840712fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c2ff843f06a610a40d6805d042e10ec3b685eb055e034403f832908d601e4a69810b0c3618d415593f50341042e286810b178a20742a68667138d042e40884030ed6202c28686ef0216103c48a854d21a604f47de94630996553c106872a8217246c64286730cce04d4323816f032e2534085838086531ee4163c57d0563377c2a642af8bfe10fc1a9842900ba21ac1a78c6f0ff60fa415789530cde5c9415f8131264e0644a9685b0855f21ac3fd834f021d0aae072829b8c3e3e7a10bc86b05361fc410b429b90d6017491c834f05360b2c3f9894528710a6e435805d247217fc21f835308520d3c14d42a1908e430214dc1ad128e11cc13f82bf02622a74ba686d3046f159c2d8405d8f7217fc435829b00ba020c05f843f06a610a410b80d100fe1a4c0d689470452124c32982371262108413dce210a9908de34988410b0a5eec3694229858a0a14b92421798de0fa40c74173808201f401684cd0c3e05cc28f82b10b2a2182108cc7b0805046602087830b4618947be8fef1ea901763b6843b053617fc435834f0bd610fc1a98429035a0174637915f00fe18645c781191092100c97a821100c65eec2d085611836164c2d584b51fa508463b68061058a099c7c1411988760a6c8af8b8f18de034443585ff087e0d4c21481ad0eda0d3c08c8061058a099c48c4119a2be1864637829b10d617fc21f8353085206b42f5876d087601f41a780632f7616842b0856b25ea1b3c30d86ed0ed617ac3b6850d240e1924a468f3502321cac108959a82c340044a6405d90d617fc21f8353085206b414d85eb0eda10ec03d87b9069e017c02e8161148a201403f82290a1a085c94e860d0462100c3b5823707020ca491b82248463288439186670d0e14f413d42178562010411882170b560a84201876123210a863778514845321ac522807f01a217fc21f835308521db421d861b0452100c408891907f6103c2a693a51e3a089414ed5f5092508a63b584d9174d05862ff843f06a610a4435822912a60fa40b04229869e21ac2ff805f087e0d4c21481ad0876099c02e829b0bd61db406888050452491414e4229869e21ac2ff805f087e0d4c21481ad0876099c3b68229053a08de2868237190a1a1a11bc83d0a1a1bbc2ff843f06a610a41508625046d0a8641e850d0dde21ac2ff843f06a610a40d6807b069e4a740208237990a08da114c68d053a20f4114429d994e100a14dc5ff10d60d3c165877d087e0d4c4a5842884f7192409d854c84cf0fec207846b274a153201ec94505964a3c7c6803c84cb14f43d742578dda33ea126c0630276191a11bc049067a29444a688710c8908a63b5861b14d2518c0fd93eb118d0896438894d043b14f410cc6870c89082630d8f7883d314dc32241e592b631341f483d519aa41d42d69599284e4f8c308412180f201f476b40ad8596578c30d85ad0c0a1b4408e8c4d1a91029e09082190da101a6550806880cb254c76986d680af04ec07c402589261ee403280250f76257403f86190bd6015c28685b5015a029c34e81e5087607a427f82090a99085633b829884132914104862283d31ee403280250f76257403f86190bd6015c28685b5014e1a740f28a450c4610ec201880d0dc607a4332890f041215349d08215246216aa10ac8e9095216a42b785230a66084c11f879e84270bac1d688bd02850826201880d0d3a46aa0f4c7b9004a1eec4ae807f0c3217ac02b850d0b6a029c34e81e50876100c406881c83cb186420186e3017e020c5ac822f298623bc1c540a78f72019401287bb12ba01fc02b80ad014e06e63768b970ed6553c39340af8cca030c07c88b3121e1a2ca7e40a78dda255c3b488e70876345c39484a9094a2e3c25a80c5014e1bcc057894d116502be4ab874f0876143433b80af12a62c14a6e8ed3204208740d6838c815f15343a789c50875029e0628d8f09fe4e8448783a713c21994337864b014d02b601280af08762e3c02b80ad0f76257403f81b90b4614340f2881d0cc907962a687b9121e4e84254976f103a14ba0dcc025015e10ec5c780570e9e257403f81b90f7502be0568057017e186401285eb0f7e1f043dd895d00fe189c3dc808316b21a4c11794c3127224bc4ab88ef087e0fec34e8266815b1ee403280250f7601f42f58057015e02b20dcca451389030e3328a58815f1bb4530876b14a902b628685ab0c3248c42014057804a1eec4ae807f0bd6019430c87b900ae1a340569561172e22342018429101a028c0618d8f0c06182c2a681b908761d8c42480af29aa1cb40ed81e501da3b4c29694dd138906e672893c0815f00944ae807f0f7221242c986c70b421aec48894dd075e454c057862281871a349f5801503b61cb4a6a8d351c36158c90994a6815b12d426c858f099a0e442f585ab08061d840614057804a1eec4ae807f00ca1ee401c8057015a06e40f4873f1a82212426e8c3f002a121c3968229044a084c0f28d8f0696099407782af026107a66a09286836f5a7c0db41b98072186430b84c9018a07a40dc88ad10e62a1c821834c83d3134420184b503d210ea0dcc0c511661bcc9f540ad8f72019401287bb015a028e30b80a2815b015c012806512ba01fc3dd85eb0c3200e421d888d015a291431141b7af520d1a056c5ab172e100c3b084291b1a07b40b3843f015a) (ReplayFast.packedGroup 6 0xb44526836c855f1bb4723424981ee014443582ab07ce06fa07bc2af10d62dac2f582af01ee21ac2d586190842142c8948a13080507c6210912881ef0abc43580f7170a1c6207bc2b706da01fc21f854d055e020c06885ab0bd617fc31380510f0a100c3b082c5004a1f4c3ea87bd0dde03dc0f8880b0f6208fc9d741f18a9a0ee41688f21275e539c1248293064e10344c290b5144d04a679087370e6a07c426240f78ec204b4094812f12e625d407b8f2100061b9425c8734858b1f0c03f42b780fe10fc2a6963b0bd50abe03f95870bd617fc21f8051055621ac21d82b710162e3c408840306fa0b141b682af0c36085c18182b18c3606d490793eb00dd0abe2d5807f0bd61f3428682af063e0ac2162c6f50ed60b121bec6f50eb62054162c7af29aa1bd439342b78eda10ec2d585eb00a20adc162875b0ec22054201807f01a232cc327832906a7194c24943298dda058432294d50e4d0b1615b807f01a217ac21f82c521861db421d82ab10d601fc068862700a217fc1a78779178a15341c08353065225cc32e849286a70e04313844706fa0d4a1c0c65b09250df632c885d068e00921a9c96510c50b163b6843b00fe561c2f585ff087e0db43e6885d00fe1f3406885ab0c4e166416288f9079625cc194c779122e28fc48c42c580fe034486142b780fe561c06885ab0bd60adc1628e1d06d90b16ac3807f087617ac162885b1c610b162f5843b0eda0d4c2ff843f2b0e01fc155886b00a20d3c1948493058a0df41938f8286fb16dc273873a858b100c3b582c4865301fcac383290bd50d4e21f958700fe1c842a682ab10d601441a7834706510ade2ff843f2b0e01fc21d82ab10d61db406885ab0bd601441a782b70eb61d8440a8329058b100c03f87210a9a03441a3834b058a245a1a5c1db03f60bc2104c61b0c6a0822162c6730cee143430d8209a7d6082446342b78e42153422388f7004a1f341b683470ef2245c33e867b056d0a1e16283d104aa0a1a1a3c6ef035a0cdc2be834707a25d0a1a3c1ad10e20cf429b93a50176018a19ed64f245204c44a6868b0c890cde29e86a52452089215bc8f70faa01ac4d582b710c50cd63bc8a268653357430c431fa41e1bd40da87af0a7a14fc29b857d02624e9409e431190320c42132c6f5107a0992090c1210f5d0b6e020802d0c4a5d2494e410b835a1894085422980a20aac43581bf92a65c9448882c51da505263d789db024314dc031406f8c6a116202ec11900d1014618f886b055601440a4807f069e0174165836d2c4e256c0d68513094608a4932849302421834432806f07ee15f42eb865313d501be155834f10d601741b68051063e0b2c11e81490a26128c4ad82290926048430d850d0c1a49940d685ab22ba01bc0df86d30b2a21d450f8a7d0076100c27886f51e5d06fe33986af146a22243b8840282430b2c251926512b608a428981ad047a16ac0a496270f72440c43b86d7100e4e940ca85a710ea0b6c2228cbf046a4e240df812108061b6c74e431f869e0aac02e805110d60b2c11e80a4858f2e9c6078604847b01043c48a1f050608f2155c5ff152610fa10bc68d09b2235430181fb27d5048e052870a80a30144155805d042e0db443581ad0c36019409182c709250c0eb1d854c82471fbc09142c78bd6034403f875d1d12193c32985c30d0a180c36784d9046d035606b80d50089014643582ab087617fc02e962706da10fc10b876d0a1a0b1c02885eb063e324476e8302863f01443bc430390d60aac21d85ff00ba589c1b6843f042e1db428682c700a2205416886270f720d3c5138303115616fc2e08963039e1c32181c9811342289c286862710a228cc0fa87ed01aa043c1fd8334858f20542d586270f72034403f82af226638c447c83030e1e37bc24e865e855f01fc06885eb0c4e0abc32b8659226623e44b883030e1e0b1c38680d5148d0b1e4b982c71032205c3a98a26858f3d142769236855f01fc06888f68557017443582ab10d624ec15786ff0106017410b85ff087e0b441b687b90926293430c8b770546100a157c08300ba17fc21f82d106da21ac24982ab00161e14526831f0c310aae5b587fe842f0d3c435805d042e01040d689470c4a08a40328b6721b25ddc053421780ba21ac1a7862500ca436410b875c80cb06b403287fe851b139431385b50b7616e4286802d0ae6100a0d3c70b10be36ec5e2870d1c921e6474b828d039e11ea028c8e911da23ac30c854d177601440d3866b0175085e0168041035a1894a96929d2e92064c10b92652e865dda10bc7770da21b3c23085a92e862022032c9530452200c2b38064817704ec95a816f129a02ec106c53f01f1048e769895300ca24fc2b38062821701047be8f9f07025944265889480d3187c020829b0556048c098806902d230ea02ec05d0bfe21ac1a7843f06a6085c21d810b0fe22004ac3807f08521ee416381a705961ee4364846a82170abc10b80d10bd61db421d85ff087e0d4c214805d10d60d3c0d6810b02620afc194846b07f60832194c217055e561c21d87b90d9201fa106c91910162044860840282170abc03f82172b0e10ec3dc86c910d617fc02e843f06a610a410b843b0eda17ac157807f065206b41a797430216457c03186192f76159c8188dbb0a9a19cc4e386cf1f9a186c286410b90d6)) (q (ReplayFast.packedGroup 6 0xa7e3768d8e81c7038c4b7429b91e606f214bd1a70c310a36a4c8540838307041cf425181f240d432340cd84a2286c066864a828f005489f814700f23d7406642198a720862119c2e303b207e427a83490466064414f8440810305fc0404285892616dc8cb426f8bfe244c3b692ff0a9908d62498215949216aa0c3c23508061dc43c7828d050a08d42018665092616dc76987f9017e19b432782150d5216bc2d385ab014a15140c382e8842b1e3c146828504de153411a84031da61fe43368665129e222c44082c9101620cc3118545042a0af431a8186842b244c286874f04290a3611a84031da61fe45064285846a100c76987f9141a09bc43389130eda199424985b7017e23a43c78851115509be76987f9129e39ba11ac8c10dc6199424985b7017e23a44558ed30ff2253c9308ed30a9a0b4c643843e81c3100c40d88c10f1e0094371862701c210a446c82350cca02fc249853b0b6e4984292854c846b08d43f881bb29b908d605f85ab06da1d7c3c780250dc6048a070c94f0dc623a40708493017e06b43fb866d2206224c4ec861b087e1534a9e850c8447242448682850c8a191c5f99762842314f4322420b8abe151a0f2c77d21b904be331887127960b243f2822308e904b611982350f12010a094c5370f6903ce750884f054e0e12063c3cf04ca483c2be81310282385a056c13b037e3f940a14069881e33fa028c03d0106029c286806900a20aac435834f035a34e423f85130b560794ac380ad0c9e21c414084930c1e370c24891c7014902b64358069055600f404180511a7216ac4ad843b014e1bfc286885501f617fc0568a9526722b94201875b06da12fc38a86db052e0cac49e80c70c1e124a063c54f0d0217ca056c86b00d20d3c155847f035a00f4041851303ca02b49d2959901a20fec4ad80511a7210ec05386ff10160ab449081310ce6063436886d30c92219443794d5018e1b64315872706d9031e4358069069e0aac23f81ad007a020c28981e5087e561c06880a70dfe37d42ff40ad92b6198ca4489eb0af900f6435806905960aac1a7803d00fe06b423f8513189a223c0f2403d807a153405686d900d20144155886b069e11fc289855d072615f4a4c8850815b17fc21f82d1014e1bfc45c88e514cd00f6053850d10d60aac02885ff087e0b4403486ff1172239401e9575087500f61658227128a10ac01e877d10a2299a053c86b00d217d4053886b00d20b2c2ff843f05a20144155834f08761db4079838901a201fc056840308fe144c1d783fb018e0db410594f70b5a169c9d28129037e1a142e184dd152104a62d5875f0db610fc2a683fb0bc60b4407d812f087e153449e86270e362854096823f02521ecc4128541130211dc4c68a2301b64c62097c12f0bd1082e30d851308fe0b2c417882d04961a4420f81a10c12578ca4489bd041621bc11a40c78c36144c4ad81ad015a0b2c3be8ae50a1e252c417824b0c6a0684304811d018e13720dfc53f0df61eba0b9c415198503ce0348051055621ac1a780ad01e505ae37c8e40815b1dc416581ad08fe256c28993391296538c1258691015903ce21d85ff001203cc5e2854c8217029474e40f388760024201806910d618643b680a70b5601442ff80f30aba0db2079c8e90ebe3b041938918814f21ac03482ab069e1a82034c2ab10d60d3c07981bf00d210ec0418041035a18944a38f7d0216029c94e816b0ce21a542d49332821718940d68f7d02e609ba034c493055603cc0df8069042221441b68b8f004a1dccac380d10bfe10fc168828d115501a61088b8f004a18640df807f0bd60aac07985ff10d60d3c3c188d10ee60104034850d240e06b43128897021621c47be929d00c6100cba481690e46271c2a64069835a01a20b9c16b049101a60b9806884230a6c15b829b0c9e084433981bf0ee6244c06882ab01e6010402885ff10d60d3c3ae8777005a1bd42868677035a1894a9682db0da23df494e948d08c2191cba189c7125a02742a681fb081e1d4214dc1bf00fe17acac3829b232a0db214dc1bf01e60144155886b069e042c03f85eb2b0e10fc1a784030e4215343c188d1008206b43128897068e018c510811900d21432108c1bf0bd61dcc06880f305560a6c0168210853706fc03f8913055603cc02085ff10d60d3c0d686252a5a4a740c881930536193cba686cf0b520adc3ae877708c25d0c03184930ca638e405d854c856f03cc1558773037e01fc2f580510bfe21ac1a7810b0806124c3298723068e153214dc0f305560d3c43581bf00fe17ac3b980d105361f341b6810b04210a6e0df807f2b0e38c2146c28d0bd5092630f8041259e0a6a0dfc86b0556014407980f792a606fc83a828b0b523132079c051055621ac07b82490eda03cc0d68953037e31341ea82c509260c7c1988619056e1bb418143319c9e120c257431f8eda21ac162849321b2014430c82af056d0c0e3b582af094e28f41989480858b21ac02889530cd10afe818854c84530954af2857d0c765a9a079c0f710d6254c124876d087603dc2ff8051055621ac1a78229189a0f542a6840f20ea153447685eb080620442d58761058a156c2d080f30a1a12fc7048bab0c321b64b5540f3835a1534476861b26ee19cc31a82bf08e6249c07942c5835a313c3694229845203da15bc5ff087e) (ReplayFast.packedGroup 6 0xf633285c3073211043428647042214fc1ee8255028204c40a182f3074a0ab4b0c401180560db424987a70876188c04780bf0dea02a41da854d002210fc1d880c9018200f4306853b042e071c2ff97a711624fac0fd8e05039a072c1298ed3121e0ec416983b51d9e438c37a87b50f62150441f848b00dd030633280c0819302a4311801108760ed4015836d09261e9c04780bf0fde2eec76980c9007a183429d82170352071c11b85ff23c21b3a064c08f087e153421d83b50192188a01ec43f0b6e00f40e380e3a19210a2064c7ef1da603062e186850c8e04948424011815200ac04780c901c6183429d80c10226454c1f683eb0cda04cc09c8011107e146421e41338d1a20f429885a11ebd044e06486f51216243c769866d0d56044c45993eb002a585c129828c822722c433a40c197760fb406081a922d608ac7bc95ac81c702a401584930f4e023c0718113061e4fac1038dfd02660fb4b108bf082674fac4878ed30cde07746e341138192153421d8493017e219c2ff8113121e0ebc1da8132802304e441f8635026201bc0d180e527d600440cb41398dea1ec415e859b20c256b43ac88b3277a068c22d413394ca1bd487241138b6e4a62071c08f0056032424980bf0fde2eec3f6967d1da60fb42db87a70dea038cad684d7022e1e8c9ad8d971601038e37a88b327d607ec0ec88d503960c8493a82370f4a4ecc0b1845b1b2d032633285c307321a1423096290c8e14fc09c8bba8153023c015836d09261e9c21d8623017e117c05780730eda00f4306853b0152117c47582171cbe0ac2054cbbb03521fbc76986f5042e08dc36786910c6a05140ff84db10ad01ce37a82eb01c601cc215920f036a044c31a93eb074e02a49d083df01920af45ca40e3885a13fc41e84d90a22235201ec43f0b6e10ec475876d0bfe00f416888ab05a21b7c37085b70bba0e8c8ed801c815f1bd417283db08ba376c1ea93eb04ba4a92015c36d0bd610ec2d58623011e143401583fb0f0210042a682ab0dea0f9c039881d10161ebc87880ae80e71bd41758bbb179a3c741d383a5026601cc3d2825b02621354057cd971f4500ae2d5850d06da17ac21d82ab0a1a10ec642808f087617ac24988150f4e0db43a7846900561f3c3e880bf0b56124c286843f0c1e16d431388f50bba02dc33085d6805702fc385820d017e16ac21d84930a1a0fa421f86f50c1e16d42ee80b70056038c45880c5212a14fc057420d88d602fc2d5843b092614341f486650f722eec385814d02be00ac07188b1041a0312235c0bf0b5610ec249850d07d2188c235829e81c710fc2d5850d0c1e16d483185dd085202dc015820106d24f34071834488d719945dd83b50a9a10fc1d8843f0c1e16d483184290352177405589cf02dd00ae36f86e1087e183c31385ff00a239fc82f895f1b8600ac2a844698a1a0fa42a686f50c4611a41f683eb0e960482234c665017e16ac2f58493102a1e9c1b6850d07d20a7cb3587b908d2597c18781d9129911a61da854d0c4617fc38586e11bde0734234813f06c209aa234c2f703a6260c5e2873906210fa664283e78dea19941f483e70d161a1c9b7812102620f7c09d825b2df61edc29f82f282ef186c37794d5094e1ebcb2796ab245205dc31a858f0c11118633283990a6e5c1a22fc68507d111761ed86a688b3170c1cc853f09f9110676986850b860e643238537086704ec031442b907e20f46b6813088430bac1ed89dd1f4259aa1f3c83f107a10341f3415793de055a206c68b026106f68d5891911d60c9c0de43f788ba218a1f4c6650dea0f9c9b7838087cf20fc41e81310282192429b87a327450f566ed88cb27d632ac12e9440876b23b40de43a38b6e1284866439f8d021ce485781bc8737503c660819112dd04865dd8120870319941c085370a7e4e84031818102764ad21c0cc0301850c9e37787e7066e199414f833d0a6e4e82075c0eb104d023e30c808f08750a7e332890e811f0c9c1c0808f0ee60e2c3b1408f811e17ac407829e87171bb43b594bd1a820ab452a4381811e17ac407874f053f27fc311408f853e18642d5843b0bd62e3c474832707160e6c047876108060e7c1758a2a811f10ec04787730ec60bac1cf408f887e186421d85eb0c460e041758b8f0bd616ac30c8025212e217442f85ab0bd6165c30c88e9171e023a1cfd42b2a25023e24985b70c4e02fc48c836707f6023c9c28655016e1e421cdc3db08760e6c827877287370f6c827838087331a1433283958b8619121c9c90f1da619bc066438b8d0a19942e1838b0c8e0e5409d93a88717486c33285c306fa243c322864727420e641cd81410a5e14cc09885cb03010bbe17789dc853f186421d850d0bd63f343a786190bd616ac1c0832707161d6c3b0840302c20a7a1c5c5eb0c321d3c1c0843b0bd616ac2868619101e0e2cb48840287170c9c14f942b12990e06547843a86fb31bc481813b114d0cc614f894d05d6199490d8c6f120604ec1d395190d0e3ce4324432b986610a2193c36d0c3216ac2f5928509250c7eb10815d227d06064a68180860702acb2942e985aa1d0216dc4b5283904566c786f902290b16301860509ae26d40bb41159b1e045437b842d085e03b4a06860a857b1bec29a87ae856f14dc07c80ad815a050441742a586d20a92155d2330805))) (q (q (ReplayFast.packedGroup 6 0x239c83284a9094a3f5c3d48540814f19943f38077053e1bbc3b488e720ca47a42528fd702ca03145ec894d0c7a13e46d2403d807a199490d962b2be619cc1fd837d053e4e842d484a90ade14cc0c0821303920f0201ec331007900ae3a7843b0bd614343c085ff0056469c30c8c8500021bbc3f3843b076a188c0088665053e01dc3c186f323d225340af91e10c8d01de2d484a9019900ae3c0843b000200ac3c080738bd60a5c21d404b80021f9c008876911ce12a40cd403d853e14244734001802200040258623087617ac01e80a700ee1d8c2018811015e10fc03989fe815f188c1ab81c70851029e01e834f0bd610ec02580010022029c1b08121005a2eec07f8402807b17ac21d86230022000402580af00ee1d8c201881113fe0db403b84030db6124c2f580bf007a23ac2db8073087e22ac1928ef105aa23ac1b39113221e2ff2057c5eb0876188c008804b00021e042ff80af0a9a04948178402824b10ec1da876d123215342ff876d1016399409240af8bfe1e043b685eb08760044000804b007a23ac48c843b0c46202c4088403015e0494514843e81ff118440888eb0d660b941ed8a8501fd04ce0bf82948227170c342860280ef01dc089883f0c6904962689218822701dc2a58c9c80ef1bd403b407385d601cc217842d02622f74073833b11c101de2688da7211a4fac31a8bac807b11043f7803c809710ec3a7804b0c46153403b91aa821b1bd43bb8201161901de286804b0e9e00042f5881108061bd440586230a9a10040088c850cca0434089843f00ee1234090d73306c104362f58819102e188c1cf897d13261534200881110160db409085ff021a216422781532a0e0672090c00108061bd42468010821b17ac40c88170c460e7c4be854d062242bc24980bf0bfe15342008627021a179c4e1410d930616d40aa89ef07660134250870b0bba1c3c3708a330162074a03bcbbb02420184b83404b8e9e1434086807700950246249850d0b6a0e34195404b887e124c1b685eb0c46000400880bf103a0f9c18b84030db604941ab84292d360044000881d069e1d9c3128041012204cc1a883e7062e199490a8ccd1de212d40f68bfd009606c41f9894d018603e402b868702862eec37d96aa8267189433282891e5204c433985a30a7a1ccc10880c317761ac2092c81d07ce100c36d969b0c4e20741f38403026613946668ef12576294c2ff82eb024a101c15991e502a60efc0a24125a42a2074092891d07f63d8436d8665116a04e40a68bbb00c616a429b856f09222ff40d98710824b25f445185e5024905162a983f68273289c4be897313de128470a4133a42a245c8878c9112fa260466692bb0bca0ba4092c5ed02ad01de08680770c45043628685eb000200444058811080604341f34113891a1d9a086c4030dea32142468780819b14dc2b74077800201dc47582e50e9e24641fd84051ec247c4769842080ef0f6c332844300ee59ac3d2813b1f7d01de1ed82e50cca110cb3587ef02760e04b7d8f670d0e04c2000c011000201dc30b862308762e3c2a691ab0ee61d8c78484d111421ddc064c6f701da310a060c5c3175902a626890930c6a44e2010c43b0e9e008203bc43b0e9e0004010c623171e27fa000c43b004a00440008021011e0c5c2f5862306da10fc03b834f06ae1d9c21492cd0a3101de249861908062f1c47486232be21d8c2f18e7d1b76443c3c08409080a19cc341865100ee10a2047c4d10c2e44e445087770d2218d47bc8c4321260bccb3b80ed054e475c1d640218022000401087630bd618648d383fb00e61e02010c3db05ca0084770808f23be0c6c18f810d225a2f7482c96c327d5023e0108ee10506018c2d4856b0eee3e02039c2e505dd00861ed82e501fe110c73786ab07264fac5d6400180e60044012874f017e008474a83170c4610ec1b6850d087e18642f58b8f11d2069c2018bc7103a48548878a2700d6266c4d180010fb500863a780bf0c3210ec249836d10a2143421f88e9011e16d431188ab05a217fc1528429016a0d5c83187070041023e28684930b6a23a42f586230c4e02fc39c947b093223a48878c9113020ba4455407380e6009421d8b8f06da1434201808f103a110a047cee1062e02fc71583db05ca477c18d8375063d01ce3a7843b0bd60a5c1fd940f0f0101be1ed82e51da6199499f80cd028e02f418f40118c4610ec2f5806f0ec6100c40889ff011e188c21d801100de1d8c039850d0dde1f9c054843f0182486c37787e71da6241435e86ab04aa1a940f989a51162180a060c493064e16dc3f380bf210e0f0c9d080c1092205dc29d80e281831bbc84181cd1c0a076cad785fe81530b941ed80ff0d1207ca039c5eb08062044510832713fd01be047801100e601bc06094d50151030637787e70f6a1a949148ed32a260e5c84340a98fce0aba039c08f00221bbc3f380730f020abca6a87af107a06e2039c50d087600ac037c76b217100ae64283268023124c2f5843b0b56188c313808f102a0db4015801107f61e042048401080e15341758f611da6110421088eb00e61d8c201881128ba1ee4037860d0a76039c1fa81c3069a07049f5406f8b6e23ac63d8d3b0cf61954282401180560db424987a70bd610ec311808f017e00443b18403102201bc8d5854d1e2600f2037c81104e1) (ReplayFast.packedGroup 6 0x366c3f880a902da49841178ed30cda3a9c1408623092617fc4ce909d0b561e1430790990a1a032c0e185c480530004047843f004202a42ff8083001e366c3278d9d075e1fc42498623017e1df404f40218042000404184930c46003c047843f017e24e490d8fe7013242ec2a6829b075e100c30c82d30dc600a4a2980b88043003c0478001010624e490d8fe71d9e00840008939001e486c2a680830536023c21f84930b6e02fc30c804d08061e146f8404d8bfe188c0008939001e486c2a68fe7075e023c7678083053610fc02885eb0926189c38080bf061a3c546379265029a059422b850d0dfe033402683fd20be3afc1688e0523ce302c374895f13320752066c62707fa417c75f90991cfe0b442db830b23ce22ac37483ab00060ad44ca8103089102a644f8000813f16dc2eb849120ce1cba010c7e70dde0084909921d108209dc0664039839e0c22007c001011e10fc05f849306da003c04f889f217602642a6857f062e21441698787000242ec0128099113e0e44bb3849312721a3ca2980390b0a360411094b480530b4c3c3400f8002020c24985b706da023c21f80bf0bfe0b440548029001e100c3c2829b1bd902a600080830c3223bc428808f087e17fc16884930b6e02fc5318851004a023c000808309260db449c843f017e25fc10f8f1501521a3c752945b049632742d588151b0102a62a6861911de21442db86ff1d25003e49c800e811f0004a61836d01520004249893907fe4f0475286990f72023c171893328a600e421c84030b0a052c30b8214811f000407f8ca112721a8c047861901523a942f5869927821a3c1b684931e2a4b7c95f8c9d02434a142d540a98002048404c94c309260db41ff87b9080629242d58001298603fc65089390d4602641c883ff024a54d442685a301523b4c932976a824b1a4c54e843727f1048637f80010106124c2db80bf12723284a6180ff0d461864428808f11de261a07fc93926b10276bbd81e703120272074c2e306ba361a054c6cd0da618948b14099872225fc4228436811f0ffc49c808307b60b944868ed304f24cfc9448fbf086a192c04c407390524d0a01ec1ed268500ae517843a80431f9c4848c3702da1bbc3d887af04ee2fcc031401187b6242a000c0bf000201cc311843b0926008401e8ca106da10fc01580110a9a0b4c1d8808f038e02e2047cca1087e153416983b50097100c36d87868057328421f86230056153420082d30151008621d86230002253c30c8187004218340258763001200442a6808f0ce61b3436885af0a7606a466a8d848097008421d80010c32061c039804b04b2185429d404b8c1a124c4a7850d071a183c2d585af0ede1b5c0d181a929c633544404021887618640008187004a124c311894f017e00442a680210ec6100c004804b011e19cc33b850d2a1216ac524836d0fe23612047c2990c31012e30c84030dc600244748025194210fc0258f5b0731012e16984030dc623a43c340218022153421d80010c32061c2498073129e02fc01085b7011e0bdc02580e904b203fc1b687f1213a390c1eb891105020fe40cf83ee81ff09642d5849f0c2a038a074c623092616dc21d840111d2000403980bf0e9e143433b80ff06da03a41f840ff85a623c2047c001194210fa010c43b000218640c3894f011e00040108072807b1f844a7803c81e3232428c402184021dc4332894f121200842d7886910f2480c3ab80a78dee332a039c001129e1db421d878100e61f84053803d921200f433240a78bfe328421f82d1092602fc1b680a908061b6c930854d076a029c2db92ca814f17fc650843f05a2029c3c340a9994210fc3f0862310521bd401587b10a9a0ed411f83b1070d01ce21d8001129e18640c38d2110a210ec30c88e909261db400080bf0022219c054850d181601ca054c86711d236a201ecca10fc2253c93086ef186e24240548ecf007a3b4a066c7b50a820a04a2840c58fc220a437a87b10153253c24d8587206d029e4a780a38cca023e2e18685044500c689c8031015101ce4a78ca10cca170c34283990c8e012c242957c80973b3c5fd403d850252643da94510a8100ae37a88290fc2253c4ed8ed312224e843b895488043253c332890d121233540b289eb0da61a2c4d34011a4c20002002c1410d16191a000c01100020084311843b0bd600ac025876300e61f9c377800508b21e0c07f803c80e7012c2018617000a10fc04780730a99023e200829680e7186447480250926189c05f808f052e4434203840911d2444c4c082e90a5234aa015c5eb087600ac20188110f021db43118001037a1e043b6807280570084000801100560334053404b8c2e1da47bc80c5009500f683280a3007a3f5c26484cd1d9e1502066c6ef0fce185c844876909a227ec41e90651ef2044c25485411fad029e30b90890ed2134437687551fc2345c9f58bdf00f62f7407887fd18de3b4c0d485cc811f170c3428d8f10e61812025c76909a23694a89403d921e4504394402b8022023c01040058f065dec0f3904f02d24f5c6378004804300ac3a780010022188c21d85eb007a153401080a72d02100a01ec50d0bd610ec000803d064e012c5108402807b143421d802b0e9e00040088b8f103a1864474803c814f033405340ff8dde1f9c3c18ef30335033637787e70ed2)) (q (ReplayFast.packedGroup 6 0x16d43a7843b087e0db403f800f01c2048c2d580a52a4201442ff82d1002e188c83e867920fe44d436f81d1026d005e3b8843f05a220a44ad81ad05960dec033954904ce2224228859500760cb427881ed096a005a09bc0470039048e070800f0b5e18943b7811790521bd402080890a42132c1f98ef70961045601493d481c300044288619092614342da874f087610fc03f800f01c20da4100887f0912510c405957681c319e42ff40df90521dc445d816b0411036628d80d18d0a170c302406f80de0142026c369009a1932007c001005252cc0078083087e089c04a807f09260316012854d0ca63882007c00f0876031437a88292a4201442ff877102d6444453493eb03da215c47f854c818b0004249843f085202d403f800f004a03142ff83150c460344306853b0ede16bc7bc8f81096215ac69c40d18002124c21f8429016a01fc01280c50bfe0c54311836d001e52cc06885ab014a17742d985b70d0a37942a692ab05961dc44ad86450c8e296c68d8949194a050a068c76f09a2185c2d781131f0216dc59b40c58852124c00782590a76096421f80b5000201fc38b87c30d0a170c08a40c18c8a14fc0c040998a7e045a017c6850181003e3a7809900a210fc2498429087614342ff89790c4600bc4148033001d030e1e980c4805f0b44249850d0b6a10a41b6838d004a1864428802f22ca24545ed40a192b620a437a876f0b5e3be4aa48fad0586018c43881ab248e27ac2064099800201bc311807f087e10ec7d495210049020632e892a80df256c1658363029a21fa032c14114b6450c438404d8ede256c16582010b4a0d8c019814d0e8e28e2014c00101a1009e2be8131034a11ba008c3650d41002e30c84030dc60a12000c001001600443a7850b0d3900460008a45002232840148011004e013493092e306da18645268492809b0e240004027804e020c21d40298022009c44f843a804f0004008800b0a1a0e2430c885111d202fc24985b5005217fc0138403009a1b12014c01100020b2c4a88363004e100c320941f0b8e037c43f8015084a4e242364027800200441c4873101c100460008a45001600040138011087624ec21384c701b2086a008c00b0a1a0db42f5808108062044008802522ee16ac30c88e90002009c1b183250db60c5c4a9809916fe15340148665051638243cc84c3048a090c0488bfd0fb500a6474800b0a1a00041b18285059e0b4c21f80dd071a01ba013c36d01020c5c005850d0022009430c8027087617fc014843f05a201442f58403101a1b6c00080bf0926382438584c109423c84724801d2ca60ebc0c7402980020f940c7402780161434008836d0bd602042018619101a45dc2d586db00ca186401285ff00161434214838d01a602840138028814317fc21f8051005d0206005850d0002254c285843b01020d8c5bf8201076a02843bb85a5021a04dc37c8b8f1a8a0fec58284cf0eae162c2c893290185020604080a100cb189403240a1809a589c40a8011004a214404fc12306d902062ff804d00a20004285843b087e0db40058011004a18644288b8f005f23a4286842901a60b44249838d016a16d48b287990102103c8fc90792ca609a4050400f814a418a005c00f005e054c04f800f0002002c3b686dd0715054e0078001059629cc0aa87630ee20414051409f801e0db444c8001005e002c3b686dd020a009440a85ab1b02124a017c0010ec6001c3c2400f801e0554650809f000225443be914d0fe22b9401781528297589c1b685ab014a008c30c84030ebe3f2204fc09f029505562fa80008297052c21d409f813e003c00880e082a7000416589510c3a328c92582ad0b5a3134b6694dc81c300040708618829b06942128472818b15f4238409f8002003c165877111b2028c062962706da0294428809e81470d8c30a80431a99027e000800b0876003c0628619030e008c46c895100a217fc92f854d081e1dc464d81ed0e260734130408f90222862007c001148a023c02683170002254c9ac885106da100c1f2818f087600a44758b8f0c3200942f585e3017e003c2a6823509ca185c04f826f0e161e64704867b0cfa11e412189b8811f0004522800121b2052c30c836d0bd6124c05192850b56185c04740a38926052c21d861911d22144b13843f0bfe0b44605800112a6028a0a5c001087e020c5228011000e0db430c85ff0f3a124a0a3d02f0a9903668d98a89235e0ce406c40ff8dea03fc3bb84d10d36233a0a2c5c3217d04e637782290a7a1a92092c48500ad043e58289f2820702ac46640cd8b86274c066409391da40bc47f89c305b2103c04940ff8b86228437a845503ae449c99180f78a7e18c2066c2110c8e050409840b993022a348ec40a98b8614fc232848e80cb000407b90d900c9023e054808f00020d8c4a9810510920264366866d021e2c1426685930c06122c10540a980020d8c4a986350846248c8d78127021e22bc45886011ff1026600083630b4616a404c409f8002254c1f282e32ed6248c76986351126343c3664099960a043a047c00112a619941cc868502261b342ad848480df19dc2b2404d8002254c2e3400f8002254c0078f2c805300043329582804332141fd8be080234364000400f8cde000486c895300de0042000c001011e10fc00780290c1a008449b82271b3a) (ReplayFast.packedGroup 6 0x1db42ff82d123921de400d401d805244cc7d88972803700a451383110aee3d12008c00100fe58ec8cc854c801f0004007836d087e124c2018011003a0d3c028801b0b56029429d875f0c1e143400b80af041d005e4ad801680370004014801d00a20db400784030db6124c21f94b3003600e43118357085203c43c3403992b60074028834f002218343c480811a7200cc165838d016205345f78283105e13d469b8bd71609006e00085af003a0144008860d06da003c20186db087e52cc17c803b0c460d5c2148789008214842488713003610ec01c836d08061b6ca80843e807710fc169854d059e007402880110c1a1e24025401d801e100c00e8227004a0a8c0008029044e009403f88fb007500760008029002218341b6800f092610fc03f8763003a16ac29d860f0a1a016c31180d905a217fc073955101a1016e24985ab0c1e143429d860d087e256c027851300ce0fec1d7830327b240ac065832f0bfd013e16982d10a9a016c2ff401d80220db4249801d009e02dc06cc001087e01fc311877f2ca6174c2aa40b780020db400894b30102037c1c640b1859600cc4ad8363029a04b40fe81f9254618d49f5933a809f00042d7843b001e1d8c008860d06da100c249843f00fe013c24885d11d02188c01982db0a2d013e00085af001e1d8c008860d06da100c36d849300fe013c3c480410112020429084b50efe0fcc23e8e29041e34bc25880610ad61cd49ee880b04be06d44a682b68103038c69c404f80020074007836d0806124c21f807f085202d4027907d0c45013e00086db296637fc69c401d8002003c1b694b3002200743ad843f05a217fc169854d059e10ec01c80010052183403f803b0097256c20d8d3900660b2c1b18d4504fe05345eb92a2807300043ad82d10bfe0b4c2a685af0c1a124c03f87b9004a1c1469c86230072071c0208369073a0c4c0da91d3239e089201cc001092601fc6e88428803b10fc00e80290002100c01c84930ba201fc60982fd11f900e600082d505ae124c2ea807f0fb21c2449583cb060d007621f84030db6007416885ff007254043b184030db607343c4804101120da411c84b51ca500e600082d10bfe22a4249807f071a03842ef401d86025402008c00106da003c20186db092610fca5980110b5602943af804b007200741a78051060a16cc2da85b70a1a1a149f0842906ae188c4ad814b0596053484a882f009e1f943f18225160a50e2027c68529ee06fc07685008073089c0128a48803b0004201875f0db601fc31388550ec610ec02785bb0b72007460a81cf000602040e880390cb625d2040c3cb2ca5007600088550c4e01fc21d804f0b6e16d428686850b7216ec2d980b50852219481385ff149202d405b87d90fae25cc00e898b03de2a64196817b01b5013e3af86db1a761bac38585dd0cb61f64058893d182a073c027404b8ebe1b6c02582f90e21012e24988a90bba1d7c18082ff227500460008029092610fc03f94b30022020c1138653004a062c13d403f80020b4c4f440118002003c2018493087e0db4a59876300220d3c028803f020e16cc2da85b70a1a185c3428a870226034481384c9099a10a4076813106ae422c2118622808b00a4455403f800216bc27284030db6124c03f862711520b4c16a82d705f20bec022875b00961f64389849912be25ac4d68491007e02043118357085218940788929073902062a68325069e111c4ad841b05960d6423981990202032c8ba404b8002100c36d807f00961c0c2ee404b8e2602042ed404580020be416b82d50db6124c03f8711008a03644954045800222a417d8b9f00fd00460008045001e0db424980112966012a071c2cb06f608f2025c4930096037e0008029092610fc03f80df0efe0bb4382830881bf00a44ad8d390f72146c47b86850c9e5422025c02900950116000802906da10fc03f9133000210fc16885ff05ae0b54454800f06da124c03f94b3018a24ac02280f101c50116000807f0926031400082d705aa22a41b68493296624ac2ee850d05a217fc4548763092602ac05a84290c4a01040448369023e12d47474011800210ec3b18403087e0db4a59804501be004201cc5bb12561762008c001087e01fc08b800100fe1b6cb2d843f018a189c008877f020e16ec2dc89750072000a083c0291bd90316014806c8023000401484e50db601fc31384f7018a596c4b9896d144e05d48e485ff002210a405a803f020d037e000843f06da01fc06f81178fb20f240e8913c81bf00041b694b3087e10ec022800129660db421f80df0c460b442ff807f1d02038632786530d0a051402640df800200a416885ff05ae0b54454807f002210a405a85dd00da24aa06cc7d9149d0116014850d0b6a10ec3b184030db641dc04580c50f0e16d431382d105aa0b5c51d80450be21264831898e818b00a453c404f809e25c44e0895f0b3a125425c84ee815b04ec7b180ac809b170c34286170b5e5424367864712b65b9a00bc1ad0d3e1462007c001005252cc03f843f0926003c0418227012a0312007c0290002124c03f800f2966005c30d8771174e037c607802501b1005e21d8493087e003c28685b5002e183430785ab0ede16bc02685ff022e000403f88510cf10136249850d002e183c2d5804d001d00ee3bf82ec802f000401484930a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x193c0cd807f0a9a0ee40298023019500f601e80d7885201fc21f854d07720b4c0b18d5f092500f60b1800f007610fc01e80d702e201fc2a682d3087603ec24986eb026a188c2009041215e048c8d54135801e1bb43b280c303461a2c03d80530eea16b409a40d78a9a00bc286849301ae193c6e9842903de066a06bc493005e1a2c03f81eb08525084311895b034a210a01ec43f0a9a003c01d876502c6035c01e864f0cce2004508819a824733741478d9281d752f42ff403d8076538c21f843b001e1d94376812501d604c498085ff007a23fa075c07f043a00946ef40d7a9c601fc2a683b908761d9437687310e022154844850d27da17fc20791c3138623fc21480d703de188c0c781c30246479407541eb8b5e01fc21d81ef0c4a188c20090af19ba19cc73b41cf82821a2c3b286ed000a19244a6848b17a20d2c2c140f581ea015a092c76502c103d6a7187650dda16bc09281cf01e9049646b81ea81eb538c07a81310582424c3ef88010fe6049207ad3930d0e08640fd818080cb01243b286ed00ca1a2c0a080f502c20014318866709bd03d60d181410d1601ec3b285af0c4a237439986cf05e620043318871228610bc07a837f0a8618c48fa894c80cb019402b41eb994a25320e7cbe310e103d613e827280af538c0f9876502c203d409881ff058228e440090f10cce015a07ac7650b4e1a1c07a87f510e103d63b283290c8e04ec40040658b5e189446e86ed11ae082a024c1f30092073c0d2868b083e0504032819705e60bac07a41cf92b61d94a71820f03560842024c95b03e61d9437681ad039e083c024866303d621c2024c1410d161dd43248db30091083e4ad876529c6083c108c8011102220c2d68af6841f256c33383d313d629b2106c95b03764e94033420b8eca1bb418e89f483e71d943768cfb0b861a14017925b0262050400286310cce21c4a6a88012eb5030e2e1861b018507be2d7895b2dda18a4345866710e2538c17a41358dda17143b2925b026204d432485830092481445f40c39fc2303c06840538eca1d0c3ef850f241240e201dc00f00a601fc21f843b0806124c01d8623018614342da87ab0bfe04dc0eec2eb0dde1f7c0568337235a13fc09891432b5221c44a68004818701fc01d8623087e014c00780c3026d07562d78376818702b437786850b86191c33186670b8900ee029800f0076030a0e7c95b2dda06b431486870d1621c415d813080771bbc3ef80ad066e15f401d95a9105e25340028663027304e443840c383761df406193a50cce20041c740538876003c0b1807f0c4e10fc20184930a9a0b4c01c81cf0b56075428685b50c1e12fc25d86eb03ba186401180090dc61cf406c829104821c7c029897283af256c3be82cb03ad077600787df12b60774073880b15c907764ad840f0bfe1df4165836303af053400d41d580fe10fc2a683b905a6124c007816303aa170c342895b035a186c81386d10bfe21c447f877d059207b41bd92ec83ab357c21441d38c9e07420d3c2d3081e2f140a98f59034d00e603f83b90c460314a108401235600e42268123104a13ca0e7c2d30806073c0e986190dc605b20e9c95b0ef616bc3ef801b133a069434582c910e21b4a0e7c95b0d0a54240e78667100107462e18685043a19144d2853f0c1603bcb9380ec839f256c3429509133a0b2443840c3859606ec4ad93a5075220040d589eb018505264ad89eb160a11ca00dc7df003500560a0836b002a28b201dc0ad2b521ec43d78149037e096c29e83d3007504ce93f92950266363203ec07d105a0d5209bc025026d05ce175917512465ea2014c02902e5072e0148778839300a428d41c7805231ea042c02914cd000600080848387000454541c1800219c20c5c001031506f601482ec837300a428341b58002282a0d9c0290e8906c60008a0e834f00a4504408b8052022a0cfc0290e710676014910e833700044254199800220aa0c7c0290d6506260009438830f00a47d8417f80523832095c029025505ee01490d482ef00043cb417580025dda0b6c0290f0d05a600094b282cb00043ae41638002561a0afc001291101c6014807082af00a4b7a4155805247320a9c0292391052e01490c2828b00a4764413d8052324209bc029175d04b60149076824700a42f0411f80523b7208bc0291d11041e01489b2820300a42bb40f18052245a073c029123101fe000807e81c700045c840e180520e1a06fc001100d036e01488f681b300a43cc40cb805223f2064c7d90a4d006e4ad882f1102220c2d3801a816f1ddc0eb843512b102061328a3080db00140eb405b8ee2480c6b0816b0dee43c4500404b880a18ba01dc13d026100760d580c280370b0c098400f800252cc007836d00361d742f58001005201fc24980830ca6387200dc01b003a0144008c36d001e17ac008843e803b00041b6807f001e17ac01d843e80370004014836d00fe003c2f587cd092652cc00d851b0105006e398800f0bd6006c3ad8815003a1db43a786410c6630b445086170191007600785eb0036205421d8493087e0db4000802900fe1f34313806d0d9658ecafa801d0c46153401791990a1a17fc76e8c910669006e000836d00fe003c2f5843f003600ee3658622807300a449a401b86da003c2f58493087e0004014843b00fe189c0368011003a) (ReplayFast.packedGroup 6 0x4c19b80810afa04e44e3401381624e943f5915f10e206ac09d816f0176004a035c09b0a1a003c0278015087617ac2a680af082204f403589771346264407a80930bfd03d6a5e8503040204d4a2189b08137003c027843b087e178c062854d00b2069c2ff404f802a10ec2f58403009e143451080150bd610ec249804f01ea1534286840302ca026c2d58017802e052a058c6630265005e2f5850d02ae19cc03f80b1026e13ac4388133002e018c2ff81ab04624fc2099c6ef0fd214dc19b833c8137058c21f80150bd610ec249804f01ea059404d86190256100c37182d102d904ae30c801500fe257428685eb0806204422385ff15ea04b404880e708320a4c095409b802a17ac21d8493009e03d42a6816500ef02c409b887100ee4e9403181ab027605bc009d2b52476004c04d96fb018501de3f4807681eb1434313807f019f02bc09e84e2818b1a14377805d00c21a943f5853f0a7a15f407a404f82a20e0c2f18493087600542f584031022059421f807f088e058c02784290312257430c80c50b561d84afa8bc701e2039c09981cb082e1a0a062c5e308762044313807f088e06140af85ff05a203140bd81550792033c07886830aea259432d80da8313124c21480b500fe04dc02e85b70ca61e440afc43b1022189c03f81850bfe057c33d867d02e205ee20a817a830b1e0c0b9841b11b6129460b405d8b861a1443880530499013e0a885e3092610ec00a85eb080620440b2843f00fe138402e804f0bfe16ac3b081850162257430c8bc70816054c34180f0830b01fc21d862702be19ec33e817f839605c60718a2682bf071c21d4151892610ec00a85eb0806204421f807f0a9a2f142ff80f101ce0d8c33983fb024e13d49f58d670f86193c329895d029f14fc322414ba462186209bc7eb050d04d63b586ed040227f42818b97202e401c4ea90f122624d243458630824b1dac376801523320804a5e8503172e510c80b851508fa26c409881b102be279a091c059001d006e30b801b0c050476309818a8233170c34293e081eb0f441148f1d0301038e0a58187018a25ca061c005043a04c2058c37b035a0d1c3f5915f10e20f4c05d405d86f606b402e40af8d02104c67f405d8f060174124406f9b7e062a029c5c303d1005e2199594802b005402880170e62014c21f8623132e0d5c405883129c620d4320842908761464a21874f085e27fa029c01700de005200bc01500a2058c00b8083044e10fc4a180530806188c01f861906ae1b8c2149453010b1a740424053802e00544488050802f0054028834f087e005c21483570c460b2c4ad800f03ae06ec3be85c912b620040c481ab160a2e8423a4017802e1434201843b087e01fc00a8051015e188c0078053016200947d440b1892616ac3be8fdb03ba4342057c95b05960054028851300ce06b45828ba10efa003a03cc6f1136e191cb288589160a356a00bc01500a210fc00b8623003b02bc00e4017887e0054028834f12b6005c21482cb029a003c3be81bb00f2010c29d84932f663dec05a86350262018c03285a710e2491a03cc5af0c2e34e400d80b10e4a145a00dc4c9099a2c1460b4015802a01fc00d877f044e0094041835300f1006e00a800f0036030c28685ff0a16020c2de80e3085229bc47d85aa81c71df4165851306f6252c91c40c38bea005203cc163019601fa024c4930772008e32980ca8037224400ac00f02c6005444d874f0eda1d8c03f843f0876053c077801b0c461dfc01180490925008e3b286ed0c4e01fc380885503e60344061854d0c1a10a42008493016a03146ef85dd004a155c136878f092d006e00a87631482003a00ac015003601e4071802315b501e600d80790029006e00d801501ea01fc21f8429092609d4286407980fe01e421f40f5802a006c21d851307f6281206bc6ed19122e5c1b48ed51f4501e60c28622807b153421f89d10851006e06b800f003600f407a8079023217fc03f843f0c4610a4bcf8492823310bc6a040d7801e006c07a80d700f301e43b2802d023103d607a800e807b003c00d801501ea00f408e8493085214ec2fe807e823b00f403c8765023350ac10440f58eca095c376925b0261006e00a807f087e006c072c6230166124a00ec13700fd006e00d8015001e007403f84930ca6143421f820d06e5007621f807f00360054007801d09260834214853b249901964f2807e8047008c59140538ef616bc31281d5011201041b4858f112e474c03181a9023100ee1758a8701de10bc9ce93ea804702cc5a4401d8046185c4ad81bb059600cc0e081ab0f1a007200dc43f0876100c2a6801b0072124a00dc54d087e100c21d801b002a014c2d5803b0a1a3f6c249403b834a256c348803b0c36578c07286d10b5a0b2c08e81c080a701fc21f807b007a124c28686531ba6075421440498ca605fa01ec1a512b616bc34886170da9006e00a807f0c4e10fc21d854d05a60ee400d8623080242bc1b391ab20fa41fc66e844b04d6054414789710cae359a00dc00f002a10fc169877d003500ee2498a5d00fd006e00d800a8047185c2d7895b24861b340d5863510020b0c4ce4015801e00ec3768765087e10ec01181f30092019407a850d0c4610a403d868b028225e42ff82eb03ba13fc00a9143024a21c40e74023887e003c01d8163007a)) (q (ReplayFast.packedGroup 6 0xb8c3b8820128620b2c03a8abf1ac201749c98ed1014d028e3b881050596028a075c82f1ec6221a072c00701ae0084171895b05860b24071887100c6210c0308463026214bc9df864881c71a1c20640df800e4f2c7ce971d2b320ab415c40c58042031206bc007059606b423f81490cc64f2a068c0070c3606b4289847f01a2065422293cb0b5a29d488140d1800e2a5c23f40b5800e0b8c49180b50c6a138401080cd0c9e198c0818df6819b001c01082cb02920314297864902ba4b641e2845318b9031600393cb2ed6018a05ec00712b604bc10e40bb800e23845ee40b5800e5ea447140b3800e0d741008cc10c2a2404021823301d902be4bd8006806f001c8af83e30dda1dac01b810881530b74003409b800e1d9437682dd0212079c535813f100101ce3b280770e8641840394093906205e49dc40498cb20122046c39b000d022e00385c30dea173a042c77110521bd42e18ce914d2496c0b5940d13a64c8c4aa8605032e1afc3234035800e0d6c171803504ca043a016c02d01fd0206003835d021901ee003894d03b2309a01ac00706b60b8c1328b0511c61ae4b4f81b72262081c098894d006a064c07b4077800e1bb4a274069800e16bc312846706ea010491585210ad6037a032c0070b5e1dbc312837500820224a3a83a10996019405e811a80cb538c9ed8130801b001c100835d001901864ad81a50d16210a02fc007006615a4b8e405d9282001a02ccad1000d015632781b280a3001c0d68371128e109c2b68a80809f0374003404d98fa001a025d473000d01261de80ca807f001c3ef86ef037e1ebcad688b3129a07848ee87290ef6535201ecc59000d00e6003835b02323954342801305c6079cbbd892302ce536c6bc815d20da198c4d286488037198c02f86ef003614dc011915f2d55008e03d868700aa1922010c00712b60d6c02f81ab0cce2be44f58b04803b0444003401b80c21bbc8af853726c1006673880068023001c009835b0021005e08c8017009a199c7b140178b86185c543811301a220bc26684c92c3203b200ac00702b6256c1ad814d0f7208b441788868027001c2e18617150e5bfc0894011825e0742007c2f7000f001c21f801700a200443118357085200542f5807f001e5114009400f887e001c00b80510022188c1ab84290c2a10ec00c800e802f01fc003877f002e10ec18c8082802f001c311807f002e244c00a874f092617ac21f850d0c4e067c09e819d02e1006600886ed0a1a244c3a7876b1912202c00d854d01ae124c1c685b50031006e00389c4802f001c311843f00fe00443988163002e17fc00787010095005e007801100fe185400b803c80330baca5e8201172e3b5425a8e56802f52f45cb8ed51a8100460038011010610fc072807e80271b2c1b64011802a001c3b185eb080610ec40880110026005c2494013887e001c311801d087600542018165000e10fc3b1849300721534009801780fe001c3118403002a17ac21d850d102210fc313876301c6067490a813d144d004e175849300fe001c3bf8623087e00540de85550166257432786850b86053c377868500ba03340c0933d03be3fa2008c78101cd001e003850b000e0044028843b002e143400780130a0627f409a87c9102636ba00bc0070022048c02840078022014421f81630806005c04186130c3200fc3718085002201440038017801e100c00a85eb08761d8c0098429003614341c680210b56288400c80170a9900663b0812d10222eac37286e7011a104400c402180261d8c008801b09260e342868403002a17ac21d8811001e014419280210a9a04ac03b867703310086201850d0b6a04b4313807f0116138a00dc011002610a420180150bd610ec4088763001e01441a7843f0036008420d817309ea049c34684d3092614ec9f58603016a0194269868d018a086429c88492b7900860078763080600542f5843b10220044009801b0b5601441a7843f00fe15341dc84930a76039c20883fb0826049c3788e290bd610ec40880f10ec2178c03f8683020212f41a184ef0f72257424880a880370044028843b069e01fc0cc8f830ce60fec00d84f527d5004e00a85eb01f600440288325087e189c03f844706b2124c07189ae8023004428584030022020c21f8163004214342de8013023a17fc1688023028a1862009c0110106005421f807f02c615341dc802312ba004a011cb6b002100860418015087e01fc0b181f116ce15344ae80488027008c249401180261d3c3b6876300b2004c3b180110ed9004e00a843b0bd610fc313807f009e004c03480930a1a19dc24980210bfe0204078402188760bac01040938026003c02780150bd610fc049849300fe10ec31380590bfe06e4078867b0cfa05c2049c43b002a013c00785eb087e189c03f849300b217fc040c2d102a6038c188406b8392124a034c013001e013c21d854d00d6143433b881d00d2202c075406b8ed61bb402c85ff178a315c47f401381021434027800f002a10ec0098b8f00d618642f5843f233217fc2498dbb0d0219fc313817f00fd0206027800f002a10ec0098b8f00d61a142e186ed0ed64664040807b0e921ea413181430c6102063b585c30dda345c26b8a2d0282050c09881db03ed01ae21d854d178a17fc02c89fd026a06b40924013801e013c03580b1274a) (ReplayFast.packedGroup 6 0xc113802511f60a8a001c07f0006124c21d8011004a57d2001c0030876004c00580350c3200240158029021e012c3be815f02c2030c0b34029800605fc00940178266049c09d815d028a018a009c43b0ec6153400586230e9615340058623002600fc0014011807a000a005c01d00070044005800308061d8c286843b103a05a41b6843b0c4601fcb3c8823104a00a406d8247078e005a014c07f0c4e196432b89730a1a19dc166401780fe189c28680c9033e289a005c4030876000c0088623001600d430c850d033e04b400b9273144d005e03f849302d2005c0d9807f0c4e196c32e8972802f01fc311967906d9004600880170016000c20187630c460db40b4843b0926010401d85ff020e19f433d802900fe189c3298047144e03240e4404780fe0f1c123403b8c2e043c07a803b259a02ea020c07f0926194c2db80b506d900462f1800b021e000c3118403087600d4008861907f61e042048407252a1a0c2bd873d03da03d41a240178016000c311840308761d8c02c85ff0f02004400b867d0cf601fc249836d0052289cafa862700fe01c4064401780b2041c2ff4011880600d450e400b8a9a000c311843b001610a400b85ff0022541c28640118006005c0b48041002201fc2e186850bfe188c2a6843b076e3bb4323401782d2000c00580410c4615340098017008e19cc00880f500f6046410e86450c8e14fc8988067026207f41a4406781ea06342c08954808f10ec3b190ae802f01fc0b480030082188c2a68013002e124c5d48c730f72074a020c07f0043124c00ac62328121532005c4930876000c311854d08060db436d81690ec60054286800b0b6a0db4192816f0b561d7c25f812d215e1a0401082df06f100861b686db02d2011200ac07f092605a400186230a9a0edc30d8e290b861a1400a80110c3603744d28112802b16bc3c480890082148423e83f31a5e1912009c43b0ec60712008c64f0335000e1b6801100060424087895b08761d8c201807d029e019c0c98025001206ac1fd857d046a004c503850c80271a3407b895b1a722f74a84889d0255002e433816c8007189c03f8011092616dc329854d12b6100c1b6816908761d8c07b82cb0026143433b8a35004216ac00a814d02de00cc1c6882f02fa002c17082df0006011c0658049077625d2009c4930026008205ac203092500862db816906da1b6c00fc8670089004e03f82cb01ee124c4ad836d023200540a684e1124602ec10a40118876004401a80090c320424087895b06da100c07b82cb029e019c0c99625035601ec2be80e3002614348bb85ab0f1234e468d81a30c8a198c0b1401380fe100c1b680130b560294aa5401381ee256c69c801f2a11004600888670926100c1b686db02d205b400980250022100c1b686db02d2008408585aa80431a144ad80332a12198c06f40138022219c249840306da1b6c0b4816d12b603dc09780d10b861a1406e80bd0c8e14fc89382048023100c21d80110012046c06b836d00f6004c28691770b5634e401080c50ac202d48d7913101f102d64ad811b0596053406b80e3019a04c2010cd390236035c00fc01f10e1004e08d80d70852124c1b68013016a16aa008c11b01ae056c010895b025e3d8c008806101ca03aa086c19f1485030e378815d018502ee05d813080df4fac0b84007800e1fa40998196800f001c03740c3832e0434400803d0185060e1a5894d0311031e099810f024e0e9409d96fc818705fc0cc8d3504a1027637a809d021e060c06380c30e3a21c4045857c80fb256c04e810901ee01f20c1c109129a097495a8f1d0c862f9c2be41818dea043c07d81fb2e6104763b885c30d0a0374002894929c605ac0c0407d823a0b2c01381ab1ec601f204ec41d04b6060a003c09d000d03a6074800681e703cc00341a3863e001a0cec9e3000d06660f28006818f031c003412f825e001a0cbd04f000d06564708006832715e4003418f8552001a0c4ce5b000d056e0ad8006830b0b9c0034183870a001a0bfc549000d05ee48f800682f32734003417588ce001a0b9c183000d05c66ed800682df0d7c003416791a6001a04bc097000d01d603a800682c72334003401f8862001a007c00f003d057ebbd800682ab48ac00341538f16001a0a8c00f0799053eb8e80068293554c0034145a952001a0a0d4db000d04fe660800682734f2c0034137a81e001a09ace55000d04ce93d8006825735e400341299dea001a093ce17000d04966d680068247334c003411d93ee001a08dc35b000d0466171800682230c8c003410f85ca001a086c3d9000d04261e78006820b0f84003410383c2001a080c1e3000d03fe0f3800681f7076400340f786de001a07ac35d000d03c61b880068097001c1ba81e7049e012a056c7710d0a170c30d82c6806b001c1729395015a00d4438894d01f2030c29b8bbe81bb1a141ca4099800e0dd43b88fa3198225841a0405b800a538c02d4035800e02b412e92b50dfa49ec3f18128804700d429e808b036a05d40118224811720f429e8a5080d31a1400380dd00d2198c0294069896602640454065800e1dc4b9980651ec601a2076c00712b60b2c3b880dd0a2611fc9e585ad1b824c74a7181950ee9029e00382e30ee20034100940f19823264957819119ee25849a540a393ae001a02ec0a3000e))) (q (q (ReplayFast.packedGroup 6 0xdb44a681170c9e1e84060400f800a13fc09b4009800a1bd40458224800f01fc0048169087600342a6800f0bfe1db400880071b9e188a008c5f900fd001e0028001000601fc07b85ab06da124c052881502d20034003850d0d0a01a429d8def0e16073445281170bba193c055805302720442003c0010006001c40b8819092620542d5836d02d2003430785b5013e1b7c37080d50bde4c6434080b8801f0014004813f026e06444d8800f01660232007c001000a1bd40118074801300140b4808108761db4004807f000a06044a6800d01b6193c0364009800601fc007862300120db2007c005013a001404085ff005a013c2a68867178a000c28684930b6a10a4069836d02d2206440b80452632024456e81f4801b000c03f80050f721f34054836c800f1cc4002c07f000a124c05f8012800b000403f800d12ba1bbc3dc80070b56124c05f80ff0e5a1244a6a800f0106194c002922900de00fa002c07f017e00144fc8622800f000403f8493017e00544ae80110006100c30c880d000e0014015401580fe00343778493017e01343dc8013801e00460e48082801f000c00280070f0a100c21d87811022039a003c00d001e00440c58013000d004603f800f01060014010400f800201fc006800f12ba005c0cb400f8006004421d800d08061bbc00980150a1a28840ab800f129a19cc8af8667018100569f580188027040c0fc82f08023000c21d8403000a188c408876313fd003e058833709fe031a006c00100fe000c0b2800b81060db43e6816900d500260d7854c800b100c0028009001a003c3c286190dc6020c09488670015003e006800502360144091811901fe04aa006c005128e03dc006810f02125894709400d801e0014041800d0a1a16f434e81690806002430c86e3003d003e0008005001a1a7418b800902f207b43ed400d801a000418b836d001218640528010801b000c000807f062e0db40b484030012186440686e312ba0014041800d0bfe07c42a6849301b21c343858f2104821284024800e801b013c07b81190246248c077819480132dac002c00102ca100c00280030bfe10ec0948146800b0004002816500fe065c6c88492800b00040018403000a16ac004861908760594094854d001a143401c8a16801b052c00140098002000c201843b02ca04a42a6808f0002059407f812900360502002c005001a00040b286ef01ee054a002c001080610ec0b280050bfe0024094854c801340bc00140058002059408d812901fe05d40af817b00f6050409a815d0cc601e2001c5eb000301fc00180010012188c00280af012a0072002c005002600360128034800b0004001876500ee21c40069001129a00540028056802f0ebc0de401580fe00540128009003a188a00ac00300520002006c07f0002000c3b2807710e2002431186ed017e2f44031800d00ba004c01281bd1b9e0ebc2a6813b002e073c0a48cab0309004e01e8000801b000c07480008013000c04d800180fe000431180270002188c00685ff002610ec004807f0876124c0098653017e38c403f8003002a124c0098653017e05dc19f8040802b01fc0008623002a009e1138095004a007200ac001001a004c21d8781140a01fc21d84930026194c05f8e31001a000421d8003012e183431185ff0f7205dc41481070ce6005415886b50589005603f800109260054009400180060004285843a800301fc01d84930026194c05f8041002600c428686770076003424985b7066600cc42885af0006004c018850d12b6003424980bf01e218a40008a75022a34dc43388df0212009a019c003105200ca01dc003012e03c4076803180fe124c0098653017e000c01d803100830294859403b80fe003424980130ca616dc05f80030c1a025c01885f5014a37a407881a1010e144c20e80d0801b01fc24980130ca602fc00685ab014a00ec01fc50d0c1e42ca01dc07f002600fc2498653017e000c0498e310875003601d800d000500d603f8035092500fe001952102ed00d632980bf01b5004e025850d008210a400985ff007e0d8404186230876124c1b691c30a9a00d430c80470085004e0258041007e004a021c07f0c4e59e4038851d12e1004e04180030ee20034100801301ea2754021823b10e2016a025c07f007e012c0018623017e0164012805f0a9a015408e405f9b9e01fa02cc083000600d421e80848097020c01f8003027e04dc05180ef0d8213fa020c07f010600fc31180bf00060104286805f0f02012c37a8829006a153402c823f266e1ec202cc07f0c4615341db886701c1012e03f84930c4610ec1b6861900b2196c32e96790c4e012a02fc083007e000c04c801280bb0194001405980fe02fc0d9404b92e2011e311843b021a28ba020c0ad000500fe01f8041008e010c4ad80030ee203dc165818f02aa2224438806129c5011e00180a1008200fc02f80331a720414a718d3700c1010601f800301e203b201fc003006200fc021868512b61dc407b82cb031e0554445888910e2538c0d29204807f1a144ad80f1035a186caf186d10b5a21c409c82c9094500ee02e8002805300d40394013800603d405180a68013241c28640038006089c0128009005201fc0098622805302542a6401d8a9a004e1db81bc8023355403f4009803a0022005c0bf092616dc02240098806) (ReplayFast.packedGroup 3 0x14074800d00fe10ec14e800700fe000400280090e9e10ec5c78f8b026d0026002800300fe0024249836d0b8604fc09b800f0d2e13646b9858b00161912004c00d00fe002414e843a80130014074854d09260024001807f0c4e10ec286874f019d0026001801109260db400481208023001c30c400b8c9e045a004c02f0009001e0028007107600243b5812505423da4a34816b01fa11f446280b70955002603f80030016001e002807f001a10ec0038009053a060a004c001000a01fc00380a9006e188c2a683b7001a06f2003c07f0876003414e80050876001c0c08493013a0024007876d0f020014001807f0302)) (q (ReplayFast.packedGroup 2 0x544134879b01b21ba400180090eda17fc21d81cb027a047c5f2852a801f000c00880090bfe0afc21d400b800e0004008800908762e3c51780110006002c2a6849306da04840028001000e03dc084810f009e01ec0b9810101f6067443881430dee086426580f326b5002e0018011001217fc818843a8013) (q (ReplayFast.packedGroup 1 0x10ec14e8001000e0044004843b171e28bc0008007000a01fc31380110006003424980bf0016003c08789f10a1a0e0c223843b171e3d446ae818702b2) (ReplayFast.packedGroup 0 0x8807f0006000405f93ff09250006041800d00fe))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  intro h60 h64 h84 h106 h112 h122 h123 h125 h173
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z2801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z933 84),Z3922,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1538,Z2214⟩,⟨⟨Z315,Z2906,Z315,Z315⟩,⟨(R u70 Z1100 70),Z3996,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1675 65),Z2401⟩,⟨⟨(R Z549 u140 140),Z3198,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1277,Z4083,Z1277,Z1277⟩,Z1830,Z2541⟩,⟨⟨(R Z709 u143 143),Z3385,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨(R u84 Z1421 84),(R Z4159 u60 60),(R u84 Z1421 84),(R u84 Z1421 84)⟩,(R u71 Z1991 71),(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2821,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z988 84),Z3942,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1564,Z2259⟩,⟨⟨(R u65 Z408 65),(R u57 Z2924 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1710,Z2425⟩,⟨⟨Z578,(R Z3237 u191 191),Z578,Z578⟩,⟨(R Z1320 u122 122),Z4100,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1851,Z2580⟩,⟨⟨Z771,Z3501,Z771,Z771⟩,Z1468,(R u112 Z2039 112),Z2727⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2846,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1013,Z3960,Z1013,Z1013⟩,Z1584,Z2317⟩,⟨⟨Z459,(R u57 Z3010 57),Z459,Z459⟩,⟨(R u84 Z1196 84),Z4048,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1760,(R u112 Z2475 112)⟩,⟨⟨Z622,Z3297,Z622,Z622⟩,⟨Z1360,(R Z4118 u106 106),Z1360,Z1360⟩,(R Z1900 u69 69),Z2626⟩,⟨⟨(R u65 Z830 65),Z3696,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R u57 Z2080 57),Z2757⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2883 u64 64) u184 184),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z3978,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,(R Z2353 u48 48)⟩,⟨⟨Z504,(R u57 Z3106 57),Z504,Z504⟩,⟨(R u57 Z1235 57),Z4065,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1797,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z668 70),Z3318,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1405,Z4136,Z1405,Z1405⟩,(R u70 Z1941 70),Z2653⟩,⟨⟨Z880,Z3904,Z880,Z880⟩,Z1518,(R Z2143 u170 170),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z3928,Z942,Z942⟩,Z1544,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4002,Z1110,Z1110⟩,(R u65 Z1682 65),(R u112 Z2411 112)⟩,⟨⟨Z554,(R (R Z3205 u122 122) u125 125),Z554,Z554⟩,⟨(R Z1291 u154 154),(R Z4087 u60 60),(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1836,Z2560⟩,⟨⟨(R u71 Z721 71),Z3415,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1451 u157 157),Z4163,(R Z1451 u157 157),(R Z1451 u157 157)⟩,(R u71 Z1999 71),(R u84 Z2692 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z992 84),Z3948,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1569,Z2269⟩,⟨⟨Z417,(R u57 Z2928 57),Z417,Z417⟩,⟨(R u71 Z1153 71),Z4019,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,(R u112 Z2463 112)⟩,⟨⟨Z590,Z3257,Z590,Z590⟩,⟨Z1328,Z4104,Z1328,Z1328⟩,Z1869,(R Z2589 u122 122)⟩,⟨⟨(R u112 Z778 112),Z3546,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1478 u125 125),(R u112 Z2048 112),Z2738⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2853,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z3966,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1608 u160 160),(R Z2326 u125 125)⟩,⟨⟨(R Z473 u106 106),(R u57 Z3014 57),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1204,(R Z4052 u106 106),Z1204,Z1204⟩,Z1774,(R u112 Z2479 112)⟩,⟨⟨(R Z631 u69 69),Z3301,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1372 u123 123),(R Z4122 u106 106),(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1905,Z2633⟩,⟨⟨(R u65 Z837 65),Z3757,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1499,(R u121 Z2107 121),Z2761⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2888,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),Z3984,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1630,Z2363⟩,⟨⟨Z512,(R u57 Z3116 57),Z512,Z512⟩,⟨(R u121 Z1252 121),Z4070,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1802,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z676 70),Z3328,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u84 Z1409 84),Z4147,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u70 Z1949 70),Z2676⟩,⟨⟨Z889,Z3910,Z889,Z889⟩,Z1523,Z2180,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z980 84),Z3932,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1549,Z2227⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2916 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4006,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1693,(R u112 Z2415 112)⟩,⟨⟨Z564,(R Z3210 u122 122),Z564,Z564⟩,⟨(R Z1295 u154 154),(R Z4091 u106 106),(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1840,(R Z2565 u178 178)⟩,⟨⟨(R u71 Z729 71),Z3446,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1455,Z4167,Z1455,Z1455⟩,(R u71 Z2004 71),Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z996 84),Z3952,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1573,Z2303⟩,⟨⟨Z431,(R u121 Z2944 121),Z431,Z431⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,(R Z1744 u106 106),(R u112 Z2467 112)⟩,⟨⟨(R Z602 u5 5),(R Z3262 u123 123),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1346 u155 155),Z4109,(R Z1346 u155 155),(R Z1346 u155 155)⟩,Z1881,Z2594⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,Z1482,Z2060,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2857,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,(R (R Z1613 u64 64) u160 160),Z2334⟩,⟨⟨Z481,Z3097,Z481,Z481⟩,⟨(R u57 Z1220 57),Z4057,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1780,(R u112 Z2484 112)⟩,⟨⟨(R u6 Z644 6),Z3305,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1376,Z4127,Z1376,Z1376⟩,(R u6 Z1920 6),(R Z2642 u123 123)⟩,⟨⟨Z863,Z3854,Z863,Z863⟩,Z1509,Z2128,Z2766⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2895,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z3988,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,(R Z2380 u106 106)⟩,⟨⟨Z521,(R u57 Z3123 57),Z521,Z521⟩,⟨(R u121 Z1260 121),(R Z4074 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1821 u164 164),(R u121 Z2522 121)⟩,⟨⟨Z686,Z3372,Z686,Z686⟩,⟨Z1413,Z4151,Z1413,Z1413⟩,Z1958,(R u84 Z2680 84)⟩,⟨⟨Z916,Z3914,Z916,Z916⟩,Z1529,(R Z2194 u171 171),Z2790⟩⟩⟩,⟨⟨⟨⟨Z35,Z2815,Z35,Z35⟩,⟨(R u84 Z984 84),Z3936,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1555,(R u112 Z2255 112)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2920 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4010 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1701,Z2420⟩,⟨⟨Z574,(R (R Z3233 u64 64) u191 191),Z574,Z574⟩,⟨Z1306,Z4096,Z1306,Z1306⟩,Z1847,Z2570⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,Z1460,Z2023,(R Z2722 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z3956,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1579,Z2309⟩,⟨⟨Z442,(R u57 Z2953 57),Z442,Z442⟩,⟨(R u84 Z1190 84),Z4028,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1749,(R u112 Z2471 112)⟩,⟨⟨Z613,(R u112 Z3293 112),Z613,Z613⟩,⟨Z1353,(R Z4113 u106 106),Z1353,Z1353⟩,Z1889,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z821 65),Z3645,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R u57 Z2072 57),Z2753⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2866,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,(R Z3974 u60 60),Z1043,Z1043⟩,Z1620,Z2339⟩,⟨⟨Z495,(R (R Z3101 u122 122) u123 123),Z495,Z495⟩,⟨(R u57 Z1229 57),Z4061,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1789,Z2488⟩,⟨⟨(R u6 Z653 6),(R u112 Z3309 112),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1400 u20 20) u60 60),Z4131,(R (R Z1400 u20 20) u60 60),(R (R Z1400 u20 20) u60 60)⟩,(R u6 Z1925 6),(R Z2646 u123 123)⟩,⟨⟨(R u84 Z873 84),Z3898,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1513,(R Z2139 u170 170),Z2771⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2901,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z3992,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z526,(R (R Z3180 u64 64) u190 190),Z526,Z526⟩,⟨Z1271,Z4078,Z1271,Z1271⟩,Z1826,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z697 7),Z3378,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1417,(R Z4155 u60 60),Z1417,Z1417⟩,(R u7 Z1973 7),Z2684⟩,⟨⟨(R u84 Z926 84),(R Z3918 u106 106),(R u84 Z926 84),(R u84 Z926 84)⟩,Z1533,Z2201,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2802,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z3925,Z935,Z935⟩,Z1540,(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z3997,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1676 65),(R Z2404 u48 48)⟩,⟨⟨(R Z550 u140 140),Z3199,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1280,Z4084,Z1280,Z1280⟩,Z1831,Z2553⟩,⟨⟨(R u71 Z714 71),Z3386,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,Z4160,Z1428,Z1428⟩,(R u71 Z1993 71),(R u84 Z2689 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z989 84),Z3943,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1565,(R u112 Z2266 112)⟩,⟨⟨(R u65 Z409 65),(R u57 Z2925 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4016,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1720,Z2427⟩,⟨⟨Z579,Z3245,Z579,Z579⟩,⟨(R Z1321 u122 122),Z4101,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1852,Z2583⟩,⟨⟨(R u112 Z772 112),Z3505,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1471,(R u112 Z2042 112),Z2729⟩⟩,⟨⟨⟨Z189,Z2847,Z189,Z189⟩,⟨Z1019,Z3961,Z1019,Z1019⟩,Z1585,Z2320⟩,⟨⟨(R Z469 u106 106),(R u57 Z3011 57),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1198,Z4049,Z1198,Z1198⟩,Z1763,(R u112 Z2476 112)⟩,⟨⟨Z625,(R u112 Z3298 112),Z625,Z625⟩,⟨Z1365,(R Z4119 u106 106),Z1365,Z1365⟩,(R Z1901 u69 69),Z2627⟩,⟨⟨(R u65 Z832 65),Z3746,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1494,(R u121 Z2102 121),Z2758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2884 u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z3979,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1627,(R u112 Z2357 112)⟩,⟨⟨Z506,(R u57 Z3110 57),Z506,Z506⟩,⟨(R u121 Z1246 121),(R Z4066 u106 106),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z670 70),Z3319,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u84 Z1406 84),(R Z4137 u60 60),(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u70 Z1944 70),Z2659⟩,⟨⟨(R u84 Z882 84),Z3907,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1519,Z2170,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z3929,Z950,Z950⟩,Z1545,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4003,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1684 65),(R u112 Z2412 112)⟩,⟨⟨Z555,(R (R Z3206 u122 122) u125 125),Z555,Z555⟩,⟨(R Z1292 u154 154),Z4088,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1837,(R Z2562 u178 178)⟩,⟨⟨(R u71 Z723 71),Z3424,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1452 u157 157),Z4164,(R Z1452 u157 157),(R Z1452 u157 157)⟩,(R u71 Z2000 71),(R u84 Z2693 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2834,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z993 84),Z3949,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1570,(R Z2273 u106 106)⟩,⟨⟨Z421,(R (R u57 Z2929 57) u185 185),Z421,Z421⟩,⟨(R u71 Z1155 71),Z4020,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1741 u106 106),(R u112 Z2464 112)⟩,⟨⟨Z592,(R (R Z3258 u123 123) u125 125),Z592,Z592⟩,⟨Z1330,Z4106,Z1330,Z1330⟩,(R Z1874 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u112 Z781 112),Z3550,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1479 u125 125),Z2049,Z2742⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2854,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1031,Z3967,Z1031,Z1031⟩,(R (R Z1609 u64 64) u160 160),(R Z2327 u125 125)⟩,⟨⟨Z474,(R u57 Z3015 57),Z474,Z474⟩,⟨(R u84 Z1207 84),Z4053,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1775,(R u112 Z2481 112)⟩,⟨⟨(R Z632 u69 69),(R u112 Z3302 112),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1373 u123 123),Z4123,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1912 6),Z2636⟩,⟨⟨Z840,Z3817,Z840,Z840⟩,Z1500,(R u121 Z2109 121),Z2762⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2889,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z3985,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1634,Z2365⟩,⟨⟨Z513,(R u57 Z3117 57),Z513,Z513⟩,⟨(R u121 Z1255 121),Z4071,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1804,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z677 70),Z3351,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u84 Z1410 84),Z4148,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u70 Z1950 70),(R u84 Z2677 84)⟩,⟨⟨Z896,Z3911,Z896,Z896⟩,Z1525,Z2188,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2812,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z981 84),(R Z3933 u60 60),(R u84 Z981 84),(R u84 Z981 84)⟩,Z1550,Z2232⟩,⟨⟨(R u1 Z379 1),(R u57 Z2917 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4007,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1695,(R u112 Z2416 112)⟩,⟨⟨Z568,Z3211,Z568,Z568⟩,⟨Z1296,Z4092,Z1296,Z1296⟩,Z1841,(R Z2566 u178 178)⟩,⟨⟨(R u71 Z730 71),Z3469,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2005,Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2838,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),Z3953,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1575,Z2304⟩,⟨⟨Z434,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z434,Z434⟩,⟨Z1172,Z4025,Z1172,Z1172⟩,(R Z1745 u106 106),(R u112 Z2468 112)⟩,⟨⟨Z609,(R (R Z3263 u123 123) u125 125),Z609,Z609⟩,⟨(R Z1347 u155 155),(R Z4110 u60 60),(R Z1347 u155 155),(R Z1347 u155 155)⟩,Z1883,Z2607⟩,⟨⟨(R u1 Z795 1),Z3610,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,Z2064,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2858,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,Z1616,Z2335⟩,⟨⟨Z484,Z3098,Z484,Z484⟩,⟨(R u57 Z1223 57),Z4058,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1783,(R u112 Z2485 112)⟩,⟨⟨(R u6 Z647 6),(R u112 Z3306 112),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4128,Z1378,Z1378⟩,(R u6 Z1921 6),Z2643⟩,⟨⟨(R Z866 u20 20),Z3866,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1510,Z2130,Z2767⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2896,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z3989,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,Z2382⟩,⟨⟨Z522,(R u57 Z3124 57),Z522,Z522⟩,⟨(R u121 Z1261 121),Z4075,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1823 u164 164),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z691 7),Z3373,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1414,Z4152,Z1414,Z1414⟩,(R u7 Z1965 7),Z2681⟩,⟨⟨(R Z919 u20 20),Z3915,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1530,(R Z2195 u171 171),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z985 84),Z3937,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1561,(R u112 Z2256 112)⟩,⟨⟨(R u65 Z402 65),(R u57 Z2921 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1704,Z2421⟩,⟨⟨Z575,(R (R Z3234 u64 64) u191 191),Z575,Z575⟩,⟨(R Z1317 u122 122),Z4097,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1848,Z2571⟩,⟨⟨Z745,Z3489,Z745,Z745⟩,Z1462,(R Z2033 u48 48),(R Z2723 u181 181)⟩⟩,⟨⟨⟨Z141,Z2843,Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z3957 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1581,Z2311⟩,⟨⟨Z448,(R u57 Z2954 57),Z448,Z448⟩,⟨Z1191,(R Z4029 u60 60),Z1191,Z1191⟩,Z1751,(R u112 Z2472 112)⟩,⟨⟨Z616,Z3294,Z616,Z616⟩,⟨Z1354,(R Z4114 u106 106),Z1354,Z1354⟩,Z1890,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z824 65),Z3663,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R u57 Z2074 57),Z2754⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2871,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z3975,Z1045,Z1045⟩,Z1621,Z2346⟩,⟨⟨Z496,(R (R Z3102 u122 122) u123 123),Z496,Z496⟩,⟨(R u57 Z1231 57),Z4062,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1794,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z661 70),(R u112 Z3310 112),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1402,Z4133,Z1402,Z1402⟩,(R u70 Z1935 70),Z2647⟩,⟨⟨(R u84 Z875 84),Z3900,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1514,(R Z2140 u170 170),Z2776⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2902,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),(R Z3993 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨Z527,(R (R Z3181 u64 64) u190 190),Z527,Z527⟩,⟨Z1272,(R Z4079 u106 106),Z1272,Z1272⟩,Z1827,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z703 7),Z3380,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u84 Z1418 84),Z4156,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u7 Z1976 7),Z2685⟩,⟨⟨(R u84 Z928 84),Z3919,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1534,Z2205,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z3926,Z937,Z937⟩,Z1541,(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z3998,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),(R u112 Z2409 112)⟩,⟨⟨(R Z551 u140 140),Z3200,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1283,Z4085,Z1283,Z1283⟩,Z1832,Z2554⟩,⟨⟨(R u71 Z717 71),Z3388,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1449 u157 157),Z4161,(R Z1449 u157 157),(R Z1449 u157 157)⟩,(R u71 Z1994 71),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2824,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z990 84),Z3944,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1566,(R u112 Z2267 112)⟩,⟨⟨(R u65 Z411 65),(R u57 Z2926 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4017,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1722,Z2434⟩,⟨⟨Z580,Z3246,Z580,Z580⟩,⟨Z1322,(R Z4102 u106 106),Z1322,Z1322⟩,Z1860,Z2586⟩,⟨⟨(R u112 Z775 112),Z3519,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1476 u125 125),Z2043,Z2730⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2849,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z3962,Z1022,Z1022⟩,Z1586,(R Z2323 u125 125)⟩,⟨⟨(R Z471 u106 106),(R u57 Z3012 57),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u84 Z1200 84),Z4050,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1768,(R u112 Z2477 112)⟩,⟨⟨(R Z627 u69 69),Z3299,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1370 u123 123),(R (R Z4120 u60 60) u106 106),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z1902 u69 69),Z2630⟩,⟨⟨(R u65 Z834 65),Z3749,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1496,(R u121 Z2104 121),Z2759⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2886,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z3980,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1628,(R u112 Z2358 112)⟩,⟨⟨Z507,(R u57 Z3111 57),Z507,Z507⟩,⟨(R u121 Z1249 121),Z4067,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3320,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1407,Z4138,Z1407,Z1407⟩,(R u70 Z1946 70),Z2674⟩,⟨⟨(R u84 Z884 84),Z3908,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1520,Z2175,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z978 84),Z3930,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1546,Z2223⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2914 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4004,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1685 65),(R u112 Z2413 112)⟩,⟨⟨Z556,(R (R Z3207 u122 122) u125 125),Z556,Z556⟩,⟨(R Z1293 u154 154),Z4089,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1838,(R Z2563 u178 178)⟩,⟨⟨(R u71 Z726 71),Z3425,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1453 u157 157),(R Z4165 u60 60),(R Z1453 u157 157),(R Z1453 u157 157)⟩,(R u71 Z2002 71),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z994 84),Z3950,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1571,Z2276⟩,⟨⟨Z425,(R u121 Z2942 121),Z425,Z425⟩,⟨(R u71 Z1156 71),(R Z4021 u106 106),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1742,(R u112 Z2465 112)⟩,⟨⟨Z596,(R (R Z3259 u123 123) u125 125),Z596,Z596⟩,⟨(R Z1344 u155 155),Z4107,(R Z1344 u155 155),(R Z1344 u155 155)⟩,Z1879,(R Z2592 u122 122)⟩,⟨⟨(R u112 Z784 112),Z3581,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1480 u125 125),(R u112 Z2051 112),Z2745⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2855,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,(R (R Z1610 u64 64) u160 160),(R Z2328 u125 125)⟩,⟨⟨Z478,Z3095,Z478,Z478⟩,⟨Z1213,Z4054,Z1213,Z1213⟩,Z1777,(R u112 Z2482 112)⟩,⟨⟨Z633,Z3303,Z633,Z633⟩,⟨(R Z1374 u123 123),Z4125,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1502,(R Z2112 u106 106),Z2764⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2890,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z3986,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1635,(R u112 Z2369 112)⟩,⟨⟨Z516,(R u57 Z3118 57),Z516,Z516⟩,⟨(R u121 Z1257 121),Z4072,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1810,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z679 70),Z3352,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1411,Z4149,Z1411,Z1411⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨Z898,Z3912,Z898,Z898⟩,Z1526,(R Z2191 u171 171),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z982 84),(R Z3934 u60 60),(R u84 Z982 84),(R u84 Z982 84)⟩,Z1552,Z2238⟩,⟨⟨(R Z391 u137 137),(R u57 Z2918 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,(R u112 Z2418 112)⟩,⟨⟨Z569,Z3231,Z569,Z569⟩,⟨Z1297,Z4093,Z1297,Z1297⟩,Z1842,(R Z2567 u178 178)⟩,⟨⟨(R u71 Z732 71),Z3471,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2011,Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z3954,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1576,Z2306⟩,⟨⟨Z437,(R u57 Z2951 57),Z437,Z437⟩,⟨Z1178,Z4026,Z1178,Z1178⟩,Z1746,(R u112 Z2469 112)⟩,⟨⟨Z610,Z3291,Z610,Z610⟩,⟨(R Z1348 u155 155),Z4111,(R Z1348 u155 155),(R Z1348 u155 155)⟩,Z1884,(R Z2615 u179 179)⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,(R u57 Z2067 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2859,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z3972,Z1039,Z1039⟩,Z1617,Z2336⟩,⟨⟨Z490,(R (R Z3099 u122 122) u123 123),Z490,Z490⟩,⟨(R u57 Z1225 57),Z4059,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1784,(R u112 Z2486 112)⟩,⟨⟨(R u6 Z648 6),(R u112 Z3307 112),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1381,(R Z4129 u60 60),Z1381,Z1381⟩,(R u6 Z1923 6),(R Z2644 u123 123)⟩,⟨⟨(R Z868 u20 20),Z3868,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1511,Z2132,Z2768⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2897,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z3990,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,Z2393⟩,⟨⟨Z524,Z3158,Z524,Z524⟩,⟨Z1263,Z4076,Z1263,Z1263⟩,(R Z1824 u164 164),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z694 7),Z3375,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u84 Z1415 84),Z4153,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u7 Z1967 7),(R u84 Z2682 84)⟩,⟨⟨(R Z921 u20 20),Z3916,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1531,(R Z2196 u171 171),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2819,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z986 84),Z3938,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1562,Z2257⟩,⟨⟨(R u65 Z403 65),(R u57 Z2922 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1705,Z2422⟩,⟨⟨Z576,(R (R Z3235 u64 64) u191 191),Z576,Z576⟩,⟨(R Z1318 u122 122),Z4098,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1849,Z2574⟩,⟨⟨(R Z761 u48 48),Z3491,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1465,(R Z2035 u48 48),(R Z2724 u181 181)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z2844,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1003 84),(R Z3958 u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1582,Z2313⟩,⟨⟨Z450,(R u57 Z2955 57),Z450,Z450⟩,⟨Z1193,Z4030,Z1193,Z1193⟩,Z1752,(R u112 Z2473 112)⟩,⟨⟨Z618,Z3295,Z618,Z618⟩,⟨Z1356,(R Z4116 u106 106),Z1356,Z1356⟩,Z1892,(R Z2620 u179 179)⟩,⟨⟨(R u65 Z826 65),Z3668,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,(R u57 Z2076 57),Z2755⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2880 u64 64) u184 184),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z3976,Z1048,Z1048⟩,Z1623,Z2348⟩,⟨⟨Z501,(R Z3103 u123 123),Z501,Z501⟩,⟨(R u57 Z1232 57),Z4063,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1795,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z664 70),Z3312,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u84 Z1403 84),Z4134,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u70 Z1938 70),Z2648⟩,⟨⟨Z876,Z3902,Z876,Z876⟩,Z1516,(R Z2141 u170 170),Z2779⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2903,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),(R Z3994 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z528,(R Z3183 u190 190),Z528,Z528⟩,⟨Z1274,Z4080,Z1274,Z1274⟩,Z1828,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z704 7),Z3382,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u84 Z1419 84),Z4157,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R u7 Z1978 7),(R u84 Z2686 84)⟩,⟨⟨(R u84 Z929 84),Z3920,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1535,Z2207,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2804,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z3927,Z939,Z939⟩,Z1543,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4001,Z1105,Z1105⟩,(R u65 Z1681 65),(R u112 Z2410 112)⟩,⟨⟨(R Z553 u140 140),Z3204,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R Z1290 u154 154),Z4086,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1833,Z2557⟩,⟨⟨(R u71 Z720 71),Z3390,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1450 u157 157),(R Z4162 u60 60),(R Z1450 u157 157),(R Z1450 u157 157)⟩,(R u71 Z1997 71),(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2829,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z991 84),Z3947,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1567,(R u112 Z2268 112)⟩,⟨⟨(R u65 Z412 65),(R u57 Z2927 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),Z4018,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1725,(R u112 Z2462 112)⟩,⟨⟨Z586,Z3247,Z586,Z586⟩,⟨Z1327,Z4103,Z1327,Z1327⟩,Z1866,(R Z2588 u122 122)⟩,⟨⟨Z777,Z3524,Z777,Z777⟩,(R Z1477 u125 125),(R u112 Z2045 112),Z2736⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2850,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z3965,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,(R Z2325 u125 125)⟩,⟨⟨(R Z472 u106 106),(R u57 Z3013 57),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u84 Z1202 84),Z4051,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1773,(R u112 Z2478 112)⟩,⟨⟨(R Z628 u69 69),(R u112 Z3300 112),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1371 u123 123),(R Z4121 u106 106),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z1903 u69 69),Z2632⟩,⟨⟨(R u65 Z835 65),Z3756,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1497,(R u121 Z2106 121),Z2760⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2887,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z3983,Z1057,Z1057⟩,Z1629,(R u112 Z2359 112)⟩,⟨⟨Z510,(R u57 Z3112 57),Z510,Z510⟩,⟨(R u121 Z1251 121),Z4068,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z674 70),Z3321,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1408,Z4139,Z1408,Z1408⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R u84 Z886 84),Z3909,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1522,Z2177,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2808,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z979 84),Z3931,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1547,Z2225⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2915 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4005,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1687,(R u112 Z2414 112)⟩,⟨⟨Z562,(R (R Z3209 u122 122) u125 125),Z562,Z562⟩,⟨(R Z1294 u154 154),Z4090,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1839,(R Z2564 u178 178)⟩,⟨⟨(R u71 Z727 71),Z3427,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1454 u157 157),(R Z4166 u60 60),(R Z1454 u157 157),(R Z1454 u157 157)⟩,(R u71 Z2003 71),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2836,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z995 84),Z3951,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1572,Z2277⟩,⟨⟨Z428,(R u121 Z2943 121),Z428,Z428⟩,⟨Z1158,Z4022,Z1158,Z1158⟩,(R Z1743 u106 106),(R u112 Z2466 112)⟩,⟨⟨Z599,(R (R Z3260 u123 123) u125 125),Z599,Z599⟩,⟨(R Z1345 u155 155),Z4108,(R Z1345 u155 155),(R Z1345 u155 155)⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z786,Z3582,Z786,Z786⟩,Z1481,(R u112 Z2054 112),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2856,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,(R (R Z1612 u64 64) u160 160),Z2329⟩,⟨⟨Z480,Z3096,Z480,Z480⟩,⟨Z1216,Z4056,Z1216,Z1216⟩,Z1778,(R u112 Z2483 112)⟩,⟨⟨(R u6 Z641 6),(R u112 Z3304 112),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4126,Z1375,Z1375⟩,(R u6 Z1918 6),(R Z2641 u123 123)⟩,⟨⟨Z854,Z3825,Z854,Z854⟩,Z1508,Z2124,Z2765⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2891,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1636,(R u112 Z2371 112)⟩,⟨⟨Z519,(R u57 Z3122 57),Z519,Z519⟩,⟨(R u121 Z1258 121),Z4073,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1820 u164 164),(R u121 Z2519 121)⟩,⟨⟨Z682,Z3353,Z682,Z682⟩,⟨(R u84 Z1412 84),(R Z4150 u60 60),(R u84 Z1412 84),(R u84 Z1412 84)⟩,Z1952,Z2679⟩,⟨⟨Z913,Z3913,Z913,Z913⟩,Z1528,(R Z2193 u171 171),Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2814,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z983 84),Z3935,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1553,(R u112 Z2254 112)⟩,⟨⟨(R u65 Z396 65),(R u57 Z2919 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4009 u60 60),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1699,Z2419⟩,⟨⟨Z570,(R (R Z3232 u64 64) u191 191),Z570,Z570⟩,⟨Z1303,Z4095,Z1303,Z1303⟩,Z1846,Z2568⟩,⟨⟨Z735,Z3472,Z735,Z735⟩,Z1459,Z2017,(R Z2721 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1000 84),Z3955,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1578,Z2307⟩,⟨⟨Z440,(R u57 Z2952 57),Z440,Z440⟩,⟨(R Z1184 u20 20),Z4027,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1748,(R u112 Z2470 112)⟩,⟨⟨Z612,Z3292,Z612,Z612⟩,⟨Z1349,Z4112,Z1349,Z1349⟩,Z1886,(R Z2616 u179 179)⟩,⟨⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1485,(R u57 Z2070 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2862,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,(R Z3973 u60 60),Z1041,Z1041⟩,Z1619,Z2337⟩,⟨⟨Z493,(R (R Z3100 u122 122) u123 123),Z493,Z493⟩,⟨(R u57 Z1226 57),(R Z4060 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1786,(R u112 Z2487 112)⟩,⟨⟨(R u6 Z650 6),Z3308,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,Z4130,Z1387,Z1387⟩,(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨(R u84 Z872 84),Z3896,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1512,(R Z2138 u170 170),Z2770⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z3991,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2394⟩,⟨⟨Z525,(R (R Z3179 u64 64) u190 190),Z525,Z525⟩,⟨Z1269,Z4077,Z1269,Z1269⟩,(R Z1825 u164 164),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z695 7),Z3376,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u84 Z1416 84),Z4154,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u7 Z1968 7),(R u84 Z2683 84)⟩,⟨⟨(R u84 Z925 84),(R Z3917 u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,Z1532,Z2198,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2820,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z987 84),Z3940,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1563,Z2258⟩,⟨⟨(R u65 Z405 65),(R u57 Z2923 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1707,Z2424⟩,⟨⟨Z577,(R (R Z3236 u64 64) u191 191),Z577,Z577⟩,⟨(R Z1319 u122 122),(R Z4099 u60 60),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1850,Z2579⟩,⟨⟨(R u112 Z769 112),Z3498,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1466,Z2038,(R Z2726 u181 181)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2845,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,Z1583,Z2315⟩,⟨⟨Z453,(R u57 Z2956 57),Z453,Z453⟩,⟨(R u84 Z1194 84),Z4031,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1754,(R u112 Z2474 112)⟩,⟨⟨Z619,(R u112 Z3296 112),Z619,Z619⟩,⟨Z1359,(R Z4117 u106 106),Z1359,Z1359⟩,Z1895,Z2623⟩,⟨⟨(R u65 Z828 65),Z3689,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1492,(R u57 Z2078 57),Z2756⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2881 u64 64) u184 184),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z3977,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,(R Z2351 u48 48)⟩,⟨⟨Z503,(R Z3104 u122 122),Z503,Z503⟩,⟨(R u57 Z1234 57),Z4064,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1796,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z667 70),Z3317,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1404,Z4135,Z1404,Z1404⟩,(R u70 Z1940 70),Z2650⟩,⟨⟨Z878,Z3903,Z878,Z878⟩,Z1517,(R Z2142 u170 170),Z2780⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z3995,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z537,(R (R Z3184 u64 64) u190 190),Z537,Z537⟩,⟨Z1275,Z4081,Z1275,Z1275⟩,Z1829,Z2537⟩,⟨⟨(R u7 Z706 7),Z3384,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1420,Z4158,Z1420,Z1420⟩,(R u71 Z1988 71),Z2687⟩,⟨⟨(R u84 Z931 84),Z3921,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1537,Z2209,Z2800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
