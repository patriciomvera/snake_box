import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2437894 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 128108474212521) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3195205) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860085) (lf 139650460008506) (lf 68723570860085) (lf 68723570860085)) (lf 123709085556937)) (node (node (lf 9961593105864873607174) (lf 9372026984762366017742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 3391859) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833759) (lf 123159866687688)) (node (node (lf 6715326495144419672198) (lf 69826438225983) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 10200743943) (lf 11745452199) (lf 11745452199)) (lf 918844288368394372) (lf 69825364418591)) (node (node (lf 10805813397) (lf 3277077) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 92369177608216) (lf 105015777091751) (lf 105015777091751)) (lf 12175328513094859710530) (lf 57731139264581))) (node (node (node (lf 1089541) (lf 131407411765419) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3375445) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665325) (lf 128656283091016) (lf 103916399665325) (lf 103916399665325)) (lf 5973368901)) (node (node (lf 1319057) (lf 141303419363505) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 3383707) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 122610245001371)) (node (node (lf 119307280507029) (lf 141304359002353) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849709) (lf 14630469639) (lf 132503030849709) (lf 132503030849709)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 6375596055) (lf 3506467) (lf 6375596055) (lf 6375596055)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (lf 630859) (lf 61029942616135))) (node (node (node (lf 1630343) (lf 8389435469) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 3318163) (lf 100616656707747) (lf 100616656707747)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (lf 12617996333166656897046)) (node (node (lf 1677893651) (lf 811059) (lf 1677893651) (lf 1677893651)) (node (lf 1053944578930204834) (lf 11275378728) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115288670369) (lf 8389402717)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959873587) (lf 10200743953) (lf 3959873587) (lf 3959873587)) (lf 48933703852103) (lf 123710025212113)) (node (node (lf 53328528777241) (lf 3178801) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719513) (lf 109963242962996) (lf 106115288719513) (lf 106115288719513)) (lf 5436465223) (lf 1071984270166769830))) (node (node (node (lf 1286289) (lf 132507192090855) (lf 1286289) (lf 1286289)) (node (lf 57727112241189) (lf 3457383) (lf 57727112241189) (lf 57727112241189)) (node (lf 96114251527134608856825886) (lf 138553901154406) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 6510288983)) (node (node (lf 47830836387863) (lf 8389615675) (lf 47830836387863) (lf 47830836387863)) (node (lf 846773498580123812) (lf 15033475168) (lf 846773498580123812) (lf 846773498580123812)) (lf 13356277955) (lf 1135030266232406172)) (node (node (lf 981886983952629915) (lf 3326217) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608667668) (lf 14630469649) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119311039013061) (lf 8302034753247350751392)) (node (node (lf 8265006124671624773776) (lf 3440955) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 94905178115550791936065562) (lf 125356540198966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14966972615) (lf 7047258185)))) (node (node (node (node (lf 548883) (lf 1049465172316979368) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 3211591) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977629) (lf 123158187999296) (lf 35738221977629) (lf 35738221977629)) (lf 8265082710607389065360)) (node (node (lf 1302663) (lf 9372026984762097385646) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 3539315) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751483038) (lf 1794139)) (node (node (lf 1253401) (lf 1720444884026638398) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 12080021511) (lf 16040452263) (lf 16040452263)) (lf 1026932878649892996) (lf 140202833862875)) (node (node (lf 14832345237) (lf 3277079) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168982) (lf 105563317338136) (lf 104465954168982) (lf 104465954168982)) (lf 120410282221763) (lf 7047258149))) (node (node (node (lf 565253) (lf 15772237994) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 3490133) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021021) (lf 119861129461846) (lf 139100906021021) (lf 139100906021021)) (lf 6241853461)) (node (node (lf 1812111379) (lf 132506789224625) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 3506559) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 120960977551514)) (node (node (lf 101715094462601) (lf 141304358904001) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 15301640199) (lf 106114751766697) (lf 106114751766697)) (lf 127008023060679) (lf 9371954918371161194654)) (node (node (lf 12819112095) (lf 3309861) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542169) (lf 117659019165736) (lf 35737953542169) (lf 35737953542169)) (lf 6241755205) (lf 61029808136231))) (node (node (node (lf 79791760605864921497911300) (lf 62129856929895) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 3440993) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211743) (lf 126458870415456) (lf 35738356211743) (lf 35738356211743)) (lf 122610110881943)) (node (node (lf 3557007381) (lf 2072757) (lf 3557007381) (lf 3557007381)) (node (lf 3020251173) (lf 12214902838) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 8389369933)) (node (node (lf 87421711769747) (lf 3260675) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840787) (lf 12080021521) (lf 3959840787) (lf 3959840787)) (lf 99135754527523827993837576) (lf 141302345490641)) (node (node (lf 87046200935750735069642768) (lf 3424565) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101716973658265) (lf 125356405981236) (lf 101716973658265) (lf 101716973658265)) (lf 7449731147) (lf 7047274597))) (node (node (node (lf 1417349) (lf 140203907735783) (lf 1417349) (lf 1417349)) (node (lf 31338833158153) (lf 3228009) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200686117051) (lf 139653681234026) (lf 140200686117051) (lf 140200686117051)) (lf 794713)) (node (node (lf 84022336846697872777953286) (lf 8255266907) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 15436128358) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 69825498701915)) (node (node (lf 4093878299) (lf 3260685) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 15301640209) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668971721) (lf 9445746396616225063072)) (node (node (lf 2885984291) (lf 3277119) (lf 2885984291) (lf 2885984291)) (node (lf 103916399583387) (lf 138550679928886) (lf 103916399583387) (lf 103916399583387)) (lf 1712209) (lf 7584161833)))) (node (node (node (node (lf 1597573) (lf 7449960547) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3457353) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 131954281152576) (lf 68723570810925) (lf 68723570810925)) (lf 745555)) (node (node (lf 1695903) (lf 62129856913457) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 3219847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260921) (lf 50033349713947)) (node (node (lf 48930482233367) (lf 141304358756543) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416622121) (lf 12482723847) (lf 35737416622121) (lf 35737416622121)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 2214846491) (lf 3490073) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577)) (lf 129206509461699) (lf 15638241445))) (node (node (node (lf 1613957) (lf 8389484645) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 3424599) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472877) (lf 128657222615126) (lf 139101174472877) (lf 139101174472877)) (lf 1531272257321074708)) (node (node (lf 5570224147) (lf 1085498367650955440) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 1106053) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 68725987057755)) (node (node (lf 6789122479188201341064) (lf 141304224555201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 15704342535) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127008023109831) (lf 53332690051161)) (node (node (lf 14966579355) (lf 3408169) (lf 14966579355) (lf 14966579355)) (node (lf 3825639449) (lf 126455112319016) (lf 3825639449) (lf 3825639449)) (lf 13758980293) (lf 13208364209916567142438))) (node (node (node (lf 7379454313395251101828) (lf 69826572574767) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 3375461) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (lf 118761685827734)) (node (node (lf 99516339626131) (lf 852056) (lf 99516339626131) (lf 99516339626131)) (node (lf 368677) (lf 12885991488) (lf 368677) (lf 368677)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 12482723857) (lf 33538661834773) (lf 33538661834773)) (lf 119310502125765) (lf 141302345474265)) (node (node (lf 123705863954585) (lf 3359031) (lf 123705863954585) (lf 123705863954585)) (node (lf 833265998702641304) (lf 138550545711156) (lf 833265998702641304) (lf 833265998702641304)) (lf 100949364644900102929465414) (lf 62129454243913))) (node (node (node (lf 1679533) (lf 140203907735727) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3162479) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117039) (lf 729113)) (node (node (lf 118207768879251) (lf 8389369917) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 16107217008) (lf 7449468971) (lf 7449468971)) (lf 5167980613) (lf 69825498701903)) (node (node (lf 6241394717) (lf 3211535) (lf 6241394717) (lf 6241394717)) (node (lf 31339772698647) (lf 15704342545) (lf 31339772698647) (lf 31339772698647)) (lf 8560262138234951729288) (lf 6778806307)) (node (node (lf 6644097059) (lf 3408193) (lf 6644097059) (lf 6644097059)) (node (lf 855787295844155546) (lf 117660227125306) (lf 855787295844155546) (lf 855787295844155546)) (lf 101553901283135817486237712) (lf 132506789404901)))) (node (node (node (node (lf 1335443) (lf 7181459499) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3408207) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187765) (lf 119860189937736) (lf 106115557187765) (lf 106115557187765)) (lf 5839151171)) (node (node (lf 270353) (lf 141303419363561) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 3441021) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 104576584825607806998102042)) (node (node (lf 84628054252200188107210772) (lf 140754602934462) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91882494649641645491191824) (lf 13422362631) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 2080595991) (lf 3277083) (lf 2080595991) (lf 2080595991)) (node (lf 3825655861) (lf 131951596797976) (lf 3825655861) (lf 3825655861)) (lf 1053955576194228418) (lf 1892455))) (node (node (node (lf 581639) (lf 8389484589) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 3391835) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298023808194401697948) (lf 123159932829786) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 52232775721031)) (node (node (lf 10403094675) (lf 1007715) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 1187973) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 6241869853)) (node (node (lf 7969822190145161576584) (lf 1157564759124213952) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691421747) (lf 16912449543) (lf 3691421747) (lf 3691421747)) (lf 8486466157489704943750) (lf 12986944728738600452128)) (node (node (lf 8191210140627843104918) (lf 3195179) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719541) (lf 139649252048936) (lf 106115288719541) (lf 106115288719541)) (lf 14832738501) (lf 130857454854342))) (node (node (node (lf 368669) (lf 69826438324271) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 3506533) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 138553766936676) (lf 69823216705567) (lf 69823216705567)) (lf 6510288983)) (node (node (lf 810733705035423876) (lf 6980042808) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12684992683) (lf 14362386518) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 13422362641) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 114912455614601) (lf 141302345474209)) (node (node (lf 123708011454621) (lf 3506487) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064487979) (lf 109963377180726) (lf 33539064487979) (lf 33539064487979)) (lf 16040730831) (lf 57731273269289))) (node (node (node (lf 647185) (lf 140203773485263) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 3408241) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866551) (lf 123709622509769)) (node (node (lf 100615985488019) (lf 141304224522429) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 17046741118) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 52232909938719)) (node (node (lf 10805813403) (lf 3326223) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 16912449553) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 11476967587) (lf 3424579) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 126456320278586) (lf 35738222026805) (lf 35738222026805)) (lf 132505178595533) (lf 132506789404841))))) (node (node (node (node (node (lf 155655) (lf 132506789159081) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 3227973) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860077) (lf 109964048269376) (lf 68723570860077) (lf 68723570860077)) (lf 132505178579145)) (node (node (lf 1302673) (lf 9372026984762366017710) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 3424627) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 123159866687640)) (node (node (lf 7895918115861830975622) (lf 1720444884832075870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 10201653272) (lf 12819226795) (lf 12819226795)) (lf 8412634141899923931268) (lf 105784551419033653416149022)) (node (node (lf 12684894365) (lf 3162391) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 98966247473176) (lf 105015777091735) (lf 105015777091735)) (lf 113813212455107) (lf 57731139264549))) (node (node (node (lf 73733) (lf 15973834954) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3391829) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665309) (lf 131954818023496) (lf 103916399665309) (lf 103916399665309)) (lf 5973368853)) (node (node (lf 1450129) (lf 132507191877809) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 3408255) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 122060556427466)) (node (node (lf 88520954929289) (lf 141304359002337) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 14630838362) (lf 106114751783081) (lf 106114751783081)) (lf 127007083520195) (lf 140202699579551)) (node (node (lf 6375858207) (lf 3178789) (lf 6375858207) (lf 6375858207)) (node (lf 3825655849) (lf 102265856147496) (lf 3825655849) (lf 3825655849)) (lf 5436448837) (lf 61029942616103))) (node (node (node (lf 40134926082057) (lf 8389435437) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 3342687) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738356244535) (lf 138553095848026) (lf 35738356244535) (lf 35738356244535)) (lf 12617969311018801217558)) (node (node (lf 3556941843) (lf 679987) (lf 3556941843) (lf 3556941843)) (node (lf 1053944579064422562) (lf 12080021509) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 6510321693)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405347) (lf 10201735192) (lf 3691405347) (lf 3691405347)) (lf 57729796874311) (lf 141302345490653)) (node (node (lf 53330676293661) (lf 3211569) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107875993) (lf 117659824472116) (lf 101717107875993) (lf 101717107875993)) (lf 6376005711) (lf 130857387475110))) (node (node (node (lf 1417361) (lf 140203907735787) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 3506535) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405495) (lf 139653412798566) (lf 106115691405495) (lf 106115691405495)) (lf 5973401673)) (node (node (lf 47832447000599) (lf 8523833451) (lf 47832447000599) (lf 47832447000599)) (node (lf 1433647) (lf 15301640197) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 1826911)) (node (node (lf 1286173) (lf 3178765) (lf 1286173) (lf 1286173)) (node (lf 12685090997) (lf 14630920282) (lf 12685090997) (lf 12685090997)) (lf 128107132035269) (lf 9445746397716005191840)) (node (node (lf 8265006124671624741008) (lf 3522875) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 94905178124557991190806554) (lf 126456051843126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040714439) (lf 7047258153)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080992019110232232) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3227975) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 125357211287616) (lf 68723839311925) (lf 68723839311925)) (lf 8855378520966094717072)) (node (node (lf 1433735) (lf 9372022478413690945710) (lf 1433735) (lf 1433735)) (node (lf 101716168319113) (lf 3252619) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588483047582) (lf 52233044189211)) (node (node (lf 31337759301653) (lf 14093884496544365527102) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040583343) (lf 12080701492) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 123710025195679)) (node (node (lf 14832607389) (lf 3293463) (lf 14832607389) (lf 14832607389)) (node (lf 101167352037526) (lf 109961363914776) (lf 101167352037526) (lf 101167352037526)) (lf 129206375243971) (lf 57731139018789))) (node (node (node (lf 1122437) (lf 130857655943338) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3539285) (lf 1368103) (lf 1368103)) (node (lf 106115557138605) (lf 123159664394326) (lf 106115557138605) (lf 106115557138605)) (lf 5973254165)) (node (node (lf 3422724115) (lf 141303419117745) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 3539327) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 122060489179290)) (node (node (lf 119309428007063) (lf 141304358772929) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030833321) (lf 15301927012) (lf 132503030833321) (lf 132503030833321)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 14966595743) (lf 3162407) (lf 14966595743) (lf 14966595743)) (node (lf 4362543157) (lf 119858042454056) (lf 4362543157) (lf 4362543157)) (lf 630853) (lf 13208364209916567371846))) (node (node (node (lf 110512261243017) (lf 69826572574827) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 3473761) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823350956087) (lf 128657893703776) (lf 69823350956087) (lf 69823350956087)) (lf 122609976533143)) (node (node (lf 83417800140907063963435012) (lf 1876149) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 368683) (lf 12482723845) (lf 368683) (lf 368683)) (lf 9445602264933327044768) (lf 8389369885)) (node (node (lf 102815008792731) (lf 3293443) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 12080783412) (lf 1482805) (lf 1482805)) (lf 99135754527527676485877768) (lf 123710025113761)) (node (node (lf 88521357631641) (lf 3473717) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288604825) (lf 126455917625396) (lf 106115288604825) (lf 106115288604825)) (lf 6375989319) (lf 57731273498697))) (node (node (node (lf 1679493) (lf 132507192058063) (lf 1679493) (lf 1679493)) (node (lf 57727112224777) (lf 3391851) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691372719) (lf 138554572243056) (lf 106115691372719) (lf 106115691372719)) (lf 6510288921)) (node (node (lf 84023517438318590189256710) (lf 8255266875) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449485359) (lf 15704342533) (lf 7449485359) (lf 7449485359)) (lf 4899512387) (lf 53332690034719)) (node (node (lf 6241361947) (lf 3293453) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 15302008932) (lf 1499191) (lf 1499191)) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 6644080675) (lf 3309887) (lf 6644080675) (lf 6644080675)) (node (lf 105015911211163) (lf 139650191573046) (lf 105015911211163) (lf 105015911211163)) (lf 62128917192783) (lf 62129453998121)))) (node (node (node (node (lf 1204359) (lf 7449960523) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3490121) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570810909) (lf 138551351017536) (lf 68723570810909) (lf 68723570810909)) (lf 680003)) (node (node (lf 1695919) (lf 7584161873) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 3375485) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356228129) (lf 104576584825608357357961290)) (node (node (lf 31338296188949) (lf 140203773386943) (lf 31338296188949) (lf 31338296188949)) (node (lf 62126769446953) (lf 12483354682) (lf 62126769446953) (lf 62126769446953)) (lf 56630151028807) (lf 140202833862863)) (node (node (lf 2214846487) (lf 3162395) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558581) (lf 125354526933016) (lf 35737953558581) (lf 35737953558581)) (lf 129207314800843) (lf 128108474179749))) (node (node (node (lf 73735) (lf 7181475917) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 3473751) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472861) (lf 131955757547606) (lf 139101174472861) (lf 139101174472861)) (lf 1531274456344330260)) (node (node (lf 5570256915) (lf 1153054011731607728) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 139269) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 53332555816989)) (node (node (lf 7969714099905612644488) (lf 141303419248833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 15704580202) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7896134315035445444742) (lf 53332690018337)) (node (node (lf 12819095703) (lf 3457321) (lf 12819095703) (lf 12819095703)) (node (lf 4362543145) (lf 128654135607336) (lf 4362543145) (lf 4362543145)) (lf 14832738507) (lf 13208364209366475784230))) (node (node (node (lf 237585) (lf 69826438324327) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 3391845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (lf 999917878962077846)) (node (node (lf 99516339658901) (lf 852024) (lf 99516339658901) (lf 99516339658901)) (node (lf 499757) (lf 13422362629) (lf 499757) (lf 499757)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 12483436602) (lf 33538930286629) (lf 33538930286629)) (lf 128106595147973) (lf 123709890961569)) (node (node (lf 123708011454623) (lf 3408183) (lf 123708011454623) (lf 123708011454623)) (node (lf 864792845495894168) (lf 139650057355316) (lf 864792845495894168) (lf 864792845495894168)) (lf 14027448523) (lf 62129454243881))) (node (node (node (lf 918828892453732484) (lf 140203773485287) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 3285391) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 6510288969)) (node (node (lf 100615985504407) (lf 1711436586065559612) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 16912449541) (lf 4228243495) (lf 4228243495)) (lf 6778593349) (lf 69825498701855)) (node (node (lf 4093878293) (lf 3244303) (lf 4093878293) (lf 4093878293)) (node (lf 34638307680279) (lf 15704662122) (lf 34638307680279) (lf 34638307680279)) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 6644129827) (lf 3440961) (lf 6644129827) (lf 6644129827)) (node (lf 103366643761306) (lf 119859250413626) (lf 103366643761306) (lf 103366643761306)) (lf 101553901350691461298487312) (lf 128108608659657)))) (node (node (node (node (lf 1597587) (lf 61030076801067) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 3178833) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187757) (lf 123158724870216) (lf 106115557187757) (lf 106115557187757)) (lf 5839151123)) (node (node (lf 401425) (lf 132507192074449) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 3506557) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 122610379350219)) (node (node (lf 84628054252196339615170568) (lf 1153061708313116862) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 91882494649641645356941328) (lf 13422878792) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 4228112411) (lf 3178785) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558569) (lf 138548666662936) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173398221003) (lf 61029942616163))) (node (node (node (lf 1122439) (lf 8389533797) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 3440987) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298023808194401632412) (lf 125358956118106) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232775720983)) (node (node (lf 10403111059) (lf 1007699) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 10200743941) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 68725718605901)) (node (node (lf 7969822190145161560200) (lf 1157564758318907584) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 16912539772) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 12986944728738332016672)) (node (node (lf 1318945) (lf 3244331) (lf 1318945) (lf 1318945)) (node (lf 101717107974313) (lf 100067638165556) (lf 101717107974313) (lf 101717107974313)) (lf 990906280989769924) (lf 130857454854310))) (node (node (node (lf 630813) (lf 69826438291535) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3359079) (lf 1384489) (lf 1384489)) (node (lf 69823216672815) (lf 139653278580836) (lf 69823216672815) (lf 69823216672815)) (lf 5973401673)) (node (node (lf 1237015) (lf 8523849851) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 14630469637) (lf 11879686309) (lf 11879686309)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 13422960712) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107668906183) (lf 141302345441441)) (node (node (lf 123708011454617) (lf 3522871) (lf 123708011454617) (lf 123708011454617)) (node (lf 94905178124558541550665770) (lf 117659958689846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 13893198023) (lf 7584161893))) (node (node (node (lf 253959) (lf 140203773485231) (lf 253959) (lf 253959)) (node (lf 101716705222823) (lf 3457393) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866543) (lf 123709622509721)) (node (node (lf 118208171532435) (lf 16980353213) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 139271) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 69825364451407)) (node (node (lf 10537361557) (lf 3490067) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 16912621692) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 11476983971) (lf 3457347) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311931) (lf 128655343566906) (lf 68723839311931) (lf 68723839311931)) (lf 123709085573321) (lf 128108608430249))))) (node (node (node (node (node (lf 286727) (lf 1080992019110461640) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 3342661) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860061) (lf 117660629778496) (lf 68723570860061) (lf 68723570860061)) (lf 132506252353741)) (node (node (lf 1433745) (lf 8855513644349823500462) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 3473779) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751548590) (lf 119311374549144)) (node (node (lf 7896026205551489900678) (lf 1720444884832075838) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452267) (lf 11274616839) (lf 16040452267) (lf 16040452267)) (lf 1026930679425286276) (lf 123710025195735)) (node (node (lf 14832378013) (lf 3211543) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 100065759117336) (lf 105015642742935) (lf 105015642742935)) (lf 120410416455883) (lf 6778806309))) (node (node (node (lf 172037) (lf 15973834922) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 3424597) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021045) (lf 138551887888456) (lf 139100906021045) (lf 139100906021045)) (lf 6241804309)) (node (node (lf 1712273) (lf 141303419314385) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 3441023) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 101715631349911) (lf 141304359002305) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 15033171975) (lf 132503030849705) (lf 132503030849705)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 10805829787) (lf 3195173) (lf 10805829787) (lf 10805829787)) (node (lf 3825655833) (lf 105564391079976) (lf 3825655833) (lf 3825655833)) (lf 6241787981) (lf 57731273252903))) (node (node (node (lf 79790579942186610048679940) (lf 13429734147099646853164) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 3375457) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244511) (lf 139652607492186) (lf 35738356244511) (lf 35738356244511)) (lf 12617996333166656798742)) (node (node (lf 1946361877) (lf 1666398938913718322) (lf 1946361877) (lf 1946361877)) (node (lf 1417261) (lf 12080685108) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 68725987057741)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405331) (lf 11274616849) (lf 3691405331) (lf 3691405331)) (lf 57729796874309) (lf 123710025212065)) (node (node (lf 53330676293657) (lf 3375413) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703145) (lf 119858847760436) (lf 106115288703145) (lf 106115288703145)) (lf 7449747535) (lf 1908841))) (node (node (node (lf 1679505) (lf 132507192090831) (lf 1679505) (lf 1679505)) (node (lf 31338833174537) (lf 3539303) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405487) (lf 131957099724906) (lf 106115691405487) (lf 106115691405487)) (lf 5973401625)) (node (node (lf 47832446984211) (lf 8523833435) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 15301910628) (lf 3288719403) (lf 3288719403)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 2214830107) (lf 3195149) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 15033171985) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906181) (lf 9445746397716005126304)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 128655075131446) (lf 105016045559979) (lf 105016045559979)) (lf 16040845519) (lf 57731139051561)))) (node (node (node (node (lf 1204357) (lf 1080992018976014504) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3342663) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311917) (lf 126456722931776) (lf 68723839311917) (lf 68723839311917)) (lf 8855446076609906966672)) (node (node (lf 1695879) (lf 1974385) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 3449251) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 51133398278171)) (node (node (lf 48929945346069) (lf 141304358887647) (lf 48929945346069) (lf 48929945346069)) (node (lf 8781505959783715651750) (lf 12214255623) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 8117414157133615939732) (lf 3375385) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552431766) (lf 117657945423896) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314784459) (lf 13134550210374361710628))) (node (node (node (lf 1220741) (lf 7584178277) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 3359063) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557138589) (lf 125358687682646) (lf 106115557138589) (lf 106115557138589)) (lf 1531274456747098180)) (node (node (lf 1812127763) (lf 1153054011731804368) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 57349) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 1810525)) (node (node (lf 119307817394325) (lf 141304224686305) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607917) (lf 15435874311) (lf 132504104607917) (lf 132504104607917)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 10671579287) (lf 3227943) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 123156577386536) (lf 31339638497305) (lf 31339638497305)) (lf 761933) (lf 13208364209916567371814))) (node (node (node (lf 6198790635083801870468) (lf 69826572574823) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 3490145) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823350956079) (lf 131956428636256) (lf 69823350956079) (lf 69823350956079)) (lf 122060287959238)) (node (node (lf 86321931657363) (lf 16913301684) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 12483338298) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 105181121531399715726917660)) (node (node (lf 120407194837147) (lf 3326211) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286643) (lf 12214255633) (lf 33538930286643) (lf 33538930286643)) (lf 99135754527527676485861384) (lf 141302345490593)) (node (node (lf 123705863954589) (lf 3506485) (lf 123705863954589) (lf 123705863954589)) (node (lf 864792845495992488) (lf 128654940913716) (lf 864792845495992488) (lf 864792845495992488)) (lf 7449731143) (lf 57731273498665))) (node (node (node (lf 1417373) (lf 132507192058031) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3309933) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691372703) (lf 139654083887216) (lf 106115691372703) (lf 106115691372703)) (lf 729161)) (node (node (lf 87421443301523) (lf 8255135803) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 15704563818) (lf 3154468903) (lf 3154468903)) (lf 55530236715075) (lf 69825498701911)) (node (node (lf 2214830101) (lf 3326221) (lf 2214830101) (lf 2214830101)) (node (lf 31339772796951) (lf 15435874321) (lf 31339772796951) (lf 31339772796951)) (lf 7969930299079227113608) (lf 7181475939)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (node (lf 104466222637226) (lf 105565599039546) (lf 104466222637226) (lf 104466222637226)) (lf 53331750395977) (lf 7047028777)))) (node (node (node (node (lf 1335431) (lf 7449960491) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3162443) (lf 99517145063587) (lf 99517145063587)) (node (lf 95507501207548606221221916) (lf 139650862661696) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 679955)) (node (node (lf 927837191354318982) (lf 7584161841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 3391869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738222010401) (lf 104576584825608357357961242)) (node (node (lf 48930482233365) (lf 140754603065566) (lf 48930482233365) (lf 48930482233365)) (node (lf 91880723694654925561987088) (lf 12885426183) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630687899719) (lf 140202833862815)) (node (node (lf 4228128799) (lf 3195163) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813353) (lf 126454038577176) (lf 31339772813353) (lf 31339772813353)) (lf 129207314768067) (lf 15369543845))) (node (node (node (lf 188423) (lf 7181475885) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 3490135) (lf 56628540137507) (lf 56628540137507)) (node (lf 7084401006900703232156) (lf 138552827412566) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1531274456746983444)) (node (node (lf 82814444134824463330082835) (lf 9445818464106941382832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 1187845) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 6241869901)) (node (node (lf 7969822190145161576596) (lf 1157564759124345056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 16107044871) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8486430125394151096454) (lf 12986944728738600517712)) (node (node (lf 14966579351) (lf 3522857) (lf 14966579351) (lf 14966579351)) (node (lf 4362543129) (lf 131952670539816) (lf 4362543129) (lf 4362543129)) (lf 14027432133) (lf 131407277777095))) (node (node (node (lf 368657) (lf 61030076833871) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 3424613) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705591) (lf 128658162139236) (lf 69823216705591) (lf 69823216705591)) (lf 122060220711062)) (node (node (lf 702645114753925252) (lf 720952) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686315) (lf 13422862408) (lf 11879686315) (lf 11879686315)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 12885426193) (lf 33538930286613) (lf 33538930286613)) (lf 119311039013063) (lf 141302345474257)) (node (node (lf 106113677893785) (lf 3424567) (lf 106113677893785) (lf 106113677893785)) (node (lf 864792845361676440) (lf 102266795671606) (lf 864792845361676440) (lf 864792845361676440)) (lf 14027448519) (lf 7047274569))) (node (node (node (lf 253969) (lf 131407411994831) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 3309935) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 6510288921)) (node (node (lf 118208171548823) (lf 17249050845) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 16912523388) (lf 7449468967) (lf 7449468967)) (lf 6778626117) (lf 52232909938767)) (node (node (lf 6241361941) (lf 3260687) (lf 6241361941) (lf 6241361941)) (node (lf 30239992635415) (lf 16107044881) (lf 30239992635415) (lf 30239992635415)) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 87650737709102135901454371) (lf 3522881) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104466155389082) (lf 123157785346106) (lf 104466155389082) (lf 104466155389082)) (lf 114912858317001) (lf 128108608659625)))) (node (node (node (node (lf 1597603) (lf 58830516477995) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 3211601) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187741) (lf 125357748158536) (lf 106115557187741) (lf 106115557187741)) (lf 6107586627)) (node (node (lf 663569) (lf 132507192074417) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 3539325) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 122610379350171)) (node (node (lf 88520954929301) (lf 1153061708313116862) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 14362001415) (lf 97318524526761) (lf 97318524526761)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 6375596059) (lf 3277089) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (lf 1679437) (lf 57731273482311))) (node (node (node (lf 1237127) (lf 8389533773) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 3490139) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 9298010295745849426076) (lf 126458467762266) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232641470535)) (node (node (lf 84672462880915) (lf 1007667) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053937981860438178) (lf 10201636888) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 68725718605853)) (node (node (lf 1269787) (lf 1157563658807279808) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 17046683655) (lf 3557187619) (lf 3557187619)) (lf 44535120453701) (lf 12986944727638820388896)) (node (node (lf 53328528793625) (lf 3260715) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974297) (lf 102266661453876) (lf 101717107974297) (lf 101717107974297)) (lf 1695823) (lf 1071984270166769830))) (node (node (node (lf 630829) (lf 69826438291503) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3408231) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 128658296356966) (lf 69823216672799) (lf 69823216672799)) (lf 729175)) (node (node (lf 30238247673875) (lf 8389615723) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 14630821978) (lf 12685025453) (lf 12685025453)) (lf 6644392003) (lf 1008927827197264028)) (node (node (lf 837756402579759250) (lf 3211529) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 14362001425) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119310502125705) (lf 141302345375905)) (node (node (lf 7084274890716363292816) (lf 3359035) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 94905178124558541550665754) (lf 119858981978166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14966972619) (lf 62129454227529))) (node (node (node (lf 385031) (lf 140203773452495) (lf 385031) (lf 385031)) (node (lf 97318121824393) (lf 3482023) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866527) (lf 119311441666201)) (node (node (lf 118209782145171) (lf 140754468700348) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 1187847) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 69825364451359)) (node (node (lf 12684861595) (lf 3178773) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 17046683665) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 58829979607107) (lf 1876069)) (node (node (lf 93469629776035) (lf 3490115) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (lf 132505178595529) (lf 132506789388489))))) (node (node (node (node (node (lf 286739) (lf 1080992019110461608) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3162439) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 119859653066816) (lf 35738221977645) (lf 35738221977645)) (lf 132506252353737)) (node (node (lf 1695889) (lf 9372026984762365821102) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 3506547) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588751548574) (lf 123159866572952)) (node (node (lf 7896026205551422750854) (lf 1720444884831944766) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 11275395112) (lf 12819226791) (lf 12819226791)) (lf 1026932878448541828) (lf 123710025195727)) (node (node (lf 12684861589) (lf 3227927) (lf 12684861589) (lf 12684861589)) (node (lf 104465954168998) (lf 102264782405656) (lf 104465954168998) (lf 104465954168998)) (lf 129206509478091) (lf 7047258181))) (node (node (node (lf 303109) (lf 130857655943338) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 3473749) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021037) (lf 139651399532616) (lf 139100906021037) (lf 139100906021037)) (lf 5570600981)) (node (node (lf 1543675923) (lf 141303419314353) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3473791) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 122060556427418)) (node (node (lf 119307817394327) (lf 141304358904033) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607919) (lf 15033491552) (lf 132504104607919) (lf 132504104607919)) (lf 127007486189767) (lf 8265145767599913156766)) (node (node (lf 10805829783) (lf 3227941) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542185) (lf 109962437656616) (lf 35737953542185) (lf 35737953542185)) (lf 663629) (lf 61029808365607))) (node (node (node (lf 79791760533807327459983364) (lf 1957999) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 3408225) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956091) (lf 125359358771296) (lf 69823350956091) (lf 69823350956091)) (lf 12617996332616565440534)) (node (node (lf 3556974613) (lf 2072805) (lf 3556974613) (lf 3556974613)) (node (lf 3288703019) (lf 12214255621) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 68725987057693)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840803) (lf 11275477032) (lf 3959840803) (lf 3959840803)) (lf 99135754527527676485877828) (lf 141302345490649)) (node (node (lf 87045020344130017658339344) (lf 3391797) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703129) (lf 123157382692916) (lf 106115288703129) (lf 106115288703129)) (lf 5302214727) (lf 62129454243941))) (node (node (node (lf 1286277) (lf 132507192090799) (lf 1286277) (lf 1286277)) (node (lf 57727649128485) (lf 3178857) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691405471) (lf 138554169589866) (lf 106115691405471) (lf 106115691405471)) (lf 6510288969)) (node (node (lf 47832447049751) (lf 8523833403) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 15435874309) (lf 3288719399) (lf 3288719399)) (lf 111063963566275) (lf 53332690034767)) (node (node (lf 1946378261) (lf 3244301) (lf 1946378261) (lf 1946378261)) (node (lf 12148056213) (lf 15033573472) (lf 12148056213) (lf 12148056213)) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 2617548835) (lf 3162431) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 131953610063926) (lf 105016045559963) (lf 105016045559963)) (lf 8781650092566125297862) (lf 7584161865)))) (node (node (node (node (lf 1335429) (lf 1925227) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3408201) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311901) (lf 128655746220096) (lf 68723839311901) (lf 68723839311901)) (lf 712787)) (node (node (lf 1433759) (lf 7584211049) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 3187075) (lf 128105521225897) (lf 128105521225897)) (lf 1581121) (lf 52232909905947)) (node (node (lf 31338296188951) (lf 141304358887615) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 12214919222) (lf 1450033) (lf 1450033)) (lf 56629748359235) (lf 140202833862871)) (node (node (lf 1302559) (lf 3424537) (lf 1302559) (lf 1302559)) (node (lf 104465886920854) (lf 119856968712216) (lf 104465886920854) (lf 104465886920854)) (lf 120410416439491) (lf 15638241477))) (node (node (node (lf 1351813) (lf 8389533803) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 3408215) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472885) (lf 126458199326806) (lf 139101174472885) (lf 139101174472885)) (lf 1531274456747098132)) (node (node (lf 3422740499) (lf 1153054011731804336) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 1089543) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 6510321755)) (node (node (lf 119307280490633) (lf 141304224686273) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 15436144742) (lf 132504104607913) (lf 132504104607913)) (lf 127008023044291) (lf 1843297)) (node (node (lf 12819095707) (lf 3375401) (lf 12819095707) (lf 12819095707)) (node (lf 3825639465) (lf 125355600674856) (lf 3825639465) (lf 3825639465)) (lf 14027432139) (lf 13208337187768711561254))) (node (node (node (lf 7379382255801213173892) (lf 69826572574799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 3514795) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823350956063) (lf 138553498501216) (lf 69823350956063) (lf 69823350956063)) (lf 122060287959190)) (node (node (lf 99516071190675) (lf 7047159865) (lf 99516071190675) (lf 99516071190675)) (node (lf 401453) (lf 12885426181) (lf 401453) (lf 401453)) (lf 1597507) (lf 123709890977997)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579221) (lf 12215001142) (lf 31339638579221) (lf 31339638579221)) (lf 114912455614661) (lf 123709890961617)) (node (node (lf 106113677910169) (lf 3522869) (lf 106113677910169) (lf 106113677910169)) (node (lf 864792845495992472) (lf 131953475846196) (lf 864792845495992472) (lf 864792845495992472)) (lf 7449862223) (lf 7584161895))) (node (node (node (lf 1679517) (lf 140203907735759) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3342701) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117047) (lf 139654889193596) (lf 140200686117047) (lf 140200686117047)) (lf 5973286937)) (node (node (lf 100615582834835) (lf 2072701) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 16107044869) (lf 4228243499) (lf 4228243499)) (lf 6778560579) (lf 53332690001951)) (node (node (lf 4093911069) (lf 3162383) (lf 4093911069) (lf 4093911069)) (node (lf 34638441930775) (lf 15436226662) (lf 34638441930775) (lf 34638441930775)) (lf 8560226109437932765320) (lf 6778806339)) (node (node (lf 3422871587) (lf 3375425) (lf 3422871587) (lf 3422871587)) (node (lf 104466222637210) (lf 109963645616186) (lf 104466222637210) (lf 104466222637210)) (lf 62128917192781) (lf 108807456308923179341512744)))) (node (node (node (node (lf 1597575) (lf 7181459531) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3260747) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714830349899919622172) (lf 117661166649416) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6107619411)) (node (node (lf 139273) (lf 13577312605488242360368) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 104576584816600607743361050)) (node (node (lf 84628054144109948558278664) (lf 140754603065534) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 91882494582086001678942224) (lf 12886007872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 6375612447) (lf 3244315) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813337) (lf 128653061865496) (lf 31339772813337) (lf 31339772813337)) (lf 981897982156300482) (lf 127558718357668))) (node (node (node (lf 319495) (lf 8389484621) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 3359067) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808194401697964) (lf 139652339056726) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1761367)) (node (node (lf 10134659219) (lf 1153054011328954544) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 1089553) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 8389369947)) (node (node (lf 7969822186296669536392) (lf 1157564759124345024) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497287824) (lf 16107233392) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8486466157489772093574) (lf 12986944728738600517664)) (node (node (lf 14966841503) (lf 3162411) (lf 14966841503) (lf 14966841503)) (node (lf 3825541145) (lf 138549740404776) (lf 3825541145) (lf 3825541145)) (lf 14832771277) (lf 131407143297191))) (node (node (node (lf 630801) (lf 69826438324303) (lf 630801) (lf 630801)) (node (lf 8486322024707362447494) (lf 3457381) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705583) (lf 131956697071716) (lf 69823216705583) (lf 69823216705583)) (lf 1777753)) (node (node (lf 810733704834072708) (lf 6980042808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11611234469) (lf 14362001413) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638464533) (lf 12886089792) (lf 31339638464533) (lf 31339638464533)) (lf 128107132035271) (lf 123709890896033)) (node (node (lf 123705863938201) (lf 3473719) (lf 123705863938201) (lf 123705863938201)) (node (lf 1531963) (lf 105565330604086) (lf 1531963) (lf 1531963)) (lf 14966989007) (lf 7047274537))) (node (node (node (lf 385041) (lf 131407411994799) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 3342703) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309471) (lf 5973286937)) (node (node (lf 118209782161559) (lf 17249050813) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 17046683653) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 69825364451415)) (node (node (lf 6241624093) (lf 3293455) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947558) (lf 16107315312) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1663051) (lf 6913024035)) (node (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 125356808634426) (lf 1548349) (lf 1548349)) (lf 123709085573325) (lf 132506789404873)))) (node (node (node (node (lf 873787397950718084) (lf 109412288176132714901618730) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 3342673) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472891) (lf 126457259802696) (lf 139101174472891) (lf 139101174472891)) (lf 6107586579)) (node (node (lf 1187977) (lf 141303419363537) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 3359103) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238511067168) (lf 121510733373595)) (node (node (lf 101715094462613) (lf 140203706269886) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783085) (lf 14362402902) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 4228112407) (lf 3326241) (lf 4228112407) (lf 4228112407)) (node (lf 4362543159) (lf 98967321215016) (lf 4362543159) (lf 4362543159)) (lf 5167996997) (lf 57731273482279))) (node (node (node (lf 1368199) (lf 8389533741) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 3342685) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808193998979228) (lf 128657491050586) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 12617996333166656897094)) (node (node (lf 1220629) (lf 811091) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 11274616837) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728417) (lf 6510321741)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 17046757502) (lf 3557187603) (lf 3557187603)) (lf 57729259987013) (lf 123710025212121)) (node (node (lf 53330676293663) (lf 3309867) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719529) (lf 105565196386356) (lf 106115288719529) (lf 106115288719529)) (lf 5436465227) (lf 127558852591782))) (node (node (node (lf 9887797121271134814212) (lf 110620845065368920025317422) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174565) (lf 3424615) (lf 31338833174565) (lf 31338833174565)) (node (lf 96111964126363120197550110) (lf 131956831289446) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 5973401625)) (node (node (lf 47830433718291) (lf 8389615707) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 15033171973) (lf 12684992677) (lf 12684992677)) (lf 97322144410151951708749891) (lf 1135028616763637916)) (node (node (lf 981871590655615122) (lf 3227913) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 14362484822) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128106595147913) (lf 9445746397716005191888)) (node (node (lf 8264866511433774596240) (lf 3391803) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040714443) (lf 62129454227497))) (node (node (node (lf 385055) (lf 140203773452463) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 3359091) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833775) (lf 123709622395033)) (node (node (lf 118209782210711) (lf 2089087) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 1187975) (lf 16040468655) (lf 16040468655)) (lf 125907840344261) (lf 69825364418639)) (node (node (lf 14832345243) (lf 3227925) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579116744491030) (lf 17046839422) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12175256455500821782594) (lf 7047258211)) (node (node (lf 1351717) (lf 3178821) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 138550948364346) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353743) (lf 132506789388457))))))
set_option maxRecDepth 524288 in
private def p2437894 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfba6b2c029004a35826b1c7e911b13586307863093670fec479495592aa26ca6afc8c5138a2a8453f4d5d90d222ba6adc7170b261aaa6acc41f07dd355e36086349aab21a448b4d538a5e19526a8c7cf11ad353e54b8a949a9b254454a88f29a9709241c54d05805200946824d4988d232c26a3c6e9120d3516371864e9a870ee41c44d418cf234fe30387669a7b1f5c46b4d3b8e36195269cc7c911ad34de19784cc9a6b0fe41ed4d338b2a1aaa4e7c959139d34c619782989a5f21a448a4d2d886201ca695c607126622da694c3bb0715349e4ab8a2894af295c53e8a269a4b28a44e6ca4f1399348e54b8a229a43339c4e54d1f878a347610f82929a372a8454f4d198e32195268bc6b111e534563b5878c9a27255c5148630935b2a2c4d649dd92b62772688c46f071d343e013802506b9284e4ab8a129a1b28c45468aa49a1714a43df4a0b9516282a684c77311891bd630b86f50a3218fa683c3b919fd341630886309a0321a445a4cff885e13324deca73137933f619d840106b1296e5508a5a99f713cc3c64c8b8bc6322a672c87f0bc60252653c2b91055322e1858094846f322c62588dd11c6313c628823719ca24544908ca699cb322c62588e91872238c6288b2716ce339423d823711ba313c4638917188e248467d42379916312c46e8c4f11c6314411b8913164e2d9c4748c3919ca0c141f6841f181221c4626887f1a02312211bc2371916312c4718c5111d230e45b38b2719fe340c67e4cff846e322c62588e9187233fc681c5df0d4534066458c4b11ba313c2128ccf178d33fe6458c4b11c6314446e8c4f123223dc6458c4b11d230e45b38b2707da0fbc1828159012933f623e847b012908de6458c4b11ba313c4748c390daa2d9c57086d700e6109c5938cfd07da0fbc1548159046d33f66458c4b11d230e45b388e318a22c9c23e847b012a339446e8c4f118e311c46e8c4f11c6314467b8cfb905a313267bc86f19e3248448a4ca7989a231c653423581ce039411a4cd193ae298653e8a60994f20b46234c9387d61aaa11bc2370129322e6788c4f192631446688ca719ee322c6154cf9918e311a67bc821056e0ae41588b67164e2b8466580950bb616442ee8655003e247c48a80f108d2161c05b80bb07ca078c47a818d00e5332e23e8723123d324e6788c4f194e334415b82b905622d9c5938ae111ca332c61c85950b26163400f809500e6056c36b8cf2991733c46278c93083e322a649ccf1189e324c6788c4f19ee11a4645cc8b181133de6688ca705622d9c57085b300e633d60bf83ee99e3329c66882b705720ac45b38b2715c2236c46f8c51187216542c9858d003e02540398cf102b611f40c583ee99e70fbc0db86a699e3329c66882b705722d9c5938ae111b6237c6288c390b2a339400f8cef82b61a9a674c46707dd339e4aa8a5699b7038c1bc4cd784660dda664c6410c5e331666d8a2c994f334415b82b116ce2c9c5708cd7194e314446d88e5189e30e40ac8153012a01cc41186d50bca1a8a653ccd716ce2c9c6538c4f11be30e40ac8ce6994f329c6628c93992623f2653ccd119ae0fac5b38b27104633240d88ca699af2c9c5b38cc519ae1aac61c88e519d23142676c47d07dd33ae32b864d18e133a61f7847d19cf33244114cd7998a334415b82b119ae30e44728c511046336648983ee99af2d9c5938ae10d52339462888db189e335c36b8072998b334415b8b67164e0fa466c8c51198a313c46f8c390d56339638f871d0129331666c8c5119a20f9420f842518122f1c66f8c4d118e33146234ce38756234a670c951138e0d6a66fc92119bb218c48b4cdb92b6288265dc00b041a32ea66cccd107d20ac45b38ae111b623946278c39085201cc66bc6d50d51335636a807299a32c9c5b38cd518a23344664882499a333546288cd108fa0fd266accd110520fcc665c8db189e10a46654cd196ce2c9c66a817d19a205644128cc918a2332c4144cd199a233561f68825035e2d9c593830b012a334e2ef882899a330e446f8c4f11ca314420f842518122f1c412886310e631346248ccf87563252666c1ff03f9332e5b38ae111b623946278c39084e16340394cc990f621e404a4cc792e2251602f894512c933161d58c8c998721243d64cc1905a312a49fc93f001532fe2ca8828997b002c65dc05f127e2a3c4b14cb98016286c547893e996f2a844e84cb5942a2a3c50d4cb38b261c743514cb188320fba657c455120932b6294864c992723245e3892519260eac6044cab8a3e32a62c784e6846f238c4748c5118721c7411b85df0d561a8c1f58ca791ea246211bc915123e23d41f586a6846b08d411b8ca5801602044a18a9112e1328e4b88080994320ec6264c9f92a62a6264ec4e31045326e46888d50f9e0e7c6084c99878604e2649c9231242313464a8c49124a30246458c931855325e07b8650992b1f3c4694c9391a623543e287e70cae306c294864d121a1ee2648c529191f09243df4c8d8fb6234a645cc8b075623245e34c8b8c6e322663888d4990f0e7c46a4c858f9e2342641cbcb0f9e2f3a640c3ab17ad31fe5eb8c7d87662e8263dcc7b185619cc60b4c7b8cc2198c60d4c7998ee2f5c1d58bba98ef0e641cf8bbe98eb31d462987cf18ad31d63e487db18bd31ce6168661188d31c6334865d1855) (ReplayFast.packedGroup 6 0x27c7408b4b0cba332405f80c71686389409d4e819d8e036c5af860f014a028404f808315fe19743208a2d12b6288431684e91d02041409d839107923b2a740c4e916be1974764801b01de2d0c7408b5b09e63b3e4658b6a9d9b0edc6fa4e81814a027c0438aff0aea15b43e285391d02235a765c8d7168e1f143f6857516b53b26050809f01062bfc0818107077a04ea763c0db16be02fc32e8cc98c1e3322762c0e30c813b0e2b98b5a9d8313cc3164ebf8c1e18b275ec8470f553aee42589029d73183c3174eb78146027c1c883a51d113ad612787c29d67093c3df4eb18b321aaa757c0a3013e1f143f1829b168d3ab655589f5893625664ac89f49d57214c3d54ea98dda240a753c7c911a13a96051809f04920a42751c8530f593a861dc84cc9d3f13b428685489d3b186449f4e9b81c63a66221837893a3184c30a8cbc931b2744550898c9d2f211c45849439522250a74ac5290add331e66380809d270ce41bc4df191c6214c6f84e8d814602841d583991cea2d5a6b0c0c71ac125461fc849a9283195c4a089511d1a2d5a748c3ab06760fe41ac4e8d919238845a54d01814a028c4908d009d170eac46b4e7f96de21a4459496392c6017a737c39111ad2a5605280a30f8a1f6c737495192a2250253ac6e30ec9254e05280a3116d254632b88c716d623245a580a3013e23443e287e30f922d1c5b78e5d1d21250632b80a50146027c043808514ea232c5a5895116ae250446888d50f8a0e641d78b4f168e39745b7888b0f9e22c45bb49518cae38824a0cb7316f625045b386c114ea3a2c5ad88cb1696195c73f88dd0cae0294050809f0cfa2d7c3078e931d1a0fdc4798a95153225444a98a2511a22354317862d0f8a0e4405f84e9026215bc06d850b145e190a749c46f1d232d3c747c39911a93a3605180a1099224a44178b769d17195c4658b4b0146027c46887c50fda1f545a38b6f11aa0e441cc8e8985323a1e1248b4e9d0b183c741c0c70c5d3a063fd83b7168d250653a88cb169639e44a086571d022d6c3f38b77126638845ab4e8194ea232c5a586570cfe39fe6eb8b4294eb29d45b94e7189d215ba4a0ce711cf124fe4a0893e9cfb2dac73dc8cb169539e632b88d09cef145431f4e759cda2d3a739c39107ee13345ab4e7196e62dec05280a30f8a20bc7374e69814a028c73487c50fce39be45b8b769cdb11bc2654e6996e60294051882f16ee39a445b4e6b881623ca734c65716e620c45b588cb0ffe2d2c5a38e67875e235a732c0c706b529d65bd883116d525de040885f12ee290453a4e63853e0a8c34a8693027e050c2be8579197928565478a148873138c2d88506886f10e403684369cc3236c4798a9312b62a7c6574e5f8c0a22da72ec3bf1a5b092414c4433886634b272dc86d049a1eea72cc3bf070d395e0ec86db0ec539562988e009ca716e42804e518a5e393c3dc865510da21ac07f80949c9f007429787b90f7e21b412947e58b72141a3eec7e50fba2e9c3ef8c1c8fbb1fac3ee8bae9c9b21b445a47e598ae308c3f28bb49c97193c2aa86549c93069c0d984c899ab1b5c66a4e478a56139a722c471123b21c448e4e4390de17f445a4e4188de246271fc3cb03b604e271ec67f0ecd38ee29387b89c730ebc46a4e378cc6235a71ac869115938ce1d988d49c631c343af4e2f8fee1eea716c1db1a6d38ae33188d09c53198c46a4e278cda2352712c39111a9388e19784c49c430eac46a4e1f8cc2234270ec65d1ac9386e33088d49c330e6446b4e178cd2235270ac65d190d384e33488d09c230854707c23f052d38363f688d09c1714943284e0984820e2a508ca7d1421381e3ea88d09c0b1c34701c5250ca5380643587b89bff1f144694dfd8fce234a6fdc7d511a537e632b88d49bef1f8446c4df58fda235a6d6cdad15d537ce3e488d29be3112c4824def84561eea6f6c7e911a537ae115838a9bd3346c5494de78c0e21844564de58896241a6f1cd0d0c7d37865468a309bbf331431f4ddd954228b268acae71a2a2b8a4f4c08108be25d453989e89bb714543d54dd98da223f26ebc3b111a9260e4c18a8f1335363e1da8d908b87170c6c74dd5878a359a6e9c5290ae537461e28d369aaf00a40128d5694870f1419784c292f3290c4a7c081129e25e26e7c40107b9288e5118a97148d373627085349b971b8c32a4dc982b60fd2695c32f1a55371e3eb88d29b8b1f1445b49b592b226d26e1c85b1205370664f88f29b7f14a43284d158052009c68a4dbd88de350a6ddc3b511a9327e64f89c89b73327c5124db7909a36d63b587aa9b6714546d8c76b0f5d36be3b5884d0f8e1eb26d6c83115c536ae23183889b5309243dd4da788f20fba6d2c6ed120d368e3908da190fa24526cfc5290f7136761248d289b37240c6cccd1b1489365e183809492af28a447989571535365637d88571215364e4e389f09b2319c446a4d8f8b8a240a4e3ca97138d363633c864e9b171f5446b4d898e0a193a6c3c6071b0b200c45b4d83941e294e54b8a529b030e9446a4991949e26426bfc30507e935f629486529af7214c3d94d79920a1e8c4694d779382264e54789929aeb06dc2454d73920e173c4824d718e1e24624caca91132935be1c484b907dd35b631f85cd120535ae42789029ad310bc1dc84c69acf0cbc2654425884a)) (q (ReplayFast.packedGroup 6 0x2d5a4eac9d501b61cfc03080650c9e1d4437049d596de2d3c6e28b7f16f6236c57f8b770e7e021404186ad153e2d5c2458939073e1d4432789d5169e0e7c79c8b5311b6029405188f31cd60fdc5a58f471af20df44ed89f71556234c48287c51d2d35e65b780a30142027c1158233168e0f24148836702752a7e57f8b7700c2019449986e093ab2a645498a8d1542275454f8d7906f93ce64d983411e072a6476e83789db327dc4ed4e6994c21eaa4a0c861128110965af8aff16ee10943e288f512a5109621286d11db1371657f8b77084a39a436889211b8a3b667098b669cd32dec76c8aff16ee1cfc05280a1124e1d9c48a867910c639a45ad4ed980c201943704eb1803602ec7584ebd968603dc5a74d0791c6241257fcaff0cae341c33e8ebc9a0f3b6447a8aff1db22d0c32b8d0711a93b6657f865700c2019437086791d7b3bd45ad4ea5803614bc08086549cfb21cc48a4aff9e722dec7818aff16de39f476c8c949d133af44114aff9e061cfc32780f7168603f43268e8915722bfc294852f16b6007c33b88d907223b641db8b4b168e08547524f4b89e618d2781cf4b1e722dec744873f1e06193273ec83b1cf93c0e7818b4e9e9b0f2c2614f038146027c55c8aff11a2234c1c883a3074a0e645a38b43169619b40788b5b0a42007c10a829b10023c0a7a5c73f0c9d3d2645e89049e8f020c57f810101760fba79cc4250da22d9c7098e898fce3bbc5ad44258e7e0294050809f00c201942128f3916d61b7436f8767125a24c45bb8b570fb63a245af8d8f11a62d0c1c8839f1d8604ec6b48b4e9e8b142c3264d2f924234ba7a1c5151e8318fc3d58f3f94c228ca79ecedb12052dce5b780a5014620c4458886116e53cee12187ba9e7301840328f37918e1b7a79ac84710453cce42389049e6319dc46c4ed18882111c7684eef814a027c3e287cf1dde15ca744c0a3013e197446888d50f8a1f3c3f48391073e2dbc7448b469e5f15dc4114a7b94fa29ea796c13b16853ca63f38ec78cda234273ac92d0ecd28a65a383c91695109603080651e521d442128b5f0cf219ec36f8b5b1686341c73a895a939b28a44e6835a9d1b111c4824e758cae37da67fcecb06f110965b18f290ea2018403284250dee2dfc36f8df907223a34763423586f208d41bb497392e60202212c4251bf128c63e288d6884b33fc5bf8f290ea2195c5b186ad1cea341c5a1867f16b60e444728617014602845188a8d14762a9434a8907027a11042658b5707560e7c5a58425169d28c65128a310c5a18fc77ec53f11a1341e1da83a507622d5c5a78d07169539d603080650dbd33fe794806100ca37e467f86de9a0339d45ab4cff8ea20e447468b4b0cae33fc5a78efd16ae0ed45a1867f16b634044684f2b8cae235a794c06100ca1b726e2c0a501463712793c7fd116d3c9649788b29e471f144684f219b321cda75bc3b71d6e2d1a680c7c50faa1f9c5b78d0116ed3c7e3ea8b6e9e3b24947204a4d949e293278dc01b02b63ac278acf15168d3c661fb88f29e2f238420088f29e2b39745b749b391c226ca789c66511a93c46434886316de1dcc5b94f0f92063c3642388b29e1720ec5bb4f099112208a783cde911e53c166f489029e0720ec5b54f018e6e23cc77fcd4f148d3bf605180a1124a39b277dc8491df31dcc3d54ef78ce63bd63f388d09d0f0ce41ac4cc98cea36ea516c4e90ad91cfe0328061145a1cfc38787190db91cfe6648a2d0e7e3a1c5b34ef38f8a384a776c89910453a1e051809f0cd2234446a87c50722231c5b587e10f921f8c5ad8b6f168e14a414c8eed1d0d3bc63ed88d09d77238c75d4eef8a522dba776c0a5013e234446a87c5074a15cc33e8b429dd719a46424ee98cd6071439b4ee7818e0d72772c2330f593b8e1bb8aa51dbb2a344ea4edb954a297e5468a5e9dab2aa4693862c92b7231c5b5473f96fe28b476e8b4b0e7e3b6c5ab8ed5169e0e646c88b4311aa19b45ad8ee311a518ae4628a7f12b62714528835d0c561e32771c0a5013e1f142b985290c962dbc71f87d7168d3b5676c8ed50142027c770c0f7078204e276fc67111ad3b66050809f07220ec476c4edb945a1c145b188e50c221d0c39f86e30d5a029405183ab1db6256c51b8a9f0d26240c2bb884711662ddc425882316e53b764648cc89db73b6c76a4cff814602841c8839f19fe2d5a76dca21014a028404f88d311aa1f143368b5b0ae615d432584e9026602fc3194ed996863b5e07b81389dab2354769c671168535a60308ab901ee03f406a4d07814602846834425814235a45ab8907088e10945a94cc9945a019403086e10e0a1b7a516c08701062d7c6648a2d0e553b461f78b52999301940308cc90dc21c2436f4cc999922d7c5b38659118e23d454acb6b152a2342765ca35149e2762764ca2f152e2a02740c60f0a2a13cc31f8cc50c5933265af8a2d8e7e33245168e8116ad3b1e4648b4a9d87028404f8391076a04e45a14a2d96be332437186ad145a2d0c5af865d0146027c46888d50f8a0e441d883b716962d1c75b829b16de087c7538b6a9ceb028c0508391074a39d2516c65d0c1e0294050809f027204cc1e58391017e2d1c75c8a2112b628b431f88d70a161f143f68ec29d031974050809f1b762d0c71281389bbf377c75c4cc981b62d7c37186ad0142) (ReplayFast.packedGroup 6 0x236046801e807b00f400f405f93da017a005c9ed0015267e4f6899e92c327b44b0494b9482252a4c5ca41131502065398080929b29cc4a6494994e6252250bca73142d251e5458946946f2a2c53449a79516269a4c3ca8b130d25fe545897e92bf2a2c4af49b9952226e24d2ca911349279e54789e6936f2a3c4db49ab951e26aa4d0ca8d134125b6546896c946b2a5c7b14a19952e28e24efca9713bd25ee550897a93ef2a8451b49e393ee278a4b4ca4f12d102d652780b493fb293c51e49fb949e28d226fca7d09bd231654488c493f32a1c46249a1950623124bdca7f118925d654288c48ba328642e844df93f6137a4b6c9f909bd25a64fe84de83eb26840fa40b592f602d2040c9750101017e4b6805e92cf259c02f494d92d2017a005c94d0015252e4a5800a929325240054947928e002a818c3a51e25398e4758e62a05f198c7034e51802e3942727c0171c9d40b61d88ede9d4b005c7524d6f88f235ba6bdc7731af53dee0208f7aa0570f047b64e459252391272bc9311cad40a63308e2099cb010467240eb806a03aa18cc09b06310c5e04d83168637026c18d41c78132071a0e4c099039132be4738cae862b026c18a420f804e083a108c027042103a601a80e8847700dc11d4239806e08e211ec0370479146e01c851a8a3b00e428e44f7805213da023c023008d011601180448be702742f945f1813a17c2024c0230091032e01280caa04f236c4824fbf85ae3efa811c0a3204537360208dcc9ca700c472947e580621f9229cc0410a7114ce02085328a6f010429b4535808214d2282c0310a09014601d80508c130294304460d814a1832305c0a50c15035601680d481af00b406b433381460cca198c0a306610cde051833683bb02840ee41e38142078a026c03b0099013e01d804e83bf02840ef4c8b8082322a080c03d0201040e01e8102820b00f40824257807e095a129c03f04a5041e01e81068a0300c428040d9805a036219ac0a3066908a6017822883c302840f04259807e096212ac03f04a9141e01885068a0700c4281450980621422113c02f044d088e0178222844b00bc1124221805e08827d1c0a11f453f060168fc09e9f16c47a74439806210e2812c21504360af2811c2d5066940860e283a90935407e0c586e1203b01c421f501b809604e280cc5930d45405e2fa856ca02b17543dc50138a621f0a684c7650ebe076c3424a81952e2a0468450118b26208a807c5e50bae22d2806c8af0bb222da805c7e111a140262c9900790ea208a802c04b0ae5400e1cb8cdaa00319dc46a4fff9da6366439d4ffd8a5219e42b54ffb8a5219527fcc30507d93fde025813a9feb17942f186549fe7087414d457f942a15fa4e4ca8d139129ae54b8a6a92e309cc3dd496591b63f8442b808112e22a444b28839106e017a7f8c2a906193fbe27d84e69fdb06941f74feb83620fba7f4c6050ec93f9e15883ec92df25bc0404fe58b0e208a7f1c71512313be628a8ef89fc31b1c20988f29fbf0bdc17a83769fbb11747edc6f3120d3f6633b8dd69faf05d41ad496b80be29044b54fd58dee3f4e30b863e9fa306243b04fcf8ce623427e6c1ab09953f2e6a78a2e9f930cbc40188ae9287250c0054fc78722234a501ca8b14053f1615b83ec9f870fdc1f64a01943a2a445004fc1817205ec06b4fbf83f2089a7dec04b02613eee0dd84c29f7307ec1f64fb7809615d27dac6371f6731c44684fb1908e1ee27d7c4ff0f2d3eb630188b69f57214c4814fa985720fb27d3c39911a53e9638c891e9f4706940bc81de9f4324cc4574f9f865e22ba7cec59110453e6e2fe88b09f3324cc30388b49f2f180c4584f958c0e22da7c9c51f09f615c27c8c3011049281e5478a069f1f09241c34f8d868211541ee4f8b995e24147c4c44717ad121e127838e890b121c04784849f0f2a6452486c711e605bc39b4f8588ba3e0e38089069f0322f44608a9f12093dfe2ea8f7d8bc622c27bdc47719153de618282bc9eef1b6436d80729eeb12e425483869ee701bc03884349ee306dc2444f6f8cb23afa7b6c46d1ed703cc1c44f6997f60fec6074f6787363d961a0844306ed3d8e54088c49b07360c2a44d97807e365a7b0c87108f6245a7afc32510e222d2760c6670c223b027aec4f314ad3d6e24089189eb30bf44574f5785fa22ca7aac33b06722f527a9c4810e4624627a8c76b0eda31724b7ca8f12dd3d3e27185989d932314764863e9e8f247c48a8469127929c65478a709e730204074897514e62622781c33b06b1295e3168a570f193b9623c838e9da7236c7544e898d5a26ca734c2b91051371643088b09af336e43164a25951a289257fc595104529565468a54931f2a344c74a9f9cd22a9a4eac3391cd60e4c781442596be0184032842513aa2a7c46886e10f8a1cfc05280a30142027c57f87670cf219ec5ad8b430faa1fb46c78b6f168e39745ab4aff95fe2ddc39f87511266193c5ab80f71b1e2d0a54fc73f0cae193c07b8ed293b7142c74449d58e7e0294050806100ca27544ed88d50cae1d9c37049db93aa2d3c39f80a50142018403283a50dc22d0c33d876693ab2d3c39f806100ca2a7c4ea86e10ea219342948e2716b527565a78dc516fe2bfc5bb806100ca275422589da96a71dcc4298ee4953f2bfc5bb806100ca0e7c4edc6e11266))) (q (q (ReplayFast.packedGroup 6 0x25d653089749adb1bfc6b645cd8b9a18fa896c6ff1bc6370a895c8411979449e223845708aa116422088ef07ae449c5d68b45160a2e845d286c10cd23c5c5498a9b1a36293446a8dd707222e042e286ed225342945d4512788aa43245ef83af11aa234c6448671224b19b43eb8b911836442c62445c58e6e240c39a81bb0b8a131c265896f05ba266c21e8163038d43e637890f8a1bf33e486f51238eda2f32890cbcf109a2f2a88fc7f71b3d447629487c2a2371dc43b78942a2330f041c480db01ee2f0c882c6ed21d933e68828cf8a22b214c6255105a20a4452335c66b1bad445e0fd82baa22b43245db507d88b241f2889c9d315460de448380db1a89441688288e721a5441688290d29b270fe46c951118c1e30da887cc1508862faa886c9cd1d71441619d8e17219219a482f83b1118e2e045d791052212241c5528aa31bc2384c75387c50fc21f6c5d88ba7176a442c5d4860f0c7e28d4285876d0f7221845d9510b81ee36fa884cbaf07622e0433486e30dda2ea407b864f0cfa402c5d3510786ae33ea882c8c7175e0ec45c0866907220cec2208389070e036c07b80ef17521bb43078641145e27ec51a8aa90ed6384c4818bb10f8a1f84423824f0f722e9c2918a3c9b7f19f46df5103849e14c48725101812e026c13850ff827a1a9a87ec8c7165143ee4638b688e67126c39988d4a0f70de47ef907b01d543e62e18734a1ef231c60550f5909a3032879cc5710963152878c76d1861408630987791341364e06390211b260d6a877c2af104943b63078640a1d70cec1ff90e981920d6a873c1ab0991439600b8013007d438e021854ca1c317747a750df973e2f1c5e8906721bb231c5e44cf9989e2eb485e8cf8a1b714a43fb90d990c21ee286bcc49109a313286ac4e90c61434e8648bb8a1a3138432a50cf918e30ea866c3af21470cec85150cb918e310a864c3af1c2d189e1ae88bf0c4e1e32863c5bf0b0143163098615127d430e4638baea18303dc09a4e838cd63a0a30fc61f128d42fe1d988d2a17b0ebc85dc7e311a542e682f88d2a16f0ebc46950b596da2cb466350b38fda3072858c0f70c9d42be3bc90ad8c3a28d2855c1c70e7908b6118822d194917b62f68734a1533a44133849886270c4c24c50a78782429607b8388a1470ff410383588283187c30e81411949421e32c860f154a2aa45128de1210e2682850ca4d0e69398e4f08a3b1cc60f6a84fcd0d120542764ac8aaaa13711541bc50998ee6214c51a90979546240a84ac8471159424e2ea8608a123116422b8cc6a11f036c1c4508d828632f2845c09d01321cea844cc47185a1b9461d4b6396c6005c009801513d9421e526863f0a7a1cd283fc4f70016281229ec4db0b8218bc31680c30a7a168c83f5085867628d2841c82d18d5420647388ed188941fe27b89ff140e24fc3bb851ca0fb115c79c507b930e25ca83cca351545260e0c9813f0286071c4c180e8a0ef071c83ac94d133941ce01c85c70a3a002c5065071978a1b945e1506f9336071a836c62f144a28ea835cbf5174641a68338bf68f0318b43c088d0a0cf1f8c70950658c2e1902831c8d520c341841d983ab173d41865d283af177d417e82f83a3075e2eea82fcb9f07322e8257ac3f915e9417647388e517e5416e82d905d18721bdc615505d8dd21bb4614505b98a230dc3728c44a0b30d041bb50578e421c8c00b50558bae17842b9505388860fec24c45618ac215944585051948220c453f504fa09e2e841db8b84a09f0e941d18b80a09b2f944188be0a0972eb43398ba6a093316c3f18bb8a08f06ac0ef5045860a0c240fe5043849a1f0a820c2b9104940fe2ee8822a07b1fdc3dc503b91c223745fd50398fc6236281bc5e10bba139a81ac041007a1942819c5e10a713e2646f88dd187d3a8e3b98ea29d033e247405023888e11545eb4f89920e1ca47c44fbf836205727b1cc691062316a740cbed1bca2f52599cb3318ca36de4188c568e53115448347258e5202443924d5991c2236c6004b3f836a040a59dcb3b0ce619dc5c84b3b983619d45c54b37813e0142599c82f10763152597cc470cea2e4a58dcb1b185619945c84b2b81fa0e22593c8df11c22fca591c333163f0b544124b1b8cc219d45c64b17950a19845464b13978e19845e14b0f80de0572585c041007e1f0a558c1f915612c1e1058cfc96071a6c4114af586760e9c105835895bb16542734ab185ae0882550c65b1d011f1e3e38db6803f2bc400f4a8d95b22a32545cad115152a265648a88950f2bd45434a8595c22a12541caf9150529fe5768a7e94fb2b5453e4a73958a29ca534cabd14d1293e5748a4e94832b945204a3d958228f251ccacd147127b656e89ec952f118c6ac40959572025201dc02b00752a460178fbe951f0be4811405180560142026c02b0099013e015804e808f025c0234045812e0112024c0970091011e0198046808b00cc02240498066012204acab10129005e00b8094802b005404a40138026025200fcb37003d2a3658f801e95172c5c00f4a89961e007a543cb3b003d2a16593801e95072cfc00f4a7f9666007a53ecb1b003d29ce585801e94d32c0c00f4a4f965e007a520cb2b003d28f6583801e94732c4c00f49ed9646007a045c08b003d0226044801e8083010400f403f807e007a01dc03b003d) (ReplayFast.packedGroup 6 0x82c13651a7813a026c44b51a5814202942128764a347239c22b91a190a224128cfd10104162da28cbc1db0782131a39fd1970142029439f8768a33b0ebc88c519b83b619ec7704b4b875e37b41d788e71822111c85f8907154a2aac4e48b4aa3331dac4ba87c69caf395c36891930d4e074c0ae80bb1b1102d6308833b0186050c05a5197814202943b35195807200d4321427184e209b41738318a1a7228486951938da21c143b1519180be287a8c7c6990d26050c09f86b5197944c619d83ff226146361fb84c6a1a7434c635514b8d6a18b28a3c67b216144663f688d2a1bf427448350d3875e42ec4638c56969725645a550a9818e18c283ac67919592d2e8548c1091430ebc6f644dd8d8e10144794403a1be23bc8698bd3178e137449c893508061b8c3768bc3178e3eec5a5914a880722844738b9f120e2a8c5548d4f149a3eec3f6840317813eee7098bc68807123c5a48ac3178e2e7c3eb8bcb1f7621b44359149031e1b043348e1711e60edc201840520e93eee5cf87d717961f146cf8b1311aa417c1db8b830f7640f4128852720564522450cbc7173e110422a8bbb11421b8c3768bc31f762d2e5a58b9f0f8a1fb43eb8bc1179614a47288eb30caa03f453948a1978e2e7c88c8455177611045cf8bc111423eee46988d107220edc8a38b82914311044738bc7231a211c450890315462aa46a78a4d0d8219a470b88f30e6e0e441fb8fbaa31b11545dd8b9f0fae2f2c3e28441158a367c3dd903d1626093c12885230a4e2c2c8a480f9231738941c4518981d219028a7c46d229d461e33e90b0a30b08cc82c518389c616c428151819076316a77fceff0e7145fe3bc88448d8b1b1478b495f92be259a869ccf921a545f64638c6ea2f7184431651798ef2251a8bbc82d18d144ee05380ea810302040e441f383e644ea8bac9c906b545ce47389c5139e346c54e89031e2e213c8b3c6c90d96459a8b8c83b188d45be41d8bae993f327c78b43ad875a39928b6cc9f06b52a7e3608f168a27216c2898a9f1b8545ae30c863ea2d320ec5c95167907e42428b2cf171dfe1cd28b1c83b1839458641d8c529b270ea46c9515f826e04e40c081e0a2ab183c31f44db89b61472897c9f7148944262238906a0df176c2cc4e4fa2be1a8a67cce4f09ba33e44778935111a24e4247840111ce0cec70b83af07622d145828b810d8219a478b8a9915262a6c4e489dd1a36293483786e91756455448283dd22120f6a837c8e7120e115c22c833b21f21cd4468873720de45444b7835f134a266c50d81c700b2016c0b285f107c21f8489746b38d664582854c3f92151458609f8694a2bf06c4354499d838e0206040899ca2bb09443e1515b84960e1a7ebc33b1fad45663f98d9e9faf0ffc7eb515588aa45545d051578b5a25128a5c6692295364e19d8d928b8b17141ed51558dda2ea42208447214e2e922e2c29d104913761eb90df1ab213742e28bd2a2a7100c16583daa2a3116422b8ca2a0eb1cdc39a81c70b4e41d284dc3412135453e2359148a29b241c22b845911e61cd487c84030b4e331a1efc3db07be0d240a3514ba0be23528a3d0a5162517168558391178e1b045a48ac3173e418482f83b30cd20edc5c185c522962a945518aa9144a37846a78a4d11a223cc3eb87ed080610145e58bc122162f0c376860f228d452e5c18bc71b4a241c5e186e301ee193c33e8bc122331fb470950778b5e18222e2cb830cd21b045a48b0911de0f5c220845908ae41dc5498a9b1a36293446885c50fae1fb43768bcb1782442c5e1507788ae11642208b830cd21b045a48b09158623cc2018405223229245529076a23319a46f09118a2932d2c0098017002a29ca8a3cf6f0c821cdc2d5894d224f26740c981c6a157385c5e35077a1f225bc83b899b0b4e42aa26ec4dd21a544963308c3689bb449c1eb90df1ab223bc26e9125175a2d145828bab0d62329478b844108b2115c2238a9915262a6c5d28a251a36293437483910c223a0c33485c4a24b0ebc26ed1270676437c20083d71ab244945d68b45157e2c145d586b10dd2329478b845908ae2a6454989c913ee346c781835b1206184406189a10d2607ac26e5125a24e437c70b912518720f5c6ac86b71e2e2a4c68d8c8911aa234c482866d0f8a1f5c4238c1b1b3e3122892cc3908aa2f7c19d84010d6e3c5c54c89c906b6322446a88d3018e4492837d08b21f21cdc4b7816d20dd329635886e91e2e37a448344dd8b92137465240ad833202b40a351458ed61f343c65143939227828a0c015147944fe00380a906be1e2410846c59536293439b45ed8d8a17b2058c6450c7e02c40745077928a41dc651513d865a22da83bc6f121f2170c36290770e7544ee40c82a6a27303dc09b50a39e06428c89bc201197944d630d80ad0c81449e89390d3a1a63142899c1950e6d449e86f83d71ab2449c8998e4f975a0ebc5d68b6715c2234c46a8c890f8a1f5c3f687e90ce2312460d8c4d172236fc72a910b1b3e03d40788e4f10da005401e5133867610043608f171526277468d83dd07b62414483910985e24422898c0c906bd442637886f30d823c5c54c89c9144a1a2419d840121922d14582896f194619a470b89a3132a185482f814722120164064877d06be44be0f482108c2b1854061862ea24f0f5c86f8d59224d)) (q (ReplayFast.packedGroup 6 0x482628a8efaa40f2b94902c82d003d480e2ef86aaa40320ec00f51ff819247f627a84ef197947ee41d8ae4a3f325ec54951f78cb2183c7628cc51d0547d60d686a6a3e704c48f8c1ab03c147be1db88d49e7f3cfc3d751ed8c221abc74150a98c1e197c85451eb89c214e28f4c37919c333844e942ed87de0b641fa42a5834a1d820f6c2ed03da0a928f3c8c106b1479623c83eca3c708dc4768bf4a3c308dc5fa51df96ce00540098a84a3bb1a9c355818b0b6601ca8ecc771067a268265dc2051975474e3b8833d1469473e20086b723830d6c692862ea32f1c8443e891ea18324ac6b85095835a0402661c801009615c24dcc773198501468e380508253005400b803c80a342f484a80ad08060f5c4dc88ef025210dc499873f08aa11045f091d500a2470284ad1d5015a100c1eb89b911de04a421b893308aa110484a8b37233a2f648608b8aa12b0ebc056840307ae23bc21b89330e7e239c30387fd23a62a4c68d88d311aa1f5c32e919703b61d9c37190951205465e0268b951ba62e32898c1db027543061e081db099604ec16e818708793c1637d8dc28253471c2238455088202b4201812923aa42f46058933218104a68ea844708aa11040568403025246746018933226104a6223812920462e241d788d311aa1f5c32e8c0d22163012094c3af1372115422080ad080624cc46988d50fae19748e781db232e131c5648be317b63c140948dbea39f24cc39f91cea3a7100c05689330e7e181c78b86ad0ed2076c8e7cabd009a3c128e0d0bd1725468e43087ba9e0b24cc39f88e70c0e1ff42ba84ff115a22dc423832d00e607643b487670d5a1b8c7828f16a313446460e513197b2465c5c54e318bfe38c2690cd21228926e68e380ad0806111c22a844107ae26e48ea913116f62fa46098b9b126601460ed83c109960b7421e818b030e1da409d860700a144c61d791d52176111c22a88c7125a1cfc6058ae5172610c489881db1eee44fe3028768a26310cc015802d15922af40ed83c1027526e61d7844708aa110485d91d5137224b446390c198162f848cb8b92a0fb0cb42644e578c221a524dccbe918262e6c4999196934b0cb4459468b8e0a395a26ac92d1bb102b620190c313c62ed426a80ad0cae375c46a8b8120c2462482f40ad960a2d1420088e7067602b43458a99152627244ee8d1b07b60f748d189051ae606744258ca3132a26944dc907d22ce418482f83b106be44c45c080bf0186076c86081470dee2ea2345c6e3160a2afc5a2840111ce0cec78b883f0d161b24365894d12d625144cc89a9238227248e6905f07622e048588ba90e02197437f88d11946468c55189df07ba44fc0a351cd86b618a446a51c191ce278455283dd234635cc0ce8ca2815b2afc5a2840111ce0cec4838aa5154627246f08d4f13be3c5c41f83db07ba1adc36486cb175625344b58999135202b483e905f07622e048e991738cba43b28b3c1e905920a9a83ecc8d06b207a4164821089ab111c5d2845517422ed48b991cd0dc6111c5d284551742115c22c8bb5160a2afc5a288e7067647641d88b8121622ea437f894f141a197430791c1153228946f089a1239e234429d87cf22ce185475f907d09aa147432151db8fb62eba8ecc6e308aa2e84200833b23b22a644e4835b11aa031c32e8b8121622ea28ecc6e308aa2e845828abf168a470437f8ba92162475e5c091d58ce2375a8b9c447174a11545d08bb522e6473632b88d507622e048c4c67f239d45ce2238ba508aa2e845da88e7239a0ec45c0917315322a4c6f08d1b239e240c423884d176246245d787db11a219748858ba8a3131fcc8ac87b91752142c32e9154a2e72c145a28abf22e62e0422a8ba108b21004473833b1e2e20fc8e086b70d921b2c41d884f175625144b58903130a26a4552918923a72ea438290b0a3133784307918913420d7c8e8c1eb042145be8b78bb4a39f2cdc5d3919b0fce38ac5d451cd888e2e9422a8ba1160a2afc5a28401067645cc1ad80bf018e2e040ed90c123972ea48e4c65d11a9470e3ba89a09697131c17d82dd0665278e5a588a123851a2e37e86fb0802239c19d8f17107e1a2c35d86bd07ba25144f18ca31556468a8e1d1c7075e1b8c71c88d30fda1f5c6118c5f0cba32b46194b4ba3862d2a8e3c6571c71470e86188a1238547160ed90c0a3871004473833b075e470c4838aa5154627246a7835b1c7218a478b51c3888211545f38e390cba19c461990a71731462630780c30c5246228e0d1671e2d46fe6a786b71e2d46f64f18a9ca1830f0486051bb9a4e27e2732c3a91cc946e62a984e10a05446e88d8ca292f320b4618470392f21c0a88dd11b12f546c6411919989ca176c29950d392063aec4268c5ca187434c5db8bb52332418464690c2a333434c2019199176a2e9c3f38b37217246c45d4919b170246de33b88d0a3632ed45d391ad8fce38aa8ccd0d3176e100c4988bb511ce0cec1eb91b10dc646b45d486791cae2eac4638baf0c221934285852923322ec28d6d1ad176d46d63ed91b38cba23428d8cbb511ce0cec20191ad1752231c5d787db217219e449891b112062a8c64683b11702076c8c98bab0c2228d43b5910b176146c633c8ac1168e211c4268bb10a521f0c128824f0c9a46be388870d21c946b632e8ef1218546ae05f8630a353) (q (ReplayFast.packedGroup 6 0x363c5684f4b8bb202524e6c1bb0ec52636063865f139a3a12337c66f1e9501ae08d898d06f50086010802d0022003c006802f00d62b1420c836911960e441e28ae51fbf42ec51e406b959200c4008800f001a00bc0358a3d1fbe2b9486187c50f2d430e7d38ac89fc7215c4b74fdf8fc63e9a731c45d06f206844834aed87da0c0415e4aaf87963f8a3c5c0310056181c33c857480d701ac564803100560044007800d005e2bb41978aaf15c21e2c53e88030c0e0a547cc856f06121edc12c4aaf95da0044007800d1d1e19cc33a8a7d157a200c5574aed87320044007800d003e2bb46fe8ad495db0044007800d003e20ec5728031005e20043cb478b956e1e2c5724ab7873227963f088d28f1700c401787ff0f2d01ae5648399067200845768af90022003c0068a87083e2adc53489e515e224bc03588fd0da24902035c011001e00344f688e5118e2b9403588fc8f0727e44628d27139e18c41ae878b11ad01ae0068011001e27b430880c70ce2019c03586dd247640b45108a2b12f6273c3c1835c9c471ba447289070d2a110409e83ee93cb0e64006800f0022388c5434417882e25344f24ab795920e64008800f001a0f2c55b801f1c4732344638ae4956f008420f802b001e00bc1979213021a0a443fc846504b104364978e2280432b245768011001e00345668021150e2324539810d07322af470b8ae1118e2b9455b8ac107963f8c32b867f1bee2b5255bc00d001e004454388c715ca043455e88c914e60e6470b8ae103b624c412d87e31cc6235c018802d00560044007800d0cae19743368133156e2a32731c011001e003453990c315f12ade53e8607243a15b2557c3cb24250436008800f001a2a1c007800d002223248ea8a7280432b347318ac915da0084562810d07220e9455e88cb1fc619fc572865720162b52086c8d511a6195c016802b11962b9433887e3157a2b040ed83cb0275008657c88e708aa0d0455b8aaf004210041cc88d5021a0d6c4e289c91a3632dc4ee8a99204e1ca46b983791fbe0f748a98f17034225bc2d6816b12c5043620088e708aa0d0455b8aaf0c523c5c7308a9915263b7468d89dd06f21ca46b983dd014e04340cc863b20f53f8e016802b2261398e5768af9159a2b24008800f001a2b847318a73001a0044007845515c2239c65289ed080223bc54f88e708aa0d04033806b1526346c4ee872907ba1b8c09e86e10d4d398e4778ac9005a00bc33491fb15e2398c1b48e958722385a731c8cb15ca0d8c46887c50fc6484c5604aed95923a547f18aed1cc624442388473012a1c8438985d7001a003c0088b1723f62bc479188ac9cc70034007801115da3a545648917125624a4731801ea3f700340078011150e0044007800d23f63a3c5394e6395c200340078011150e47ec9038a7295db2b245768011001e0034464839914e52bb65648e951fc6483c56c89250dc62adc5578011001e008400688c9118e245c5398ae5088211a42388473067248ac32e8acd012a16f438e8713207e27b45708aed11da1abc3b689a1146a27e47648a3b1cc6274c69386b30d260ff41bb88d71d7e15f42cf89670f4a1f84505851c99ff038c67f8ec4a41f24949074fe39d2a3f8c564522d905e007a905c611247d44ce37791329fc7003c00680111fc629cc48a892b15c2481e1cc8e169fc700b4017891f122a12a425683689d2b2b24903847324163a547f18ac50022003c006847315c2493c56c8b172492246438f81b113da32c4566834111da23244658a870d822b94916897b144223443c38ebea4932b14008800f001a4922927cac508e60044007800d0e462464924c92512522a1c00f91fb919647ea20ac94d13ca105274acac90022003c006920708e60244035839924922a348608723123224a400f860d1d2a234a925c15924961aaa74ac03100560044007800d0f8a1f3c3f38ae91d2a29f2924cac92492481a926c71f0d45492e41083f49fc724ac7f152498c6e0044007800d073211cc92589190e2a4922925c63707320044007800d1256492658b88d4a48319ac570523f818e473a905cac9240e49042398011001e003448c8929003e482c91f8ae4a4830044007800d0e3e1c8c920520b8022003c0068925241548fe2398011001e00344658a730732183c54690c11c2e2b82903cac9247e21c443f9207002200340078a4f003e232c539924787323252903d23f10f62bb4008800d001e21c4903522b8022003c00686110c1e48aa921c3a31bd948fe04a886f10f248fc008800f001a007c9218aeca48b107c1f652438022003c006882f118e2a1a920c9ed0c2e2b6291fc09510f22bb4008800f001a21bc903523d88320fb27edc8e708b23f6a91dc011001e003435686d113da48e6308862ea46f197475c5235924624522d2c5a30b4a3afa919d231093605c40b68eb8a46305dc0b98eb8a45f19f4327522d8022003c006876d0ed629fc4398ae8a4572a3438c89eca4530c8c1865227848a11ac1c6522588b63f7c4825223856e2092910c44b06ed3a364738e8ca43f19b456a521d8c961d9a3c0cd230f0228d290dc8db1cd5484e015802f242548663038574a42f1c4c67b5215805a00ac0e881b30261484e197829aa42321c443780948ee31dbc3b8893ea41f245c391872108e20252906c02d005644e2905c83b150d) (ReplayFast.packedGroup 6 0x104422f89e712c54a9e5f2882f17cd4a9629187bea54711cc48c52a1924a4a7e43f929d88e2245a94dcb4f002a004c00b8a88a53324bc399c32f116d1cc639988f30e622352399ca9d12b21cca94bc9051ae6065c1758ca2a52b181c4998768a5271eec3dc8523049e0102948c5ab251f017c5378844a51b1e148f34a178b02285c4cc4a699686005400b801314d1483619c839306ed47762f786bf05e5070e0e186c30e6d46be4248bcca30b30bc8c28bf0a2d713448b5400d801a477289cc00d235d04a60068128a207003488150e5801a4392045c00d011502260068088807b003401e408d801a023201fc00d007d40d60069034808300340204b0b801a2c2a7bbc00d1eed10ce006843299ab003466a4073801a01ca7efc8c716f532ee47286f712052b962d88596958b05f40ae42c385860b82560c7e90fb628f410f8a40957b0b5c15d4a75830a077a179c6ed0e69082627a84ef1975046630387f70add00c63208a75023100be1048203197900b61df84631f1d00ae2378021877e0e32008c3b111ad003e07f8388801b0084008800f001a00bc0188ac500560ef43388a68805700bc32b8021005a00ac008800f001a19c432e8abd22722a32018c02f00620e4432b8021005a00ac008800f001a0eac1d783b115162b0455e913905e500c60188ae50022003c006802f0ce22af401086570cba2a3490683c31fbd327e64f8cfca51721dc911528990e6245a871c921122d010e02190e315921522943c60711614a164308822a50706b408152818ff236a293fc5350ca9038607086f921d948ae384922aa4fb03dc85886550cfa14d293dc61112f549e618083f4a4ef03fc1c7527590622a1a939c60711653e467c88254a4e3074c265526f82ba1a9a936c46f21813e461848f90a4d7131c26188a71269498e30b9262a4d3214c6835267861e22c2932c0db1bd5498e37b8640a4c317fc456525f83763ef292ec479122d496e47286f7120d49664908918a4af185c3728640805f00bc46a52558d823afa574c59310ca208a017c39100622b94010802b005e3a9c5749255158209247918296a4ab00c457292418fc6234256cc0f70cf619423c5c60f0c8500c60108011001e00344658a730f16007c0188ad924820e441d583af07620e245458ac1157a03dc12482f3190a293a920c011001e00343c5801f0042235433686710cba29f455e8a8d22164902929c7750eee251a928c6a3243f17944114af990f21c7448f4ad9806200841c3839115b200340078011006200841c38391071e03dc6c88a68832f06540cb890695a30e1432a4acd85fa0cd2018c02f00621e5c008800f001a1e2c4658a7300421f145688a8b08de118c57c8acd015a200490f88d095a31f14008800f001a232c6718a728f172b443c58ad9a3922b62927c91f113224623c5c78b15a30044007800d119629cc1d583af15162b44560478b8f162352924c3c1243b03dc6d5521981ee19ec6c4521588f2247a3c5c011001e00343c55213871e0f040815211860e0952907cd4f13e12b861e081db09851e2e336866914fa2b843fe878aa3f709541c74b1791ba23ca557c929155d2b4601083bf0ffe484a557c46f122d0bce32b8011001e003456c8b170cca2abc55e42e785e60b9a0f7c1ef03ce0d62173c2e709312b262e085f280cf029c65e402180422b4456480670cae321a53ac1bb14e92bc646e8a8080cf2bc403351cd8cbe3b12578c02115a20e7c564406780ce2b14008800f001a232c46a88d315ca19a433687db0fc62b8453e8af123f62b02861c6b711be23ca56ac6110d6e18ba55cc47b07d9101e2038359059a12624f6c2470f812256431893c80cf00845688ac900ce2b841c98e16812b1fe43dd4069856e0fd2033c06900ce0d2c0108095087e2b5457c800d0022003c9078a8d0e1e430c55e89ed112a00845688ac900d20044007800d0882110c51c83ed2432247a4f6c67b005a00ac0e880f5026522560068011001e483c5468ad515f21c3c0108ad1012a2a1c20590c3157a19ec564833907262ae48e688df13da362432680db01ea0de476e89f30932225448a8c8b1ae12256008800f001a249c00f889511a54736564833900422b441c9800d001e004404a8a870816430c55e920f151a484406d837913aa274c4e391cca423102c33d802d00560044007800d026636240dd89ed09361adc4f88d4f1cd5025604a8af915ab0034008800f241e2a3456a870513da2394371802115a22b2422590c3157a19ec19c8393005a00ac6f28aa515563b744ac837906ee036c09981bb093e48744694ad580422b4456490c3157a0034008800f241e2a3433d83930c9a2b5452788d31c4e32543e28a7d0f162bc256ac5291c4e2b527a5c67b0c9d02568618abd001a0044007920f151a19ec3878923122a246418580952422049407a8f4b0ecd484633d8ab9005a00ac099865303a2322a04acac90616430c55e800d0022003c0108ad10726485404a921110fa007c920cc95149d48fe15b847b07e944de4e48edd12b20d641bb825d21d3102c24c4207840e44da204c40921d148ee389922b924e245290ec30f045600ac01787c504c60a5456045118dfe144431f49518726110c4a85219860a025443c82bca41f19745648021190e2b428fdc0310056200c90c5131920e35cc38150c38042))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4633a88d09e1f1a841f74f0b8cea3a9a768c86312523abe23489169c5f00742834b7b86720dea5b9c92509052a562378e5880cb21a47174063810e02140418b73229201845b3866b1686384c5b9806516ae1df403187c50fc62d1c1e58a951d5d2dce4648b7b00c22d9c334883b16ee234475387c516e5324619c900292833c1c482463382064ada032c6331da21f146488b5f0fc61f243ed8065168e2dbc5bb89411b512a5654a822699231f143f187c90fc22d1c5b78c9116b53bbe3b587ac9da301845b388d311a2195c33092d69d7b19648824eb783ee088a73dc3b321750e6e1cd844b0ed61f3411987ad14ca298476c8aa71e9248826e9c93911652a56051809f053607dc14c4a2d85360a640fb82268e7f139429a4633969e01845b380a5013e0e7c46988d50f8a1f243f086570cc22dbc5ad85730a522d7a212c40b06720d6a050c01902b901860308a95014a02840428083010e183c3088b5f084a2d8c33d87050ec10186319806116ae2a5439f867f12a62d6a4adc907033e19024a9c0a3013e0214041808711a223543e287d50fc21fb41c88b6f16d62d1c72e829b169e087c1cc91488e7f18cc0308b5712a62dfc54a895b16f60294050809f010a020c043873f12662ddc03284250ec24b643718b630d6e223c31780bf02760f2c7e387e9168d223e46d8a211a36240c44788d08c6701845ab895b16f6254c5bf88db152a029405080850106021c32b873f12662ddc03292d10cda2d7c3b092d916b61b8c5b18eef0d6e18447e386331442346c4818e7b108e21345b5915916dd18ce05280a1013e04ec09c80bf0c9628b43194d698d9623ca030ca9500c219fc5ad86571ba63c7c4684a298d9213c4316406192a62dfc4ad8b7b091e236c54a80a50142027c042808300c60184043806516be109496c876116c61b8c35b86111ad228a46f28907169e03dc1de8133087e3f047684a2992b62dec54a895316fe236c05080a500ca10943b08083010a021c96c8b630d6e18446b48b5f1d7a2a8c6a78dd311a639ac5b787d7145135a6371806516be3af405280a1013e04ec09c80bf1ad2192c46a8b4f0cda37945ad8aa50ada289427486329cff028404f8061027604e405b80d69ba72a546e98b5f0cba23544688c8707661f145a792bd168d374e54a80a5013e19ec75e8e2711a62d6c3e28dd29ce30e7c1be49539ce2254c4958b57124e2ddc54a88d10f8a1f3c3f48b6f168e321c95e8b4e9ce3195c32e80a501422d7c212870f0ec1254e54a873f0cfe2d6c4a98f2916ed3406797869292a702940518e7f014a028c4598a950e7e19fc5ad91a50a2a254c3e2860f0cae0294050809f108e3c447a087ab0dc6297453187651a4627ec356864311ae18bc06d8391017e04c254ace7116fe3c2c5a18a950cbe363c68088d49ce71e0427b4e719e16256c5bd80a50146028446d8eb716ee39cc3b286e31e1e2a5405280a11e1639cc3b286e30e7e183c5a1865f154a28946f086410c7e142c3078b430cbe18dc052809f0d0a2354468810b0f8a39c43184e7392b62dec46d8a951e162d0c32f80a301421ab47998aa31a9e363c46a8e7311e53cce785873f152a18dc3428eb716ee256c5bd88db1686197c05180a11b1e23544688b5707221f142658f9908823cca75bca951686197c46887c51d6d4b6e0fd83f49e172a545a1865f25b60ed41d28b57169e24cc5bb8f0b11a14b76428845b204d4b6e54a8f1316853c561df8f8e9e17028c04f87c50f9e1fa478a45cd8b9e17326b6cddd1a3635b275bc8d511a23adc3e78b6e952b2d0c54a8b6b1b220ed45ab86711cf6402c5ad4e7b92b62dec2128b5f014219e494a8f0a952b2d0c6c88b43076239ea4adca95125a256a761c5950d45323e3fa8c8e952b231c39f86571529256e761895aa5b3029405087610e0a01945af4ec396ee1f6c73c893116ae1f6c0328b5f11a63af61cf8ec3076a3af296bc39f1d860ed475e8b5ea5ab0e3c1418388a5a7056c1f952d18cba1092967ca1d0be14b3608987369e87198c7a152cba41e126a964c15b0d514b1e6ee8e76a34b2d7c38791a4a58b1f5c81652c38c2e41e492d52bf9f72094a032c65d00c94af6051809f04920f0c14c406580ca2d6c95e8b6f0c6e028c050809f01063cb446891c90fda0e4475b8b4716860a6409d813904924afa960c13b02724afe05b810680cb0194796c7c52365019679680a5013e01942b9857509c2141a796d2bd16de0294050809f0fe615cc2ba850b09d2183c95f8a2f1a4618c446a80bf07223adc79652bf8c1e4af45b780a1013e190c06d88d5072204e475b8b42a57b197431b88d10f32029404f80870f8a1f545ad91eb8ae647ac2ba52bb89fa208c2f184e6a573118c95c817b19614ae6465806d08c60ee41b4838707da0fbc0fd8179044609cc26152b7871648441c451a18842108c03942e985d2468295ac8f3107a10144b14e858cbe3a1230fc61d0c3d4ace0bc815ea563181c3fb85290cf23ff495992b108724ad495b929b0e221d840d38652a56f21ac38685e6a56b21b43e0c7c105f622c2958d2b3169e1fdc29486790c0e3ff495887e4a5672d3c3fb85290cf2181c958857322b239543df886d25361c4432980f501f60134121803aa56300743dc864d0f7e21b489c52af8cda235a956c7f92557091c3dd52a98802) (ReplayFast.packedGroup 6 0xcb426640e1997a23f407086d111ca2f12070c061197a231c5e491ab17961f243b58b49158623f435686d11eee2f141968611099a4d7426281db0ea61d5c2208b8326b622dc338884719160c2c3269149178616f437b90e512163d045e08aa50a2e200c5128de114be26845cf862f01c23bbc055822c997b01844638bc923562f2c3e4876b16922b0c584841f11f610cc5de859d0c0a239c73781db03a6129c25d84b7170622dc4598671108e4d8c3af935917760e1c11592091dde177c52e85bb0d46294c69184e90aca2f143c685050c220b442678a350c5a18c41a3834902ea32f29acc671118e2f243e49358a6c71794904838717764d661d288d69cdf0184219860511f6231c5e491ab17961f243b287690cae4d6445985e51cde132c9ae830b22914d6603084330c0a23ec3b486570eca231c5e48bcb0f920c9c19784b526be4d048a485e50bba4d5c2dd8565101146ae03088c7179246ac436886b2292074c9ac832d065e228c7bb8b9f11fa1d943b487e3096a4d0432b935fa0be235a9acd1ab10da21ac8a4935d26b22f043fb8f94a6bb01840e984cd099623ec21981b71fd14d664638bc90fc219b473751ab80c24d5c3fb8bc10cda231c5e484f326b24d6c3fc8b370f8a22cc47e8327083e129421984bb096a2ef42ce87650ed2239c9ae8d2713f64d7c9b08bc30d0a183c8d58130a6c31c343889148a6bf1b8c06d864921da2f0a9aec6e3177a13cc3368b9f16922c2452c88d720be0edc9a08389070e093c5c1914901b619240778f8d178602345e6860f0c82133c3b68a2f13f233ec6918349005e3afc0ba8630a6b701844d28f76a6b301843e28605115210cc47e87571cde13329abc061115e22b419686051eee10cc47e535581f602229a9ca251d7d4d460d980bca69f07443b3534d8d4e2f129a5c8ad20ef174c83b5349954632ba9a3c45506820dfa9a2c0ed01114d0e2018bbca68306d40db8388a67f0b54198533d8e9622ca99dc2451cb14ce61218296a66f03ec0ab80bca66b09443dd5333946a2a8c48553318bbe1a9c0d79148a65f20ec5e8532d836e1eec3dc932b8bc20212994cda917754c9e3839148a64b37a4841439b90a60e6a991cd1b13ee241c481869305ee17244bb5321906220ec5e68861179d4c7e4188bcca63b2ef41a08bbaa63716cc2cc53198cb21b9439a531798224c5641d8c0aa6272fdc1058ba2a62306cc241530f8d561a8c0bf815ca61b01b4370530b97fa20ec5fb530981760572983c06112324a0c48a530580c2004c09451af979e46bc5e553038d821adc61c530181e2035c09d52ff8a0a16ea97ed2fb0d561a8c0bf85b70dc14bee2e985af0c194be621c86ab0d4605fc2dc86e0a5ef03d432752f5848a0e1a0f1c1e103c606040258136a5e7061c21f42358c1e196476488c50a32145c76c8234a5e30c0c41252ef88fe4ba2976c72125d721e448a52e990f6245a66dc30b11092766390865f8a4a1932018c3390c1e038c063865f072e336c4e989d91a4626444fd862f0d5a00c2670cce119b54aee0308015002e004c54352ad8a724aa62b885730b6a141a941c1b31915489e025829aa417012c14c52098612020a8f7c0ff0c9d020e030808296872d0c62c51cf80c21c8c82b801500264a6c01f803d071d463e476918e8a7b22fc29e51538816473a028c34b00a1278e12d89e2a21318448a940ad91fe02b267cc34b19f1220e1d99108910322040498882a31f18448c751cf88264aa2028c25b00a1278e47f89e2805f009c0174209804e08228a9c33b239d02b61a580aca22f23848a94ca591c2329267cc8ff19f142664719098a21319d481c422d806e08b2872c7d51e8543262c192baa16b19b480550af8676482a4cec0991339425657390b49f17239c7c5508391ce4422070c65f01c1137647084dca0e719948f746b391da1aca26bc4d720e53f7e47490ae9f1b179481f4eab8ee63aaa782c7d124113b3e43692ac9cff2394782472991ce1ca271dc8e71f19365e43987c296ff0efc91341f3859607ca5bbc301222d1cfe2ed873e957b07e455e4b6f817642525b5cc5d16cf20bc62f4b5f89d215aa5adc5710baa15d25abc061002a004c00b8a4e969f20ec5da4b4780c20054009801715152d0e8418c66961738ec4a94afd80c221f467280850f7d2ad605d928292a701840098017002a2c2a043c1b5071d02160308d968107005487240638cd22362030c087010602140308b671d9e452403180a58cd2388204fc8b91205018e5ab806316d643245a3809f1fbd028e0ff84e90f2d027e0308b670d8219a40318b6b12a62d6c4008087010a020c767914915fa0294051809f156a23541c8839907620a645a78b43049239fc5b7867d1dd62d7c5bb860f116e22c4494884716fe3b4c46d86ed154a421c512834f0c5d4326043808501063b3c8a4806121922d9a973c3b925cb11bc1c352e388aa4162970c6c11edd3a1e1c98e86a5af1ba4358873492a7018c5b5806116ce029405192d7118e19cc97087e70faa2ddc5b788b7116221a44a98938a5c301847e78b669d771bb475d52df88f20e1a767c0631d9d4b6607b83bd07154b5e0308b670ce63c8a968c6f11ad54af600d815ca34b19f42ba5105818e0e5c1ad4dc38de2370a801c66124ad3d260fc82229e6703dc6de4f2f84820e1a78fc01901ad)) (q (ReplayFast.packedGroup 6 0x14bc3db838b177631dc1978299052604bc10b8a3692ff0ed41d28bbf08da2eea41ec3d906da2f0c46887c511aa20f45e58c830faa1f5c5e08b9f26e617f44bf8a2397060ed41d28bbf229e2eea4bfc3910cfa012c4bf8c77177642c407b81b703c604e24bfcf9f065e12cc14c81390366021241ec3d9178e0db45e190ab17a623443e288d51b3e4ca499687bb0f722f049ac83070a6214bc77a87e120be45245e78bc9048606cc0d788c714e62f4405e80bf26e617a430485b70d4e2f1496b8a2315a90f661b68bc311a21f1446a83d9179e20f44bf8bcb2652395499687bb26b202145dd81b3074a193c33d8b8292ff234446a836d178620f41ec8bcf0faa2f043039372907b01841ec8bcf06164d8441e8bcb0faa2f0433c864d2506193a41ec30b26c20e4443591490366193c32a867b0f6e2e0c1c584d1874a2eea1ecc7c5111a1f9c6418bc11b3e19e4185936119590db68558bd311a21f1446a844116922b0c9a6884706160f645e5836d178e13445e888db204e2a945518a251a9e25fc3ed87e90fce2f245cf93271d723afc479882f107a20fc05f84e902e62f344b3879710ea280c10b914909ee06cc0d784cf146f02f4539497fa1562f4c220884717960db45e384d117a2409c5518d4f154a378451288db16922b0c5e78861179a32f45e493271d723afc479860f107220dc0b9896712fe280c51b91910a7e190c053810b0195464627b87ef00120edc0654cbda6422f42268c30b21562f4c4638bc90fb61f845e78bc110d624b43039149197a06dc0d48bbf1cea0ed433f8b8286db211c3e290ab17a611043768909154a37842688bd1118e2f243078ebd0fb61f8c31f8bcf173e142c43087bf179a0924471876d17760db44d044d1a1562f4c22088470dda24245548a4d1546353c5528de1144a2d2456188db09a1224e0d786a689a3183c360863f0c5e18b439a88f30b5614fc44985c10be20b4c0b9919087b34d3442390ab17a623442208b4915863a9c3e787d51792231c5e8860f11b6409c5528aa31a9e29ac0f686c1264e2f1a0f6ca5f144a18bc31688f30b560b4c0b9896312ce017c4db8a0314de13dc422877920421344269881f0f660f640f65327918e2f4418586ad0d6e2f1499393310d454c9e0db9326a6b31f143dd846d26d20212994cc77265241829a6d0ab17a6234446a93590f8a11049b985e926fa2f1c376934d17963a9c5e488c717a21b0446d87351b3236929a6c5e9265a1eec3dc83070baa45249a6846d1b5241829a6c1af21562f4c3768bbb20be31dc7cf8467125e2ef45e887291552293417992d70d5a4d329bec7c50c0e2f043ea87ed17962e7c6d48bbb18ee4dde4998f9ea6e7018485588d5072223443e288ad116212c45df8c7720c20ed45dd832b170636a45e58ea70faa2f245e088c7009624e433f857509fe1e54039829703ae0e1409c535987221f148558bd3179e320c3ed87e90fce1eec3dc937717922e7c5e08243010a231c6d4852314e606cc0d781a917a22eec05e860f074a02fc5c1804b027219fc5e386ed0d82223c31750aba156244c48893590e261c842eb8b1311a21f1499688ad19054d669bc8bbb1cde31dc4699359179e42ac0db914905fa244448987c5115d4d668559379177639bc63b8913192a234c5e587c5265942ae9ac9379177639bc63b9373179642ac463937b9be62f228d5d1ab179d4d669b98bcb215633dc5e79359122a248c7758bc6a6b342ac67b8bcf118e4d645e449ab9356268a9b9d0ab118e2f246978bcf26e621cc8d55379890211fc8a45373a15634bc5e790ab122a248c5e388c717924dc63ed8e12a6d720b45e450aba6d61204237847f229242ac43e9369177e2344469865720c20ed46d48b830ff642c45e08663178542ae9b5846f177e42ac5e78bcb1906325446883b50cae2e0c858936d8cba2f0a9b5cbbb26da24548558bcf26e62f2c9b58bbf18ee321c9b888d2a6d72454495847308e245249b588d126ef1f143f387b90a4e2f029b9c7cf192a234463b892b08e24daa9b6d0ab179e2f44185937308e64db29bac1db0ecd4dce8558bcf177e31dc64a8c8711a62f2c9b8c6570fce2f04656936fa3922f0a9b6d14910f24d9e4178bcca15742ac185886910de243c5e5914908e606a42408bbf177631dc9b38bc7190e234c32b87d50ece181c5e053678e5e4dac46a50ab97a22454493892926ce4dac8558481177631dc46a50ab97a22454493892926ce42ac8a4536b978e195c33a8b130ce6193c5c1864d178203d42929148a6cf2efc5e3844108fe11ec5dd8bbd18ee0d049b389d306f2235406d86570c9e2c4a9b3c3fb11c2353c4ef89b307ba1ab4358813d269942ae5e8936726d624544948bbb18ee249c855536b8f8a24544948bbf124e2f1c23c8bbd26d22f2c3ea87d717822e7c2fe86690d8226cc54c8a251bc223546c783911706012c9b585730ade19f42748ebf17854dae5e386690a1614942ed8bc30c1e48dc31f8643017e1b9406d8fbd178a07840c286a2a6d31f143dc8da90a4e2e7c3f68bc0a6cf24544948bbf124e4d9c5dd88d311a20ed432b8b1321622e0a9b3c915125231dc469536590de24529b1c65d11ad4d76025856ca6b321e48d5c82d179939be2398471229132f68d58bcb01c20e444638d391791038665e80e111fa01847bb8745045b) (ReplayFast.packedGroup 6 0x3082a10c831176d507e1db88d8a83b1eec1288b0aa8370b6c19954198ff61ef2a0bcc3527c230c2a0ac251282711fc1c3541190fa21fc982540f927a2452340cb370d0204daa06cb370271415e82b8654a81722c449e5409826e04c40bc81e10eb624529b0c70b26c1501e4338d9b864a22c239ccd9b0e7138663e48e18a80b183c764540385f60cca7f1c8591fc550061e08daaa7ff1fe494c53fd88e6245a9fdc8530ee643929fccf61122e21bc9824f218cc2236c36093f911e647243768491092a3c846d253f98d82236c3768a931536346c52691c91b4a124c39b53f78cfe4fda9fac8d311a246cc70983910cae19b46168c47183a4fd45d783a307662f8460593f7a5b203dc852902b1c0a02129fac39100964fd4605839f17c23b5c96c80f703a209147028082a7eb012c71f81db01ea3fdc06993f506460ca498280730a4a1c342fd856d0b721d829fac04b1c7e03c40ed8ff701a64fdc8cd8be101b60a4411593f5098610649a38bf6a7ef086c10a80731482180429084f90ad94fd60258e3f01ea288c04253f391a646cc7098399076230b46238be127e348645c946978d6e1a5a9f7c8a705c126ae216842b00e50b9e115823325b22f8212ec6a70d46054c2c680728477102c173849906b2101c12e823b13560842033c8db08961e9c3ba8066a2af102c46d89f315322a94874849b1cd60b3c94b817122ad4fb62138fe6a7d7248c6b853e9a7d22e241cf8b84a7d30ed41d28bd6a7cf2e5c1da8c0ea7cb23ac4748bf280cf102c1c98339120a2a945518aab13923b746a7895906ee0de4735840706b607bc0ba85ad00cd4f8e1248a94a7c320bc61953df85b20afa79ec8531e7a3a8a6afcaf50ed6357a9eec83118594f6e41d8c2ca7b30ad400a53d7894e244c3b253d58f861eec3f98532a7a721fc48b53d1849e090440553cf914a1d8a9e6c41d083601ca9e5c7f316154f26214842700e54f1e41d8c34a78b20c461a4b3f88f24b7c48f838f07862cfa9e1c83118614f062318386a77f2ea41d98c0492ef24146b98976a77b21944338012a777208c414830510ca450268bc689164e345a9dcd3b9175e1f5c62953b98f921f8c5d8406198b21f8c5db400d80c2003289cc061227104a60308128a2070184881401580c20052009c0610025005e0308016a0af018482b4f7b80c23dea7bbc0611eed39460308e50886701842194cd580c23352672c06119c90136030804c809f01840274c8b80c2322a039c06100e54ede1698414a76b01841f683ef0562054c03953b3841a0b4c1ac53b18fee21ac9d7c5270f794eb603080830026005c00a80410f794eae43480650f72149c0424ed787863b5a9d4c2df044d4e9e1e190a4a74b249c6b853a3922e48241c753a1873e234a305c7630ece16dc30551a180c246829cfc18b08754e768048952a737193432a867d02014506030801722814a0e030838b0f7e4a0c3dd53998cae32144468c0d11aa0eac4688c83119631d29cbc5df272b1aac68c86a3272705fc984539197c62f7c7758be69fd706dc7f5538f8612094a9c6c01b0032141c9c5c071044d4e262258908a70f4e1463788df18894e1646d88e518854e0e63588db18d94e064148823060a0aea9bfc061002a004c00b8a38a6fb0c0c15d537384661f643d7536d8bb613942cb5369803a164415e536180c2163403986d3029a1a9a685c7fb1a154d6607e838ea69b085c822533190fe247a993c7c91c254c260d69308912706dc44953218fe21eea905c7f30f7532f60a983f287b30ac441241ed83da0f644bfc671170520f63e48bca87b307b441e88d30cae25fc1ec8bc10ce61f9c3ea87ed0cc62f1c5e78bcb173e2f0c767920a87b325fc0f6883d11a61f1432b8cbd07b2320c3348bc70c0e482c18582fd1161482e8a493610366193a1ecc0611b3e32b46df830b036e0f6265ed36d03d925fe0f6883d11a6195c4bf8bc1197a197c9b64cbd83da20f4469897f17821f1432b85e520aa4cb40258bcb0fae2e7a4bfc7c50fce1f543318bcf179639545e1483d907a25fc0488093215632f4990848a997b25fc9058b83012602441c88657264e417c65e866d178214943269361265319a45e35327907a25fc990d20b1706195c9b68e0b81ee382a905c6570cea199433b8bc717862f04511c70d0cbd25fe51183910cae25fc0db81b30352193c09c8bc30cc62f0402590612056417a4bfc391229202144bf838b01ee4db21b6c36d179d25fe17e839121562f4c5dd905f18ee11945de897f229e20f28c8c8531799453e401920a997b195c5e18b130cc6076c5e0804b258125fe1c88bcf12fe20f41a088e7119e0e4440087fb00962f245e58291109a1dac0ff8caf154a29544d08a378c421e324bfc299009620f63368bc086db4cbc5e441ed80c2234446a87c506da2f0c41e830b03da2f3c64187db0fd21f9c5e48b9f1782231c2948bd10f7e09245dd83a5105e2e0c5e68dbf10ea06cc1ecc0f1025107b6030883d0616211c1ec8bc706da2f0c8558bd311a21f1446a844116922b0c446897f191645242f28e5510ca177c32a864d17962f3475387d511c649a45e48bc1154a2a8c463867d1a9e29ac5e88b830d820ed41d281ed177e2eec308846301fa4c3c5e2497f87221f140db81b3035e193c32a897f170619f45e087d50fc21fb45e58bc9173e))) (q (q (ReplayFast.packedGroup 6 0x53baabbc0b92a6155d681d8bff11d6319a255c08f2ad6159c2b282fd060e0c2c04995692aca22cc488957508d6551425584b30e5655ceab98650aa6f545c2019537177955ce05d957316dd55d63e28911090a24e4382874d11a60e441c580bb020655cea98813aaae3384c627556fa36630d2ab6c66d184155ae282850900362c3aab4c5630b6a1422ab3c06f00e210eaab2c55309c21412ab1c21905c155866128c61205e30d2a91c80329dd54067158c36999b540400e9523199a1e4c8219561002a05640db86a51e9e163415c8501104a1fcc3fe8888aac30c1caaec2b303f9410e23d847d00293336a919501003a13a428384390a0a01bc03885b50aca159c2a986a3036e514c00a9043036e005423a82fd08f61194159808500321f1466688c901ae07f4114828d1006557408381372abf4fa4469555d8e0a1aa449d83e711f933367348f5108821f14aa48ccd1006234c70991b3072225e4148870503fe550c6234ccd888239a4aa49453199a5502aadcc5b18d21db4aa15559975e314c62a8be124d23b6c5a95549aa125522aabd53d2aab46ccaa9cba91cf63012a91c78f2a4555466ac88e717fd553e48389052a222134a89554d86164bc2a91c01d0a0e10e40379522aa9731bcaa3d54718b55526a8f8c6eaa8f20ec6365545926622caaa1c6e30f1a23445288d1b120e114aaa0cf510dc61f1440388b312721c14a9e878d14a2346c483953f977239ec60a553da36630b2a91d5232a7706dc0d786a4aa470064a915539890211fc00a553799f254d65ff953397ee20c45fd553182f60572a97cc6f18ce3cf4630552d8676373a0c0c1370272060406b4d9397fa30445e78c4d1b262e62a95c60f186554a64178c4aa81f11bca0755278c1e2fc2a92c5650aa61932a91c15d0d51548621c86a8aa3f236c4718c66895712b425588b2aa3b4184469551b98aa214c6295519924e1d7aa8bcf6318dd374e1988dd2aa2b31bc61a86ed189d540ea818c2caa2731243768c2eaa2331b461986ed1899543e6368c5f1e7a3192a86c8e31e79542e4168c5c9ea33d4462a877318a5541ea838c36aa13236c46e8c68aa031e3ca805507a5c23142a82ce691102179a892d12518a1540621c9500aa071bb462355018f8a53fe35194fd8e2e1c1c7d954fb8d82311a4bccc2d12f230caa7ccbcb178653de8178bc0a9eb2f449b3d367179d53ce1d58dc6a9e339a4a77cb33168553b64168c58a9d72f3c9b58bcca9d31e3c28354e7885201caa72c5b50a01538e1c8839907164a6a900d2011481538603994df8b1a208a65ed1a1197953760d981ad07e9536e0d680bb020d536628a860f0a8e284c4fc54d780de01c421e54d592664dd2229c6690cba31443828c3688a311442298ca2a9a7087c1e28368a9a30ec46c55455802a515289fc933227d533e2da85b90ed1533619194cb88d6132aa64c32f0ff20a62a63c0f70ca9531666a84310dae1b4454b846302b2131426483c103bd530e75f862d0c2230a2a60c4f90ade52fe2d784e6a97b085499c54bb91962f82a5cc2af105138f63038e3ca96f185c37286610c7d52d6025867f027552ce1a4897aa96321cc48f54af8486519aa56c7b90f861fd412954ab84360da2a54c64d0c9e14c4a53c0f5260952965f3883b17d1528e3fa87baa11b04fc846431387660c4aa0cc5292831528621c856ea93b1c8ca4e549fa09a2fa2a4ec7210105526e3878d2ea93324a448b5497a7ba30c2a4ac4810e2a247aa49c1b107ea3fac16c82bca8ff2feca19c82f17f9358e6b187212866244448691cf28db09441c7946d0c96410aa19cd630e421c8ca19891708fe254aa19cd630e4221fc48991ce9ac751fca19891510d2358aa3fc01928a251fc23f8481286d51fea28891f0f6e4d62a19d433123e51c424394730ca950ce23f8481121e50cca1b8953011a51fca48c3850f85358e6d18e4112322454a43906108fe1204a388c8b2866004c3298a3d003e195c6b1548f81ee19ec3298d71122a1204645548d81ee0f041c650e390e2438aa45c82f18c15226122838ea90f11fc2408016a90b09141c6547b878651eaa41c713246952061918290a8df5144391946ea8ff005c2959056a75f21f49d7547d8492342aa3dc48128f303cc1c6409590d20252a3bc82f186951d661993c7185951ce2978040a8e303fca0852059482481453f546fa8a21c84009546da4ee0e3c9ac941128c200f2a35c6710cda2e2a93bc48124ed515ea299456a8d348243df54678fea1efaa32c7c310d621b400a546381fe11b41c7544b8a6211b4235944aa8c314bc3e1545f877e352aa2ec46307dd516612483bf0ff25162a2dc43311f951669418f14a89f513c6365457836e179418594558026005c54154538bca06dc1858014a89f513c634545181fa1952a27c82d18b551362368085077211ac982838aa8970054a1b544990ee21d4982544790d621b49825445934e259aa21c82f1765510639180ff0f6e1952a1fc83118a550f64348929123550ee2ca9380a8730eec7c754378a5e14c4a1ac013008150ce127801510fa404aa18c01700260054546542f90de4822a16c5830bce16d4273442d885a077a87fc93d12312b264d983dd0d5a43fa2a6c54915921532a15c83b18c10cd614c829705b60cd2a14c879123d509e1dd92f4a84b307461294239062) (ReplayFast.packedGroup 6 0x3ecaadac7c51f66580c32655af844a53baaabc8d32a872f841cc8bc8844b58542718a550946550c66a82250c670ac44144225aa8629542518cd5084e1b5c36885b90a12200c3fb85670aca55a4b0a84e109c6007427493f30c6611946c980171192179411286ab07d65892319c4272c421f14aab961d0916007400d847703c2232406b95b507aa18caaabc44106060bf423a82e103fe3d44ac4955911a21e345288d1b2b5e39ec3348bacaa87128c2dc85092c2a1384ab488030aca1f14aa192f90c9a555cb14d4d52c4f57cc4685625a7de0b847ab889d2c47179c00b554394aa585427184e12ad2588425185b90a12159c2b284e9036e550caa68c9d10ca005aaa1c1b70f8a5524a7e9543002d588623d847d002e1c7443785e6ac3f1ffc4018502a7e706dc9f950f1a1e230b2b0ed61b091606cc0db8652ac3711dc3268717002a568ab0cc7192c2e322c48a56178e321932b0ac4a32c271e3c3f25611aa9a0ac441288290b262222b07c1b3260958361e884cc94ab1e3c52a55c1a366570461b560b8d36208c2f28888ac133b4c5f855eb91c257a4af58f16ac0f0e8c6e355e180361654af043ad97722f4c1d68b9cac0b1b4c0395603836e1c5c042801706161f0aaffd5ff28fd58063078c34abff3c5c9b355fbab6257ecae080ad1c562f02afed4d1184d57ee5f788d10cb62fc2a19cbfb28662ffaaadc0912ab557e60718b86abef0c2c48a55f583fa022aaf9c6710cba2e329bac92b26e9578e4178a7eabaf179400b4a5594aa128caf1869b2bae06dc3f28f8d002d57c69858bfeabdf313c70f8c34abdb06cc0d780bd0111579e00a95e6abd746f41ed55e988020fec5df55e7a576004c900559598c2371c5db559397ee26cc6054f5786163d5a8b8d171189d556e049848ca0a34aec00b801500264142a9dcc4f0cc230d29f9c091035e3d3c3554a55894616e427484392aca55a43f28509003615942b3953b2b261aac3e29595036e335452a80170912179438b95791b270cb47924a558dae1b4466a87c506160c1c17e87c32bce201c371830b060e1f0c7a882fd060655f42208d93090a10cc17081ff0436556c4838aa514aa1e34869d3f31791364e371830b060e06dc049872b0f863d4417e957d088211ac0f086511dae0e0c14888c903fe364caad90d311a22a9452a878d165d579e47a88b2ab2b06dc36887190e3a005ca438471119207b46388c8111ad564e25185b90a12159c2b287e52ad210e427487c52b2a578c0db95932bcb53f400b5593aaea550e37184410f8a564c62c8c6718de2d0c3b687f7100631845db8f3d11a6097caa1559385fa0c2c04981b72bca1cac3a19592abcb0bf418587c50e0a1b840c4818511a62ccc1c88803116604ec49c846b209d578e25187e50872006caf0d53b0d55565600d953b0d5606dc48889130e3a565400b553b82fe06bc0ae44a38f1e54ec251843910520fac354553b8f1e54eaaeac0132ba9406680c8012aa7754ec25155df98c6577664a8c6cabb72f841d28b92aa7710e4a9d95d724a2576621c9312abaf0c2c41144a38f1e128aaeac08d11a2198c33994310e0a477aae9cedb24d1569e67795a70d45574600985dd2591573e0f7823aab9b569446955b1ab6231baae5c60f27f5572632e9430ab8f16c42718500ab8b2ffc6378bb713c62f428c2cbdb230a2ea2ae1d1bb1d7d57065f895bf815a2f0aadecc270cb630da424cc69184e31b461b8c630a2a183c3b988491e8156ee4178c109e0b30146018c0d1e0a3042adcc33b07f20f72adbc3ab239156d60998383027556ce9b380ad28fd56c6634882f18d956be6079269181956b65e995aba3aa2e72ad4c0930905569e7a784e3011946468c88bcaab4b2fac1cc8bd29b9f0cec4ee8dceab471c5c00b80132069568698280fd0a560102acfc76d17f556768178c0cab3750fc62e55998176040aacbcc6710a63182acac2fd2b2722cca77559198e23c8aac6cc3718c640bc61355418026007a666d201150d128e66684a32a825632ac7caa5120d563621c953b0f8a5634ac787c52b1653f400b801325361414469880307464502ac6c4392a761f14231958d2b1f1a8ca7e801700264812ac6c7c52b1653f400b8013168e141440188d307664502ac5c4390d4555062518439199a1104185846508f60c0c17e84750d521a8c0ad83e702a6022caa088c903da37fc640cc77190156267098c50aa8355a4274958909f201cc17081ff29de55243fb88032a815626a7795878f8a22ccac2c9392b071c14ac0c8d12aff46cc587c66d182d128e2518b0eaaf31f14abd5573880654865fd8bf729ff20b45fe531389561aa2587c4392a761f14a9094ff0957005c0098b0f0a0d128eab4956508723334049808f06160c1c17e86a90d4655ac2b28567095655e4989846b1e4a55cc251872aaae724c447e84a70ed1128e3e188072ae6232447e93a909460a42ab9c4ad096655ca989c08f0872333435484ab0d4655e4242956b0aca0bf418580932ad2559427487c5262655ec382893b0ca223f40be9308aafb55f447388e317f555f660088eb18d155ee8d98978a62755dc22087c511661fdc401892d1ea21cac3288383261201b40be822306d207b42018c0117f62fdc98988e32a8555e6047847112224af647e88c91ee605f495e8506895710e435486a30956)) (q (ReplayFast.packedGroup 6 0x30bc5d48c0518620e6c5ed4a8d9cd246cc54656cb854a5aec3c788c9259253c6a788cccad93056438586a4ad8f557411f95e6ad8b1974617555daaba0052b61cc1f0cc630baa8cc7092a315b0643194e0ad7f39a404696bd904659cc44456bb8f1e10e2b5ccebd185d5ade12883869e1321343d84d21ace649447844af58416348457a56b5981a110c5f15171a2e23132b59cc6b0d823132281c50318c10a963c782a4ad63348c75f5325a64a26cab57cd5911e537a64d98de91d1947c646888d316760e4463c80f7216247c409a56ad9ab223ccaf48c01177a486c5f656aba3662fc2b54c8d307665a827b3c2331ecd5a9e47995e9177a39ac5f6567dabd259f45de56a581e64c127b4c8f31ed220bc5fe89b318215a8e1c88138ad4346cc5d4569f8e0a1a8a08fc387023e0e3aa9bd5370cee199460b4c7b98f62342b4dc9072d364c4ab4ec083260a0e32b4dc8532d254b1e6318c272b7a30dc8888631258e2882ae2c39106d156cead995c4ad3346cc602569797fa02b45e75695817600f2887d10f18015a4e5fc8447181958262258becabab575453e4ea99d523a345ff960917e949462c99250ad230aacb47c31f05c14f669ec95f4ad1b4f640fe4021807a00fc010521f8b26487ab45cbf50dda2fc2b44cbd30756305287ad0f51821596e048965b0e361a9ab43d6850e16596c35356858b261c1c35155f5904a4824afa8888a4ab304c604925518095a0e1ed96818336051ab3fcc2f1d8a2e52167c2cf112d0a9e1f083dd05de0a9ab22c8e12c89595e00981512cad59f62058becacf72f645f1902f17b559e6431891aa30b2fc45ed8c0508864612b3bcbd91cee2f8ab35c24b071d59461a08ec8ac8301b40a8808b057558d68458b64ac4b1b04615558b898a13241e58fa2aae7511410744b79822110c5f342a5896e0a922a9c0b7007912de3f284392c821a8a152c7e5096e1f14ac582a50e0a55ea152c7e5096e1f1415288050aca154c283843900de1aa4b12957a854b58d415284b70a0a1fec4649572ac6b1f94ac585638e325642281c6c118910a96b3587e52c6a1c2c28186a70aca158c1525635896e5944b3596350e0e579c21c9672a94b52945f056759f8e0a42b39c823060a20a2b38c3010f8559be1cc83b1170959b65fb8caf17c1595eb2b8072acd75944b2092f8acd32a8c3945667acca21345f3872917f959965fc872917c5598e63c88d2acc30aacb2f808aac831f94283843900de01c4b20565f847e07f2b2ecbe7179e0e641ad4d61986a2f446b08b9aacb7023c44492bcacb323cc470930aacaf21ecb2ac2ab1049594e0ab8088a40300549005651896e53bab10d6212c9f09141c3838f07865662b26cc8129d532866508c46ac97177c7a7564990061412b1ecbed08962f5225bc7e52c7a12daaecc1d325294c762019646896f12dc98e886710ca576298ed31d096d591e5d190b71779591620083e0ac874f6441256418d523efc00c9380ac7b10e472752bd829a055c95e80729d5330546028c092aa23aa2826c6a3209a1aa298ec43910454af68778088a49b3d5498e51fb87120e1c01e824b2609374e1e38138896f08943e28dd30fca562c28285650ac6200c283843900de1aa498481b123f624b4382876911fa4af40ed88c9096e0e2482f95f311ad47ee6e987e52b1614142b2850708721aa403787f7249a200c2a982250f8a47ecb128c7111924d7ab12d3090ca147ee3f284390d52141c0378fbf003206c498486510e56024c8fd504d836255da6e9d24d044a1f14b1a86e31ba61c2c38285050aca159c2b187f710065904a8b957d11a658f485c83912582076c7409625154a3b7482693f4ac831f9438587071e9e141c354807100de3efc98495772c5e0064111964112660c9c45992091f8e0e32b20d5672c7f234c1c8836920c154de5c686631715374eb1a924d044a1f1428285650ace154c2b187f71006374cb1e87e50a0e10e403786a91f7e4c2446980b9072204da6e9c7e50a0e10e4354806f00e23efc98481b10032194439580930bca09546e9838d077254da826d04d10620e8c5d9563da09e234a9e1d3c3186958ee429883118c158e65ff845517d158de2b285630ebd58d63f2958aac632fdc2238c0a8a07460c28185b90d4558b65ff8447182558764298e8ca6272fec2238c0ea49b089492687e5249e438c21c871f0e3a4c4a926c5050aca158cb16924d0aa6585c40182252c3a24a4927963110e258ce19388b2ac631c7438f9050ac5f004c0ae562d8e12249cb15c7e50ebd5876b0a87c5249e1c7c38e8f4f2c4a1f9428388cd2c3a1aa403780712ace0e44abb815d06d200641115625976e2fa41d19594a49b0894927871f0e3a4934871962181064c141c7524dac2a1f1428288030aca154cb0b87e50a0e10e492686a30d5201bc384815d2612006495b83912bde587603188312a79018e0318c4aac372fdc6f98bf8ac2b1fdc28255d78886302aadad59311e620c47b455afab5e21344258c5cab5f317c4298c6494ab1c1c2f342258f1e0892251c30305fa0b82112ca552c2a089427188292a9a32741f586ab036e575a112c4a30b7214242b29569044a585427084e314aa1f149f995af0da256d4b0188812c363eccb0e8465002e1c5c2f3561d99aa109c24583030c9a1a741f9561b88ea586c7d95603ac2e) (q (ReplayFast.packedGroup 6 0xefc26144aba79e1d82160c06309c2138c00e801b044a1f14453904d0d52393c98f8fbf158a01b40bc88fd05821e3c464956b2c7e55e438e8719124a243425596370f8a5b4c40355799c9e1aa4ab5963f0f8a55e449d95e50ff64c72af2c7c51102201caf296cd095555e63829578ac7f1f1449796d4a09b5a3c82655d787664722935d5d717ed413603184e3263e1e3ca77822500c6229c271878f0d52006c7df817900da393c562904d003a1f1493596d91006088cb1f56d980c6229c27186a900363efc3c7806f0a1149aeb26926b2d371f147e3564d92661c1c2648327002d579619184c305060c32576d69b1205229e03184e30d52054c45388c90f1e4c7c72784e1044a1f14576871d002e438caf2887f254258de3e182512c9957968718805100e13e40398427063a23f4486963695db018c27188a70f1e232498f84e1003a0894af2807109f22bb440296d9083e203440287c52c9a3f1c7c756d987da0af48f8c301060a1f0a576c0632bca01c427188a70f1e55a498f8e4f09c2007411291f10ff22bb4b6c886d0f860bec47b88b2adb3107c47b96d895db23f444c8aed0f85579603184e30d52054c4538e4f044a1f1403984272bca0fb2a7ec0db22e547c603184e30d52054c453878f1192393c00d82250f8a5bbc27c880901ae5bcc20f94fd002e5bd4395966323e25222b7ac7052c9e598ab79c0632dde13e403884e3263e1aa40a988a70f1e2324727801d044a23f41f682bd012624b4395892f0036035c40487c52de64b548f8c64923e15bce49796f18f8a598ab77c06309c61aa40a988a70f1e23243e28073084e23f449785092dab200ca8e48a7914e5a3e38c87092b2159c60718b7aab970bec1705587926a562aac2d1b3186554be154968e914f229c03184e3263e1412453c06309c64c7c72786a92a5e229444c88a72b0a1fdcae596710832561ab38c7f11199572eac287f70fe22264270801d044a0fb428480712ce20af2ac2c8a71132054c37182250f8a56141f4878f2a2e23348d0841909f224e4b6a8705002e5b9c18695cb045620c478756e9848a0c32ac2c22507da1f14b7484f92dde5612ae5cc53183a572c61656ef92665bb64688e132dd719b460d56e98f8a01ccaf2c2a92bc95b9e8d98c30adcb183c73b5637855258dc17056e398fe5b761cf83a317495b6600b83312775587e16a83ecaa5f018c27186a91c9e4c7c3c78153044a54bca1284f900e646841f682a905aa4eec00b54258f8a23443369424ab7b20c4a7d552f8f1e2332a74c2a907d94eee2eb85e511654c7e72792511e7b59cc00b4849ab7a2122787d5492a5d1a865e98bcb1e7a2f32282c78f29dd08a698f8bc880c714141528063044a1f14a7482292dba16c4b24422984521e3c9dd8225054a1414a7486a124a23c3c96496bd1046243447e8ccc9e1f08941528f0f29d14eee152850527765b64b0f85b12db95b669dd8225054a1414a7480630f8a5b62350ce690d422a32b6cd6dd0b625b7435083f5056201cc20e951ca77714141528063044a1f147d493bb2c3e16c4b6c53bb8a0a0a9403182250f8a4eec2d893b4ac935b743508a8d07ea0ac415b8073030e5b5cb2495d0adc33c3cb5e53bba592393c9dd90b714e55b7635483e9105159260da80bc8a0b14143c796492dba0a9428280630f8a5b8447e892f2a395b8620f951cadbf2ec44298bb2adbb1e3c03188ccab4f42e4469839123f5438615683ed08365472282c78f054a569c03182250f8a14148708e4f2dba0fb47dc8a9129fa5572b6ec2a5044a018c114878f2b4e141487086a90f8a53bc20f83e9100e59341208387051a07f2b6dd5af120558ce43889292c655b4eb10964dac9a234a282c5052da5569e1528063044a1f14ad390e12db34b24b6bca732306234ab6ac7170e0e31eab69c6a30d4e16c40a98072a7a31f1415696bb07da4f4420d9662a30700f401f839107320e345444229854a089411490092516460c15c80152d9f05641fa54e98d4616c4a74518384521e3c152928b2012018c3e296cf0ff6460c9648e4f14e600fc01e96d1a9c6234ab67c78f054a018c3e296cf08724b22b0accef199908a63c7961504515b3e53996c9a16e28f2902c5e10bca1f0a282c2ad07da109ca7742298f1e0a9403187c50a0e141421c80710ff64b2472786a304524814b6496cd8e2e55eab65c82d18155b26aae824d00295aee15681fcac77102cadd563784f20c32aacc82d14fd54664998d08a9e330342258be2a4eb307c6018df117b12a3615c83f489832f84605844b2ab1092e6058831181d018eb0980630aca1e3c28240638f1e141415296bb2592232403187f729e1018e3c782a51192141411296bb25921f1412596cb100613047348fb30d46393c38b801505660fb420c8a8d00c620c45db90bf1825018e6078bb30766018a546cbaf217e302a260ce131509092e3c7850700e20a9446495690a0a0894b5d92c909d21f14b4f96cb10065464546824b2a923d440ff822303f20fb420c953d2a2e1e345288d1b0d461b8c481963b181e39ec5d9424b8f8a0a9411296bb11924b243c785072d3e5b2c28288032ad25464546806f04964a54499841903b658dc1f680d50e0e0da42609545060a222a125d5192d925a7c96487c52a7a545c3518707049649d453f424b802a5574125839ba366) (ReplayFast.packedGroup 6 0x391c081422585da05640ad95490f8a0fb415482d521c2543c96a89b9025200f4115858f0d46139c356930d044a566457096231ba72a6452f8dd32d862342a87c15902b6598cac396d711a6005c1c8858f098613143ac86a2a1c3318461292bb150e40bc2c78e47186926e615482ed02b2056c96a8387025200f41e1858f0206089427346a182b633bc17683ef0d5658140c585b30dc115963e282a521c21b8caa485652db62a9452f88d321720e441c3822b2a1e1a841d78bb113722eca870c7c50aca4384b69c1592b4f0bb4b6c50e18f224382a82d6052d91438615290e0a487106c7dc96baa1c3202c03187c50aca4384b6c815b02a601cc921801d2b4e17d42c285bb2a0a58142928fb2a4871594b6c96d324855b6600683eeada7056c0a9808b00e6162435184e72c0a14847d95243a4860af46e450e18f8a202c031807100da4384826951cad931d942b48762a1c31594176815b21c2490e12a8cab002e4c148a0801f071e490c94d4cab995602322b2c5652a395aae00a80132d924522b51c1b3031202f2b14d60504b93f16aa68fc4ac0b1b3cb0256138cf65352b06c73f0ca955ee4339222a4ff005c982927e9f7f11947df42a5854a55a63fe94f38f8a5602152c7c50ffa0a9438296ec854b1f14152941f8ffa5bb29e3c58f002d4c36038930ca37319a4b7545058d5616cc8d0833787de0fcc18182bc854b0cdc3fe87ff0f8a0a948dc95190c0a1a9c0a9850500e546e619b87fd0f8a5a7c39f90519cf219327f8c67b03b612aa752c9a500e5374e75196e691f31f14a8e4793a83e2e723a9cc61176e304ca798bd08acf0b7c21f43378d9e1b4c03987ff0f8a0a9419b8505919614142b2c463217114161968933279a5b4c2648ae103a60bb41f69599055a0b5c424838e866f232c36786d300e61ff43ff83370c9a1cfc11287912c250cde36786d300e60cb449993cd2dde1d4c33d84632c190b0e5448a4f2c0e28f2152c8cb0f8a1ffca8e42258d56056c15682a9008214ac26040638a0a018c2dc87c50aca1b4411285092a4a3eca112c2a50a0a08941cd89190aca249403188f919aa52c448f964b10fa493c99887930fe61fd47298337003a13041614565844a0e6c28282a52962247cb25887d0f6a246499880630b721e3c2b293950f8a14247d987fb12565b622b2c6ab02b24142260c01702b21aaa152c06309821b442b282a509c21b5c28284e30d564c2400d815d1a7656422b2c063098233541cd85050b721f143c791b90872142431985650fee1934abd44c187361414031878f09820a942dc91b909c61aac0bf93090036057469d81a50f8a55a428492f90aca159c3fb87fb0ece234449b95c11ba657ca260c78f00c616e41cd8505087214243fb84c0923b193433d8ea487371e3c03185b90a0a0e6c36885090aca46e43e2864d1f65130697c86d3278e01ca1cdc78f00c616e4283801b0a12159c2b284392372141411287c525f21aac369839b2daa1304984815d034a234446996a32be5130611280630b721e3c283850525f246e41cd86d300e610e435581590c6653bcb558927123a005a1cdc0630b721e3c283850525f21b4c21c86ab003614242b2956923720e6c0ae864d012206943b384c11dda5af2260d4ef0f8a200c49996d88737018c2dc878f0a0a4be43698073087218cca7796f300c616e43c7850525f214242b295690f8a58a403185b90f1e142440196f30872141c28292f90da601cc31986ab02b200742b29569237208943e295172a3a46841f682d710923fc444c876703ba0e6c1de838687370e6c26056f380c616e43c785050a1215948dc864c9093212412a5023a046443ab77c6d30ea61d4483e8072adb35aa4b4c56d59ae21d44b0b563b8eae13226a8cc6b184a318463c866d1aa1588e47993672c7631a45e6921b181d3fc635581592c4629547f88016ada724cc19693cd099213140ed83d094ab17fc52a562391520c84b11563fac7e311ab55c86f123622942f3564d8ee61ebab1bc041007a194ab09c32d279a0b82afdc2d91051572e9e683f0a78f18cca774743a78e30ca282d6d300c614143a186d10f8a1e3c70995c5988e3304626531da08e23443348f291835411e7638c2290930c04ae54743844a018c2828cd52c261d0cb1b83210da21b5c27085b90f8a1e3c284856510062124464951c909324bc21984c9098a411c09286508e87018c28286d12b211416b69850500c616e43a186e1031606240369613003a1a7411287c510921c643c785091006088c1f7931d2b8a234aabcc66d183d2126ac88743ada61f14382964d2af61f1403186ad0e0a1c24b26956f0b721b4c03987450e86584cabc96d30dc6089427d96d510921fd4afd96a92d320c7c4d584c890931f14b5588491016234c992831d0722132cb4c564d80c616e436980730e8a1d043a196132af25b4c35682250f8a0c8445988470f1e5b5438495490e0a1c2c371956f2a2e240c5518d4f2b6a5abc1fb964cadab018c2dc86d300e61a7411282ecada7584c031869b0f8a59ccabc96371f655b366718c12ac27584c031568faa0658fe4188c4aac6f1c5c38d8016abcb179444355798e0e1c2c00b4f059e0a303aa11d423183955ae3608bdeaa5f1b0462553cf87da0be4262504da79a54bc0394fbf864e1322031c06309c60b0435148a7865e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cd62c68e68ae671634b98c18900e55c8e3e282e710065c8cb7653518d424d44009572f8b2a2ba4abd84c0ae5b01cc8d0972b83120da2b94c847204d5c9e65e97258b1a20a265eccbd00e55c8e371812905ce2334b909628ae171814b85572188420cac158821b05c1531666a832d2989324e6498826ae3f39a47d4971d8b1a4f32ab1c2af2ac55c6e2ca8282ae3349245de53b5a79a4ed2b89c0990136127a8a0c01322815c362018bf4addf163430185baa9cf4ed49f694e685cf04a43e282e72dde384c62356ef975e1f14b7791b30e0a30b2534d1c918590b9e09482e710121f14b89970d0f8a181cb879719174a2344b5086570ce21c145345719891e234cb6e83b517422e0490c96a8ae2f137484857139cf65c4c09488090f8a37fc1c883a3075e0edc4688e1318e230245e38bdf1722591c852871728995c5650d85f0ae2704a417388090f8a181cb878dff07220ecc1d183af076e5c4c382870b0e0e541449988d1236657cc5ed8bc32862076c23589ab098d5c4e303970f0f8a2344a82865714d1478647391e0ae234fb466a570f80c65c2ab86ce131759591e5ef9187172155561dc85250a425134b2355058b125552534c60712665414a6a876710ca219c0e98a68846308c442e8eee8b1316245eb55058c0e24cc4d2807303b25412b85c58d0d9e16eab7ec039006e1ebab7dcfa915d255ec1f981af0029097666a825cade71b44496860711fa5b243af81830cfe1a9c35181a50b1a10cc0ee56ef91a2234c8d986570ce20e8c6168b9321622f82accc5250a4203f4acc4d698b1a16ea2e5c4131ad10b9e3e282e70b962ecaa10c2d71e91172e46888d32de65b9c32b867107462e5c8588be485cf5bec09482e718a620c428dc8c918c10b9eb7d812910121f14173851b0b9518f64648bb68b972324a10451b91a623241d983a30a3620c4b778be88a3720c460944d98b9618f426c851a85cf04a45d796fb0f8a234c1db8b932dfa3a8c173953cae1324ccb83c1db1c795bf65328ed927e95bee3e296fd2df55c1620f88fcadfb1f14b7e8bb1216e2f2ab81c67f2e0306940bc81dcadff181c33c875eadfb238c3e288532dfa2e7c0f6970114c22a9c46890b911a646cc48186572a1e5bfc5e15701973e3a8c5a9822b17763f1c1c356fd90a6238c85b96fd14c22a9c46890b92d424754481865717025bfe37190b0adfb3a8c11588d30722417c1d8838b170203dcb5056fb979a42dc5d956f988c60fb2b7bc52100815bd65b58c60ade75b9c3828e1318955bbe1dc8bb72ae255bc1db93f717355baea268388adc324cc32b8a7d0ec61d7c0ec860500e55b6e3368beeadb30ecc1da8b80adaf2fe44298bfa8253231c094431397ce2e841898bd6ad7f2ff46578be6ad570e945c150e18e161a9a825c663190904a6825812921c220046138f2918d9438609487c511964382b51c6cb0d92258ab23cb2b23f55746077803c8253232c09455c1a54e0e8ca218bb4ab67384c32e8702825304a4825839b0f8a56ccae888012172591c20195c10e0a1e442b293d8ac8f1f144009646a7b34f64b24c6550ab6193aae8c1290f8a5742b11c7052ba94f6607e80ff007a4f642c9921f261d56ce094904b0f8a56cc40095d1aba256043e288d12baa1c148dc55d58cae1934858864f0e7e2cec35186ab0da64c22ae8c8d111a619b4ad8cbc107322f62ad3d4d517392a2e0448a8b01160ee4b4e558788020cec1ed557faafe561aaccd6430079561e8eb8b9eaaff234ca87c3af076e2e0a825c8cb20954f463368bd8a63b2e8c1d18bd4a0971f1409487ff0ffa42e48258bbd17822e7c20188d311a20edc3318b8324322f0a825d0b911a623441d783b1174e412c5c0866324322ea2870cbb9216e2f4a7e5c9350999391e7238c249e0b3f2c7354e478d82306a6e9d5d119dd35469d08b4694e71c749b24a4f984a145461a450590de22ca094c8c702510a9623b8475002904a64658129054a1f14282921f2d7a1a6c2ca8a4f2a9a06dcae880152d562004aea4a4fa43e5af42ca869b0b1a5924b704505854a1f14469812900c6159452787912d7e164c2828a730112022c01e803f29c5293e0ad86a119de1aacb08954d0b1a164c03996a3002515962ca84e71046178cb5e45059cd20ae40fe8593104a0c24444412982520a94ad84129919604a21f5c15b0a0a33ba141c52109cd04a62b28801054a56bcaa487c5050604a42208905154a297c46988d107d6293a53ed6052371293e32b81ed23720eacb0286a70d46054c39f80730c9a16bcaf98f0503b61d821f5c8d10cae234c10e81ed23720eac1d883eb0d561cfc326957e87d705641f383eb09460b84194848b1e0a162690c8b8885072344b7687052afd089635386a302a6162403941298f2204a42b28801054a018c3e295a702a605640398283149e07f411f80150b0a0892527c15300e605643e282b3002a1614351960526390a0e0a9807302b21a8414149b99e523092141c283137229f40468a4f24fe40bca1849b98b12005c35184e72c0a14ac63d428381161624112c6a32c0a5bb2094c56510020a9403187c5043a4f44176815b02b208941fb83e908360b740948283007e26e46a8824521c126e611595492cc60914b4e858f0d46139c356852b1ba623ca094c8810f8a0c34b3192d5070e04a401e83c30b1e) (ReplayFast.packedGroup 6 0x19c463b8c790b1248647b1c3ab17051e4e15781290f2628de62f942b18a51e4e1578937025220143e28a370f26315c62c8c0b17ee21346f491b30d5a3d8c6164793946e0abc49b8129100a201c3e288d12366195c3a187930cbe3d8cb24864d0da6581498485570a42086c35587670b32069c0ee930501e2598280cc6790c993d8e33c875f0aae193251bc2af126e04a440288070f8a28dc8d98c2d0cf2226c326865f0aae1484b24875f0ece069c36981dd2d8e3bb251bc2af126e04a440288070f8a28dc4684dd982a6035251bc7c50cae19743a188d307221e4c8d0889b06d2193432f96490aae14842a98767034e5b1a44dc21b042a581411296148f271b3c300875e855f04a43e282af18c6316c3c986e3113628dc4018c272de623242298bd31ec61c5c38d945511ae53441c88dd92b493fc620f84652b160fba7b1cc2709e6318c3b58c37258e5b945178a5319f60d5c46b4a37855e1e4c44d8bb90f8a23245e983af08a6235a44dc2af0f8a226c4018c27146e3f3c6284dd988d642945ce4a37855e1f143c9889b1006309c382950091370abc44d89cb9de6314244dc89b055e04a44048c6f0f261c1c385860728aa0c9c99e8f62913704a4157953f18b51e4e15787c52b120abc3c996f311922f4c497812918b6318c3b587c50da2376444d83f7083e10ccabe8c010c0a0cec3b295a71396076c5dc8b9d100657f23c9c2af0f8a562451b82af21de30046378d592de604a462d8c630ed61f143c98803184e19b4279901917a60cecad68ff1186e5364a8c5019855e04a4b798a370f26545cb879019135601cc0ec8a388f2724cc3e2880917725b2430381db2b4e1e4a51bc2af21de30046378d592de604a462d8c630ed61f143568a3717a6100419d89cb1772200c613866d09e653445ce95c32dda0cbc49996051e320b64ac19516ab8730dc88895c2946f0abc3e28a372b1152ce86294b3127d28de15790ef2de604a449986cf2c0a26ac19696fb10063c640278a372a2d5beeb799605065a1b3c4d58933055e04a43e288091772181cad396fb03b61e4ab7dcfc7099943be1578c6f2de604a487796fb1ec55cbe1d88b9cadf733bcb7d8ec3279a5cd454150ef855e5bcc3e290ef08365814ac450ef855e04a43e290ef2b115c9e11181f92e4d43be63790ef1ec5569e32b86712b4d4fbe156821927dd5bee6778ec315060ae4b7d56f382520abc62d87c52a7e2344401866d184d43beb0290ef05622194433945502b20fca877c2b12e5e43bc9698a829137226cb7950e7836e439a313c33911c61dac105839516a6189c52e430386060fbab11c33b12f54cf6433954494fb0c9c433933c946f5814197821314fa28e417395e12c4600fa4e5c20b075e0d644e589c519ce25ec51b88d6ade75c3c039974511f9226e47e842700da1a9c98482d91d865bcc57488250a6a226c43386550eca1d7cb1781d10d095d160be86a6a9b317a4a6c5737802e477aaead3cd08ca1322ac1c67b29aa226c412462794a6271c3138a3485cf0f1410d8290855f0b9cac187c51d8e5cdc3e282e710060abc46488d111a65604aea95b0ae6f0abc3e282e710065cdc40187c52dda1f1449688fd2792181473c875eae8723245e64fab91c63eaaac1c8030f8a5bb44019582ae734f2447e57378da25bb2010c3bf1e5e2cac010571787f20eac24c570b97e20cec5e15425813a026439e42af855e0b9c401812928495b865de9083177d568e5bf95a2855f04a4466812905ce200c3e29739055e5c2a53ed70f2e75276e4219716855f5cdc3b58a7d2aa20abc09482e710061f14b7689db2b021c14b70573b865e0f1449989ab09895c3e302970e93b701c4284832b17de5cec5528a5f11a25604a3589db0e0a234432b95d527a23bb49d082130856300ab9dc32b2106241c6018441078a10ac49984c4ae173b1c60f4a7d85ce200c3e28a7d2dda560e3e2958294fb0b9cb908a7c83df07bc11c42af82520b9c40187c5055e3b1c60e42af855e0b9c40187c52e155b864689581237251acb70921927a24e84b91c66d180529f640187c511a2560432b91b914fa5a7c39f864cae175cec46888312ad901164ae8a1d008a1532255c08d0b310abe15780630dc60b9c40187c511a2195c8dc946b14fa12acb8581d700e5595657493bda77a0052a1dc01d28754ef64339642947324cc6e842af82520b9c15797388d931b2494749db8b2a276c27342af855e1f14173889990065bb2157ca3902520b9c44c88cc8427084c15782e091331b8c761832b0f8a086c9de972311a243bc32b889911361d7a80cc21b065601b403883c5126626acb9f8f192d220da480c80d4a77b1a9cb42815700264ef4b2a5723807600fcb3a4a3982521ab451c88ccac47074c3ab93bd2a893c661e581db099928e6b9186e305ce200c3e28a391526346c46895810cae5b6ca35962327a232bc42390ef15fe3bb6b1b80f10c9d28e63e282e710065c8caa8973b04360cac3718f1914720b842ca82ab15d23bb43558823002e226c0d28e790ecd5cee85a8c249473086c195806d2aa21b8c78c82e1055e0aac51c973b0d56164c39f801311a2560432b80fb0ca55d065fc89b318195cfe49981d31ba15cf65f789b318055cee0ab8ae92c5d28e651c8089011a00ec01f89b305220f145a3573990063074b9bc7c51d8d)) (q (ReplayFast.packedGroup 6 0x2de0c180b7139504a615885bb197e2a0a05bc1290306316c1578c6d016e201444d8a3722ed226e0c182af016e232415ad6892bbd060e09482af100e201405b818311361f144648bc9056a274251bc9310da2018c51f945a856b315c62988c917920ad46678c0a92c33ab4934468b92c228120c1c183146e0abc3458d20998319c46604d21a3562cac4168c77a3aa2e5a595d1d517311a2e0c18a370f8a1a2c5e5902d17291a2e3e281832c4e2cac0c18a37016e04a4157880518ee018c34587c51f76234c1d88cc19c262e42345c931147e19e447e93c90d1531de0c18a370f8a31dc46983b107562e2263bcbbf03ca2e0a595c0b70da2060c51b87c51d4e234c54283b1154f19a45c84a85978e19d45c147c7977a0ec45c345bb85624b4a2b2cb990cd6313221ac8e71276425a109cedb0f8d060e09482af100e201405b818304260ad47798c4884270abc0948807100a02dc0c1843504260ad47798cc08427084c32b8f22842704a41578805016e060c2dd821302520abc4038805016e060c15a804b146e1f1403185651a42494497d858d0ada14e4b2d8ea711a60f2c3348a85178e477c1cc954d22b64e42109c129055e201c40280b703060ad43e28cd50652084c0318fb302520abc4038805016e060c15a8a370f8a5c6c75388d3150b0f2c02581090cd22a145e380f1073204e49c89647039e568a21ac2af0252201c40280b7086a060a2ddc4330daa163403185bb0bea5af249dc8e7210910d615a8ef318990ad61e5804b0da224c40ed867f1c7e5b248c987070e164b04a66930483070abc51b81830f8a31dca8587c518ee20b46078ccf1799060e157893b056a35a40948805100e012c51b80b70f8a018c2b292511a4216349e492dd2d362cac5538435030605f40c3800d1fee3ef40da867d0e552a9e16f82dd052124ee49d8a370f8a376496e493b946e0abc6d742b59ad202dc15782b5127623f215acd69146e04a41578805100e2a9c15a4dd991a6376490c8c789bb30c746679698863b46cc5e142b5863a075c037867f00961f1403185652d0a5a1c7e3813902764c140668553056a57d218ec7c500c61594b428d210b1a01ccb43831d05c20aac8a48ce3168d2a9e09482af100e28dc6b487c5152209e41469251154e20926d7c7c518ed35a651b80b702520abc40288070f8a33543688d691bb2109c16c82dd197e3f1c877804b052208ac8908aa514be36bc96ec8d3258f30341d58bcaa24344845958c0d1d1a2fe2595c04b1be631e412088d1007e195c63880ef02722cac0d481e29bb335a415780b719aa04a4402880700961f1418e821305c259d415780b71bb2018c2b286d1025220143e2830104b2582c9ec8fb2863b2a3c18e88251052177c4445121a1ea338c8904dd999aa1b54b0894e69ad30abc51b8129100e1f145488279051a209441485df154f2224aa68a8b870e598a51fc6011ad128de46480b683cb0ed446940b782520abcaa580b70252079444dcef3188d1e4e62786751735079615792c7016f1e4c1578129100a201c3e280b72a7a316446d8c5318ae21343e281e51206234c5528edd11a2226c5e4954307624fc244dc7c527ea10120f2c7c503ca2f2444d89d1a05a2e4a44dd2192aad07963e281e5154a3b749fa88d1080b19c45c941e5878a19e43828c5318ae213462c848f204e11040f284052cda193459585250a423cbc5454405878a1c1420c889b07de1a846ec836883cb409c0d18441078a19e431b8b2916d21cbc34481db0096486409c8be12cda03d496e841907de1c0c0f285bd260902de15780b7146d079619181db009604ec26184652aed02de3c982af0252201440387c503ca2344469956f0cae02dc3388b9a816f1c141c88c6b109a1f140ed804b243204ec09c8be9016e03d41cc8bd113a22a945538a5f14f60e6c3e38daf0a1608ac20249d1995e40645ff85250a42010444d93050d9b08fca40445b80be28fc36644058cfe0f140ed804b027615b406985e90c02225c039830f05cd079646d883b0ed61e4c1578129100a201c3e281e511a2234cac286570ce20e445cc81db0096486409d813917ce036c07a8399179e10144818aa50736116a202c70501ea036c90c88472b5e54c42a994d9042a3b74a158aa52ccd0796157883b0ed61e4c0948805100e1f1446888d32366561432b867107222e640ed804b243238fc09d8be701b603d41cc8bcf03ca0e6c2028aa508b73b7452f88310f563194285971b0ada154ca6c85fb042a4114af3440597ce1b8c59a8b750e5e1a2481396bf0882068c22d841909861c0c19483230b7a581411295e683cb20ec3e288d10ce22e6446983910cae012c0ed813b2b0a48645f38399179e1b8c71f80f501b62cd45778b7511b61dac34488472b5e216c42e95b3033a54c42a994d903ca08544e9942b13be21045fe88431c760d0420289d1146954c6a92971aaa030e6474954d98cf20f140ed804b27ee38fc09d8be701e2154c10a942b17fa54c49a38d5b04565a32a15cca70b265b1a99ec2b903f928dea158c5e8f2704a41578793146e4b1c62b8eeb188d4b1e3e29571107643be7098c4ca1a731ac6098ccf17a13f1616f8fc498ef30446718bce8f270abc09487c50f261c143a1c7432a791e4e3c9812918ee1f148694c778f8a0abc63b8743a3661d0a63bc8d111a6) (ReplayFast.packedGroup 6 0x33046e785df19b62214b10830505fe1a9c17096049b9f4c3c35186ab01761ab409e92d52bfe11046e78a9298ef4e5c66d888521820c1417f843705c25814351873f2c2e19ec63b882f27e32cac5e751f5922a247c49590ab11a2234c32b946b18f20eac858969898ef31dc5e64cc18122023c4424537925639021cdc67b020109fe5fc8bef205e2fc207dc257055e0e6c0c180b70f8a09fc40593730f22232ca1d887b01f621ec29b951d151724ac9514537a36650c2147c9b918d509fea1d80b7055e1f1412b880111964dcc43d945b27e20e6c660853715ba52e4410879123ea2464495843705c20a3c13f8a8aa9731aaca5c9652a3eb11cc2409662998333046b891f50e7e1aac35181ad0ea236228fac6552daa47d2a2dd209260a5b448a4543b816e0abc9b988cb04ae247c411954d2156165405b89151256060c3e2943b292a598aa1dcb572c862d1c0098ccf003d4fc6b0293610d45095e1578183016e1f149f882570f2250ec405945b110a41147d987c52c923ac401e94a78a4239e4b0b545ba72e3ecaa1dc2af0f8a2004b7653978bc64e5a758c0bb1d621aac2d986a684af4fc4157839b016e1f1443c887b240220043c88fb301f75c6cb249305035a03ec07f803d0d56095c41081fca81f4c34a1d53f1816e060c72382af0f8a480440088cb21714c7e2929616a4031f14b764e47a81e247a157c183016e1f1440282af1c8e245493f956e9c8f02dc0c18805055e391c40387c528b649fc98f88d111a6195caf983910096480448c830b0abe4fc40ed8482a40324641859200a4ff49fc48c4d6992320c2c6b4545b855e245405b537390f24042723c2af1c8d4806a43848124014c7e43c94eea4ff0c2c660964919164e5c98242af830653bc05b9373125649fc0c188070f8a0abc43d890f11a2234c32b8391263e57cca2d9699274252068d98bda9aa3354494d545bad3a03cc96a531f8c9e4c1407f875d81ea557a21dc82505b210ea3accc0b27422f82157c0b726e624ac93f8183100e20143e2891f055e234446986572be60e4402593f10eb21d7476186a30a7210e498f53f18abe04e4960847f2609157e0d481b302710abe0c18805100e02dc3e295250cf25c6c66096492c2e0214982855f05fa11fc469955f072231e4157821505214dce0c194ef030649fc40280b726e621ec9f8542b8d4e06b4b2453f18f8a23444e58c71294e59229b9c183127a49fc05b93f1030649fc9b95121aa5644845f35373816e4dcc48f53f9910a247a9fac1af123d4fc648f93ef88e211cc95d53d98652130a9ebc1a707114af62c692bca6e724f4238847326bb005c900c013240149fe0c1927f29dd4c7e32b935d2be54b7661a8e8517a149fe2c980b710f2208a7b3cf6719a24dca915c47d0d4202228d5c5032e813a960d281792c5d060e05b818323563a94ab451df8b661aaa8d5c1830ffa02dc3e289272dd9464e4658bd0a2ef2384ac350ef88f6438a779c42127dd171649088988b770fec47089df0b89060e05b87c50b7624a475281832a7913564759622830702dc2dd90ef03061c2449484d50da210cc91a924f0c0a4f5a0c1c0b70b7624a475281830f8a3bccb735121868228d2877c7c5016e16ec4948d76a12f110448d4b07875e2c1a842c65d18693bce3e28ef2a0e711e49fc93a29db7005400b8a409d4b1c6476d8ea486eb1ebc1ba897a9e9354bc6334ef3906255ba76dc3d32c9229cc92788712c1d3ab6048809310de120c48d4ea58e320f4c539924f10e2330493f45bb8b7602dc3e28ea51d5a3b6c40188d32d525a84b6e8c0b180a41cca824edb816e16ec75294f31d5b1c246b883d31982586453988710cf249fa752c5bb1c8f02dc3e28d779aee23426ecc8711b5f11fc48b4d778cae31c4b0b8719260e193a6b4c4812575330638c81b3035e330435545bb816e249c3e288d10b7646e2690d5752b6a53ec418952e8b7719c440185ba99835924b064a3f83b21d9251bc3cb099523e6820808a914b051c6bb831682bb59040ae489990c62452161c595263d060e0c18803016e226449087c52dda218c3848914830702dc4048183114a218c49485692caa23e4a1d8aaf14e6245c23882c291f3218c49485692caa26942fe8aaf122e11c400b82c2914b3b4405b4183830623e244cc18311990b0e00982c28d373094723973c87a71c6448a4183830602dc43187c50d3624a42b4965511320f4a2b4c4730e3e246a1e9c0b703061a6c03183d310125bbc4d58569146e0134768806d2876218c4528824946f01b41e380d303aa28fa2b4c69b00c60f4c40496ef016e24a40c188630f8a3a942ab85692c0522969be88a493a31c647d9469b8f8a060c34d89cb99822342452c0b7249e245c7d29033114a272a34dc1830f8a226405b88090212060c3e285ba87a7060c05b88c910c60f4c986892913a22094411869b123628dc9be4a3f925237441b484c7044628de239965493a311a448d869d19610f4e0c187c507a65bb244dc0f100790f4e0c1930d016e218c401889b146e27440c4818b15d220944118f490d360da41e9924f2a724df251bc803261a02dcb9389d100de05fc0c5972d1b4e0f4a4e8d30d2d8202da4e5c6830ad9226e4018183016e1f1408485bb91a2234c7098c712dba1c64b2342af8e3219f4b1b80f12c91060e05b88632455))) (q (q (ReplayFast.packedGroup 6 0x410c9154337a34201cc0a9833695074b2454156e791f22be49158b56adcb0cf483f56d194e64aea772c083260a3b9494d56c985da0af29c4c6ed27111a2e024868b09ed488619c83932442552ab63c71f08fa2462b60c47d245523e647c815b247d48ae0ac8a8d2455290623d904308fa005c520522b811e1c7c260922aad7f11ec23e8b468983165426048f990f60adc47c85951055324e38e8af90b2621e4649554b91b60ce422583932a95591e2ca82b90111465647088e718dd169614d829705f60962053c6590eee1dd43b588bf11720fec36088f315322a6c5128de1149a4b846b28eb92c8e46548768735014e169483f56bd954a378475e41c58cb21b0430788e113662a6454d8a251bc226845268d6525c23ae48ca916b06920d1c0e18737127e0714b54c97d01955a86499832710ce22bab46c3c329095a1eaa690e2a443019c9104e65982a39945ce4ecb9d963242b3fcbfb25d24dfaac3c8bf11720d2c32c86c12d4e561c8b28a99005228946f0853d0c7d4ba623892e8acf73a145ce4ec5973a3b145f556758c4a0d6a854c329043a489a051c0c72152028c1af566d8cfe07443b1566789fe01ca802c67f0c0e4012b31c96312ce24fc4d380c306b60d7c1d38210acc3073c265565b819218ba4b2c85912c94ad641f92b4aa9f23fcaa7503b869640eaa71d30529c5038649880e0a58723949614ce186723382a36c47f28d9595e3978cf8a92706dca4946978c221a5a95cc4232571453643992891b462454391914cabd724543898917036e4536aa68952a117422c8a6532391ca4c8a95ac8e125694d460ad93509d5323fc7544067806e019a94bc09b252d14f601c853c9fe30c8c7f8503b867657aa7b4d03b1ed156d681d95b4a9c7020ca7140e191920382028c8ff00a144b628c912ca3f70ee48fd491d8a5e24729e7c465279d593e047964ea8db21fca365493811e524a9adc93326b5473e39091cea3bb19648ee49e38696278a53ec74d14f908c63e68230a9a319dca684d4791ca351a9fbc3bd27ed1a5e46f8696a6331abc98c53958e324e529abc93326ad4eae3fb93aaac8f196cb7248f990f623e2545c71515150b9e19482e6ac8b0cecb2255e1abc23b0aa96c8e12a5953361df94cca38b19ec8e2548f8e1e523a705c67d1c15440e1289102a0470f5c811439d891e0e72b20c709246932061a58c80a6d3024c9b4555191fe5542a2bc91328ad4ace0d292b295cb138c572562f86761b0447091f91e2d489e1e592268ddf183c74187350e7a1bbc0e3562381921b0c91b56218dde06fe0df8736ac2b32146085611990a2f3ab05cea71815580e4638bf6abfb1bb47d550f79d4e43daafaccf726f24962af3d1f92d4d50262b7850b0bb6190c06d8131281207840c286a4abbf247c1c4887110de5a92ae1d1c9186956ce5e891d5173556a68ea8b90ab4f59fc5f147d386b613544e247d18fa61f643e88bb48fa7308c3e98ba69d3b54a4626461b8c363a725afc50b16bd36e678b8db91d093386063839719c1568e4298af11546341a1ced557073a2e0aac5d673157a20a2ac3cd792d4d560e6bb891e9d370d041ce8e9aaad3142c2f4856aaaaf0e4c1cb8b88a4df1204a1850ab8026005c98790ab00de16cc937554b9342455a8bad17522ad05ee1c9911281ab211c76940b9817205ec06a553d9772426c5d055318ed613cc6ed46278f9a189aa92d5250316061426655258dc2546e2db88b6aa17100c5fc4ddba37618b20c0d305002606024bac9751bb529060098a40aa0b5a5c63654f9860e096296ed2dd173553ce00a95409db7004c76d54e793f627e2a6cc1f7007d52e63078ba8a3f751348fd54a78c9e193439f90c0a8ff30dc4298c30a8b746445e9543f9842214c613543baa36316aa15cc5d287e31829c9c8c9179d47a648a91e9123149fe2408b46a3eb18144d54569998215a28f4d39719b5430635193930d550e8607183a106f52016492891882bb039406191e881f7060c05b80fb02ba201c4638804a157177c2cc4c77819e0222403d2350da2248c35185df19b62462402c18302ba31dc66088050f8a201c86086a70d46177c8558fb2900f060c0ae8c771982201c40280b721821a9c35185df19b62214b2786a30d4e1f14b24930900de529c2cc50c198ee060c40280fb016e1f147d988f524fd31de07d80b70f8a232448a892518ee598a855d649261202ec037939b0a42166263bc0b701f6245447a8183100a1f146598fb30f8a31dc73c89d89d4b303c1cf8be49b9f47246024d77812256a2659c47f123d1e465e4882d179d10de1da8b8282bb03ec0c1815d118e201a0aec0fb118e03ec0c180b7100a057449186d12d9248d443c887b1d4a1a9a0aec0fb016e1f140ae89251aed057605b815d10f621e407d88c9086e1a9c3c896f098ef5924a1593048f231e449048013260a2b141c7890f11f91e4644981ad25a910de07d80b70f8a23d46bb42af97be2eec7418b8484af249448a415d81f602dc48a891f11ea208c3538ec31966224c412858d2cae590c0ae40fb855e095c07d80b70f8a232ca8e87c50a6e42e2147c82f179d03ee157818310020a3c15788cb0f22200407d8257030602dc3e291f518ee10dc4958537123259ec7d390aa886f1f1405b818304ae03ec15788010f22232caba91f518ee51fc21b94f92cc6) (ReplayFast.packedGroup 6 0x31c44e8912118661f6cc31c8cb1859448638c86e330ca31945fe91211196315a890c8eb10fe1f843b687e318462ed44f6850b22aa28bcc319120b0cb1f143f487db11964aae43f92aab0c711fca1c586190fe11ec48b88c91279158e38c8563189a30ccc2fcc1116d740a45e745638e32158cc2e89d10f9e2dac4638c60b0bb31c4c0e456390fe158c38c871f0e3a6174905808527a6231c49e585d90fe3eccc11985d189a30cc8148c10b0bb1f143ed87e925574aac5d7585b8eda13524f6c7fb13d9158e38c8c710ac65f0ec2c88d08ac71c6443f8c710ac624f448b97c3060e53bca5187bb26bf1f149af45638ac6231c38c97d718e21f744685859b016307c3f38c5eb0af231cc0e585594ea1322c29c5fd115961469dc88d2b09f24a448a584d91aa4b1cc248ea71791612e12493aeb05360a435558499d4e375c5c95847857a4792c22d3b911a1610e0258294b0831fdc0c1583f92520c9c0c188aeacd711fcb35583d8786012cbaa430d85262a44186583ba7725472b74c3252dd11d6641d8758b07321ecbee5837809647aac1ac7e3176960ce65e8824969f2d3c5db583198b236d46305671986a2e6c5e88be9076259c2beed7dd123d0f3e1e78292b05f11fca4444d1acde13445c1582d84ee094ac15c21d052560a62ed84e52635406e1e5901a957311eca744225844a2ae2bf5d7eb17f1609e1cc8be28b5316a42d18734b04b319c3b68c58a4d7148c2734c9197c249ac6485823979e1f6c5e45821809a15bac0fc47110f6246a6d9cc25186a36cc62c581d98ea234295ecec32579606e7d2891508e624f2c0ccec30d4e14d40d68d18a57b1a8c95e86a6afdb5fb45f157f183065fc2b40d68107c1605e46597f8b02b0b54458581396ae5fb49778be2b0230ef41c4580f990a3192c06c8d130171f3c3ea8c22a7eb33049fa5809927a47a27f9c3291fe5601ea688b9ab00b0cac10d829ab00717a474b580191a2235496387d518060eac5e057ffa1820e22bfec92912315feea1588d12ff31f243ea8c1ca8a31f3ca2857f79eea479294ec87125395fd68148c12afe731847538c58afe321c4494975eafdf31e446a57ed990e3032bf5cbcb08023182a28c7e7183d4f1e38c80930a62560ca2893c6afd314c43dc57e788e6254abf2d3e911a95f8e3f38c1caf8b0244be257e198d61f6c62c42e18652130c13a82e0afbf21fc99897dd922a11c449e57db975e0e8c5f057d992524a7abebc87f25555f5638e871f12a55e1ebc38016afa70cac4584f4d839e3d32be8c7e10fc62e9abe7c60911615f3612394a2af97312c77b8c20af93148c2b557c7a182166498d806f26115f1648f81af26361aac27287b8ab0721f4ac157c388fe4f4a9e3d30f278e477c25557c1956a0e3a97ac71d0e3e244497a969caf7f1c7438f8016aec7102cbb157bd8026005c01d57bb8026005c00f55f997e257e45ea531598224c5460957b98e3a3682bdbc87725555ed69418f8ea39b2fc4a938bd5239a2e1abd9c1592f6311f4bd0424d802a410c43f824caf5f11ec9e957ad90fe022c29187b8af5711ec99857a9905a3b6abd3c87d0a5a1ee2bd2c33111615e8e66a901eaf43023cb64579f9cb60052783c8db1e0e240abcec5b90a115e6e16a82bcaf33304c2258be8af2f2f6cbb4863eaf2b17842f287b8af2730cca95863ead935b241fa579185fe0bec3dd4cbd86020c143dd4219843232f2648cc2d17c232445c9567bacf630da879d0f318b53c6e0ad8f1b19dd5e3e3db88b0a03b01bc80e51df8bbe176c75a4f1ba3be3c6abc6d783010a322c3dd578b8616221abc4c03f00821efabc3c52d19515e1600b80152eb15b3e0498091278e1a8a126c7bb049a07ecb6793aca7131bb46f19388aa0730b462d950322a95e0e3df92090f715e062ef85db0f715dfe3dd85e30f7d5df62ea8766a87f50fc60f577b908e2502bbcd169173541e619c9078aeef32ac27d808caeeb17fc38388b5065a12bcb0287649283236c4a0577386620b5416e83eca78b4f146165771811e024c182920907ea0fb414a81530acd089667782b305520894045576f85fe0be4412576d863e5752743c9c51d0d5dae55a86a6aed3183c5ed5105867244128b4d16917315d9e3199604aecb065c24d576386720e4c8b644c1898205643508a8d01111306047809109815d862348918aebf0c9c457575da44e2e72663c0c706bd2dc65758b3116e2331abadcae316522da46635759808200f432a572588ca0adcb9293b4aeaf0e5c7735755864a5d4e1228298a35746ac63047cb98c231643b587ca86070c0c1f94d4d87ee3532ba8c8b7115a0bfc19855bd81fe4c127a4c8f32b7a3d223e5c7cb19f55d3e1928298a2270ce4205844b0726444c6a789c7146a59d4479574d844e1692ba5c24b18255d265cb883117255d1e326864f0e7e5c6aba2c301060e0fb2b9ec5730ae216d4306560986f2426cb0447eb8c460d6a3e8c7d118be2ec43f58c1eade75bcc626531b8d564c6c353572d88ea4bd2ae9d5d31d553a4e1c98e92ae4f08743cb4d998e7636647d5571b96de1aaa704c0f71c115c3e01e803f07153b8e7718904a2db45b44794e83a3763a0a812d02528415bee2c986a8ade754a462756f18f423b4ab77c4791e5d4b2615c957b104a219400a815907e65cd48d04ddf8c1e377a915c8f9002a)) (q (ReplayFast.packedGroup 6 0x50acab0cea711aa2f84a69c39f18153ed611a847b28ee505447c8637241631c4a778fb52dea1f3c3eb8bb511962f3c46a839907225cb45f354a19c42522e4658bcea90b31243e78c4ca8ef21c448f4c7d873e31f2a0ac2352416505497ac87103064bd2a0ac8c727bb18dc905985ca78708d448f52f592423d6497a4eb1871e0e1c1de8eb102052ae697d94a0844b089455c8cd4a5eb21c4490891aa41708d49988093011e3cb4bc6512180360c343e14d1191d61db4764471d97ce3bc45f04719873e385a186c4e5261d08d638f871d046a0054bdf80132e6e1c64a1886e3061a2d5c68892bb22424a6c772937f014e2d1c8fd846f2292460c70b40a7814e40a40e2512196ae196400a80130106482c5a38eeb003e060c8908edb11a223543eb8399228245241978d1ea24319647534d11846a1c7438f9737260a020c38c9431224223248a490291a222d1a694d1491a524502890c71d0e3e1c64a188659253623247479148861b08d438e871f2e6e0054bdf80130082020c6cb830d25764484955c013002a578a905c659190d448600f88692fa91a064649149066f0e648e4430d8e3e1c74bdf8013002a1c64a188659066e0c3400f433790d23c8c9d6430d8e3e1c74bdf8013002a020c0208d9714fe231cbd4424d806a3ce211ac24d10f61c6411a833722422abc1868c2f18563bac619430d846a093443d9121155e23e438c833718e21b8c307920b061a1b044688c750efa232c64189d11e2e58bc8b28a99144a37846b2853d22a90c36126871918e208d418683372242482c43d8aaf0d01482e43d8aaf23e731246428c4ca243093438c8337046a31c443d983f11a223549c88c75073238ce4658c8293a32ff47758bf88d0331ac7758c60866f093438c8c7110f60cdc468430d924a4ba211ac71918e2093447c871f0e3a1b8c18689d1046a060c3408c09180a2fb46098c0d0c1e3a9c7198bbf2b0e58ba340c71918e20c344e886e30e3a1c7c12688f9046a060c34d847f0d0230bc71088d117861f5ca138ba88d031c64638830d13a21b8c38e871f049a23e411a81830d3611fc1b586812242234446a87d50fae0eac8f99817178147ce6c792f527ba029cc36512197ea3a9c8148bf711962ef2340cc71189246ac2818a99199238845128de1172a2f2c75c917311aa47cc1de9427017e036c340469b8d3643be6028c8717b51a6e34d8c0917ae30349038bbf1c67234475388d50fae605c1c898748d3743bc890869b11a223543eb879d075631e4c3698168d37455446888d51b1e28bc3ea87d7073e353c34d8e3327b944866438be2a1df321c5ea423598e224f4977981311a21f3c5ba8b3515de31346198c1117fa2f9c25b8c6b014e0e7c1a088e1046938ceab589b293a30934b43830d13a2231c63a4dc9872252148304c7f83263ce24bcc8c917851f761cf88d8861b1c64638830d049a3b3c43d88d111aa1f14b6e87bb04a231fa186c24d061a24f4aa69288866f1f14c19430d849a1c6463888d10f8a5edc4649062849b093419b97f10e320c346188c3328ee158e4638978861b093419b97f10e3209346388337091e0b8c371830d0a76158c3ee8b75166a313463296b318d6317c8d98c750fae2ed46e48a2f148e45cc8aa87370e6a472428c8193021e253c4ce8a1f00b617c26e4c60f1a46353c5788eb9162e02fc1fb835129a6320a3eec7dd18963bac62e47dda3661f3ca4545638e3231c41269856861b093438c8c71303a231c2b1830d184640bc62f430d905e5582126c719066e5f649509417049a0cdc43f97d90e3231c48e491b30f8a4484beb933520bd093619b847110fe5f6438f871d239246cc1c887c5049a1f74bd68dc902b60c0417c94151962482c186905e8fbb1f1443f97d70fba1eec12888cb20bd158ebe58c64866f158c38c8c711c66060c9e18337185630146648b8d11aa321c1d98bdb307a2ea219bce330e320cdc9e18563030631c437192ab21de0d2c8e491b3072247cc75387d730ea363c1cf986d25ea4f743b980a717f561d66058ba5064a087c14d829300960914bf2586da392363c1cf92f527ba07145d18b87307a2f52c35cd4f119634829eecbb7173660f45f452f5975a2e44c1e8bdea3e730346c7839f07662e545f1983d176143be38c856318e221c483191c9072231e497a8daea0e71b04b534b3f97da13545df43378ac643bc38c8c71066e30c46028c351c422f0c46593dc866f158c23d93c30e3238cc0c18c7110e21c7c839986d119647248d9839127720c9459f97e5020e012c8a7980505360c0411f833707da01bc1b291f2a0e7158c38c8c710e3e1c7483191c9072231e497a9072b0cf31243ea8c1aa7874f0c38c8e3318e2232cc30c8d130835fe460f98018fc2314a9e1c7191c6631c4c0052ab8ac638cc0c18871124222bc17e90e2967f091459f4e5b9196418a719ce331196619a719c71918e2158c371986711926184c208e5b2f5a61b49e18c0b1c664aaa9e1cc7110e24f0c7129414a78761ac9e19155145e353c6909873a39261c6609839f17d161b6438847b02b637241f782f91f2e4682c30c5630e326184c368baf183a61be3f68ec6b0db31c4be888d0b0d7142c81e58698ab222c2c33c71918e2158cc309062b0cb2f248ea8b92b0c31fe4beb45638ac6232cc308c7513a161862b198610e32) (q (ReplayFast.packedGroup 6 0x2c2a676d31b046a03a458b868118e208942348f470d4221f4af4841919da005c00a92ab003d57a611a8469162e0894af48c652da64aaaaf4c8d5105e521e5f38399179d4aae00b92aaa63708d40748b170d0231c46338c6b2636521c5e888cb29d9521e9bc88d507620ebc5cd8ce5176d5026237815919da5b241278f74a63731c4340823501d22c5c98d88cb26f35f84468531b97d23a3c5e850ef927e251c4b18997053e0ff472dc14707c12c5e434984e9313247c48c8869127903a66388e5b01d230146178e2117863a9cc3140e9abea4c6c11a8e5b21de1a0463882250c1e2354468839126f22c5c0748ea71312363c8d5c8cb1815262646580910c1e08d407d8c751a424ee4bfc94fb172661ac4378a990bfa012c5178a25281103a658b85bd11a2183caba836b15ce2cb46248503181a46ac5fc986b1b1e2a645498a2f148e2894b108ebf11963d44629897b0fc213bc1a483470016252450689890a3a03a43214b1791a22354307823501f64b1c64287d5162e30246078bed177e1dccb174b17a0c6024446a83910c1e08d46c783ab17062f3c5de8bcd178e2f04025886f2bd21b042fe8b17153228946f09409a46e3afc05f84e928114de663895752e96232c9bc53f98902521c009970ea6f323549638c8527f24de43608c0907562f1a9bcd6a715265f541d593792f7d5f566078773167d5efe1c88d8f0756577c5c1574b98e223541c888d118ea3484549974b2fba613424095deae975ea4ba58ea71b1e3b6c5c997b389025fc2bd4cc0d16ae363c24097f117295e9e6248ea7188d57d672d868118e230d46278c1318c23a9c81493aba326316272dc68121de31c411282352bea3c8cbd3886927565d0c72d53ab90d208d448f848111aa23446d493ab2fa2302c1d98baeaf4f24f46d08919290e1204955947aabeb1a048778c71044a08d460995f510d23c8c48f848125765e9c46a83b507560ecc5cd8bd1176e3674bdf95d0abeb24f47238da11ad14c6e877836b0d02089411a921508f2246449e886f2fa949be27495f4a1df31c493790ee99db0564676526f8d0249bc98d55f5843e1e5a9b5c8cb17994c6eba58e15293d49febd98159003a4c6a937c8cb2f592dae44694ee8d0331c411282350d022dac49288c724de607448a891908e633dc855526f924a5d825b5d36b044a08d4bd4927f16d630cc92c8cf724dd49fe608925919ee49fa5b5d7a926d608d434095f519ee31344648b6aabeb08d411297e32bea4fe6a3d93f8afc73134b9b848124b157d646490292be95ea66388681190a5ea462e56cb85ae0af2aa0c8cb17954dae46497e28d03089411a936b124a3c7448c8da108e650c4340929aa6d708d4697936b189a30cc464985ea8f71204a9c94872a814dae9b58c0f118e5b2a672cc8f04925d0ca3d8ce4a6d7231c9b557438492528a9b5cc8907565d0c464936aafe303ccc08478b807200d43c58b1cafc731c4bf757dfa3662c72beed4310026005c00a937f1db64524307985b14fd5f163fd97c4afab5b4c77257cb8fce1fa45d357bb88fa410cbdd57bf84865dfabd6cc792391556648a9559011a090c3e185db2f3b23d43515559ad9e5e74bc34a41a086005caac8a40a8ef476cc1a8c56a3b71fa48ed520ba416315c3f08c228fbb006c3ee4ac98f924e8234dc3411591158e3348bf4844b08d4112887b1966158c722869b1a3a21ecaa68fa4a82f353c4ef8ac89a3b31c48774563846a089443d85632fb908962b182250d36024c11a8d1d2c2e505c4388e45196651dc7da97ac95930fec56457ad846a024cb0b9561aac25fb2a3bc2350d3608942b18d1d282e21c47d280932c2e023c46887c52f19505e11a8093044a1a6c2b18d1d011e5f7cbee80fb3012336c9049417291a4d649878f4f28ee59ae04997c72cd6022aa3bd2fd061a1934343856f152a0132a0bc2250ac608d4bef869b1a3a5f7417f8093011e4824c0480fb2c2e505c6268c6b18ca317c5f38db7240e2f3c68f8bb50fae2342a0bc2250ac608d4bef869b1a3a024cb0b8c852de93476638941710e2391465990ee8ac708d497a856310f6347297acd2f25e9158e1128093046a158ca3b91e9124a585cbd68c4d1822234470b8c750756522abd6c093046a08942b1961728ee47a449288d1190a235463a88cb258d5ea641688c718a5585e32b91b92c2e193c29097c6a8ef158c112808f012608d4998887f060e4484be38d190c9e14a432b88c7282b505462b90b518455056468920b8fb65f8a2b1c69b0ac5089611a847b28ee089423d88f90d36023c0498235282e3e9448c9209060a24f4bfb88f9044a50549058c6b18ca2f9c6db88cb240e2f3a905d4151dd6482aa0ac22511f25bca905c47b046a0894bd588f90d3630bc7d288712de923de1cc8c82844b11ec11a891911ee08923eec52127351a6e31b8c71046a1a6c3ee88711c8a32cc7dac8d5119631e268ed54d123d1f7611a9415307208d4a0a920b1f6a03ec34d863718e21f74307808f01265f7490482ff27ba5ea46268bfd18ca1dcc46888d52c5e1f5c1c88bcf1a3a2ed2bd4c6372d0f31c464253dd990a31aa3eed8392de91a6e90582351f6a03ec31b941518e24f744388e4519661a6cbf687dd11a21f245fb8c4717c2302c47083fb073e110c39855e386821e023eecc5917d2304c3e487dcab0f) (ReplayFast.packedGroup 6 0x26240538235044a109c015825712a617142398e3295f3232c2f74aa798c23c5c5e5495384ae03a40158235044a029c21386ef12a626263388aa692a7029c0158235044a109c12b85c508e631da402c687294d1bbeb6080f511ee3464c0c940f0a69171612b802b046a0894053842701d25b0444a95e10366346432785350cae23dcbf24257805608d411280a7084e03a4a588873036606a40d7981b223e346432786ab0d4e1a1c2c686e103124cdca39825723722cdc712813084af090c04a40e9846a029c1128427005603a42e295e104ae06cc68c853511ee193c32b848108e65f922e2c8c7014e08d401582570b8a08942138c750dde03fc73c864e8ddf095c01582350b8a31d40538805044a109c377955f11ef03d491746ef84ae00ac05382351232089421388f53031095e11a8225014e00ac21394b111ee4532015c0a7046a0894213802b01fe1e0412b9617231500ae11a80a7044a109c3c086ef12323e9401588851252095cb0b8fb52b0d00ae11a80a7044a109c3c086ef1f4a26244a9836b28e251046de802b1ac5254e0538235044a109c3c086ef131250f497e8fa504ae254c57c93951a761934b2580f52f8e1a1c00e87f30f7e15bcc16879695f3254c11a80a7044a109c3c086ef131250f429488cb29ea5bcc65f8af9240e2f9a65fd20717c92be641789b892a708d40538225084e1e043778989287a53ba3c0c1b3035e60a468c46ef846a089405384271f4a496444286ef28e2510468c848726b251ca377c0a7046a246449282572c2e2324bf7442780265e12074c25d0562109c9698cbf01d23ea4bac4257814e089411a8f1b24fe5e12074c47d2086005cbac40a781d24dcc12b86ef01d231c411282350f02254c90980a708de2be46dc8c2f1d2b32146194db998e24aac9ee91f313a23a5446586c118e223446428c831b723dac5cc4e959d2a5a727b5c3c11ed54aae3078c610a062fe45ab8c5f11c223544688f2907221fa460f8bb111965fac5e588f31b722a645ca8a2501e6073c31780bf1f791cc60a381e907c1029e11a822501d2254c90982570dde225422095e12a721204a1892bb26fe004cb9b8b57168e23841fd80a70e620e44b874953844a254c3c092ab08e65cdc94d9207119639ba955cc7101d21e044a98235044a4aac719caf923e64e4457c92071c66234295ac83f2d464ad2955d4b110e65f9a68ecc8717d1254e6388fb50f0303a411282350f02484c4a9846f15f261724a9c235044a03a43c0921304ae31c444a84812555225648f889512311e0663882250f02254c68e847325572d5c7538eda9a3b03a43c0895318e208d463bd81d15f324a4b3c495398e255823c0c2570dde03a46388225046a52c44398953122a110423995e1262206a449e8d1d0c1e2be486c87bb0a6608acbf792ab1812304c5eb8c0b17da1b04470834120621e045c489d306ee0e4463b96dca5575fbc46a97e5072231f463bc24318ee3ef257cc8730fee1fe429988251b2e07ec129425781d24dcc46380e904ae08d41128af9242752c4439848112a5095e46380e904ae21cc11a8af98b8a617212bd3c3046a095c11286ef0906245447bc8f511251bbe0748225046a1bbc47b836b08f22be42608ee491ef1bbc074823511ee43be43c8ae91e8d23de47b847d08d20894638929b190e5afa74ed4df0dc123de37782350d4203a42608225055e5b9c57c891f002e0054b9b88631dd6007a340c8790d011bbe463823501d231c42e28225055e6072340c59304ba0ac441342afa96221cc23e939c81d303a46388225046a0abc377846f1c82247c49488850bbe1a0446a83912ffd1a0607486ef055e08d4720892908de247c66086810d4223dc112888518e26074b7a88d1190a602c3eb977704822ed247bc46f24264b7a377c6810dde30ac5ed8c31240e2f0c46593c48ddf0abc11a88f701f61a040748c71044a1bbc5b58e9d21de312c5f2920726d543be30788d511a243bc3b987d525562f7c5ea88cb2c5e2eea955c8cb074a0e641c8905f2b622e0c197914f24df489c0fb8258a1df31245f192072a813a76a15892911aa23441c893b9065e1f24bfc8be11c860e9476d8b9308e659825b5cc6117d247241cc8ea727551bbeaba8c712866183c6ab86ef18be2f9cc0e96b318ca1dcc1a08b6b11aa376c93795c08ddf31c43774d57a7ba318247bc23518e21a04074846911ee5ff46768b6b97ce3a3c5e748f798e21a0415786ef96d6232c44685ef91aa234447b9390855f03a43408225046a2c5c98d82af1c82391c43e8e9d0bde30ccb598c4d17fa1bbc6768bce8ddf385c6dc83af29de2e646728bb48bdf1a0411280e9055e08d47208b171c8e21f474e9575263631c4a9492ab0dde17bc5e18e3927c62ea2377cb1719d917be307818f0d822c5c24786892bfe2a645498a9b144a37844ee8a4d1aae48dc3c588d511a21fa49f18ba3173e0d3cb1796231766289430a942520421dec877893f0bde266c3774e9d86d650247724ced919653ba157cc710d0203a498d8ced055e232c11a8b1729dd0abe11a8b171d3a1b04aff8a99144a378446a88d10f8a57d4a43905f044a08d479495b1055e57a443e92aaabeb2f6c1cc8bc2855f417c1c886c10c1e4b8491b84e9017e57d4157966f2d5557d658b81cf00963ef406d86430a164bf42b755e9af8a))))) (q (q (q (ReplayFast.packedGroup 6 0xc349fa92bb057e171490c8b9b12a719c446842bf801a1c2415f889588f248542ef85e32daa5a7a350cc6b18c21f3cab744ab801a249c4918c6b0e121a840068923124e24ac6098c3530e612ac4878c35210a4de444a95d7176d225667294392b6512ae61a987318d6319c60994ed2e862edc1f5c3b31bd90a1e6f78376846b0034384823507d60f4c14343eb88fe24621e9d5f71ae10a1e1f5800d0e1208d42f780fb09560a1c44a8c64850f0034384823507a60fac2f780fb0956254c14384711c8a246c5f38c3305fe0c246db91b323921f5c1cc8bb51a3e2f3a143c8ef112a0a1a4a9cc5f112b21c47ac891a8957003438482350bde12ac6188c5d101b197464244ab905e0f4e0068709046a17bc1f584ab101a22544388e4507a62476c398c34912b3184006870923d242149ee480d812635a465945ef90fe2452255c00d0e12590497a887f100d0fae11a800d0e1211ec48c430d801a1c2435398290ea2193211ac235001a248c4958927011e1c24255921908fe32cc998830926b217bcb35830d101a22546328b991b6e232c1f54895801a1c249cc864c901b003490c8c1317360ed437745ef895608d400692191256249c2f788059822363c5cc45ef801a249c49184ab0e1211fc9988cb306124b7c1c886ef105e17ba377c71f18d512ae11a800d124624ac49384ab2aea1bbc40284b7105e1a0225bc00d17fa30445f38341073e12dc4e98e99190e036c34dc6571b1112de5fe84b71a9e277c34d4805811e024c0068709123a5f1c6c486570cf65f9234dc00d0e122ff4608869b17cd1bbe5f48c1318d60e7c377871f992a3182377c00d0e121a8683a89b88957003449589270e125eac2558c650d033a942f7cc9518b912ae00689271256248c38497ab046a12ac6088c5f17ce4e843e28c750fae602c5da88cb08f63e9417f8bcf23aa2e64025977089570034493892b12461c24bd5882f057f2fa46308c13057e31aa1cdc00d0e1234641cd864c846b0034491892b124e08d425585ef0d021a844178c0f186256dc5e646a198663044adb8bce8d03434c63045ef801a1c24659830908fe023c0498eb0895708d400689231256249c143c287186630145ed8c2f057f1f3c9d042878cba355cbf692a7050b197464d4235801a248c493808f01261c24bd5887f26620c1c89093d529dd08960e78a3684330a8c1ed41e18e3e3d6a074c4e50a65029e4fd86428057510493b400d814e089411a802b01d200349cb8fa50432391c2379373095a03ec0f082851a324e54a3780f7070a16142e9858f0956201414381fd302a0afa143c795042e6082142c235272e3e942379373095a03ec11285250bb614ac2ea86a321824c3472988b10f2e0cc41428273071507860068235014e00ac9cb8fa5043211bc0748e4726e612b407d8091044a4be40f08d190c9a4e54a3780f70706195c2c285d3100a15bc02685ef0d4e4c349cf86e103120a1a2f7c04d2aee2b14143c8b1050e0da4c2641e1a72e3e942379373095a024429285db100a4c3c35186ab21820064986939f2aee054446681e125b20ef41b4813104ee4842256c0910a624f1c2c293948433086411a80a7005600349cb89150b8a24a4256864d0cae2be40538235095a193432b800d043200ac9cb8225295a1ee446594af26bd12b60068219046a029c0159397122a17144948fa5096212cc2568091044a14942ed8531237203ec402930f0d56430400c957704b204c459b8d1f0bdd086611a80a7005600349cb9011046a029c015800d272e24542e2892901d253ba006c0e90056029c11a800d08f24854350919710de177c2f186a30d563464326815301ee195c37086870b7260744658cab04324fc21f5d1d5179d086623c88d5190a0e44a878f2f17610036074802b046a43bc006802b014e08d410c864d0cae0fac2348fa5232e21bc57c43eb814e08d400682190c9a195c7da43e78fe21ee210cc0e90056029c11282350a4a178c2ed85310a5617547d28f470d4611a40c1930d1ca60fac3cb88b1042e0cc2006c02b192603a401580a7001a11a41f38fa4801b029c11a800d0c9a346407492f90056024411288cd19520fac00c81010256048410c85850d4616dc1f385e6843346841b4902504310f9e43794ee801b0034074802b014e14948dc97fa801b029c074823525f200ac0488225232e14c443e97b92f0e11a468c864d1e8e0fac00c946503ee04043dc88cd02560484779836907ce00321f5c225046a0234677930d057a0facbd192d281d3231c07445c5a72e35dc7d240e98056029c11a8cf701d2164c34093950a4a14c412b40e98056029c11a8cf701d231d42e291e92f3a176c82845c5846a17140158479242a24642ef979c8b8b03a401580a7046a33dc04882250b8a4e5c8f48b731f491716074802b0122029c11a85c50dde149468c939b16de33bc35588f50bbe0f4a377c6872e8d171601580a70b8a19f498f45c5846a00ac67b80e904af31d4b7640e98056029c8cb853110fa3464a4880a7046a00ac2988d192f72249404882252b0603a408088f519dd03a6298864d1a3221f467b809101e219f4aac880d0f7100ae0538225046a109c01580e92d82095c07d85c5090203fc44a8dbd1a32193c46686ef100a15441c4838f077e09540fb87968b8b095c074802b046a089405384270dde) (ReplayFast.packedGroup 6 0x340ab818312561c7c1894751a60a020c694471f801a1c2415f8c9507560ed4406943117865ecc5c6468191962d22321c147054d0c4e0068709057e08d461791c92f524b1a15fc87b196508d6a58847f2425060e00689231256249c0ab8183046a0afc00689271256248c0c1870901f60e0c2dd90c10b2a190c5f48bd717aa2f8c1fd87cf0eba4c1443d8fa50882021417e83131a9e26cc35686a72c8602ec544431393e21a041894643801a1c24493892b1246060c07d83830b7643042ca8643181a1f3c3ae930510f63e9404282fd2c0e2e94340cc95072231e49f48299052603c410a803a8c8700344958923070616ec06d839f0c861c7c470834108863a6434089d28e3f0034493892b1246060c1cf8c9517f1190e1cf871e8b7700343848d891a3219e43a88ec30a690e0e1c1856997b620345f14383870612de602880d18190e0e1cf8334846b055c00689271256248c0c18235057f2ff46358be7182223841cf84b7051f4724619423582ae0034384828f20ea08d47948bd8846b0034493892b1246060c3849075046a3ca46014235857e0034493823506824934465930a846b0e7c15f800d0e1252c42208873046a003438490752db6321a15fc00d0e1241d449189b8851f0034495828f17b60afc5eb430d907652ea15fc92b239246cc3ed8ac4851f00340ab892b1246249c0c1891d051e373c63c883b23550a3e1cf828f06820abe8e48bf0851f0e7c0068709296211044398e1517e208d62dd93a113a61f146f790588307003438488f9055e48acb60801700262d5c00f87cf1aa102060c881650101055e006870902ae0c3411a8183272e24520c1c28f186219740ab82352f7231740c1980e851f055c11a97b9051e0afc0c193e0851f0c34006870902ae08d4bdc80fb07060a3c4379775123512b6071837b0f4a190a147c00d0e120e0c29b82bf254e0afc8e4839915f20a3a1c1c30d001a1c240ab82352f720afc4779575122a29cc5b3877307061ab47b48a99144a4724307865d0c5e2684a778c85069e522a1c1c5df001a1c24351423582ae08d40068709070635c43c084268707055c11a800d070630c453f81e115162f9432e880687070c340ab8235001a1c241c186a1095a03ec44a9431185e3014239856903a62dcc63b8ba90fae235c88c95f32e0e305a63bd431001a074c239832f1baa08945e18b8d29a23e5460b4b7397b657d41d18dd517512256186800d0e1212b407d823502ae0e0c3508915110a246444a8a8b010600545ab929b2f7a4724b0383911a62450244acb47181a06a48e493e91c7a46cc3ea8c02895b0e0c25646a1801a1c2429b81e1168d1716a188a8b180912b600682350e12055c15f891510d256ec5458017002600549164383857e0c340ab8235001a1c241c184ad03c242ac48a44ad801a1c2447784ad2aea17145f88bdb07f60d042218681073e27c424d8d8f190e06ec5c6866d1c7a305a340c00d0e12505a2e2c48f1c2a2f8cbd6865d1d4e52ea256c88512290e0e15f8157001a1c2448a886927c208d415f8157001a1c2448c891510d20e0c417947a8707197464392a6861b055c11a800d0e125b1c1c1830d1ae224542138c8b2c32177c68c867b2e350c360ab800d0e120c342569761181d12b61868157001a1c241c18be51c2a30c2186c4ad046a0afc0ab882f061a003438485c503065d8460845c582ae003438484ad046a5b1cbb08b46895b08d415f8157105e0c34006870907065b1c2568183186638545f34183801a060c51b44ada8623854772439b906e20e44b3438388f2246219ad1c9192a30ba186d6c7001a1c24bdc8915002e004c00a88692459055e11a800d0e12249c49586a1061a0cd4632838302ae4fd421393991925055e607800d0e1241d4256956d084e321c3c081ad02ae2f9468c848728e50e0e006892718ca0c34495870902b605642138b73112a1a0219ac6a1057e08d41cd830d001a24ac493870918ee03ec9fa8427272e17147d292191926195c33c8751009e5a7c2ed8d1907060e1419a87d18fa22342649c00d0e124c7ca534c7791ba0c34006892b124e1c2425684270f0206b40ab8d1928e6121c41784b6873700344958927057e56ec350800d0e1208d41868159084e056c44a839b0a4a0afc49388ef105e308c33694a129dd2256006870911292dce298919708f20e6a350c00d124e0afc3508c65186219745b98c8518b929fe00b8013002a29fa5b9c00d124e24ac6078b330cba321c5f291c927ce0ecc6728bb296d72e941db8b8895f3232c5994ac5873e52ec63c46a1801a249c15f86a10cba4f82350c2bf001a24ac49395bb001a249c15f86a111aa0eac5e788cb1b6d201e6438c0e8d4320bc15f44ab8cba30c215fc235001a1c2415f84ab1ae224543c084271916177cb0c93971a321aac33d847916dd12ae11a82bf0956201c56281e12da21a82562d08516d630d251bc5ff10de22b2403cc35001a1c24bdc8915123235a49f79872895708d400687092c821b4448c8a37191612ac68c969f0bbe4c12255ca37046a003438484ab100e485c4638b5728623b6c520c65d1d4d12ae51b800d2c8208d438497b9095642aa51bc00d0e1224643688892895700343848d2f2f72246436882352d8e231cbdd8dd314810afe11a800d0e12249c495892318d612ac63087cf0d42)) (q (ReplayFast.packedGroup 6 0x169663a85a48ac30f2c025926f0531048608e86570796012c09080cf0026232c48e832306ce0a649048f973039048608e8657024220041b3c8033039048602583cb0242047432b828311966072141c3cb0096601403983cb00960cbc301914f0ade13e401f411d81da0f2c02581371c7e158480d80cf039e047414181210e4e0d9c2da8367050603b480d81cf00960f2c3fd88cb1926005c95445b58e5647ac2b8973d0b6a6014039472b9002200cc2e436781da012c1e58137019e047480d81cf050604843938e3f2b2203b480d804b079604dc0678283039e04840208523002e2dfc1b347278ca61484b1b4283823a03b470182830ac2012c3fd85270ae617d403982e784360ca4913428381da012c1e58137019e38fcac8828311966172141c3cb00960cbc2fe8299244e15cc0fb851f007d047646480ed009638fc08e90550f8a200440185a4823b03b480d81cf00960f2c09b80cf1c7e041c09096f7009603b480d81cf1c7e0472090c2150d9a005208ec651020f1c9c006872a81db232408e8ac50e8603d407880ed020e02dc090856102be03dc1e5804b13b22c7c191830705220b9c10a8073007a13e42c58282963f4c14246852508320fcc15882b900e600f427c901693b311c44ec9304958b041c4009522912b1c8432645618796034c0ea8ff6823b1d0c07a80f102420f2c0258895158a14842b694bf02420f2c08e8ff703aa247208ec3cb01a604742b04ac5807a085436693050a4a15b42eb865e912b041c40188010f8a22540ed85a493730b9c03948958e86041c400956501ea200c3e281210796012c7fb80d30ac213e42a982150d9a4c142d2870d11291d0e08388c9100620043e28742816f003405b48f991322b1431748998c22183c61448958c0215b43c0c7e50ec116967099170820f03b4090804b020e024407a88cb0b4a007495645a582420f2c08381cf1fee03b4079804b06cf0d9c2d2410781da04841e5804b020e26e44658781260a149428f8895003203bc464825905320cbc44c4781824226e407683cb00960c8c9138299042a09143c080f10a42192cbac410781da04841e5804b019e034c08e8a7f0aa623e42b8851f0a424c1408383232ea529fe00e82151196383c00a88950a4a4aa247cc55309f226ac039832914fd03b609083cb00961fec64980ed260a149c4dc8573019e17646d48d9f020d03b63fd83cb009652f409080ed0366073c0448ff70a46034c2b985710b6a15864d593d900e504861e5804b11f21feca5e812101222dcc63b89aa8243012c1e588f90ff6324c58f8121024e19f433f93050a4e15844d58c9b16ce0da264dc9ab0ff6324c982852711963974083801b1192141c266856f0bfa24d22b0c8f90ff6012c2b08b429927091c191829898ef03b4044852329812dce09088f90ff60f2c02594bd024e0da4539930501da06cc04484c30a462d9e13987be9687149c57cc5f50add158609088f911962c7c3fd83cb009652f4093867d0cfe13e42a885b9007a1c7c07780bb119215841b48a73260a5dfc3dc827310d63f2a2b0c4390ff6195c1fb841915f20a64123848d099624d4a23856095f3036c19786a915f12c7e47c87fb0cfa048433f865701b60f2c0068b1f06d2489c1fb842f08320cbc4658af995f24de258fc67d11f21fec1e5804b297a19fc32b821f16ce0fdc217841916860c8c1398b1e968700343fd80db0532091c5b98473036a50f4a588b4315f32be454c8de118ee20ec6208c4d24ae30ca63bcc3b188e495c6164b73a8222c2a5b3c8f90ff60f2c02594bd024e29cc58f8273099a130c487847316152c7e9d7930501da4a940444af9a606596247cc3cb0242232c33e88f915f20da4217889895f319f447c821f1192226247cc1270796012c1978803229e489c0fb8a7f1356085410f867d15f200f446484f91132012c401860311f215ba57cc21f0cfa0f2c02580ef119222644018603042a087c4648899065e22c414c830904b12b1698186af188529fe539829909860e1412c4a738126023c1918299010a130a4dcc3cb00963fdc2b9857103aa16d448ec9ab295601ca47cc3cb009623e407885250a4203d401e8e11260923e61e5804b11f20a6491381f70f0240ac0778245260a147c44a478184b2024c047878091f30cbc46488cb113331d43a14895807a041c403c21504820a5a3d2c439270222dca7747818a72006c083475d90ea53ba38fc0ed039e3ef2384cf8f04924a0a350c5d90bca1d9a25bc61118890e0e32780f5084d0a16205844b2436455c89b8a9c83c33b748ab41958732522a0c1c19503260de20abc65d180900360ab937302ae060c1c1800d0e12078444c800d0e12607c545831283c3055c0c18383050a003438492ef03c224544318312850b00343848e7d096e226414245c5963e22ba142cc3318be0a145f3438382ae060c00687091cfa12dc38f86a107064ba42e28a8b0cba32145ab46a1a5de1a8225bc00d0e1235c41e98427036606bc25b471f891e00343848e7d07064bbc0f0871f16ad16ee1c88c94896f362468c86ab0cf21cfa11ac5fb1f6d060e0ab9373001a24ac49381570e12060c15f85bb046a30cc608947b062647241d583b5179e5fc45cc4313802e53ca11ac157030616ec0068709046a24ac18984b68b77003438482bf046a16ec07f84268627) (ReplayFast.packedGroup 6 0x36fc88f80f5288d39e61c089df138e110474883f9067607fc1ed835b053a39ce05f81fd2bd93936647852f04921fd4bbf974326b25e24243934d2b7938ce33a86110d5e2354966862e83bb1d7c3b3818503b92a0e2f1857289c7062c2dc84e32bf601ca422c5d72d9d1a5e1618a8286a300345ee8c07188230fc4318aae81572d840068b7c8013353c69188df0c22430c31682d302e616ac4b1894d00be26045028a6f0d2e002406583511c661c9c51a4009801202ac73946979a46184431685ab11be286427984eb108a38cc06580ab015228d440b86969c67348c31685ab0c2a1c7c49f4e118dda1b945f5800d17b9380e8508aa89bdf545c0068caa9ba70a841ed4db9861e3a5c7464db7a1b221849b688229b4b4ec49824d518bba0a0a694d56b17d1347e3078c2a9a331bb46d28d0d22a93336888800d113132febc888ae9967443c811963c995730ec6218831187d326e56a863118ef30942798c5896e71814ba84b6797ba112c6034b1f8d6e304a57cd02320b12b16bc88e4c9573091454a4a8785da4bcc1f7416982d24eda4edcc1517a62fac2128c6e93b33e2cb1e89048f4b238c4728c3e8ebb315c62f932718991d0e9818c430d5e313a395d0b107160e24388870d01091c9e3b8917e8e3f474c19e88450b4b1dec51a455b881645d2173d7810b310a0e0da810682c3253c506860f21da18fc79c80090a3904b68549666807f012c1e58c93025a195c33e867f007d04b62b9855f0a4650d201fc16100960f2c64980ed025a0d9c04181cf007e0ca491382df099900fe076812d044e489c252804b0796324c1b3808308ce0aec0d981cf026202fc0d781b708e60584124811d050600fc0c485230f722ae42b788470d4a13a482d844103da0b9c69188d507325da43184283817e49340d781b70882035c00d855b0f72142c46688250506416c66a8892850755f41418c5b186e44446008d1118d10a0eac78de10505156e42387b7157215bc3f288fd0d4a45c482d82e71a4623e21b3c299052e0ca4113412d825a11ccbc6412da152155402582e10796324c2ad93ad08ce02241b3812d1f5e01ca2add0a90aaa012c170811d0796324c2ad856f09d213fc039803f052e0d9c463846725765cdca18831328aa4b84376888e807f020c096803e8ab715541e5804b0f6e322c14c829708ce0ca41b345559b52323c2368c8a86cf07fc0b0804b05c2110408e83cb192603b4926848d039e06cc09880bf0112033403988c7087a133413981ed2946211cbc593810b1a416c1738d23138e0d741cc88f917bd0b9e55189092b4a23520b0c11d00960f2c64980ed096212cc72e8299244e020c2af81b308ce11cc0db81af0cae19fc33e8131157a24d40b088c7044d0b8629182d789f615ba0b0c0bf03fe01c4036821d01ae006c9c6856f0a161edc4128599249a1aac0f6905b02c228bc141d7931de2540a0b0c9c706ba550c1cc8ef117cd047602583cb192603b419794c9244e020c0e7811d00da0b5c16f821d05c213342af81b30262035c9c681610f6e1554be941618ade227c81e411d809603b419783cb2992489c121811d039e39746498073044e04b4a6c852309f615bc0b08225099a06cc0c3813082c3227ca56412d8796033438f411d80e2180c11384ff2f1e15ba076c3cb009603b4395812d0ff6324ca5e816100e6047419794c9244e0b9c04181cf0262033c141852329b10b9e301886b11610476025812d0ff60f2c649811d019e1c7c0098527119623243ae87b8823b2324395816100e604b41e5804b0ff652f417388cb023a148c66642e789fe13e4666411d919204b41e5804b0ff652f44658ccd023a012c09687fb0cfe232c55c926a82c304b43fd82e6825b2324090c11d0cfa1cac33f865701da0f2c0258121004a02fc465891d1f7a06ec0e7812d1e461694197914f06ce156c05e97f30e4e05846d597450ac11c9e301801b0b3a056c39386e325f215bc7be85388e4f356446887430f922db45968c49185e318c5fc87270c1e291c5228d4f1a3635b44ed8da48e87311c6168c5318b653ec39b8a49148a378468d96f12a051c9e281873718911696465811d18ea39e2096c11d0cae3c8c07683cb024202fc7de81cf0e56247402588cb025a08542d28299065e0c8c2da8a87011a4d722dac4f90b6a005a2d2c0ed0796048405f8fbd039e1cac48e804b007e13e42d280850b6b147c57c45a5823a19fc07683cb024202fc7de81cf025a09cc1b3855b0e5624746a184c50ac224d41848f968ab7047433e867f01da36f42b0809306120c1c083891e86cf048405f812d04e603b41e58fbd1196047432b84a7097e350c2b08309115e6072096c0ed07963ef41b484bb244d048608e867d0cfe195c07681210a16156c2aa88cb0b4a0cbc0968dbd12523d7c2b0412d825a30bc7538c2c825b2344bd3860f025a28bc691862f0a061b043e48c58825b540c8aa8ea70dda318a090c8cb023a1d0c09680cf0e561c9c09080930cfe195c07683cb00960d9c2da82990ac2489c0fb8dbd06ca0a0c49a8ea08e871cac39381210126047433f865701da0f2c02588cb123a3ef41b385b500e217d414c8561244e15bc6a1940103ee12cc3d2472b81da0f2c06981d51f791c9e46580ed00960f2c0e78131011e047433f865706ce16d4913856106ca11b47a645b5865e))) (q (q (ReplayFast.packedGroup 6 0x3d4c00f4d99978641c4376800d17a51eeeb5e8eba8d2306dc08340d181a20222347c42f1581153e2a794e485471c4c151461d8bca041a2e8c6e91b310cce26384cd05fa0cca151c715003d0a862f0829f836a007a0a0c7f904924cc41c883c3173a05041c787bb21a603fc8d540a7814e27e20a0ce8b26364cc41df8c1507860e4462d8bd3221e31a43b682490ff211043df87bb2efe5e344238f7b28ae06bc600957d06760fe473c8e731cca142c6348b7d167a2bdc4e289dd07ba0f6c151829f05420504c148c448283050430e868f0d2217442d3908c9ce70fe419d8441134225ec4f089c507b63a441ad829d03fe39ca73cc3911cf14cc612487f92f694c6e12487f926353a2e12487f91d164c6e1dd928328713a2e3fc82490f7e14bc61b8523184e1eec869801d18b62f4c98d8c150cc61f84745531f878651e298dc2490ff20cbc1df836708da02340279311a7523d32987c86510ce007a949d3611c9d221e00c8eb32526178c44343cf90060f3a669ccd31049404e43a9012a0f341e46f24ef3836e007a760c3bf1b5501a623a80689a0b024404984888ccf20ec61d41698c22199c9c28a49148e28946a78a191de63b046828a2921861a545b48168a5fb308c8b18c24a5f320b461d52f587e60fb40d7848aa5e7213465d4a178b7e285a975c47d08f6007a761c3392ead33be7618cef01114b4e7e08a86a59b0ae41f9425d95d255ec1ec8823104a007ca70964719de09740c49350a57b217422b8904947f24cc51f50ad8eea42b2956c47308e2007a955c52f254f19343868edb8ca23b6c32652a5834e1d82937c671173147c64c4946b2be649bc32b86510c9a06d4386870f23e2007c080927f22ba1f143fb88772f163f1cb5b51f1a8d64a9c3fd95f30cae49bc32880fd0c9a06d49528019253e232495591f129de512441252ab803e094c90252a9a892208c9458587003d4a9e32b926f1d6257ca952c7f724fd4a7e3f9927faf2a5e0a937d5f30a5251aa8a0d141187548be60d86e9184d48b662d8c470dd230ea915c46707d9484e43a8877003d47ee233801e85130a2426646dd80e61b741948f18a3ef2f9c7f2c3a517312cbe5978fe4a317195432785290d0d45063ed8c40a0633bc47f2d5db11a9334630b8cd0811b1fe4197829281175134a1c408981120234045801e9b6f54dc46841cd90c21fe46db910f17d63e7c60a88ad039a208c83b911f224a321a6dbc1cd18a2443c5f58db7125e1c6460a4db7839a24e43fc832f0eb607348878beb10c222c43dc85d50c12047488f8b9d206230da3adc861116216bc41141cd8ff221848c581cd0eb61814458475ba31607343fc8ecf0eb522ae0a686a88eb7218445887550e9217fc00f92bd1b6d07368878beb126630541cf87f911560cac1928fe50e9a1d6c8a08073039a075c00f8b9d1caa46ae7898c36a2830c943fc886123461ee413e88230b62162cbc08575003e14cc0d3864e9fcb0c941958861228201cc8d58fe5003d46ae43087f90f7602441958861228201cc192910f17d630541cf87f9048609f441185b30b62162c3dc88d50cae1d842ba91390a65450619587f910c201bc8d59141104546ae192801f201201bc3fc8db6a3171fe4430918b064a46ac8f4d261003d46ae8c5832b0ff2218441188ad0b5e45068a090d8a3171fe443088aea2ff21848bdc7f91f3d45d69e68467099145069b0936ca26f2ddc8d1511183b64442890d363186d444633f901aa21f09243fc91a2a1df23bc6288f1b2a0e289454c8f16998b333461b967b198a3b12869c86d10d6007a855c7650ec6181c34250a1a272195284fc6651bad41664988433098d410e293903c9d372fe46068be31d362e5281ac7f904a54096495929e879f610c1e7502385aa0cca80bc3bd21493dce434911e9e8f19fc0258d309c6b3dcc47e4de38fee38d2686d25b1a1a498a668c6f71bc6496a020c52100812d4e5a98cd11e8d404660a800d180d3b5e23f84813096007a0f1c04b216203dc76b81ab03c53f2e0db88f69f6f5d0c7268249191e322c0d9838a9f6b1f847e747238e461c8400f4faf806a00dc5bd8b0c9f4b240c17b89069acf0f2c6b34f998cc21cda7cbc61712e93e5600f871325d53d0e30886f71e853e2e240801e9ed735dc48b85e512313da62798b8a9c47346c4fb8e229eb71ba484143d38e1e0f4a20bc35d06b205cc16984169eb316a43164f47874608cc9714a8191d22a0279cc3ab22ad35f64238d069abf267439b4d5d865e24a43fc8d5c9a63181c401857296af3ddc47e401f8026007a560c93111f92a2619788031f3128f619789331b0d1d46482909d21d1156e19d8d5e8627498c37b909e802f1abc37291f6802b112c1c983390ab5004e00a8013002e195c81a95c88077181c2b6401f91aa007c3a88b46803f23443e28391002e0054009803b0106007c5ab8c850fae0c4c6988a3c803f1f141c88017002a004c01d9305010635f451e94c9052e007c56091490732352c5444d7d802e00540098e39074645248fd8a888ea3005c00a801311aa321c1d983ab0ea22a2253fc8470f79186630c8779146903c633c8d7c808319f402583c901ea03c453f80409e371b046374ef398ee45ec6214ee581ea03c4bcf803c9db7192c0da97829d631934bca9783036a1942752c83b18853a669c787be9d2f) (ReplayFast.packedGroup 6 0x1b049708a211a46289468d8a471532241c7d285ed11e644cc8a94d5f8dda28846918a251a3635b45238f871f0a3e946af4dc18672082c4bd8e8691f331046358c4d0d622dd459a8aef1a46002447c43599b820d629e3d0c514694f160db978ca787349474251159892445462843a9a1a61ef21cec39d170a2eec1d48bd6a75f2efc2258bd29c232f7c7088bdaa75703cc6a553a98a5e1ee29cfcc0f11c630522f7c9191b4217bc9cbc47d003d3e267c4939718cd4e763878914850b0ce41d382849a032864680539b88aa32929ccc1a90c154d963909364a72f23a462151ed90f221ec00f51bba3da18448dd439d873a555c5df53958dd23eaa9c8d49d2bc94e3e9448e7d036e3e34083538d867627e279fc5151e7e39da9b5c6d908653db67b6801ea6c354e49fc535f8122023c4455183a42e438c6ec8f8aa2532e8c19d8b9ea247301c2238bf2817b02f404450e3a1c60a8c92c508fa2462f2275dc917036e245207ccc0106762f4a01ec0f9007934369f28bfb11da30fa63fc5e51db5260e48c8473003d221e0ed8933099921166ec8e7287e30c9c23884ca81df34345cf83b117020e641d5906120be0e44077884517560fc45d1840308de44a42378bad0c6e19843928bb71d763c72392c6170dca23b435886c51e2e2a645498de113ee495c4c1869487e321145d58d0d175a2e7c1d88b8120c2417c1c88463214a2ea433086e50c2e1c949228bb70d620fc4517908e87e3237c6a78a1911e61a541fb813d07e11c966868bad20be41842318391173e0ec45c090a51752198407793610e4a5adc8158387003e434c12791830a5a3c8c3dc47258722417c5cf83b11702418423193611a1a2eb48528ba90cc221145d58bb118fe1c9415c81fb110d1c96830905f08c621140778d0d173e0ec45c083910e4a460a63fc301056e221e1c692df1766036c5dc88e910a60c4a392cbb1175a2eac8528ba90cc209541c692df01b603cc5dc8725205e007c4728ba70bfa147c189884710a6179c2c88bb2908b34345cf83b11702418482f8391001a100c5d1846326c234345d6800d20be41845cf84031746118c1c883b1170242945d4866101de221c63f945d07da0564558935f271a5adc9b5832d055a007c86991832f0e018c42288b0a71b234405b8bb127721f543cb8ba709f60e1c7dc8088a6d75adc1c3824f057931fe6868bad001a2ee482f9061173e100c5d1846307220ec45c090a5175219841cc83f7083e31fc5db44bd916212f4456531b97664aa64188bae98ff236c5d486ed168a2c14a5c86c111e62a645498c7f1535221e6868bad001a2ee482f9061173e100c5d1846307220ec45c090a517521bb433080ef07322d1458286ad110e2edc46d92a907ee23cc54c8a93153652e463fca251bc2346c6b68a4d0c2a43b47d28c7f0e6d4aa68308d0d001a100c5d1905f08c603bc4438bad07da2ac495485b91c261f143cb88cca553418482f8d0d001a100c5d1945d02a603bc3708887925e5312077cd0d175a2e7c1d88b8120c2417c1c88bb526364aa40068403174642945d4866101de2edc20f8a9702b2056c77a8ba7110e4fb466a935e910f00343308bb5190a2ec446896b70f8a476c00f88872eed4d7e7d482c3230503be6868bad0722417c8308b9f07622e04954800d2636100c5d190a5175219845da8c8517625adc8159401070e007c077824f1dee20ec5d39777175d4aa65cf931b214a2eb45d58ba90dca19845cf931b25524d7c5db938d08062e8c20f936aa71b249478e902b26e7187448b536b952e4d74959936181de0e229afca9914921ac446f873711e63c5c0dd83f726ba2e8a954c6611bc2423e84792569a1b2e7c830839120be0ec41cc8d0d12622edc4998bb512562ee40568ba326362e040ed935d08364f3420e902b28020e1c07792a902be510cb029685070e007c9049222a5530fd40fd830104aa4aa4b64535d8986587c9a8d403070d34365c081db173e343498d84cb098e0b74a018387263711bc2318bb91dfb02b45d14d0d9702076c77e822d176e1ab48d5931b003e17fc9a880db01ee2ea4686807100da0cb436f84cd099600341fb844117725dec4d24d0d8cba08b45db96051756343426383f70316430c21e8a991bc2498c8b98bb90dc64d6643792149a1b11042378d0d177108b61168f76a6a32e040ed91ab2636007c2ff8efd0d5a2e7c5db9351098e1334220846f08c60cb45dc8ba32aa2581478b8bab1526346c92d890717521b8cb095351976e2e040ed91ab2636007c2ff8efd0d5a0fdc9a8844108de12945dc977b2a894d460c58b8103b64d44265531b97023bf40ed846d01e64c6c26384cb03164d4616e935c9dfb076c8d58b9f26a23bf400f846d01e6131c26582dd26b219fc59b8131030e4d76a00843ca6b3076c94a940c9dfb2edc0ed8abf168a17fc74c87690eca2e9c32b867b0dc61c1c3898ba929722eac5dc93870d6e3bf451d8a99154a1a5434988f324b63e942d0819b22a53bf65128de10c5a3bf47ea535183b646ac98d801f0bfe1da43b286570bca3c8c9ab422d886208b299bc8fd094a4eea98dc1db08da416436c860526821d928d5c327299541c667d83570c6139ce7208a8b1ce53d4e2378ebb955e21bc14183889d33076c745c67f0ed139e674c87b89ce71c4c00f4e039c06420a732d2ed25de)) (q (ReplayFast.packedGroup 6 0x49946bd4de797aa1cac7be4c8b924623245de90e319160f4c5f883372885322e87188c717ee232449182a312322454765836b090241a46458bf12032379a765c923054624645de8bed07562f54241924d156e06a45f78c8d17fa38f476550e397f6231c5fb90e329fd522e0ed83c10995438e49190e2a8f7200c7af4de797de2fb45de83ab1bce37f45fe4de797da2ef41d5870f1a5e379aa07cbef1bcf37ec5fc4d0da6fe379c557caaf1a194dfe5ff8d59001a2c9a6f3d37f17da23244638bbd17ee0eac6f388d2a6ff24c4a078c0120ba1b44b4288fd086610c42c68e052ce64dfaa07c931101e2a2ca074cdfa306218c66f954d1d76120a6f3c7c50fb61f243f08bfd17f22fbc4968de68b9f173c175896ea53f235464a929f17f151e696c9147048a44e20b9c173092a0d549db4a0189ee28042f84dd5919649045fb442d865e24a42378dbd27ca37540d3842ca7cb11bc1df84c4a53f158c83a8671170e36fc2b185290ce22e1c8e6929f17ee1c3400980f717aa4f944368bfd0fb6234c9d08399263a2fb40768bbca7cb03dc29489ed17464c7485d51cd8e2203d407850e39192460c9268bd5177a00345f988c717ee438c5c3947927ca4734b6d865d2e0e1c3c5f8547997f6218ca418ebb2cfd47360ed861107321db481c8783156e2e8c05f8bef079652d2871d18317aa23245de8399249a0424765cb87018e19c48c18bd521c61104a3c86e30e1e2fc476591cca8f300345f986111a5e24545fc88631a1a2fec3b987832c0551966f98bf6a8872fb45ea946523920e441d583b3177a2e8c4658bf70cba510ca39d43904921fe4941546597da47241d58bbd1192232caf84f83889e3e0a834cbd520d2024c047847f1b5e48241c3942587224722834d06917fa3df45ea82a3123212049bf8da1101a2fe2834cf7d17aa37641518919122a1204437937e9efb50945fa8bd50cd241a47be946517f251cc4658ea717ed51ce3349472a8cb3df4334946528e7375c5de54658492232c1dd943925061fe49854f7da8ca2e1c477834b1efa2332a38c7f528dd3df633488d511a20eac3e28bed205651bc5fc89d10faa0cbc5f79227307a012c3ca94e30bfa3df42b7546f8aaa3c52a32cb87078619a45de88cb17ee234475387c5288f1c245fc506997ea2e8ca1a83af177a232c83440099a46002456a542597ea2f545ff88c711922fdc5de8669284a511ca17cba30fc6399a557c00d2af92a56557902b285e2a52a23cbfd17fe2fd433488c9177a231c5fb943507562fb4a2c94439d4e2fe2a1ace1717e950ce574801ea8630f0ca15c67d03c550965ff8bf5118e4dc45fb541b9f2a4bbca0bc2a31231503eb3f88792905503669787f91aaa3dac9e251bd97c21f6c5f34dd3a37a45da228c341128e250c4b984511ba5502633c92a6829300f40a480bc9e7f1dac79f508b91b6422a393c65d1c3107861c981e0800300043934f49aa3e3d22690c8ef1a4139de31b8e769a33196468c4697801a1a5a094c00d0251362e3318d8a95f30dac57c53f583624fd20aec33902b9358e1b58d62a57b239c95e4b538fae2d4a6e4cdc918f1500e4398b0a88a70554bd0415b801a114a0a7c873104502260a7808882930524044415582aa022207ec0fd011103360668088819f033c04440d782b6022200dc01b01ad057e00d815e803300640af410180320402081c01902054fe65c790c317354f8658f8c06a7bb149433e8652a7ab085c14882931002013a9d7c1bb0ec14e4e64a88d30fae2ed29c1c70f127906fe35781bea567024c0478107057d39ce49592ef1ce532660258c98a5271be40739172940b310c62786e51869267e0e3899f140946a6bcc8c6ea32b4ebc5dd51538c22301a899c01d0a7139dead396770c8239dc0718b8a9f2b4bbc2408f94a06f02fc6ef5007899a454c2634f1b9e363142160d7b705813a86624866b17293816b02929282a305440444d59a32a35645ff4d6d842e597a503c64f0caa19e429a48f9951a514c65348f58c1e19746b641778cfe19f46268177186521d627d97c88a13076c33f87608583007c43a8b0a824f19e470240bb81764e4a091c8c30cd218ba05dc33b17fa0ce45f387cd1262118c9228a97083e231c47a8dab070e02ec0d68fb90602007c04488f9057a01c403682d502be130cb678fa3206e049c09185090582415247cc591200e1d723e6c463248a2a5c20f93cf098a131c81182d51b563cbc05d8089057a4accb8882c28e4b0e1c17d8e728b8318dc39786e50f9a544228ed4af2959065633091551ede3e6439a916b038e17044cd8a070a3905de0bb86610e5e18dc247810918d63a840068c4111f21b9451790ed11aa036c1c8819517ce36f46d58725179d3a8639781772d663e1463586372a5614ec330810916ea2cd46369511126a384c46a8391032a2f9c8998a211526291431788f31f3202fc1aa83f703762f3c7508369098e03b48a9c2fd283544ce68d8ddd1ada3b4c4838fa522aa3af40cf87a102c106561d18399176a03b45e7417782ee308c5da87ed1c3d05de899819517ce3c5433088d10f8a1554905416f82de05dc7cc41958cc2234446a8195241544ce6118c5f0faa387a395c0f70e553e1663588df27061f360068c408e4b1c945fe439584660e543e691a883c307849064e879546241a32dc65b0dda) (q (ReplayFast.packedGroup 6 0x7d439a8f990bd2124c7158fb50f8a302c11ec32f116107d646d963f0cc609a44818583120e3e94714853b1492291c5268a251bc2353c7158fb511e65fe462a8b2915c62da440a8811246220dc24882d311de080c12d88db0a9a0e6c4b19091082a117426f89ad0c360d4c1a6823d03e9160e42b8fb518a915362a68c5510862dc22a6c83910625d6a134c6370dda5a3a101c20326360e8ca4f92e504d2160c80b949729de52d42a6902b07225adc00f90d31a860e1c12795d12086508c29687b90f8a38aa2c1d4ef0a9a4b94101931b0746527ca5a82692056434ca26858328ca61bca114583a96a080c98d83a3293e09a42a6944d29de4b9481590d3126612c42f385830fee3e6a2c1cc710b064c6a2f3c20325ca4c6c1d1949f296a153407b944b0ca236fc32b85839c1a508a2a6c26904064c6c1d1949f296a4b941c894ef2772153412f85831266382cb764583a5b2405c90881f704be03dc2c1832d094a0da40698e0b00e620242fc8ff51159160e80693bb27ba20222a6c203292e1974c2245498cfe4a5226fc70112b509a6101931b075e08a2101cbb704060ebc5e84203976e080c1d1949e840752d4a778061040624ccab84203a9de0e4497294b500c2080c12f96eb01e64aec8d581db2bdd0996235846d003d097ea2690168407097c10194ef25ca52d4030826504d24b649ee822b0dc61794a328f0e84d353bc13484de84cb080c12f92e5296a018406d80f704c9137e61a94ef0bfa545c1c88c6728ca22b463080b719561bdc6f5950c84cb30d4a7785fd2a2e55241c8826928ca22b41329597016e08ac65583870dee11044858aa51bc245ca134c5e52e0e57ba132d4ef0bfa319ca3288ad016e318465586f72a19097ea77839125ca52d42378dbd20560e1c80b825f10de526212fd2092576246c1f896330e960a0a101d4b504be080c9f78c6e84074b94a5a94ef0722316459b8c2504be152461a902b21a6319c41998252a3e080cb5b8d43070e007c06d824f2ba214b46128c590c1e0994a8f8c250cc66094a5a839129de17fc79f858314aa179c65586e324c628bc26f8a348407309461a86632056434c030839118b22edc5798b39111a118ca268bff04ca1cbc2ff89a52a8a1294b008c77040633ec52b8a590d5a349c6848631240a02fc75b836884070e440ff820304d20da405f86311442289c4bd8a1106923a7c65c854c8a93152462c425f984a2cdc97294b518b2097c2a4d19b04cb3ed4627425f984a01845db8c350cc631846128c350a2a316463b85491b66097c1328d830f95152652e8a6314a6284c8a282690a9152d6a5a8bb70766304aa5ad31b296a0ecc60554b5a63620c41d98c0ea5cb4b94ba483b726354b965db83b717353cfe49989ab098e13140ec8813865a01ca34cc2a31235137e612868900c22edca778933118622f462c8c67106a20ccc128af316f22ce45178a331bc2286455288d707220e8c1d783b7293e2f445cd81db23563cfc63092b920562ffc00f8347069216f49f7951709be0e241c3824f2ba2133c84689430d324544409890a89bf0d1c61288c3117a316441a8af316f22ce4220890b102631dc8c7850d09bd3cfe46193fb1e7e31bc11592e4a7df53bc4348929122e53bc62c892910d211bc9f7949f28ca309458b87f9176e19b4a5a4b17925221a445685d7162d52d61d19038a8cb1fdcc294eaf925221a475752b9a5720ee42318dab1962511ea2381ad0031511eb4a81ad02bd39b64958e6ca8135354b1982a29b0b0cac6c2531da5060e1a94fc67b2959019e94f8067263937563fa80b680cf019c5f7866d11a2375446a87c50faa2e8c1c89446a63b2ef40338bef0cda3a3c5ea529f80ce2fbc33688cb20162fda80cc3990672398a7bec92910c6245c48a88230bba4ab279cc8611bcf468c2e28b769a571fe41978f9f116224cc83b4d0d88963ce2033c0670f8a234c4688391263a195c8d9867117e2379c5c34cad8dfa113c483406780ce2fc46568bf91a1a2ef44658a4117ed34366568bf900ce2fc468695b717da197469588d09a1b019c5f88bf51efa198498e88d480cf50246568bf9253e343433c9465296a2fb40338ac917ed019e6008bed06d62b2c5a888cb118e2ef45ff901900ce444aa5ad465263a32b45fc88d31a571f3c3eb8bfd1a562e8aa57c1db1266359aa53d13d1eed519633c94650722379c5c387c7076a0edc46588c917da2e8c5ff8d2b261551966568bf917aa519433c8cad17f2232ca538bbca95b0f0439554ab92661ccaa53c8d323aa1f5c5c38ba329430f0c39554438816430a94fd29f28121c3c326864f260e24ac4938bed17fa1f3ca218bd521622e1ca4ec3b51929510e4959435a7422fb2a04cf7d286a4c761cf931d17d94a7e32b86790cfa3df46c08b86a4cb4ab43918918995b49949c78f7d28122ff494f8c7f9b3e14a463f8caca53f19f45c383a5253d5026932938f1efa2fd474b8b870cea36029c7c52928114996932938f055e4c761b58399074a4c745de80ed170d47fe91b862d0c2a47fa9fec9292fb221a49fe8b0aa71f2fc432e8c8717d949965f8944317aa2fc432e914d1746375671c8dd5177945361248f15077e4a0a871d14d271d41a62ee86909ad706cc08146ff8dfe35aa80ccc0117aa2b2c5a88b1117da32cc0f04ecb9f562a946f08a5f0c8a) (ReplayFast.packedGroup 6 0x69c2948e0088bb043c12588ef0f6a527c9d087c5190e195c1cf8b330fc2198c33b9119292e5d2498d85ed0a9a179a0d3c607255614a47fe81a70e22434c3e0801e834f181c88f80f121a6069c3c041af821e092c47787b50e32527a0b4cc870495043e2fc963f0cd223bc599810f0122295c3da949f11aa05a410183a528460474ba441698bf258fc4778b3302d221a4a8b810f14ae1ed4a4f8fb511aa2344aa184910722080c1d2949708ba06bc3db88148bf323bc599810f14ae1ed4a4f893303a617e419788b70c0e1814a1188a311aa0e441cc84cd135608a2451c6570cc619dca4b97490e224bda2fcc8ef14ae080c46a85f90e2b1974a4b428783a624cc451860522e905a652b8b3302d258fc499895b115907d638a8d3a82d3295c59988ef162e05a4a8b89291f3e080c46a416991de05a46558b170e5e2354087809114ae23bc3da949f1666080c1d2832f2e9222c408e90770c1216dc7274169962e043c0488a5711de1ed4a4f8b33111a1ac446a8203074a0cbcba488b1023a17a4a1192d71f6a291c5948ae316d20022087ca570f6a2ccc47790d311ba58fc0fa8cab0d62242ca8b82872a6605a400f8e0d292e3b940878229284610642fe9465276222c46fa84b1257d38360b4801f1666295c72a41699666434c52b88dd2c7e2c5c477890b2a2e0a1c0fa8cab0dd21ac424787b5293e0c9c45885e925ae23541c88203074a0e641239749229e05a4a114b17966619843399497223e508a485c929162e242a143c8ef0f6a527c1a08b3314ae2374b1f81f51956434c374845527361ca41148aa515523b7452682872c7e2ccc4778203074a0cbcba488b101da17a48dc92d683eb2ccc52b88dd0f6a00340fa9497228a508c7068b3321a61ee42988582a28b1ed45998a5711ba00340fa949721a6447a0fac8ef2a2e58fca4f86611dca07d446a82292846080c1d280ed2e913b96477949f07323b927fac20311a5295e59988ef0ff2080c6ff47b5966623bc52b87b525023fd2893c841106e31527d8c5e10bb61a8a7cdceb5275203f47cd4e9f8ff209243de4e0d91de3fd23dacb3321a63a7ca4b80ff1c1a58fc38886551666434c74f949701fe295c3da87b707160e4446a88d32232195c33b87e10bce2eba706c8ef1666434c74f949701fe295c706824b1f6208a46ce8ff5a636080c88c4e0d94ae19cc59990d31d3e525c07f945f1c1a4c6a7d8ca570ce6388274fcb3321a6295c3318e9e9f371ef412890a09e1f21ac8214a5794ae508a782c6170d623c1431f4ee59c3658fa52bca5711de3b9410191c9292d295e59987f70a523acc78780ff14ad3c3e4778ee50a52080c32886791c2e58fa772cee528fa525a772cb331d6e0f0cba483911e253ade12493b10fee3e3c6a581b3003e434c17e975530d227b274fc8ef0a76235410182491d3e03cc98f8d9d08da08a41d5824a9d3f23bc101839116665d2402783b52992092a248c7ed175e23bca4f8b3311aa321caa1824b03ea0cbcb9f8933092138a6bfc98009beb2ccc19788b12a8a1f14401963f1f9e508a282c9290a0936ae5bf83bf16660cbc00680b71b9622c44998dab1bea382c7258655009e175429a829b0c125bac00e938a9beb58fcba48675077e2ccc6fa94230bfa375cb7582289b572ccc197800d16fe02dc6e5893311620efc6d58df52846489c8a785fd0482099400f80ed262137d6a4b88ef03ea545a6d5cdab1bea382e38d8717003d37d690c963f166623bc07d865511621754a9a825f04523d444778b330d8219a490391d52c5e3c5c7108db3293e5d2430786111536092ca4b8cab149a0cbc07b80b711a22dfc6f588b10bd21cd43718e4b28465fe47da8c529bd7003444585e30e2e19526e5c8af201a222a6d9c8ef1b07080cc284cb98bc622b2399c7c50e664ee24adc5f9292e23bc59986072846198c4998f9f040637d498d48dd9266434c930890a8bf32ccc499895b0a62242c52a8529284632e447785f9293e03d446e9748997323bc32786570cf65d2465c944b1a86233269dc473287932e64778d81293d256e5998a550caa41d432694230cf6256c07f8eb314af434c9d480fc94ab24cc38687111215256eba488ef11ba527a485d0d32ebe007a46ec3a51c4d17e6297853101fe5e7c07e45a5868616922f3c8ef2e9217b4298874b293e17e41c885e7035e0e7caa182431816205610a808c8e970f0c1a945f9ae9217b429494230a62193c46a8673188e1c442c145ed8ca2193407a927e835f2ccc3fc97490a9a14bc5b48ae316522234477839106a6527c1cf95431816033c0e780bd026a06bcb2981b102aa195c33d8cab0e8650f45fb80092a2e48b4b3445e79666160e767801e8a9b14bc2988ee488bb5d243e28b3308ba03d486993a90f7a090c44d445d91de527c3e28b33073e11746059517125221a47cf445dae920e44477949f0f8a2ccc1cf88cf2a86302c197845d1266221c248d1f5116d11766e58b33065e315446e845d1f62240a22ed4fb2c7e2da45718b29166622344778aa3155200245268cab0e6a34ec2f48415a1a622c21a9c0f71a9507d6b1f86c1021f38a433182692c7e236c0fa8aa515462aa46f08d4f149a38ac7da88f32c6a17b439a8f990a862b8c169849502de19144a6810f224d07d64778e290406198c134963f11b62ccc4838903108e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c87f47c188060fd403347b58e9a1fccbca8edb0cae5f923a6cdbf0cfa1d323c0cdbf0cfa14a43a6d1590fe603d432685e528d105a649181688e670a8c08b47159706363c5df46f39c1251e2345c6bd12cd182e387864d2efa182a30dc091273117e6185960e8bdf24546d782a285eb520c75d8daf003d092e3b584f31a264e32114d0af1729086699a8698838b4f4ca0b41698bde5ebc15141219ba63c5a08bd3971231043e08788ef022e360a004c6b70011045e30d963f0cd205a40908117049623bc17a9517001a32ac30d963f0d623884114868b2e920f2410c942300962ccc40181c5307a11e49b095b50bfa2a642b98de10a161494a5b9496838b045c12588ef038905a60908117049623bc30d963f1c4208a434597490432508c5998169038b321ca4f41698792012c401983d100e5fc400f83890bfa574428f85728243045c12588ef05ea545c0068cab0c3658fc3588e2104521a2cba483c90432508c59988030bf236b444681690cfa0484a4b81070dc618742fe88ad190e3a9c488949f16522da41c4800901b628bc8b94121822e092c47782f52a2e186cb1f8e2104522ccc10c9423021e3d441e4867d292e048464381c5293e54cc23c95de82d3045c12588ef05ea545c71082290d165d240b497b3293d1a2e08b8cc90495186e10c9423022e092c345867f0c351a2e47782f52a2e2ccc10c94231006249c3038f5f054622b4437801f022e092c3b381d10c37363cba445e7908e499a17ac2192846043c59988ef1b06200c2f386692c7e045c1258d8f2e9217e40878f511b5a23bc30d88d30f922ca45b482f507860f24a4f82292a96188c00a42f58432508c59985e70cd258fc3038657022e092c6c79749009615d432e9497200a1484283807100de043c47f82f5002608a4345813702723c7c3a691472e991a2e2f3865d292e195c08b824b1b1e5d2446d810f1ea223bc07b9113293d004e29085250096195c02081370272033c0e882151c1e004a30dc2192846045c1258b3311de0e441cf83ab293e174411445e7822e092c6c797490432508c0878b3311de234446a8c870f8a4ee41c883ab293e08a42e8963f1e4250aca4b45d18096201c303867f200a15d427080cf2ba204da248c3c303c50bd632b88ad116e15cc9af85e305fe004a134c71123dd0866336853b092107063d782f50f5506f6227976482df4c1c3264163a59623ca090c6ed0dca37ba08bc5f90bce58fc08b94232ff23f3a08bc10f0bf208643e493b911de179cb1f81170242385a08bc10f04324ee43e2816f292e17e459983bf04d2235428c98490452045c13296eb284e56f208bc2292e9217e410c87c918aa20e45b48b33021e4ee419787d70f8a05bca4b87152a1223bca8b853b0bce58fc6d69127111a024404985bd0bfa22c42f285df29f6058c0de81c1018a1744512898f15aa048c31a8cab20421a2c6f580db022d17462fc8b3311de2a645528f4924d20fdc2208a42837b179c2fc82190f9253ec62a883916d22ca438a950911de545c29d963f091e36b4893839b12c6280c30d8113037a25bc3798a99154a1742379ca25024618d481084f68c3714ec8938b33111a36b42fc82190f92315441c8b69128a28742f889630bce53ec38a810f28762ca4a8488ef2a2e58fc24787390e7a1bcc5238a4512de353c68d85d19e924af49db416383763e8c53a81df0d4a058c6558945259e174228cc67d009660f477081cf2162415400f42698bce19a4b1f42198bce384cb1f416f8bce58fc33088d10bce23bc38a951704d258fc330853b0bf2043c6d69127166622349dc87c9065e31545b488391f56386c5548391149a048410c83f711e205bc1798f99128a06ec50e84c30be216f4132421991de043c2f393b90bf21f2438a95172c7e386c1348c551f5604845518d4f16660cbc3e286372a1223cc35686b119560864458935f0c3a1464681888a8a3360f4bb58b7e843336b42fc87c918aa20e48938b690bce58fc38a950911de545c1348fab1546353c47986c7128a258c3588cab021e4ee470d8aa502422aa452689df1bc20e4459487c50cc22ccc2f485fd0c061cec0dd8733113e36ac13288a701b64f3432086452a66230c30d851922a20862090cb2f0242550a399c32f1f3e372c18584ca8e2b179cb1f810f166623bc00689291f1232ac3588715292e198437288d111aa4ee43998391065e17a42fe8735255a291c6a684c48e2b2ccc494871526ca2ccc49492ad12311c562f3963f11de003465586b11f122ccc494810f0e2a17a42eb92ad0f02525c391832710e222bc4018db28f031b8c31b8661020e1cd40d58a471a9e2354479839123191c562f3963f166624a408787332c661c8c70f94968bcf043c4778d83166624cc2fc832f1b0e508cbfc85e7236e5d222fcc10f2b35179e0ed8b331266043c2fc85e70f8a4ee43998d671f3e176418589131115179e2fc86e303b62ccc49988ef0e2a3e2465585e70c0e19fca0495170f022a4c86188d307ee0e4469b82028f032ccc4778d1b1206211c5448ff48e2b1c148d994968bf32ccc499810f2e0e508c7148ec68bcf508c3368491821e38a4468445d8bfe14120d7c9271ec2069e1518914821f06bcb1f810f049623bc3da949f1666321c9d0845d0cae1f14a1181a70e29103e207902712822aac0b889f4834f) (ReplayFast.packedGroup 6 0x42be6a788e1080223cc00688ef27c2353c470840111e6271c19d83ab2ce9408648b891508e20a8a7fecffd2042043a0fac1f511b940864dd8997924e265a808c86310493ff63be89bb124e2234006876f1432271c69188e10802265c4228dad187e2bac5f283990c2243ac8828cfd172e0b440ed928f0b56168431686932ada1b8c71e4ff38ffe3e7a7efc7ff065e0efc14d49bb801a353c4dd4fb193be3f7c40c8fb09f971a3430f81e92c893ec684683e08ee31dc451a4f6f908620fc62b4f4985a251147144de7af2a4f1257dc07f028d2ace4308de7104926f66a790c2937723bc3a18f16932f2a2c98792e9034d1e1641d8b748edf353c78b86b716c21b045b289c708020cec8ea8b410ede183c3128b5d06b648641cc8b4c8edf26f45a2833b08021adc8ea8b4116c21b045b289c71a46238451a876f01860d6c1af839903fe1e145a68b69243237545ae87970cba43523b7c8e1067628d403b807500a6277c3b789971376051c0f996448edf238419d8a35168a2bec5598055138e10044d38e291e063a441cc8b55169a1dbc4a3877723a63b6a3b7c76f0eea3b6e5b4947116d938a63c291d0937b1adc055807700ea014c4ef89c711c2100419d83af00a20d6c8bb952d018618940a38a35133226f40f94d89864e24cc0ed8f5709951bae038806d0dbd08f696c9211214904061b488cb0445018e11e800d0202018c8e48c37243236445ce423d801a3622080c00d020202dc8be800d0202318c03195dd001a08f437544b39bf6309a11ec00d047a12cc6c4cc5100c6385a259c063001a5814499832d116e181c7138c26847b00345f5810118c6018c3568c150816475470b8b9d18a2581411e81ff0f2e472461b87050cf619346c484e1113603d472996550cbe007cbe388d310b21f5c5dc423d8672003464f83591f4e3004a8488d50faa55ec57483d902b61974613801f24963f2c61b4101801a018c07d800d047a018c46584b317724464613810119ab472461b44b3801a232c5e991d5173a1b3cb0280630fea08743cb91c9186e4e3c33d92ab0a0108f6465823c84ef013c7f9423d801a56b4006806304ee2ee42598ebb047a0034031960512660cb445b86071953446461344b3801a018c6f68c6c84ef1fd400688c704ee31b46fa960521523ca461342778fea0f2c031800d039a0cbc11e96051266076c10e84cb0f2e4fcc13b423d801a03ee70b8c5080c7003446595a501f6232c03181890722003478f8fc104e6515cb44920304c903ee0318189001a232c1c88f1f04e65a2413288cb001a2f4c77297432d120e4403181891e3e09cc11e80fa84e7036400d95d1071108f600688cb17a63b9405b87070bae08f400688c71be903ee031809108c655dc00688cb17a63b94ba1818907221aac07d85b30bb601cc194821d30560e1432a83b12eba5632031c00d11962f4c7728391118e3754b4495a507622e748158063065e09dc13988b10b6e1b840c5818502fe130c13285d30bae1aaa139c8c711960034b448bd31dca018c19783911baa56941d88b9d205609dca928c51261e09cc7ba8e59071638a413294570bbe4302139c00d11962f4c7728dd507220ec45ce88c72d125694815806304ee3b6c3cb8217241217942ef85e30d5632a40a8969504e60e2213bc32f2c0a24ccc158f9f201a4822031c00d11962f4c1d88b9d2b4a5a247728dd5118e0e446fa960500c65c9a139c00d11962f4c7728391043a09cc13b8cd52c0a01cc0988df50966546a772c3af17713b865f583a31771018e031800d1db6581490c821d21520ca461b8293184e46cc12487d518c53b6e2dc84e9001a31bc6fa86e1065e062c0c284c304ca118c60090ef01ee146438b90d11ca53aee3f880b69c5300343348e21182a0d2c3348e131c2e38e433587c52b4a2ee45ce8463005a0cbc1f68c630f921f5462d8c27307a489c85482170579386e574957b003e119c7f584c08dcf1fe405b45eb8bd61b9c39a4df598da31bc41d8c6d1bea314470d8c5a9c3f16349da4e1b9c26385c77587c50fd2318c5dc88cb28de56926facdf518da31443348c6f1076316c60a8e210dd7232c5e941bf8dd606fa707c34712f538364d482109c0309241494df598a22324b448e169157062c0c388ab0b2a02f26f7d6b72d4a0e226f5c67b04d1374e5d58bc513c62fca679c01d19e536fe16f818700e536ce1df8b7f0712382c1328fb10ca90aae4338825055653826d6c6b7187d36ae30084ff0ae9360e7b7865909d21cd4ab491549a9b2aa45268aa51bc228947b786591aca47748b586152dca421a69dc5231cf134debb988b09a271d344124d0383a645d2679c8251052177c2cb4b1787da11dc23a801e94eb024c047872c94af3b5ca1c4a43a2aa5ac45174a1d819e02f2501d32d122927d65108ddd24c5263e97c8c3e92b7301c3588c12922731d4469490b81ee429495b82b9054a4f74a2985dd105523c643088249187034405e48a38efa41243e481cd18c5227e44f83030d4e1aa42ee801e913f05646794859812608fcaae441188220b448f348158cc66032403c7fb1a591d4623783c103b6522c26382dd26a10e9e29d866d28290c461d38311089a21643a847c18dca1bb480847b58a2a300a3a6ccbd267e22c2080c5290fe61efc73c81fb0e9a1ed483a865516de04040d987c11ee6)) (q (ReplayFast.packedGroup 6 0xcec9e3400383e6123c0bb81ff13be271c6a788e108020cec1a588f306ae000c36386bd02d63f5c16283dd072203bc220832f1326205461c86e7214a489c22e807f9856306cc338e2a8007353c470840111e616b40bb82d1004e1dbc4ef833b129a259c4b58999134e26fc3458cf904b63d2451a8003088a001400381e907b60f8422c8146800b05dc6a782d111c2100447985ad0ede009c4b589bf12ce269c4a6899913be0cec1088831054e02cc0a3807f03364342001c8e107ae000c03d8005164a084468b88310c851a2e0bb80271a9e238420088f30b5a0b443b7894d1332258c1ab81f313be0cec1a5893303b60b147a48625146a03bc6b3844122ee54b40f480b30d1a051c03d90c486af353c470840111e616b40f98177004e0bbc3b789c706760d2c59a89e3088a31043458c4d0b9618947a48357146a597490c952a8d170bbc4778d4f11c21004479872f2d6507ce1778b2b1a9e238420081f311e61b04ad4445d877e38020f9c68b08ba271c6a788e1080223cc16281f30e3f3f5c31241f392660d2c1c8966f03e603ba312c8e106761dbc0bb80271a9e100447985ad1e9228d44e39674858b05dc6a782d111c2100447985ad004e0bbc3b789c706762c1c1d7835b1fae4a3c31282c48d171f1485b89b716022e0422286e7171d11160bb8d4f05a2238420088f30b5a009c3b784450d15117638f8177004e0bbc3b78d4f11c2100447985ad05a220644db8b01171e117435e928f12ce082c22249b78f8a40b240ccebb016e4024087471f8bfe0244499817703fe353c470840107ae23cc356900d115a0cb443285e50bbe178c0878a3f0ebe1e5c039865709fa13fc684871f0d4a0284b4a86548e3f353c20088ef1bae4fe22c4c5ff29550d7e2ff85e511590b2e09881350cfe2cda0f9c32f04ca132c0e98a3d003e013cbaa4177938e0cec200835f004a0bbc3b789df1a9e238447985ad02ea07cc3be871f02ee25349478999146a20641ed83e1033602a48618146858b277c470833b146a014440c917682ef271c19d840106be353c47088f302ea277c16583e10152445c0cd86b7028e26543148cc70d82110441c82c50e3e07cc0bb8f0304321dbc477834b075e3a441cc80ef0ffe264c2c48b91172e4fe45c48ae92d42381400f45898882238447783d7136e20fc60a93e126262c542c4910f22a230148969692936f1b0422088e111de31446258b25221e454428193a7225a58924c9c34b075e03bc1cc8bdf17ae52bcb37483f865e2056499948a8ee300f400f471f938e0cec200835f1a9e238431288f283e7271c19d840106be353c47088f30c4a238419d8a351a9e043c40789c708020d7c47981750b5a05dc0128f0305de08643b789df06961c7c5948c5b251e0ebcaa182cb222e03bc88783e118a602a43bb87751292252c4cc89bf218607ca38fcd4f11c2100447981750b5a00943b789df0676210c8e9894d12d626644df82a70d6e1c7a0bbc9c7067610041af802505de1dbc6a788e1166a23cc2d6817502ee315c7b789630c4a030c3b8417785de10044e38f0307622e641cc8be71d22304419d835f1a9e238410c88ef11e60f5c1a59505017e0e44b5990c103b647146ea8c3302ee308c8a6881518bd05de0bb8ff685df46fc57d80271a9e20ec470840111e616b441f882f0ede277c4e3833b0b964ad44b58993136e26a4177871f06b60ebc108800703d25a0a38fcd4f11c2172c20088f313be0cec31280c3146a051c0cd871e95f7353c4708401043223cc2d6883f0ede277c4e3833b06963c0c1af8391075e00940ba80ef129a25ac4b38999137e18940618a350e3e11040f98b3d2b4a3e3c9298c6283e7115c22c81f31cb51c7e8bb952d15f607ca222cd4f11c2100447986bd0b5a1dbc4ef833b1f96425a10cc76f13be271c6a788e1080223bc19d800d04321c7c47985ad215e343c67e835b1fae0b444a6896b133226a44df93e1218220bc17780a9088a38a40a3444580fe1114868d16722ed43068618c409c531a3451a8ded1c510bbe470840106760f74b2282ef22cd42be470840111e623bc1d593e0a12f3d2451a4dad92564ba46d64ffd925621cc810471f93763ff438f8dad925640845458879003d1c7e20088e11a9e1c7c0068dac9ffb10044708d4f0e3e00347fe8dad9b5a23ca7fec9bb12564ba2537d7cd0d311c7e10c8401105e2bbc59a800d18820cec3b788e1106e3ec43088a3488bb1dbc6a788e1080223cc35e9097073508664dd800d0ede271c6a788e108020cec44688f30b5a08647fe880f1072043c22e8d0f06b63f5c1cd805f14de1c7c85790c3164142be470833b0c4a030c8bc8a348e3f20e42d688e10c4a1c7a22ec92706960e441d780ef065e1ffc22e88af10e2007c2399270a12f16b43b789df11c2100419d8fb11f9628d2578c3f10545086684b90af1a9e238420088f30b5a26ec493888d0ede277c4e3833b07563a4451a8d0f06b63f5c208928d03d6259c947880f15e21de440c810f07b60f8422084430152251c5968b0d10d21fc410c5097a15e353c470840111e616b44dd8927001a1dbc4ef833b159e2c546038a3521823ec46078825053a434484b83daa1a30cec47089df1376249c85790c1146a0a8c86889169f6323843bd88391f61434622091772a9a206460750c190c621a46078af11819) (ReplayFast.packedGroup 6 0x44044d88a5319f640e45ac86570cba31fc5ae431580f201dc03a805700a60154416975a85df19a45b2865d0cda2d749fb8b5885d3054410a88c916f10856465810e82a3054410a82e905de19743368b5d271e2d62177c21511a10ba67098b64842b08543f182c591962da210cc83b2eb5085610a82c516e90856174821902a2096c43088f105de08545b487972642436465e8823193a07ec2d8854f26da22c43a68e1b065a0aea177c8f105d22d240a8825b00f201dc03a805700a6015417790bd2eb50bbe430879721b232742a784bd0e990ba612d8ab1058a23c45ba42c591422d2210cd0fb04322dd43ef88d3075e0aae4648b488433054412d87e3042224bc85f8b54842321844128823115e22b42e282f90ba616bc198801f086601cc47e817f19d23ce20a8c07900ee01d402b805300aa0544bad82111192085685e8b488423015402b807500ee01e402981512eb62de410887f70f0908463e28ec716b107a632e8b5c82eb1f0ca24838a82a31fcc5ac87c50d020ebc95740d185d20c52059cc6f2b2e60c2002c21902ea23bc0688bd3000a02cc62d822711a657341c8925104ca3cba059c2171baa1e5c92882ef23aa393c5ce95c7244e42a41978e051be900160688bd32b5605d41618005186e226c0688bd3043236cc5f595a5240e235434d8c50800b07a40598c0101a22f4c0008a2f043205d4161863702a208443e2822718b61e5c274812d21de001461342118c6e2344ae68e2b224a57448888c2682a30b0c0a882150d4e1b8c108422791461f6c6364211a9fa02f20f4c17524a202cc0688bd304320b0c477958b0b1a07a46368df5058a5154aa683230556089c0398151042208543538705186e427c5ce83cb099600143a38ff7184d0aae5e9821d05be316c64695a507622b845ce41e98166562c2c6817524a203445e98219065e07a4036821d05be0aac62d801f1146224c7a6821bae5e234a0f4cbd302ea0b0c0398151042a47545ce81e911aa5694ae880bc842b0334ad5421183b20754628866b1739034610c8175058602cc47782150422087c10d958b18b616344d5807301a20544353818d02b607646fa88a311a108460ba821524a208641e282c311de08446fa82c528aa59cc2c689ab06d25a4406880728423084410c4215843205d44778215042307344658c6318b61f241084215842a37d41ab968505dd0d5e1ab842b1c090d5e70283292ac50bbeb21904528a90b16b2990e084332ee410c8c6d0fd242dc5e988cb230108665dc80b3180208644308825058a2f4c20190b712661f1479c42c58422232c82442199772318c3eb821082eb018c62d8175114608460f488d0840b074c3ab8201a61e55120f9c3c7110d07a60ad86690cda19c46288c272e122e720bac0632a8d04a63348c50816702ccb8f8e692e4a119c2c99454816723bc0ba812902ee581406b80b32e3a227a094c41b025105de2ca9767058505d66288df502ea316c4518e1282eb018c574957b016651542c68467276905ae1948072816739a434b4005986e198c6ea834b11a223546eb8f290faa5a24ad28b9d18da318c2aa883e8003271c10c82a7000a3b9487580b3138e100419d8219054e00145dc8b0702ee0804866834b08060bbc6368b3d004e1dbc50c8d2311c200040b589670c3e28d47d8928e82d71a24499834b0b561aec2d084b7075a1a4c31686e30cda5c1c61340018166271c200833b04320a9c0028bb9160e316c1a5840305de31b40bb81ff188a3aec000859d00c624cc41b879718d25a8457482c3003e140438597070759000610c82a7138e00145dc82ef08020cec772835b02ee433459e876f11c2009c4b58a6d12c6080486280c3146a000410340b384320a9c00289c708020cec772835b02ee2ee410090cd160e2cf401382ef0ede353c4708c1511e616b40ba928f01661de4b31400584320a9c1a5825b02d6001410296890c4900160b5825b04320a9c0bb80270ede277c6a788e108020cec1eb8c511a2e23cc16885ad129a3d244cc8a3503e6001400381e92d01081610c82ef054e31b4197816b02ee1dbc4ef88e106760d2c4998205076256945ce883f04ca110480691772a5a1b9c0f482c9188a050c162420584320a9c4e3840106760d6c1ab821905de0a9c636820518b61ffc200817703fe271c19d835b147a309c05f8933065e05ac12d80270ede277c69181db079652bc8068293088202148bb81b303d20b2409a82110cae19ec4d48ccd145225aa102c219054e1004470817703fe0bbc63689c706760d6c51e8c2707c202a405f8933065e05ac3b7820d040a1f841628445173a076c1e594af201a0a4c04281b31e5604d2222c219054e0bbc6368a3d184e1f8479843e1938e100419d835b04320bbc1538c6d13be23841ee8441295e0d5e0638b9c858b2cf401386e70ffe1fe46228c5b18c642b4895416b84320bbc1538c6d13be271c6a788e108020cec1a588f309ba05ac7eb8c5107ba0ec4b4495a5088220fc5ce42a79a9e2384162825b0b960a9a162cd4f11c2100400188f3138e0d2c83082c50e3d0a9e6a7800311c2100447985ad02ee0b44013876f13be0cec4a68f49133228d40f98459088e2c542228005000e1cc20f9cd4f11c21004479817713be45dca9681e90d1a0012059c177004e353c470840111e616b4168876f12c6))) (q (q (ReplayFast.packedGroup 6 0x4274683409d813a0ba410cc151168a08644018b550c0e0f845bc84450f9243ea1f0c00302a22d141f089f313e227bc76e8d4f1a362354469865709222df44938f5f08be0a8c5a88e890ebd12463e48b69012e2d3422590270f464834340445f924e06bc7b0886f0e650f8604b8b4d0006026c04c849f20a611042258b5116fa249c7b0941684332dd43e7845e83d30cbc10c409d82a22d140f48b75000623541f0809c88bf11145aa445d8bfe5512222c09727422d321f0c151168a0cbc339867516b22d0410cc3cb229d07a60018c94813b28f45b24089811201ca04bc00311aa07a404e8219012e2d540018151168a03dc90c8b611bd6451c371870f0e1a2df400f88e52d1a110486f97128433025c0a88b4516ca086432b86750ce619845a08b5909222d7204bc09704310eb60ed83bf0cfe2004888804b1fee42a40798dab00e6061c0c48a73003e17ec82a8508812f07a404b82e985d22d9204bc07500ee015403c805300ae0eb40a88b45077e3edc84a83e102a22d14797809716920e241c393a701fa03fc12291391682007c295864d0cf253445ac43e1875a000c0a88b4504ca32545ba87ff0b110eb602a805700ea01dc03c80532eb6000c1d68df321290eb60018151168a51645ba845d11a50ba60018e16855717841324097812e086600188d481570eec12494390ff64a0a04bc097013b19c45a0409783d205445a283bb0de60ba2001c151168a0e4410c8b6500062d541da839f16822d3404b86570cc219cc5ae81e316b1025e0018b55073e2d340a88b45012e2dd404e8b7d05562db404ac2490129027604b8b7500062d541d58b49073e2d3410c8b6500f201dc03a80570132014c04e805501562d74376873b148a346c1d682ab21290eb60a88b4500f201dc03a805700a60154a1c910f08822dc4162c8e3120d0aae0018b5507560eb45a440ab80062d541d58b49073e2d341da8b4104320e440a88b4500f201dc03a805700a6015496c8249212a23443ea942b16b1025e0018b5507562d241cf8b4d076a2d040a88b4500f201dc03a805700a6015404b82c516b9025e055800316aa0eac5a4839f169a08645b28099013a1bb439d8a4b07c2025a055c00316aa0e7c5a683ab169208645b28151168a01e403b807500ae0264029809d00aa02ac2228b5d0dca1cec5248de124ae036c6ce82aa888b000c5aa83ab16920e7c5a683b5168205445a2807900ee01d402b805300aa0b1696c82490557321484a400380062dd41628b79088a12dc155444584320ba63348b64858b000c5ba821916ca0b145a48399169a1174709409794f6284404b42c580062dd441d82c485572d341cc82aa812f025c8d3400384322d941748b4907622d041cc8b4d00062de422f8151168a0cbc1c8807900ee01d402b805300aa11145ac804b100e425475390fa888b2d947da90fa80070ba45a48399169a0ec45a0821916ca0e442228b7d11b6000c3768b5d243a1b045a8840109b9000e10c8b6505d22d241d88b4107322d342228b7d08be026404e80030e75117e0a88b450ce616ac4018b588007236c10c8b6507322d341d88b41091e0e440a88b4500f201dc03a805700a601545248a47148a37840018d1b16a2241c481802d243a117c84a8b5d13d619844c588d10f4202c22d5c151168a19843398b5d0a322d6226ec099013a23cc54d8a4d0cd21cf2222c151168a0cbc04c809d11fe24a472093e501561b8c1fb86b111be3bfc47942e982a22d14197839105d22d041d28b4d088a2db4124808b0ff234b49d8804e888b08645b28669075b3a9c16242e984322d940a88b4501da2d6403c807700ea015c029805511963ed4bad4219872205445a282e9169a0e641d2839f16922d045aa81db04320cbc49994af03e611041fb89ab085e10643028b79075a2df41f88765036e3d5c24643f18d5a3c344a043ad8c0a24cc1f884730a0a007a10ccb7500f201dc03a805700a601544648b7911960862174c2e9075a2d041d883b516922d5426e8151168a01e403b807500ae014c02a844511a2168484a87c905891686435808a8b3b1ffc72f444582a22d141978a8916b2013c4688151168a1f143ea8e5d16d90eb61748391075a2d241d58b55088a13765ba84b788ba234204bc84702a22d1404b809d109a2db412487c31b52142c3fd854b16b111760a88b450fb61f3c76d444587220ba41d68b4907562d540a88b45065e24cca5782651e4640321f0c7db05890eb60a88b450de62d7403c807700ea015c029805511965d6c1d691b30f8a1f6c2e88b74875b2d64177c7e11c550ba61c88151168a0ba45aa83b5073e0eac5a08b4d16921bcc0f442e985d219b45ac42e982a22d141748b4d07320e945a480ed16810ba632e8b5d02a22d143388b410096466a0a8c07500ee015403c805300ae054484a87d711a20ba41db8b4107662d541d18b4d075e0bbc5a44315992a4252174c07500ee015403c805300ae05446e3909482a30ba45a4831516f2015403c805700ee014c03a815116e220c45b483af105e2dd41d6911916b10eb670b8b6523aa47245a08b5d06af47348699158862b0ba45a483af06ae1f1402a807900ae01dc029807502a22dc4463975b062a467c105876d16ea26c43fb8a5319f62d621abc3af00aa01e402b807700a601d40a88b71118e5d6c10587e30eda) (ReplayFast.packedGroup 6 0x2cd464a8399073e0e8c1d28b09162a2c1458080ed1e522c62208c2d3161a104458083a51be62ca4155c8cb055510461698b0d08222c9470b8399073e0e8c5848b15160a03b44658b191f6a2ca2208c2d3161a087c01b8035082212dc3e287d70f922c14594854b0b120df476e8aa5118e22b4b948b388b13110422594af1629152e58683990c8512de10f8037006a12dc4eb93471622234c1c88399073e0e8c5848b15160a106471644b7843e00dc019803912aa29846d887b11652211c45988ad061e1ffc58283a304dd1046169821f0bd218143038b190faa10445868037006a275c9a38b112742234c58a83990746076c9e68b091ba22c12208c7d5006600e4508866d0a950f86386914685a70b4c58c87d508222342169c411013e2c7416980f70cfa162409383e11a7a2c1464c81d1096e007a305c3c31c111626169809f163a19f464b85250b122c141e193a704ca078a2c4c41105a6027c58e8d3d07220ecc85282651629104620886691649104616984110cae027c58e80f7024e1624134801e8b130b4c32b841107c212de46987c50f9e1f5c59a983d160910463368b1887c30e4404f8b1d01ee087c09383e103a21c4409c87670ab2194a1f0c09f163a03dc10f801f07c2405c6e4948d05f6522a1f0c265010a2c5496c858885a72c0412ec25d05574754584425d8ce23a9c1f0421f84ba2c241f08411055610441698931043d104625b82d3166a24cc20844b784ba2c243e483e085a72c5412e8b09013e2c7416987c91be60e441da83b3073e2c045828b0d0de610467098b2485a709741f08b0884bb097459e82d30f9e2cd44938929164a029458a42d385a6338c58a42d384ba2cf44948b3512560aae7758b2484bb027c58e825d11a623441c883ab07620e6432b8b1516022c3485290b10556325a12ec25d14ca3b6447f809f163a1f143e787d50fae1f2459a8b19160a2ca446391d50c162c044998679162a0eaca508fae84bb23fc04f8b1d006e2ab401c8d7b096e2cc459a86451a9e271c16987c50faa1f5c3e48b19160a2ca44638b3900022c443238b151272102c20890c30f662c84423870504b9191e59a88ff1266182a169c0030c8a271c6a78d23096e2cd401c80371af62ab46d896fd165222e445f88c71672172c2088b1512662c9433486c111e618b416992908823000c45c85cb0756486c20886c88c8b12dc59a809f163a00dc01c864511a623446d883ab07620e641d7865716522c545808b0d160a1ffca568519237119164e984b7166a00e401b8d7b166223fc04f8b1d0f8a1f543eb87c916322c1459488c723aa2c0433e860b126640143038b150a4a501c1d5801f04d23eba305d1d516022c9449c8e170a3216b61cc8b0c896f00dc01c87cf1e1110ee41282b90875087e41d8b38813f12dc59e860b013e2c843e787c9166a2ca42d68b39043e237c01c892712522c9458a86610dca3c14321c8cb1611087e2d68b390c161f2459487d7160a1f5458c87cf166a12dc59e809f16423cb446f86370cba1e2c35b8a2f1a46353c75f84e90f2e087c5848e6b1d0a000458a8b0116223e7c197846903d221bc1129208896f182c04f8b210c2e00d401c86f70c8e28bc6918d4f0f922ca44658b09096e197447286b711aa2b54312c35511e512de4638b38813f12dc592866111a212dc5928661001a2cf401c80350dda19147538b29006e28cc5308d7b16623784552809f166a2ba479687d50fae2c6458288cb16122354335902907220e645808b15161a012c19781e904ca3f7cc1e81f7003e073c0798f4d1f7a061c13945ad8b5a182e31b97de8b5b1f2487e44b7896e2cd48178b190cba46cc46a87d70f922c145948a3d0b57232c58a858987562c2225bc6370f9e5f7a04fc0370072213404f87b287c3232c59443738fee2b1218ac65d17b50ba632b8d3f28d508660018ddd22e6039468d88f5120e3e941b9911a82a32c9c4768c4282971974587409d9b322f1a04cc2b9056205540a5858b00e5025e0478091162e4bd203cc38f07120f0c7c840778c2a03944fa4075839e4d1480d4057a696208a02ace112f2d014e465866680931c8ca5440238006008c4af804880070ba402a805700ea01dc03c805304325d6c18a87db16ea1f845ac8151168a000c51e8b548007015402b807500ee01e402982192eb60c543f08b590fb62dd430387c507c2000c5be89271159000e25b8b7900aa015c03a807700f2014c10c975b062a1f245b687e116b202741158097169a000c04c844b11b627cc4f78edd1a360df446a8de501b61b8c31d80f116b912de02a805700ea01dc03c805304325d6c18a87e116b21f6c5ba860702a22d143e2892d147a2d5445683e180aa015c03a807700f2014c10c975b062a1f6c5ba87c916da211c434886116fa0f845b843158006234a10cc00300f201dc03a805700a6015410c8b75062a08645ba8003096e37f45ac44b791962d2425b91d5168112de3c084b684330ba40a88b450ffe027404b800300f201dc03a805700a601548e488d516ba19b43388b59168240142949095043213761978a890612158224fc5ff201e1d7a04ec09d16b2000c713409b9256182a04cc097169a000c04d80990896127a04ec151168a02745b68d0b096f2d7400191c88923434c6cd801e888b036c07843e1812e2d34001844b2e26)) (q (ReplayFast.packedGroup 6 0x3b419983c706f623241be860108220b4c1868e990b6619fc0ed94cf0ece01c421584bd0ad61a84150872d026a07f44309033003a4e020fec36527be4d7c29187b703fa033a215c0371bfd10461e3830d11920df430081db0cfe1d9c01b8419098e119c00f85e506ff37fc456437d8cfe26ac1bd81db006e03b41e383330c0e4a5416986df1196034c1bf437b86fa5c241bd437f86d204d4a1094db07e50df61e387070e16007c186837b806e03b4199d1c9175237b4619430d8c0e3622137d231276d00de01b83a304de2f7c3349241297509be01b83a304de24cc5f388c9061a2fa2137c003006600dc1d1867f11922fa41378beb11b60f1c0ed8ac702120dec371833317ce181c94a825f062a0df426684c7065a1104b02890717ba0024551437d8d5a0fdc78388471e4612f2199c0370fd222341bd86e3074609bc5f583c70cfe23245f481db01da0ccc1fb89ab083210ac30087690d5a16cc7838847109a212c5f18be511a2209c18a8b7722390cce8038333098e128c0db929b0bae1c1c375876886f700dc1d188c917d25c1c1868be684df00dc1d1867f1192076c07683c7001a24ac18c8be70fd20dec9ba87630c0226ac137437b8e1e520218cc92b03b62bc4b8342d38cfe076c49994d51b12131c12f82a32ab606dc396426f8dd60cca01bc0ed006e195c3348bad11920f1c32e8ba904be2d3c4658bae84bf181ca6a8d8904331c34388801e806f03b431e837b01da232c5d7826f17420df418c8a2f154623443e287db176a08645d588df006d08660768baf0fb62ed4169800d04be236c5dc403781da00dc5d4821903ee01945dc836fa4c60dbc92d421981da0f1c1b480bf27fa2b545dc82191441097e076825e843300cc55f8ba92972137c10c86e30dda5c245d6425f975e1f6c5da810f0f0e1dfc12f92c929722e8c1a08dda86330df40768baf174204241bf800d1772236c18c883b176a043c86d92c92972578c5d14319975e23bc18c437d81da0df45d7437f800600cc55f8bab107600221bdc0ed11962ebc1bd837d9d4e2ec21bdc0ed04de232c1e3837b11922edc1b4810105b60df40068bb9175e234407687c50fb639e45da850b0a5207cc5d48bad0dda1b043c38a4286fb000c01980ed175e2afc0848bab10762ed400481f3145e2eb446887c5277239e474b850b296e2ea21bdc8cb01da033c46887c51a764ee2137c8cb01da10bc5db89ab25522ecc13788d086332d3c169c6ad0d822eb4155c1db0a9109be5d787c50fb64ee45da88610c0612f212fcbaf0fb64ee486d8bb4813f391400f408b9dae0e1a019c25f160219c40198dbb162900ce01982ab165100ce0198b3504be2c043388ef08067097c5808671013e2c140198b2d05562ca41378b2523aa23547da8b09074a2c6458682492762022a166c3bf1f6d0aae12f82ab160109be12f8b010ce2027c5828033165a2ca48ea88d111aa2c243f083a516322c342d08a8884db1c44869425f813e2c140198b2d04be2cd47948b1900722c74bef91c90fb62ca41368b1528e2152a136c3ab0c85097e04f8b0504be2c6433688d511a21f8459485ab00662cb42a587f904924a042aa931f21a5097e0198b2d013e2c143fc803900962c748e4825f162a03b41978b091cba16b212fc033165a1fe41d5839f16122c341248d9d307a4ec4b5241e38a5219e42b9409f84be2c04338809f0fc62ca40f188d484bf027c3f68b190fc62ca43f48b3503c600cc5968e9723922c7212ed02b043f434ca0e41e3875e190a04fd7df00662cb446983a3076e0ebc1d98b0d16022c2458a80f704be4b640498531049e428488596ec80fb14a48ac87f310fa1efca209782809319ecbeb804880731fec01bc5290cfa17b201ac92b108a1d42019c21f013e2c7401b803905a62cf40f1888d04ba2c04221848f06fe2cc43b986450c8e2c340198b05079600d44eb8a610f661ebc03dc8470f8a3e7a01acb0d043e027c58e8037006a3ebc1bd8b0906821044588403380fa00dc019807b006a1f5cb7e8a65136a3b64137826d059a0c644e089e706fa0dec1a084608c8f0f0423790a48c8b027c58e8645160a0e8c1d78b0d1e662c22322c09f163a087c1bf8645161a0e6458488c91196043c59c464581ee1914720444384ba2c041698b3d013e2c7410f8b1508860e7c1d98b0d160a523c5929431163212de3ea8fce8887110c70b8b2488872c5412e8b0103c6027c58e82d3167a087c01b803500721c3ca47845f161a2c442218e71096e275c59c8a61246a337c4238b310ee61eca25bc035006e0df476e89f313a6353c58a89b3190e0fec3568657139a126a1bfc863096d078e1698b3d013e2c7459a87cf03c62c04a4e8b1511a632141d28675161a49b459241e385a62cf404f8b1d03c62c149c983af07660e8c5848b151e662c320f1cb3506fe2c643e781e28b13245448b954d0e45078e04f8b1d0cfa0b4c59e821f11a60e442c48b0d01ee523c32781e30c8b2dfc391458991a64e841cc8b1501da2c221bfcb3505a62cf410f809f163a3bdc592948f161a32541c88b350f9e027c58e82d3167a087c01b803907320e7c5848b1508222c441a0837f1df61ec45988847096f4bb4956891686ff2cd41698b3d043e027c58e8037006a299476c837f08823bdc6b88b2488231064bb093cf0e450b4e1698b0d0822) (q (ReplayFast.packedGroup 6 0x353608b886315f6245269fc86310452daeb6c8b6a937317fc30289332e7626ac6e881a903b202144dc4d3ba01e007a684c6791a111d3647888610e99343e1d98dc69a1b076c1de841908c6131c499935c9a1314a43fb8eb3255603f43284d03972a50c460f450590f61c8a252c47108e6007c252850499f311c4239801f124e21bc81046b58af21ad4349474f877218142ff82651e7d10bead7884711fe24bc67c842f1a1a076c3a78cf3045a340cb6f83911a113436ad7892f108e23fc88a8d0d1a1e231c9dc4d0f91fe384c88a442fab5e211c47f842f0866107c8c885b70db25b5c7929115065e595a67cd5af125e211c47e84331a1e0cbc459860519f1343ead7892f11fe23f4217841f23225b5cb2b911503b61d3c89f4cf9ab5e23fc88a892f108e33e4b6f8d0d865e22bc7e487ff287e3ed4a1d4cf9ab5e24bc12d88fd085e107c8c88cf92dad342688c943e9a0f44fc5414d038c0e4d6c94a474fab5e211c6818f770e9e364a681c6572b5e211c541860526ae1a3c79287c523220cbc73396de99e70cbc78c4ce9947628645128a471c65331e5d88fab17652d265a48826997f0ae47d4901d19e5328e5e680c7172d03a6bc080e896e701c45b94c99803e1c340ee4c7d904a4cfc4594b7d83a203cc09c4b79803e17fc386961296eb006c44d49819caa434c65f801e82f70ce4225817a8d8f04fc06586c713012dc64fb8e56822f3d849b28723022d2db68fc8e6a96d351b43914b6596d22d9448f4b6990fa21fc015801e96cb27ac2988659a922195229ec65922aa359429e931896c324649a093728387184454c8a93153628944fb8a4d0c5e1a5477481c30152032a5aec6e91a3627dc4838fa51b861a540cd894296b3218408746979782031c5c541458152059c0a24147828e265434b4b55818e00225a8c6af2a6125ae552896b15512d3e0aa83ee969b32b47d286969693164c00f45c38b861a04b8a4213a162325c371850b0426240a5a2c5e107162d060db8084967b17046264b3982fa511a1b8c0a714ba0dc46d84b3588e60892598cc11073e2f9a597d08120ba3002596c8030c0615d2595cc8d18992ca629385fd0ae52c9e14b82db05312c963e48c2c9633232c61d4b1581ee30a432e8b151266301c58c8bab078617447108bc49633575c6144b1581ee30a432e8b1518762c64590cbab23920ebc58ec8cb17892c6607b8c2907860eb42e88c072b6e2f1258ac77d24822eac303867f0096200c802983d0aea0a84270962a8ba3200c2e84b1197561f8c46888d3236619b41d18c1918524fdc5ee4b0f91923a92586d7f117b92c264648bc4960f55142ff86051a06007a4b5ca251bc225aa582c467261d2c069a0861c95f7245c834882295e320bc6214ae18126023c08342398d1626b411c4ac183a24d140994aad943228ba541c433158125963fb8607115908be117896494f706dc9954a6d81fa4ada532c09310de5e92525c4412ba528a623c97c11b4d17062e08c328947128ca7447d9982e1f6461749f5913604ca4f5c47f1f1527a63eb8ba693cf39548699335003d278eb708bd291b319cc46c49d7a3b623624dac9b5003d27365ca8665185d26fe8d08302936f3a9c59749b588ee5b224d4cbcd07322f924d3c159011e0bb41f796c9115610fa4cecc5b044e234a1e6c13502660a041e649999be6318a4c5c15907de0bb42c68a8d115601ca4bbd66f11a925ce06b86a892df20e441b864292d729346c149678bb22a0a4b2c6bb0d15258e74d8c2e92bf2f0c30b8bc492ab0e4c40a8edd1125253e34d8642914733ec16888a2929b2b5c61a80151785252e3b592c280674f3426240038066000c686494980663532004c033000600224a3c033000644c24a2c003006647fa228c033000611420b9c00302e5173e00180330b9d250e019800313d10786019800303c10a160198003050924fe0198d5e8cb7000c32d4207800600cc10341618066000c0b048e18066000c8fe40158066000c00a44178006105a040c03300060202451c0032ae50e6e001839a849b000c12648a1806641fa449c03300064882425c0332965116e001845a8e07000c01987029063000c0198976903300cc001908c902b000c01991568fbf00cc0018fe28f83000c9db478b8066000c991461f8066187a3c3c033252d00be0198003005d0826019800304111e160198003231d1dbe001803321451d1e019800322a11cce001803321211cc6019899c8e3f00cc84546eb8066000c83d46c98066252a005c03300151b1e01989488d7b00cc4a146bb8066251a34dc033127d1a5e019800319451a2e019800312e51a06001803312dd199e0198003129d017e001805e8ca7000c4b3464580062512321c00312c518f601990868b5b000c01989648b574c3c411454b98121f0460245498bca1cb2230c00300662b5c5e18ba9180a30d41428bda88875f448598bae885731f446944118cfe60821bec38b1ad60e1a1bdc86325de3e5434c4319acca318a160c8030ad5097e3fd82c083fb19f412f415182a24dfa01bc1fd0cfa00dc07688cb30a237fc63f409f92524d9404f42239c5e088a0fec03703fa0c64644436585f2408a18cc0ed078e0c64199430d8cba30ca169c8d723b62ed481c8c5683fb07f401b8c8883fb00dc07681fd12660cca137c0030cba387413741fd806e) (ReplayFast.packedGroup 6 0x31043038c190cda28c49ab4e8588ca47ea714c82d219d2c664638c8d187512c64959020895f12bc58c8c41096216845e28c95187a38a4ba18bdd11a61f9c60c9159066e30a258cc5a1178a0cbc3038bab233a3062258c4af0b422f14258832f0c0e2eac22190b6895f2c6425784b1a282234a257d0cb095e0bf42588e8705463a12743cb19188223bc25782fd096211042d08bc5188a4e1c7148c95187a5d0c5ee8e87154a3b74a8088d5161a036c32b82190c9d3a1e48386e31d0b37e43b34e29988237b45d54b2180023a1a58ccb1905fa0864614832f175616845e28b21217a30ea700d35b11f92c661978bab095e12c42d08bc5238e1d9a2d0ce850de638045ee88d316323a24620832f1d4a16847144e019d0a1bcc1b58e0111a93be661d8ee98f9230f276dc6f311a53aee19783c509892c665d587e316313aceaa28c409d4b1f147448fa118813a6e49590251516408443e801e9d132c3c58c4e859192310a738c2190cbd396e37988d496231bcc46a8669162230e2704c6011d311bce06a86f317ba0e7c1d28c07171e00dc7008c191196402c61d46f39cb603547048b110de62c62733cb3723352c4632e866d0ce230a460c829f171d1bce7048e5b01aa1bcc1db8bab10763104499832f0e9e23443e287c9116a168461e46f39c12396c06a8b8f16222e3c7048e5b01aa0e4437980ed1cce30a2704ce5b01aa0e4460383b3076a2eac5c78e091852232c61d883b18821744733c2ef1831396e61c8e5b1756399c8338c3a9ccf232c06a4e5b81aa2c6406a83910efa229c3f087c92282306461e8e5b1d6e2f7272dc39f074a301c0768b8e914f384c61c43519f46229a06acbc507622e3c1cc8bdd075e2eac1d58c0701aa03dc5bf83511c8b08648a34351987219a470987c50e9630f464287d51882146460c40d587322f741d78bab0756301c614865d1c8a30e41a88c3d005a2fcc0008aa311a21f149f18da901aa3112722cc290cba0ec45c7839917ba0ebc5d583ab180e391462088d1190a4504a388c3c9c8b20fc197893304ca3cb48064e2f865e221a1a8c89918520e645ee83af17560eac60388ef18721d0c1a88c3f1f121dcc6978a99154a20bc47995fd18820fdc622832f12524f921a8cc290cba0e641d588ef101e38bc9c38c8506a138be61c8c290cba0eac6038e2f1bc234bc4688c850f3a310431f8f7d20b538be407865d07320eac54c8aa511e60d541a69237144225ec4688c850f360d447698c449a5f28944d0834f246d2cbe61491c907562c72586d1c9185125466148951116e22b417f85e5003e06dc59782a310d230e46388c3d11a21f5c5d5832f180e40a46648c87178a2c345c74b2f92a222dc45682ff0bca007c0d581b70dc6211c6228f0707ee2cbc603840b16392cbea1284c692a31f143fe8e2b183122966228927022d0b96151893c853f4fdc01b426796720fb20cec5e5049221dc14f838e8323231c8a0404980920eac66788d511a637b461e87e71756306432e91d5185200e45c74049809231141eb8b2f091e448c0b68e8d07f20eac8418d73028e1264175849b032e02940b3d1c9128d051e1fc833b13e627c44e489df06b60f6cadc82f1033a02a40b3814682db0fe419d83ab154a2a8c55589c913be2564748835b11a60f6cadc849b080e1264133816d05ca064405488a4809331041d58049014a30e4493870f054630a446a88d30cc61f1460c8e2f0c0e0c941b98bab09431f5c61e4049988212840dd83ab11aa234c32b80a50f8a30e449387670c0e30643ea87ed0cc619dc61e8bab185201245c744a187f20eac46987c512a233dc621800113e212841878e2f1852475470b8b8f1872249ca4749518756234c5ee895113e200046218d2f187a1f248674e2f875640a446a8c390cae198c332892718322e3c3038e43116a21c4151934f003d38b68ea8b8e99ef496467b89ea89bb19ec4778adb11aa234c33687c51832012c01c8c3d0f9e1f246208c3b0c0e40146d585251c5a3114717801f307a2f747198c0709ba07a2719c00313923b742128623112538be33d871101ea07443b0813303121b7a716c607124e1c3ca3d8e3d03a2007a1abce0911a60d5c5d580391c5330f446587c918750d5e4698e7b1bda1f5c61d8c4106ae30f270dc0f725b2405c1de86f3024e2eac04287d7239a30f2704c39107660e7c5d586f317b9381683a8c189c0319b43388c19006e2e3a6f5c00d1bcf4e845ee88d111a60e441d583b5178a2e3c379865d185137568be800d21953746631800d18792bf661d800d18b5243e9e690a901120fca2a7c3cb019a04c21cec8cb0fe6379c2a78afd03663fec239890f073937268ea8b849b3f57cc46a490f8fe6153c57e8473035206cc4878de7001a00e40258c7919121fccb36867f1b5604cc0c48f368a9f232cbe693cb08e606a40d987f30f72148ca5182431b3e379c0068dc918f2231c6e884ff0a9e15441e680cd0dbe1d846444dd1a9461fccbe693cb036606a42398d9f1b9231e4025879704ea37e409c4dc988e60e76af9839d11a936ee86993209b6732f415e4db1842e1fd499c4d9b836a4a926c9c7d51df1360e434917a9b031dac6d881c104711f0686d810e8e3f2f8c46589b68b4f236c5248a99154a3e1c39a88f30e3e169c3e04d6b97d236045cd4d65917e34026afd3731c81))))) (q (q (q (ReplayFast.packedGroup 6 0x152461d847f17ba0264603839f0b431f8471b45498132301c23f8bdd08f62fcc18382fd2642553461e8c3f0ee6152460c85151ece2eac3ff88ae8a93181c3fe88b485ff06741838093036e021c04c8c070e5a0bfc2ce8c3b0a922fcc0248b1c8b3b1f8c3e487e1175630f4a0c8c188a9302646038c450dc606740db80930e5a0bfc2ce8c4308ea2f742209385120e2a9455589591392168460c87d50a9116860ce81b701261cb417f87c505fa021c943459d8f8a021c463932d1df10bfe13682ff17b909b604c8c07060e11d45f98049178a4b640f28b8e833b06dc0438099180e0a8c10c8b63091617840ce8c4104da30ec26e859d1cf62eaa2cec0991bce301a26ec7e30f922eac74f8c3c84db02645978c06833b021c44680d511a61fa48a087cf17565d0c61e40d58132301c37983ab1612310a043c5e50db6021c62282a310e221ec6208c3f15e238a46204087810e03545d5419197561f8c86740d58132301c1d988d30fd21f8c3eb8c41187630f41368b2e810f0264603808717ba2d9c1cf82ff01aa067462188c7032230ec4308ee8833b1b8c4238099180e24245558959154a27242d08c3d10c216748a040d581aa021c5ee86e3108e02646038b6712122a9417f8aab12b227242f28c3f0f4a067426e8c43195616763cc8549873e2b6c3be8b1d03c3102c0f083392b9d137604c8c070dc6231c4648c3b22822f143b6886d20f2086444c42ff81324e84603419d8132301c47f8c3d1102222c17f93a10faa361c60c408791fe17942ce8c430de6234c3e288d50cae067426e8087187a4d7c44587c90faa152461d8c1929124d34303864b01fa13ec2b540878492021c869419d8b42067461e45a18de602646038c950f92310461d886704322cba2cec4bd11a6231c61d87c90fc2472461e8c1928fa30a226ec8812bca45047268a74897b026460382e987562c220c8c19111a5035606a892d18861bcc46982e918761f2436e42e9925a310c37988d511a602646038b2f043221b461e87d50fae30645d58671171e0d5c26e8bc481ab24342f28099180e03546148a750a9222248e4839f07660ed425e40d58132301c10c83090bbe4e844698bdd07220ed41c680f7171d02662d08bc501320ba462080d5086216744988c430de6234c3f48bab23aa47245c784dd18511b6e1858ef28b3b0ba42ce809901aa17942d08bc50db630a453a8549111247241cc83af076212f65ee8bab097a2e3a36dc6db05d2035404c821906120bfc2ef8fc709951b6e174859d013203542f285a1178a076c0e98b8f0a9248241d888d30bbf31043f487e70f9e2eac60c8d0b1879167606a82e91882026447f82a310f630fc4178dd525f103562d08bc50b3a31142ef80d50732310c78e8bdc8bef0f046f7459d8b3a310c37985df85d2310464a8f29239230f460c9075185116762d08bc50b3a076c716459d92620ba462080990b4216746e9841f118e23f461d8f77105a30fc9f686330bbe3a122cec5a1178a167436d8e2c8b3b16744988df90ec5167649888ff05d202642d08bc507320ebc1d88bdd17562e3ca6686db15061d942fb801f04ca222425ec249263d10c618581b70bca007a174c933013216845e2859d183228f45d583af107e1f5c61e90d303a610c4b8382e911a910c62188c430b3a306451e8bab107e1f5c61e87e318761f1425e86ad0c0e24cc52a8950907f16845e2859d183228f485b8baa897b167460c860712663a645c785a123aa2f12218c5a1178a167460c8a3d17560ebc303893308623a645c786712072433a218c5a1178a167460c8a3d17560ebc303893301323ddc218832d116e1f1446b86710cba2e3c61481db2e1212f4264459d8b3a22a46218b19126616845e28399075e0ec45ee8bab171e20fc0ed86db04ca4cdc4c74b1993ca30ea4c7c9331fd22a0a454cc3b0fc23b6a36ecb59187916764998099108e16845e2859d0f8a1fb43ea8bab187a0cbc43488c721a622dc6228c4303a60a1c3798bf300022a8c46a90270cee11046b38b8e8b3b3b6c8654587865e167225ec30b0431117619c922486ff02244114099897a310c76d85a1178a0264620837f0c0e306422e87ed175652bc7ec8b8e86ff026462084bd18861bcc499837e897b117404c8c41097a161c25e8099095e310225ec099188224cc2d08bc508661b6430284bd11661f1419784bb17561da41d78f2a8b0f18144999357150622a4b1d44af9266380204cc099131e12bc8654099895e310c498888d08ba16845e288c72282408462280991ba63f1c0b58071104a2ddc72c8fa717b902662578c431262107c1ec8b5681130adc1588099003e161c9b48088895f1bcc58c44a7987a091c5d5416b926210cc82c84c503b205aa22ec5a1178a129c06a8399075e0ec46218bdd17562e3c498826508ba310436d84af0bee2a0a36dc9310db63ddc36c84310db912be0ed8e990ed2306432b8ef488bb0cbc22e44a7888216845e2872f096231142538c43270e12bc58c8c410bfe181c1328e8518322f745f98f550002274c5519019244a235433189469633223458c44af895e310458ccc95187a310446987e7228230648ac8b0c895f12bcaa244a7895e2c647598b19095e129c4468931192a30f44698ded11aa1f9c8a08bab1832456478c95f2894f24c421984a70db237e43b44b199632) (ReplayFast.packedGroup 6 0x309219bc00d1ab232c41fa93b517a20adc2d991d50d562e6c70595d1186a0cdc5f444c18b2a34cc41f81b51e790b062608867001a356441688d51ab63a1465882c111a1219e05e800d1ab220fc7428d3310ce0fd415b8e0a90cf30d40068d59017a20fc7428cb123920b04ab7483fa43e34ca416c00d1ab206243738d33003632c474284310e0e3a72373d0851ab22354ab782c1019e2e6c6b583b51826118c65842c19ab22f441d58e390732304c0778be9005a0b0463087cf18d513060068d590d52163444f93cd2342304c7108bd0871b31bca8f8ae9270d0b0645c8d59270e04bc987882d286504be8878c61011e11dc0ac84c107de2a3417686e30e1606d47058c71131622ac61a8e4f00e616e42db812f239245541c88a33071a29841158823108e1eca097c6e70a16293c56e82c10ade02f40978682905b0adc23a96e88fbb2e6c60983b51e2630d23ecc8691d3d157e438801e830b012c401800d0c0e19fc15187670ebe15d40c285b90dbd1226338862d0c5e0314470438597124fa43328d3881171f143eb8ba5307a012c220867f0cfa195c5a3808b17da11e460a85fd1812152c60287c5070a142c3d0856f121213a45528a25118e49521c2cc1519a234640248ae9273d022e4658bbf0f8a60f433f8c090cae0f5c244808b1c2d09ce33e8c050c1e19fc604854b0f8a0f0c3848c0d11962efc0488273088227ac23b8c1517da239c68c87a10f3a10d2139c3c30711072e025983d11960e143ec82410abe457c09c8137039609ca2afc0f30abd1f660258297071a4c7c10b855f968e3e4cae84385b07a012c2af8b4722be17f45ad83850ae6138414b82172ba1022e1d583911902418404592c70f92302c0068c09118e304c4ad87d881171f14672824918161f840458c028fb3320400680490f8a0eac6049061072232143e487d51822302c6019431009660f460287d907ee59f423c8da72dde577c0d88389020e0a842eb82d72ba11f6630b88df11e62a646f094b70f3a34ba21bc8d50fb210dc5df47d98756375c5c447a597da38845de405398a2234ca9f87c900a6318a0d1c1a309791e1e2378b6112321d241c383090e451d2648a8daf0e451c8600680488de32da45b245138de2144a379c1f92d950a2614490068dbb1f645d446db8bca17643b04675929a3012324c61729ce19022efd6c9288e01b40be98468b3b062c21f457983f60b147dc4555ad72312224bce7f16990d86012802706c10f7e2be8579129d014e46a8fb518e219d461380391739012602980491789014e464805318850b1e2238787092e265432282c707bd152680b89eb01ee1c849ee44dd8a4a007a253c9211a99021e19f86ba8093012461c8087014a301a213c48708a5077619787f9201d068e9508722810f068c61e81dd178a012461c84a7084e021c1d78bab049223443e28f150aaa099461d914127623ed460c4427894e07742138bc4897b24949508da11305129e024866918711286124901304ca3c52222cdf90c99109e7478bdc87d724bc20f846924b2245c30e81b119b10d5e97692e924c9068e1ab8c3b0f92068a1abc05321950ba64119077116109b63ee889a80a70124379805283bb23245888c42813f24a404f929d0e45027e49492a3013d068e02488a6833f05f400c40d583625ec204cc9211aa9021e02480539c2e30e2024c099180e01240298ce31789014e46480531885012606a8049010e1f3c3f38e05187906060cf81a322e5035606a8b0c80a7014c024c04917ba021c0c0865d0ce230a48a38b8e8303396c62184bd03010646303867903b906060248bdd188224b404c8087180e472471388d51b1e234c6148c190cae2e3c3e281910c0e60f43b38b151c360f0c02581d1024e0602024c049178a0264603839f11aa0264603865d0ce219b46148b8f06ae3062024c099180e0e7c620826d188601247138c1880930264603804917e60e7c46a8607125a021c32b865d0ce239d43af8c29171e075c0e888fb1446193c2139447060509b604c8c0700922fcc1cf8c41010e2b6c136865d0cda30a460c88a50896000c7198edd187a1114749426d8132321c603419d8c0e249c6f14087810e06743798b0c833b02646038c4305d22c34043c21904da310c0438c410de6234c6f68c95094e177a043c26d18861bcc3878c45270a02646038219010e1b8c1f587c5033a2f745b38de515562564250840b178a137460c83571b1e2e3a26ec6f30faa446461e8ecf1755128624c830f08f722bc3a488b0833b09b462186f30132301c0ce847b17e601245e2901711aa19c45c7447b87d608640ce847b29120e3c5d58251094111ee1f587c50e1a08640ce80870c96192417f84dd1f360acc61d8c3d01fa1f543eb8c191756181c27d82c087d709b476d8c4285ff2c5c162cb3907e909b6584826d17ba02646038219010e0eac4638c3b11a61674122819084db0264603870f188a086404386e3073e112c4648bc500922fcc4639223187630fc1628aa51dba4834469822b0b39067604c8c07036e0674049830705fe0fac39685df04da4e845ee43eb85fe31040ce808708f60fac5d586db0a9230ea36dc099180e5f3461e87cf1bd5152604c8c0717e601245878bc487d7026460383eb18810bfe0ce82fd010e0bfc488854924e630622a4c087033a0bfc488870f1852)) (q (ReplayFast.packedGroup 6 0x8840aa8237045609d43d6838914ba03cc07f8d23138e2e6c0518c34846f001402488df270e054403191ed022a4b7c93b83912b85055613c828d25bd0456002804911be056c62c88cb0229052605e800500c64e1c8f6804911be21cc63088631f0a1f3c42388bb1172162c80e84e71516142c2908c352a7628147a04115800a012446f8bd1270e018c4398be918c2218c9238f84817b001402488df270e018c439815123da11f40ad8c5910f6055454683ef046e05245f481150a0a24640dc88cb017a12fc543414985da0fbc1c7838904aa0eec1df843f150e052208ac0050092237c0a8938700c647b423e815507de21cc63088631f0a1f3c1608114846f00140a8938700c647b423e8155151a012446f815b18b24d145cd88cb23aa2f420aac00502a24e1c03191ed02aa00149c3815100c647b423e804911be056c62c887318c2218c7c287cf119632fc545957082b7001402488df270e018c4398c6102a247b423e815b04c608dc0d682c282b700149c3815100c647b423e804911be21cc63088631f0a1f3c7f583ef035a06940bb8be905ca235c0ad86570c9d0b961c8839f1826131c4959570858705dc5f482c1873e0e64609841917a1098e002804911be4e1c031887318c2218c64a8f84846f001402488df270e018c4398c6102a247b423e839104c62fa41c480f301fe2e6c61a86651d4d05de1c483911be5056e002804911be4e1c031887318c2218c7c287cf022b421446b4063904600149c3815102ee018c91f872305461774083847d058205dc00293870092237c39182a318e2054411b811518b22344753815b1f6a0184bf08c61072230947688eb730e10b0648b938680c700140318151054b0dfc412428b87120e3c12a8ec125aa09eca054263873e0e646098d4917a105de0028177123e4e1a0bbc0051046054441282b7270e11f400f804911be48545f4846918260e7c2ed811518b22454222815b8092237c9c38c8d11aa3e14493953a822b001402488df02a24e1c4128823056e0454609815b242a2fa41cf81771996007c2ed8df9112905de002804911be30d408a8c13270e05440ad92151c2a2fa20adc005270e054441282b70e460a8c02488df022a464c02488df186a0544bfa8236822b00140a88825056e4e1c0ad87230229056e002938702a211a448f4115800a012446f8151270e20940318823011235245e882b7022a2fa41cc812f8546322208ac46906d6485492e8e731ade473c6a84105922e0b9448f40d9a5120b94a5840698cce29da031c00520820542002c00d1ab2001403180d705722094002800d1ab2018c06b815902a60b04b9a925100e6007c7e2904480c7001416082c2800b01a40068005025e236c2ca86a900c6316c1138d330dc6356445d88b907ea0fbc17682b709c658140ad8e0b09ce208c6fa8c370a16211c4308f4118c501a600285950d5234cc2188b02800b00346ac80d9000a0c0c1f783f3259a0ac444f9605020a007c6ad8c7100d205da082c1b703661aacb9980bc80d300346ac800507e60ac444f9605046e236c0318c5b0cd2089c4684005801a356406c9041001a35640348005020a33bc46d815b11a9041603488db105a0016006806911b604140029688820b003406c8d5929be4682034c0d9001a35640828c1300d20ed41d5839f17362f445f4826305162872034c00d020a03646ac806908424684211858d087625cc19b88d4820b03640068d5908364f342c68ca712e60cdc082406981b200346ac811500d2098c14580bd150e0f9423b8b48851700346ac80d904c601a4ae8803d01fa2e6c00f8c352df619940bb4263994e2a342c982a4822b304c5e883f701b200346ac91a917d20f348208263017a036c7498edd13e6126c46a81151736226c8424263801a356445e88d306b627144e38cb713e20ddca8084990936235411580db04c606ec0888657176e2e6c09a813305164cf405e43cd950e0f9441240d9801a3564260858d0b2620841fa83f32a9a3a142fc84312342007c0d4847718f21a9c0c5901f0b3a159c1e680bd01b220b446d8f4b0dcd20b6006806313390f360068d591e3e5aec1e688db00c623321e6cc7917a247545cd8df907991306355800d1ab218cc2f288f912e6581421883f507de0adc7058c71050602f437388db000a407c60a88d5019e0e361da8b9c825f00346ac85950d5204bc3198337ac0a19a462742c18d3e208c0068d59066e035c34f81591e7a00346ac833701ae1a7c0a985e305810cde34f800d1cd235620bbc12f001a35640bb80d70d3e329a0bbc00d1ab24104006812f020a304c0bb85931ab61aac3838c4f19922e6c37380bd2ba234720bbc00d1ab2488c00f412f801a35642ca812f02b216ac0068d59025e0cdc9bc412f871a30d42ca801d0d5a00346ac8c6f117622e40828d3318261b8c0bb81b70e1606ac0da8c4f19920fbc4d38b9b09c6208c27388470a16377c8e49389017e0e441d98be902622edc09788cb009650520bbcd33001a356457f81770c390e362ca838d1a6659cc705438d8b2a00346ac8159066e16ac9bc433782b2054c2ca86332ce601cc864801e85832b742dc863300e504160068d5905820414b7d86a91d0a387a082c00d1ab2130419b8e8508c6119c2c98d5b071a2fa408286ab186a31ac38391c9189e0e6477b8bd1006e) (ReplayFast.packedGroup 6 0x30d4adb8c12825704544318823202200342ee8ae115ca2af43cb87c5283d04564318823202204bc0959077022a5dbc90088b0822b218c8088823022a04ac0068723157a247c09e8ae5003e1e5c0d987f12c1904f6431891f2022208c08a809f0bb6531c6bb41159996410415b801f0e460452097c09f1196262421b412b8ffa003404f867d025616bc2e9936d15ca330c3cb88cb156104ae33e88b105f20b54198804b0ae615d42928ae4822b16442ed889b0ca9040e493837a814700ac05194ee81ab0a8c29b40a3814600ac23c800d08be0354081809310e20bfc90a830115c24b7c07b812a820711e400681030af24b7c1de83631b4e28a40d6872326b2007a06ac02b021e00ac05180d518b22f4463087c9025e045449496cc825f00ac62c80a301aa31843e48479001a040c2bc8fc725bd035622f8479001a21a490a81b516d22b8408381030af24812051c479071e0e241c880d504a204bc22f886901464852097c02b29dd035623c80d482574ae41dd810f18b22edc6098b9b1106313a08ac08f012611e4006925d27460c1417f4103ad92040c13340d58056043c05ecc5902ee3182031ceaf1a6d00ae03191e508f202f41c783011f720e241c8802b08be056c1e181488057018c8f28479017a0e3c7dc8301057a01b403886f31b4e0e241c8800d00564fd4424815f003e4b5476082810f2e041428085e30bb237e42b9402b80c611e405e838f23ca0c041c483910056007c8cb887d025e4852015c479017a0e3c12480631b4e0e241c8802b0665018e23c80bd071e018c0fd830107d25b22031c06308f20fd405e838907220e3c06a982f04920f0c76093f5020a007c2f285e30caa367a06ac479017a018c06a812b0711035623c83f5071e003401580d5022a024c8cb825480574fd40158cca822b11e41c4838f24124e8c90a84b92705018e23c83f507ee02f41c78063001a001408a8155027a056c391801d090e07dc06a924f0f2e024432a864f0aa214d209ec063017a117c09e83f708f20e3c18492150dc600340248005260623cc5b88a9282ab117c23c838f02aa056c1848ae12429055622f847907ea0e3c006801d090e07dc06a8091036214e4927879709d233ac0aa415b84aa21a41f387f1242a1784a4993ac822b117c1fb847907120e3c002982f04924b541e182750f2e13a408a8b1b02ab003447f9303199a35e447941158e46193c90a86550aa221bc6e640bd88f2003405e82c507d902f605e8479001a040c049830506020be490a925d25be04541f78f7502aa06bc57080fd1196192c07b901d07aa166c3ff84e709f65f3a0aac00d08f202f4081830524ba0c0408a83ef1eea4b7c1c89215127a1c3c09583c31b3d04ae1c88332822b003423c80bd02060c1490a82f90602024cb4a944700de166c08a8ae116d2192c07b84e713121e5427d878f0c12013c45882950fa1045605e800d08f2040c18092df07220c1490a845f0e1e593c1994103ad920af40369446817b11e40068103056602f2081d4dd01a902f64658115054614dc90a82ad001a11e42bc92df020603cc092812b017a007a081c11508be0a8c29b8a8f242a07e4156800d08f215e496f83910206003423c857925be0f5400e941110fa00aca3387f5145214cc14a859d0ab215746cd41039982221408185e30889054632b864c822b003423c857925be0e4408a80f70293262446a411598e2003423c85791c4a4b7a051c7231911018e23c800d00c6028c90a811501aa0acc0fd82a30e460e3c96f953b02060f041de83c320c5045623c8115071e052493c96c8829311e408a838f01464854633813d029260bc1288bb718c21f5c0a8870f2add0546c178bb708f20e3c1288c610fae08ac3718ae102aa142cb268a5d143205420aac47907120e44795865082a3003402480050e86395a0a4c0a3242a0a8c6278063003e175c2f08479022a0e241c8925d05161ee49e587c511b2309208ac479001a177c051921508f2003404982ff06024b7c1c895c30e1e385c62740a380c611e40518115029235fcb644149801a511c036817d1ef2479208ac479071e0e24904839110de21f437740a380c611e400680d503f6028c1c740d587da067c1fa40a380c650446308305003e21bc05140bd8db6167467a80191b4d028e635800d08f215e42dd92de80c711e40068091011e018c0da81ad01e603fc90a8d69136a0fbc2bc8f750fb9018e23c838f00c64854a4981b125b5018e23c838907220e3c03184530482121caca406388f20e3c03188690f6e323c0158c6b176e1fa4ab740638122007406a8d6908f20e241c7808f110a0954494924f078609d43ee879709c2415a002c0051f120034aa44005800a01249c3815111be018c8f6887b10e6218c23e8c611f0a056c62c80bd003a04544658bd101460e3c1c48255077e333c60940a3800a012446f938702a2018c8f6887308fa056c62c80bd022a232c5e8801d02922e6c1d88c61035a03fc1f78c350146362c27d8c24829303cc03c40a3800a012446f938702a2018c8f6887308fa056c62c80bd022a232c5e8801d18c2218c051879702aa3e44405838f25be052407993cd07a9055696a880101e6601c61240a387ee001402488df270e054403191ed10e611f40ad8c59017a04544658bd1003a31844318f850f9e211c45e88b905be))) (q (q (ReplayFast.packedGroup 6 0x2f0c9638391154a2a8c5558a251a9e25648178bc1009619fc5be9149046a018c146cc83236508d62fd8bbf076a2e0c33f9061009631e40bc8251178609ec1c896890502415411a857309d2147c2ed828d194e574409b80bf0c1e1974318429598f20e4482095d125a604da146cbbf177a59f4b5684470d5a1d7c3b08937037622c4187849c851731e48308bbf076a2e0c1288bc3258e0e448178bc1009619fc1408b7d12ce4522140c80310020db20bccbbf076a2e0c8308c7902f20a04128d1470432091413c417982f201245df827b076a2e0c963906118f22f1c12884b7178250c45e18b13051509460bc804904ce2f1c5e68bbf04f60ed45c192c720c231e41289689272a1ba41418aa91e0e50c45268495178219cc39b42518092099c5e38bcd000a028c1288a2f051a50c413e428dad4e2a4c4fb8bbd178e01243b98ac31786257c04e94b72bce1a5428b8347106e20e440c428b978e516c0518251145e23443d094b6850305e45e192c7177e0ed45c1906118f20a04a2d91af030a53da0bcc27b02f24d9a140cbc3177e09ec1da8b83258e418463c804912be0a045e980a32cfa0a2c4de8a5c85170ed45c1828117a62f346c98bc129ea0616401983d124e0612140cbcd0ee632ec37b8aa521ca378452f8bc1009619fc140850b1a624d9a140c6f71fa6233c7554179977e09ec1da8b83258e418463c800d2d120a045e1828329ee02dc02590050c0e19fc8f585750e0e176c2f197d32c0a1a943b0817900e613fc087428397863c845e34281a43250c45e3827d896e2f0213dcbd10756304a13cc0f707860e2a13ac8e7120d05268dc9414825722c44568327127104564db88d50e3e0e945ca41038e520a9c5514079852a0f2c027406596fe11ac6a1840280c7203c03c810302920454031806518e223fc666800d0e860014024888d038604acbf941c395c62b9c5208ad6825731c4bd3812b1c4233240048a470e6e1cd446a849511e62a6454981c3144a27dc4be94c30d2628542d484d3218d09be638984484cf2f443588bc683f3235475383ab179102be8328617015e44d44fc89fd0d2906ae6f98c4880cb01e4081811500c601940d581f884c73ed45ec41f983f206c20d5c48f0356311c6298e132ff23324a188b928357123c0ad88d111aa3a9c3f083b51a05056e4c49431237101960328079022a018c0ad81ab202e08869dc96d911a506ae247983a82b7123c0a8d6e330a10196aa6806300f2218c391891f00ca054400f81b302b65924404415b90c6019408a848f001a34fc9b680710b5e5e920a8c063022a123c03c88630a4a176c2ea8809104e22c416a8a6480cb1c8c031807902a26112031c86304424104945806319961c8ca1b815b242a40d46cb406390c6053c03180e90f8a040c7d9406384424a2c4319041029e045424781490206003482180650fee40f4a01852325d62b949b68b4f123e1d6c80e85af00c60a840d5827d04f62cb434180cf1f7903a607487b88443053c4318825020600341108b77060207ec038936d21b240f43e287f904a608dc63d42519a9e0034024967d1a2e2fd44dd8bc6846f1c8c568891e8443040c0329201234507e63348c4717be2b2462441b1990e06be5f0819f9d4e2f8a0bbcc4f184a3ed462c415ba516395400f4115822a0526490810310c633c42c48afa825f31c47534115825e05240818079181619a48058c031d4e303486d854b029201e4605812f0cd2402c60190db025e0524334800d22a604544ad8c1300f2302c567800500923014421814f0aee1a4c51d8a2523b2251208ac00d025e05244ad8103182601e4605811507ae00140249327181a056c2a58c050c2e21040a785770d2628ec4fe8a25153609bc479415ba1b63ed460141499da20452097c11502063b4460441159efa0452095d0890dca3a9c617411580f2040c08a8c0d025601e40818115181a0034604895b17da302c002886300921f143f187e10f72468c5d28c030a16092486d8bd718e2152c6028617296e59446b28a2e8257040c03c8c0b18123ed44688c0321b631c208acc0b0f92384c604410390c6249c48b845f022a265c49388630256303408a8863124e4e744cb81031aee04ac5f1954d0546007c0d48c87139a38f4b61412b9cfa4bc4151411590c601e40818927132e04549758cdf0256181c09787c5115904be0818997022a4bac097943517a904be4318103124e265c9ce8149025e2f6a0a4c86300f2040c4938997088204549758cdf02564e7400680490c2e181c002879902920d049d08c0b0ed628d44e983850cfe0554b718cd71749055640198368293181c5eb88d308564fa409ec803009619fc8f5412ba73a04aa097d3a1180904ae09597f911a504ae0958bd917b65fe4715412b800a003402497f9073e2fb46058c03180a0d043b585150c2e198c51a8370822b218c91d407980f2249c43181152a9a069a08ac079124e3372083c0bf026501e643188232022003408a8c710256129c82080891da2041c465812f123e0fbc2ee8283203a4db41f380792fdd04be63884792fdd041e431812b094e0454411800518e215dc006804911fe232c6668743025e1b8c2ee81071fd61a4c1fb8a3b13fa289454d88f325b904be90a97e4825704ac08a9011053a218c00688cb118e019c48f89150e8611040f689292076) (ReplayFast.packedGroup 6 0x70696c8307202d02de5df808318f241841d88b890a3a020c63c9061055a30345df83b1171202dc32883910c6e0704601880300963d1c33f86070aea47ac2f1851f206608d4be984e9030a305434486670c6e055c58f8a428ccf19fc02585750c6e199a344cb890c0e19fc02588030aea18dc37b866782ae196c03988d109fe1f24605465b83ae16143b041c1855a5672003c7af038208e4003824c8ca3142c56c8f470f6a301205bcbbf07622e248308c79010602dc28ec251180902de1568c0d016e300c8258c10816f2efc1d88b8918f20ab40418651016e14747228c048a3b303431b851c8ca30ab46068c7901062efc1d88b890a162b6428ecc110f9e5a6218dc6e50a390346068831a8c370ee4392460b8fe21d32271c2c109c517de3088c9a8bbf5a244ed42a5a0820a9223cc8e908f110b6be6842c87d7027c1f545d78d121cb22e9c6890dbd0066344801882bf1a240af45978d12165a024c6a900911746353804881af035c024458f8b1e01222ddc6d70091167634f8048829b0534024459b8d3a01220a9c153009105660ac80488b2b1b5402445938e3601222c6c70b0091162e38380488b131c1402445858da601222bcc6d1009115de36780488ad7164c024455d8e2e01222acc585009115462ca80488a7b1634024453991de00147f0453791de0014479453591de00147354533803a14bc73c451d8d5e14f21f8c5b707e11146475845086c30d843b7451988962552009c3c90025141646d865a86eb296c1ba445d873211721cbc3971b21138e493940c898357cc662403f8ff600fa25ccc732a05129e5578aec892f239424b449d88de357a12ec7f704b912561e08f6c8317062c67a4487925e4cda0adc15b18e111f62d18a0088f3184435a446b8756264a11ec3bd0479025e9158096882310442b54445836e186a21fc8e5195910ee4958750886f0ef42e84431900614620b9c02502e510b6ba1851c88570cdc2164207804e081a116c931045904b6400812c823b1fec08e431391ca0c4a014c02911410e76235933a86a70d4c1ce43eb88be0faa212c2650bed108e3fb8b2888431fec52b43e98ff645321f2c9291c810e4e1c98424879b023c42c43858cee3b321bfc3b92dd50dee435946486e3182ca3c43638fe621d21adc30927210d4e3fd8ed6866f24a44224301900242a217fc3c512390b863f982e085fb19ec39542f5900660f2172c0712ed90b5e68492b0858b19e4511408985720222161c92305e90b064909182839b018c0e642b389f6330a05bcc7920c22efc1d88b89010630441288c05048a012c15692c70f9e0e44a09968921ea0e1c22082fd1f020a6405b88010092252c60542ad977e0ec45c4808320c231e41c8827b055a300a13dc04b0cfe2df413d42ad872231e48308bbf07622e249d5839118f241845df83b117120d4c60282a7235a3042153d0d3250109ee124804b0589020e8308c79072200341d583b118122e240418c0d04f630441418ef718050a0e02587fb054d09ee63c9061001a0eac0418c0d04920ec45c4910f25021d2c43490d3180a152cb44939f263e0a0c159827a84f34e9c5a0827884e737643914083801a0eac6048083096e300a0e5c6a30091022e3528048810700341d583b11712418463c943118e23c8c8308c79001a0eac1d88b8928620ab41228241010603cc98295d10a3e31c402596150bfa15bc27d960a810700341d5906118f20ec45c4943118e25854041800d20c231e41d583b117120e44048804b22be50c46388ea711a2302c045838881070ab48308c79048a020c00683ab07622e24a188c712c2a418463c800d07560ec45c48391286231c475388d1181609cc0e542b3888211dc5908bec855b00341d583b117120e4463c906107160ab4c1e804b052e50c463880f3260a17f4b05804b042e574428f82d6855b50c46389614801b418463c8391177e2f1c1da8b83058631c45e182b3055a0b045e0804b058a003496342c58ff6352c15397551b490b0616182c117850b0e8308c79177e0ed45c181ed274d0b065e38bbf20c231e415684b717963ed477b8bc9179e434cba142b3a0c231e412492c729ee418463c8249258e2efc1da8b830c6e31c4006c00d2c210ab615692c7075653dc96383ab076a2e0c0068eeb179d0ab663c83ab076a2e0c07990610722352a14ac6ab00910a0e8308c7907220eac1d88b8901e60a0c6a58c0c85070eac31b8c7121ed08d64018235286231c40e5960a846b200cc1e804b16fa181c802892d1972007a006cc7920c2200cc1e804b258e0e440068283046a2df43039005125a32e48a44235977e31e4830800d258e50c45898234851711dc1c44283977e195c11ac8c703f100365df827b02f2018cb44800d0cfe19f4141400d846a05e40319689177e31e41458bbd001a278c22380490dc6496c7ad8bc3228e2f1a11ac17900c65a245df827b18f24184401983d046a0a52145c17900c65a245df827b20c231e41458295978e50c47908bc2851705e4031968918f24184401983d00960e441288b7d0c0e40141458bc322925f4c28f85e1052a110492d9629009100360bc800d18f24184401983d00960e4415689e30dc642c404e8b7d15d24522156c27b000a2a8c11a8d4f20e62f1a153c249100e2c9c5668f8e846b0a2c63c9061177e0ed45c1817904a2)) (q (ReplayFast.packedGroup 6 0x1ffc499832f03a6397c8ba459b888252ba2c9c65725ee51aa2c8c9ab0c0a584a272c4e520dd05f62c481cb0ba205f49848d8d0caa139439f85310b311576303867f2811029e3b98515014d07d63f881f486b7249478e846f0e920d6ca46454f8d2644bc39b45339cf25e0c07f837e85cf0a542e885b305cd13fe00f979f197a13fa1b9c53306e6394228dc8e31a3625ec4088902811b07542a74079865e01e404643a18ffe372c457830b1ff108ce11983a088ff16ec23f426da162193c47b826c89ff035c1fa44ef96e22882252c46307da4f049e784c51f725e6a23fc59500e5057e0af8019019d114e32b90b118e1025e04786f3012d0e0649788c9083e0dec92283ef0b76165454881590b3601cc8269243065a007c06b84c5099214ac0ef81250ca90dee497970486e70afc436933485b350e46ce87f90492341407f85f92f3e518407e42bf8b26157400f40d9821e03644648c588443145c2778a4283cb286451a8e57068e206206cc10f1f661f2428d40bd81b208840ca80bd119211fca13808f012653bc43d8e65057e590c387893d1f224b9a05ec22101b2065439188c929de02f416c9147119253bc39182d91ce631d40f2883b08a5079660581e517250b66732893d1c8e36f407f91ec817b1c8c06c822129de31ac63080bd10f250a4723846f18260f84a4e8b9a8443065406c8063021e09cc04f8c1305b227ac05e9017284e088216cc27318c231643e49365124e55c205ec9eb003e03fc05e4237924e1a620bbd7cb176a1fb4611414f9246071206cc195119203640ca814f02ee3554676417793d6368c6d085e1119653bc08787d906f630d461280611c55053e06c8195029e27ac46594ef021e249c7878176829f0654a1c80d91196043c0308ff481b3065443980d9266a11fcb4d96b681b30364439814f00c6438c464893d1c8e36f43918d5081b321cc412814f00c63a6c0bc94950546036400f92152f02176c2c891df26fa2af43e287c305b209241c0823706d2033c46591f12ade0dcc229cb9903ca30421b9c83b18165b644eb431d801a00ac5e3892303da07120cac00d00562f1c0ca8bcf033a2f040d38b9f0fda026ca8e41a7801a00ac5e38195179e117c031809b09c62f44087892710d25f340d34195801a026c446819517920c743fa837308a607b41f24453911a0dcca7a43e5af6e03621b9c19521b90c7604d8b9f20c237b20cac77d111a53ac0158bc7001a4cbc0bcc873124657aa015c09b0e5e0c72006c00d00c60652006cbcd0056026c1b98c7902f20034160879086e72f2c015937a84e724841398cf680572f2c04d819500c600ac1b988c702f2026c5e8967d177e018c5e687730e4223a434488d3249a1f5c3ea8b9f1782363c0c28b8286e7026c18ecbc705bf020c70b402b832a018c04d8bbf118e00ac5dd845f2652321a0cac195178e026c5e78c8317960a345e1870f177e52744698b83228e31e212fc6b70c2234020cacbcb01361cbc04180cb992a2f3a04dc09b178e19a404d8bc705be2f3c77b8bc1063a1c8446a8c8511a20e44268905f17961f14c11804b1b6200e45e1809d0d5e0dcc0ca8bcd11d2032a0cac25f10e6073c9a287b91f7a142c81b40cb81360c7416f8bc7179e3bdc5e08c85179623443e2982311aa134482f804b06e623fc01c8ccd013a2f0c1c88c9306a636c41808bbb074a123c3908bcd1b66032c0ca8bbc86e713ec17092fb24d50656025890f08a613fc0a1cb43003d02a63bd87791a46286475c8ebf08f2395c054802881971abc0ca87790ef6032c0a180e50d2a2ab492b40cb8d5e2b0c34d86bd12fa28241b98d2314323ae435980ca86e728bc52394b70bd6136a0cac3410d5e28d44bd8649134228bc5238a2101ce28ec359819485bf026c1b983e517920b7c46a88d321762a1458987c9173e00e45e542df87ca0dcc494831d0722134482f832f0096200c7219227145a39bc16f84c487cb0dcc3fe831d01360f9499488d509a2417c252832f10e21582252c929063a3fcc82f43e586e61ff4494809b10d23dcc7878bc31cde472434f891a86e724a418e809b178e2f0433984b711aa2f2c6c1905e863b026c3528bcf063a31c446888d50f8a1a7c04d86a507ca2f3a18ec09b0d4a027c5e7409b813639cc18e94f5063a026c46386a6863b0cdc04dc92b01360c7423988d306e62e7c51e8bc10fc21f545e48bcb10d229ba1b9c09b063a11cc469892b0fda1f5c5e08bcb0c0e0dcc151943c88e71344a57905e863b026c49584731ae20c72239cbcf1906608c7fe88c70d4511c69a2801e813711c42398e6f0136134446984a5179e320cc1187e710fa4f2c5e044a58f8a39bc4958a36813711c41518e6f12561aac5e0809b0bfe1294679905f22322e7a04dce6f08e20a8c3558bc103b62f3c3f3831d0cf6026a35ad1ad17811aae2fd867f26e91a9ec11926d1786234449586651706076c21d94cd01a91a96237888d0d561a94c1188d10d4e234a355cc71111a234446a87c50fd2320c1c886a98e122e7a352c6a5178211bc446807d1796320c4688c950d4f2a141c890a48d4b3bdc5e346a3911a53d234fc08315c20e444948f5309a2417c1978b351a751a761a583b10f8e00045cd46898c2247e48614667810a36ea28fc33b0fa514763fb931c860f093c98e42ad80c6043a11ac2c5003d) (q (ReplayFast.packedGroup 6 0x521a03ac2bf039500fe63c84d1007e07540e7905f00960e4403a8301100204b40398143026101d6268801b03ed00fe0cf948709a2006c01f8be32d0e01d4268905f009631e41c8867d0a134c0480d44719e3e2dd2098c19f290e2f8c268801b2d0d00fe03a819f04b2134400d8bdf20be012c63c83910ff600e4afa829b060204b46d880731686231c0988935007e131a14dc4d10036417c01c81f798e2067c2ec948680eb067ca4384d100362f7c33485d909a2006c5ef8c7920be19a40cf948700960e444008a7300ea32145f1407589a231e482f819f290e006c5ef82592b4a012c1c880391b6257d409882e1019a023403a80db268a1eec00f89a9289215ac411419f89a2006c82f8bbb18f20e440cf8301082a200c0f4804b065e0a6c0fb829917be3fcc458892f0bd217f43018be91a52047403994f903aa130c0c3841d1fee2f5433e8e1122c9067e63c905f09a210541c8801b1006012c19782992a86067c516441583d2200c19783090ac221ac08e419f90065f4c2fe811d033d0a663348bde852f200c19780930bfa10542b0425989a2417c63c8259065e200c0f48929166a390c9048f9e84b3134400d8bdf0cd2134414b8be918f209640ea81cf290e417c02583911076550c1808801025a01cc46887cf17c6050e6498142852f134400d829717bd096600d8bdf04b20a5e70988c723790966390801b04b201d2144c83b2a8509665ef872117d21ac400280bf290e2eec82f8fc10c2219a4317883b144a550c54c8eeb1e2e23cc5f18bd507ee0d4c1f7407580362f7c5dd905f07223fdc7de86570cfa036cafa8e110d5e400c2388a2f000a2fa46918d4f0c4a3ae200dc01b0bf617d4144905f009631e433f8e3f03b60e4412c807501ea007c191829880eb09642fa905f18f20e44144801b0c0205ac33f804b03b604ec71f8075294a20041598297042e154a03ad05f009619fc1c88c7903b64b04afa85f5290e006c2ab8297236646f43e7821717c6148c03a4259a0be31e41c885f50512006c300816b0bf6012c33f8e3f03b6142400f80f50ad2183489982588ad3417c0258c790cfe38fc00d85fb0722076c2fa82890c0205ac284801f01ea15a43fd82430ae201d427d83150e3915a682f804b18f219fc71f801b0bf60e440ed85f5051218040b58509003e03d42b494868a13012c047823f25825294284889a803713442fa828920be012c63c867f1c7e076c1c8856d0036023c191823f2582132c44d8931294a142629082b28037012c33f8e3f03b6006c0da82192581006e33f804b03b604ec00d85090312183478f82588c1b19fc0ed804b0072090c2918075258115b633f804b03b604ec14c83290ada52944008dab0ae60a5c2ba8073042e1384066456d92623ddc3b442998532132c400893129490a2633f839120be012c63c81db027638fc0d992c10c1a192c2b9856d003620043868219294a02141918931299e0a22325d05f18f20e4430085fb003e0c8c042828985320a444008dbf294a24c4144401b8cfe012c28485730ada0624400801b0fc9183682f804b0cfe0e4463c81db1c7e06cc96085210a4a192c44d801f010a0c8c3668299042e155ca5289310ecd17d6268905f18f211ccb848f4714f607a2238cf230bea134482f8c79072211c42f481310e6a0cbc5248de122aa234429f95b103d217f43019227023a10cc0fb94f9021911c62fa84e909a2417c63c83912532521c77b95b1009615bc28591551bbe378405f8a491f32234477581bb237a2f8c7de8527192636c417084708beb134482f8c7923663afc52187c51442348c2858ddd148e43b439a80db0bd2150cad8804b0ade4a64268905f009631e41c89487237a1f3c2d48db117c504c6a438131235a56c2098d4870cc23bac46887db2a8604c4c138bca8bb33bc4aa141318e5e4bec2f4905f09a2012c04183910cc236c42ec85a90261176633086370e5e036ca6d85f5073238442ec45f58c6e536c06d8d990bb343b46f08a4926321cd435680488b53012c27d808d025904c60258db11002324c39792fb0bd20c04307926b011a01cc2db85f5003e16a40e78d230262291c7e093190091064e0258c930c1e042424784e911961df429d916b21da455406d850b0ade17a40c98a49144a16a404885d9161516a639792fb003e18340e785b7026202fc7e0862f0d5e01220c9c5a90e6a1cec27b86c30326267a382c34b075e03ba277c8d11906375c2778b948de70ec45c644ef876232145cc413f8d7204fc277862c8ddf15e40e546e78d5a48e42bc400fad6e003a2f7c9eb27d50f5606b85d0870f24642f7886f13d5049649686071eae0e1c6c388b3061204921c3c92d0c0e3d5c19282fb024b181c49688c9071e0e1c1ea81251d1506b60d6838e8dbf007c869915c85b7024c048886b0fe24f2c1f39743116214b416d83308db7451ca3546d79c1e212a036c07100da174a16dce5305b61e5a36ac7f113cd1b4e2bb858500e51b462b985e323d51b3e51e804f2eaa372a007c00f003d1ace0e990d2890f121c13245e5926623f47bb87450e824d6c19685e504ca1322355c5ff147d1a9e2ac81ca8b0f24cc2c346a5864e0c1445946a382b216342e8469f8bfe162c3b242d585aa0c8497a42879262107c47e8f77065a4d5c45b900d050e1d5c34ccfbf003d17ae3038f268bb7) (ReplayFast.packedGroup 6 0x93c1be4553858231a2008c011172d14262b581ca8a0315dc36989ab065a0814266429385220a4c401804e89a314f441444bf9a56208a254c5511045067e86c875b21263712098c1db033e04c4a5741d580024d2209dc803060201cc0ea813a88e3073c28042b399a60aca1ccc67d009614221c1c931033e4dac74c860108650ace15886331d0a1674ae542898c3e470c35d41c78cf60bc20d3c21704860a4a0c6c67b043207dc77640cd83b601ec74280cd08364f62066c1db0da6063429e93cd019a01ca0c6d673003e05362c681ca80f715ac3198556807f4a2c82088230ad6154429e8e85003e4f345a7401b80360e640a695b1031a2f1c03d803e83270e0c411414d80360e6482f814d17a211c42688c7907220474a438193178e0a5c144419380360e64268905f08e200e45e186611b3231e408e94870ff6069c5e9814d17a200145618109091e0e4430786c1107624fc2d395431d7e37840c9418da0be11c40e395b10ff601ec0a6818c852f076c33f82b2838f01ec794948680f711c463c801b09a20e6482f807b07ee0cbc3fc81c70b0607b47a641c790d64054458411d823a024414b414d98f2417c03d83f700360e641c881c7029a2f3a0e3c88d00360e6463c905f09a201ec1fb819f178e071c709447180f60fdc82f801b0732134463c8391179612a4a438c83097e550c1b68ef11dd63ca48d98657178e56c4afa81db126244447fb88fd031211c225fc8c720be006c1cc84a9290e2f2c7758f29178e56c4400818c8953006c1cc8bcb00f60fdc268905f18f20e4419784a90f8a1f543e495b12a86012c20a83010ac229cc45881d50c0601ca254d05f00360e6403d83f70722134463c832f110e3eea239c82307b20e0e29e807285e308641c1428182b24c3c152409d882a3f2203dd05f00360e642688c79072201eca43809d17a23ca4ad881c71c2623448d98bc70cae57d40ed91111fee11c40c4806f1505071e00d8399118e608a04ec09d00360e64477905f00f6521c79482812b61027600d8399013a2f1c477807b031b134463c81db20be006c1cc948707223ca4ad8867f031a2f0c8d98c830566608a0c6c1db0cfe3fdc8888471027604b41b64165825a04ea04ed05f00360e640d38bd311b601eca4384d118f20e4439786690d8220ec4799543153228946f08f2911a256c43e28c8300722f0c04e819325c101ee82f801b0732069c5e984d1021231e42478391065e01ec4438bc70cd205340028bd10d8223cc5498a9b1a36293446890f90f8a05945de818d09863d340dd873d0bd222c420a90d32b6212dc5e5418da0be006c1cc81a717a631e419784d108823a142338941052e211cad888b1096e17543dc8bca82cb23cc5498d1b1fba2a6c52689dd08aa0d047308e3b07b6211c17888b10d0217a44cd873d02ca071a0a6c1ed021901ee00d839918f206345e3866900f62f442198f2318f224bc82f832f1f5a56c47da88c72a8501ee00d8399031a2f1c334905f034e2f4c63c832f09a20e4446d86c111e62a4c54d8d1b149a23443e2846b013a01ecad88e97082a15847e48093097e04ea03dd05f00360e640d38bd311a21f1447784d118f214ec7da84b72a862f2c03d84bf095239540a6446b9206600c39a414d8dc61ba40a6407b865e01ec7cf8441044a434a0c6c01b073231e40f6847280f72a4c68d88d100f6409a066c153259a0634066855100910ace0258ff7203636c42a985230565061e2a685ec827719f4025846b0a0204ec00f8471030e29ca280c0f508d719f480d442d90fe5f3212cc04b10024692096c04b100217ec33f8ff720aa3f4203ac7f50a6217b200dcc7920be1344096825917ce0cbc3ff801b17d624a459a805592520cbc7cf900d0abd006e82f812d04b22f9c3ff8c79065e006cad88ac7177615a45f4846b0e5e19cc2808847116217a483b85f517c610b42c18609011e063c3ad85b713520f9c2d6850b15322a6c6f08a4d00aa4b5c03a442da0be04b412c8be70ffe31e41978501108e10b2280c01b2b6211ac2b48be920be04b412c8be70ffe31e41978bbb09a20e4428085d90882409c5518001096e2f545f18e8508ce434c216c8b10baa10b2280c4d118f2073c0dd801b2b6211ac12c8be720be18342c185008c1b006cad8846b0ce61cbc2b48be920be04b412c8be70ffe31e419785f517c621ac72a88b12bea38442f48ffe8beb006cad884b708d517663978be90ffe0cbc26185f51c22176472a85008beb0fdc397956b1e0d176639786e31c221ba40a68501896e2f8a0a6c7ff1d9e007c07a81b90caa05640a6852f29ae01cc280972688d715a45f4905f025a09645f38c79065e2eec268839117be11ac49988870b0e11049e68bd500022a8c81388471fe515c607488228adb1fd433d93a92946090c7764569918e04b22abc6d3065315ac14dc58b0395096600d8f292b6107de33d92aa833f24c478c832916ad050e29e81ca826324cc219841f26d61814aad8f571de6263a096c01b2b62550c3f0801b1d8e56c201fcef7290d006e0968be30536134400d905f025a2f8c01c8e112bea31c401f83f7033e521c5ef82592b4a14ec5dd83b118f2123c3be88c7000a2fa4694888f1e0e3c044a4962310a2213c0cb8730825b067ca4384d100363bac5ef403f89a2417c01f803917c6006c5ef819f1dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59e0b383ab11920204c1d81f92be6052c32e8f47185a30c45f88c2f0a16111c192c7c92ba507e646a81f9258d059e2bc83ab119202040bd892d11fa4f24192816706f110266058c0d016e34e21bcc80916e50c962bc892d11fa4f24302884f10b2162c092801e82cf18140b3814b10de192c177c83d11a1059e4018d8710b222b4192858b111502060bd83ab010223246848167088654720b3c74b0d9a0536a3588d481030eac0bd814d06f22abc4648081181e302c5df8bed016e30140ab86110eda0cec37b90390f0634444f28ba5018e142c4408c02810305341bc872f02ce418404084092c61059e39781670102111c157416787221b34325827b05dd02063088aaf23922f0c878970b17e20fe449d91d5134227c455189e12e2e126c7468d732b720bac040414d86f224b446485791c6a05342c4857d228e174427297010caa1a7c07f86de829b24b41bc88c90af238d40a6906102ce2e9460581572071059e464892d06f215e471a814d20c22abc446872f00ce111c9b783f902da09d47468d73028e5c5c24d82eb032e059a0a6c5790ff2092494087bf21a613940a6437991920de2204d0bb23950de61ca887106f10e561c886cd20c2352c07982a686f3472442892810492434c23b931f1b3d0dd642b86ea82f70eac42483951192006c4398879118e05ec60a8c6317a6316c3088375180223b42ad850717710dd662d87c911ae27943388c2706ea2e720bdc3ab109221cc43c88e5072a232400d892d02f6302c5eb8c0d177e18443b587c906722adc51a8c0313a6181c46b867117120dd46598cd7174a200c6c294071eee0864b7f43758cf255ec16282f082f70eac424887310f223941ca88c90036203c496888d02f632cc926837906ea2f845f1876b24f50de600d89ef30a2234c7138d8f107a1024b8b830f1b0e5fe460f437591ca346c65b871f13b258241bb87a90f4e1e8c308837482f7232400d887f2af6086443c88e51192006c22588d311aa389c6c78611107a195c19c817b0c9e28d406d83791dba2a9448288470f36410460f826d17291f964f28c268e3f346c65b843f244a20c2283c3ab125a316c4f28d39184e195c338860710062e747a3804b0a42004c2ba85070fca38d2204c71f17dd0e5642483ab125a231c464801b10f62bdc60a8c5b17d631a45e9876d0672220c43c8c630c2223a4540897b156e26c44e28c271c324ecc41984090c0e19e416286710c8a2e744ae82f1008e0e545dc880300963d1c19285750a423eb4283488390f60eac4638c5b11922f4c5f58849156e21d4613487b87562324463884910e621ec43c48819e8e2e2243dc01b10f6302c6f98c0c90f7006c43d887f97c237cc5f1487b91ca3d4400d88d511a6195c308883d067228d40bd483d907a2f2243cc92d0af216242be85d12dfe1cfc3db86550cf62dba439c3ab1192231c439884890eb1fdc9c74873803621c646a88d30cae1f1463f8e5528d6110c76782f090df2354c2888d30cae57cc0a587c50c0e012c36888ac90db1fe463e4849918e2122433c01b11ad218e60a8c371c2a2faa424c8c90036211442448598ebe1d94b8185d0908b232400d884523922146aa98c2c908b21141d588c9003623543fb8607125a214486988ac90a31fdc30386572be6012c7a381d10aea148c3f28768909f15e4351484991a64724592850c908b052c41fc8c9105b006c46a4829873e2faa413c39f10172f643f08be08757231c1d548078b12451a13cc6cd01ee451c09382788ff72f2c3eed1d517291f6602589f48fa72354338926f192a2e523abc6790fe61d5a3e8d3a708ea39123dcc283066514368e48c2e875714341d587b911921eea3e1cba304a22e1a3ddc6cd04a241823d7c7af17291ee6377850c8b8f239437d85c70d251ede2c4864c8f6b162432747af84a22ec23d6c5fb0ae5143628683ab11a61e4633c87c518ea1d5e29492a68ea31fec38443ab8a1a1e441d58c2d2366363c8e48c750eae51da1d5c75118ea56148d98c2f192a0eac4bc47518ea230cc3ed9553191a363c9d08391171a09ec5ed4751a36651dc3ed87508f2b102469292328f23304460591b518091e3e32588d48ea31d448e4476f843241d23add26f11a91d5e1cf8b93050646f23a8cc1107222cc41da827b17311d3632588d28e930e7c7b2450d8a1a300c7948c108e8b163400f450d918e14323a1c01f02b21742286c50d0e5a1d0c7948c1c8e87482ca0a8f29274239eca358741974e09445ec473d8c2213d48a546ef9192006a034c06910bd15f62c486ee8a1b23245e7864b1c4e308a275c4eb0afa14344b4472da4165602395cc7111ad1c964e98c911a72258a043c33d010d1c8e5fe985b18c91c7e5fb8b8721761f245d1803917f11c7662387e118351c6e29e828100910bbe5e48bc105de2f0a38bcbcd17822f0c5e586170dee4fea385ce3717511c1e5e186f713c51b965e0867717051b3605b83b51ec50a0e1e182828cc31f14a3b83c3060d192e1d580b68c671c3c0b7462581b60744099461fa8ee108463a460d9976240c3748c2a8beb1f2462d45d98b5a1cd22dbcc0927422f7a2d6c6e50dd230da2cec7e1184d0a6e2c7829a8ad3351c92d8c2a82df05bc327455f982a0ecc5dc437d84820df2131c2631816402c601454b8a960e7c7084263873e2f841318bde8aaf) (ReplayFast.packedGroup 6 0x5d20b4c83f1192011c498816911aa0e440f682a11de22f2438282c38ea25052150c39118ae30cc5e786f70e0a0ec412487511e2a2e64611846d04ca076c27981750bc2175428587650d5a290a0f6c04711aa05a4464814f06f230b45e490f307620c4c5c980db222250520b4c83f119223540b4837917921c141d88b93058650520b4c3910af2011c498816924260a8438280ef03da543ca4596b716450de641f88d511923bc4023893107221f34a958bcf18ca1c8c38283b10eda29445108b990586482c61184f320e10b0e1c1804685430efc124945f1e2a0e740ba82650542142211bc60f178506762408c5a82f7089c46b416982d2011a0bcd705008d05a62c682711505053ea3b88d0822f1a3c023c8c7008d03c62d88596808f03c402388c90106045c0b48c7102b6358cc284117919203c40418047022e018c0a786691656311a08bc0f102d20a640fc8379119203c40418047032a1c840b480b7131231c40fc91b9053223a401c86110cd2311c5d6876d1656370408b83f90ac505a646480f1029f020c46a40f1808e23240ca864b01e20b040bd8c7511ae0b0c0bc40f1808e248c464819501e2053c32b816900c618cc0bcc1570cba30bc6678c3282d3053c32b8047124618cc078814f02f22abc464924d1ea2195c02381950c9623fc0a58ccd2be605a43038a3513a606740aa865d2309067690b804682f3195c4648047032a192c491845f0c6605a632e8c2f192a30ca0a7c0f11192011c0ca864b02d2018c0a7416981e2232402381950c96248c0b4870f27d64e741e981791ed6120c66d81a911ae3504c204179808e05a407888c9032a192c08b814e82d303c47a888c9008e0654325892311fe33340b4845f249a2abc51a872511ae1f149dc9841009619fc3038f5f0da2055411b8091090505a6325814f98ea235a078c0471246053c0b48d7702f2195c422870f273a0f4ca4d85f9090603c42224179808e05a4464814f1aee0654325892302f21c3c9ce949b0bf203c490588d682f3011c0bc8169191623240ca864b0852138c0ce84938886235a214c1950c9610a46058c1109031f6c46b4429832a192c53481950e4218447788723138a235c3c48e90822f248408b44099982332a151c713054627aca1342c38cae011c49193eb291e17bc1e9848128d617ec64c41bf8f9230320bdc2c3029e21f44f54145a82a020630f88d080d3184447286e90d5e01a42238f5b1c0623440bd8aa30b46151450c869309a616fc2c08cb50be101a635786e90c2223940348aa515462aa45128a19149a05f4317862d0d26395c0df873509a6285c0a240698d5e1ba430888e5087e351c7d289030102124c03485c90a9d0f6614c839f03f10de69d08719188e1f24624417d8d7e3d62040c6af0dd223946a38497087e26540408a470e6e124c46a40818c22348c040417b8c22351c3578ed4816f19a46254047918e011a040ca190c5e051472b4047808e020405b8379181102de040804702f619a405b408182fa011c0408c0882fb011c040817c87571c645f0417d808e05f41ec8c470756011c623817d185639ec64491b3175a0e4475b871c87b32f7c1cf8d8f19124e845c88e970e3905ee6238c490f9230247538e7b02f50eae6c78e7b17221d2c5d6437998164c9c60642718b2a050a0bec8c704e205f20c9c3d9032616ec21481530ba20c0c15f4271808e020413842799c3a2b5a138c8c7008e313462387db1812363c0a48e7b27422e445d6828317bd02060408e16824b30246268c49290a4e846428d0f024a2f7a0bec04718ea23440be81f98cd230220becc7511a623441d98e1302f716dc092c15b175902064648082808f0eac0bd80810cda011c338865d118e2324496983b024a096c32588d310de1ebc12887c91725049641e82791785011e1d58047118e23240bd892d221e08443fb8bc1183a42f45d34081918e23240408409010204920b3d69317f22f2c418890505d65c5a092c8c7016f23240fc4081875605ec02388c9125a443c10890611461011e4638047182a05ec1d58c5b0102318c05b86570cba19b461b8c27024a2abc60088c92d122f4c2838bb915ea18842ad4141938e1fac51a40b7808e316c0408c6311925a2469c4081808e05ec1d581412092157c46b865d0cda30dc6848c26808f231c0bd83ab111a02047a8816702fa0de45678c0f181630345f686110f9223245df80b7167e24ec4d789c514ba4abc419883521d6235c75586450ce225744e18b89008e19445d2820b04e10de60be8167010205ec1d588c906f24ee4c2081f90cba19c442487c9185a1ea45c94849985e2e543d4c2f51c890de67a8837911a219b413cd83b11a6192c13c8bc086f318444728379154a26848d9970a86f3129c37b8c3117e25874617417d810205ec1d588c902fa302c60680b706f234e432b866d024a300a0bec08102f60eac0be87a9308219e409247a982f623240be87bb11a5049613482c5003e11d40928f7711f653a20bec3ab119205ec0b3808102fa1ea41c886cd0c964b1c8308f47179a2f0c285865d0dee3b2a3d4c0811192234c0fc87a78cba1c7e61687c9185d1b7e30886b92cb505f60a581f882cf05ec1d5892d0af2059c2c485d1228e5c043b286050dbe05f447e46df8af224b4b9c4167919202040b38c0b181a02dc1bcc1571a71)) (q (ReplayFast.packedGroup 6 0x46e4241429188e2027206ec11b01ba02ec10682910a9e011c1978803125e3eb42198fc91b9623f49af830b30a9008e3e48c4917c6008c5ca454f808e0cbc401892f1f5a10cc7e49299261e39248738e4a89070374c30429181ba61044e5811b8176046c02381db079619ec1168d06823702ec0238a3d01ba0834a35811b17a6316c5ce8c63076234e2106c09f008d046e10680bb008e28f406e832f125e046c1df848303460a442bc857d0ba21cfc32a839d0ab64c24355801e8523046c06e80bb041a011c19783bf147a51ac3978045008e24bc1df855b0c2228f4c208f51009e0cbc12d854f07a61f1c19d8349068e2f245618bc1179613cc4198835052229745298d2311461ae431642918c223aac751850f04561a6c148864303fe1ae47ae455b808e107c252454f808e28f4284d84111ad00460088bcc808b184447298411ea251ac51a897b141e29745288a2111ae34541e9804518a62e4c5e494d118390116446825b008a2f045e58cfb1d4607fc1158292808b51ac39e88350dbe0ec43228b8b1ed201121e9c5091799046e06e80bb008e28f408d420d8176011c51e80dd02360826023832f125e0efc1ce81a3261e007c2ff8f248347074c23684ca82376104a35886681bb068c05d87f9008e0cbc49783d3007214a47d6843301ba434c45a89ed0bfa007a06ece4921ce462a011c0c7067227e44628e831a4e26444e786bf0d8618c4761820d0412008c06e811a886b46e446a43d3834646e402380bb065e1fe41ad882c8347011c0d1843507a6316a21ac0bb008e28f419787f906b6006c0d187e507a7011c05d832f0ff228f41ad801b05a624bc7678e550432007c0e98593038e0f8c1e98be117262f2406384e3086a019a271c047083e10ee74284c8886b0d5c373898e86af1fe45108a2b196e273c9718ec304560d5a1f1c04703a615e44c743d38036239430883d307c62f0434b8bd906721e0a1f1c01b13c90f4e847876d18421f84008435b877e1d2c0278d2c86af07fc03c42d3808e24bc8bf42c38cf2138a05dc8c9015b231c0568047032a0d5c38280bb058649b421d95f305a50b0e1618047015a24941e980bb08de245c6608f1d06ae065430e835b0e0a262416943d3808e02b40ca83570e0a3a6c1e942c3815a06541ab870528ee0b0a1e9c1a318e20b4a1abc047015a02ec1ab80d5957203521abc047124a0efc3c342c3815a011c492835707a61caa05dc0bb05850f4e6d68046858731d41f140bb803602b40238e9b03463222056c8c7017631b462d87db015a562205dc8c70175016e87c87350e6e170c02d873082e305c4398400f84ca003a109c8e50c1902ee464821318ae2f3c05d8bb50e0a42ea05dc04704260f4c2a783c10176315c05682c30ab631c4c0e8c33189a17046388c650eda238c5e7802d04922ff4ac2952b280a1f1421a850b14fd156e3a5875c8587084c02383d30a9e02b4626855b18e260741e082c28ab7011c25085808a9f23240568213173231343358bce842723241094367808e118c922421387a602b4023854f0426156c2bd8bf708060d9c2c0cc751c250d9e1e0824909ba1f14905804b0cc20d9a2bdd24918e23214629802d029d156e9b8821289bb1d2c7d94213842602b4ae24213808e0f4c2a783c1015a084c62384dd17ee100c334858130391376056854f07a6011c2ad8c75005a51da238c0f70af611c45bf84dc8b031d440a442138fb6384c109457b8cfa325a109c7db0a9e0f4c056804723c215ec5fa84031de2195c63884a11892435c109457b815a156e02392491f65153ec3280ad13123bc2284c3b1172d141e05f82fe87a723241e9801b015a385c62643d38a0e0f4c00d850887a702b41e980470a8b00dc0a44509815a385c62345078dde3232159c2bf0565125e30886af1c451116468903111aa3f948de43d3919202b418fc98910590ace284874282d70ac41594169a0263a12056c8c7015a05a432e8c37008e19c45ce866d184e076c32b893102d60b1417883d326d63ddc18f954d09910f4e02389311c122a0a0b5d44f015b231c05641178cda308a056c3d302d2011c08b88c902d6111494f946b058a05e405680668853195caf984e328d5045e1e98047126210a4222811703b60f048cd80f7166e049c132948b1696523208bc1690cae0f4c2148445008e51ac08b8f771192125c23192450552138e1348234822f0f4c21484e3022e12043e944e382d20f4c214947723e255fa24bd521015b19c40568b82888b05a402389312be60f0446487cd088910a60b4816b8cae0de424186db0906011c1df893108521d7c36c816b0cbe0992241c047073a0862214c047077e17ec30084288903543c077442984ca05aa1e9c3d318ea10a2222c0670cba56fa1e9c3d328ee10a646483e38036234a0bcc04712623a140bc43d382d20de418988c9003619c43368c8d172600e460e4383808e24c42bc857d0b121edc3af85af09c90de6023814b070657ca189c30d24de19b401c8c2282d3231c0b442a19dea321446a8c1f075a13ba14bc3cb052d07b619d86f71a46271c4ef8a191276186436f90cd08f21dec3c28645103215ec40e874707c505a60b4819d11a105e69f68f7702f106763c8920a82eb0e7400f4169b03a011c464883f02d231b45e9944f033a0e4477282490ea23c5423692132362) (ReplayFast.packedGroup 6 0x235ca3584290c0e1a92044c007090202245f080a78fc63b7a044c04701122f24816809d8f8a0a1a044c367008e001c24089310112181c81c86a508510226003848128d640e2008c8c90021005e4c4803723710046463809d015a005c3908011000e0224094898923720a6474b80dd014e100c2b140dd800e02dc3348c47175a2f1c3138c48814f011c0c98b050702011a00bc017013b31c40444017815a005c044809993123a5c8dc4089802220b200bc0110036005c33480070089005e056820d008e004400d8007188e2eb45ef91e3178e0ce400b8c490032312c04e88612516107c82082a504a605a41f740198c22082c3f1876d0c56235a00bc611178e00445ef8339188e001c5d6820b0fc602b410691e315be006c023848f11de1dac4bd809d14a227141eb878d09ea105a008c8c9118e011c05d892f002e022404c841f08c62a5c1b3924900223e8c7df84c9065a0af47dc94630032062c1bd4089802e02ec00380470132107c2318a9706ce3ea404482b710464a14987825528c50276382809d18b62ee40949038813b5c34b2b906a813302ec00b8273000e100c03340238cae26242298c9701ee0f045a290a6802f011c05d892f002e008c20f8463152e0d9c2ad83c1156a3e8c1c78fbf099207ec19682bc804731c402380bb125e001c011846f032a35543828045a772235a011cc71000e100c5fb942f1779005e02380bb000e018c00b841f08c62a5c1b38fa90112208c942930f1f2206b200bc00708062ef45f8870523910046023892f083e118c54b855b02a605641e081df06f61324196847e800f231c05d80dd008e004400b8a3d000e232400d8023008a30da011c0070176011c00b8a3d0022037400d8023008b3a6c27140238036316c2d08c26800f02ec0238017147a00442cb82c10412318c7a88c5b184e1f242d188c901ba30dc30b80bb0b2e318c28a866318d20434557836b04b603e45e98a811c6e3e5c11280a714ba0ec442a86f9000d005e0088047017624bc06e80451192005c61b8c2b185a2f6c5e1872107d6018c19c8aaf21e246ec55b8b8d013a305a00bc0bb008a011c49780dd003631c40bd80170a1212f404c81dd0d21005e05d8011008a0474098804702f60fac557819501ba31c400d8617065e24bc12d853b10063eb472184330436005c01192a1097a439c00f40239ea2008a00bcc4717c2005c5c940238046235a10dc047125e02720bdc0dd18e2011400d80bb002204740988617008e24bc62d8c5117d631a45e985ad067223a43b689f913f63b1446b809d0b3904c6023892f01ba232403181cd17a6316c6288c630d5e16b42608aa1013a309a08ec0450022011c05d832f125e037439088c915fa44945f5801b17a63334098811d1fe20de4393842f18c50476634876d17d60ce405d8047155e1e0c0638d3913ca2e74631811d184d04c639080dd224a05ea022c011008e02ec19780dd077e086c61b801101ba02ec023832f077e086c2cb804518a216b489281311ea22324112c0bb021a2abc30b859718c6011c197892f01f2192476480db0a2a2dfc2be8c268437011c4978cf708de3f3424e4131808e0cbc49788c900c6153c5e98c5b261e089c23682250435011605d8597021a004406e872111922bf46e8912518022f4c3b587c9199a01146348aaf0b0213541258c26808b011c1df832f125e153c987846d268213141388432802302ec06e804711fe00441698a3d0262232402283a9008e1fe414343a9803654dc2844045802202ec1698047147a23fc09888c900360374a9b8045185a37dc60b4045893e1bdc30b8045155e02ec02382d3147a037447f8011026254dc197892f249a16543fc84831d9215ec285822b0f7a0ea442381d326664ffc220860508661322241d24d0036120cacf8bf6890716bc3b68be109062e4a2d7cbe509062e5a2bdd24d0036185ca9b8291146a15ecafc45959ea2539c73b449f817623fc00882d30262011c51e832f125e0374464857900361a1427187f91d9e127c00f83e38b1a0f8a098c131008d15ee4e992e31016235a271c14b0a1110be435917a86f3011c20f84e31d0a3fb400f42d381ba31c4008883e808b0044464801b008a037405d82d30a19011600880470176232400d82d301ba011451e83790a1105e60bc837b0bfe21949ad40458176004402388c901ba31c400d82d3125e011404e89b6808b31c42844011808e02ec19780dd077e04342bd8aaf0b2e16543978a3d0b4600446178bf90dee232438b85af067610bc02240118af602ec2cb80dd008e165451e814b308216c42178853119200422d8c57b0176165c06e80470b2a28f42d18611029661047a8810d155e0efc2d88c2d18622fc460b80e109aa092e46b824b14a2441a2d8c57b0176165c06e80470b2a28f42d198411ea2043455783bf0dee3d0c5f788c90b5f18443978f51065e1c5c19d80450b364cca2d1c047125e0cbc1df81a3147a03742bc839d003e17fc2c595188b2b02ec2bd85948b2f5164023459581ba31c447f804728b261842c0c047073a0cbc497857d9006372a2bdc0bb008e0efc197892f0a9e4c3c23693d70995153e1048047065e24bc4598fc920ee208a086c047077e107c231810c8907115467f429191ca1bdc32440dd9192231c06e411b8c222d4206ec11b008e02ec49780dd0522))) (q (q (ReplayFast.packedGroup 6 0x101e0028a3487d7001474043e9800a27521f1c0051bc90f760038af287b7001448143d1800a1a521dfc0050d250ea600283dc8713001c6334383800a241a1c0c00712690dee003893886f3001c5f44367800e304a1aec00717a10d460038b9a869b001c6354331800e318218ec007189d0c5e0038c6e85f3001c61242eb800e30d216bc0070dc10b4e003843c858f00141ed42c1800a207a154c00718b10a9e0038bb6854b001c5ff4291800a1ac45ae42879f3a007a139c6e3052909c614083ef06063a1415f856b052909560038c8d18d5094e003833b06722ffc5f4941b0145021e28b8086840b24cc98788ad115e17fc102424b80e60aa458b4245800a0cec69a4187830e1ed20d0c00729dd017668d8005089637944828d73034218ec3754059800e00146098af317fe58b419d83f902da3a348418d73028e5c5c0de849b05d6173c4e0831700b201742039143058d078622581e0845b20942e288af05f20cc2113d20b11a508960038be92ce2166c1bb421ba8ee234a108c44311a508363fc92ab10c24364bdb8f3b286e08649aa864e833f067c087420b8ff2043c430937684132d3c00f40ad83b202b2103c8610c0e1fdc6894205864e007a0dec005037907ee00d83e90e09078e41d830c83bf0d44a2e41dd972249245fa40198032013c12482a708da4c7a0d6c989086231c2091c0050d820d3c1a689570245027604e810e832724cc0ed91ab1c89062e00286290c462db20bdc32f151224cc1df81a30526091473892088193001420986cb019245b20bcc4130d9603248e0416981ee2dfc722405f80be190c50f869b0be613b42878546827f188c00a41318b1219e430396ff0ec217444999700825319e430396ff0ed229f410c411d800a183ca028b5f1bb5043643087f92f6e3cec0c640e187860fa413d40dd800e233205dc58920e902b620e843a813b218401f408992660cbc1df81a3054d011e89e86d2808b056435182ed0da500c6430893312c9006619787f91cb900160028007918e23240034011a7863b9a003c0bb008e004449880070032265c022809d01122e7c018936b1eee40b41968b81040a1324aa680dd26c62ea2018c0310021022602380111262006404e8997008a02245e480ad26d63ddc816832d17260814264954d01ba4d8c61640ad808e0044498809d00633cac018409d800e1f1410893b8808b001c382804517a5022600c8047002202744cb8931000e022204ec179008d022681c865700624dac7bb832d040a1334264954d0112556c24683d1038e439cb84814a8113011c49885e50ece17fc1324031808e24c447e8a830c0a44fc3af81d314fa12ec017d3bb003d00660088019005e001c04e80310e0a022204ec01100320114017808980220f8c003804711ae1f149dc90d326ad0116003804707221c14070402f8af2011c32b83832be60aac0a540198022001c023802f00621c1404480191772083474d804517510226003802f00621c14008804718b6083474d8c2d008b19740224019800e00bc01887050022011c044801918d2083474d84ab0089006619c80070e0a23a400c4089800e00c438280110112154c5f2408991d21f8c008804711ae19c432e8089015a117c5f5929f186d02265c282c1173900c618e8bd2805f011c0088931000e23fc472802f06d6006c0188baf17662e7c3b683390c222adc5d38607013a2e040ed82ab0cfe02249b58f7726b60cb4350888b1eae132204ec671018e1e0a018c02f06d6006c02380111262001c04e8bc918aa00c45fb841f021a076c7df80dd185a19740228089092504360088047083e0dac00d8931000e0f445c993cf0ce2011406f85ff10d612ba06fce85003e074c26340318022001c22a8b5318a600c40448443255e3072018c047002224c4003804d172640b43e284430c0e00c40f18c2c813b00bc3f1809c81bb011c0ed89310cf6071c2ff86a1095d02761b580072171022602389310556181c3fb94a6805f004400380470112076c0178ba101de0f0411682ab166e110c5d3919b0e1500be00880470112076c003802f17922f8438283c1045a0aac8c4402f8022011c04481db1262001c3f1802f083e3efc04e870501ba235c32b866d062a0bc41628bd881bb0f04252409d808e2eec1e080e0805f1f8c00880470112076c003802f179a2f9438283c1045a0aac9578c20805f1f8c00880470112076c4728931000e1db4056839100361c148d5822d15862ef404e82ab0c222cdc5e0919b09e62f0c37b813f005e0a4406d898f090e0e22017c4f30c22011c00882ab0eda076c0848931069240ac00f85ff0eca17740178a5114b2349c27586310dae5aa2017c76d008e20cc3c6802f1506133c97f40ad8022011c81c809d003219b432e924d06762fbcb8580a7878207f204ec04703b62eec1e0866d045a0aac5e0408991ca00440038047090202245d78bb3173e2e043b686110ce2031c3c19129013a001c8168b808113001c240808918aa029c5cb408980220224003848111ca02b45c18b93170e0cec00c40ad802202240038481009a23940568ae317922fdc3088671018e0cec022902d08860b5c61686f703da28bc7ea90650a16037c08c84e90c6204fc5108a2b13ee13544e784790ef2081c1ae40ad800e12040534089808e001c240893101122e4c5c287e306ce) (ReplayFast.packedGroup 6 0x1ec7428209261e1a8c0b5c57702d61b4a02cc0510126037422e814d0b1224cc0ed96130cf61d8c30285ff0da64f34742907c80a3024c06e805118c60c5c5e98c0101f200044e98dfb184e181c3fe80592b5a30548e48d0f0cfe30dc5dc8589230e012c32d8beb1b5601cc7b2851f843a0cac115984280b30c5c6fd8c270ffa100422e8059186e3334634865d0ee6235c209851f0fae27140638bb919fa2e7419781ff244d0b0e49987ff065e068c102405180a20b0c2f0c14b11a90b0e028809301ba181c3fe82c30c564dbcb3e82af000227c455188d502ae111c74685e709310b0e161833109fb151c46b87d7147a0a9a02cc9330ffa181c10285eb03a616341968058858706f42b0936e837b24cc3038aa311aa57ccb8482ab0dc61b4c1ed884713490166369876480a322340288059037a0b0c18cce2717810b0e446809300a201640de967d0b120b0c18c88d30bc213967138c1e86335b6c3d242c38c6e1cbc03380011546234c46a946b04a232cc27e84e5063101661ae805904b6140a0dec0930cf2181c02885892cfa06f45e58bbf177a111c1619191179a37a42f2c96106231ab49d742c381260b0c185cd0f173d0b0e06e86790ffa181ca038d8f17063d1c29282f0837b0144b3e80930b1218dc39781bd0586234c2c980010bc227c45518c5d17623034b49831106150b0e0de80512cfa024c31b872f11a6019c0008aa3094e0b0c272c0011546274c19d8cb309fa2f8c21d85ef0bca1c0a161c6790b121ea409887b70c9e15dc2c284e526120a520dec0512cfa024c2c4888d101e234c1618593000227c455185e1181a06f40b345e18c8a1f5c5d0914723ad164e5f68bf91a1e2e8a161c05111a60374407967d012618dc397888d00ce00044e989f115460b0c65984fd17c630342f2816689fb000455189f10c8a4af45eb830b837a1782161c6070ffa501c16140518126037422e80511796164c5e0405181ba024c22e866301ba024c22e84fd126616241858b3711a623543e2865728d65b6cab690b103b60cec00084010ec6274c55186ad0da6166c19680bf0266036ca9e80511afa22ba185c32f01ba1ffc04989331f3e372c18594af02991a165e5867d9bf62f0233ac5890652072c39f85510caa03fc9de80fc8cc70cc42fdcdfb05f1164e3ea8ec689fb0374049845d0b1237fc27e45618002019a27ec2050953164c46a445d92661624b7f85eb065a1b4a20ac33105f20bac2718d9307110fd63eb87d5174d092e9e6824a8743234c46a86dd2d86198c4f44383865e161c49993cd074108b6430822c81e311742f287df0d021bec1ed409991aa0264638403f8fe22184478803f10462ac4bc08797193a03c2049c0dd012609ce46a8c7103bb46e43c089888257177c247836b0256184437485fb070616fc5228943032e1cda049c093027f385c6248dc7175903ee1b583d7091e04ac03682911489024e07d80931c2e31245e388d518122b7c18e815b17be04ee09f85188127024c644412b88c60a0410483f5108e208413983da812719d470b80dd11aa0f5c19787ff0ce246e44c481dd0796158420a80930256180c09d420985022a34412882308e612a415b856b083a0822273c63d03be00849e6858f0a5613f427341df88c649240ef46759c2e31245e3831d17ea234c46a98670c8a06b45ef466b8a7225ba330c33109d63eac1c4465f88f6193a328c09310ca2c1a02bc8612516208c02b907710d91926123887708ca0adc91446458002274c0ea87a325c518f6760839d2b79066e4fb878b03360f4208dc7f9033d0016002811a80b7001402d463b800a36520f6c00503d9059e0028166828300140a04513800a144a235c0050dad0a26002828880db00142354007800e01b20f2c00503c90616003818487cb001c1f240a9800a02a2319c0050d11097e002825e8ba7001c2e9462b800e570a313c0070d3918860038d568257001c0954267800e099a057c005015d187e00387928c3b001cbf940a3800e028a082c00702091866003867488bb001422e460d800a34ba0a3c005028d18060038d6a8bf700145ae45a5800a16920b6c00502d917e600286fe8bef001478045f3800e2532230c00708c117c60038df481a3001406840b3800e02ca2f7c00524491796002901882c700140b14203800e080a2f0c005128d177e0028dc289bf001426f4311800a0c422eec0071e350d6600283588bab00147c145cb800a23d22e4c0072ef1171600391a88b87001c98a45c1800e4bf22dfc0051f4916ee00385f68b6f001c2ef45b1800e31da2d7c0072c01168e00286188b43001ca9d459d800e2a9a2cdc00522d9165e00394748b2b001c3e54581800a5d8a2bec0051dc515ee00397e08af3001ca52436d800e0db22b3c0051bb5158e00392dc8ab700144ba4553800e45c22a7c0051095151e00390848a2b001c7234509800e159a281c0070ea513d6003956e89e700142e544ed800e4c32275c0072a29138e0039596899f001cab844c9800e58e2260c0070a0512f6002954e895f001c6b044a5800e3aa224fc0072c591276003956689270014a024487800a1ce2030c00700c1120e00292d088ff00147314197800a065a229c0051cad10f6002912c887700146b94433800a43e2217c0050c7910a600289f8883f00144d04417800a2312209c00512f5)) (q (ReplayFast.packedGroup 6 0x261c200833b227602d43198777051105ee3fe8607261e22c4162976f003d029e0008aa302f61fecb8480a70dc659920bdc6790fae19140de8dc902f6475a0dec0a703fa0f2c5d04187830e01440ae418797f2234c8ea87d7170e2e8c1e581fc808b01142f080450d0a011403c80450cc601140b6c093281e2354a3580e9aaf2234c3ea87d70c8a1d0203cc4b318c50116022936f00f20114049801919aa367c33f80dd0ffa181c07380e9054901e602280930556367a022c09301ba181c00c8679008e01e45e9835d177a2efcb3e86b7088e4c94022816280f3037404980470cf2006403c95ad01ba057419d80e92cfa1fec46988d50d6e19c43198b890f3637a20aecb870ce21e9203cc0dd0126011c00c807918c60c5c60080f92cfa000431988d313a61e7c3eb8af917721ea45f5407981ba024c02386790032014403c80e986761ff4303833106ce127c1fc8611012e5c5c24d830f03761d84371909907124c3c23d409793e627bc20f8d1b11a61e6c74640798126006406e804700a20cecb3e80011546234c03c86e321060f6c606879b0c6501e602386790c0e1d840dd90b1000227c4659849b181a19145eb4051854a2fe45658bed0c22234c28c87d717aa1ea45d140478cf2181c499875f04320c9c2f540458dc64eba00cc0dd00a2024c00c8047012e01e4022953711a901160ac858d0122037402286070d4615dc369829501d2013410382e10b3103a63f8832b043a37147a7879680f3025c3f890d300f203a4369816d037a007a074c07921a603a40c34147848e5d3a074c0470fe2162c0744079a1a601143f8860700f21b4c458832106565dcc787866680f3181c0a3804d05c201e20a3c5832762162c14d824307a9025e02280470fe2051c2c6815902ba1a8c14a85852332571c3cb850921b2025a0aec1d102b2163404887f10c0e19fc1b187610aee1b4c176847702ba37142cc8294828f1fc4869814702da007c0c386d3037b0c8445787551161061e86987f1003e011c07487f12f2211ea0b6c045008e1fc42ff858b01d21b4c45882db02bb0b7416a40e981d2072a0a3c6070cfe0d8c03ccf0f00f105067a385270b0501160a084670089050649987f121a605040ec8146828324cc3f890d30282051e45688af0c0a204a0a0c9330b0a107434f8698826324cc2c393cd19e5011e3f885891caa011c1b9807902b21a8c173858510c211ca03cc7f10cce13fa023c7f11caa162405d8ecf003e056435182950da6571cb9340198032335400c80dd00a21fc404980bb008e309c8008b9c80330144049801926de03743f880bb008e1b9446a401980a2024c446801900f204c41b382eb054a127c1fc816d21063a342ea833b0876051cb8b849b0b9e266c0a08f1306a10506175872f021207242a38794826301e40498051003203742f087f10c0e039e157800113e22a8c46a8157088e36e4b8b4079812604c402840478cf6061a00cc72f01ba04c40a083dd05d60a942a3804705f201e41a88385054e00641bc84c906ae33842b184af07fe0ff4278845a80f3050406e8131008e0be42a385af00f24464153407985f20a9419d80dd00f60e2417583dd12661fc43be825b003233cc1bc84c907ee05740de89d3145e089484d85110456039c03c81ff1e0627144ee84d50ef21dec22841bd8676271c4ef85a30b4a3c0c16386c905923832023c9330fe2181c7878ac5003e074c2c680470ec905060988561037a1782098c0dd0fe2235405d8657030e51aa03dc9330fe22aca02cc33904650146028809301ba0164631807b19aa30545e9809301ba16246fd88d511a647546878c270cae1f145ce8bb90c0e461c32d8f47009614946d580730656087445883cf0612071a03dcc630bce0e0c5dc87d722421174259405980b24dbc02c835d1796014404980dd0b1201ec5df82b123222f344698dfb11aa363c68787c51782195c5c18b9f0c0e461c32d8f47009609648ca85251b563d3c1d08073052a0fdc10e81590946007a03dcbcb0126037422e867c80b3024c06e80590a1a235417286572be6052c30387fd027a3d1c025858b0bc636ac32d97d300e5016602c809301ba1df403d84e5181a0cc4573858911aa47545ca918729e22f8c40a8015139218a40f0920f0a6901ee03d80590262138c0a083059c4e0be20a0c3670126162406e86070ffa19e48ea8d0f06a20a9c8c3865b009617141bc8dab067201cc28f857c8263024c2c4807b00b204c46fd88d518063084a35840b0ee6451c93a8bd915460ce40a0413181ba024c028805900f6162431b872f0c0e1ff433c88d311aa47543eb8689081617940988b9717021ab4369885307423c1c195821d0882112c226844f0e0622c43cb8b850b7a4d7c904888b060a13ec1c78d6d01f9179620586790ffa181c2c491870cb604ec42983a1089617945d0413b95d604ec5f246898cf21ff4303858917122e9432d85e59e8e012c12c85250a4236ac7a78073052a08740ac80d7079a007a1d0c5e5128101ee02c805101260ac403d8c2f2b6e303203dc09300a20ac42f0807b05cb234c8e487d7175101ee03d8d9f027b181c09e42b180f60a042c485d1052a1614369855108e60ac498794dd140d016606e809300a2179c1c180590742024c02882e500b2367a172c9332e12076c155858b0b1a1b4c172801e8bcf) (q (ReplayFast.packedGroup 6 0x3a65518d4f01d2151c83140e98d6e5ab204bc09301ba009404780471b3d023e49981db078246ac04780910849023e3f890d323d1011e06e8093004a011c04b808f0e2241d40a6409781ba1fc472a90d3003e1b54bc191592f22025c38a946b12ed025e3f8867b0a9a197a023c093004a037402380a70e2212a2047c08f0fe239540e3404792661fc44c04025804a178401280470032024c06e936f012e3054adb8c36812f18ac6e780972b6e30ba04bcdcf05ca1844a218e21153257cc32e8edd004e2b5c4498bda804f1ff4303867f027a3d1c02583c30bc636acbe9807303ae04b2012c01901260374012802718c612cc30387fd11a636443eb8b9d01f22ee2013c0e9063203a40238027181a55e4710402781d2011c013801901260c1404b810681d3009404980e9179604843ee40e9812603743fe8607004a011c00c80e906ba140c07c91d506a103a60498025008e03a4090871481d3024c06e8025008e006409d815d024203a20b1c0ff05150486388812082bb19e43fe860701f209a43088d91157614645c240f98cf21c440e880f500961d8400380f882771c446c88b89024303d46c640f99b565cc40994025808e009463184b3062e2f4c60a801901260374a218d9111a6388454c8b9d0fae27245dc817b0f5231a45f585b70ee60ce40c54025804a1a1401280f90242307c88c8bb0824303e4012804707ea5472083c3f511a503e601284e5004a011c0138019012617ec04bc14d0fa2184446a866d15a6300c28c8bd8804b011c0128bcb177e0c2c04980dd004a011c5df8bcb02f6516c5e6809701e3363c5c140978ee6006404980dd0c220d7435b8bbf1586181c3d48f4704b22eec8ca850b09d237c4ad18941081e2a941a28343081a0e6c35d83df12d9009604980dd008e006401287dd012e03a66c888d30fae2e0204bc09706ce02d66c78350812f05ec12d86790d6e18446c88b89172e2aec205944310a6146454c8a931282272452f8d1b089a113c73f8fab0d161b8c4d6864d0a1607bc6bd4025812619e406e87fd008e009c00c8025012e2b9c1988c0d17621adc1428be301ee049c00f8475071e42c418482fb08f5025e06e80930032011c012850301ba024c00c8047004a19e4013861111a61f5c5d28abf288614645498ba11a3603dc093801f08ea0e3c85883090dc6488c663402582121ff4303863704b61ea47a3850b0a4a007c1719407004a31745738331181a53c45f186b70816205419c801502c6250476e80c303060dd2012c0250b8a0de41c4861124d20ce43b9841f1549009646a86b7012e00945638581159d025e3088097288604ec28c8a9915261dcc52f841f1a3635ec19e8e7f087e08e204bc611181e2f5c3b983390192107c20b8aa51db20146078896e808f011c2f08047004e0064049805108ce025c0a640ad9a462d5456a40978e22074c499867b01ea584c3b181b90c0a05fc2e94051808e009c049814d1266076c5bc83272baa37fc72f4047812603740138019008e029c2868093014e03742ed82e4808f011c2868047147a0b92023c7fd1266011c02880ad009a07f404b93cd096a546a056c0470cf21ff430389330ae636ac29285d3003e0c9c056409792665c240ed8fbf0431014602386791266161c1978a890ba6076435080ac804f009c00c8093012e0144631831717a603e460a967d11a6235468787d50cae2ee461395ad19aa1adc0e880f50096041c2cd405180a20cc42fd805106ba025c19880270126475431583510e2219e40e880f511a61f5c1539147009612140998fc10371014602880970032024cb3e80b517962efc33e844701ba181c3fe86b7218637a454e884712b2499c24c40b580a2025c013818f0032000455188d52cfa223433880e9016a18dc37b908302ad03a60008aa313e20cecb3e8c0d2d26059c35b86331d1a206c09040b580022a8c19d8e7f0d6e430c2cd8a991536009405a4051812e0064049940f177a057402882ae812f009c00c8093012e318c18b8bd3180203e420084b3062e318c0488607014e30dc35b865d131a235c5ce87d70cfe05545dc4097804e024c04b8bcb23922f0c33e80a783a624cc3038078812f009c0498097014e0cc42fd80a70662074c499860700f213f2053c8d5014e51ac074814a814f195c200833b03a624cc30395d900f21d9c35695f30dc606d42cd8103017e0c541e08134812f074c499940f0c0e0abc03cc7110cf21d9a013c0270cc6009c342802700f2009c2f0802702d901165fc87d517dd009e013862b004e4dbc0138cd5004e024c06e87fd0c0e006407387fd1266367cb84835f0bad009e04980dd0032009c631831717a6300407c84010c661dcc0bd8c68804f024c33c80dd0ffa011400c802706ba0cc4152833b0c22029c1b3849f07f2025c24d849923aa06ec187835111a61f5c1538f47009614942908dab003e174c0c487d9047e085cc2140a78c220cec19887fd040a138c1c48a811546234c8ea8caf0fae06f41a84027812601143568019004e2f2c5de8611014e2efcb5688d31bd22a643eb879b083e2e7c6c7924d0f522e0a053c8d30fae28f45cf40278c6e03740c3833b11aa00042008f17193e166c55188d315322a4c54d81ff004e2774053817b094e1bf433886fb016a317460696930c6637a440d8244816b000455192bd0d16) (ReplayFast.packedGroup 6 0x1abc468842f197601b43cd893b148d019e407853b0e0a1ffc3be832f075e31c4446806715ce3124617951302461b04709842f0fde3b4c03685bf14ce291453885cb10bd019e2478c7106d6223403383d700f21adc03d8a2f154604ac73f82130ad230ac42e8181128501ee6918279015901e6231820900ef40ac98740678e0a07a412087ff065e489c025830118e22ddc4688067067600045238aa3008a084c03585690f361e846158901092501ae2d686b100d90116268958b00e61544ae8808c807f00fc63888d130ce01140008a2f148e2a8c7ed805b185e307ca898c5d1da616fc42b868b130e02c42a182f302e21cea02dc7d5182e57f4610403f85d60cc481782f880230044005801b07220064499819309020cbc01f8bcb00b61ffc16186ce80b7002c1c8801b032612045e48a3d0dca3a9a01fc00b0722004400c801b032612041d88b95147a2e2ca358e0680331eec00d40118016006c1b58083091e03743be803f002200645618bd306ba2f1c5e58b83150a099c37485a7096e2894674861115aa0efc31681130182167c26980290e6e13dc3bb8a4513fe11ac14840198022002c041803f091e22341d88b9d17220d445ca8abb0dd21ac44c480ad096e291c55187370b7e016a008c00b0722006c06e803f0902020c19780770ffe004402786872eaa0afc326864f01fe5682008c00b0036020c240806b07220cbc03b8059002203fc07e80190b1e05d203bc24127a9004600882bf0ca901ae23184e680b314842928265004100fe00580830036492401f8bc717964d0c218827c807f002c00d8083249203dc008810901ba0e443828431237200fc02c986711a1016602c8331096e0be202cd1b90016020c247888d0d6201646318bf90b3a3294374833b0c222a4c28d819a80b31ac402c8001154612dc61392bd245e01960008aa3148e1b1402dc19700b5016625b8bee807f0cbc3ff80f7057e19548528f7f04c90046041801b16fe01943828bbc801700fc008800b124e21a406e87f114060712008c06b0c5601ac6cf806b0bc2002c01f845f007e19fc303807700d6002c4938011032a018c390805902aa1c4c756407780d600fc008800b032a018c39080dd0146016401385e080b359f42c9833b11aa12ac02c96c480d7002c01f89270e1e004403588d528d6181c0c8807903524e92035c00b007e249c387867b02dd00fe644803f0022002c7b9819500ee01aa02cc7730c6500fe01f80479c2e0c7201fc0110016065401f8c49014a303201fc03f0022002c0ca8063008e1dcc02a805900d501de8dc8e2080d707e446a40598016065419c8721081618ca02acbd705323882023c0b711a900fe008813f004b056c46a4011804a011c005819500f600441758379007e0cc443484b0807f1c8430b892904a6018c1c48a8113a6362c17c8a3d0aba0a9c02c8350802301ec00580dd03ea01ec012804700160654031872100aa01dcaf9803f185e2f8c5ca8bb10d6e0ce406380e3205a0044130826b00d500feaf9861101261dcc04f80a9067200fc21480c71a4e1adc91b40a9970a4b145d0409f9a7a2ea2049cb97258a2eca03bc0771762157488c8c1e80ef15740a583f511ad015603d8025008e002c0ca80630e42037451e80550296025c03b80930452503a04bccf9295d01563ff85db00a9024e92680930c2e305ca688b8c812754dc54089d3145e235c3ea8c1717b212b45c5407b804a322203bcb970ce22fec651910880a3385c62440478016009419b8c88807f2e5469e8b80804b027c00540198a423fba005c047012e002c431800b012e011c0128019012618ac6cf86b711aa195c0ab814b062a197422585f3178611841f480bf0282012c312400b812e002c5e98beb007e0e5c5ce403f80162f4c00c80470c22025c5f58c3700f6037401287f10f32024c098803f177231a402886e32e1232a2028cbb9062e0ce432e86b715ee014451790651fa64464072850b184e181c20884e91d7e159c510877b13ee135c1df40518d6e0ce4073400b808e367c03d80970032011c012809301ba04c401f861101ba1fc43cc877d00a20f741ae82eb0a8e0de415383890016446417c400b8dee0ce429d86070cfe0aac356811d00ee1de43bd80a9001628bc5068fd509b6142c2e38411147613a49a9405191aa076c308865702960c5425592952e121ab4371865d15ae2f0c19c80e70192274c551805081cf28642038817077d01ee04b80470032367c084807b19663354315924d01d2235437b86fd0df6055c18a8ad717e22f0c30c881503aa030c76e86ea80f70374049802500f6025c9268019008e18443f880e701f20c5c5e98c371772300463484010cba1adc000910d02f228bc0619119184e181cb8486e31fa6142c20884e91d7e159c5108a2b0ef227dc4e7847906c103e62f086072e1219fc15586e30d5a493430880e907ba0d7415282eb0a8e0a9c2648379071207b403b811d13a628bc55187790ef64b8c949863b045d03a646a83150cba2fc40818bc281cf024c012804701ba038614b85e0812f011c6cf80e1012e009402380dd0fe2024c07380e90296418a074c7f101ce181c33f860b06c6087c0798477084d039e6d48c8f07863dec7c740e1808e367c02385e1008e025c66a80250032024c30380e101d2011c06e80250fe2006438380e70c55))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae0b585890ba2054c15981430652092a019c033066a00a2033d6c3075a2732019c029006600fe6f68c95176100ce06e802900223254469945100661fea014c00b18be2f3c01f802880cb1a8c194801e807f00fc0058bcf0022019400d83b11732019c1d697c280cf002c01f981c80cb00fc46a405b87960332019c3cb03b600ca01fc00b18be2f3c01f8028808b1c0422c8274807f004400580dd061a002c93783cb03b6045c019c80102ca0e62008c011001600cc5e58a852c2100ce005801100660ec45cc8b9513123212019c0330022325475040338022002c2b240298e0a4e4a008c0110052417c019803f1bda2ec201fd05f00164e4a019d05f00164e4c62f4029802200a404d87050c8e3222014c0110016100c014870517962f3c5de92492d0d00a6014800b0be20044b4b8c952a150046008801b001600cc6248c95189900ce00d8e168057002c0658bca80230f2c00888ff0e42026c2378f2f005600cc051972d280240acae891ed050d00ce638800b0c4231c4005981d23e61ac43be800b199a23444e880011e2e58bc5178a471532289418d8c330f9e30ba015c46f07964292008c00b00222f1c5e58bcf2d0e002c5e78471178219cc6424011807e002c019924918e247cc01f8033249200ac008800b0be20dac63883d70efa002c24786c1024623440228ae718be30bca89842f111e12f424185bf246e250c1aa81970bed01163608c71001632145778b3d186610bc76987a10f36124a01fc00b007e0be42388c710c4100fe005834d1dee0c72019c00b0be20dac084803318e247cc63889d10d82000454f8a2f148e2a8c54c84331fb612f451284570c2a09342aa8ebd1d2900ce238800b30b25bb2015c00b0aa631d44688c710ce611c42e04029a4923222013c331192a0d32008c00b00226164469401188e23222005c00b004e006c1ca8010804f009c008800b00360224077950f0016006c0088027011e0372013c00b01060044005801b28b21c145e3802b0016004400d94590e0a2f1c240839108062ef421293c1280221ac12795d10a5a09741f38bc11f6a2f22008c00b0022065432580270022002c19b801a804f002c04180110016006c1c889290f0d004601480110016006c1c8804517a62f2c5e1802709021b341978933007e0b0c2c387ff07a6516c019805b24d2110426584c503b20b4c51e827680b7002c1c8801b0d9a120416183d3154a297c6c98a3d178100fe0138011008a2f0c5c1866505dd009e022801117862f2c014800b003600fc83080dd004e53da01fc04500222f0c5e58029001600fc07787d723650116014801100160ec4382864b007e2e545ce800b07621c14325803f171a24cc197801b07220374161858707a6214c019862714ba364c51e8b8a8067118c019403f92660cbc005801b295e099480687ff01b900a60148bc7179609f4005801100522f2c01f8bd3025e2f2424087ff17862f1c6cc835d1586020c2478c71046e1a0c36088d10b4e25ac6f08ed30f4218fa01fcbc329ee2f4c0978bc70016020c2478c710a762f0c6cc835d1586002c1c8888d046e10f436088d10b4e1f5c5128de1173e4b8491b86410c7e45ac23e80bf01b61e8492f848680530044638800b01060ec406e8029171a2e445ce8b95007e40bc5c5403f8dda002c1d88abb06a200fc1e995fd154a2a8c6f08d4f0a7220e441b86530c1e4264043863e807f14ec376800b07622aec1a887050ffe1df4197848f0036223430781230d8210bc2df80fb00ca1f1a014c0dd0efa002c0088c710106006c4468029008a00fc6318e07184d00fe1d8848f06d600fc231807f00b613ac175833105f20e242d793fa80b731c409186c100b62b9c6178c1f2a2631747098505085e14fc76988110925016e0338aa300b62342033c6c11a46353c535807b00da09e429b829d06aa48dc31786351862305ca3f88bf0c2613c433582c10faa144c2bf404581ba00a4005801b01061c143ff832f00ee0ba2014c00b0036004404180dd18e20114014831718c631442ee8ccd18d2048c3b9841f08262a64510853706aa18ba014c00b0036004404180dd008a1c140f4822b0a761df4638806709d60bac18e83310cc2138c1c485af154a2aa43b99099144a297c52687b3067a0d3c19f817d0a2e00a4318406780161c1400d82f5010607a412080dd0602004402282bd0456012c29d87ff065e31c4446806708c601e403d8a47154601ac88a821280f30fb4b6493cd02b216d406b406d9a9e3f0c29b406781ba1df400583b10106123c0088c71111a019c5738c49185e544c5fc84c1024610bc2df806480cf002c1d88083091e31c4446806714ba2a8c0368adf18562fd46258d1f087a1dcc93484d5152613cc41c88370e6501b663885df00da4af47ed868b141601e437695fd2a5e019203ccc310ee635ec7d584d92c5d01b65f895fd17f5019e0008bf52d162feca9381232131011638281e904821ffc197922700960c04638888d00ce0c5c6318c510bba30dc666804500f201ec2d68a2f148e43b48aa85d901b6142c2f485a90add011661b831704822ddc6008045000258bc46885ad145e1e748aa40678e0a1ffc1979227009607a4180877d18e2019c1ee84eb05d60c7419885af00da0f5c03c86af02562a9421788c10c1901b61ee8241065e2ddc15280450676) (ReplayFast.packedGroup 6 0x3ac2001c03f00660064000864b01ba1df40068799008a00543f38bd915a60ce42258002808b003401980190002192c06e87f322b214a442387bf045601143ab8054808b0ce4225857c807f000432580dd001a002c02c93f08067009c000864b001a002c46a8d9f0f72052a013c0010c960374006800b0066011446987e9004e00fc0bb807d1771009e01980010c96234c3f4800d0de2009a022c0330002192c06e800d001623fc00a87e9004e00fc0bb910b1b222e0201fd743191e3dec726403380320004325800d001636447108b992216045a014c0010c960112013c0010c9600a40138bb8805300343a5947d0299009e0058efc803300043258dcf000200340058c11002a1f9c60187e9174a00e48ea8b88802b00043a6400d802a003400580270052009c000801918f2005400687210016102c0198c5f17c61f74a2186b706722a6446985811c420d6476e87c528a202fc32b866903fe00fc19a812500961c3c136806717f20f3402e8409003e14943d6405d802a003419c8019000231e499e822b06ee2dec22080db00ba2a3409981a523d9019e000801918f20054006803317c60ce4013840b0e421adc1ac863303d6510c54e895915323b744e480dd0efa5ad411d8748806700540068027199e009c0198637002a00342058019000231e4390800b15de2f9ca2186b71b220ce454c88d30b0218cc76e80c30eea1ddc3cf86bd06ee2dec4c2844901d50176000800b24460412019c00b002a0034667802b861a3882013c001002a0034325800b181a325460840158016000415a80190066019c0198019000231e4013802b01ba1df46678ae717c653c419c8003800600548ea89c91dba030c0f08e9311aa01744f74067800231e464a8c0c806700640008c79004e00ac0058c5f15de30445f38519002a188c46a40298662333c1a640198052002c00080330032192c1468bc2806700cc19a804580160a3a019c033007e00cc0148001192a30341288d8f172900ce014800b18be23549378251272500a60058001024a000416f40278016009a008c41b1fcd000601480111d360002014c001001600a41ae834d0066006c0fd8705008a0be48d682ea806700a4315802900020044005834d01ba1d5c6fe82f8805300cc00d80290016019c5e78bc300d603bc3f491b280d70004a3880dc80cf00cc00d8029001600040fd870528e2482c033806b1c56458a035c00b27b6019e9058c331c56308a019c0330052002c1994033806600a46cf405b8d6a2f0a019c0290002037407080108053002c00880010052006c0228705090200cc1b6404580020b3406e40298052016c00080dd00221d5c46987e71b222e2a014c05b000203743c080291bfa2f02014c00101ba1e04035805b005201146fe8c26808b002c000801101ba1e04022867b00721fd403a81f700da01dc03c8e8511a61f9c03d8a931a3601fcbe68067108e226c6a283da80ff19ec03a81c680f700e4861882f07ee30847d48649031901e66fe8bee80ef075408188470dc615b2036c0391c4e2f62035c0110cf6000406e800b01761edc3da852f0a62226c178804500cf0f2c3fa8323034d016e005875b0016000406e805991aa1e0408b40298002004406e8033005236441668ded170101160bb88d280670b348858e668053000406e82cd00165414924875a8043187c30040118042004418f40218022006c010843480230004008809b08de00a478a87048053000400886f1191100860008021003603743c08c888043004404d800b00024f8c382910b066500460058029179e008400d8391002231c400088d10f8a1fa435440298042006c0008705002231c446887c52299008664480118022100c010801b0e0a5c642404021800203740ee88d48023002c00080110722006c2508fb703410046000827301b900060058001069a0cc41ae801106a20ec464a4011801600041a6835d00221c1401f4011801600041a683310042000401482eb01ba002c1a68011075a46b417c40298022002c000834d066205a4010c01b1929000600080110066006c5e5870507622e540b480290016008403382a0804300048b08028800300040148021101a2f0a010c001005200443e78033003623440108481233603dc59b812704ca429a010c25112fd0006019801b00021c1401487cf0022008406e8045075a5602022d5f319090086019801b08c6004431e80210e1a14ac828400180660ec438280290f9e006c0088001008a016406a8b9d186e0eb47158c2680b3004401480330036000438280d5230101163828169076249b45ce4001808a00cc1d883af0e0a00a43e7801b06d60044247884d01ba01640008a5d14f22a8c46883db25e639fc37e86f317e20eb495e8c170d02270402d854100d9016e16780d1112d000638280010c4e0eb413f4059909a1f3c1b587c30002297455188d107b64af473f86570dc61bf4326850b00d90116019801b008a0ec438280290f9e0044417805923661bcc02d8c3080b349240358b96808b1c8401983b100521f3c00d8011008a2e7440391b3186d011601983af0052006c1b5801100160164022880d0e0a006c37983ad1e52305a022c84d0f9e4c2c2cb800114ba2a8c46883db257a01142fc863900db1ec43d581f104710166382801b0022002c2c4914709de195c3db805928d5)) (q (ReplayFast.packedGroup 6 0x413c01b804380865602022c00d014e0e440188033007e0164022405b975e0edc5c940598002032402c8933064e0cb405886d300e642ac04384bb003e1564045805b01720402064c0010e9e24cc0ed91ab01621d942bb86d313560cb40f940b18b161d12053c001006600c400688cb0162032405395db147a1f246db40c9800202c44658033006e0306c209580814f2e541d28be2806700040188933001a0e440608033209e3b8401b867b03b62cdc01dc13901ea2de419384cd09960fdc4d5844107e244fa019c001018200c4499800d07221d3c019803f000e20241018045115a0c9c43280b2800f000494f804d0cf2029caaa803b0192001c2dc89ab0ba6088cb9540c9800219e40539555253e013401d89332dfe38c410c826522b63cfc27c8a6c806700fc01940c1800200c40068391119602c405d8a3d28d6618205dc001295e38bc05d81b7091a26ac3028d88817700042c88e2e81630004465832f008a00c2038c001073a02cc10c929f00b201c435685770a0e19ba038c0590d4e000417f80b90ba100c60008071006231c446580bb018d01c60188071007e09ba038c001006231c446580c10002000c0188071119602c4638848f001a032c2d686b10386169c06480ad144a3784931810b15a9032e63897a680e300044658071006209ba060cc631d4e316a038c0010062232c058800d07220304087853d00e20df49c040c9985e30b47858b8c8183000401888cb016200341c8810f018215442b58001073a0df43b8837e818300041be80c10092072c55a8f8d06fd03061ce84ed05ae05fc15d8295160220aa058c00118e203b4c304031800202c401888cb0182031e08a800081872f7c1d28b908183000446580b1006202ee01b98608163000401880b1016f232cc2240b1800200c4465986100020e7405988cb065e200c058810e81670004ade837e816317f443288b0815b2e549938b928063008c00b8000801b000446580310552095401882a9001a011e4f282f8801b00c4006804710ea18aa018c001119600c408740ab80020ee41c58d430caa11b488140a998061f8460540a5a8961962018c031044e00c42f08031042200340528df90419029601884348143000480b92d9049e021406795ec813f21843fc8570811f218425f40318002232c018808f013723541868c8d01331974616408f8002003429488d511a6195c8f887c50bd901fe05580008063000403f800d0062023c1038214811f0004465808f021d024e00086070fee19fc1e4804b1e8e52f421185230922033c560408f80fe181c00687f71b8a0cac430913710490236000824907761472018c03f001a01fc018810e81131fdc46e40879266074c2c690aa8107000454486b3147101fe04c800c80fb043c00087f707720c1c86c8f0f043e148c01e837e80f700043fb83b9060e14a4a3e80011caa14ca03cc8cb055101de00081db078e24ac237861b1cd901d600080372056005408792b323da125481f8514801b000400688cb122501be49382a3070d01b603180d8802b1524000400d8002232c006803f055a0052035c1270109019e3388b94802b0004465801480bb00040ed83c70cf604e202dc0910b1602840454059800224cc1dc806f03b2161479f869f04c90146067813680870fd460f87ed176100fe4658000802b005453480151be6143200dc0011a7237ec33882f9006e0d4200ac01b008600546298c0b192a234c62b87c52772610401f8c47000223546c78059172500fe1d58c0a802b2664000801b001a010c659961b1be62f8c60688d30f8a31d49dc984100a219e4303803f002a235402cc0131e8d00fe3978c0d07f618dc2c4803f152627bcba083110935010e00d8043000223544698671308200dc5c9403f88aa0d0468d8cb7007e1ca2021c01b1be6235400095790ce200dc5ca403f8bde10ec23f87028057000400183b903260d4415483310ed60c5c1ee872f007e0be42d8859505a200ac27180b307123bbc287883303ce153c4d18a1b0086083a015c001007e0ee4015401b8002006c02c88d327720dc46c88b9280b3006c31b8df311a631d49dc98411b22212202ac67904d21edc3da930f2b310116000874f12660ee40d18029021d00fe000867904d255543db40338002043c1dc8933006614040944033800224cc1dc810f0057140433a4029a61e22ca00dc01b30a1009623586428037006c0124027a9f6564a010cc490d825d0200dc8d318ea61040d688d4803317d4631401587f61f245f18b950682235400a89d313e2426c088849a802b0fec6a789df13660ea43bf868d080d00361988df30551002e6068c0b18123c2c5c4400386960006006800b0002000c5e780150036418436682830e96016a00ac00326de000c006800b00022f3c46987e717821fa45cf8bbf007203c2001c0010c96000c31580270016000c1a680dd001a00543f487e7054e0be401c87570041000e000864b01ba00340058019000600a401580150f8a335446a833302960d4c1f2882f095500a60018033003200043258029002a00fc4f88aa311aa0c542259027112243a201fc003006600646a789c70a6a00fc000878e807f0c54314839280070064000864b01ba0034005803f0006011400a87e702ee309c2168d911716388403f91b8808b0034000864b01ba1fcc29488d50cae) (q (ReplayFast.packedGroup 6 0x482c26e40218af20e942e4400f8002232c007800b18ea154c78885c8801f00044658001001603b412b400b8002232c0068021001e002c02c80712dc64fa40228093013e043a039c827015101c6000800d2dc64fa4022810d04290166000800d001e0084015800b06f601640388c711196098a038c00100b20034b71804527d2232c006839116b200043fc93a91e76033c038849d115e25c41b440718ff222b4bf4860880b3000400696e30ff201149f483910072232c025854b028e52f4c0283eb05762a8c6a788f11a41008600088cb00020084007800d00b2413c01b807080b30084007800b001a0e4402c8073009a00fc1054073800224cc19787f901da52bc71789ab0c0a22bca8d90d3036e546202cc021001600fc02c807300f3023c087407398e20aa480582f880b30004005803f001e00341c8803700e6218402c4073801a003c087804c80b3016419787f930d240f202cc0010ff25324c028b7711e100ee461800080430004007800d072200848278ee1006e2cdc02780591266076c33d803a80b300044658001001a003c010904f006e110c00b88d0809f0a9c1d183788043000400587f9065e008402c893310ea013c4dc88b680b300340078021009a002c01f832f0ff2067c006800f00420134005803f0f8101361bc83a506a10086005800f001a0e4405d800101da00fc010803d863a0aa4019cfb505f10086000803f065e03b408d400f8002232c006800f0722002c019933100422dac038800107221fdc33f821f060e07440798135019e148c86c8202804300fc0198c71001a003c1c8800b266200a49df855f00420ecc9208c0a80670004007800b001a0e440198b6b214a07046828f7101ee354c050403385b20002007c00111960004005800d072200cc007945900e6155c8f8804d00b20004044809108da0dfc79f803d09f2148c08c4073801600341c88033001e516412e807188865602007c001001e21ac298870d1d6a02ac05280fd285a3cfa019c0011196002c019945918e201c41539241055101c6005803328b201c403e84431b6d01c6005803328b231c412e80588067002c0068391001e024436a8001001600cc03891f100b201ec00540718066097402fd1b900b3110c46840338ff251f4197835a804b0a9c1db835080170004012800b0066232c00680430362303460587c92d31010e18a839f02ad00ce00088cb001a010c02a81b1001a010c0198055a7d25b8c0099723073e4f42009c0011e8e200c0094043807e010a022c367073e0de2021c00d07b200cc1cf81ae8067582c606402b90523052005c025001a0e44005802b16d60bf401880b7000100c632e93be805700040058025001a00ac1b383b506a210dc1b8803080570004012800d005600cc00e96270f92232c0174033800200ac0058437006300fc060402b8002232c000800d004a002c1b8801d00620004006802500160dc4015801d00662344006802b04b60dac32b8043076a2e1c5c9844707f61dac35b89412d5e18cc992885b15320d1c37186fd14be3d146c040438ce22e22019c001001a0dc400e88d100020dc432b946b04d21edc02a82350a164f9c525942680631f24017cb93076a302a015c38d182900765ca83b51819002e012800d00160074014c36707660a9a00ec00d004a002c2af801d277e3ecc01083b30fae3032010cba51e422eb200ec001001a2dac11e81c1202e00746828f7124f9002e000802500160cc40ad88d10f9201e2005c001004a002c63888d111960082005c001004a232c0ad800d11a26104a18800b076a02b45c8402180422a645498de11a3600642528027189230bc7908c0c804f1f243d084b8804300843e48026804b00040068391005e0cc4152831700620d441db83a5054e0de446582a90f92010c17c86770066009400085af05d60cbc49981a30e9e0d4417c833111960aa43b587c907ba00a41c484e3082a4fec2ad8a5d106a1b8c1a483471a4654643568488804b00044658331062e0be4197893303461d3c39782a90ed60d4415283dd111a0e7405985bd00561844100838909c620d441980451b6a3a8c287822b052607fc2ca8f5d14a21ae401240458c221dac52e8a631a46101c50985bb06920d1c062805e8057000449988cb05520d44152888d00e228845138a5b19ce28440154043805e00340188351076e0a9c51e8033800200bc198803111960aa43e4861f11a100c6000802f054a00341c8803105f2232c336861c80630004084831706620f7401b80ed007e0dac15382a90ed600c40ed829f2e120aac06482eb0a8e16bc37186ad044200cc5178a5d0dea02bc931823101b609341658199017e41b41e840338006348c50c8407246e114c1a483470d8d00c600080ed2772133a017c001001a00cc0538059014e00bc019803f2be66112017c0a70066010c0228033006218440ed80a7126638f401f82ab0dc61ab40438c6315ee300461b8c5b0ed619741108001001a0e44017865d05561ab40ed89331c7a1b8c33f803f0e9e080c421884100e60794a6785b3145e45542858411113a208a017c1db126638f48d581a3005d021e155803f03b624cc71e86e3001a1ab4499839103b6080c03985b3010e131c23685aa810f0fdc79a8f0680e700044d58f3f0ba609940698cd328420da2022c001014e00cc006804500b3) (ReplayFast.packedGroup 6 0x2c0068443001e5b8c469400f801a003c0048443166e004c4688001077a195c0a58b7d25b203dc0e08010802700041de82fd002900461279103214100360078009001a002c0098010801b003c0048003001a006400ad3b900160054468401980020ef496c90a501ee058c035401580626142009c207021d00360068000801f002402f800b06f6002400780110fee08b4087401180160542007c0010006003c006c7f70019003e9dc88d100020ef40018c711216043a006c21f08ee5fc2004c009055201640008003001a002415483c90016012c21b88030cfe181c7a3803d008a15d427083890c5610e4734804100a10036004831d006e0aa2004c009001a002c0089841001e01cc46a80130295004646880110016008c4694013821a043a008c00106e25602006c009001a00040498437001600ac008400d91a2000421b800b0026010c46940098012002c00f4009801a002c00c8015001622340848027006a009401c8c710012043c44688610075002656f8c0918562f7c00486f715460f8a01dc80f18e21ba446a825f00d228bc5518c0506de2f5a01acc0b0756311a012c7c9004a5fb2013c00b11a231c41ec8669188e00e40d5402587b219a40d54019801a002c29d888d02120dac0ad80252862070c46880090e3e28bc55180190c2215a410986f709be173417b802702c10036001800d055200ec01a838900b200f60008317001610dc0498f470b8a0cc4285832480770c7401bc00b006e011470b4037863a19a40128ea7066100360068003021e00d6000972105021b4c02480650a7a26fa015c09300261e9a012c001079251ca006c00b001a007e08791b906f6000c46880573081005e468800f80020f243e2870930810036005800f001a005662d802b00a50036007880300160dec006810e802306c40df8c0a801b000400182810022000c140800d07e60c0c1f78d7509160a540d988210aa200ec239401185724b3426891a0801f002c401815b011a0bd4468800f0bea3742007c37b021e000c140800d07de11dc00f930f30a50036000800307ee46843018003050214f438d88ad052a1ab442386e31e0d002e00088cb0002000c005800f0022343400680372829004600080030016003c0088001078e10643908d4908d248f4a10836506d2130c06981cf02bd00360008003001e002c68680370019004600183810a8a00041e3841908c613141b296f8801f0004076800b282a0004076800b001b19b42e0400b8002000c006800b001e01840278d0d099d003e005800f166e110c00a88d0801f0004001800f0017000400183c7083203b4717803d0002000c20c83c71c5e03b400596ec801b003415480470002000c01b92490c5500360068011166e110c46b80158002000c20c91b90296076c499805d1f7e03d45bc40118002000c006800f878e106401b846304ba043c0088fa902023e4408f400d8002000c1e3841901da38bc21a400b80f26102002c001083209c2001c0011196002c0068003000a00bc007883b1009002e0028003001a0d9c1da8350800b000446580010006002c00680172dc600140a283a700620054b9183b3174d001600680170009008e02a8042802f00340018017008a021c0068003002e003c02240178002005c1b8802302965054000801700de002a011c001002e002c1b88421030a31d427a80010016005c0c2842118ea2344000801706e202640008371001606140f14017802e052400b80030016056c04a9860802f0004005801518e20204000800b002a108403640038002232c0068003002e016c0058025055a008a00bc00111960004001800b001a005c030804f1b7a03dc27a40178006002c0068075006a01dc00b883b2fb50016002800a80eb002c03b8075029101de0058003001a0016031820280070004465800d000a000caed800b009a20ec15691f6800b0004465800101da00141548059a16a0be2002c00101da001400581491b5a2cca002c00101da000c005872100c6357404b88cb2372043c15282a906620de417c831d06820012007c2ad0015000e00088cb0002003c00195f300164f8c215981c8007000c05e800a801f00040058dbd27c603b407b8a9500ee61647d9400b807e0034005800f00b200a42e183b322dd016600088cb001a003c02c800b0b860ed42e440598002232c006800f00b20114005808796621d6403ecb31237a1f6ca6940598002003c00580590e96232c141872c80b300044658001001631d402c837100f746cc2cb40598016008663a8e130aa5003e00088cb001d005e5f383a31769003e007800b001a008400b402390762e641db8bb480430004010800f0016008c2cb829f00f5008ea3b91b28043002c007800d002e002c00794771f66002c0a480010016003ca3b80370046234200bc02522d20edc8b7400f801600340078017007e008200bc001001603b401f8017074e0be200bc0011196000400580ed24162344000800b00b20c4c076866d22c5003e00080590016232c00791f100fe5052007c0011196003c005801680b300fc00080590016003401080ed00f70e9c2e040598002232c007800b18ea0164038c9530b910166000801781da4a7c396400f807e002c0a48001001e002c01b80170889003e000800f0016232c03f920b00b22cec46840598002002c00788cb00fe)))) (q (q (ReplayFast.packedGroup 4 0x3c0049851308a0e44827800728d5003e00489ca80170024b13800b0012557c4688003001e5cb40b18009131208d4a354017865e194406f400d88ca0adc013400b801223443389169131228f4a35400980120034005803f0af5002e005800d002e01144694017807e00340058017001a13d4006800b00120aa41289431216a170200bc02911a5003601f800d004600840058009005500360118031002e0024005803f001a51dc13d920a8063008c004803f18e9008e01f800900f6008601f80230042005c004800303420674945876f0012002c3ac904680470024010857918ea002c9d093168043005c001800d004642940b183e10109005e01f80090042005c0058ca11c2600ae03e809a8043005c010800b001200ac01c96e3043500ae0048148802f00fc010801700560024638814e8057002488581772dd9005e010800b001200fc0ad8283002d008601f80090041000675d8000804f48f40004025a3e20002011d2d90001007e6a1800080330ee4000401586d20002009c419000100461e28000801f0eec000400d877a0002004c0011196000c004845f0006002403180a300160034022800f0b422352007c00d063a002403180030146002c02282a91be60cc474b8032801b0ab4004c03f0016002400682a7055200a485d400d8012) (ReplayFast.packedGroup 3 0x31c00bc00300260024231945d156a007a00ac009000600049dc8c75001a262400981df018d004600082a90f920cc2005c001001200bc3e4801c800300fc000400586ce002405a4001800a00241a880011b1e0d9a000c001000a00241a886710016013446b400b8006004c016800a8003005c00a89330002001419882a90012004200bc00500120d4433886208023013400d400d926600340098011002d000600180130016118c0004015800a133a005c00900065174b7c80190172508400a40058012001401288d0800b043c00480710012589c0058009000a2dacc28400f8012019a003c0090809001600180050016)) (q (ReplayFast.packedGroup 2 0x240038025221e5f92005c00b021e023c003400b8006001c016801300120094041800b021e1adc30880070012000c1eb81cd11aa030c24b86e914422a4c522873702fa2b540b990c28017000c04e8007807e001c006800b11a9001e00080070f92003a006c011021e00049dc8c750012000c0068989002a) (q (ReplayFast.packedGroup 1 0x1c0048025001a2dac46a400d801600040048007004a51dc22190db002e413c46a400b807e002c000920b000e002403f80250889002e01f810f0016) (ReplayFast.packedGroup 0 0x2c002803f0016000c00380090002018401680250c01002e01f810f0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437894 : (runProg 6 (evenMask 217) (s2437894,get4 s2437894 0) p2437894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h54 h58 h59 h60 h64 h106 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2437894 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3633,Z847,Z847⟩,⟨Z1488,Z4089,Z1488,Z1488⟩,Z2048⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2853,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z3835,Z985,Z985⟩,Z1579,(R (R Z2270 u106 106) u124 124)⟩,⟨⟨Z521,Z3231,Z521,Z521⟩,⟨(R u71 Z1148 71),Z3943,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1741 u106 106),Z2401⟩,⟨⟨(R u70 Z670 70),Z3417,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z4015,Z1353,Z1353⟩,(R Z1875 u5 5),Z2544⟩⟩,⟨⟨⟨Z35,Z2742,Z35,Z35⟩,⟨Z892,Z3707,Z892,Z892⟩,⟨Z1512,Z4108,Z1512,Z1512⟩,(R u42 Z2119 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2894,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z3881,Z1019,Z1019⟩,(R Z1613 u64 64),Z2317⟩,⟨⟨Z557,Z3292,Z557,Z557⟩,⟨Z1193,Z3961,Z1193,Z1193⟩,Z1774,Z2425⟩,⟨⟨(R u7 Z704 7),Z3485,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1383,Z4033,Z1383,Z1383⟩,(R u54 (R u6 Z1915 6) 54),Z2600⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u54 Z2770 54),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3756,Z926,Z926⟩,⟨Z1534,Z4136,Z1534,Z1534⟩,(R Z2193 u59 59)⟩,⟨⟨(R u42 Z425 42),(R u57 Z2927 57),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R Z1055 u69 69),Z3906,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1630,(R u42 Z2341 42)⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨(R u57 Z1229 57),Z3979,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1804,Z2463⟩,⟨⟨Z752,Z3545,Z752,Z752⟩,⟨Z1407,Z4051,Z1407,Z1407⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2833,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z955,Z3789,Z955,Z955⟩,⟨Z1558,Z4156,Z1558,Z1558⟩,(R u60 Z2229 60)⟩,⟨⟨Z481,(R u57 Z3112 57),Z481,Z481⟩,⟨(R Z1105 u118 118),Z3924,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u65 Z1670 65),(R Z2381 u106 106)⟩,⟨⟨(R Z630 u69 69),Z3359,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1295 u58 58),Z3997,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1836,Z2483⟩,⟨⟨Z789,Z3593,Z789,Z789⟩,⟨Z1453,Z4070,Z1453,Z1453⟩,(R u71 Z2002 71),(R u60 Z2661 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2697 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3644,Z858,Z858⟩,⟨Z1493,Z4094,Z1493,Z1493⟩,Z2059⟩,⟨⟨(R u71 Z308 71),Z2857,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3841,Z990,Z990⟩,Z1584,Z2276⟩,⟨⟨Z527,(R (R Z3236 u59 59) u64 64),Z527,Z527⟩,⟨(R u71 Z1155 71),Z3947,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1745 u106 106),Z2411⟩,⟨⟨(R u70 Z677 70),Z3427,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4019,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1883,(R u54 Z2554 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z2751 u113 113) u118 118) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3713,Z897,Z897⟩,⟨Z1517,Z4123,Z1517,Z1517⟩,(R u42 Z2130 42)⟩,⟨⟨(R u1 Z373 1),Z2904,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z3885,Z1032,Z1032⟩,Z1617,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z561,Z3299,Z561,Z561⟩,⟨Z1200,Z3965,Z1200,Z1200⟩,Z1780,Z2431⟩,⟨⟨(R u71 Z720 71),Z3495,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1387,Z4038,Z1387,Z1387⟩,(R u6 Z1923 6),Z2613⟩⟩,⟨⟨⟨Z164,Z2807,Z164,Z164⟩,⟨Z933,Z3760,Z933,Z933⟩,⟨Z1540,Z4141,Z1540,Z1540⟩,Z2203⟩,⟨⟨(R u42 Z440 42),(R u122 (R u121 Z2979 121) 122),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u6 Z1063 6),Z3910,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,(R u42 Z2346 42)⟩,⟨⟨Z607,Z3323,Z607,Z607⟩,⟨(R u57 Z1235 57),Z3983,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1823,Z2469⟩,⟨⟨Z761,Z3566,Z761,Z761⟩,⟨Z1415,Z4056,Z1415,Z1415⟩,(R u7 Z1974 7),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2837,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z965,Z3795,Z965,Z965⟩,⟨Z1564,Z4161,Z1564,Z1564⟩,(R u60 (R u42 Z2235 42) 60)⟩,⟨⟨Z495,(R u57 Z3122 57),Z495,Z495⟩,⟨(R u7 Z1118 7),Z3928,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,Z2385⟩,⟨⟨(R u6 Z641 6),Z3376,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1316 u89 89),Z4001,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1842,Z2487⟩,⟨⟨(R u1 Z798 1),Z3610,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1462,Z4075,Z1462,Z1462⟩,Z2011,(R u60 Z2665 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u54 Z2701 54),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3656,Z868,Z868⟩,⟨Z1499,Z4098,Z1499,Z1499⟩,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 Z312 71),Z2866,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3868,Z998,Z998⟩,Z1588,Z2294⟩,⟨⟨Z534,Z3247,Z534,Z534⟩,⟨Z1168,Z3951,Z1168,Z1168⟩,Z1751,Z2415⟩,⟨⟨(R u7 Z688 7),Z3437,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4024,Z1375,Z1375⟩,Z1890,(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u54 Z2758 54),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3719,Z905,Z905⟩,⟨Z1522,Z4127,Z1522,Z1522⟩,(R (R u42 Z2141 42) u58 58)⟩,⟨⟨(R u1 Z383 1),(R Z2908 u118 118),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z3898,Z1039,Z1039⟩,Z1622,Z2332⟩,⟨⟨Z574,Z3306,Z574,Z574⟩,⟨Z1210,Z3969,Z1210,Z1210⟩,Z1789,Z2436⟩,⟨⟨(R u71 Z727 71),Z3509,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u60 Z1391 60),Z4042,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u70 Z1938 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨Z190,Z2815,Z190,Z190⟩,⟨Z942,Z3775,Z942,Z942⟩,⟨Z1545,Z4146,Z1545,Z1545⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z453,(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188),Z453,Z453⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3914,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z613,Z3331,Z613,Z613⟩,⟨Z1275,Z3987,Z1275,Z1275⟩,Z1827,Z2473⟩,⟨⟨Z772,Z3572,Z772,Z772⟩,⟨(R Z1425 u124 124),Z4061,(R Z1425 u124 124),(R Z1425 u124 124)⟩,Z1979,Z2653⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2841,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3818,Z977,Z977⟩,Z1569,(R u60 (R u42 Z2239 42) 60)⟩,⟨⟨Z504,(R u54 Z3178 54),Z504,Z504⟩,⟨(R u7 Z1126 7),Z3932,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u42 Z1704 42),Z2390⟩,⟨⟨(R u6 Z648 6),Z3384,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1330,Z4005,Z1330,Z1330⟩,Z1849,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z808 1),Z3615,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1478 u125 125),Z4080,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2034,Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u54 Z2707 54),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3682,Z876,Z876⟩,⟨Z1508,Z4104,Z1508,Z1508⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2890,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3876,Z1002,Z1002⟩,(R Z1609 u64 64),Z2302⟩,⟨⟨Z550,(R (R Z3260 u123 123) u125 125),Z550,Z550⟩,⟨Z1187,Z3955,Z1187,Z1187⟩,Z1763,Z2420⟩,⟨⟨(R u7 Z697 7),Z3446,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u60 Z1379 60),Z4028,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R Z1901 u69 69),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u54 Z2762 54),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z3735,Z919,Z919⟩,⟨Z1530,Z4132,Z1530,Z1530⟩,Z2175⟩,⟨⟨(R u65 Z399 65),(R u57 Z2923 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3902,Z1048,Z1048⟩,Z1626,(R u42 Z2336 42)⟩,⟨⟨Z578,(R Z3313 u124 124),Z578,Z578⟩,⟨(R u57 Z1220 57),Z3975,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1798,(R Z2459 u64 64)⟩,⟨⟨Z735,Z3519,Z735,Z735⟩,⟨Z1402,Z4047,Z1402,Z1402⟩,(R u70 Z1949 70),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2821,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z3782,Z950,Z950⟩,⟨Z1550,Z4151,Z1550,Z1550⟩,(R u42 Z2224 42)⟩,⟨⟨(R Z473 u106 106),(R (R (R u60 (R Z3077 u59 59) 60) u64 64) u188 188),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1091 70),Z3920,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨Z622,Z3339,Z622,Z622⟩,⟨(R Z1291 u58 58),Z3991,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1832,Z2477⟩,⟨⟨Z781,Z3578,Z781,Z781⟩,⟨Z1433,Z4065,Z1433,Z1433⟩,(R u71 Z1994 71),Z2657⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2846,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3827,Z981,Z981⟩,Z1573,Z2254⟩,⟨⟨Z512,Z3200,Z512,Z512⟩,⟨(R u71 Z1139 71),Z3938,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,Z2395⟩,⟨⟨(R u70 Z661 70),Z3390,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4011,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z824 65),Z3625,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4084,Z1482,Z1482⟩,Z2040,Z2680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3635,Z849,Z849⟩,⟨Z1490,Z4090,Z1490,Z1490⟩,Z2049⟩,⟨⟨(R u71 Z301 71),Z2854,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z3837,Z986,Z986⟩,Z1581,(R (R Z2272 u106 106) u124 124)⟩,⟨⟨Z522,(R (R Z3232 u59 59) u64 64),Z522,Z522⟩,⟨(R u71 Z1150 71),Z3944,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1742,Z2404⟩,⟨⟨(R u70 Z673 70),Z3422,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z4016,Z1354,Z1354⟩,Z1879,Z2545⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z2747 u113 113) u118 118) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3708,Z894,Z894⟩,⟨Z1513,Z4109,Z1513,Z1513⟩,(R u42 Z2121 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z3882,Z1022,Z1022⟩,Z1614,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z558,Z3293,Z558,Z558⟩,⟨Z1194,Z3962,Z1194,Z1194⟩,Z1775,Z2427⟩,⟨⟨(R u7 Z706 7),Z3488,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 Z1384 60),Z4034,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u6 Z1918 6),Z2601⟩⟩,⟨⟨⟨Z161,(R u54 Z2771 54),Z161,Z161⟩,⟨Z928,Z3757,Z928,Z928⟩,⟨Z1535,Z4138,Z1535,Z1535⟩,(R Z2194 u59 59)⟩,⟨⟨(R u42 Z431 42),(R u57 Z2928 57),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R Z1056 u69 69),Z3907,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,(R u42 Z2342 42)⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨(R u57 Z1231 57),Z3980,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1805,Z2464⟩,⟨⟨Z755,Z3546,Z755,Z755⟩,⟨Z1409,Z4053,Z1409,Z1409⟩,(R u7 Z1967 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2834,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,Z3791,Z958,Z958⟩,⟨Z1561,Z4157,Z1561,Z1561⟩,(R u60 Z2231 60)⟩,⟨⟨Z484,(R u57 Z3116 57),Z484,Z484⟩,⟨Z1110,Z3925,Z1110,Z1110⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z633,Z3372,Z633,Z633⟩,⟨(R u122 Z1308 122),Z3998,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1837,Z2484⟩,⟨⟨Z790,Z3596,Z790,Z790⟩,⟨Z1454,Z4071,Z1454,Z1454⟩,(R u71 Z2003 71),(R u60 Z2662 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2698 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3645,Z860,Z860⟩,⟨Z1494,Z4095,Z1494,Z1494⟩,Z2060⟩,⟨⟨(R u71 Z309 71),Z2858,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z991,Z3854,Z991,Z991⟩,Z1585,Z2280⟩,⟨⟨Z530,(R Z3237 u59 59),Z530,Z530⟩,⟨(R u71 Z1156 71),Z3948,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,Z2412⟩,⟨⟨(R u70 Z679 70),Z3428,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4020,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1884,Z2557⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2752 u113 113) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3715,Z898,Z898⟩,⟨Z1518,Z4124,Z1518,Z1518⟩,(R u42 Z2132 42)⟩,⟨⟨(R u1 Z376 1),Z2905,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z3886,Z1034,Z1034⟩,Z1618,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z563,Z3300,Z563,Z563⟩,⟨Z1202,Z3966,Z1202,Z1202⟩,Z1783,Z2433⟩,⟨⟨(R u71 Z721 71),Z3498,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u60 Z1388 60),Z4039,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2615 u59 59)⟩⟩,⟨⟨⟨Z187,Z2808,Z187,Z187⟩,⟨Z935,Z3761,Z935,Z935⟩,⟨Z1541,Z4142,Z1541,Z1541⟩,Z2214⟩,⟨⟨Z442,(R u122 (R u121 Z2981 121) 122),Z442,Z442⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3911,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1638,(R u42 Z2348 42)⟩,⟨⟨Z609,Z3325,Z609,Z609⟩,⟨Z1269,Z3984,Z1269,Z1269⟩,Z1824,Z2470⟩,⟨⟨Z766,Z3568,Z766,Z766⟩,⟨Z1418,Z4057,Z1418,Z1418⟩,(R u7 Z1976 7),Z2650⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2838,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z967,Z3803,Z967,Z967⟩,⟨Z1565,Z4163,Z1565,Z1565⟩,(R u42 Z2236 42)⟩,⟨⟨Z496,(R u57 Z3123 57),Z496,Z496⟩,⟨(R u7 Z1120 7),Z3929,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u42 Z1695 42),Z2386⟩,⟨⟨(R u6 Z642 6),Z3378,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4002,Z1322,Z1322⟩,Z1846,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z802 1),Z3611,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1468,Z4076,Z1468,Z1468⟩,Z2019,Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u54 Z2703 54),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3658,Z872,Z872⟩,⟨Z1500,Z4100,Z1500,Z1500⟩,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 Z313 71),(R u54 Z2871 54),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3873,Z999,Z999⟩,Z1593,Z2297⟩,⟨⟨Z539,Z3257,Z539,Z539⟩,⟨Z1181,Z3952,Z1181,Z1181⟩,Z1752,Z2416⟩,⟨⟨(R u7 Z691 7),Z3441,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1376,Z4025,Z1376,Z1376⟩,Z1892,Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u54 Z2759 54),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3721,Z907,Z907⟩,⟨Z1523,Z4128,Z1523,Z1523⟩,(R (R u42 Z2142 42) u58 58)⟩,⟨⟨(R u1 Z386 1),(R Z2909 u118 118),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3899,Z1041,Z1041⟩,Z1623,Z2333⟩,⟨⟨Z575,Z3310,Z575,Z575⟩,⟨Z1212,Z3970,Z1212,Z1212⟩,Z1794,Z2442⟩,⟨⟨(R u71 Z729 71),Z3512,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u60 Z1393 60),Z4043,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2817,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z3776,Z945,Z945⟩,⟨Z1546,Z4147,Z1546,Z1546⟩,(R Z2221 u123 123)⟩,⟨⟨Z459,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188),Z459,Z459⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3915,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z616,Z3333,Z616,Z616⟩,⟨Z1280,Z3988,Z1280,Z1280⟩,Z1828,Z2474⟩,⟨⟨Z775,Z3574,Z775,Z775⟩,⟨(R Z1426 u124 124),Z4062,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u71 Z1988 71),Z2654⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2843,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3823,Z978,Z978⟩,Z1570,(R u60 Z2240 60)⟩,⟨⟨Z506,(R (R Z3181 u58 58) u64 64),Z506,Z506⟩,⟨(R u7 Z1127 7),Z3935,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u42 Z1707 42),Z2392⟩,⟨⟨(R u6 Z650 6),Z3385,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1334,Z4006,Z1334,Z1334⟩,Z1850,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z811 1),Z3616,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4081,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2035,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3689,Z882,Z882⟩,⟨Z1509,Z4105,Z1509,Z1509⟩,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2891,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3878,Z1003,Z1003⟩,(R Z1610 u64 64),Z2304⟩,⟨⟨Z551,(R Z3261 u125 125),Z551,Z551⟩,⟨Z1189,Z3956,Z1189,Z1189⟩,Z1768,Z2421⟩,⟨⟨(R u7 Z700 7),Z3469,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1380,Z4030,Z1380,Z1380⟩,(R Z1902 u69 69),Z2595⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u54 Z2764 54),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3737,Z921,Z921⟩,⟨Z1531,Z4133,Z1531,Z1531⟩,Z2177⟩,⟨⟨(R u65 Z405 65),(R u57 Z2924 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3903,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2337⟩,⟨⟨Z579,(R Z3315 u124 124),Z579,Z579⟩,⟨(R u57 Z1223 57),Z3976,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,(R Z2460 u64 64)⟩,⟨⟨Z739,Z3521,Z739,Z739⟩,⟨Z1403,Z4048,Z1403,Z1403⟩,(R Z1952 u118 118),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2823,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3784,Z951,Z951⟩,⟨Z1552,Z4152,Z1552,Z1552⟩,(R u42 Z2225 42)⟩,⟨⟨Z474,(R u57 Z3106 57),Z474,Z474⟩,⟨(R u70 Z1095 70),Z3921,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨Z625,Z3341,Z625,Z625⟩,⟨(R Z1292 u58 58),Z3992,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1833,Z2480⟩,⟨⟨Z784,Z3579,Z784,Z784⟩,⟨Z1450,Z4067,Z1450,Z1450⟩,(R u71 Z1997 71),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2847,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z982,Z3829,Z982,Z982⟩,Z1575,Z2256⟩,⟨⟨Z513,(R u122 Z3203 122),Z513,Z513⟩,⟨(R u71 Z1142 71),Z3939,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,Z2396⟩,⟨⟨(R u70 Z664 70),Z3408,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4012,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z830 65),Z3627,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1485,Z4085,Z1485,Z1485⟩,Z2042,Z2683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2694 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3641,Z854,Z854⟩,⟨Z1491,Z4092,Z1491,Z1491⟩,Z2051⟩,⟨⟨(R u71 Z302 71),Z2855,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z3839,Z988,Z988⟩,Z1582,(R (R Z2273 u106 106) u124 124)⟩,⟨⟨Z525,(R (R Z3233 u59 59) u64 64),Z525,Z525⟩,⟨(R u71 Z1152 71),Z3945,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1743 u106 106),Z2409⟩,⟨⟨(R u70 Z674 70),Z3424,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z4017,Z1365,Z1365⟩,Z1880,(R u54 Z2548 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z2748 u113 113) u118 118) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3710,Z895,Z895⟩,⟨Z1514,Z4111,Z1514,Z1514⟩,(R u42 Z2124 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2902,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z3883,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,(R Z2324 u105 105)⟩,⟨⟨Z559,Z3294,Z559,Z559⟩,⟨Z1196,Z3963,Z1196,Z1196⟩,Z1777,Z2429⟩,⟨⟨(R u71 Z714 71),Z3489,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u60 Z1385 60),Z4035,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u6 Z1920 6),Z2604⟩⟩,⟨⟨⟨Z162,(R u54 Z2776 54),Z162,Z162⟩,⟨Z929,Z3758,Z929,Z929⟩,⟨Z1537,Z4139,Z1537,Z1537⟩,(R Z2195 u59 59)⟩,⟨⟨(R u42 Z434 42),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1057,Z3908,Z1057,Z1057⟩,Z1635,Z2343⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1232 57),Z3981,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1811,Z2465⟩,⟨⟨Z758,Z3563,Z758,Z758⟩,⟨Z1412,Z4054,Z1412,Z1412⟩,(R u7 Z1968 7),Z2647⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2835,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z959,Z3792,Z959,Z959⟩,⟨Z1562,Z4158,Z1562,Z1562⟩,(R u60 Z2233 60)⟩,⟨⟨Z490,(R u57 Z3117 57),Z490,Z490⟩,⟨(R u7 Z1113 7),Z3926,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨(R u6 Z635 6),Z3373,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z3999,Z1312,Z1312⟩,Z1839,Z2485⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,⟨Z1456,Z4072,Z1456,Z1456⟩,(R u71 Z2004 71),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2699 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3651,Z863,Z863⟩,⟨Z1496,Z4096,Z1496,Z1496⟩,Z2061⟩,⟨⟨(R u71 Z310 71),Z2859,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z3861,Z992,Z992⟩,Z1586,Z2283⟩,⟨⟨Z531,Z3245,Z531,Z531⟩,⟨Z1158,Z3949,Z1158,Z1158⟩,Z1748,Z2413⟩,⟨⟨Z682,Z3432,Z682,Z682⟩,⟨(R Z1373 u123 123),Z4022,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1886,(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u54 Z2754 54),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3716,Z902,Z902⟩,⟨Z1519,Z4125,Z1519,Z1519⟩,(R (R u42 Z2138 42) u58 58)⟩,⟨⟨(R u1 Z379 1),(R Z2906 u118 118),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3895,Z1035,Z1035⟩,Z1620,Z2329⟩,⟨⟨Z566,Z3304,Z566,Z566⟩,⟨Z1204,Z3967,Z1204,Z1204⟩,Z1784,Z2434⟩,⟨⟨(R u71 Z723 71),Z3501,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1389,Z4040,Z1389,Z1389⟩,(R u54 (R u6 Z1925 6) 54),(R Z2616 u59 59)⟩⟩,⟨⟨⟨Z188,Z2811,Z188,Z188⟩,⟨Z937,Z3762,Z937,Z937⟩,⟨Z1543,Z4143,Z1543,Z1543⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z448,(R (R u122 (R Z2998 u106 106) 122) u124 124),Z448,Z448⟩,⟨(R u6 Z1069 6),Z3912,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,Z2353⟩,⟨⟨Z610,Z3327,Z610,Z610⟩,⟨Z1270,Z3985,Z1270,Z1270⟩,Z1825,Z2471⟩,⟨⟨Z769,Z3569,Z769,Z769⟩,⟨(R Z1423 u124 124),Z4058,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u7 Z1977 7),Z2651⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2839,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3816,Z975,Z975⟩,⟨Z1566,Z4164,Z1566,Z1566⟩,(R u60 (R u42 Z2237 42) 60)⟩,⟨⟨Z501,(R u57 Z3124 57),Z501,Z501⟩,⟨(R u7 Z1122 7),Z3930,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1696,Z2388⟩,⟨⟨(R u6 Z644 6),Z3380,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1325,Z4003,Z1325,Z1325⟩,Z1847,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4077,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2022,(R u60 Z2667 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u54 Z2704 54),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3661,Z873,Z873⟩,⟨Z1502,Z4101,Z1502,Z1502⟩,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u54 Z2872 54),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3874,Z1000,Z1000⟩,Z1599,Z2299⟩,⟨⟨Z540,(R (R Z3258 u123 123) u125 125),Z540,Z540⟩,⟨Z1184,Z3953,Z1184,Z1184⟩,Z1754,Z2418⟩,⟨⟨(R u7 Z694 7),Z3443,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1377,Z4026,Z1377,Z1377⟩,Z1895,(R u122 Z2587 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u54 Z2760 54),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3722,Z913,Z913⟩,⟨Z1528,Z4130,Z1528,Z1528⟩,(R (R u42 Z2143 42) u58 58)⟩,⟨⟨Z391,Z2910,Z391,Z391⟩,⟨Z1043,Z3900,Z1043,Z1043⟩,Z1624,(R u42 Z2334 42)⟩,⟨⟨Z576,(R Z3311 u124 124),Z576,Z576⟩,⟨Z1213,Z3971,Z1213,Z1213⟩,Z1795,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3515,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u60 Z1394 60),Z4044,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u70 Z1944 70),Z2626⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2818,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z3778,Z947,Z947⟩,⟨Z1547,Z4148,Z1547,Z1547⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R Z469 u106 106),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1086 70),Z3916,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z618,Z3335,Z618,Z618⟩,⟨Z1281,Z3989,Z1281,Z1281⟩,Z1830,Z2475⟩,⟨⟨Z777,Z3575,Z777,Z777⟩,⟨(R Z1427 u124 124),Z4063,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R u71 Z1991 71),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2844,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3824,Z979,Z979⟩,Z1571,(R u60 Z2242 60)⟩,⟨⟨Z507,(R u122 Z3196 122),Z507,Z507⟩,⟨(R u7 Z1129 7),Z3936,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u42 Z1710 42),Z2393⟩,⟨⟨(R u6 Z651 6),Z3386,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1336,Z4007,Z1336,Z1336⟩,Z1851,(R u57 Z2502 57)⟩,⟨⟨Z814,Z3619,Z814,Z814⟩,⟨(R (R Z1480 u89 89) u125 125),Z4082,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2038,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3690,Z884,Z884⟩,⟨Z1510,Z4106,Z1510,Z1510⟩,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2892,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3879,Z1004,Z1004⟩,(R Z1611 u64 64),Z2306⟩,⟨⟨Z554,(R Z3262 u123 123),Z554,Z554⟩,⟨Z1190,Z3959,Z1190,Z1190⟩,Z1769,Z2422⟩,⟨⟨(R u7 Z701 7),Z3472,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1381,Z4031,Z1381,Z1381⟩,Z1905,Z2597⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z2767 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z923,Z3739,Z923,Z923⟩,⟨Z1532,Z4134,Z1532,Z1532⟩,Z2181⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2925 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1053 u69 69),Z3904,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,Z2339⟩,⟨⟨Z580,(R Z3316 u124 124),Z580,Z580⟩,⟨(R u57 Z1225 57),Z3977,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1800,(R Z2461 u64 64)⟩,⟨⟨Z746,Z3522,Z746,Z746⟩,⟨Z1404,Z4049,Z1404,Z1404⟩,Z1958,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2824,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3786,Z952,Z952⟩,⟨Z1553,Z4153,Z1553,Z1553⟩,(R u60 (R u42 Z2226 42) 60)⟩,⟨⟨Z477,(R u57 Z3110 57),Z477,Z477⟩,⟨(R u70 Z1097 70),Z3922,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1659 1),(R Z2377 u106 106)⟩,⟨⟨(R Z627 u69 69),Z3352,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z3995,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1834,Z2481⟩,⟨⟨Z786,Z3589,Z786,Z786⟩,⟨Z1451,Z4068,Z1451,Z1451⟩,(R u71 Z1999 71),Z2659⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2849,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z983,Z3830,Z983,Z983⟩,Z1576,Z2258⟩,⟨⟨Z516,(R (R Z3208 u118 118) u125 125),Z516,Z516⟩,⟨(R u71 Z1144 71),Z3940,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2398⟩,⟨⟨(R u70 Z667 70),Z3412,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4013,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1869,Z2541⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3629,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1486,Z4086,Z1486,Z1486⟩,Z2043,Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2695 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3642,Z856,Z856⟩,⟨Z1492,Z4093,Z1492,Z1492⟩,Z2054⟩,⟨⟨(R u71 Z303 71),Z2856,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z3840,Z989,Z989⟩,Z1583,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨Z526,(R (R Z3234 u59 59) u64 64),Z526,Z526⟩,⟨(R u71 Z1153 71),Z3946,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1744 u106 106),Z2410⟩,⟨⟨(R u70 Z676 70),Z3425,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4018,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1881,(R u54 Z2553 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2750 u118 118) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3712,Z896,Z896⟩,⟨Z1516,Z4112,Z1516,Z1516⟩,(R u42 Z2126 42)⟩,⟨⟨(R u1 Z370 1),Z2903,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3884,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z560,Z3298,Z560,Z560⟩,⟨Z1198,Z3964,Z1198,Z1198⟩,Z1778,Z2430⟩,⟨⟨(R u71 Z717 71),Z3491,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1386,Z4036,Z1386,Z1386⟩,(R u54 (R u6 Z1921 6) 54),Z2607⟩⟩,⟨⟨⟨Z163,Z2806,Z163,Z163⟩,⟨Z931,Z3759,Z931,Z931⟩,⟨Z1538,Z4140,Z1538,Z1538⟩,(R Z2196 u59 59)⟩,⟨⟨(R u42 Z437 42),(R u122 (R u121 Z2977 121) 122),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u6 Z1060 6),Z3909,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2345⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1234 57),Z3982,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1820,Z2467⟩,⟨⟨Z760,Z3564,Z760,Z760⟩,⟨Z1413,Z4055,Z1413,Z1413⟩,(R u7 Z1971 7),Z2648⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2836,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z964,Z3793,Z964,Z964⟩,⟨Z1563,Z4160,Z1563,Z1563⟩,(R u42 Z2234 42)⟩,⟨⟨Z493,(R u57 Z3118 57),Z493,Z493⟩,⟨(R u7 Z1116 7),Z3927,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1687 u105 105) u113 113),Z2384⟩,⟨⟨(R u6 Z638 6),Z3375,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u122 Z1315 122),Z4000,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1841,Z2486⟩,⟨⟨(R u1 Z795 1),Z3606,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1457,Z4073,Z1457,Z1457⟩,Z2005,(R u60 Z2664 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2700,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3653,Z866,Z866⟩,⟨Z1497,Z4097,Z1497,Z1497⟩,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z311 71),(R u54 Z2860 54),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z3866,Z995,Z995⟩,Z1587,Z2289⟩,⟨⟨Z533,Z3246,Z533,Z533⟩,⟨Z1163,Z3950,Z1163,Z1163⟩,Z1749,Z2414⟩,⟨⟨Z686,Z3434,Z686,Z686⟩,⟨(R (R Z1374 u89 89) u123 123),Z4023,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1889,(R u122 Z2581 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u54 Z2755 54),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3718,Z903,Z903⟩,⟨Z1520,Z4126,Z1520,Z1520⟩,(R (R u42 Z2140 42) u58 58)⟩,⟨⟨(R u1 Z382 1),(R Z2907 u118 118),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z3897,Z1037,Z1037⟩,Z1621,(R u42 Z2330 42)⟩,⟨⟨Z568,Z3305,Z568,Z568⟩,⟨Z1207,Z3968,Z1207,Z1207⟩,Z1786,Z2435⟩,⟨⟨(R u71 Z726 71),Z3508,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u60 Z1390 60),Z4041,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u70 Z1935 70),(R Z2618 u59 59)⟩⟩,⟨⟨⟨Z189,Z2814,Z189,Z189⟩,⟨Z939,Z3763,Z939,Z939⟩,⟨Z1544,Z4145,Z1544,Z1544⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z450,(R u60 Z3072 60),Z450,Z450⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3913,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1640,Z2357⟩,⟨⟨Z612,Z3328,Z612,Z612⟩,⟨Z1272,Z3986,Z1272,Z1272⟩,Z1826,Z2472⟩,⟨⟨Z771,Z3570,Z771,Z771⟩,⟨(R Z1424 u124 124),Z4059,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u7 Z1978 7),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2840,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3817,Z976,Z976⟩,⟨Z1567,Z4167,Z1567,Z1567⟩,(R u42 Z2238 42)⟩,⟨⟨Z503,Z3158,Z503,Z503⟩,⟨(R u7 Z1124 7),Z3931,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u42 Z1701 42),Z2389⟩,⟨⟨(R u6 Z647 6),Z3382,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1328,Z4004,Z1328,Z1328⟩,Z1848,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z806 1),Z3614,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4078,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2025,Z2670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u54 Z2706 54),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3666,Z875,Z875⟩,⟨Z1505,Z4103,Z1505,Z1505⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2884 u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3875,Z1001,Z1001⟩,Z1601,Z2301⟩,⟨⟨Z549,(R (R Z3259 u123 123) u125 125),Z549,Z549⟩,⟨Z1186,Z3954,Z1186,Z1186⟩,Z1760,Z2419⟩,⟨⟨(R u7 Z695 7),Z3445,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1378,Z4027,Z1378,Z1378⟩,(R Z1900 u69 69),(R (R Z2590 u113 113) u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u54 Z2761 54),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3733,Z916,Z916⟩,⟨Z1529,Z4131,Z1529,Z1529⟩,Z2170⟩,⟨⟨(R u65 Z396 65),(R Z2911 u118 118),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3901,Z1045,Z1045⟩,Z1625,(R u42 Z2335 42)⟩,⟨⟨Z577,(R Z3312 u124 124),Z577,Z577⟩,⟨Z1214,Z3972,Z1214,Z1214⟩,Z1797,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3517,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u60 Z1395 60),Z4046,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u70 Z1946 70),Z2639⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2820,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z949,Z3780,Z949,Z949⟩,⟨Z1549,Z4149,Z1549,Z1549⟩,Z2223⟩,⟨⟨(R Z472 u106 106),(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1089 70),Z3919,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z619,Z3337,Z619,Z619⟩,⟨Z1283,Z3990,Z1283,Z1283⟩,Z1831,Z2476⟩,⟨⟨Z778,Z3577,Z778,Z778⟩,⟨Z1428,Z4064,Z1428,Z1428⟩,(R u71 Z1993 71),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2845,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z3825,Z980,Z980⟩,Z1572,(R u60 Z2243 60)⟩,⟨⟨Z510,(R u122 Z3197 122),Z510,Z510⟩,⟨(R u7 Z1130 7),Z3937,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,Z2394⟩,⟨⟨(R u6 Z653 6),Z3388,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1344 u59 59),Z4008,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4083,Z1481,Z1481⟩,Z2039,Z2679⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2726,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3696,Z886,Z886⟩,⟨Z1511,Z4107,Z1511,Z1511⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2893,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,Z3880,Z1013,Z1013⟩,(R Z1612 u64 64),Z2311⟩,⟨⟨Z556,(R (R Z3263 u123 123) u125 125),Z556,Z556⟩,⟨Z1191,Z3960,Z1191,Z1191⟩,Z1773,Z2424⟩,⟨⟨(R u7 Z703 7),Z3475,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1382 60),Z4032,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u6 Z1912 6),Z2598⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u54 Z2768 54),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3749,Z925,Z925⟩,⟨Z1533,Z4135,Z1533,Z1533⟩,(R Z2191 u59 59)⟩,⟨⟨Z421,(R u57 Z2926 57),Z421,Z421⟩,⟨(R Z1054 u69 69),Z3905,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1629,(R u42 Z2340 42)⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨(R u57 Z1226 57),Z3978,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1802,Z2462⟩,⟨⟨Z749,Z3524,Z749,Z749⟩,⟨Z1406,Z4050,Z1406,Z1406⟩,(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2829,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z953,Z3787,Z953,Z953⟩,⟨Z1555,Z4154,Z1555,Z1555⟩,(R u42 Z2227 42)⟩,⟨⟨Z478,(R u57 Z3111 57),Z478,Z478⟩,⟨(R u70 Z1100 70),Z3923,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1661,(R Z2380 u106 106)⟩,⟨⟨(R Z628 u69 69),Z3353,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),Z3996,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1835,Z2482⟩,⟨⟨Z787,Z3591,Z787,Z787⟩,⟨Z1452,Z4069,Z1452,Z1452⟩,(R u71 Z2000 71),Z2660⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2850,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z3833,Z984,Z984⟩,Z1578,Z2267⟩,⟨⟨Z519,Z3211,Z519,Z519⟩,⟨(R u71 Z1146 71),Z3942,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1731,Z2399⟩,⟨⟨(R u70 Z668 70),Z3415,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1348 u59 59),Z4014,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1874 u5 5),(R u54 Z2542 54)⟩,⟨⟨Z845,Z3632,Z845,Z845⟩,⟨Z1487,Z4088,Z1487,Z1487⟩,Z2045,Z2686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437894 ok2437894)
