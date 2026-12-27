import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (lf 286739) (lf 101167352037526) (lf 6510321749) (lf 3424565)) (node (lf 118207768879251) (lf 17248559289) (lf 130307497435301) (lf 3539303)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 1941613) (lf 131954818023496)) (node (lf 8560118009301034107016) (lf 120960776315028) (lf 210014103650366) (lf 8560118009301034107016))) (node (node (lf 368669) (lf 31339638497305) (lf 6510338079) (lf 3522881)) (node (lf 84628054252200188107194376) (lf 55531042021443) (lf 127558852591782) (lf 3408249)) (node (lf 29140078370853) (lf 6375989323) (lf 909415) (lf 136354877866086)) (node (lf 4228259887) (lf 1777753) (lf 3449251) (lf 4228259887))) (node (node (lf 3422773267) (lf 136902151184565) (lf 141302345490653) (lf 3391829)) (node (lf 2214830101) (lf 56629748359235) (lf 62129454227497) (lf 92369177608216)) (node (lf 1026919682631049378) (lf 53331750395977) (lf 132507192107217) (lf 1026919682631049378)) (node (lf 62126769446953) (lf 66526426865689) (lf 3326223) (lf 62126769446953))) (node (node (lf 117110136316053) (lf 12953493677) (lf 843875) (lf 3440993)) (node (lf 6375858207) (lf 127008023109831) (lf 136904835915945) (lf 136350717116456)) (node (lf 127005875314855) (lf 5839151171) (lf 206716307046456) (lf 127005875314855)) (node (lf 29140480991253) (lf 136904298930389) (lf 3227941) (lf 29140480991253)))) (node (node (node (lf 1335443) (lf 31339772813353) (lf 6241820701) (lf 3359031)) (node (lf 100615985488019) (lf 5033746499) (lf 127558718357668) (lf 3408241)) (node (lf 2617548835) (lf 1687755) (lf 7315693613) (lf 123159530176596)) (node (lf 3020251173) (lf 52232641470535) (lf 141303419248833) (lf 3020251173))) (node (node (lf 1417373) (lf 66524816023593) (lf 6376054863) (lf 3342661)) (node (lf 7969822190145161576596) (lf 55531042086981) (lf 62129454243941) (lf 3506553)) (node (lf 10773132750418941878306) (lf 7449862223) (lf 7449927759) (lf 2031736)) (node (lf 7449468967) (lf 48934106603545) (lf 3383707) (lf 7449468967))) (node (node (lf 29138736029715) (lf 136902151184553) (lf 141302345474257) (lf 3359063)) (node (lf 1319069) (lf 56630687883331) (lf 66528037642313) (lf 109961363914776)) (node (lf 30239724216359) (lf 12396716465226540220488) (lf 9445818464107210014928) (lf 30239724216359)) (node (lf 132503030849705) (lf 66526426767385) (lf 3375385) (lf 132503030849705))) (node (node (lf 954862087519273109) (lf 4362592311) (lf 811043) (lf 3539297)) (node (lf 14966579351) (lf 44535120453701) (lf 132506789388457) (lf 136351522422836)) (node (lf 127005875364007) (lf 1744981) (lf 141303956185273) (lf 127005875364007)) (node (lf 1387139475112755220) (lf 136903762026649) (lf 3457321) (lf 1387139475112755220)))) (node (node (node (lf 40134926082057) (lf 35737953558553) (lf 123709890928797) (lf 3506487)) (node (lf 819742003801809042) (lf 13356277955) (lf 13208364209916567371846) (lf 3359091)) (node (lf 3422871587) (lf 7315529805) (lf 16108069036) (lf 136353804124246)) (node (lf 11879686309) (lf 12617996333166656798742) (lf 3162371) (lf 11879686309))) (node (node (lf 1695903) (lf 101717107974297) (lf 123160269275294) (lf 3375433)) (node (lf 2080595987) (lf 125907571876035) (lf 66528037642343) (lf 3416479)) (node (lf 125905424130211) (lf 13893198023) (lf 131957436039342) (lf 125905424130211)) (node (lf 16040468655) (lf 66526426882121) (lf 3195149) (lf 16040468655))) (node (node (lf 46732801155093) (lf 9150449853405433594024) (lf 9445746397716005191840) (lf 3490135)) (node (lf 1810589) (lf 12027736550504854511682) (lf 132506789404901) (lf 136349643374616)) (node (lf 56628540203047) (lf 123159329751240) (lf 9445818464106941382832) (lf 56628540203047)) (node (lf 864788446912544936) (lf 119311441764505) (lf 3490073) (lf 864788446912544936))) (node (node (lf 47830836387863) (lf 4228309023) (lf 57731139018789) (lf 3457381)) (node (lf 53330676293663) (lf 99135754527523827993837576) (lf 136905372803273) (lf 1490998)) (node (lf 26940786663461) (lf 12544200349672429731908) (lf 140754200232120) (lf 26940786663461)) (node (lf 34638307680279) (lf 136903761928345) (lf 3244331) (lf 34638307680279)))) (node (node (node (lf 110512261243017) (lf 66524279136281) (lf 6510338135) (lf 3375425)) (node (lf 31337759301653) (lf 46734143692867) (lf 13208364209366475784230) (lf 3506547)) (node (lf 11141415075) (lf 5436465223) (lf 7584211047) (lf 131956697071716)) (node (lf 1941677) (lf 122060287959190) (lf 3227907) (lf 1941677))) (node (node (lf 3422724115) (lf 136902151184567) (lf 12986944728738600452128) (lf 3490121)) (node (lf 10537361555) (lf 125357748953282) (lf 66527500754985) (lf 3441023)) (node (lf 125906229469349) (lf 16040714439) (lf 13577312605488510795824) (lf 125906229469349)) (node (lf 62126769446959) (lf 66526963769429) (lf 3211535) (lf 62126769446959))) (node (node (lf 117108257235091) (lf 1581229) (lf 6913040483) (lf 3277149)) (node (lf 4228112411) (lf 127007486189767) (lf 136905372803303) (lf 109962437656616)) (node (lf 96218610196643) (lf 696403) (lf 679987) (lf 96218610196643)) (node (lf 3691405347) (lf 136903762043081) (lf 3522847) (lf 3691405347))) (node (node (lf 10256632915856673923090) (lf 1441187619047669808) (lf 13134550210374361710628) (lf 3408231)) (node (lf 10625756950164884652056) (lf 8560262142083443769540) (lf 8855486620552901755048) (lf 117661166649416)) (node (lf 89464347826477860678565896) (lf 12544200349672429617172) (lf 7449862207) (lf 89464347826477860678565896)) (node (lf 101717107859607) (lf 1558297154291384346) (lf 3211569) (lf 101717107859607))))) (node (node (node (node (lf 548883) (lf 12282282134) (lf 6510321741) (lf 3473717)) (node (lf 100615985504407) (lf 1153027619828400288) (lf 129757943210180) (lf 3391851)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 7584194661) (lf 136352864600136)) (node (lf 1342097980676988962) (lf 118761551593620) (lf 141303956250849) (lf 1342097980676988962))) (node (node (lf 630813) (lf 66524279119913) (lf 778327) (lf 3547567)) (node (lf 119307280507029) (lf 46734412161093) (lf 1071984270166769830) (lf 3424633)) (node (lf 55528357437477) (lf 7449731147) (lf 7449927727) (lf 1884262)) (node (lf 7449485359) (lf 53332287348821) (lf 3482023) (lf 7449485359))) (node (node (lf 10134659219) (lf 101716973658265) (lf 123710025179345) (lf 3424597)) (node (lf 6241394717) (lf 47834058006599) (lf 66527500738633) (lf 98966247473176)) (node (lf 1368103) (lf 62127843418185) (lf 132507192107185) (lf 1368103)) (node (lf 11215908654132681343016) (lf 66526963769417) (lf 3195157) (lf 11215908654132681343016))) (node (node (lf 117110136348821) (lf 12953493661) (lf 6913024067) (lf 3473761)) (node (lf 86441664369572614550798358) (lf 963883583378350274) (lf 128108608430249) (lf 1376296)) (node (lf 100617059360931) (lf 5839151123) (lf 206716306915384) (lf 100617059360931)) (node (lf 1387139475112869924) (lf 123709622493337) (lf 3227943) (lf 1387139475112869924)))) (node (node (node (lf 1597587) (lf 31339772813337) (lf 53332555767885) (lf 3408183)) (node (lf 118208171532435) (lf 5570617411) (lf 129757741613220) (lf 3441009)) (node (lf 2885984291) (lf 7315497035) (lf 62129722662989) (lf 136353669906516)) (node (lf 3288703013) (lf 12617996333166656897094) (lf 141303889133760) (lf 3288703013))) (node (node (lf 1409180) (lf 66524816023577) (lf 6376054815) (lf 3162439)) (node (lf 7969822186296669536392) (lf 11953868503918762827842) (lf 66527500755045) (lf 3539321)) (node (lf 10773348923201055662114) (lf 14027448519) (lf 7449927727) (lf 10773348923201055662114)) (node (lf 7449600047) (lf 53332287348809) (lf 3178761) (lf 7449600047))) (node (node (lf 46732801122323) (lf 136902151184537) (lf 141302345474209) (lf 3408215)) (node (lf 14832378013) (lf 56630687948871) (lf 66528037642281) (lf 116558433779736)) (node (lf 56628003282983) (lf 12396716473473078771788) (lf 9445818464107210014896) (lf 56628003282983)) (node (lf 106114751766697) (lf 123709622509781) (lf 3408153) (lf 106114751766697))) (node (node (lf 1237015) (lf 4362592303) (lf 1876069) (lf 3375461)) (node (lf 999887088878043286) (lf 40136939708425) (lf 136904835899593) (lf 1474612)) (node (lf 819750800968704162) (lf 46734814781461) (lf 141303956054201) (lf 819750800968704162)) (node (lf 101167217803412) (lf 136904298930377) (lf 3506473) (lf 101167217803412)))) (node (node (node (lf 145138219417609) (lf 66524816023607) (lf 15034196124) (lf 3522871)) (node (lf 963870386419851410) (lf 13624729795) (lf 13208364209916567371814) (lf 3391859)) (node (lf 6644097059) (lf 6241755205) (lf 1957999) (lf 1753174)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 3187075) (lf 15906250925))) (node (node (lf 13825851550) (lf 136901614297269) (lf 1843297) (lf 3408201)) (node (lf 1270031589472165906) (lf 125908377182403) (lf 62129454243913) (lf 3359103)) (node (lf 125905692565667) (lf 14966972619) (lf 1974385) (lf 125905692565667)) (node (lf 16040452263) (lf 48934106505241) (lf 3244301) (lf 16040452263))) (node (node (lf 46732801187861) (lf 9150449853405433594008) (lf 9445746397716005126304) (lf 3539287)) (node (lf 1302559) (lf 118210990497987) (lf 136904835916005) (lf 1245208)) (node (lf 10846928735012546469922) (lf 131955422773448) (lf 9445818463007429755056) (lf 10846928735012546469922)) (node (lf 3691421747) (lf 123709622509769) (lf 3522841) (lf 3691421747))) (node (node (lf 47832447000599) (lf 11732417495893667069982) (lf 59930162274341) (lf 3506533)) (node (lf 35736342732825) (lf 99135754527527676485877768) (lf 136905372803241) (lf 136352327729216)) (node (lf 89464347826477860678582308) (lf 12544200349672429731860) (lf 136904768684216) (lf 89464347826477860678582308)) (node (lf 11437260579666835947558) (lf 8265118743802991411352) (lf 3309867) (lf 11437260579666835947558)))) (node (node (node (lf 11275534473) (lf 35737953542185) (lf 794719) (lf 3408193)) (node (lf 84628054252200188107210772) (lf 55530236715075) (lf 128108608413863) (lf 3539315)) (node (lf 1351717) (lf 6376005711) (lf 62129856897071) (lf 136354743648356)) (node (lf 1433647) (lf 118761685827734) (lf 3326211) (lf 1433647))) (node (node (lf 5570207763) (lf 101717107875993) (lf 12986944728738332016672) (lf 3178833)) (node (lf 10671579283) (lf 125358554259650) (lf 57731273269289) (lf 3473791)) (node (lf 125906229502117) (lf 16040845519) (lf 13577312605488242360368) (lf 125906229502117)) (node (lf 35737416605737) (lf 53332287332377) (lf 3244303) (lf 35737416605737))) (node (node (lf 117108525670547) (lf 1581213) (lf 827491) (lf 3318163)) (node (lf 6375596059) (lf 127008023060679) (lf 132506789404873) (lf 123156577386536)) (node (lf 127004935774371) (lf 5704933443) (lf 203416228479026) (lf 127004935774371)) (node (lf 3691405331) (lf 119311441666201) (lf 3178785) (lf 3691405331))) (node (node (lf 10256777031044749778962) (lf 1441187619047669792) (lf 13134568224772871192612) (lf 3424615)) (node (lf 10625756967207516225564) (lf 7969930299079227113608) (lf 7449976907) (lf 123158724870216)) (node (lf 8560081976655523119240) (lf 119311307415701) (lf 25636487262) (lf 8560081976655523119240)) (node (lf 12349530278) (lf 1558296054108602394) (lf 3244337) (lf 12349530278))))) (node (node (node (node (lf 548899) (lf 1515577) (lf 6510321693) (lf 3506485)) (node (lf 118208171548823) (lf 4765294659) (lf 129757943210148) (lf 3285391)) (node (lf 123708011454617) (lf 630859) (lf 7584194605) (lf 1638472)) (node (lf 1417261) (lf 120960574849172) (lf 141303956250817) (lf 1417261))) (node (node (lf 630829) (lf 66524279119897) (lf 778319) (lf 3490115)) (node (lf 101715631349911) (lf 55530505183301) (lf 130857387475110) (lf 3449251)) (node (lf 55528894308389) (lf 6375989319) (lf 909391) (lf 136355548954736)) (node (lf 4228243499) (lf 48934106603593) (lf 3514795) (lf 4228243499))) (node (node (lf 84672462880915) (lf 136901614280873) (lf 141302345490641) (lf 3473749)) (node (lf 6241361941) (lf 56630151028807) (lf 66527500738601) (lf 100065759117336)) (node (lf 30239321546787) (lf 62128917192777) (lf 141303419363537) (lf 30239321546787)) (node (lf 11216124826914795126824) (lf 53332287234073) (lf 3227927) (lf 11216124826914795126824))) (node (node (lf 810733705035423890) (lf 105565197271196) (lf 6913024035) (lf 3490145)) (node (lf 10805829783) (lf 1035941177416278210) (lf 136905372803301) (lf 100067638165556)) (node (lf 127005338427555) (lf 680003) (lf 1693419987324829752) (lf 127005338427555)) (node (lf 1387139475112869908) (lf 136903762026697) (lf 3375401) (lf 1387139475112869908)))) (node (node (node (lf 1597603) (lf 66524279136309) (lf 53332555767837) (lf 3424567)) (node (lf 118209782145171) (lf 6644359235) (lf 1892455) (lf 3457393)) (node (lf 3422855203) (lf 5436448837) (lf 62129722662957) (lf 1736788)) (node (lf 7315267629) (lf 12617996333166656897046) (lf 141303889002688) (lf 7315267629))) (node (node (lf 148439304618014) (lf 66524279021593) (lf 123710025162959) (lf 3211591)) (node (lf 7969822190145161576584) (lf 11953940561512800755778) (lf 57731273498697) (lf 3187075)) (node (lf 10773348927599370608674) (lf 14966989007) (lf 132507192058063) (lf 10773348927599370608674)) (node (lf 91277957943850287122169894) (lf 66526963769431) (lf 3211529) (lf 91277957943850287122169894))) (node (node (lf 29139004497941) (lf 136901614182553) (lf 9445746397716005191888) (lf 3424599)) (node (lf 1286293) (lf 12027664488512367419458) (lf 62129453998121) (lf 117657945423896)) (node (lf 56628540153895) (lf 132506252353743) (lf 8892402629997261095088) (lf 56628540153895)) (node (lf 132503030833321) (lf 119311441764553) (lf 3424537) (lf 132503030833321))) (node (node (lf 30238247673875) (lf 4362592287) (lf 59930430972003) (lf 3391845)) (node (lf 35736342749209) (lf 48933703852101) (lf 136904835899561) (lf 105565330604086)) (node (lf 1035927981531652258) (lf 48933972254741) (lf 140754200363224) (lf 1035927981531652258)) (node (lf 1499191) (lf 123709622395033) (lf 3522857) (lf 1499191)))) (node (node (node (lf 145140366901257) (lf 31339772715033) (lf 14832795804) (lf 3277119)) (node (lf 1253401) (lf 111063963566275) (lf 13208337187768711561254) (lf 3424627)) (node (lf 3422904355) (lf 7315497029) (lf 7584211047) (lf 1835104)) (node (lf 1417381) (lf 122609976533143) (lf 3195139) (lf 1417381))) (node (node (lf 1204243) (lf 106115288719529) (lf 12986944728738600517712) (lf 3424585)) (node (lf 87421711769747) (lf 125908377215173) (lf 62129454243881) (lf 3383707)) (node (lf 125906229436579) (lf 16040714443) (lf 13577312605488510992464) (lf 125906229436579)) (node (lf 35737416622121) (lf 66526426882073) (lf 3260685) (lf 35737416622121))) (node (node (lf 10182981046451145187346) (lf 9150449853405299277976) (lf 9445746397715736690848) (lf 3359067)) (node (lf 4228128799) (lf 127007083520195) (lf 128108608659657) (lf 98967321215016)) (node (lf 10847144907794660253730) (lf 131956429430990) (lf 811091) (lf 10847144907794660253730)) (node (lf 3557187619) (lf 136904298930391) (lf 3195163) (lf 3557187619))) (node (node (lf 47832446984211) (lf 1581121) (lf 13134568226422340206660) (lf 3539301)) (node (lf 53330676293661) (lf 99135754527527676485861384) (lf 132506789159081) (lf 1572928)) (node (lf 89464347826474012186542088) (lf 12544182333624451366932) (lf 1153058409375531192) (lf 89464347826474012186542088)) (node (lf 11437260579666835947542) (lf 9150593986187708924056) (lf 3457327) (lf 11437260579666835947542)))) (node (node (node (lf 13423018121) (lf 35737953542169) (lf 6510338135) (lf 3440961)) (node (lf 84628054252196339615170568) (lf 46734412128323) (lf 130857454854342) (lf 3252619)) (node (lf 55528088969251) (lf 7449747535) (lf 7584211023) (lf 1867876)) (node (lf 3288719403) (lf 999917878962077846) (lf 3350935) (lf 3288719403))) (node (node (lf 3422740499) (lf 136901614297257) (lf 12986944727638820388896) (lf 3211601)) (node (lf 1946378261) (lf 1630279) (lf 66528037642341) (lf 3506559)) (node (lf 810742502202319010) (lf 1712209) (lf 13577312604388730732592) (lf 810742502202319010)) (node (lf 62125695672361) (lf 66526426865737) (lf 3260687) (lf 62125695672361))) (node (node (lf 117110136283283) (lf 1482925) (lf 6778806339) (lf 3375457)) (node (lf 4228112407) (lf 127007486173379) (lf 132506789404841) (lf 126455112319016)) (node (lf 100617059377319) (lf 5704933395) (lf 2039929) (lf 100617059377319)) (node (lf 1482805) (lf 136903762043033) (lf 3277089) (lf 1482805))) (node (node (lf 87421443301523) (lf 11806208975238511067168) (lf 13134568226422339960868) (lf 3457383)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 1630363545496207434) (lf 125357748158536)) (node (lf 8560118005452542083208) (lf 120960776315076) (lf 25636487230) (lf 8560118005452542083208)) (node (lf 12349530262) (lf 1558297153620230170) (lf 3375413) (lf 12349530262))))) (node (node (node (node (lf 141841429446674) (lf 35737953558581) (lf 6241820749) (lf 3522869)) (node (lf 118209782161559) (lf 5033730115) (lf 1062977070777794724) (lf 3375473)) (node (lf 864779649745649816) (lf 647243) (lf 7315693645) (lf 117661971955796)) (node (lf 3288703019) (lf 1761367) (lf 141303956119745) (lf 3288703019))) (node (node (lf 147339658756124) (lf 35737953443865) (lf 778271) (lf 3178821)) (node (lf 7969714099905612644488) (lf 55531042054213) (lf 1908841) (lf 3473785)) (node (lf 55528894341157) (lf 7449731143) (lf 909359) (lf 1966192)) (node (lf 4228243495) (lf 66526426882133) (lf 3547567) (lf 4228243495))) (node (node (lf 1220629) (lf 136901614280857) (lf 141302345490593) (lf 3490133)) (node (lf 10805813397) (lf 56630687899719) (lf 57731139051561) (lf 105563317338136)) (node (lf 56627600613411) (lf 12396644407632502292552) (lf 141303419347153) (lf 56627600613411)) (node (lf 132503030849709) (lf 66526963769369) (lf 3277079) (lf 132503030849709))) (node (node (lf 954848893111279762) (lf 35738356211743) (lf 811075) (lf 3514795)) (node (lf 14966595743) (lf 1646665) (lf 132506789388489) (lf 105565196386356)) (node (lf 127005875298467) (lf 679955) (lf 1693419987324829752) (lf 127005875298467)) (node (lf 11363446580124630417428) (lf 119311307448473) (lf 3424553) (lf 11363446580124630417428)))) (node (node (node (lf 13020446866) (lf 35737953558569) (lf 12839366271999003951132) (lf 3473719)) (node (lf 118209782210711) (lf 97322144410151951708749891) (lf 61029808365639) (lf 3482023)) (node (lf 6644080675) (lf 6241787981) (lf 132507057823917) (lf 123159664394326)) (node (lf 7315234853) (lf 12617969311018801217558) (lf 141303352131776) (lf 7315234853))) (node (node (lf 1433759) (lf 101717107974313) (lf 123710025162911) (lf 3342663)) (node (lf 7969822190145161560200) (lf 117111478853827) (lf 57731273498665) (lf 3219847)) (node (lf 95119098552483) (lf 16040730831) (lf 132507192058031) (lf 95119098552483)) (node (lf 11879702695) (lf 53332287348761) (lf 3178765) (lf 11879702695))) (node (node (lf 46731190542357) (lf 7084382990303170461848) (lf 8302034753247350751392) (lf 3473751)) (node (lf 14832345237) (lf 12027736546106405347394) (lf 66527500509225) (lf 126454038577176)) (node (lf 56628540137507) (lf 132506252353737) (lf 9445818464107209818288) (lf 56628540137507)) (node (lf 132504104607913) (lf 136903762043093) (lf 3473689) (lf 132504104607913))) (node (node (lf 47830433718291) (lf 4228309039) (lf 59930162520101) (lf 3424613)) (node (lf 53328528793625) (lf 99135754527527676485877828) (lf 128108474212521) (lf 136351656640566)) (node (lf 1384489) (lf 51132995510293) (lf 140754200363192) (lf 1384489)) (node (lf 31339772796951) (lf 136904298930329) (lf 3195179) (lf 31339772796951)))) (node (node (node (lf 145140367032329) (lf 66524279136297) (lf 1826911) (lf 3350935)) (node (lf 18143619768341) (lf 1613893) (lf 13208364209916567142438) (lf 3473779)) (node (lf 11208532131) (lf 7315628109) (lf 925807) (lf 126459138850916)) (node (lf 15906218149) (lf 122060287959238) (lf 3219847) (lf 15906218149))) (node (node (lf 1812111379) (lf 106115288719513) (lf 12986944728738600517664) (lf 3457353)) (node (lf 10671595675) (lf 116561655931074) (lf 66527500755017) (lf 3408255)) (node (lf 125905692598437) (lf 14966972615) (lf 13577312605488510992432) (lf 125905692598437)) (node (lf 62125695688745) (lf 53332287332425) (lf 3162383) (lf 62125695688745))) (node (node (lf 86321931657363) (lf 1581237) (lf 9445746396616225063072) (lf 3391835)) (node (lf 6375612447) (lf 118211393167559) (lf 128108608659625) (lf 105564391079976)) (node (lf 10847144912193109418018) (lf 5839167571) (lf 811059) (lf 10847144912193109418018)) (node (lf 3557187603) (lf 123709622509721) (lf 3244315) (lf 3557187603))) (node (node (lf 47832447049751) (lf 35738356228129) (lf 13134568226422340206628) (lf 3359079)) (node (lf 53330676293657) (lf 128106595147973) (lf 136904835670185) (lf 116561655005256)) (node (lf 89464347826477860678582280) (lf 12544200348022960848916) (lf 1153058409375531192) (lf 89464347826477860678582280)) (node (lf 11437233557518980268054) (lf 1558297154291384394) (lf 3178801) (lf 11437233557518980268054)))) (node (node (node (lf 13423149193) (lf 66524816023605) (lf 6510338127) (lf 3473729)) (node (lf 84628054252200188107210760) (lf 55530505150531) (lf 130857454854310) (lf 3375481)) (node (lf 55528894275619) (lf 5302214727) (lf 7584210991) (lf 131956831289446)) (node (lf 3288719399) (lf 122060220711062) (lf 3416479) (lf 3288719399))) (node (node (lf 5570224147) (lf 136901614297241) (lf 123710025212113) (lf 3375445)) (node (lf 6241361947) (lf 47833655337027) (lf 62129454227529) (lf 3539327)) (node (lf 1026915284316102818) (lf 53331750412361) (lf 141303419363565) (lf 1026915284316102818)) (node (lf 62126769446957) (lf 48933972287513) (lf 3293455) (lf 62126769446957))) (node (node (lf 117108525703317) (lf 1482909) (lf 6778806307) (lf 3408225)) (node (lf 6375596055) (lf 127008023044291) (lf 136904835915977) (lf 131952670539816)) (node (lf 127005338443943) (lf 712787) (lf 206716307046488) (lf 127005338443943)) (node (lf 31339638579237) (lf 123709622493385) (lf 3178789) (lf 31339638579237))) (node (node (lf 100615582834835) (lf 1441187618644951072) (lf 128108474179749) (lf 3506535)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 1630363545496207402) (lf 126457259802696)) (node (lf 8560118009301034123400) (lf 990910679573102740) (lf 25636356158) (lf 8560118009301034123400)) (node (lf 101167352037526) (lf 1810525) (lf 3391797) (lf 101167352037526))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xecc1c748c98aae22d42be48c787462192033c1eb019a019a42fc4f310bd1a4e349855a918b04c424246338c660bc2433c3b706b2219a461c3cf070116de35685b69183180c0f146418ab619041c545c7805a01e42de86850b8d19c61b8867108f122fe04b885c917b074c3ac453d838214f2321c6a50c8519be352866e8b9b1a942e648b5916a1aea45dc5850fa922e62c287d28c6b1a9431a48b7879a1d02309c6230c2522d633e84909167002c16f8091073d22c60d58596915f0b1c456c38b092222ae33e864e91531e542bd487b875621ea453c8770af522960ad849e9147134c24f48a18d7614ec346c68f0d19227e2af881106e122762818896913714641638899900615ea44bc45b08ed16ee2dd802c912b02f405948938fb610da448c87903e919963338664911f1ffc32e488d8c0e078a359c6b30d6a1a1a445c061015d145628a846109211e8e03587a29113011c444481b810e206a444c2970705221e0928770910b0b6c26f83d90601220e1ec857290df0eec437488180a2079a43fc14d092521f61db887b868a10d23d7c14d0ab6124c3d7869290f31ae4306c6a50c1921de35c867b8d4a19ea43ac6bd0c8e0dc2439c3c10456158a320c64b0d621a4a2cfc59f0c812006400885c90e304940f44649838205da2d4c6490b52197421b486f81ee10da436c7ff0d3d21ae039838c8b4b19442d2856490c7218c0f24869838214da433c2a706e121961ab837090c71ffc2fe48618a2e15ea40cc4c310321dca42fc2450add21761ab837290b7206423b48598ec611da39dc55b0e76159242bc167094918860b384a08b4f169c31048558a421242429c0f7044e09fa428c3450a69213e1a2853c909b12ac2af484b8a42124a424c29b057e0bc2423c3610b2121161ff82970709210e22d8507055211d2304c6090d6a17223c0c1f30f021832420c0f3009a026a2cac6af0b2920fe07a874f8e9e00b241ec1d303e91efe02887be9077138c24e45af8b5e009a412c161104920e61ab883780a20dca41ac4c3054e11d2419c2250ac520c60eb85908b271e8423a45918b261642417c2c7071520b6354864706e520ae02881e4905305840bf48278a5e059424f4825846a07ea40ac2e11029208616f8821093a0e7c297852d1047023c0194821801a0b7c24e84a10a5e05aa40fc2210022028236ec81f0dfe131c36e481f895a12bc36c481d85b2127240dc3d1073520663b1855e8b3f167c32f8436902f1a842af45a18d7216842af46378d1e18da40ac52d0939111e22380ac9027106421b48118f361a822d2c5a50d51203e134857c901b050c0ff480b8b5219241c54809883a201e134857e900b0b1c20e87e310071e0c1c5464d8d4a1932400c75307151ffe35a86488ffb091c2b84615838205e2139c02d04e616f434286148ff7050c24b47f9858e12422e0c5630f161a8212dc31b04b51676016859d0b811fde32086b10cbd1fd62ac83748fe70a4417247f1846615ca2f6c5a70bd91fbe294857a8bcf1a942f347ed856a120a3f5c5190fd3116424847e788b212523f2c161093d1f8e20e857e8fc30b6c24e47df886e1f762bd87db8f2619723ecc0a10faf07a42ff85ca8fab13642b6461b846615c218ec5ff0c35096e18e857a84b3096c12c802a8fa709042b845ff8d6217fa3e6c7cd0af518ce319866d8d6219b23e8c7430bc9174633385d08f2f1cdc28c87968f031e042be47cf89e215b224cc52109311a8e30486b50c3116862d086a28f9b1e5439b47cb89ee1e623e4c57f065215f22eac6af0ba916e62dc82f48f8f0e2c193857a8f8b14742bd47c3847a07f23e0c6a70cfa124a3dfc35706e917a611981fc8b47168c2f447bd87aa1eee2c3856c8f730f3c2b947b7879e15b23dac2410add1ece1ec856c8f631d0c2fe47af8b3e19e23d6c41b0afd1eae20b83988c0f169c30347a98492073c0bf47a78b521acc2be47a58d421ac42ff81e68c8f169432347a3857a0e6a3d0c3750ce319c434786448f3f079c3cec6470cce18123cdc6b10c811e6612285728c071d6c30147978afa1e5634f87938d6a1aca3c8c6a30d4a1a2a3c7c6b30b5217f40f445e38d3a178a3c6c2390add1e2e2cf85ff03d11e2611c85708ef70b6c3bd45b98c7217aa2cbc02d0b72165c2ea80b28f0f134c2b646398b4a18e23c2c3e50ad91e0e32687818d4a1ae23bfc2410b0a15ba3bec2db09411dee1e6839a8ec31d842ff477989b21dde2c1856c8cef1ad433b477581a200aa3b9c2a708f11dc622c84768edf0f3c1cc476d83a61acc35c85a90b4217f430c860d03ca09ec04b81f4833b06740c1476b890a1da6287802a8ecf0adc24444ff88b6140c27f47658cee1ad42f247638cda1d8635886a08ebf183c33ec68f0cf91d760a781510e7f1cfc003475b8b4619c23acc07303e91d5e0a681f28ea71d4c32447558b3e19041b947538b5218fa3a8c19900551d3e2dc874d804e16c62cb85b08e97145424945918b22001a3a4c0530e8f001c01385910d5a16ba3a2c1f30d3e1d0e35a86088e830b6c1cb473f805a165435785b88e7b16e4016473b8d221ad434f4739810e0e6a39bc4b10ac11cd60b084a08e6712f42b047318962157a397c21f0dd91cb639586ed043e1b92395c20d04261b9a390c72b0e361c8425487248e571cac38b84b10e311cae25584bd0e3d) (ReplayFast.packedGroup 6 0x1f0434849e184f6030c060885c858710a416148eb824e078a137c26f11d615f24efc26903e527761ea87d38b0e1f4a4edc63505e9276622e845f0b211e76153877303ce15543ce49d7849a15c2302c60503cd2756163851490c70d5c1d4805110c621aa4b4c2ff12d20c0a4e9c3a301ee167c41c49d1854e049433849cf8bfe078a4e6c49500e2248a4e5c4f70ae5272602989c785520a843a3475387460d5c4358753106d27161e58380912f049c44b49c3871e22ae4558494938313c418149bf85920b2c39f49bd8a6a1e442b049bb91a219b4344489d88b616d444e49b988ee26de2ab81e2936b050c0fd49b388be075432849b1846607ea4d7c74d064a038439e49ad82c208f40be49ab8092075c0f249558b0a25523a5c4610e9526a621287ee890f0adc24349a787360cdc3f949a587920ecc38849a387c21e224d0c4250af5267e1ac83f8933b010c0324833916e1c4a3b0c3c100a220cc3b081e491330e9c49b42c38a3a0b0c44c499b8b0e241a2e9c09f0ba6194a4ccc5870f11265e1ba89958c8e1762415c21d1055264e1c182f785ee264614882b8931b263439e498f898222724c6c9470b792276092889c8f3b1e741ba498b8c760d1a4c4c42f085a00ca2dac75b0b69261e230865088fb0aa4285847c8e830f4c3a04985892215541c542d1878a0b4245fc64d0c8622fc49b47fb844e03dc13e4465857a1fea0a3c465028e124a4c1c4d50fd9260607b805492ff0d641b842bf857e25d24bec0f5018a10da4bdc96101f125e61f8865692ef088441548b58a520b1445a87ee92eb0d841c54973879e25c6269857292df0d5c1c5496d89be1f82342c3f10d0925ae1ec8740868310ec1a080ef0e9d25a6195835492cf0f944a84965857a206a43dc3ab068a21ec061843a92c7004417849618b661772187c43b061e10da4afc06b013925760b181fa85a3004417982d105e9256e26a87e0867f0cfc16182f292b31164257847892af199421b495589ca1e324a9c2b5090d181630285d10139254615a837c929f0acc1be494d86ba012c1b947c788521f1a193c3270715200e21488030fdd250620f89409297013c050494989b61f824a3c45f08ba16524a2c41d126d102e205883706b70d6c1ae85948f57182c35b81f50afe01ac3d54943810e24061ed82db0735068e170803282e7068c0d48172853b0ee42b186a10f3616dc2dd873d0b5e102c14e859906ba012c416429d86b60a741b8407b83ea23ac480807a9283096c21a493f8772158a49ec3d9120524be125892e92770fc4481493987b20c0a233c35b08ce16fa49bc357071924d602981e49267004417a493189a21212486c45b0a4e243223ec12508f904f60ca813c905b20b42b1492f87ba15c2205c40d08161d321b5c1e70aaa0dac23c479f80a21e7c41b492d86b60d742c8492b868a0f1421a4837877620da1b3c3670b310b4614282d0911319b42ff84791112079a494c3d1124f021c1cc492586ca1942491c14b028e1cfa490c8a90ac10d0620183410869247e2448483032e04f20bbc08703f9055e0bc81770212055a429c1c110a524760a6869a85d30e8c1ab86b90d7a190c32682e90b7d202e405869e923714643ee887c92330a5c08d8488922f1e0c2bd48f791ee169c35f4577849615da48ac4610a42194435b857a92270ce4171491189a61272487c32b06a1243623b873d0a0e1d32485c3e9121308fc2b8490787d2241a481c4df0ad90ba6332838b05d210d2156c2ad000e18a2174c28d06320dcc1b8804b05d20c344814907849615c2482c23f0add240e15686270c56164423282ce920317142dd48ff8ca21ada47ec0070c5d23ee20582a906e1238e2ea873c9097212c114821f0da9212e36b82230dcd1c3e20d84230e1d1fae196833706011b6e03983908d6b1b6c1e186d88d6308b400881788d5f06cc08c46a589b61272351c33706660a5234ec0f708711a6e230884a8d33116c23a4697868a004417942fb855e0bea34ac383019e0df2349c08d03f91a462658560827f07ac0ca813e8d1f0f94342c4df0ae5199e09281e28cb70f9432bc4eb0ae5195635182788c2f12a43f540078c2e001a016c65b005916ce34285b28b371a142cd45998d3a16622f0c69d0bc1171634e85c48bdf1abc2f745c38d5e170a2dfc6a50b7d194635886928c4b1ac432b45bd8d6a16f2311c6b50ca9038e31180e28ba7188c2e9428f8cce0a3a2fac6670ca106b634781ac8ab71a6c2ad45d98d32156a2dfc6950ab516f6348855a8b6b1a5c2ad428f8c4a0a3a0d6c5f50359038e2ec80e2805b16fc01645b38b7a00b2013c5b3004d166e2da8026800f166c00345998b32001a3b6c20b0ed9210610e88408933118424c48d5849a238a443c4a911a906762578886830f061c0ce48f989da15ca47bc0f7043a09ea47ac6b30af923ce2a5832f0aa523c60a182bd094123be0f186018d4a1802341c6b10d0516de2db802c91db0cf421d48eb835606a40f948e984e2239e210857e8bf3108c1af838a8b2b165400345b18386009c2d885f891cb156443548e389ee0fc42ba48e1867a0af418048df8d6614da46ec3ff086d053e0a784650925236e290857a91b3105c2bd48d789da15ba356c4f70ae918ae356862a91ab11643a548d382c207ea468c4c110d1233e0b38202919b10ac2bf48cb80e6)) (q (ReplayFast.packedGroup 6 0x116c3b1474583a61d1255fc0af11f2007a55ec125043605d255dc4e70fd92ae611284b70ac92ade0a585238a46124a55ac08500652a7e0308a9e9567135c24f4ab189aa2a324c7c98f0a0626ea34bc6d30e4e1a5c38a4aaf880220da032c3830d2a01922b3c4c30acd0806041820092bf0b7c007494b87820ef436445518476007c053432d92be080a17dc8b7079a0cb417d40f381e6252a297c52d0a5e00ca0c9c5510a92064c0e84aad8bc2009a555c22f11a50c66178831905e920760638353089d1ec624f816910391d461f18a8f0701122e09d87510915149e3ee843884c7149c3d841ff82c207fa130c26304c200aa554c0cd00550c7613c831d03c52a9e11f823d00351bb61e78396845713dc1f2823d0ae5084e11586c704261b12115c22b04321bb254cc521114e1a6a3fdc1c10ff5244e24f89130941214628088508e9f118454c4305860a1d3a0ecc20f03b205144ef4aa58e3a13143714aa38e4e1b4c38286f50dc60fc450d469186ae1a444fc4745897205343a28560954311642558474953f0f441c14a9d843e1cda54dc3a70abd2a663488736952f08ec0bb4a9586a611522a0c53f0a812a4e0218090918308242578459024a230423c4a91836605aa547c411005516061348580951b0ad424184890d2a065c0154a8b8cfa1aec28c841d0af52a260a684bb0929286e124858514351df6271877c950f0234101454782621aba228c4510a8e113a542c0c7020d2a0e268849e9503031c2274045808a003a096c5e10259036e1fd83f701b617622a7c4f50aa5071e0e3854e8e77116c39d408b8116003a53fc165006529f632887aa80fb01f40074a7b82b605f253cc3d5072d29de0b4849e94eb06640a046df88b2124425784a90dbd29ce1dd80f70b3e20da3acc15d03f50bfe08f81e283cb07943ac42bb85760bfa538c29705fd29be0d98032946b023c1cc4761844a1d824f9c2111469218e0e98862917b082c45e48978a12225a3fac3c10fe91e76263879c842f12e410b48bf875222fa40cc3bd1031218e105886289fb116c27e46b1843627ca23ec4c108f90cfe1d5833e899f133c358485588c221524eac4b313a9289e2978a2690bb0e9c42e481d903a00ca536c70d128a1c4a507c23f12f10e3e507838e901b17342f3809f101a05d241fc269029a25d2078c0f1107d29ae1ee82470ae505e6008822702f129a620e886094cf00240324a6580ce07f2531c3c30abd2986272877e94bf13b452d4a5d883e1fba121c24303d5296e1f48a59849a15ca52bc26912e91a06309868094ab16142bb49b98d42071633689b8834309ec13f81a10389294e0e981f68213117c084847690b712f422d885a94a317f40f147d183ee1f440ba484f80160192239c4c70022089c07b81c1068a10ec33086630bce18d43468179126611cc4274a4f824a1e2c3254a4d831a09fa525c317062210f2524c459092525161d18944948f14342d74a4584d21164257814d1466124a47ac51711ea2342521c41b100d290632686b9101128fe2c7856c947b0d7c211882e947715fc06e838c8b5b08fc2b941b9837216b251cc14312e90ca6038842b07190c9e19483268f8f1ffc3c987c681c709b40714a37899a185600882270c290c6e18d83290a6928d613487588e6b135c39a485b8a06216a033c1eb0086019a3fac2250ec201443fa47638abe1d8c23c44fb87ee13ec2bd4a3390ee15f2056c35f11fe27fa049c0af015a010c0494a3180c20e02517c4790aae079a516c4f3145708f42b744fd8a0613f23a8c75103d5097612e825f005527360f584850ea303343a8498589c21e62458c6770ffe22c41c583910a5215541b08363139922c633b87ff130920e6122824700351e461d488388b2f1e4429b43fd876622ba1b3c3cf06f90d961b28366864718941fb899f0afe0c8c06c8037017a22c205fc3fd07ee036405f859694530d641de873a944f13740af849e944b0d3c2c4845688df11bc4db497583a6081c0f945ad837e1d3a205c28512e9005e02880f71446284c050840b0b5a005a3a3c4230af505ce28984a48247052c0b98492823b048c08e87469447047c0ea81e6944313c44f14a1f87d6240a408c81106e91e8602887a0943b023c0fe4a1b89e615d24d1c587134528662628566942f108c43045418a82114a50ac4dd0fc91e8626382a70f421e72509c12703d12846163835f08320e2a507c06b04052836092878a9417023c1014a0386be280a3cec1250f3a155c3b94a098a4215f2503c29b08ba11e24dcc5ff13712036035880c940b050c0be4a0388460e32500c06b03f927fe211857e93fb0d7c20c838c93f70fac17f49ad89c226b206bc08707ae0e6a06ac0d501ae15fa11bc23702ed27e61d3856286bb069c1ae49f1822227c21aec19f04f1076e0ed835d0ca10c6618c834a90d70ea443549f7838227d61a2853a93e704840f149f18212078a4f7c1e3031609e24f6c15f094527ae192849082ab0ef42b141138226178c0aa41f583a6081c133807703e927a628b857c93cf09344f2c4e10ae5182604e860903ed278e1f5856c913b161427885748f3b0494263879c8f6314942db40df84e207d406f857e8bb300dc05944718bb2156c32886470c0e1a841ba81e708e215920f2c7b103c9184e30981f68f83130444e46918b7a1a7a10bc14d042e) (ReplayFast.packedGroup 6 0x1c0a5aac4bd16a91c5e3b5813700551bf637e86ff09861c5a4f6c4e313d92d760af801902f52d6e425856282bb08ec00c815c8e5b1c744ac86e28dd31c743f487228d931b2439686e88f4b1e942b04b5988b61c725abc13309091bf625584b70df9084e109856296ab132437e471b897e1c6a5a9c727097a1c725a8c7270dc621a437a4b4f8e4e13f438e4b4d85aa0be25a5c4730e392d2610d86c0968f0f943e5488f911e10ea5a2c3e913ad1e16275878496870acc48f4b3f858e053410a80730d022a22198c2b7123d0a4e1988293166911ce37a86e30e0a1c5423986d28d0b091c342478d8b0a1e32520c60d1079209e4138032888b2cfc52043378dea09a437841b1866e0cec24e41af836206bc24f4443888611142b64b418cde11ec0f085be91eb1bc437a826911e92cfe3868b3d8e2a0e8c3894b3b84961a1259cc71d06ea0a9c3824a418e1e1c5438986f50de229041c547c18e3a1c9c37886e30f821baa32ac1c10ca906ce250849d036614c259bc23d11a52cd62508a6f09390cd612e824e86630cd4198849c9633127c19c84a08eb31d64019480f8b0613cc58c4759847a1d62379c7230e4e1bd437186f1101e21dc37948f58e3a1c9c37a88f50dc52bde39186f50de21bac3718b0915ee074c0a687809377074c47f498f931e1c72435c35710d506664dd81989667003448f4aef95de1daa407c71f101d2cc612688f8965f1c8c37186f1029a2a62596c6eb0de2074c37586f10da6082c440456f84921614279856e839308fc0bb415d839205740bf4b298e461c7422c8b28965713cc591483f8e461bac37a86e3107e1bc2594c4ad0ee52c9e07b86d2964b1da42414b23849a154a1aac355060104e6276824502712c8611e89ca91af08f446b498f8dd61bd4393898f0dc50236046800e802f0eec00b4af7840e083c36a483d840e20f23edc43b0fb6236a0ccc19904c926564ca883693eb092c4bc480186ae20024ddc0290a21189e25989f485571bc45078704833b0b2457b41238a32067428581c1043612a422c866f0bce19ec23c81230c2e292c0a382850556189c2db859104da075c18e419d9376067252cc3f109ee296232bc3eb0cad05b629d850b068d04e609c89cd030205f40d7816c963f1ae432689448d5b092435647f989661fe258ec5550e4e226c382489d84960fc444e440d80a610341b94abf80a60dca486c50d024e1dc2191c359064523d628188f488e70f1423941e583a60792379c4b50de5005e10e8016903b14944864655840e1952402c3ab1009200e16588028ebf086c3af40cf819e207255cc979157d052e257814a8f430efc3d042fb85ae0bea55bc461156d15461e48ab8815315440544aaf86b22aba508c4ab0ac91bbe1d58a10834705a40d146c983ba1bba2aec55d0d911dd60cc877486bb146c1ae849291e7107446d455387ba15ca1a8c55311e60d42423c363108d273609a89cc83cb014410581e496330fbc58c4b1b87de16b258cc24d0ae92c5e09a8766962b091c4bc4b13849a25e22bbc58707de15da588c2bd067a0be23d0c2210f41281608d8a04961f00340a04b0d88b20a9c585c99506e11b1610482210d89195632a89749613146439347918f221b4a583cad7027d24261f789088627002c048422f827208ba166c31305991e4638687130f221baa582c70d074e1c4a574c72315d21c32581c081001d2c062ac893495ff1c541e386d295fb083441e4afb950e003a01dc03b00a90dae33685ff06d6194257cc1e106e9069e52481a70af92a86067802a949714a41658490818b03140f4405980b2003a4a5c63b06911bde12e86ea87131aa433286a10cda03dc1e38a4b087a0c34550432580d6026a0a5c14b0a562922166c31708e90a2e192838905160b32314c62905550dbe092836f03d11b2e4a586cb07921bda03fc07f001d2bde231849080930124491422d844608b436145818e4e1c8c37886f50a32160248ec705058e1c4a3afc14d123a074c3af89de95eb14543934af38d7615ea457c3a5115d148629088ac95d7065401546fb95d60ee437d4af1827600aa3a2c7230dc61ca437a86f10dd608a43a24aef832a0992576c33b0a611a6656386b90cde1a6438e4aeb8dee0f0c38446fb877a1bea574c357105d2b9e425856091bf218428b88de95cb0cdc19d84a494ff29fc08c4ad595aa1b8a3e0c1d30f812b8e28b872695c300cc0b1811895bf1ae433d89d4948b1c8c38e87270dc61bd4378851914892b760b481fa95b7020c01949a5802203e2364c6c9134a0ed437c4acf866e0b923a8c05f0ea1063629d818d0a692ab655687110e160ea43684aad959e1c1c1da86ca82532ab4094415982b204623dfc7130e1a1bac3df86d295b30e6c56bc043001d1b363898723105e1c12364c6cd07621b2256ac1250dd51c7e28b85210e3d2b4e38986eb0de222f43694ad18e1a0d5c389422f845e07aa4eac7050e261c8c4ea8726959f0f041d386cc846308c40f543ad8e2a0eb43894acd8de21c8c48e86e28e970ec41d386f68e5f16143c442e385220b8a395c5210e451bce0a6874a8ddf1cac37782070de51cae395872e95932b2438e4a9b8e1a2a6c3894acb8b1e15c2563cac70e392b2623a8ac78a061c9a54cca990e452b16408855e95871c7439186e30de21bac460c1d3118116862d0857e9583))) (q (q (ReplayFast.packedGroup 6 0x1ce4349895f072a233a190c4df064120a646d882910a9244e1e787b70ae609242c74829882e0af437641cb86ba072a1a8ca7506a10506270823d02811e861f489e686430c843f04141935a20a40c881408eab08f44f2449d85be1272373c6d30e1a1e8438240f381e610243aa85ca8daf1b543638b490d851b5636a8221043a1b5a36ac6e7044e1b523d0c6eb0dc61e8438e48378da61c5441b870c845f011c11748ab8836236a183c15b0ef90c161838304905f0b1c455882e8f530e6c4fe80e915260e0a2f9c3b706750bae307867d0b46182c3368459029a2a240928abd05d6256219dc4010f510226044800e86430f6426f82db12d60cec368402d8642060c2f984270059212e12c884a8a8f151c24e48df963e29a2406c2bd10190d561aa83969063003458b480d8a2624420e8c19103a11ed626689f681df091c1f789708093088404f809d01de01223b8c5870f6917c608d880c840308ec100435d801a244a14fcb190942244c1718b328437086c506425f8b2a0a7c3a6424383a6097c37541df9376201a0d8c05f01a20e020c3c2e103621bb2020c459054219ec1ac88870a3216fc2bd81110d6e1894341899f008216642f8850311be061c27f4129822212a422c84070812042401389c70bc604a423c41098952243428681088253044409481d303be0d740a9410d93ca0d6425f82a702de11ac2c386f50e261b4c391851908b22a4435c866f0cf616fc23a84790dd20434286850b0582090c2048771106204a2121c2a7150e090c3754a918af615f420b8269124e1bc2121c66f0c8611e41bb811b008e090a543c66f0c8616fc3b981e106ed273628c8746924b0d64539459f80a203dc2cf8378887b0d1421e490187c200ac1c0894f00b7016c00740a396ca1c8a033c9cd03d607f40518ad700ce0acc24442d588c62492157c2d5055e0be2388c2df0e070e5c21686d1873624041cb455d8aba1c4436883b30e051abe578848480c7018c20883808a631abc576853106720e5a440c4d50e1706c459a46cb8d961b4438583bf0e051e7624f8b190a610fd61cf839905b60fd2301c051077e049410481d31102180c3ce49d787de1de248bc2d90d4923de20385ae91e31c7426086e29127050c3c044fb8d3e1e4c350862509f501961f680191125002e17287f3001601920b5c11702d523964ff8783140522be2ca835b050a0dd20d5c57b035615fa44dc359084622ba290c4230a41219e26685a30c6e192447882f08aeb161c2ba483989d6196c15a878510720c0c22489668fd70f3c16d84df116e0d563f583548fef1fdc433413991fa04e221ec0f7078a10f2291c55703aa075c2cc89230a4616ea3cfc40106b21e7a408c55100a22042449c34f09ea0c021c6c5f5071921d65018423122d20fe1af842311351fee09288888f530d6443a8a428db713cc3d4461d87ca05c2304c05f0206029a20fc83f0ae10b4616883358e2a29c45b642d18e2a239437886db0c120b4426c833485a3123437183870dea1b4c10882690e2a1c9c2c787fb0f6e24f43c3861d094e1c145a583c5068a107c16846db8db609143cc8aca8db71b6c12689d7107f15cc279858e8db71bc437586f50e2a23dc36946098e461c5447283cf0da61bc437a82690dc6053412e86eb049e20fc57b85730c1e129c27884e50b461c1438e801115790cd638a88e5079e15cc19a84d90da61bc42b782450dea1bac36d83cf16ce182438a838101ee0ffc5438705078a224a543c77b116e01ac20b8a408db715bc36d897f87c225b647287148c131bc426c8609048a1bac2b786f50da62d9c38a88f784d223dc52146db8faa23942c187148c13011c12e86f10dc6081436986eb049e074c2c287b70ada1c4c1d083e507c201cc382870f0022027430485c902861ffc25082bd0db5239621987130da60ebc472494996d625fa040c0850102209c0074901872a03a459a431d84d2074c18e4323864615ea43ec41b10f906ce16d888512da0cbc0d948239222151e54884a088ab24044a480850a5d113639a82df02c2135c58c8725150e003c46785471045041e28c88a90e61032e22684550196041a47ec23d11f11ab62c383eb0d59239636986f50de21c3c40386b90c1a193447242d1802203dc2e6860d0c6a027c0ec82f312660b44036828511f9239647289f296db1b4c37a86f10e1a03dc1dd88938836224c5214b6b8e0a0a9c38e4593854e164a5b4c77507092d9e2c183d50ad91e66279879896cb2c242bd4a41900e09a452086b893fb0e6c1cb80e913f9291e5238a9296c70ffc1b34b6185ee1bb24d3c3cf134e1dba523c03101d21fcc37649fd8122002c15c404387060194021800b0ede2b3c1cd47cf80e60ebc4fe47718a16291a29bc11712250b160b0877c83170b04162873e82e316143e741098ee214dc084818b02e204a2538c71508021c32514c20d03a6130c5144937857a29c2409c59d0c5e0d5c49b838b0b8e000c16741cb82fe05f40e5814085fb0b5415882fc81931c343898401102502be031824707d203240574ab5956a0e6210cc2190ac525ee0e0814912f609f25afc1670c4215a40fd4b558a1e153240bc4d10939146e28d8816956708340e98690902f0544524472582c22aca282c505037a14da38dc651102d1c661538ac48e031c6c392871909861c0238dcb550e36) (ReplayFast.packedGroup 6 0x484345879d8c0207a221ac8c707460a5c21a8b1112dd1e1627587b2887b10f42f540e7808e039c053409f81ee089c04f4781879e22ec4a680428e130f3c3d486ec8d671fec33c4633897618cc4ac45778ab22cfa234c4230e25119e359853a860b160c51042ab87d61dda0ccc2ab141e0fc4275830508ce15dc38688390cb609344d681991305119e1708708860b10cc170870c85570b9c1ac83050866106c3c2893b05561c8c0e98914860b2c541ac8ae3141e13ac17382ab0e2a1bac2bb81d30dea0cdc103857d0f021ae435b86bf0286180430684670b7e18944c385a713de24d441e84690e461ce43ce8713033607d403a859111ee0c123c2cb150dd50b863c282e113ea163a3c1c24511f10b863c2865b0b1e092400d82e08eb301c4037873e8e071a140574593877e164a372c3e515611b161d589ba887b089c00884cd01ee0f141a285d10c7219940508933087a011c4224699847e2a4231ec489022e247a2e9c24b1521164e02885928b031ffc5014569919a1e0c19444198ba6280a1a0c3c5083221ec1a0454587c21f4a288c4d3104513f626984828947276c3304457854211e2225c51709f90fde3dd85b704c62682182c30507f60fdc059842511c5111e1e784d309d6010a1cac9cd10ee221a170c2b509d60f944b442b78ef60b6c18081f90a8a128a0b9c51d084a2482086c91f0912120c08b853f1145035e05283d504ba035c086844108221dbc376899d13220e0a086c3671322029412e89c507aa033415c40d7814a0adc08682b714f210bc1ea839b0f6e129c2b8825d014a28d411e81f909f2035c20882b907060a5c34c81728573213c5338ad881af02941ea89c5150a035a15bc3d50ae21edc05282b9056e28d411e849509f22a14170849b152a0e5410142b987aa264a15bc7b705ee0f542b887b704ba029402184e104b2093a086c3d514f20e6c2178a9306260ae41c140a587aa02943fe824714d604345188a9f00c2112c2208ab916c104360528569021a03bc1ea8b310de6021c2f4410d814a29ac2b4810d09c2111a086c0a514d60f543fe82470e4e025427c870d0e0a0f541c3810d0e39035e4868456814b15a405282b70a22138437a863d0de209a4375872707aa035c1cc806b107a183435c89e881af1c9c1ea84170b02035c35c463d87aa125444f842d0eb1035e33d860d0dea1c743918617057a0e6c06b806b0de20cdc41e45698b0e24ba288c2b7014a13e4223c69311e90ade05287bd16462c6c47a40a587aa2cc4223856d163615a4381871105c20d4c15b80a508822a3c1cc80850a222c0a052c3d50ae61c4438182e11186029402f8059085e00ac288c13314fd0ade22383d516622c6c2b48711056e0cc2052c3d50732029422942b78ece04cc15b8511090515a63de89ac888f0f54598801f0c7a161c2b48447010e134c4d64447888e0e6231ec4d307aa2cc4497890913590d2e31e834a8d030534340887e8d871b1436182150dc928d61ea899890d321a4359c6b30e8d289614b8b6291cf09b44734495885e28d20d4c495035212424f5c52b151127261e7823f0466010a4afc3cf0ae61fc411f8042929b0f3c45c454f8b12073c1a7854e90bb13740b084a28e170e6c1cb80850e15020616f82e1010120d61f68a24885710ac51d47ef87960b841cb47638fde14a44f54379854e130c1de85550ec620d40928127023e24b42d585af062e0c441bc82f500a2004a06fc20d03a6037a3cac79513fd1eee213826d0afd0dc642e8371129a27222bac2390ae90d561ec893d05b6161c1aa801b049227923bcc3e10ef11abe1f087ba82771214357813b026a257a133c26701da09f2575c2331597059c0fd49038346080a433c3e512051f1611380110b46219c48c8a36885310a43e2422f845e0dca1c9c06b07251dde27287768ddf0acc04689a68b5310642d486ee905f0eac4da882e883f08f420f4abd883610041ac84a9139a1ae4321804106e12a461f4857286d7047c1b589b2919b09b44664a8b8a3e2a26135857c82e7105c1ca81730af5035621080d5086d0dae2aa855906d5251e4a3847708ea047c12f40b5811202d4022497b87c60e044a78058921b0d4c195842d072d227e1eb8926905f1164417459f8e2a0d143934109841e25ea079c0250211013e02780f2863b081c18e43bb8776167a408c3c110211486230852085d7131c175451b877a227a05dc4a912190176254851a801f017400740b98172003a05ac0b5001d024605d800e80af015c0074035806a003a004c0090121185639386150dc52a1e39386e30dea185630a870494eb2c24534c3370af9227e1ac84070546227a186c359080e0c3444f4a0d80be104415a837e8147106c05149fd83a617fc3d549f7965a1c324ddc419068a25ac21d483f8e4e1c8c38286d30e260ecc41f438d95a21bc43868ad30da61c4c30880730752108c1c649ad866e2bda055c04700d602aa4b5c715164e1bd24afc411120115ae09a811888a7113c2b58452927724ec59d858e8ff3146438a870f0e261c1458e8a8b0ff10566098815890170d5c1d3880b13f1224e1ab83a70f8d1cee1588b4c83d7131439d40af80c2091c00f80af15d607aa118c06104611fee0e98459041212bc3fd488b8896222a411c00d05be208a39cc4df05b61f84250851311251a4e11f83dd124e)) (q (ReplayFast.packedGroup 6 0x3c0068009092a08cc0058441085a23e4461400b8f7208cc1e780a50ede1bb40fc80cf00160cac0878a8f00562a043b2410f82660462067c7ef093e033c29881330ec9002600780c9014a1ee4087876f001200c4072835308a62a3c3ba8b56821f1edc3dc8441085a10bc1b3803302ca15ac0ac824e801f032405287b70f7200741e7810f088210b421788c3129e2404019800f15b2016c17281af0572093c09b815f02f5043e3dc876f021e08f41198b430119043e37682bd0ede01ac39387b9040a1bd41e786f1066e043c3888ad7138a27a435c860d107a1bac3ba813a821f1c9c06487050e461c7c25988c9112215f2064c4eb01920f6454680c907b205c40f286f509d6220c102846b0e1a06cc0b78b13047a091437883370dd6074c17083590812101c15586190bfa27bc59680270bc204ac0878a7c85c313ac064888303ca06cc11e82450dd61c3458986d300a20f640b88359055618fc2fe837712322cb2155c3370f2629d42be87230a261f820f2c0c907b205c437a84eb11062d9c38a81e5141e08cc36986eb121e1c34155829714e2106c1dd42ab921e03241ec817109d62d9c0f28a0f12d6220c553871505f224e4395833d14e2106c29341e5819213ac5b383d902e21bc419b88c7162a1bac0e98a590dc61c5406483d902e21bd42758883040a232c0ccc7390e4503260f282ab03ca097437580c90e1a0664378871308d61c5438782e1113a1b4c538875285c31c3c38a86f10dd6074c38687130dea202453882e883cb03240cc86f10e2613ac0d98b130da601cc0f289830e2a29b4325879b04ae29c43c841e58da61c343788713066e09740f286ea81931b94064419981921b9432b82330dd608f406482e10dea283c36987130e1a066418287150e1e196a32bc0c905c21bd450786d30e261a3c32b870d0e2a1c3c12e88398dd6196e53889d285c308e44aa88250d1e06ca064c71309d60b8450786d3107208e44aa898302e2196c38f87150e1e0e84386857b12ce1ae435e88bf0cca032241cc2e109d620e432b83eb047a24bc2b6483985c2283c36987230e261c544b583af10720f9406489798cba1e4c47948398e1e1c5437a82e1141e1b4c38984eb0fe21bac546870d12ce274a170c7230de20b8452c8b1513ea25e437189ad0dd61bd4102814d060a074c43c871485c31bc438984eb0da601cc41c89830e2a1c3c0b883e50e1a29b44b387530c9a1bac35c8a61014505c6275898302e2208c17049838b0e278a41cc6f10e261b4c03986f512da0fac3bb871f0f5220e437584691481259e1ff896714e116b61f885ac92d32b8c4c7409f8022027a189c00906262c1a4a6c6e30dd62b5411081748bdf17bc39e474980961d2249dc2a50b5d18a6023837e800f155c0ea81d708f2001c31447a58446131409287a482ff05f40c8817e9267050c11c81fa91bf147439e443d838210f40bc431d83820c7221ac6430c9a10d229ac06b11bd0d9e1b38535118524be2c1890f033106b627286e5035a12140b38a0b10f506b612e813d827a24c208ac111022a06b229bc5bb0bc6054a03ec0ff00fa029a242c537090914861638520921f0f942758a8c8327243c0c9488b950a03940fe4635911628c229aca47134d061e00883c505e618d43458ac715c614d20afc18702b6057c4c4803301161dba484c3c5126618c43c980a292072a1c36948f9819a0ae615c899d12060b9247bc1f90231067e33d868d110e06340cf862691c70f842c1861a8d0f1a2c343867b10531e4c4144709811a07f22d8c2f70e110c964618367008e0c944d3419f833e16c2434c51910d1232e0a68878819f0e64067899c90f3290c43c89de918f15b42c182d086bb056c1ae48a783f20112451c02916aa06443b548a1857a205a43dc8150a5e29dc01947fb89ce254a0d1c71307961c5205ac0b5034510d633284348fbb14643ee892a8c171fec30542e185c206ca309c4bb0c25194e039826911c904a609488868c270b1c0a680730766085446589c30ca6155c30948778e4611a438f891d114e1ba241ac2c7074a20023d8c71d0e1a2d645b584788ecb2a3c4e2474b8c5e0b3a383c35908020ee44164105820a20d2271c52f0f610f6e27182db07b61c2a1aac4df16760d5224bc765092d0cbe3b2864885f3135416d87e105f20cbc36841f18ffe226403a8793112615fc0d581f113191be63a586f9077a1c1a222cad10889217e3758b470e090f361e682b50d2912f625e85031379019e11980670fe1213e2fc8712908b1cac37446db87820144416441387c21dda0d8ca310362104a1a8c2490b0a073c27986db10be060408b83508ea31da4287875086ff0a5c1bf4823849223e23d9cadd15b607f20cac19515511ea638686d30de21c4c03983a910e91e160a5852b04d628ca36bc41b0e2914165388ad10d72190c1b9870c896b161c50f41b384b206663d987850b1e10cc12e819907b21b5c00d84eb05ce2b8c0d986eb0dc61c9c38686f50da61c8c0e0835900a212d428287a90cf6208c57a8ab70812101c15e85af06020fdc19e88a08f531c9c37184b50dea070434586b90f522d42411c6430cf60ddc49b8af48f67066412e801b09d61c9c38687130da6285c1d486b90c8619343c887bf0bf229c414b82bd13f506ce27581b28f5314ec4d48a8b07ee0c444c545058a0a) (ReplayFast.packedGroup 6 0x1b8a05ac259021a1c9c064870500121c4c38683a501ce134c02786f5066e2cdc58d86e308d21b4c3e2864f0d7602d44b7410d81921c1400487130e1a0e9407384d3009e096412e89d7021a0cdc59b829f02ce18f41988297052204e43df410d809e039c4eb825d0b06032438280090e261c341d284d3071a235c14f81670c7a0cc414b82910f7e244431f85130f4d039e391804f00121c4c06480e707421ddc3938adf1399039e00484690e46039c35c88da81cf013c004871301921c14326867b15d2104c4ea404f84b204344b580090e260324382871507561c3c02785a9086e039c391404f87fe09740878259021a25ac004896d0da61c4c06487050e2a0eac02786f50dd60874096813b01ce2cdc14f86c50dc6059c31e872700220dec1598419035a01ac3b480b9008904ee00487130e2a0d7c064870507561c3c39186cd0c9a1ae4479412d80121c4c12c8715021a0d7c087896d01921c141d5804f0ada23f42c786e3025a1c8c25d8520825b253c47e829f035a0e040b3805b0ed1043e12c8009021a25b4369804f0e1e1c5437a871301921c341f987f110710436004871301921c1438a83ab04b2013c08786f1120a1a642c7870d025a097459b810d053e0a5c0b3833114e20a444328139922218fc28987930e8d04b60048ad10e1a1c4c06487050e2a0eac12c870f0dea1c8c5748805100629c4325864d04da09ac41a86250cc21cf41fc85d512fa1762087c259009e002438787150dea1c4c064870503da09a412e86eb021e1b8c52d8ad1100e111440286b9057a1c8c3068a390941043e12c86f5041e05bc02787150012032437581d3021e1c8c14f814310f1043e37581d304b21bd410788cb0e29039e330865d0c9a1e4c2fc80b5901a1d1a033c7130e0a1c541d587f90e4d013e004871301921c1438a83ab09ca134c39387f90e450026064800909ca2d9c38a804f0dc6019c12e86eb01ce1b4c11080b512aa22ec3788511079e074c3b3870d02361e7a05ac00909ca2d9c37a80e70da609743758715083602d43868a71124902d6004806701ce139440a804f079e231c368887b05be023c0d688cf04061da402d80b481cf0024033825d0dd60324027801f09ca2d9c38a870507ba1a4c2a987d511761bc4102810d0dea074c14b841b148621e452086b9028601ac3008a830a5e14fc49885f302361c340f380e70edd019e02786e30012139406487050e4612ec03383dd14d6154c52a86eb047e1bd43af86f080cf1c8c00484e516ce1c54369806712aa16143bf86f10f6e1bac3868a7103a60d64230899480cf1b4c00484e516ce1bd44b5800b001213945b3871501921c141e2804f0dc61c8c25d806712be269c035809f0b9e172433e882880cf00242728b670e2a106c02786e3044e03243828011078a1c34538835910de29cc33086eb00ce08cc2f8404f801213945b3871501921c14595856f0da61bd41e2800b047a1ee43868a7108360d644378a730cc21bac321822e80172d9c46383cf0669002606487050e4e002400580cf09a6013c59186d3089a1c54386800f066a19841308643155e1baa067c7150e1a1c8c538841b1235013e00584d3009e0f742a987870496163a027c72701921c1437184cd00121c340058715076e167c3698011009e1a3431b869705ea0af414b891109fa144c428404f8e4e002400580c90e0a00d6331800f8e2a1c34538887c80170024386872701921c1405283d50da60efc00584d30e2225c43de8767040a1bd408d800f0dc6133400881c10f8a28dc2e7860f0c3e1aec2f58639009e1fc441886f1066e151c01a81d904ce1f2415e8a8b0e7a0bc414c8594809f1b4c064870507aa134c3de87110ece046c00786e3002225c4102870d077e1bac198824f00a2045c196400f92e2081447e87830de20cdc4fb89fd0dd5002e06480a50da600741ea8723001623f441181390de20cdc53a86f50eda1baa005c0090e1a0d6406487050e4e1c8c259871f014a1b4c1df83d508d61b8c008800b03ba1f4c37a8227009e033c53a800f04660af453289b10236050c24b8614819f1b8c39386f503821c1425986b90d76179c33d868d1206051c5a8853b031e0c440968026801f0f5438f857b082e0e5a005c0c9014a1b4c38286e300221c7c004870d077e1bac1108051001e01ac04e85c90f26002c15e88d914f1002e004870d0192029436986eb00a21b8c1108705077e0044007806b013a002c2e7400f87aa1c7c1cc839b082e0af4579800b81921c143938723096619f457a40098e4e032438283cf0012208c37184cd0016277435789a3014a1bac22384d30de21b0c4d38723029a01ac529860f0cfa2b32005c72701921c141e7800910461b8c26687150016003a031c4cd121228943ee400f88362cbc4998a9880170f3c004897305021e1a004c3cf0e4e032438286f500121c542c7856d0f0e129c27687230e3e1b8c34387b48013002426984ed0de6002426980c9014a002c00786ef088d003e1e78063046600ac38482b30915002e12e800b079e125400480c9014a111c23f890d001e230c445844f085a2b82007c00901920294223847f079e002c2b886f50da613b437182270e0a004426984a708821bb415e86e30e461bd4393811915ea050c197400b8012134c06489c908fe23dc4d34009819202941e787b90f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c382809d00e202c405640b580122d62058c011075e19cc33a85d10c7219942f68607103e0cfc187897d02f21ac43a681b50e7902b602786d30e2601743bc871500c61bc426c878d12d6002412e816f0daa1c7456a86eb0e1e1c1404e8071075e11e414b8897015a207c023804d070a20741ff87de815b273c2e5409d80220ebc20c406380ba13640f680670efe018c375406780ba1de426c804f118e0f3c4b6406380121c7409281d3009e1b4c10a805d09b2161445d861d0f6e0e843828713002201cc3e88605028a01345ac80630cea156c23c8897108e24ea031c6d303a6085444640618e461c7c22c868080bb002402e806100c61384489832101ad018e03083cf00ba013c004801b00c6027406b806705a102763f588b7110a137c22140678dea1c9c00488f10dc60f3c02786d30e3a1c1406b87150b1e10f430d8ad480c7018402e806304721ee4033849b03f5019e004804f00ba01840318261079e1e24369801b00ce1c1406b8715078a167c39388f10e3a0e5c1cd80e916be023421886e300222b943518143052e16e44a640638012018402e804f0036019c06b87150e0a167c39388f10dc60f3c3698063048202741cb839b01d20c4a031c6f10dd6074c004871d15aa1b8c02786d3042a1c1403080d70e2a0f142cf872711e20f3c031806b0736027615e818680cf12d43f540638e4e002447886e300c20f3c02786d30e0a035c008859f0e2a181420d804711860e0c1ff8297094624aa030c05d0e4e013c36980090e3a1c4c030843300c61b8c478806704ea12d44d185450e0a1bc43758ad50d8600441d9807303a618143e8804d02920d7c4728419058609c44b080fa80cf1c9c004806311e21b8c389805d009e1b4c37a822700ce02bc5758233027e1a3c0238705136200441d981430c9217ac2e88a010139019e031800911e9018e03083e10e26017402786d309c226143aa86af0dd61bc419b88bd0c1a1ae44ff40618e26017402786d300121c5403186e309c2019c1248061003a0d7405686f100e6095c37581cb03a6082c0a181f70c2217d43e740ad95560502033c04f0b1e28ac4b640638e1e0174393804f00121c740b780630b1e219c23940638e262b8c02786d30e2a0ebc03186f100e621d2031c72700121c74260804f0da61c5402e82390d1e1c142cf83af0e8e0d7c23382c30d7a06f40db86650681017600480630e0a0f9405680670dc61c74393872309521c7c05889a30a8a1bc402e86ea8163002405680670dc61c7439387230952116438f871501461ae433d887f110e24cc378406380ce1b8c3918727009e1b4c00482e7107e035c38a859f0dae018a056c067009e002405682e7107e13e41e780d7147d02b603386e300121c7439186f50f0a1c9c0e084a908b21c7c02786d3016a1b7c0a380ad0e2611a44e6846710d2292c0ce86bf06221d6443a83af068e18ec2db8591016203b407140b58e461e1439381c109521c7c33e867b0d761a2c05189a90f76234429d85b70a16262a056c0090e0a0f9403386e30dea1c9c38e871f057a0e5c20b857b0d761a3456388d080cf002438e87270e4612a422c871f00ce1bd405a82e707ca08ac42f86f1066e29d40e980ad0d721c4c306867b107a1e8c3f440b580ce013c004883f079e035c20f82d080cf05bc004871d0e4e1c8c254871f009e1b4c13a824900c21c1441f80d70e2a167c36b80a30fba1ae435d84050806067a030c3e51395017622c86b310fd013e1f4804f02de296452d8b450f421c1425384f300ce1bc403087150b1e09d40d886eb03a6002438e872308b21c7c39380a30d721aec337867b0b7e1a3405d805d029e0d9431385fb0385019e02787a10e46296c2798a5900c207240334061809e1e8452d84f3094e296400480a510ed013e004871d00c22b5437580b504b21bd4027890b047e1a641b481770e46129c37180090e3a1c4c234835f01ce1c1427c8583105e1c52073c0090e3a0b9c2788727139a048c35c4061809e08fc0048061046204fc08b89b0816b0964027890b047e1a641f484df09b2007c2c78635015f00244b4404f8dc6002438e86f1016a1c8c0a6804f1336241c38a85850e4e221c33e86bb0145013e05a804f0012032405784f11489032637a86e30de21c8c0a680090e3a1bac4d68a5709e20bac38240b58de21c0c37581d30dc60824004871d15aa273c05a804f09b2266c38a86b708362b8c2bd40b58de21c0c37586e3009e136439380090e3a2b5418e86f4809f1bc437183e900121c742e98a91066e081412386eb15aa074c0278713016a1c8c1908705098e1eac5ac8888816b074c05a404f8de22a4412386eb03a600242e98337009d02d63058756809f2d6405640098192002412c86f5009e039c26980b508261c9c08680ef1636297c375829f0de20cdc37181430ca90436073804f016a0964209872709a61bd4004871301921c1436983b3021a1b8c3e286bb021f2b8c3a3410d80121c4c06487050da60ecc073804f016a0f844b88259047a1bc419b807311c902d605a825901921c1400487130e1a0e9407384d3009e1bd423489ff0d721834326896f057a128448881430a26043437887a912ea03bc375410d81921c1400487130e1a0e942348259021a02d44ff86b90c9a25bc15e86bb0e4e039c269804f0dea2c6c39a86d30f8a) (ReplayFast.packedGroup 6 0xf7400383a100121c345b5800715a21bc412e86eb03a6001c386800916b229c45854025804a00d402489e70dc501263788009000e1c1438e84c70dee074c092804316b216d43d8400f801e1c32021c00706b21c32007c71514e21fdc0074035804a1bc400480070e1a2dac382871d0e4600d41db83a50e2a1c4c02186e311821bac3fe85830149010e38280070e1a00d41d28713076e1c54012880f014900d601286f10e0a013437180430dd61e6439380350091010e003870d06b2002438e872308b22dac38281d30086194458685bd0cf229c4203866b101e2ca43938127023e185c1608748809b001c3868009004a1bc45b5816f1586001c004870d16d6091c3fe857309f216142c186f506761c52024c0070e1a0d64004871d0e46116437a86f10e4e1c7c53a86b90d6e1aec35f866f0c8619ec2df81db0d1a169c0948948804f001c38686f50e0a1b4c1df8652804b1bdc0048705000e1c3437886d303a601440ee80250dea084419b83bf16d60e341ac83750f361eaa012c705004a1c9c01a80268087001c38680090e3a1c8c22c8359132d00d6124800713ca15c42c380ce804f1c14004871d004a1c9c25f80070e1a0efc5b586e30022180c37587d30b3e0bd431b8034804b001c38680090e3a286c45c86e30c061baa003c007004a017402783e50c3a13c44634007804a017402780090e0a009c1e78043118e13cc0048705004e013c1e7802500ba001c02188c704ba0322021c3cf0b0a1e042d8856c804f009437880090e3a001c3918459009e1b4c38980270dc615dc3094027804a0174027856f09e625fc463402580121c74003872308b20174299804f0da6009438a858311c6288451686eb15aa1c1436e86e30022009c389891d076618cc14d82a508d20d7c458864107fa18c40ea81d70a520bcc2ca834a804f017401287150b0628b437180090e3a001c51088e315aa0f84027856d0e46010c14b895905ee19ac1cb8793082e236a012c05d000e1c8c02786d300121c74219802507420f14397841f0e0a1b8c00d84f1083612bc3f88ad50e56236c35c866f0cf61cb449b87e8804b00943898049000e1c8c004871d079e10cc02e872f083e1b8c257804f003625ac278841b004e211447087da804f10cc02e872f083e013c4b586790cfe19b433288ed004d012620d804f0da601740128713079e1cbc37a8433083e1b8c113896b000e1c8c46d86b90d7a173433288dd06490096004871d000e1c8c22c805d009e1b4c1c3841d004a0f94382891d095a22d402686f50ade08e4371801111621724318884903fa01ac1c8864f0cfa1f9c0a1804913621baa026c0070e46002438e802507ca1c14256841d08b222d41c3891d009e1b4c02686e300ce050c0314067847a07ea031c0070e46002438e802507ca1c14256841d1531013607b84ad083a089c00888b10cba17942e48631061e027c050884900de01c44be8923023a05d2012c43300121c74003872300ba14cc02786d30e5e1bd44b5841f0dc612bc3c2802512f2013c369805d0e5e1bd4219841f0dc6089c003872300121c74257896b083a0e1c21b843b07fe0cf40138705123a004445885c90c6202843148962804f013c00d86e3000e1c8c02e80090e3a13c44e087f1052e2b544ac4025883a19ac33987931162199446682c70049001e02e804f0da6002438e84d90ef21c5401386e30036001c263870507ca18743478867118e1bd44b5820504660adc3758ad50e261c3c1d78063008e0e0402683ff12ae19ca026c04f004e006c004871d0dc6001c263870500ba13641f2861d118e219c36987790e2a1bd44b5868f040a0adc11986eb15aa1c3c031804707060a5c0268713075e02d41c083ff08f610dc32e86690f26169c466857b149a141c13185ae80c714cc2638713075e1c14031830f0cc21974300864d0f26079c2bd85590a260e2c15e86a480c71c4c1d78063013601c43c781ab013a10ec3ce866080c717242e687930cc223340d58024804f01742b78b3700cd001e02e87790e2a136402786d300121c740b7801b00c61bc43c6825d12d61bac36a8ad5000e0f3c3db87b9016a0adc38283c5004e11e414b8383008e1f5c40f4027809e1b4c02e87790e2a018c3788007079e13643dc816f00361edc15b8705078a004412e80090e3a1e3437a86730cea17442f6809f129a01ac0a18202800f018c378805d009e1b4c3bc871509b21e3437a896b0a661c4c38783af004e0b9c003866b0ce61e4c33281ab11ce009621d830f0139001e004871d009e1b4c02e87790e2a05bc00d84d900c61bc43c686f512d6097437586d515aa1c3c38983af004e0f941b4800714a21e4c17385330af6239c056802500462072056c8e70356027421d88ef0cc1027612d809c800f0b9c1d785330aae15642b480ad08f211dc14b83151382001c19e888f081502b633586730f261f1c33281ab08760c3c04ec5b71295009e02786d300ba1de438a8713075e1c3c03186f104ba1bac26c878d02de1b544b58705013a01bc05a80ad0ab20754013866b0f261ffc3e381ab057e1d62013c04f0da6004402e80630de2097437580090e3a1de426c878d02de2b5436a896b140e11e42cc82a5112e009c02687d8815b018c378805d04ba1bac004871d009e1b4c3bc871509b21e3437a80b50e2625ac0b786d515aa)) (q (ReplayFast.packedGroup 6 0xf7c1a78027060604dc00d402787be2a3c4a8400f8d52199434f879301a9002e09b895280131eec4d485b6800f00dc44a4005801e001418280430dae003c02086d307e2009c38a86f5000a001c005848d09e21c34004871314e20122004c0410da6009c37a800b04ba1bac00486930069012617383a3009e01243a381ab0856201c19388128083009c38a86f5000e0974375870d14e2106c4924027800a001c005825d0dd6003c38680090e3a22742c286d3127a014438983050e2a1c3c01386e315aa088443186f1047207f43c5806b0c9629b2013c56f0009002e0078005060a001c3868359001e0014278871514e2106c0058713167a0104375877f009e009c53687e300d617a419b4041800e1c340058b3d0e261c5420d8a7106b2002438e872308b2003c00281dd00821b8c56a84af0ce20a84026889d0dea077c02786f114da08fc500404d8e2a1c34369883700a2265431f88010cee1ffc16583290a4501060b780070e1a002c59e87130e2a106c538835900121c743918459001e001429982e7009e29b403587c30de2077c4358aa28017001c38a841b14e21c341ac8005001e0f64005804114361bd45398a590da5010637180070e2a106c38683590e462454004871d0016049439184af000e1c5420d8a710e1a0d64020863f0c8a1e4c33b86230eb629742bf83f912b2036415085228017003c1ec800509e21bac3f888b914d6002a020c00f000a13c4003883703a616b43784005801e001c38680090e3a1c9c002804d0e2a018439180a30dae01742548a710d721b8c12e8ad50cde01044ac406186aa163c49e405d801e00141ec87cb0dd6017437881d3009a1c54003870d00121c7439180a308b21ae41ac85be80bb003c00283d916410136007800507b20134590800f000a0f6402687cb0dd61ab437a80070e1a0d64004871d0de20cdc0e982070332116447f8a74809b001c386800506b21c9c004871d0dc6097447886eb009a1bc410481d300ba1c8c38f84590f5d0176378800f127a1ce42c38336809b0014007832103da001c007825d0dd6002438e8ad50e4e23c4371870d000a0d6421983d905ce1c8c38f804d0cda26cc39680bb08fa0a843a4821b13321bd2026c4590cf21a2435b8763029615ec2be842704e616dc46881c10c7605b2013c6bd0cca1ae400780070e1a012421b83f1117e1b4a002c713000e2b44393800f0e1a002438e8469000a009c27b86ad04921c545388b3d157a1c8c02686f1009e21ac3698ae307e201242bd404f8c9619343cd86b906460dca026c0070e1a14d40ff4027800a1c4c39380070e1a002438e86e304ba23c437580270da60ea40288221009a013c378823903fa01ac5278a02809f088403981d300c10136003800f04ba1bac38680270da6014400284df15c61c4c003870d075211a4007857b10ea141403983eb0aea1bc2024c6b9086a1af2013c027000a1c9c00487130e3a01241ca872280932cec0074027800a092c003825d15a200240a181fb0f8100163898727001e001c38680090e3a1bd408786b90d6e0014337867b07420ea436980270e460e5430b8143057a0124371825d15aa1bac4ac836d0435012627b87cb003209340be817f161e0aea013c4690dea1c4c08780070e1a00141d486d307422b4400780090d0a1bac0138755006b1bc45ac81de804f003c34280ae800b1c9c00486b90d6e1934341884f000a147418f8b4e800b002438e80070e1a1c4c35c864300922b4423480350c9a213c35e86650d761a3433786f50e4e003c17380270e9a14340df804d000a0b3c315863b15c6234429c86e3068e10cc20084370b1e23544b540058c9a213c321866f0e26001c568800f0e1a002438e8003000a0a8422e804f115d009e004871d000e1c3438986b90c8601245688469006a193442786bb0d1a19bc393800f05ce18b4013850d009a0b3c150845d06ea013e4328475168229c447886eb07d61f2a026c727161203cc1ca40498552101c43240358d6e189435c864308120dcc05e83f8804f1c4c35c864d140601ac35f85a70d761bd40038ad10e4e1c34004871d0b5e00d436980270de20cdc03a807713b206e42df81ef04f100d62d786430ad201bc0dc873d13b2147c13585bf022a271c1ba8099012e09f2013c23f03f900963dd81ab0e79003e003870d06b20024012800f04ba1b9a007c0070e1a00245ac871d0e0a009437184c7004e1c8c395889b0e2607240074027804a001c3868359001e002412e86e7004e1a4c38940278e0a001c38683a5001e08fc004871d004a1b8c263801f16b20d645b586eb15aa27443d88a710cd619cc1f787ff0c8e280c0558374804b003c59b800f047a00245ac8705000e1c3438e87230e5612b444d871302ee1c14004871d0e4612b4395825d0dd6003c11e8b59000e1c341ac8b6b0da600741df80510b260dd4563863f0c8a13cc33b875b14922814594400f804a00d4004871d0e0a001c38686f1001e1b8c36986030ded003e382800700121c74024801d004e0cd41a8800f0e4d009e0138049004a0e8400480070e1a2dac1ea86d30de21c4c03984e1000e280c325879b0f7e1dc419b88e4804f012401283a10de20024003870d0e0a1c743918459095a0d6402683d50e2624742348027115a15bc584404d800e0cd4067856f0e4d0126012803587de) (ReplayFast.packedGroup 6 0x62c350814080cb01043758067017e1c8c22c84ab01f6158435086a70d3e19b41b5867d0f2601941ac865080cb11643b181d300ca1bc411b87bb0de902fe03386eb017e03ee0778171020a1dd42a740bf80821c8c22c84ab0e262b4408e80670dd6284435086a70d3e19b41b586510cfa1e4c3ff8a4b085601960e980fb02de02fc03240fb88b21b8c56a84570a45019e37580410da60f04112872314221a8425581ac80830294386804100ce0ef408e84550e09019e02086eb0202019c38e8b5902b203ec1ed86f114521c12033c6eb00821c4c5ac8ad100ce04060778175020205c2033c06715661bc4039c23b11a5019e38e81170dc62b542b2806703d61a8428481d50cda1e6c2ff837106de11e2020c0a50e1a1c74375804102ea1bc45ac86d303a60d640d2404180e6010406b86eb0e1a010438e86d30e0a089402881070d421e6c0a54073814a01cc375870d02ea1bc438e8b590da62b440e981a480e7042c03980a481a302240fe40738dd61c3406880ef0ac61a8438e86ab0b4e1a7c3ff87930bfe1e6c3898b590da62b4437a87bf1126194402889b314260aa4039816904d62782085c10b014904062c481cf046a0404086410b8dd61c34412810b104a03440acc71d022e056437141af880221f20d2c3c100a211c207bc40d01ed04060808282822b0d5c3c988e903e10286350866d0a06225c050410b845a0452016c51710b6112c4f4886109fe042c0d2802c835b1e6c0cc80f68137116425585630d3e1e4c353867d0d4219b43b1836b013616ec14e8097024e115a04dc4590956158c34f87930d4229741b5871b06b61cf2003c40108361eb404d87bb0baa001c32f86a1086e09dc2b1400786b21e6c00341a98a2622820cfc6a90ba21a842ff879b077201440ad801681ef19b40cf88970f36116c1b5892d0ca2075c4e3837503c22b02003c62506e6001c4cf40f18d3e1e4c0d583f70c7615ec29286a90cca1a84336843b061e0d2426180f0807b239c328809d007a10ec07b85c680f32514348803d00f1067e421819e83132c04206402d831200b2050c69f0f261a9c34686a10d0602820acc12506b2116c2b281eb0d4207540eb866d0f36225c23c8199138d010e1148042825b04b40ac419f912e16ba0ccc35908122afa0cbca1502c2144c2978203040201ac0688874820f0ef42b3400386b20e9c4fc8423020e1a8434f880b0c4a1e4c44988cd0afe2a2c0014153862a0c5c43241118222054a038c7330d4217fc03840038b3a000c3a541958f2a27e20c6c2db13da26243a040a186d602820b4c5af084605a2039c2a1074e075c04b89c70b7601cc4f0418b8cda1e6c3288af90ee501c63338070830f1d840c1c299012d028643089e90a2e0c6c07080a0812f075404b40bf857a0132046c77b116e0b6c4a1808f10ae20ec218808d00360bea001c003051202fa078c1ab0af605a444b85250b5e03c420284368143028427f417f8ab20fea0b2c165061200c419988b282fb106c490400b879a1da4005802a82a3166c32c414f829e0544231859882a3053c249849102a2062a0bcc3d702f105ee28f88de82f3262455a4077868a01dc31340818e1602041cc405f8056017c3b24177896214642cb873082eb0964073417183ba088c08a4163814a1c8c39380ef0f99057639a84d705c6120a09ac89f004e0f2c4e28495129e0e5c54282e5069a113a08cc42d131210bc01383cb138a0df44a787f302ba2b640b18119026a23e20b6c52f142a29dc019834d03a21532014c029082905a60d583f682cb0b7c14a415f8892152a0aec81b159e24a2050c1a5014104fe159848281c7105c071412f944e05a406781fa80fb1c4c052880b0e1900d612c80ee804f009c09f87691575009e01a80270a1e1fea027c06505b200641a782af039a013c0cb812f0a9a016403e852e82b7130c38c41599312227a0a6c1d505fd052e1ac8b38828f048c0a34075899201d20a4c42d0fdd01be106806e801b0034242414796b22b220a2c4e90e2d050654d80a4827f0f9c506413b89aa1cea09cc52d122d04de26a82fc82630f8c304412d89ea057207dc23b01f504ae57f80a482530eb4052412396a6029208ecb050149045e55280a481771ad405d4115909602ea086c52f142903ee04381fe81e712dc53140ef8dd6029410f86f481db0ce45378202813312c42494005800a0262024c0050091039e00286c881c700141fa40dd800a1c0206cc0050ab9035e00286ca81ab00143a240d1800a2ab2067c00504a90326002858a8177001437040b5800a094a058c00504a102be002858c815b001439040ab95aa078a052c0050e51028e00287290e260eb4387838b10da2132050c5ef0305027e0688264813726a4012407b843e23aa01fc03f00f502660b784b904aa26d434d409783ae166203bc18d038501d61de821f0ac21aac2d386a10bfe008449a80530b8215640ea81d7158a20b415382990186164413f85df038204aa039c0dd01c22262005c4ef001501c64f8853680df074c137406794321314092885880c7135415a84890fda06545b4406189aa0b6c047808d05620a4c14a405d8262135c53d404f803205ec5ae815b0066016403e404d88b21f9c0d4853680931ca437882190da501061e98040808712e42b0404185b6136c3108711011a0e6a01ac4e7056a))) (q (q (ReplayFast.packedGroup 6 0x1b62005c75112f613a44624007814a1c5412c800708361bac37a870d127e0ee438384010d421a7c354800f00a6012c31287930cca267c4a080b30baa0092003c021000e018c12c80af09a2106c37a87050786158c34f8793148615ec37885130e4a29dc0c98816800f029438a800b04b21c341dc85630d3e1e4c39180070de900b619b80d48017029401c87150016096401080370ac2158c01d84a7078e0ad401686c10d8e010c367403b8ac2158c1e180bb09721bfa005c00b00730eb42b1869f0f261c8c38788da8017008400587150e461c1407980378d3e1e4c01c402d87a21a545924021814a0006000871c80271d740a7857903e5000600b8723002e0004056802d0ac21aac2d3869f0f261a9c33e86eb0e2a004c22c87630082008437a88e70b76178c5848727124215f404c84170e1e0cdc13480711252044442986d2804300b40008017015a158434f87930d4e19f402084590ec61a3435086eb0e2a09d45848727124215f437484210b6e16742fb862f04e6074c10b865100ee0a2a000c0170e46096401680130dd612ac2b0869f0f261a9c33e804108b21d8c3ff86a10bfe14cc38a86f511ce1cf401080010e2600dc1b08363029a1652010c4ab0ac21a7c3c986a70cfa010422c876311ce16dc2fb85bb0d56169c35085ff0cda008407a81a1024a25640f18097050a2152000c4ab0ac21a7c3c986a70cfa010422c876311ce1cf42e186ab0b4e1a842ff83690002049c4758a13038a075c4c08a4c800312ac2b0869f0f261a9c33e804108b21d8c473873d0b861a842ff866d06d21d3416683890076000402a8a2280771b4c1c384ab0ac21a7c3c986a70cfa010422c87630e7a170c2dd87430d521a841b480470ab200ec3d2804d04d215f401f8afc809b1bc44b2804c808f1d34336865103a6075c04b86f1128e097c40d830b057a0a3a01cc8ab0e4500de22c86511366075c38983ad014610ac4df402d802e1c8c25584330026158434f87930d4e19f4395884512420af420b87470e26068c1cb4017802e14cc01b80dd0ac21c1438e869f0f261a84341866d0a66051c28b84bd05da00b201bc013002e1c74399869f0f26218450b84171065008e19b8ad2802f1c7401186eb00261c9c01c82590dea00dc2b0856309861c1402383a109ba005c3898423076a1b4c0398019009e1bc4520806b026200aa01bc6f50e4e1a8434f86a90f261d0c2e880670e2600dc261870508aa005c45b896b02561c5420b80f0806f137401b8715148605f4378851302c212744528afa806f1eec2ff866d09ba0f2c0a4801700ca1c1420b842501020e64369806b0792210401b806f0e7a26ac4a3406f833601bc019808f0de100de2ff866d006d019e3ff879306be108c3a389ff0a260cdc0b0885d04060af41c9403980461c9c375801304b2019c057871500f6130c38280390ac6011e0948455025500e603380af0e2a01ec261870508361a7c3c985090f5a15ec01c83370a26011c046871280f7106c37a85010e4e13742b0817d0d3e1aa428987930cca152428487ad067a00e419b869d11a608ec36940678dea1c9c03384c308da1c1400b871306be108c0ef86f100e61b4c28483b50ac600e427d406788661bd439384dd0ac21a9c34f86a90c6e1e4c2e885090072011c38981a3002e1c140328417072e02041cc82bd0da601ac1e4884100ce0c5418882ee80cb158434f87931242201c2898a150de100e618b8038802f13741ef834f055e0c1c00b818c808f0d7c21184fa80731aac2d3869f0f261bd40b78067018609ec0d0826b07ee17da011c0230e3900de0c2812714262a3c4db804706fe11ea011c0230dd6045c56a89b90ac1008e12c86eb00260da408b86e315aa1bd42b086a10d3e1aa433685ff0c4a1e4c33287bb00461424033803901ea031420d8439086e06ac1e1809c8047008c18a8317061611e4517855508be117406d83fb0bae00dc2cc40398ac21a7c3c987bb0d56169c35086250bfe19b4032806708de21c40f18479007202f4060855903aa05fc13d83f9050e09ac212873e80cf1eec2d7826315120fda032c0c502a2103a00bc77b011614ba009c0a50e1a1c74375801304b203bc091872701421582009c0a50e1a1c74009801702ea03bc375822502e21b4c03282250da608dc033406582c2080408640138e3a004c00b86fb0dd609642b186a70c6e1a842ff879b0cda1c145b587150dea130c0c4836b06f2056c47d818b0aae117403d8748807b1bc40e980f6802f00d4386871d0026005c1dc8714802f004c12c86eb002e158c34f87930d4217fc3cd87230e2a1bd44f588e70312026a00bc48d002609642b186a90ba21a842ff879b0dd60b9c38a86f5007a02ac05f816f07b6005c369403d8e2a158c35486650d421e6c34f82e70a66155c2ac81d311f61bc401e894300ca1b4c262819e807b1c543ff87930e1e1c4c53681ab112600f207bc7610da502fe38a85630d3e1ffc3c986a10e1e2b443898a6d00fa06ac4d98651022a224c215828d0eb2204a055c5630d4217fc05540658ab2158c350879b01ee1c52009c0130149010629581a680271c3438e80410dd6019437e84330a661c145b5872308b20ef42af88190d421a9c092811f0cda1e6c0c586370ab20de449680230b5618ec18c87610025019e37e86f915a21c145b5872308b2) (ReplayFast.packedGroup 6 0x2c37882590dea09a40e98007001e1c34002872701de00042b086a10d4e1a7c35585ff0c6e1e4c3a185a7126a27bc06f857d14ae144c0bd814312b61d34252870505460d0c15e83bd05dd002e0028727000e002c26584c90dc60b14382400b84b203bc00285610d421e6c007870d0d3e1e4c37a87bb0e4e2a2c0b985b70b5607b40038001089a1b8c0e086a70b4612342dd85e302ae004c0cc85db0d56169c354866504fe002c38281af1349004e1de83c10029003e003800f0de2096407780050e4e000403187050992158434f87930dea09a44f4400f84b203bc00287270002001c03187050992158434f87930d4e1a340078713000a043a007c387000e018c38280050e4e096437a80c9089a1b8c571886103821ed429d84170e2a068c19e8929092a032a003c0a504b2003c0738006801f003c0028259002603bc37586f50e461c9c38f870d09622a743cb81630d4e0384135867d002e04745688713100606742dd80970e9d005e12c80050e4e1bd43758a9d0d4e19f420b84b1002e1b4c04383d7040611941ce401784b21bd437580050e4e2a74353867d0d4217fc3cd80ef0f2e09ac25883c100a2066400c8017037e05dc0c781e880330f0418689bd062a1fd200bc9af0a29004e007800504b203bc39187270e3e1cdc25881630d4e105c33e846907960e5c15e8af4801f003c052400784b2001419b8006801f096407780050e2a1c8c393871f096205f2006c74105b610bc44040098256012434f87430f261a842ff86d302ea005c37586f103a6018c004870d12ee1b8a005c95b0016144c20b892080170b6c26a862100c20e7a004c0630efa256c0a1851303ee15ec03580e2800f1c8c3cb8726800b00d40528259000a002c00487130e1a0cdc0ca4005801600240028007004209640068713032e033c00d800f09a22b2c1a784e3026e0342006c259000a002c0048021000e01cc006800f814a008437c8b5b0d3e1e4c3ff87130e8e06a42fc400d89a20d3c09c83ed0276138c04188cf04061ecc04888a700ae2bba005c00900420014003806304b2003400580b10026018c00f800e8017003412c8021000a018c0048007028a10440058013814a0364109869f0e86008a007c01301fe003a009c4d10a5e0f8c04981030ed21dac0158b570322228c0af897a801b09640108009000a1344003800d002600640678acb03fa247c1598088803300c403184d1028a1f940b0815d082203f410180e90a81004e12c8021000a001c004800d025e134403180d90a5e00cc24f8725102e0d340b382dd114600ac05c805b008a01ac0528b5b0d3e1604389400d89a2018c1f18751027e24c4006807f02da016407f80a8801f00bc03184d1003e003c0b5829e801f0f8c268876b001e03a40984009814a0084003800504b200240098019003a033c21784d1104228743a080d7005e158c34f87930e8629a4289849f028600943b486f50de2090c4ef402589a205ac243401d814a0084003800504b20024009801909a210bc3a0801d089a02d402e80d70ac61a842ff80270ed200a42a18025030212040b24029816e127404580cd0089009e2268931023627da012c08b0122011403480c701d5006601784d1102a05e2009c02109a220542978033104e256c24e8a270661002626883cb0e220024217839901ca022c007813315521d92007c4d1126200e4228400989a20f2c38888150066209c00487690a1e016c3b24009944e04f2002c0a5000a00dc0028259000e0084375802715a21c8c37a8713023a1c342118195100601f401d826b04da0b2424785bb012e1a42002c6eb0e46004c007800501a6096400380210dea1c14386835902aa1a8434f86ab0bfe1e4c2d389a913d600242dd85db00321b4c1eb8047092a00b200cc811030620aa009c6eb0e46001c00283cb092a09640168007000a0f2c24a800f01a6096401080430dea1c1419b86d3096e15441e486a10d4e1a7c2d0867d0f261d0c21289eb002616ea007c0070042009c1a7800504b21bac0078019004a00b2007c70d07a6003c24a803c804b033c50e401987a6009c1a7842f01fe113c014809e801f0f4c21780ff010a006422780291542029a002c6eb0e46010401f8259000e10cc010800f15ce1bd438286e3005a1a84353869f0d561e6c2d1867d0f26169c4f587bb0012176c002870d077a146c0cc85af0376048413f84cf01f10016002805f0ea2206c4948087004a03b44c4843f0882071a020c723007e096400380210dea1c1425b85610d421a9c34f86ab0bfe19f43c987430b4e26a44f587bb001216ec2ed80470da6004c020870d06b2061c40840138dea1eec4d483370de220f42bf81d300da0b5400940478dea10cc04a8a9700860cdc378870d04f6074c49a80f8808301040124043801601062088144807f1bac00383d30042139c1a78259007e1c8c02080cf00360c0416b82d3006600b44ae8708808305bc01382e708d61bd438686d310e60d641e0805108c21a84353869f0db616f43cd867d0f26101c0ea81d703a60dd44f589a90f760ab429b8285093100fe3918021000e096401f83d30dc600b425c80870406249c0a18417153100fe013812d0e461c3419b86f106b228240e9846111fd00ee45489f8807310443b540378e461c4c38284b70762169451e4025823204d2007c4b9096e)) (q (ReplayFast.packedGroup 3 0x27e435585a70d3e1d0c3c986a10bfe1c9c37a80030de2074c55981f5126a10a413489f31012295c084800783ea001c24684291516295c08985ba8017002c003400383da003c386825901de0014004871313f21a7c3ff87930d4e168c34686a10f36047456887270dea0004003848d119a10a454585bb0b661cf42e285e30bba002c37181c102ae000c03a8011001a1d340a983430a7900364fc869f0f26233435585a70ffe1a842ff812104fe26dc03c80f880070964077800f00121c4c38680050e4e000c37a400b82c21cd415e838e8013002c002872704b203bc00080070026132c26486e30e0a0f6c00680088027) (q (ReplayFast.packedGroup 1 0x14393800309961b8c007870d04b203bc004871313f21a7c3ff87430f26047456886f50002002c37880071565000e007870d04b203bc00280090e26) (ReplayFast.packedGroup 0 0x12e80a50dd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h62 h64 h93 h94 h102 h123 h125 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u95 := (R u125 (R u94 (R u93 Z1458 93) 94) 125)
  have u85 := (R u125 (R u94 (R u93 Z1463 93) 94) 125)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u45 := (R (R (R Z4138 u62 62) u109 109) u126 126)
  have u53 := (R (R (R Z4160 u62 62) u117 117) u126 126)
  have u63 := (R (R (R Z4167 u62 62) u126 126) u127 127)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1373 u95 95) u123 123),(R u45 Z2330 45),Z3566⟩,⟨Z504,(R u94 Z1626 94),Z2586,Z3792⟩,⟨Z775,Z1850,Z2753,Z4109⟩,⟨Z1003,(R (R Z2166 u105 105) u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1003⟩⟩,⟨⟨(R u6 Z261 6),Z1389,(R u63 Z2392 63),Z3619⟩,⟨Z553,Z1701,(R (R Z2644 u113 113) u123 123),Z3859⟩,⟨Z856,(R u7 Z1973 7),(R u63 (R u53 Z2817 53) 63),Z4155⟩,⟨(R u7 Z1118 7),Z2223,Z3333,(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z385 1),Z1414,Z2464,Z3708⟩,⟨(R u6 Z644 6),Z1749,Z2660,Z4015⟩,⟨(R Z896 u66 66),Z2022,Z2888,(R Z896 u66 66)⟩,⟨Z1181,Z2239,Z3390,Z1181⟩⟩,⟨⟨Z463,(R u94 Z1518 94),(R u57 (R u53 Z2499 53) 57),Z3760⟩,⟨(R u7 Z706 7),Z1789,Z2682,Z4045⟩,⟨Z933,(R u57 Z2078 57),(R (R (R Z3074 u58 58) u59 59) u64 64),Z933⟩,⟨Z1277,Z2261,Z3491,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1377,(R u45 Z2336 45),Z3572⟩,⟨Z512,(R u1 Z1653 1),(R (R Z2591 u113 113) u122 122),Z3827⟩,⟨(R u1 Z795 1),(R (R (R (R Z1902 u69 69) u102 102) u109 109) u117 117),(R u53 Z2760 53),Z4115⟩,⟨(R u6 Z1063 6),Z2181,Z3310,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z277 70),Z1393,(R u63 Z2399 63),Z3641⟩,⟨Z576,Z1710,Z2648,Z3863⟩,⟨(R Z866 u2 2),(R u7 Z1978 7),(R u63 Z2823 63),(R (R Z4165 u62 62) u126 126)⟩,⟨(R u7 Z1129 7),Z2227,Z3341,(R u7 Z1129 7)⟩⟩,⟨⟨Z424,Z1419,Z2475,Z3716⟩,⟨(R u94 (R u70 Z673 70) 94),Z1760,Z2664,Z4020⟩,⟨Z903,(R Z2034 u8 8),Z2906,Z903⟩,⟨Z1196,Z2243,Z3432,Z1196⟩⟩,⟨⟨(R Z473 u66 66),(R u63 Z1541 63),(R u57 (R u53 Z2506 53) 57),Z3764⟩,⟨(R u71 Z730 71),Z1800,Z2686,Z4060⟩,⟨Z942,Z2117,Z3096,Z942⟩,⟨(R (R Z1295 u30 30) u58 58),Z2265,Z3512,(R (R Z1295 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z161,Z1381,Z2368,Z3578⟩,⟨(R Z521 u67 67),(R u65 Z1670 65),(R Z2615 u59 59),Z3833⟩,⟨(R u1 Z806 1),(R u6 Z1921 6),(R (R (R Z2803 u102 102) u117 117) u126 126),Z4129⟩,⟨(R u70 Z1095 70),(R Z2195 u59 59),Z3317,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1404,(R (R Z2432 u109 109) u127 127),Z3652⟩,⟨(R u45 Z593 45),Z1722,Z2652,Z3875⟩,⟨Z875,(R u71 Z1997 71),(R (R Z2856 u117 117) u127 127),Z875⟩,⟨(R u71 Z1146 71),Z2231,Z3373,(R u71 Z1146 71)⟩⟩,⟨⟨Z437,Z1423,Z2484,Z3722⟩,⟨(R u94 (R u70 Z679 70) 94),(R Z1772 u3 3),Z2674,Z4029⟩,⟨Z916,(R (R Z2059 u72 72) u102 102),Z2910,Z916⟩,⟨(R Z1210 u72 72),Z2253,Z3437,(R Z1210 u72 72)⟩⟩,⟨⟨Z481,(R u63 Z1553 63),Z2557,Z3780⟩,⟨Z749,Z1823,Z2690,(R (R Z4075 u62 62) u126 126)⟩,⟨Z952,(R Z2138 u58 58),(R (R Z3101 u122 122) u123 123),Z952⟩,⟨Z1334,Z2269,Z3521,Z1334⟩⟩⟩,⟨⟨⟨Z187,Z1385,(R u45 Z2383 45),Z3614⟩,⟨Z530,Z1695,(R Z2620 u59 59),Z3840⟩,⟨(R (R (R Z840 u85 85) u89 89) u113 113),(R u7 Z1965 7),(R u63 Z2811 63),Z4149⟩,⟨(R u94 (R u70 Z1103 70) 94),(R (R Z2219 u105 105) u123 123),Z3321,(R u94 (R u70 Z1103 70) 94)⟩⟩,⟨⟨(R u1 Z376 1),Z1408,(R Z2459 u64 64),Z3658⟩,⟨(R u93 Z612 93),(R (R Z1742 u66 66) u102 102),Z2656,Z3883⟩,⟨Z886,(R u71 Z2003 71),(R Z2883 u64 64),Z886⟩,⟨Z1172,Z2235,Z3384,Z1172⟩⟩,⟨⟨Z451,(R u94 (R u93 Z1509 93) 94),(R u57 Z2490 57),Z3746⟩,⟨(R u7 Z700 7),Z1778,Z2678,Z4036⟩,⟨Z925,(R u57 (R u45 Z2070 45) 57),(R u57 Z2928 57),Z925⟩,⟨(R u57 Z1231 57),Z2257,Z3467,(R u57 Z1231 57)⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1609 u30 30) u64 64),(R Z2565 u58 58),Z3786⟩,⟨(R Z761 u8 8),Z1846,Z2696,Z4103⟩,⟨Z977,(R Z2143 u58 58),(R u63 Z3231 63),Z977⟩,⟨Z1356,(R (R u45 Z2299 45) u61 61),Z3546,Z1356⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z1374 u89 89) u95 95) u123 123),(R u45 Z2331 45),Z3568⟩,⟨Z506,(R Z1638 u95 95),(R (R Z2588 u113 113) u122 122),Z3803⟩,⟨Z778,Z1851,(R u53 Z2754 53),Z4110⟩,⟨(R (R Z1025 u5 5) u29 29),(R (R Z2167 u105 105) u122 122),Z3307,(R (R Z1025 u5 5) u29 29)⟩⟩,⟨⟨(R u6 Z262 6),Z1390,(R u63 (R u45 Z2394 45) 63),Z3620⟩,⟨Z557,Z1704,(R Z2645 u123 123),Z3860⟩,⟨Z858,(R u7 Z1974 7),(R u53 Z2819 53),(R (R Z4156 u62 62) u126 126)⟩,⟨(R u7 Z1120 7),Z2224,Z3335,(R u7 Z1120 7)⟩⟩,⟨⟨(R u65 Z396 65),Z1415,Z2466,Z3710⟩,⟨(R u6 Z648 6),Z1751,Z2661,Z4016⟩,⟨Z898,Z2023,Z2889,Z898⟩,⟨(R Z1184 u8 8),Z2240,Z3413,(R Z1184 u8 8)⟩⟩,⟨⟨Z466,(R u94 Z1519 94),(R u57 Z2502 57),Z3761⟩,⟨Z709,(R Z1794 u67 67),Z2683,(R (R Z4046 u62 62) u126 126)⟩,⟨Z935,(R u57 Z2080 57),(R (R (R Z3075 u58 58) u59 59) u64 64),Z935⟩,⟨(R (R Z1291 u30 30) u58 58),Z2262,Z3501,(R (R Z1291 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1378,Z2340,Z3574⟩,⟨Z513,(R u1 Z1655 1),(R (R Z2592 u113 113) u122 122),Z3828⟩,⟨(R u1 Z798 1),(R u6 Z1915 6),Z2765,Z4120⟩,⟨(R u6 Z1069 6),(R Z2191 u59 59),(R (R Z3312 u126 126) u127 127),(R u6 Z1069 6)⟩⟩,⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),Z1394,(R u63 Z2401 63),Z3642⟩,⟨Z577,(R Z1715 u2 2),Z2649,Z3864⟩,⟨(R Z868 u2 2),(R u71 Z1991 71),(R u63 Z2824 63),(R Z868 u2 2)⟩,⟨(R u7 Z1130 7),Z2228,Z3351,(R u7 Z1130 7)⟩⟩,⟨⟨Z431,Z1420,Z2477,Z3718⟩,⟨(R u70 Z674 70),Z1763,Z2665,Z4021⟩,⟨Z905,(R Z2035 u8 8),Z2907,Z905⟩,⟨Z1200,Z2250,Z3433,Z1200⟩⟩,⟨⟨Z474,(R u63 Z1543 63),Z2541,Z3775⟩,⟨(R Z735 u95 95),Z1803,Z2687,(R (R Z4061 u62 62) u126 126)⟩,⟨(R Z945 u67 67),Z2126,Z3097,(R Z945 u67 67)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2266,Z3514,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1382,(R (R (R Z2379 u102 102) u109 109) u126 126),Z3579⟩,⟨(R Z526 u67 67),(R u65 Z1679 65),(R Z2616 u59 59),Z3835⟩,⟨(R u1 Z808 1),(R u6 Z1923 6),Z2806,(R (R Z4130 u62 62) u126 126)⟩,⟨(R u70 Z1099 70),(R Z2196 u59 59),Z3318,(R u70 Z1099 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1405,Z2435,Z3653⟩,⟨(R (R Z601 u5 5) u29 29),Z1727,Z2653,Z3880⟩,⟨Z878,(R u71 Z1999 71),Z2859,Z878⟩,⟨(R u71 Z1155 71),Z2232,Z3375,(R u71 Z1155 71)⟩⟩,⟨⟨Z440,Z1424,Z2485,Z3724⟩,⟨Z686,Z1774,Z2675,(R (R Z4030 u62 62) u126 126)⟩,⟨(R Z919 u3 3),(R (R Z2060 u72 72) u102 102),Z2911,(R Z919 u3 3)⟩,⟨(R u57 Z1220 57),Z2254,Z3439,(R u57 Z1220 57)⟩⟩,⟨⟨Z484,(R Z1555 u29 29),Z2560,Z3782⟩,⟨Z751,Z1824,Z2691,Z4099⟩,⟨Z973,(R Z2140 u58 58),(R (R Z3102 u122 122) u123 123),Z973⟩,⟨(R Z1344 u59 59),Z2271,Z3524,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1386,(R u63 (R u45 Z2385 45) 63),Z3615⟩,⟨Z550,Z1696,Z2630,Z3841⟩,⟨Z845,(R u7 Z1967 7),Z2813,Z4150⟩,⟨Z1110,(R (R Z2220 u105 105) u123 123),Z3327,Z1110⟩⟩,⟨⟨(R u1 Z377 1),Z1409,(R Z2460 u64 64),Z3689⟩,⟨(R u93 Z618 93),(R (R Z1744 u66 66) u102 102),Z2657,Z3884⟩,⟨Z889,(R u71 Z2004 71),(R Z2884 u64 64),Z889⟩,⟨Z1174,Z2236,Z3385,Z1174⟩⟩,⟨⟨Z454,(R u94 (R u93 Z1510 93) 94),(R u57 (R u53 Z2493 53) 57),Z3756⟩,⟨(R u7 Z701 7),Z1780,Z2679,Z4040⟩,⟨Z928,(R u57 Z2072 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z928⟩,⟨(R u57 Z1232 57),Z2258,Z3469,(R u57 Z1232 57)⟩⟩,⟨⟨(R Z496 u3 3),(R (R Z1610 u30 30) u64 64),(R Z2566 u58 58),Z3787⟩,⟨(R Z763 u8 8),Z1847,(R u53 Z2703 53),Z4105⟩,⟨Z1000,Z2158,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z1000⟩,⟨(R (R (R Z1370 u89 89) u95 95) u123 123),(R (R u45 Z2301 45) u61 61),Z3547,(R (R (R Z1370 u89 89) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1375,(R u45 Z2333 45),Z3569⟩,⟨Z507,(R u1 Z1644 1),(R (R Z2589 u113 113) u122 122),Z3823⟩,⟨Z784,(R u53 (R u45 Z1860 45) 53),(R u53 Z2757 53),(R (R Z4111 u62 62) u126 126)⟩,⟨Z1057,(R (R Z2168 u105 105) u122 122),Z3308,Z1057⟩⟩,⟨⟨(R u6 Z263 6),Z1391,(R u63 (R u45 Z2396 45) 63),Z3629⟩,⟨Z559,Z1705,(R (R Z2646 u113 113) u123 123),Z3861⟩,⟨Z860,(R u7 Z1976 7),(R u63 (R u53 Z2820 53) 63),Z4162⟩,⟨(R u7 Z1124 7),Z2225,Z3337,(R u7 Z1124 7)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1416,Z2469,Z3712⟩,⟨(R u6 Z651 6),Z1752,Z2662,Z4017⟩,⟨Z900,Z2028,Z2893,Z900⟩,⟨(R Z1186 u8 8),Z2241,Z3425,(R Z1186 u8 8)⟩⟩,⟨⟨(R Z468 u66 66),(R (R u94 Z1533 94) u126 126),(R u57 Z2503 57),Z3762⟩,⟨(R u71 Z717 71),(R Z1795 u67 67),Z2684,Z4048⟩,⟨Z937,(R u57 (R u45 Z2081 45) 57),(R (R Z3076 u58 58) u59 59),Z937⟩,⟨(R (R Z1292 u30 30) u58 58),Z2263,Z3508,(R (R Z1292 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1379,Z2342,Z3575⟩,⟨Z516,(R u1 Z1656 1),Z2594,Z3829⟩,⟨(R u1 Z800 1),(R u6 Z1918 6),Z2766,(R (R Z4121 u62 62) u126 126)⟩,⟨(R u6 Z1073 6),(R Z2193 u59 59),(R (R Z3313 u126 126) u127 127),(R u6 Z1073 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1395,Z2413,Z3644⟩,⟨Z578,(R Z1716 u2 2),Z2650,Z3866⟩,⟨(R Z870 u2 2),(R u71 Z1993 71),Z2838,(R Z870 u2 2)⟩,⟨Z1132,Z2229,Z3352,Z1132⟩⟩,⟨⟨Z433,Z1421,Z2482,Z3719⟩,⟨(R u94 (R u70 Z676 70) 94),(R Z1768 u3 3),Z2666,Z4022⟩,⟨Z907,Z2045,Z2908,Z907⟩,⟨Z1202,Z2251,Z3434,Z1202⟩⟩,⟨⟨Z477,(R u63 Z1544 63),Z2542,Z3776⟩,⟨Z745,Z1810,Z2688,Z4064⟩,⟨(R Z950 u67 67),Z2132,(R (R Z3099 u122 122) u123 123),(R Z950 u67 67)⟩,⟨Z1322,Z2267,Z3515,Z1322⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1383,(R (R (R Z2380 u102 102) u109 109) u126 126),Z3610⟩,⟨Z527,(R (R Z1687 u105 105) u113 113),(R Z2618 u59 59),Z3837⟩,⟨(R u1 Z809 1),(R u6 Z1924 6),(R u53 Z2807 53),(R (R Z4145 u62 62) u126 126)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z2214,Z3319,(R u94 (R u70 Z1100 70) 94)⟩⟩,⟨⟨Z368,Z1406,(R Z2456 u64 64),Z3654⟩,⟨Z607,Z1733,Z2654,Z3881⟩,⟨Z880,(R u71 Z2000 71),(R Z2880 u64 64),Z880⟩,⟨Z1168,Z2233,Z3376,Z1168⟩⟩,⟨⟨(R Z443 u2 2),Z1427,Z2486,Z3733⟩,⟨(R u7 Z694 7),Z1775,Z2676,Z4032⟩,⟨(R Z921 u3 3),(R (R Z2061 u72 72) u102 102),(R u57 Z2926 57),(R Z921 u3 3)⟩,⟨(R u57 Z1225 57),Z2255,Z3443,(R u57 Z1225 57)⟩⟩,⟨⟨Z490,Z1587,(R Z2562 u58 58),Z3783⟩,⟨Z755,Z1825,Z2692,(R (R Z4100 u62 62) u126 126)⟩,⟨Z975,(R Z2141 u58 58),(R Z3103 u123 123),Z975⟩,⟨(R Z1345 u59 59),Z2275,Z3540,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1387,(R u63 Z2388 63),Z3616⟩,⟨Z551,Z1698,(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨Z849,(R u7 Z1968 7),(R u63 Z2814 63),(R (R Z4151 u62 62) u126 126)⟩,⟨(R u7 Z1113 7),(R Z2221 u123 123),Z3328,(R u7 Z1113 7)⟩⟩,⟨⟨(R u1 Z382 1),Z1410,(R Z2461 u64 64),Z3690⟩,⟨(R u6 Z638 6),Z1746,Z2658,Z3885⟩,⟨(R Z892 u66 66),Z2011,(R Z2885 u64 64),(R Z892 u66 66)⟩,⟨Z1176,Z2237,Z3386,Z1176⟩⟩,⟨⟨Z457,(R u94 (R u93 Z1512 93) 94),(R u57 Z2496 57),Z3758⟩,⟨(R u7 Z703 7),Z1784,Z2680,Z4042⟩,⟨Z929,(R u57 Z2074 57),Z3052,Z929⟩,⟨Z1269,Z2259,Z3472,Z1269⟩⟩,⟨⟨Z501,(R Z1612 u64 64),(R Z2567 u58 58),Z3789⟩,⟨Z769,Z1848,(R (R u53 Z2721 53) u61 61),Z4106⟩,⟨Z1001,(R (R Z2164 u105 105) u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z1001⟩,⟨(R (R (R Z1371 u89 89) u95 95) u123 123),(R (R u45 Z2302 45) u61 61),Z3563,(R (R (R Z1371 u89 89) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1376,(R u45 Z2334 45),Z3570⟩,⟨Z510,(R u1 Z1647 1),(R Z2590 u113 113),Z3826⟩,⟨(R Z786 u72 72),(R u53 (R u45 Z1866 45) 53),(R u53 Z2759 53),Z4113⟩,⟨(R u6 Z1060 6),Z2170,Z3309,(R u6 Z1060 6)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1392,(R u63 (R u45 Z2398 45) 63),Z3632⟩,⟨Z575,Z1707,Z2647,Z3862⟩,⟨Z863,(R u7 Z1977 7),(R u63 (R u53 Z2821 53) 63),(R (R Z4163 u62 62) u126 126)⟩,⟨(R u7 Z1127 7),Z2226,Z3339,(R u7 Z1127 7)⟩⟩,⟨⟨Z421,Z1417,Z2471,Z3713⟩,⟨(R u70 Z670 70),Z1754,Z2663,Z4019⟩,⟨Z902,(R Z2033 u8 8),Z2899,Z902⟩,⟨Z1193,Z2242,Z3427,Z1193⟩⟩,⟨⟨(R Z469 u66 66),Z1540,(R u57 (R u53 Z2505 53) 57),Z3763⟩,⟨(R u71 Z721 71),Z1799,Z2685,Z4050⟩,⟨Z939,(R u57 (R u45 Z2083 45) 57),(R (R Z3078 u58 58) u64 64),Z939⟩,⟨(R Z1293 u58 58),Z2264,Z3510,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1380,(R Z2355 u62 62),Z3577⟩,⟨Z519,Z1661,Z2606,Z3830⟩,⟨(R u1 Z802 1),(R u6 Z1920 6),Z2792,Z4124⟩,⟨(R u6 Z1076 6),(R Z2194 u59 59),(R (R Z3314 u126 126) u127 127),(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z311 71),Z1403,Z2415,Z3651⟩,⟨Z579,Z1721,Z2651,Z3868⟩,⟨Z872,(R u71 Z1994 71),Z2839,Z872⟩,⟨(R u71 Z1142 71),Z2230,Z3372,(R u71 Z1142 71)⟩⟩,⟨⟨Z434,Z1422,Z2483,Z3721⟩,⟨(R u70 Z677 70),(R Z1769 u3 3),Z2667,Z4026⟩,⟨Z913,Z2054,Z2909,Z913⟩,⟨Z1207,Z2252,Z3436,Z1207⟩⟩,⟨⟨Z478,(R u63 Z1552 63),Z2548,Z3778⟩,⟨Z746,Z1820,Z2689,Z4074⟩,⟨Z951,Z2135,(R (R Z3100 u122 122) u123 123),Z951⟩,⟨Z1325,Z2268,Z3519,Z1325⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1384,Z2382,Z3613⟩,⟨Z528,Z1693,(R Z2619 u59 59),Z3839⟩,⟨(R u65 Z821 65),(R u6 Z1925 6),(R u63 (R u53 Z2808 53) 63),Z4147⟩,⟨(R u70 Z1102 70),(R (R Z2217 u105 105) u123 123),Z3320,(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1407,(R Z2458 u64 64),Z3656⟩,⟨(R u93 Z609 93),(R (R Z1741 u66 66) u102 102),Z2655,Z3882⟩,⟨Z884,(R u71 Z2002 71),(R Z2881 u64 64),Z884⟩,⟨Z1170,Z2234,Z3382,Z1170⟩⟩,⟨⟨Z448,(R u94 (R u93 Z1508 93) 94),Z2487,Z3735⟩,⟨(R u7 Z695 7),Z1777,Z2677,Z4035⟩,⟨(R Z924 u3 3),(R u57 Z2067 57),(R u57 Z2927 57),(R Z924 u3 3)⟩,⟨(R u57 Z1226 57),Z2256,Z3445,(R u57 Z1226 57)⟩⟩,⟨⟨Z493,Z1593,(R Z2563 u58 58),Z3784⟩,⟨Z758,Z1828,Z2693,Z4102⟩,⟨Z976,(R Z2142 u58 58),(R Z3104 u122 122),Z976⟩,⟨(R Z1346 u59 59),(R (R u45 Z2297 45) u61 61),Z3545,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1388,(R u63 Z2390 63),Z3617⟩,⟨Z552,Z1699,(R (R Z2642 u113 113) u123 123),Z3858⟩,⟨Z854,(R u7 Z1971 7),(R u63 Z2815 63),Z4154⟩,⟨(R u7 Z1116 7),(R (R Z2222 u105 105) u123 123),Z3331,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z383 1),Z1411,Z2463,Z3707⟩,⟨(R u6 Z642 6),Z1748,Z2659,Z3886⟩,⟨(R Z894 u66 66),Z2016,Z2887,(R Z894 u66 66)⟩,⟨Z1178,Z2238,Z3388,Z1178⟩⟩,⟨⟨Z460,(R u94 (R u93 Z1513 93) 94),(R u57 Z2497 57),Z3759⟩,⟨(R u7 Z704 7),Z1786,Z2681,Z4044⟩,⟨Z931,(R u57 (R u45 Z2076 45) 57),(R (R (R Z3073 u58 58) u59 59) u64 64),Z931⟩,⟨Z1271,Z2260,Z3488,Z1271⟩⟩,⟨⟨Z503,(R (R Z1613 u30 30) u64 64),Z2583,Z3791⟩,⟨Z772,Z1849,(R (R u53 Z2722 53) u61 61),Z4107⟩,⟨Z1002,(R Z2165 u105 105),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z1002⟩,⟨(R (R Z1372 u89 89) u123 123),Z2329,Z3564,(R (R Z1372 u89 89) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
