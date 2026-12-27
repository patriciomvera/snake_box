import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2470580 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 737287) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 53332555816989)) (node (node (lf 647199) (lf 3424567) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 10201563160) (lf 11611234467) (lf 11611234467)) (lf 125907571876035) (lf 130307766132933)) (node (node (lf 100615985504407) (lf 3195229) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 136352327729216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 6375858207) (lf 3506559) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 5839151123) (lf 13577312605488510795824))) (node (node (node (lf 1597603) (lf 3424531) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 10200743953) (lf 56628540203047) (lf 56628540203047)) (lf 105015575691422) (lf 123160135041180)) (node (node (lf 401425) (lf 3277119) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 11275321384) (lf 11879686309) (lf 11879686309)) (lf 56630151012419) (lf 13208364209916567371814)) (node (node (lf 88520954929301) (lf 3359079) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286629) (lf 125358553464916) (lf 33538930286629) (lf 33538930286629)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 53330676293657) (lf 475141) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703145) (lf 14295793812) (lf 9445818463007429755056))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 704529) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728433) (lf 1843297)) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930775) (lf 15435874394) (lf 34638441930775) (lf 34638441930775)) (lf 13893198023) (lf 132507057823917)) (node (node (lf 2617548835) (lf 15435874309) (lf 2617548835) (lf 2617548835)) (lf 34638576115739) (lf 8120967255) (lf 208915598770236))) (node (node (node (lf 630813) (lf 3522857) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 1032209) (lf 92919941079177) (lf 92919941079177)) (lf 97322144410151951708749891) (lf 6913040483)) (node (node (lf 117110136316053) (lf 3424597) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 737338) (lf 35737416605737) (lf 35737416605737)) (lf 1663051) (lf 66527500509225)) (node (node (lf 12684894365) (lf 3506553) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558581) (lf 131956831289446) (lf 35737953558581) (lf 35737953558581)) (lf 132505178595533) (lf 132507192058031)) (node (node (lf 55528088969251) (lf 11274616839) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311925) (lf 12691792315561036808216) (lf 141303889133760)))) (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 15301640199) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956079) (lf 68725718605853)) (node (node (lf 1433745) (lf 3211577) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 11274764328) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 129757943210180)) (node (node (lf 819742003734659206) (lf 3318163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 13422477384) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 132506789159081)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 94298575369917379513745432) (lf 6241820755) (lf 132507192107217))) (node (node (node (lf 172037) (lf 3227925) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 12080021521) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568176) (lf 69825498701915)) (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 98531217785703672605851654) (lf 131407277777063)) (node (node (lf 828750302635278484) (lf 3506535) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363446580124630417428) (lf 14228095060) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 68727060930637)) (node (node (lf 123705863954589) (lf 13422362629) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280873) (lf 5839151175) (lf 203416228479026))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 15033171985) (lf 31339370061863) (lf 31339370061863)) (lf 9445602264933595545776) (lf 6510338081)) (node (node (lf 29139004497941) (lf 3457353) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 12214550582) (lf 12819243183) (lf 12819243183)) (lf 5436416009) (lf 66527500755017)) (node (node (lf 1946378261) (lf 3539313) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947542) (lf 1032282) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 2886000675) (lf 16643981317) (lf 2886000675) (lf 2886000675)) (lf 11584825526706189451290) (lf 8120885273) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3309867) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 100065759117336) (lf 128104984289445) (lf 128104984289445)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 16107044922) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 14832607389) (lf 3375485) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 136355548954736) (lf 35737953558569) (lf 35737953558569)) (lf 123709085556937) (lf 1974385)) (node (node (lf 55528894308389) (lf 12214255623) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 52233044189211) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 68725987057741)) (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 11274993704) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 1677910037) (lf 3162467) (lf 1677910037) (lf 1677910037)) (node (lf 3691405347) (lf 126457259802696) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 9150634525732254580904)) (node (node (lf 14966841503) (lf 10200743941) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 46734814781461) (lf 141303419347153))) (node (node (node (lf 1220741) (lf 3277079) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 475153) (lf 127005338443943) (lf 127005338443943)) (lf 11806208974138999439392) (lf 69825364451415)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 123157382692916) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 130857454854310)) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 15301640278) (lf 101716973625493) (lf 101716973625493)) (lf 6375989319) (lf 13429734148748914294828)) (node (node (lf 106113677893785) (lf 704517) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 52232641470535) (lf 141303956185273))) (node (node (node (lf 7379382255801213173892) (lf 3162407) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 15435874321) (lf 57728186064937) (lf 57728186064937)) (lf 9445602263833815416992) (lf 141302345474257)) (node (node (lf 86321931657363) (lf 3457357) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (lf 128106595131529) (lf 62129454227529)) (node (node (lf 4093911069) (lf 3473779) (lf 4093911069) (lf 4093911069)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 6644129827) (lf 1032197) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 8120868937) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 57731139264549)) (node (node (lf 47830836387863) (lf 3277145) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 109964048269376) (lf 106114751783081) (lf 106114751783081)) (lf 13758980291) (lf 132506789404841)) (node (node (lf 2214846487) (lf 3473789) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 16644030584) (lf 66524279136297) (lf 66524279136297)) (lf 8855378520966094717072) (lf 62129856913489)) (node (node (lf 88255274414894044026257412) (lf 12885426183) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557138589) (lf 12765570287955625001034) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 1015815) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608856825886) (lf 105180088500219139439820828)) (node (node (lf 927837191354318982) (lf 3195197) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 126455112319016) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 2214797333) (lf 3375461) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 13422805064) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 1941675)) (node (node (lf 53330676293663) (lf 12080021509) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184567) (lf 12544200348022960848916) (lf 9445818464107210014896))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 13422362641) (lf 127005875298467) (lf 127005875298467)) (lf 106115691323553) (lf 69825364418639)) (node (node (lf 5570256915) (lf 3195205) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 1908841)) (node (node (lf 50029859659795) (lf 3285391) (lf 50029859659795) (lf 50029859659795)) (node (lf 101167217803412) (lf 1015894) (lf 101167217803412) (lf 101167217803412)) (lf 14027448523) (lf 16175177901)) (node (node (lf 7084274890716363292816) (lf 15033171973) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433495704) (lf 5839167561) (lf 16712007864))) (node (node (node (lf 630801) (lf 3375401) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 16643981329) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644342851) (lf 1153045214564941984)) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 12885426234) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 57731139051561)) (node (node (lf 6241624093) (lf 3408249) (lf 6241624093) (lf 6241624093)) (node (lf 101167352037526) (lf 131956697071716) (lf 101167352037526) (lf 101167352037526)) (lf 101553310987325458780586000) (lf 16175194343)) (node (node (lf 11476983971) (lf 1105937) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 6510157849) (lf 141303956250817))) (node (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 125354526933016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 13134568226422340206628)) (node (node (lf 84022336846697872777953286) (lf 3391835) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 123158187999296) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 136905372803301)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 5704933443) (lf 62129722499121)) (node (node (lf 99517413499043) (lf 14227767303) (lf 99517413499043) (lf 99517413499043)) (lf 103915929829532) (lf 12765570287405265141786) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 1106010) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 68725718605909)) (node (node (lf 647215) (lf 3473719) (lf 647215) (lf 647215)) (node (lf 95669055742114) (lf 10201579544) (lf 95669055742114) (lf 95669055742114)) (lf 117111747289283) (lf 130307766132901)) (node (node (lf 100615985488019) (lf 3277149) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497320592) (lf 12885917760) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 86441664369572614550798358) (lf 3539327) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524816023593) (lf 6107586627) (lf 13577312605488242360368))) (node (node (node (lf 873787397950718084) (lf 3490067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 10201735192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1581121) (lf 121510263619740)) (node (node (lf 663569) (lf 3309887) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 13208337187768711561254)) (node (node (lf 101715094462613) (lf 3408231) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661720085) (lf 126458065109076) (lf 33538661720085) (lf 33538661720085)) (lf 1695823) (lf 68727060930661)) (node (node (lf 87045020344130017658339344) (lf 1089594) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288703129) (lf 120960574849172) (lf 811091))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 1187926) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 6510338141)) (node (node (lf 29138736029715) (lf 3342663) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 109963377180726) (lf 7449600047) (lf 7449600047)) (lf 5436416069) (lf 66528037642343)) (node (node (lf 87421711769747) (lf 3441009) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772698647) (lf 16107044954) (lf 31339772698647) (lf 31339772698647)) (lf 16040714443) (lf 1080994217999302828)) (node (node (lf 2885984291) (lf 15436128358) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051498) (lf 6510272537) (lf 208915598639164))) (node (node (node (lf 630829) (lf 3162411) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 1187966) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3359063) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 15033172026) (lf 62125695672361) (lf 62125695672361)) (lf 50033081294923) (lf 108807456308923179341512744)) (node (node (lf 14832378013) (lf 3539321) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813353) (lf 136354877866086) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573321) (lf 16040911055)) (node (node (lf 55528894275619) (lf 11275395112) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311917) (lf 12691900401952093700120) (lf 141303889002688)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956063) (lf 53332555767885)) (node (node (lf 1695889) (lf 3277113) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 105564391079976) (lf 4094009387) (lf 4094009387)) (lf 125908377215173) (lf 129757943210148)) (node (node (lf 1253401) (lf 3342687) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 13422510152) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 136904835670185)) (node (node (lf 14966595743) (lf 139269) (lf 14966595743) (lf 14966595743)) (lf 94300641436780481776779288) (lf 5704933445) (lf 132507192107185))) (node (node (node (lf 303109) (lf 3277077) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 12080783412) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779568160) (lf 69825498701911)) (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 128108608413863)) (node (node (lf 828746454143238280) (lf 3539303) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363464594523139899412) (lf 14228111444) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 13422862408) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 6376054855) (lf 2039929))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 15033573472) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595545760) (lf 6510321697)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (lf 99135754491495030974873608) (lf 66527500754985)) (node (node (lf 4093878299) (lf 3359091) (lf 4093878299) (lf 4093878299)) (node (lf 11437233557518980268054) (lf 125359358771296) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (lf 11584834533905444192282) (lf 6510256201) (lf 210015244632158))) (node (node (node (lf 1417349) (lf 3178801) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 10201022488) (lf 128104447385737) (lf 128104447385737)) (lf 1613893) (lf 13060754226330580041762)) (node (node (lf 30238247673875) (lf 3490135) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494582086001678942224) (lf 16643981370) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1486237360290627659) (lf 128108608659625)) (node (node (lf 8117414157133615939732) (lf 3391869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 16107143280) (lf 35737953558553) (lf 35737953558553)) (lf 132505178579145) (lf 62129856946281)) (node (node (lf 55528894341157) (lf 12214919222) (lf 55528894341157) (lf 55528894341157)) (lf 95507501207548606221221916) (lf 51133398278171) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 16107233392) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672815) (lf 68725987057693)) (node (node (lf 1433759) (lf 3506491) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 11275026472) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 18143619768329) (lf 3195235) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405331) (lf 131954818023496) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 9150666052579047833768)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (lf 136901614297269) (lf 6241820741) (lf 132507057660081))) (node (node (node (lf 1351813) (lf 3424537) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 1187898) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421873) (lf 52232909938719)) (node (node (lf 5570207763) (lf 3391811) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (lf 927851487757353094) (lf 1071984270166769830)) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 15435874390) (lf 103915996881045) (lf 103915996881045)) (lf 7449731143) (lf 13429788193594314162220)) (node (node (lf 123705863938201) (lf 1089622) (lf 123705863938201) (lf 123705863938201)) (lf 136901614182553) (lf 52232641470487) (lf 17181909224))) (node (node (node (lf 7379454313395251101828) (lf 3211559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 15436226662) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 123709890896033)) (node (node (lf 99516071190675) (lf 3359055) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (lf 128107132035209) (lf 62129454227497)) (node (node (lf 6241394717) (lf 3539315) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 15033401440) (lf 105015642742935) (lf 105015642742935)) (lf 62127843418185) (lf 69826438291503)) (node (node (lf 87650737709102135901454371) (lf 1089662) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 5704851481) (lf 1720444884026638398))) (node (node (node (lf 918828892453732484) (lf 3375413) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 10201251864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 59930162520101)) (node (node (lf 47832447000599) (lf 3293529) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 116561118134336) (lf 132503030849705) (lf 132503030849705)) (lf 13893198019) (lf 136904835915977)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 1032316) (lf 66524279136281) (lf 66524279136281)) (lf 8855446076609906966672) (lf 62129856913457)) (node (node (lf 95119098552483) (lf 12886007872) (lf 95119098552483) (lf 95119098552483)) (lf 105565801316524) (lf 12765570287955625000986) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 1106044) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 105181121531399715324264476)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 131952670539816) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 56631493189671)) (node (node (lf 1677893641) (lf 3391845) (lf 1677893641) (lf 1677893641)) (node (lf 31339638579237) (lf 14227783764) (lf 31339638579237) (lf 31339638579237)) (lf 14832738501) (lf 1958091)) (node (node (lf 35736342732825) (lf 12080685108) (lf 35736342732825) (lf 35736342732825)) (lf 101717107875993) (lf 121510330671253) (lf 8892402629997261095088))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 13422960712) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744817) (lf 69825364418591)) (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 12080611380) (lf 4228243499) (lf 4228243499)) (lf 4899528773) (lf 62129454243941)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241058964) (lf 1032278) (lf 103366241058964) (lf 103366241058964)) (lf 14027448519) (lf 15906676941)) (node (node (lf 8264866511433774596240) (lf 15033475168) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399019) (lf 8120885333) (lf 140754200363192))) (node (node (node (lf 368645) (lf 3408169) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582280) (lf 16644186232) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 9445746397716005126304)) (node (node (lf 117110136283283) (lf 3342673) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 13422362682) (lf 35737416622121) (lf 35737416622121)) (lf 1044945627757707400) (lf 66528037642313)) (node (node (lf 85837127663781805736280084) (lf 3424633) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552431766) (lf 136354743648356) (lf 855785096552431766) (lf 855785096552431766)) (lf 101553901283135817486237712) (lf 16175194319)) (node (node (lf 93469629776035) (lf 1187975) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 8120967193) (lf 141303956119745))) (node (node (node (lf 253959) (lf 3522869) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 126454038577176) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 13134550210374361710628)) (node (node (lf 84023517438318590189256710) (lf 3440987) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 125357211287616) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 132506789388489)) (node (node (lf 6375596059) (lf 3408255) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 5704933395) (lf 13577312605488510992464)) (node (node (lf 125905692565667) (lf 14228185172) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 1810525) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3211529) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 15033171975) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 51133398294557)) (node (node (lf 9961593105864873607174) (lf 3522871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 98967321215016) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 711652314142883974) (lf 3342685) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827497287824) (lf 12885934144) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315529805) (lf 136905372803273)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 6107586579) (lf 13577312604388730732592))) (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 11274616849) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356228145) (lf 1826911)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 12080070708) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 6789122479188201341064) (lf 3424615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782372) (lf 131955623329876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465227) (lf 62129722662989)) (node (node (lf 87046200935750735069642768) (lf 12885426181) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136902151184565) (lf 120960574849172) (lf 811059))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 737297) (lf 26940786663461) (lf 26940786663461)) (lf 141300197630113) (lf 53332690051153)) (node (node (lf 29139004465171) (lf 3375433) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 116560447045686) (lf 11879702699) (lf 11879702699)) (lf 44535120437257) (lf 62129454243913)) (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 16643981402) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 1957999)) (node (node (lf 3422855203) (lf 16107044869) (lf 3422855203) (lf 3422855203)) (lf 11584834534455804051482) (lf 8120885321) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3195179) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 6778806307)) (node (node (lf 7822122132367603810436) (lf 3408215) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 15301640250) (lf 62126769446957) (lf 62126769446957)) (lf 50032947060803) (lf 132506789404901)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813337) (lf 15436054630) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595529) (lf 16040911023)) (node (node (lf 29140078370853) (lf 12080021511) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 12691900407449786056728) (lf 141303352131776)))) (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 15435874311) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705591) (lf 68725987057749)) (node (node (lf 1302663) (lf 3359035) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 109962437656616) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 18143619768341) (lf 3490145) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 123158724870216) (lf 3557187603) (lf 3557187603)) (lf 100344827939109294114947140) (lf 9150666052579048063176)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 106115288719541) (lf 5704933397) (lf 132507192074449))) (node (node (node (lf 565253) (lf 3211543) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 12214255633) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779502624) (lf 69825498701903)) (node (node (lf 1543675923) (lf 3473729) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 12080300084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 131407143297191)) (node (node (lf 828750302635278472) (lf 3211625) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608667668) (lf 737366) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 68726792429645)) (node (node (lf 123705863954585) (lf 14227767301) (lf 123705863954585) (lf 123705863954585)) (lf 106115288604825) (lf 6376054807) (lf 8121032761))) (node (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128485) (lf 15301640209) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595480224) (lf 12986944728738600452128)) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 125356540198966) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 57731273269289)) (node (node (lf 6241361947) (lf 3391859) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835849238) (lf 126458870415456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 69826572574799)) (node (node (lf 6644097059) (lf 1015813) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 8120967253) (lf 210015244632126))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 105563317338136) (lf 101716705222793) (lf 101716705222793)) (lf 55530236715075) (lf 1876069)) (node (node (lf 47830433718291) (lf 3178841) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494649641645491191824) (lf 1015866) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 16107159664) (lf 66524816023607) (lf 66524816023607)) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 88253503491431971867082756) (lf 475143) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714830349899919622172) (lf 51133398212635) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 16643981319) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 68725718556749)) (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 61029942616163)) (node (node (lf 2214797335) (lf 3228003) (lf 2214797335) (lf 2214797335)) (node (lf 3959840803) (lf 136352864600136) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 9150666052578913616040)) (node (node (lf 35736342749209) (lf 11274616837) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719529) (lf 6241820693) (lf 132506789224625))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 12885426193) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421857) (lf 69825364451407)) (node (node (lf 1812127763) (lf 3457347) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (lf 1035941177349128326) (lf 127558852591782)) (node (node (lf 50029859676187) (lf 3342701) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366442524836) (lf 16107044950) (lf 103366442524836) (lf 103366442524836)) (lf 7449862223) (lf 16175177957)) (node (node (lf 123708011454621) (lf 737285) (lf 123708011454621) (lf 123708011454621)) (lf 7084382990303170461848) (lf 12617996332616565440534) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3227943) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 16107044881) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4765294659) (lf 1153045214564942032)) (node (node (lf 117108257235091) (lf 3457359) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 12214829110) (lf 16040452263) (lf 16040452263)) (lf 1044949476249747652) (lf 66527500738633)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (node (lf 104465954168998) (lf 15033417824) (lf 104465954168998) (lf 104465954168998)) (lf 62128917192781) (lf 13503521126143398363182)) (node (node (lf 11208532131) (lf 139271) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 8120868889) (lf 1720444884026638398))) (node (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 10201284632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 59930430971941)) (node (node (lf 47832446984211) (lf 3342681) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 12885606464) (lf 132504104607919) (lf 132504104607919)) (lf 113263389532354) (lf 136904835915945)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 5839167571) (lf 62129856716849)) (node (node (lf 99517145063587) (lf 13422362631) (lf 99517145063587) (lf 99517145063587)) (lf 105565801316508) (lf 12765570287955624935450) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 1032199) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372703) (lf 123709890928845)) (node (node (lf 139273) (lf 3309885) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 61029808136231)) (node (node (lf 3825410069) (lf 3424613) (lf 3825410069) (lf 3825410069)) (node (lf 33538661834789) (lf 14227816532) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 16040681643)) (node (node (lf 53328528777241) (lf 12214255621) (lf 53328528777241) (lf 53328528777241)) (lf 136901614297257) (lf 14765695172) (lf 9445818464107209818288))) (node (node (node (lf 319495) (lf 3490077) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 14227767313) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728441) (lf 105784551419033653416149022)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 12080627764) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 66527500755045)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 15033172058) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966989007) (lf 15906676909)) (node (node (lf 8265006124671624773776) (lf 15301640197) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638710399003) (lf 5839167513) (lf 68726792364093))) (node (node (node (lf 630789) (lf 3424553) (lf 630789) (lf 630789)) (node (lf 89464347826477860678565896) (lf 1015825) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644359235) (lf 1153045214564843680)) (node (node (lf 99516339658901) (lf 3375445) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688745) (lf 14227767354) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476249747592) (lf 66528037642281)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (node (lf 104465886920854) (lf 15301836900) (lf 104465886920854) (lf 104465886920854)) (lf 114912858317001) (lf 16175194287)) (node (node (lf 1351717) (lf 10200743943) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 8120770585) (lf 141303419248833))) (node (node (node (lf 647175) (lf 3359031) (lf 647175) (lf 647175)) (node (lf 32438613270563) (lf 131951596797976) (lf 32438613270563) (lf 32438613270563)) (lf 112713432342723) (lf 13134568224772871192612)) (node (node (lf 87421443301523) (lf 3490139) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 126456722931776) (lf 132504104607913) (lf 132504104607913)) (lf 6241755211) (lf 132506789388457)) (node (node (lf 4228112407) (lf 3441023) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 6107619411) (lf 13577312605488510992432)) (node (node (lf 125906229436579) (lf 704519) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 53332555817045) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3227913) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956087) (lf 68725718605901)) (node (node (lf 1302673) (lf 3178809) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 100066832859176) (lf 3288703019) (lf 3288703019)) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 819742003801809030) (lf 3211615) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691421747) (lf 116561655005256) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 136905372803241)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 1744981) (lf 141303419363565))) (node (node (node (lf 73733) (lf 3195157) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 11275477032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738221944865) (lf 53332690034775)) (node (node (lf 1319057) (lf 3375425) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 105565196386356) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 131407277777095)) (node (node (lf 720660063086346376) (lf 3457383) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 62129722662957)) (node (node (lf 106113677910173) (lf 12885991488) (lf 106113677910173) (lf 106113677910173)) (lf 101716973658265) (lf 6376054867) (lf 679987))) (node (node (node (lf 1630343) (lf 3359011) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 1187930) (lf 31338833174565) (lf 31338833174565)) (lf 7121298999747529801888) (lf 6510338129)) (node (node (lf 46732801122323) (lf 3408201) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 12214517814) (lf 11879702695) (lf 11879702695)) (lf 4899512329) (lf 62129454243881)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947558) (lf 1015898) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 6644080675) (lf 16107217008) (lf 6644080675) (lf 6644080675)) (lf 11584834534455803985946) (lf 5839069209) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3244331) (lf 1286289) (lf 1286289)) (node (lf 97318121824393) (lf 98966247473176) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 6913024067)) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 15435874362) (lf 62126769446953) (lf 62126769446953)) (lf 50033081278531) (lf 136904835916005)) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 15436071014) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353743) (lf 1080995317645164718)) (node (node (lf 55528357437477) (lf 12080701492) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 12691900407449651839000) (lf 3162371)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 15436144742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 53332555767837)) (node (node (lf 1433735) (lf 3391803) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 129757741613220)) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 8855486620552901755048)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 51132995624981) (lf 132507057856721))) (node (node (node (lf 1122437) (lf 3227927) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 12215001142) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238511067168) (lf 69825498701855)) (node (node (lf 1812111379) (lf 3522881) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 12080332852) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 130857454854342)) (node (node (lf 828750302635262088) (lf 3178861) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103916265447589) (lf 15033172054) (lf 103916265447589) (lf 103916265447589)) (lf 7449731147) (lf 68726792429613)) (node (node (lf 123708011454623) (lf 14228168788) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184553) (lf 5839052823) (lf 206716307046456))) (node (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 15302008932) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933327044768) (lf 141302345490641)) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (lf 128107132035271) (lf 66528037642341)) (node (node (lf 2214830101) (lf 3424627) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 131956428636256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62127843434569) (lf 69826572574767)) (node (node (lf 3422904355) (lf 1089660) (lf 3422904355) (lf 3422904355)) (lf 35738222026805) (lf 6510256153) (lf 210015244501054))) (node (node (node (lf 1679517) (lf 3244337) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 59930430972003)) (node (node (lf 30238650343447) (lf 3227993) (lf 30238650343447) (lf 30238650343447)) (node (lf 91882494649641645356941328) (lf 1032250) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 13893214411) (lf 132506789404873)) (node (node (lf 2214846491) (lf 3441021) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 16644014200) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 88255274378863047984037892) (lf 1105978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 52232909905947) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 16644104312) (lf 30239724216359) (lf 30239724216359)) (lf 96111964126363120197550110) (lf 68725718556701)) (node (node (lf 1695919) (lf 3178813) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 125355600674856) (lf 7315234853) (lf 7315234853)) (lf 43435608825923) (lf 61029942616103)) (node (node (lf 3825410071) (lf 3260771) (lf 3825410071) (lf 3825410071)) (node (lf 3959840787) (lf 13422788680) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 1958125)) (node (node (lf 53328528793625) (lf 11275378728) (lf 53328528793625) (lf 53328528793625)) (lf 106115288719513) (lf 5704818709) (lf 9445818464107210014928))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 12886089792) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744829) (lf 69825364451359)) (node (node (lf 3422773267) (lf 3178821) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 130857387475110)) (node (node (lf 50031738724379) (lf 3162479) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442524820) (lf 16643981398) (lf 103366442524820) (lf 103366442524820)) (lf 100949364644900102929465414) (lf 16175177933)) (node (node (lf 123708011454617) (lf 1089626) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433594024) (lf 6510272597) (lf 17181909176))) (node (node (node (lf 368657) (lf 3309863) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 16107315312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033730115) (lf 1013431976714698912)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 12214845494) (lf 16040583343) (lf 16040583343)) (lf 936859236700815496) (lf 66527500738601)) (node (node (lf 6241361941) (lf 3375481) (lf 6241361941) (lf 6241361941)) (node (lf 104465954168982) (lf 126459138850916) (lf 104465954168982) (lf 104465954168982)) (lf 62128917192777) (lf 13503584176538181550126)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 8120967241) (lf 141303956250849))) (node (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 123155503644696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 13134568226422340206660)) (node (node (lf 47832447049751) (lf 3359067) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 12885639232) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 128108608430249)) (node (node (lf 2080595991) (lf 3359103) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 6107603027) (lf 62129722695761)) (node (node (lf 125905424130211) (lf 13422878792) (lf 125905424130211) (lf 125905424130211)) (lf 105565801250972) (lf 12765561280206010400794) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 1106046) (lf 56628540137507) (lf 56628540137507)) (lf 105565935485086) (lf 123709890928797)) (node (node (lf 270353) (lf 3211583) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 11275305000) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 13208364209916567371846)) (node (node (lf 84626873552489231146975240) (lf 3457381) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (lf 15906611405) (lf 130857723052202)) (node (node (lf 53330676293661) (lf 12214902838) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297241) (lf 14765695124) (lf 9445818464106941382832))) (node (node (node (lf 581639) (lf 3522847) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 14228267092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557105825) (lf 14966964382)) (node (node (lf 84672462880915) (lf 3211591) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 12214288438) (lf 4228243495) (lf 4228243495)) (lf 5436416071) (lf 57731273498697)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 15301640282) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 132507057823949)) (node (node (lf 1335331) (lf 15301910628) (lf 1335331) (lf 1335331)) (lf 33539064487963) (lf 6510272585) (lf 208915598770268))) (node (node (node (lf 368669) (lf 3457321) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 1187964) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 1153045214430625952)) (node (node (lf 117108525703317) (lf 3391829) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 704570) (lf 62126769446959) (lf 62126769446959)) (lf 1044949476249731208) (lf 62129453998121)) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 15301853284) (lf 1515577) (lf 1515577)) (lf 123709085573325) (lf 132507192058063)) (node (node (lf 29139809902627) (lf 10201653272) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 12691900407449786155080) (lf 141303889133792))) (node (node (node (lf 385055) (lf 3408183) (lf 385055) (lf 385055)) (node (lf 1342097980676988962) (lf 136349643374616) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111478853827) (lf 13134568226422339960868)) (node (node (lf 100615582834835) (lf 3178845) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 131954281152576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315497035) (lf 136904835899593)) (node (node (lf 6375596055) (lf 3473791) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 5839151171) (lf 111225344864161882050265136)) (node (node (lf 99517413531813) (lf 1106006) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 68725987057755) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2470580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26944ca8307065221d43fc885b0f6600ac01386b918ad30ae4e48345133226c461589b90fb61f5c4d289cd138a27446418c48985730ac63f89a50fb2321e4e889c50c5616fc4d487b90d721bfc37989bd190e270263fcc2b0b7e26a43dc86b90e161c1437f86f3132a27144de89c1192631fc65b4c2b868a266408b8991005600a41cf83b107661ec44ce89a5132a0c1c1948873100225dc4e8840718561f34108821b0e8a1ac44e04ca38c56317e20387ce989725744734345822e26441a28bce91c725e4471434593620d144d289d10fb626e4315811713220eac07485bf1352316c3dc899519461bcc6258c5f13390d1608b8991179e0d144e84bcf87561eda1a2c9b1022e26441d580e9068a26745f38bcf0f7208444dc8c4b0b7e26a21a2c9b10b5a00ac01384070f9e25dc4008859123232f435c8cb9138a0d144ca8c5798ae096265ec117132232ee1d587b8996f00ac01386c7184f0b9c12e43458d721c0437a8cb7137a27041a286610e8e309c6494c9d97be2462625c6b90dfe1bcc64e8c4a99731ae437686f9196b32d44e04cb78d721c0437a89bd1382324c3a3891f0f9a1ff44bf4c9d938232744de4cb5992626f2659c085082e228640d8939114122664b388989963127c34f4caf8ade2fba656c2030dfa32ae39a868a98e714a46394ca987423132610c3a11841329e3ff8962903f242c3fbc0850fee207a652c3fb18b9325e1eb83c4990f1d1c6498c970f952f3e4e887d7138a2734016802b004e31045f383930f720fec10886b9185a265412c8bcf10b627043fc86e71236321a651c6b913a20e64015802718462f9c1fd843704221f3c19a897704c620044ca885904b132861838328993f0e4c3dc4117822a045c4d84c9d98fe324a64dc73f00e521863ff886099331d443e5485d92ba217264bcc0d1231325664787c2992700b40158c029923122c3444c8f973e21da646c7471917198434f4c898cc21a8a643c9bd0e4619fa642c6610e8e1aec3504c8184661ac262ec62b0f9d045e079899d0b92170c2e385ad022e27244dc89a919021f6c62e89a513a2320e20089a0990300b401580270f6e1ecc1ce83990d721c1437986ff132a26944e289c1137a0b9c330825d0cf631fe636885a98bb1f6c3eb89a5139a27144e887cf12ee2004453842b085e0f841738c5d133131f6169809898f71be43d94c798dda1eca63bc3930f6d31d663788a898e714ac3e54c4b8056009c35c870b189531c61d287b698df25b443a4c6d92da246a635cbaf10b131a61d787b898232e6c3a38c1098cf1c143d94c6589161a32631c4870b3921f643e8979114d31863fd895a906b259441a4c5f8436270262ec99518b71c2c60b4c598f9e14d43e64817810a050440b883792ce20da62bc6b90056009c10d825d13820b9c37689c498ab1c8c35d8bda989f313c4394c538f960b0c20b4c518e9a1f2a627c80112ee1f3a626c2fd089d312e12c8994989300ac01483e1065a21cc43a8c4910ed217e42f84290ffa22b2616c6b913a208cc380870b138226f44d48c2d093e19844bf89270d45312640087f90ff625dc454896f0f9a10a43b787c0988f080c381868a988b257c49386a0988712340394c4187260d5a61fc3d10f8530f63fe885e9877120c2ce4c39875e1ed261bc7c3186b2564619c96d12d530c63ed87b2985f30344394bcf8056009c1c987b90f6e1ae46168259179e25da616c7d70f9a1d1c4e24c2b805600a41838329068e30a65d78872984f246c35087f91245309631487ce98470e341ab4c019802217a610c2fd08a1307e3a286b0983b0f3c1e14c1b8ffe21ea60cc95912da21d419448df92da237a60bc3a90f7130565e2887898270e84101827098231f34607c957181b25e44bb4c0b8e4626f2604cbdf12ad301e4ad895d128530162ff87c29807198433d4c01928e257a5ffc7e910c609fa42ac95510a92ff61cc87b497f71d643584bf987862236400888c97ef0c245fac02b00520ca25f9c3990f6d2fc637d8bef8916137a5f6c6e70f652fae1d287d90f692fa640c88c192aa23023f6c085102e1fb4432827e97972f2c43a4be787260d625f2c7d70f652f8e18483d706492f86183836304360ca4351887317bf25e44904bdd88ea19ea5edc6610cf12f66183897712fa20043fd8873114e2204193842b021a0d225ebc68d0d1614743a0807297ab1a34345851d091d2f462a38bd097a7077419d4bd185ae02625e7c97910b12f3648d8bcb92da2562493c947124d2f260ee868e978f16e45864bc58ffa247a5e1c0f306912f0610d8346977f121c5bd4bbd88d616825ddc81717730194405c7ed10152ede3f3800e976b003c03287e712ca20225d9c3471763255c5d7c97910f92eb620687cc97571c8c5d4c3e10f812e9e10f8221174b003c04287eb12ce205a5d1c81701092e863df8b9f8ff625ba5cec39b02592e6e36187ae973308cc35a4b978d9e1eba5cac0db0b412e4e0fa833897232ad43618ab6971f0de45604b8d95822e2e1c18a8697132c8c3618b24970f2e1c59785d716112e1e2e085c516192e1656185c5158d2e0e5c08ac106f22a8a5c0c36706da2a9a5bfcb7f16b62d8c35d8b6896ff2dfc5ab86c316b12dfe35e86cf16c12df659885c116952dee5ba8b7996ee2c6c2e08b1e96ef17342dd8b2e96eb2c9c59b85b716a1) (q (ReplayFast.packedGroup 6 0xd43464d7b86d235e61878d7787fa0d1a6bac70719dd25364a687a89ae707dc3454c7d808a31f26b8c031006a16826b7c6f90d2135b61848307157d35ae0f48d6b1a2d20564b288149ad730541924c9d8d3e327433b493792ca24da418c08501f2206c49c88309ad30c241924d678e0a276a6b2c2e70f09358e2fd8c3e9ac31aec33b4d5f948635762db8a3e91c32574470491d92ba2472419c95d10651f863f0897e9aab101c6aa4d5b8fb231e26acc3b50f71355e3ec8c709aab0c1c66583611a0d351e37c87b89a6f1c8c6468d2b0f7d341e4b788810691221645888848fc3249c34f406987f61132033c06700d21f8431149db815602944ed808b09ba137c23f84b499f3303c3e54bef9a8e1f3a4bbc6b90e0e341a473cd0b0f951f863f08a471a5e02ac053806700d217ec310865d11ce25dc52d495b944634dc51548e794861f84527806700d2188469780ab014e19744ad8bef14ae297c2fd8a470e461efc4b7895d11ce0d7c052857d0b8a172451d8a23025a04bc074859b09ae12542da863114c52fbe3ee87d7146e2fbc52d495b9a5e02ac053806700d2188432e87e1148e17ec4bb895b14b525de4bb8a4292b7256c35c80ab014e291c52f87e1149e02942fd8cf90daa2e8435e859b1476295c52984dd092a298c52186310afa354c3df896f12ba239c2da85c901d2049c5114d53815602a43908d518eb21e6a4adcd2f0156029c03380690c4219745238a5f0fc2293c2fd8a4312ee296c3d78ba112b2295c4b687dd12d6256c51b497794be293c3eb87db14ae298c51b87230c6225dc3df4d4f845a1ac26a5cc3f1a6730d43d74d3187f60d5267bc6e70d611f863f08a6297df0de467b47e1948e290c69780ab014e019c03486210cba18c43f08a5b0fb628dc5f7897792d225e44bb87cf146710045194bef9a5e02ac053806700d2188432e87e114b61f6c51b8a5f0bf6256e61f8a328fc301a40338623148e34bc05580a70c42197452186311a622fbc6a586b90dfe1c0c37d87cb14b6289c3f0897d12ba256c3d78d3306fa28aa6a6c6ff17dd352e5f786e90df6294c6a4c74714ad351e60787ae9a8b25fc3c18945928e2512683cd070d4133de67b8a2a9a871bec6484d4184061bac3464d3f88021f3240cc819010934f627d84e891971b94344480980ca20244b288cb09d12436487890c9a7722a42154d39890a1a9e34486a708d134de05380a50756347a69ac7210d1534ce05380a50b92288c07083a3025d34161eb87c299ef0db41c28d05145e288c07f80e119ed2fbe05580a517dd34c62e28a3a9a5f022c043863e9a5b1d1c3e54ba1972e1c8c5d04cdb8cc2336a695cbdf12d134a63e181e91a4f25d460d83249a4b1dec691c9771a4325e449f4d1f81c204ba68ec91b0f85346e3df891b0f9533e605580a50d721b5467c4d1997421eba5dec30706490ee60608bbc876f0edc07083b89a2f07a45ed4d15848a1df25f4cbe90109344e10d86a09a23101c62f8d0f868e34364be888192ba2202685c97d1a13257449244c989921e12683c21b144d341605380a506be0e140968a229a0707a41964c0383d2300a680c407069933fe173825a99fb290c67dc5b7149533e626f8a3a99ef029c052808713b604140848391025d33d6471895699e70b9c3be4c2998520d22678c0a9014a0e746624cef87521ed25e6cbcd0cf133b611c86b6915f10ac3ffc7ff115d33ae31587ca99d30c3c1a44b9f973e2472673c393066933962ab878499c711cc33b4ce18afe1fa266fc0f319bb0ff41a44cdb84361a8a66cc00f10a61fae4b387ea97772eec0424cd7860e0d2266ac199080a10ba669c0c9064d33461e7842a999f0de418483cf06492ede404806497432e844ad47e98fd22eda666c3fb079a1132665c3e10f8533260658326998f02143aa881d121224ea3e8c4010fa10fd64b288ca87e70fd403683f286a307541a8833890031f0c4b4880112ee2eb2662c23304ed330e28c85150d1133061ca8354997f146c2494cb7996e32fc54686d3161d32fe36f86d1152d32f63b0879e996f32dc5ac4cb98d7200cc01a89ab0db21a344df4cb796261b6454d4ca7994e2c4436c8a98994f1afc3608a8c990f0eb40db812c990712bc3574c7f81be187c2d24c578eb21aba624c95f0f5d247e070812890f721ec65387ae9193251c46448c7935a16ec4d84875891616923fec40d18b91fee10886b0868b0eac3da434393920d141a1835f0f6d1fe6108835886870d144e48343005a00ac014802718561ae43fd89a50fb61f644dc89cd138a268418483d7065621d443c87f90ffa231c48f8c491352155c26585af13611fee35c8375132a1c0437a8707137a27044e28c93123a1fec4b78bab139930b648d87be98570d7c3dc491b981a25a21a1c999068a0d7c4e489b1068626943ed87d9190e26e21a1c35f0f721ae408b899101d226344c3802b004e00942118343133a31045f383fb042230ac4e28c2d132a0b9c12b885b0ff2246c62489a900a604ac07085b9135930b61088c5b185a26a42df89b898571c1c61543438d720d0c1b489950e021bd462d89bd138226a4330849f192632743514c498d721bfc3798cb49857045c4c880e9131a261c01287d70e0a014c096812b02be06240de4345939230ac08b8991068a26643db802b00520e7c1d883b3133a) (ReplayFast.packedGroup 6 0x283c50fc7c107ae2ac450dc5ff155d285e2e085db14e5284e49c85c112a127be00e89ee941f34143df87231565282e5a88b370b8629fa503cab1155a170455c4a0387ae1c8c4f98c8f0f8127fe02380450d6d25e60eb897893f71b743d749f794ce0e7c55149f383d22f8a4f7c0db13d70ce419b82a70411279e4b287be93c71bcc3dc49df86120dd40f4832493b30ff41b48428936f1bfc3dc498783420e042184979853a081a4b6c30f07fa0da410d834712cf21f4214496595c617fc570495d83ce2f6a4aac6c11ad5254e35d8c8c8047271c01149519366254a4a7c9af12a125364d3894e9297267c4a64947939e252a49cc9bb128d24c64e58938922f274c49849159356245a489c99b122924464c98912921f270c4884909937e243a480c997121123f64d1890091f326dc47e48a5931e23e2020c02f008100de4c48036813300944524053805e014a027c02f009d01460178050804f027401c80268037006c04c40198032026200bc0170131008e509802292a727fc011495193f6008a4a7c9f3004525364f580229297286c0114947940e008a49cca17004524c650f8022922f27dc011491593ce008a489c9df004524465078022921f282c011490993c6008a480c9ef004523f6501802291f32764011408f811e008a046c08d0045011e0238022808b011401140418082008a01bc037004522964c380228123024401140438086008a032c8a500c9003e452800e810b242404247f392121fca479c90911e5208e49c8822901f24e440747f592721fd23f8c9390fe120864aa88208fdf25543f748ef92aa23ba426c955109920be4aa882e90532554414480792aa201a335c9670cd523de4b3893091d7259c48048cd92ce2332432c96710c9212e4b3884a904f259c413483d92ca20f2431c96510c521464b288509167257445940bb92ba02ea46ac96d1299206e4b6881a91a725b447c488f92da223a423c979108d20764bc881c83a725e40e948b192f223da0c1c8b103052256458889482b7243c0ad4813921e204a468c90f11f922d648788ea8a6f251c29b450d928e1432230c94708c11ea64a987a89167253c3d4484792961ea241fc9510f5119ae489866a907b24443354823922e19aa410c9150cd514de46a8536903b234c29b450d91a21432230c8b508c1206e459846083a7211c0e94183907e060a0adc83d02b502ee41080ba9027208c05d4085903a0212407c81b010901964098064901b203403247f5901e0192007c7f5001d1fce3f9800e8fe31fc400747ef8fde003a70cc6c30d721b2c54d82030d9231945894d378d7634da5ecc36517b110663a38418993b198464e4ba7807a2e9a6c3c0471b0d1f9e01587e6981319846044e178766371a61cc701187138561d98dbe9a2f0e5c6bf45598d82345a07dc03b01f50bb605082ec85d7028417542ef81420bba0d1c09f0345069604f81a4819f00a406742e981420ba20f8c02b03e107b601581ec83df00ac0f740f9807603e2112c03d0449088e01e8222844f00f411344a7807e129a254c03f095111ee016847a88f300b423c404b81461562013c0270095156e051855a99e31bd46784cbf806a32fa25ac047096912ce02384b280a701040294573815615ca2b8c0ab0ae1039601880e481cf00c4073430181520c0217fc0a905fd0c1605483048373029c0dc404f8082013a028c04100a106ee05381ba97a3011c5e8410580860412083c043020d08f6022823c8213010c084448f806a123a181c0a90605083e019820e837b029c0de4241808a090211fc045047d124e01a8492892300d4248420d80660832104c0330411082e019820a840f00cc10347e78cc2199c334800f03de1f9c4b288489c2706841bb842a9c231f646d84e0f8b7e2c1a706c1b70cbd382e69187cc9c13152429e879e9c0f1e6429f87a09c0b0ebc3db44b989721dea701c6f50f71380602684dc9bff18ac58d4dfd8e021ee26fdc365178537e6026812e9bef0c9443bc95d10ed37d63188b1c9be708043454df18d721ee26f7c96b12b137b62be8b1a9bd71cdc39c8072902b20540424de98c26379e1f487c29bcb0b0c16083469bc710546f0c62f0f9d377e06483e9064d376e6ed8b069bbb055c193481180ca24244084ddb8b8a2c6a6ecc1670cad375e390868e9bab17fc58e4dd38f3214643cf4dd18aae34946754da59b4a1dea6e7c1b5089937363308b208fd71fac0074dcb8b922c6a405c2e900ca202c43648bb92aa22ea6e4c2b505660d1a45cc9671171371e38587ba9b8b1c2c5bd4dc3809a04926e0cd230ef936fe026812c9b7b17fc3df4dbb81e629c24b5c96d12d61f026dcc21f0cd21a82450c5690cad10663a4874b010a228420c4db788d619ea6dac04d190d36ce58d85c914e136c638387b49b5f1c043da4d218e46369a490cd21124136b638587b89b5715f458e4da98fba15bc3cf4da78efa36963e08da3986625026d0c4890d11367e390878499371d0464d4d9d8cf219fc33184789b3708cc1aa492592ba24943504d998da633ca6cbc30f081a0f126cacbad0f9a364e2008ac09b2310546c7c63b0f9d36363d287e10f99362e3528d89924a25744be87cc9b0f12cc29d85470f3536165e583249b0710f421b835498131af43d78c090d45360619c833502ca03926bfc41d02020d5a5eacbd51afb))) (q (ReplayFast.packedGroup 6 0x27ca5fcc30917f139de73b80ce9ef32fcc54e4f7783860a2413f4f75973e1f027b9c6f917f93d7e4078f5f105600240674f7185f61e827b7c1e506553db63158b369ed727c44f489f514120e644db482187ae21dc6b481df13e60c241938ec917ea103c2088d051bd218447a987f5101a2edc4158863102a033c00580b3116609fc1e48895130632644104e839d062b4463c8ace9ed3077c13f4e839d062bd27b3c9f11cce27727b2c5c114813d8e24586909ec3103c208830907ae18b47afcf1117453d760858a0a9eb7170450a4f59891616727abc1df17693d56242859c9ea70c2476483270fea02bc41d81409e6b3cd45aa4f51861225bc4b48877116622341e283c303a209fc02f81e502823d3e063832a9e930c241eb8f4d18b225f44bd88771866223c78c8ec91a0a0f1430a8f49106a2eda7a6c30907ae203c40a883b1e9a34143e086150c2e2edc5fccec9051a2fe44394f4d861225bc4b48877111a3d241e24f4b819a0caa7a4c3091e320c9c06381409e8f39f45344f4586fa0c241eb8959186631bc4478d050f823bec6b48f19064e142c0ef80c7176e20d443181411e8709fc1e44f418c562ab279fcab70e8e2ad279ec5cf14cd3cee33286630fd515e62bc857b0fd53abe10d8eaf0f993ce60ec8282906310444184f3790b6095279ac5b716753cce58283fd15ad3cc604e80a104b93cbe15b82c104a939ae1a48de51cd603ea324c64908553cb623a867e9e571d1c57e4f298b9e29b2793cafb1de21be43a38afe9e4b0ec41cc8a689e47100457a424d8ef609343c04f218b6e2bd278fc77d0ef60b742a84f1d8c562a4278dc0f314c93c6618483d51e2f0334193418b8316113278ac01b002e0112789c32702920f12767c68d0d1207547674f11906e219413f83c9015e0502787c7351e153c3639e868e9e171b943454ee983d219842ac87531dd13c260d1864c90f707a436b887b1ad13c1e0f4867e9e0b25f443b8f03864e3c06060859e9d43260c3ff897b111e25f443b830908020f3c7504eff8bb22c5a40bc2bd102d3a7e0578e9e9dfb1b9c37c8b4d0e8e2d3a307c5cf1505182e307860b17713bee1be8ec986123b2277cc3290b231e8c2c8867a9def1d1c5d6447b88b211ea77ac5790af61fa2779c7b30f6e39f477983b114f229a43738eb114f53bce7788eb115813bc657d86e715f93bbe0658a649ddb16143f74eeb88020e0c5f74ee98cf62e8c2848bb89dcf07a43308eda8e671ccc03289349dcb29445068bba9dc707a476d4ee18dc22c3a76fc5fb0be93b762ec8a829db731b4637867b07720ca276cc58311a93b5e10c8215174933e667c87ae9dab175c58b4ed3999e09342144ed18d1a1a24767c2a9040d3b3617384289d970df43d74ec987a607941924ec784ba096c0e082269d8b16142c1813b17493b0e57883991585202645985f10be6199c27c8525026e2022760cb291d7f2d4c75ec5b716713aee5aa8eb9967616dc5954e0f88d607743464bc79c1e2f1c58f4e0f8b6e383a732ce651d122d4c59c85bf162e3ade37f87b29d6b31747098eb38ffe260a758ce2f081a0d8c10d8eaf9a1a3932756c40d17813aae73e8ac69d530b9c1ba84289d4f1b9c37f8b109d4b0ec43dd4ea386c62f02750c327078a384c2158147015e05bc74fc141019e20a441c4e9d881a0d2274dc8d51d3325ec3e54e978a8e12ca74ac7450f2d3a4e37c868a9d231b9c3574e8f96e22d54746c5c116753a2e16d80cf17fe2092732cb5d1cca3a265a98b6f1d0f170459c4e858822103c5dd4e658c4e399459c4e83966a0e6473f8b329ccb39945a34e81819e1fc44154e7f8dda1ed2732c57d16a62aec54f8b730b7e170c1848c4f162e39f47398ad51cca2d9273ec7b707320e7c5364e7b873e1eda73cc13d176939de414880c9ceb02d42fc4e738de61eca5f4c03f081e1f2c2998be90951397672e8b1c948f291c00d8017003223e24b6c2e712d939c618488d49cdf2b8c56e85b715bd396672c813e9cdb19a42544831881e20c2735c82f103139a6108825a9ccf0ec43db4e658cc2398e7178e6191aa25ea72fc1a30fea211272ecb3d1cb716dc5964e578cc6395a627c401189e277a72cc8371745395e3328ba49cab23342744e539ca60e0c1bc8a849ca72a2c1be8aa69ca339441b8837d154539465428367150d277e1e789de8c4f189c7278b3d0c622cba727c6290c562cb2313cb551676189c5a44e4d861e0d1a725cb510bfe2d12724c53d0a8a1372723c3fd07a210a2722ca951c87170454845518aaa15445dd4e4181c60fc419b4e3f9c7e2a1c1c38a689c7f0dcc1b88a649c7b0e1c024825c9c772d542ff8b489c732d7c36b8aa09c6f0b4416a81da9c6b1bbc3574e318a8a12d26c9cd931c6138ce200840d1581364e3e78e2f1b2538c656c8c5f157d35f60198d7c9c5f10343e74e2d95c62b6c2ec8a6a99b72d7c5508b6719b62b5a715c03300620ce2714ce291c56175c2ee8a769c572c342ed8a6e9c532d4453f85d91629389e24384d6942f11fc26b4a0b942e282a712c6d30dba2d6a711c0a500a538867108a8706d62992710c38106d229a270fca9d15d62ae45018b5a991b283c6468723169617fc59f4e1d959a27cc5514e1b94ea03cc5644a1f965a17fc5974a17942e2cbc2e48a7693cf279c50f87be9ad716840b3859c991b) (q (ReplayFast.packedGroup 6 0x3f9e2e18af49fcb0d2477fc0f316713b9e1bd8eff13c626dc5b28ee716b93dbe18483d31edd3f8e3a38b6513c63f8659c8fdf8b7e2c5a7eec74716ca278c77f4e4387322b525bace4316ea390c74484f914b228544e48b510fbe3db45a28e4b1f363414208840f12d2303459b87cb0afa16fc72b8b1516b63e7e24586fb1ed71cd43444e839052033a721ce891c862a541be8e831ed5390e7cf837d1c853e7e7228f9f16f53e8661a8d049f3f3a241eb887b06123e7c2ff8d0512de21dc19380c11f4118063008fd29fb72ee45db8ba30fd21d3427385369fb310047ebc3cf1c253b4e1e78ed2980716747ac846b18062d6a750c3751d413f562068bc29fa704dc2f944fd8be613f42fc4fd1819e002c0568fcf895216d27e6c30918de234c19580cf001604f47e5c4e90bf13c262a88f089f93068c7e3c80f108908d611a83549f8b223c4544fc38c562ce25d8c6cb04361ebc5d88e4c9f830c247e04f699ed20f227e0c3d51bb93ee62858bb89f6f077c1944cd386120f546694e65800a09fa27cce6509f22af45588aaf0bfe281c7db8fb912f53ede5588aaf0c523eda7dfc3d90f820a341e14fbd8822103c5d14fb9986630fc7dc8fbb8b862ab27dccaa71cce299a7dbce2f0f9e2a8c2008bf3154d3ed6397895c9d3b0c3c74e4fb188023cd27c9c3c3078e0c5c0a04bb38d96086c5d987ae9caf25bc4b488b10be617c409e83c10a5e395c4594f3587a206842154e8d9456005c00d80191225261e7268aa289f3399427c8aa11f262a841eb8e3b1a0a25a444683091d1a2d241e28137027a3cd459589750ffe22c44b78c61110221dc5aa8d691d920c9c4f981dd03be2d7c7c78b710c4e3ec44c38ad702220d227d8ca61143a2744067882510562cec3f487f50afa3e5627285f09f1f1ebc2eb86b918ca2c62746cb551d1a2dc47c78f79950639b62e18b3a930f2fcc582898705ce31ec5b644f989f20d7c7368e450f6e2a72736c4f91cca0d8c1be837b1cda3e547cd8f79168939b627c837b06fa0d8c7368f9595962d4473d8a769cdb13e41af87b71cd93de65648f059cf629d2736c4f906ea0d8c1be837b1cca3c14207841106122d1472589c9142a2964682896f12d2312c4588c0d0f962cdc2be85bf116617c42f9852f08be04f45d1881910621fac4608e6d0b6937563068dd489f3399427c8a9515263e6c2068401150e2a2c7228f789ebb15dc06388b30be2071c7ca44f9861239941eb84f9167a3d747d88873183622346068975078a1f3c2f48d049f633d747b583d71ad23b244f981dd03be2d2c7d88fb3967a29244dc8a0506120f5c4f38d050e42142c304880d0c4e2cbc3e7857d12fa25ec459888f078a1a2c09e86e70fde199c5a64f6b967a0c241eb8b7b1f6234147d68873111a3daa7d8c969181a3ebe31387ce9f5b0f5c1848fab864e03047d4cd051f4f17ec2cf4fa592b2255c4478f6b981a0f142f487ce9ebb10342008acb15f22fcc741c3d716a221ec5a58b7b1d06306c4ba896313ce1ebc39086b90dc232445864e8387ae2d4443d8b4b16f635a40ee8e8312de31843d786b90dc231945864e8387ae3b245a8887b167a103c2088a49137228144f38d050a1618245dc8811174624cc31a87310dba1d3467c4809911e3e1227cce65101213e47cd8c2912d2303462e8b2c901310342008f5d1012306c4ba8d050bfe3e92404cf5d0802103c206841106120f5c5fa8d691d920c9c4f981df1f4e17fc3148d0512de25a44b988b1181a24347d48f7b0186170c2ec81191ed619340518c730aa22e8c74187eb0b0620227d4c9f31de53e9e200840d1f4b2b245f98af69ebb100420684f906120f5c7cf85ff1a0a25bc43b832713e603047d08b5b1eba2c045698a7f072e167c2d0851b091618847118fa382c604ba7d0c5c10bae2cc42d0848b16113e7e5a285c116593e7635c868a89f30c241eb84f91f3626d45008a45163a18346828969111a30341e187cd0f9e316415e862f1e993e6e2ff86291a0a3e5e48d87ce89f310342008b7b09f22c745628af30bfe18a4682896f12d221dc60689f30f962c845fe86e70df22c8c3a38b2489f31004207841106120f5c3068d0512de25a44b98877116230344868bf51ad23c64764832713e6077c06380cb1f2e18a42bb87cb0be222cc297845f09f23e6627488cf00ca275400744f980b213e432685b7034621044fe88149f2f032c3068d0512d222342008a01148a3d847794f958a5e117c5d24f9386c60df41bd8ad716e239ec5414f9182ee02d40a04f8f9cf62b5c1fe8e6716093e3658c8f8b8b7e2cea7c4c6610d8219ea7c3c1791ea53e1605783c91f070aec13f4f8186120f5c68287c10a162fe4482814d02ae0f1419388771121241630c87f51205208e285830907ae186447f8905120620d40328ec9051a21cc60d83c912c605043d78009001602e43658823108d3dfe00c89009efb00644984f058c563aac7b64c2986120f5c68285fb1efa3c143e7434386862fd4614899c9e270c241eb8f129efb190c6824f139bd225bc4b48877111a3c4a7bdcde9191e377a40bc62d0c5e0c241eb8f7b12de25a443b888d181a0c9c1e283c30f9a030c40b4f7b8c5a18bc18483d71a0a1f043088bf9177220445d189331ef61f344be897b10ee223c7a983c49ef70c241eb82bd0e9e0f0c398889110ee) (ReplayFast.packedGroup 6 0x180430587710e560b8c32387808ee30c246828969111a0f5c20880cd0c5a3ef441b8629018e05041e4896f1ec207442c688b28c170cac127824b03d2191c2e587831d79180618483d70c522f8c1938ec91e32323223dc60d163509f61eb830906f611ec13e89f90c1a032c68285e3991e0c9a23dc5cf147909f6184837b1ef618a41eb827d1a0a25bc4b48877111a2f8c1938ec9191909f6184837b1ef61f2431686110c1a19144d68ea71649068e20683d718523c94410896912e6303448687cb1ed2068c2ff8f8712d230343e5830912de21dc7618973121a22c44468401081e10443d5827d0aee172c3008e57116617c43058f1308be018c72a8fbc84fb1f2c43b8401081e10441848b250e9a178a0d1c82112d230343e58f87104225cc4868f6912d230343e5888d12de312c43b885d0802103c206841107ae0c240d1805f00c607947b7847b1d42031c2db85cb1e123ef43fb88191f9220dc46d880710aa19340a080270ab60f243a382e30ee209f411382569e131d3459a4ea18802103c2088b250e9a1d1c7de87f71f92209c461864d019e155c58d85811fa111ee20784110c1a2c943a687471f7a1fdc41388c3019e2c6c2c085bf1fa1068e4108973121a3da44b48c0d0f960c241eb896f10ee3b0c446891d1d423c240d18061019a0cac0ef81e90b9611ec7898fbc88f7238445c8579116611ec2cc41a38f960c241eb88771d86100420784110b96182c0f4832b018e16344598f3b10863ef40d1852b0c99182e789860b1d793c263e583091d8610042078411164a1d347de880f10ca22e44228b1b1e1216fc030814f160e19343b8876d136e2c840f48d9c9d43184c7504f8793f228443a385cb141a278c4fa4f69947a18347fe4f138e9a3af65ac89b716253a86308860d1d0a1d345924821881e10441eb8d051bd21f04308860d0bfe26b451e89f9164a1cac39185511d0a2c843a687cb12fa25fc6848821128a37c43dc89b70f061b9c5838249164612743524c29881a0f5c184837b185225bc4b48877181a27cc19387cb01962b145928b2107321d1c5918e9f8dce1ee2614c30906f63dec20783d71a0a1f04308860d0bfe26b451e89f9164a1cac74288110e9a21a43e5897d12f621dc4478a1f97c63e1c7b448179c860f5c5ba830909f2161c50f87e51d4218a4317862b1e46205c75e8f13185225bc4b48877111a0c9c74f83c49d7b0dd457a481786f630a4184837b1ef618a41eb896f12ea21dc3ff8ec31e6a28d44f888169d43161c7f38ea107ae0c24208840f080238cc4d28a3513e229b41cf87b90d721be4376870515f62bf457881e90cc21f8440a8ebd12de247443b867b07730ee419547e18ea212743f08c989fcf161c7f38ea19f361f3c7508af69fcf10047f34ff58916168250fc627143d3fc600480af1ede09fa7f5c24b0f053f9639587231fea2ee27d5c2e30e561df2761c02900560caa753cfbd1d0a334c171872b10f225143c04c8d83be3d8250fce4316ea13e47538ec31f563f944bd8c331a0a32342ff89b7143d3f967218fe5007e00ec50085ff13fa34142be896f189616d27f2cec30f961d1c3a687cf081e10445ba8e4309f23a9c7d584230b0e0f5c3d583091fca25bc4b4897310ee2234458890d1fd63fc47fe85e3901e3ef44788865119a178c0a78fc88bc719342ab85550bc615f445985f108be13a27fec0a3013e19325f4c7cf082238bc5f488310b693fc67f88ffb961616fc5964feb8bfe3fc450fcb0b0b7e287a7f2cd051bd2279c30885ff0e5626d45228e849f573c941d8840d1f3629d2761c4f916ea390c75387d9142229f45a183b10bfe34144b48c0d1fd53a9e3ec837b1fca280c7618ea712f630cc68285c3143d3a9e1bd8a0306123dec3e787cb0e8e3a9a761c42307ae0c243d883991d8625f44bd887718663eaa761ce2f15922b342ff8d0512de21dc5f185d903ba31947614fe586120dec7bd8b430bfe3e6c682840d12d22b4460683991fca1f2a2a8c0a30aa13fe640881e91fef24cc398414f80be0c240a781471ed20caa7fac9bd0dce27027f9c5bf161d3fc620784110b0e0f5c18484b713c627045288fbd102a26dc45c8df116ae07a43918ebd12de25a448e8877111a367433c832b00c601843328f109fd72cd47f585bf16253fbe3d1867a9fd71ee435c8a55138a1f3c20784110b0e0c2425b89e3136e2d845ac8c9903d219847de881511723af44b7891d1166156433d857f0e5a11e275ec3d71a0a37a43e086110e5e2eda753cebd0bb21ee47538b0e9fcb3af42ec8b129d7b278c4db8fe514223af27f2ca030e8e2d5a75ec3d70612271452a8b6116b232644aa8fbd0e5a1cbc5dc4e43953e390c75e8b289fc715d459c4fdd8762278a7ecc5570e8e1dea773cf151d17040c1ab44a988ba12a2305cba3101e182c4228f089c870c242c38b470c52390c5818401079e0dd43e7897d12f6260c43b888f0ffe35a41938ec907860f147ec842903be04dc09e8e8a9c873f84773897d16ea13e45a38e4315020ec41848b4713c626dc59c8b651fd62d72773cb7509f22d1c7218a8107621f645b586291fc61f2a721cfdd12fa25ec440837b0612390c2068fe49c87390c6f88ee69fbb1f645b586291c5e1f2c7218fdc99a70dec6698ec917713fb62008ea9879e3aa27f5c57d0cc222ca7f4c4010f9d)))) (q (q (ReplayFast.packedGroup 6 0x2ac32e48039006009a806c5bb1649402e025806511b53d2e18483d51e95400659285bb1669286e50d9000a0132bc42e28af4a00f10047fe8eb30f9d401659c90038b8a2c5a800cb39162e17145b74a1b89f23a9c50d4fff86fa0dd45804771878a1dc41e14ffd879e3b327f3c9df167d3f4659a8f8b8c622d0a7a0c5c916693af63ff8ebc9da7072413f4ea7967218c45a34a1b94363a9c3e74ebd96d23b4c57f4a1b94363a9e4be8c6116de2dac1be89fa9437100458187cb0e8a103c206841107f612dc1848a1914ba2dbc5b58ad506fa1b743a3874d0f5e2d9440c895912be201c42a8c6f187a20145408027036e0e5c76382d9088e0f3443d832716ba030437481290d621abc07f8239095a251a402c5c9167113e627c8ea7157a2ac47c58ebd100a3d043ec8aa708022ac450d87ce9f9b1bb43dc464b8c9610aa7d8c3811f61286e3ec8aa712f630cc50d8c3e900b3a9c55e8ab11e8220127c3c74f05ba3e1a7e4cee71f8e2edc30887290f7d3f1e3098fb387b61f0a402cea7157a2a145588f8b1d7a13e43f28ab71ef62012773c3d9130f1cac3e04805945227944cc8aa91dce1f3c4be897f123a21744408d09128a261c7e38fab1f662a8c1878fc9156a085410d8d150d4a1a84726834f08ba0dbc55680f701ea12943f987eb109e20145d181f1004e0b7412b4fc9861e278c1af83b106923f245334fb39f8e3b9c3e7897d1102261c4bf89451a1224741cc89e3156a3ecc68acc850e4634545ed4fc79dce1f3c4be88811f8e0d7c1d8839914ce2a8c18783491f9303cc55649878e8a1d1c55a86f30d6208444f1835f0732261a773ca2913ca26641fd8411081a2a8c1cc8fc71dce1f2c4bd897f186625147d58fc90c263c7c3918fb29f9326dc5074ee79456266c3a28747156a1bcc35886af047208ec25684af1dce01127e3c6d31f6726dc5594faf856e0b0412d4f8f85da0a4c7c6c3d90f813e2e7538aba9f0f35143e64f7b8b7e2ab27b4c381034210ba7b0c21b1c99085633482150d413d46232851109213c9645c8bb903ce367275ecea7140d3ae63748c909d4f13e40d18aa11d4e0f5c75e8b711d720d7c1ba8b050fb22db47928b5f0e461f044b7891d0ab22d9c5aa89e31f193c965508ebd16e23c9475c4f4f8b962d52792cb5506be3a8275ccaa11d722d7c79289f29d733ae4792cc1b12ea38ec6824eb996aa3ae45508ebd16e22f8c0ee8efd1e272c647c58b549e1324343264efd8dfe319275ec3d716aa0df443d85cd16be2cac71d8d0512de21dc6308be303ba3e3a753c1a316e53a864db8f8c96eb2cec24588218b7e2c6207dc0ad01f50ee615a825a834713e45ba81a3152a2d4c1dc87d910422be2627cfc703492086313837508021f3c627897d12f62d2c43b8c3317c63b240ee81df1f650ee60d18b7516a62a545a783b910423ebc58f897b18663414721c603167937fe0e8827e9043189c4104c8d90ee0c9a410c58707ae29244dc8a0506121f3c4be897b10ee30cc4478d050f823efc1e283c30e421ca4391814d120a2034408806516962edc09e85eb105221a446788b303a209fc3f480830cce2d34373868b03ba2f8c1bd8fcc877313e45ba81a30fca2d3c5a98a95081a2b2c1cc83b9163e2084721896f1bfe21dc5978a051372292458f8fbd07ae0c246464e558822103c40a88d70c2a185c7428fab0e560b8c36f804b0f01390e1eb8a491372281468287c10c2a185c3958e851bff18e4597482183462c7c5ba8b5307ae2a5452489b9140a0c242f6882112de25a460687cb0e9a3ef45978b1f13722814646c575116632345a58c8f83d23d3c79d4c8d936e2f1a50fc6150c2e3a142ca8f6e90430f5c3e08723169626dc5e38b2e8fc3204443483d70612287a2f6c3d710e6306c60689750f9634143e0874d0c2a185c3958e848773189c1dc449b8b8e2cba1dccb7509f2068c3f2840d15960e642078b4f16a60f5c54a8a491372281418483b912f625fc619888f1a0a1f04394872b0e462d2c4db8b0d0dbe1ee477e86e7169a2cf43048b2f1d0a2edc24d854f0fc2218c29b86690bda3d0a24bc40f08220f5c184837b19a6377c5f183271f7a241440681df0186153c3f784971fb50ee61eb8a9506121f2c3a38b4d13c62c3436f87b91dfa2d2c0f487230f8225bc48e887707723c1a3b8cc590f9a077c0bd82bd0fd9068e0d18e430ee23e6c5494817986621fa3b8cb75034627845128e430f5613e4208840d081e10045438a8b07321f6454d88171e3a1ee43b886b91a0a25bc4b8896910ee251460687cb0e9a1d1c40a8a9910d6221c4f186e707162a3454b8be30aae1c8c0f582e90f09205e0d18b7509f2100454587d91c863c7454d84011516103454383990ee234144b48c0d0f9617643a38a8d13c62a623b8c5ff1525068e7218b7509f2205c0d18f9b07ae1dc4317862d0c5620843068d0512d230343e689fd148230a61848969111a0f0c15e83c512de21dc7618085101e2e8c434883b1ea215ec2bc814103be3d2a410cdff0ee31f3c4bd8c331baa3412323c68b0d1e1bfc247460b991e34120d1c3d7061210040d187e515e638cc3068d0512de21dc13e8a6d0c030e7c2e58af108f71c143dc427d86f633220d1c40d0fb2068c315827d1e4a11ec58d8a4113fa18ac59a830907ae34144b7887712d222344b889450f92) (q (ReplayFast.packedGroup 6 0x21a4433866b01093fde0ef81c904a93fae1eb8309138a29547ed87cf12fa25ec619888f1a0a1f047df83c51fd63f461ba83631fa13fae0a6850b102224cc43b89f30e613f6e20684011fa32b4457f8ebd8fb62fca24bca1b1d7a125a44ac6370c6a0f5c1848d051dce17a43038609078a2ee444a8ba3130640627a6c3d70612223460683c5203231640bd8f4c9f433a147a5824f1fd53e1e2078411102a3d1646b85b900953d0e41b830900c214042cc80c71e2205040e883c884a31dec12887809d8f1c8c3bd4ebd9fa23af45a28631166d3af61eb830906fa1b744fd895912be255c6198c6f111e25146068d050f823b9c761832520323f0439481df1d7a0f147d2817b148a3d4a75ecfc106120f5c76187c920362edc3f088630bd23d0a411c959186634141eb87c10a1631bc1be8fc1111e21ec208840f1d0a18d47a288229c3f0c241eb88318b2a0c9a24bca1b092e20c25f4cfc111a3142c449c8111fed20c67ff88d1200e224c5808a3513f6255c60687cf10621f2a468cebd16d1125e50d83d7061213e4320900d092e23443e7897d12f6217443b8c611866223c68287c11dce0f0c1e287210e522fa40a6830907ae3b0c5f1832713f607740ef8a591c3e2ee45db87f511b2218c415868b04fe1ae403f808305ba3e1c15c8f530096096c3018049206523464688be986fa2cda468c8d112fa31844fd8b3691a3224c3e58a41166e20c63a687471d920c245fa840f081a0f5c36e89fb12b2257c6198c3d1a0a1f047e087290ede2034742866b90aa00e4763449789f2286c80683d70612125c1be837b06c6272450a8a5914fe06dc33587cf12fa25ec619888f1a0a1f0477383c3078a1ca40a68bb9176e20b45a28c4b0afa04ec09e88b301f207442da845d0fd119ae24b837d14b228544e4866b10e6306c60689750f963414773874d0eda2d12335c40f092e0df41bd8a7f14b2285452d89c906c60d7c1eb830911a22c9c2ba866b12fa25ec4bf8c4b1866223c4a28d051dce3dbc30b86150e9a1fd4408883b10d21654301832b0612093c0ef824b04fe1e0c1e485271f2216d2335c57506121f2c3a3874d0cd60304063812f1062014c25b8f6f12de312c45985b508ba2fa27b7cd051dce3e12335cfbd07ae0c247b7832b03be07a47c28d0512de2384459859908b219aa7c2c6170c2a3a12468c49706fa0dec53f8a59142a296c4e4835f07ae0c243208587168a23444bd897f1866223c4a28d050f823b9c30386090e421c8c3b68bb70fea2d6c3a6886310563e8419580cf00123e127d0c1dd049e092c34787830916153c58a48d18afa103c20887cb0e8e1d3440c88ef11a203040978053096e179a468cfbd07ae0c247b7832b03be07a43b68d0512de25a445988b10cd6117c2f8476d8c0e1824742449787ae0c244498327092e1db43e7897d12f6318461989fb1a0a1654593476da05e23442be8fa10eda25f44bd8c61186627ec6828603164d3e8652c8a3d13f6180c7d0476d8f961d345f181df1d920c241eb832717ea280c7de876d13f62c9c78c80c70c063a143f58d0509ca287e4b488b10be11db63e5874d1f7a21943a3840f08220c241eb832717ea25644af8c3311aa34143e0866b08ba3f04303876d10123f6a468c40f1d920c245fa88d112fa25ec6308c33111e27ec6828a59164e185c30a87e091a3103c2068411205e1f2c50f874711a140be50a8cf58b7627e2468cbe303be3b2452c88d113f6089c4ac8cf510a5287e3e5874d081e10445f181df1d920c241eb832717ea3ef467a895913f62c9c78c8a1f1e2234147d4c89512e933d618483d7064e30cc4478d051f823c42449c3d710e6306c606897512c61f3c3e58d050f823b9c4fd874d0e52272450a8a591d0a18245a2449787ae0c2432083270182125c3e7897b18663ea224bc30907ae0c9c0608be303be3b245fa8587112625f44bd897f18c230cc4fd8d05142a296470f8b450bf63f0430385a5176e1fd4245886310562c544048497019d224e207840d17c6077c764830907ae0c9c2c38a030f961d1c3a69031205e15f44498853044e23447de803f007628542da8cf513f5234604e80a114b21b744fd8c0104b5224e413886504fe40cc1e48891112622cc468866b08be17e2819c13d026e033a817cbe303be3b2418483d7064e2d1481789fb1f823e82818c7cb0e9a103c2088be303be3b2418483d7064e2fd46ef80c3205e15f47d6896f12d2318445889fb142a296440c8e850fde181c7ca502f881e10445a28a01148a27ec7de8959111e3c42806cb69166a40341be83d710f62d64817837d183625d44b18d050f5e17ec3708f59162540be1be83d710f62d641848327018217147fa8b129437286c54f502d8c622a42815c1b70cb133261bb8cc894373a9c50d502988023ff2813c631166940965d18fbd1f0d207e40f863c9437286c5b59007160515c632c865f0a7a15c2803c375200d3bfe2e38af49437286c27c87db06122fcc56a840d06c638bc4be888106921edc1d88eff1501286e50d8a9ea047235c0255021978a20fa80fc039007a282480ec1e904b1406e05180a10f05406620790178e9e1f3280acf3103d22932809ca71201f06dc1cb844a9a5f34bc8075011962617145b44ebd9ffe2bfc2008eeb0f9e25f44c188771d79204e2bb8309018e04f4409500f814e) (ReplayFast.packedGroup 6 0x1f044b78969123a21dc446867906560f0c1e281d10cc605ec0578ba4849b0934335425187ae0c24619888f1a0a1f047738895078a1ca40a68904849b1dc479387b882b709340ad834307ae0c24286825102b60d0c2ef88730a6d177e68286171dce1854408886907ae180c184888d181a3d341e190191cc914de0ad8e1f1a091436040807d010618d47a4415b868609340ad43438f560c241a18bf5067e31bc80688a92051093650183d7149a09345288bed0dce1f6c51a9029115622a443b8c3317c61f0422cc1dd1a69093636387471c16406a0adc3d7061219040ad824d04a325bc4b4897510ee22044468c0d0ffe2f8c76483c3078a406481481df02f609fc434808500760d247fb424d9f0218c44fe889482b718d462c891b1f01053e08d84e708b20c241eb853712de21dc7618969181a22344b8894512e609341bd8401081e10343d586411fee117433582510e521cac28685df0c6a3ef47428865019a053c09b815a8bbf19043d5824d0a6e25bc4b8894512d222346068401081a3fdc22e82510e561ca418483d710ee3b0c1bd87c90ef218e42ef8fa08ef3103420084e48a1b1004206845d1fee1f2431286410bf6395431c850d1e45094618483d710ee3b0c1bd87c9081e10441288c731f7a205446b88ed0bbe18c43bc804b0dbe369c7d5824b1e962ee23bcc5530bc9177e208840f0fee242c18483d710ee3b0c3e48e551f7a238431e857511663e1c0318f42849b1f24200840f081a1eac1eb83090c8240347fb845d0a6e25bc4b8896910ee25144468c0d04fa3c645f183271d92077c2ef824d0e523a1431a87e08bbf103c2088c731f7a205474288ed0aa617943188f108a6f1004206845d1fee40347b786391e461f6c5f98ac688b3046c22c8401081a0dec2728631101114363ed902a88b3046c200840f081a104427387ab07ae0c24320900d1fee11743bc896f12e221dc4a28be3064e077c29b88090c6a18c47de881511da1394669872908b1139657a87db1d55116606187eb09ca160c45985df08b2154c286480995ee1fb675e8ac88a6f3b245f187c91f8214dc394850304991de6206840108ba3fdc806840f07ae0c243208d050f823b9c39485370c123f040a68873111a0f2459686391f7a219413f81d10b4e211a3b8c7db1ccd19ae53687db1e8d14de48286351d09139e08d8fdb14aa271450884e71fa20f5c184853707ae0c2468287c10c2a185c5fc8811177224cc39889f310e6223460683c3078a1f3462c817b057a2e8a273cfd109cd179e3ed8e7a89cf295450883d706121904273853792de25a443b888d181a2f8c764877089cf29544e290271f01046e1eb83090c823fac803811b0f9e25f44bd897f10ee3424619888f128a3b0c68287c11dce0f0c1e287210e521c8c0a6866b0fea20445dc8bb70bce20ec43488d906c63fdc27386030a6e1ddc13f8ef500fe1d3c15c88b30282002c41e86c70d4a409425f804a8eef21dc0ef81d10656163c45945378102020c7f8814089cf401c1b18ff7029a19ac5db8d090612190427389050d8e1d1c10a85368cd701d403b8079146a117452687db1d622fb477245e790ee0c241eb832717c6077c0ee814d1d86217432087f510222ee4415886911b209fc03f80830e9e0b7415c8f530c0640cc2f386b90f06096c024804a8bcf1a2c3d987db15f5046e7f59007081a117408d42478e461e1208dcfeb081a401c7fb82470bce25a460687cb0e9a0c241eb896f10ee3b0c48e840f08222e8c08d81e90da61c8c64786788237091c4b48c0d0f961d1c08d900709cd179e4b48c0d0f961d343a38971128a046c1bd840f081a104480383d709ce1b4c39185ed0bce028c05087848bcf25bc48e86d303d219e433187a31e0e21dc184832b1d8625a4458888d12e225145d185e7104e233472b90330a0e3f2a2f6c9f10fb63d9a2f3c91d0da607a433c86630cca3c1c43b830906563b0c42e8ba3103222e479d8855018a089c7af806305c611e43c284c504ad091e08d835f081e103480383d7061234143e08ee70e521c8c7fb900d08ba091c304876d10222edc3a688690f9637c4273897d12f63424447821504fe0f2429bc13d0bd61fa4127c6671165091e803840d07ae1f04391845d201a3fdc3948ee71a0a046c2078411049e185c7c285ed0fea204441d88690e9a1f2c4bf894512f6223c4be8d0906be401c1848df109ce085413f83c90282031c195824704961a942938782849f401c22e900d1fee0d7c1848641120a055c0a68df109ce1d1c3e5897d12f621dc684888f065608541e4824f0fd9139e1bd835f09ce3bca127c24b03be093c1bd87ab061219043a687cb12f625fc447894507921e0c13f854f10d223cc2f344e78f721f6c778411b881e1034208900707ae0c247fb900d08ba046c4b7896910ee22344588c0d17c60c9c76487cb03be1d345d1886504fe0f240a480af17723c443f586071d8a3e5222eca351d7a28b208dc3d70f821ca46828ee7200e10348068ff7081e0c243358e850fea2034408874d1056215443487cb12fa25ec4bf885d10ee223c5f183270fc2077c40486030fde033c2c184e7116611743338537044e1ddc3bc811b04b540364ce8ebd13493fde4f88ebd13d119ae207840d08220c247e0814d10f221cc61e888d181a0f243e587470e9a1dbc3b58ff704fe))) (q (q (ReplayFast.packedGroup 6 0x300c5b1483d86f623d2404c3091e051dde07c84f90fba071c20683fb0eee20f440488f31216286c4e78959186631bc7d64a1b95a6403c53f49cf8dc21eba485c35f06fa112c0db8a7e91eb0c241eb8f0291e72b0c8078a6e91db00c401a85a4907b404c56248098df615bc3ee8d2f03a600bc0278809036e1e8432f82fb0c3e1874039477789f203e43ee8d2f038e042c1bd804f0eee00c401a89cb135e16940e985fb197234cc682477789f203e43ee8d2f0216013c0e38777183625d468285fb07ae1f043908779107a22562ee889490472c5458887e18d961eba3bcc7dd1a5e15bc37d84dd0cbe1e843cb868b0a8e06bc17a82fb0032081a3bbc4f901f20dec0e383d707f60c243208be31d863b2419381dd03be030406187770fc21de44048f0b0b3e17ec68289690d161ae441148cb962a22562e38b3690470dec1848c0d108e20f42e38b3713fa2ccc52087af0cce208c3f58c991f7920f658a882d8b922c22404c7dd1a5e326c30f83ba8fc32c9c2ee8b068ef31f7469783d70612167c2fd861f0c3a341464d807312de25a417d8c61111a303422682ad0ca609ec3d0879d07921ae43a287af0f9617bc5a247778df632aa0e3c0f909f2071c3eb840d15aa10045f98b028cd70ca460a8f888beb123446544e78c622cc20e3c0f909f2071c5b78401081a0fec27385d514be2b545818a810fba014e0db8397089e0a8c1fc816902ca197c097856f00a517b62b6865e8bcb06dc1cb812e8bbf2bec566900f14f1139e200840d07f6175427343bb8fba326c0da83ba8a6f15dc2f941c796de3a9c0e3450d8c622ce20e3ca5d038d13964ac87ae838f03e427c81c71652100420683fb01f213e42868ad516061f742728a81036e0e5c22782a307f2187c06f865f0cb204a42b381010c7d13961be887b16ba297c08584e48a1b100420683fb100a139e56a8b0315021f7480744e5809e074c24bc5dd162d117617d879c83a715bc5f841c786fa28644e681d318c21ebc37086cb0dae2ca40e3861f00ce273c5b28b5d162e326c75c43bb889a1e4c32f41d392fa1f2c47d83bd07a60f541be840f082219040e98b2908ba1ebc37086d7168e0eec74287f709fa23d42be85e088bb074c4be87cb11f60ef41e983d506fa0c244ac8c6f168e11747de8e85104e13f42c28583019e3edc3f5445d8a5e17e42be8b3883a725f43e588fb077a0df420784110ed2074c3d785dd0d961b5c5a38b29198e0eee2978edf038d074e4be87cb11f60eec1de83d307aa103c2088769061225644ab8c6f168e11747de8e850fee24f427e87a30b0a160c3f581df03a63b5c3aa445d92fa1f2c47d83bd0a5e17d42fd845d0182167c594445d86fa0c2419481e90bba2ca40e3cb5d1eb22c5a07cc4f91436046c54d80f913c228941eb8309038e13943e7901918b2125c4b7896910ee22341e1845d078913964bd8c331a0a180c549445d82f62e8c41b88651eee0cac7a580c7205a0502128cbcb064d071e4f08995144a0f5c1848641038e2a7422e825112f6406462c849712de25a443b888d07860f140bd880f010a20ac4348f7717c60cac1af80af0292033c3db83770fb62a2a22ec995144a0f5c18487cf12fa25ec43b8c33111e34143e08ee707860f140a687290e4624143fa88110bd620ac42788b303a207bc5f1832b023a40ca0e3c995144a190422e81c70f9d125e4f08995144a2254549445d87ae0c244be897b10ee30cc4478d050f823b9c1e183c50e521c8c0a687f510222414415884f0bd622cc0e881ef064a0cac1bf903281f310342008a8715163af407c81c7952218c4549415b8d9e2a5a07cca9d02b603e20a7c1c703dd03e654e8a9b029e0dfc207841113c226545128641151e03e44b78969123a30343e587470e9a2a643fb88f5068612dc22e8a970d9e178424b8a930afa395a24bca9b152e1c8c4f08a250f961d347de88b9132a2a4c3b6860703d6367222ec997144e117475c861f0c3a1cf4039445d9eb20d0e54885c5151903e654e8a9b029e0dfc1eb8d050f823b9c394834315222a4c3e5897f128a25ec469897d18961004207840d082227844ca8a250c122ee4416886d05d21db42be87ad0f06149c29285b50bf204f407c434393c22654512874d0eda2a4a0a7c14f049b2a3c0adc5bb1521053e1eb8309029e25bc43b8c61064a1ebc5cb81dd0d721b6c54b8c651519053e4f08995144a0f5c1848d050f823b9c3908723152e053c3e5897d10ee318419287af03ba3e720a7c7290e9a1dac74287af17963f0208dca1b09f2125c08d84e7029e056c1ba8363201a11740ad835f06ea0dec1b1824d07ae0c241a181e90da61c8c3e0896f123a21dc33f8597065513266478ba28687056c1af837506f60d8c12687ab07ae0c243208ff7068625bc4b8896910ba25144468c0d07860f1480c87cd18b205ec3a38c291746205440c86310aee219447688551166074413f822703ca1cac17185e50dbe132412b434382b60dd41b18ff706be0dec12683d7061219046828ee7112a185430b87f500ca2ee45db883b11b6139431d86390aea2e8c3a782dd203225f44bd897f1a1222cc447894507860f143bb82b90282002c41e86c70f061a9424f804a849b0d0c1268a350ee228821a1c9a51322179c4ce424d8bda0f5c184864104a225ec80c87cd18b209340f486d30e46) (ReplayFast.packedGroup 6 0x2ea44e1896f0dea372c4804f538e8e369a7a6c2e713b13d2635a8765047931c63ed8c709e8f07a436982e7193a22ac2144f438c62317a793c12f0256061c0de4f25819a3c8e23b847117693c6642389689e2318ac6c94f038e7a1cec0394ef38436199c1a580f50fdd3bc61d58edf81c20cda769c70509bd3b2625184a517493b1644287a89d87171c5414eb18b7a2a0a755c56f09b93a5623184b49ccb15f44594e57860e1aec330855912aa086c48c83e117be2ebc350834b1cab0d1c0be84189c3f0f444b64e0b84061a2a6f8c2e70dba1e0a6e5c3e106ea07a464e4d07880e0c1c6838ba89a2b1b4c39182e712f625fc61989451a2a1e1269bcd9918da2502699c04b1e4a2362697c3e5033610c2485c3491216101440a4d158e461f041f183e507a21efc669850301021494293852b0a5224145db8d990afa20d44a189411896234c2fc813f016a16d2669c7c10f7e0f941f185032015327648e8877191f19e4632c7a50649310e1c98391141530a627d8478982b11d42bb90210ced300e101873d0e760cd419c816500e524e65258019002e24e25fcc665061622ca5f8c2111a61230e1f3872f0f8122fe332830b11a912e639186610d761d1c5f887cb09721a7c64e8d3712463424016850718da30cc4a18bdb0f82406c3bd8159052a0194639864511b6130c02544b98e8e2fc43e586bb0cc21c8c25c85311186250c4a0891d186619dc3df845517f222fc2d584a697f3141c45c859308f12fa61c98354924300fc5f448c38e8e2fc43e58531097200fc3e6892103021aec330872320361dec40a87f711ae230c5fc8677178a25c43df85030c8a012a5fcc53108aa1404253862b00952fc63a386bb0cc21c8c4be897b12fe24746848c33128a2f6c33b8c93190a34543df87c120361df414a81c10a0e0acc0ac8bb9102221b442782e9175207b225cc7470d7619843918bf10f9625f44bf891d128a12e433b4bf1893e29043a386bb0e462fc425f877a97e300fc3a386bb0cc21c8c4a18941127e24746198c0d17b619dc64987bf0f821f3414a847302b224845f4cbb917d124863a386bb0e460afc15a8c8512421df25f4c531179706045d1490b86920afc1a5483d81860c34193480987c20ddc43b891d065a0c9406480c30f4a0c2c33c867b0e5a1cbc2368bb48ef31f647b946918b3e16840b48c428bbf1c0c1ddc04d09b5074e36b87ae838f006400d804280a703e427c81c707760fcc3ee83d7081a0fec69781d30bbe21ec0298ad28bbf074c07c84f9038e0eec1f987dd1a5e0f5c20683fb159a014e2ef80531215177e0e981c707760fcc5f4883c83a703e427c83bb07e61f74697840d07f6177c0e98ad300a629fa0e9c5df01f213e40e383bb07e61f7420683fb03a61a4471185d115861de4537469181f213e41f987dd0ade1bec5f88969181a16ec53981b70cbe19740b4862507f21f2c3a08e9483a70df42ef80f909f2071c1dd83f30fba0f5c20683fb0612074c71188090d2225bc43b8c61064e273c0608ac30bca29ba411c1b7025d20261f98ac514e21de61cb81b7089e04bc15187768d230f5c3e0872106fa0fcc20686911836258c4e78ac314de208c1cb81b71e1604bc153877782ca0fe2348cd0507ae17ec1be880883a703e427c83f30fba34bc1eb83090ade2fc44b7887717c60c9c0ee80c103a62b145388397036e113c32f82a302d20fe20e9c6fb03a6122c01785a50d22187c64d45df81f213e40e383bb07e61f7469783d70612042c02787770baa09f460d89750bbe2f2a3bbc0f909f20eec3bb877891e718d464c477987e61f74697810b009e2c9c0e988ca8eef0eec1f987770bba20b23bbc0f909f21f74697810b009e074c6e545df87ae03e427c8d050f8217ec390877887771ddc0e383d7080210341fd80f909f20eec5f485df10f623ca2efcafb0fba177a5f4c3d70612175413e8c1b12ea341450dc60316890eee3bb8401081a0fec07c84f917d20eec479cb010fba286a1ddc401081a0fec07c84f90776174457887dd11e50eee20083bb106316ec57a43bb86fa071c1eb840f081a10441fd80f9061213e45f8896f12d221dc4588c0d1d862f8c193883103ba1f7469786fb0ade1a2c6be83bb1936058c225865d0c4a1f2c5fc839713d228b47ae8ac897f327745108f5d14e92fc627c80f90fba34bc2b783d71a0a1f042fd87210cbe06dc027877897d31ddc0e383d7080203e418484f90216175413e8a5b1602306c02789751a0a1f042fd87210ef22f2e2e98b14921729fc53c887b86fa21ea3bbc1c707ae100407c876909f21ddc7ff89a7146e28d45808af3134a21ec57d890b15e2273c4ac8c3318de34143e08ec917d1242e37d848b1eb217ec30f8d05193625bc348887703ba2f8a3bbc0f909f21f740e383d7080210341fd8777107a177c485887b143520f627c80f9038e0f5c200840f0ed20dec5f8883d17960dec1eb830910f221cc60d8c3d111a25d44b18d050f82142c5fc89c914b22c545ad804903d21b64397825904ba3e3c435886d10c62ee40a68ed307912fe61eb887b139e2c3a5e5c37b13e62d6c2ee8b0e907b20f45e585fb12de34125f8cb2710f62c825e5c37b10ee27cc5ad88f58b922cc241ec56f06f61f741eb86550c4a20f443c887318362f14606897512c61f2c3e087450e421e5c35c86ef0f5e)) (q (ReplayFast.packedGroup 6 0x13d24d1c29d0505266e1b383071b0a1eba294c5291795257631d840b0fa500965ed895d004924c610c8f2f0d4100be0f3802583c22ed200ac1e306160ca2009c39d1b610046012801500260044017899b13760e4c1c889a3126126ee810802f802a004c0088e2b1f0238ac81389bb1ee600bc4df8015002600443dc87b71eba251a7b9ce2b004a00540098011073e40ea775c70717c9182e3058be29c57004400a8013207137be3188eea9afb1e2432d49d38de232024e5c3dd03d60cb24e3c13b07fe060a4e1c6370f9d26ce31c8c98935712e401149a785b21e6a4cfc46d0cc619ea4cbc2d908511fe607487f893271254604498f88162eea489c6310f9d05d60b981750f9d00d6164830280630b4c11f402f8026004400a8035139600c448989d3005e35f43808901023623f2019c2e707c2369a018c025006200cc1c9833891f310a43e0806b986622a201ac015002600444a3898f006a00cc3478721002a004c008806b120223e48188def0f5d263e01980150026004401883cd0676244c4a383d711f926261cb81b7088d23e61af837d204101ae00a8013002201ac4a68015002600444d98a130b9223e44c9406b8026004400a802500d60e6c4d1406b806a00cc03586fd0d1901ae0098011002a108c0358703135617144a848ed90a6088a0bbc2bf02ed072e0e581c1064905de1598428822b02b45da402f806a00cc7b940258022004c00a899f004a0c3c47e402582ee269c4cf8015002600448238025005e266c1af8e2a804b00bc4cd8177134e00c400a8013002200cc08a887f110622044428c6d11be249c4558963132e272c19c833b07520eac1e68901122210ac21482db05ce0b840ca81a10336271c4dd89c30fae23b463c890f1f3a26fc3309039131e262401286a30d4214cc5d18bb908ee3e2433b81e10a1615e408c85989f3b00d401986f90d19265e0188033005e266c19c8015002600443d79045132e0e9c4d1c9a3122104564cf8015002600441a48115115631847d08931005e266c01880150026004401983391f3a264c1d389010f5e411636b9031137d3e764cf8015002600447ce4fa1933e0d24017899b00620054009801100660ce41d58fa0a07f180c3e14115933e0d24017899b02ee269c018803306760f3408a49c3805e266c0bb89a7133e00c400a8013002200cc19c833b07520f34480842904360b9c4e189c71fcb1f5c63c4f1787ba0c94147c28f085135c642681ee935f14c434f44c9915230cc665402f80220054009895113a6414400a8013002240fc4c9904d208a0ecc4808d71135e15d44cf830702ee269c1b08407128e41543e68c591b22132401783468993263c4c48ba311ee0f84012887f110230cc63788d511562ea43e183250992413c3b782970c2a1cc2017c0150026004481f8993208a0ecc480899f0436270c108898f131205dc4d3840720aa31646c8808512762e8c3e6874507c20c1c1b08031005e41240938193085622ac454887718663c5c3aa8ba90d621ca47f2505587c2101c183836112fa260c43b88810ffe0c941a39053848a413a7cbc6030c623e5c6655051802a004c008903f1326413482283b31202267c1838177134e0d8420182db042e0d1c44088ab209e251a688c6311a21413e1f08428a09b35c44d78015002600442dd8930a0970c1c1b0840501ee0d227abc1e51ead3c5e1ef8f1699a30d841fe8cd0a093267c1838177134e0d8400a8013002203a41a4904787fa23f2822c031005e0044095812f2087061c08450418f9e316440f503f8022004c00a89b3006a00c42de85a1129d40f638383b4a07724442de8950a07335c44a750378fb21c143dd50358bc61f02819c759047a1ac2818c03500661ae4346502f8a5e17e2816c415069205fc3e750298e5a3c1c809c5070f7d3f2e057813e930f0f9c4c34cb9882a03bc1a449a38b92254247cc3ad2051226e1f687f5113523b601a802f0d723e3c65c41778022004c00a89471346267c47c8177133623b480989ca91db267c0bb88ed13353e1630a87be91db00c400a8013002200cc19c8d7107463e144d7417793a61034187898f131200941eb8fcb02ee0c9c4398877181a2ebc446896f0f9a38bc62c83491bca0f147df8d050f8205fc40a850b029a2eda0bbc3d7081a0c3c4c7898911da3414400896f12d22204606888d069238bc62c83c5015a04440bb85ad1cd523b600a8013002217ec2ca88ed129d40a6018802f10453f2e018802f06be0d947e548f993a6268c4cf840d002a004c00889bb2052244c7cd88f8a05300c400a8013002200cc809833912620e8c2ed8910a04f16dc4d950258fea226c1f55013806200cc8094c4584360dc462289faa04338ac4cd5013874a0ce2807c2cb060137862088de0a01b1d3431c87d2822b04542155007885e05442144ff78e9a18b43e54ff18e8a1f4a7f5c2df1bca1df27edc22f08360d6a7e8c1b714253f2e41189929f6f07ac1ee83249f5b104c6f287cc9f4324447cec0f312a104560c980e9006200bc08a812713253e5620383469f1f15bc26f4f878dae07a45e6cbcd0f5d3e162ea89109f0324c42dd89509ee71cd43474f6f8d6a1d8411e4f678cc619943f4406b80d600bc019827504f20b1c181466b83d219aa7afc3b30f6d3d7635c8015002600443ed87d7134e274c01184b90e46) (ReplayFast.packedGroup 6 0x2ba43918ae49e6b0dac1fe8f348023019c00b80109c8719847214d618cc23582852cb4d0b9e29ea721c69f0d821aec54d4dd59baa390c58f4ffd93be31d47fe509780ce006400d8017128d420625a849389b6137428a8492a0bf06345e84fdb809a09e27dac04d04ed3e1e16a8a3a9e8f173c5344f398b9e29ca51dc0671475014e18c80528237090c08d4f1188463c420d1c31903453b961b590809a67028c69940538486014a76bc3751e8d00be015802e988b1b2c6224ec9807e3b2207cc31901f138f601e8ed69a0f0d846834e2b86fa3e1a6ffc9c11dc917d639f85f49abf1b8471e4d4d8d823ed2294c0a30a51320e1ca8fda9853115c6144c7d851a37fa4d1c2cd1e71075e0eb89a294b7136c29d84de921f019c00c80170036243a4a6c0670032005c00d894c93ff320c0338017003600644ff4a4f953a08cc5b14a4b80ce31f251dc0191c55276e1cf89b6810f1034726406793b628ec0438a4f20be292c0338a5b1a9a357a82ec3e1177b0d845de4dfb864a0cb418680ce9b97030c1944db1a02e42926c2c6f917d536061eb90349acf032c1b283269abb0f447a64d5381c235261d3833899fb0f846934cfb87ae1f02678c4071eb9307e1088c1e94c71f647524087810e298a674c3d1210a01ac7a64cd983ae0822647c3e11b9631ae4b787c098932f146244bcb84560d5252fc01d01cd295e1fe8ce894a70e9c0708df8948731b46378c8e947f1c8c5e54a37885610c415a82ea946700740ea8d80945f0c1c1a5493d8cca070433c4757927a1d5a515ccd90445289e3a987cd057e02aa043c087212d288e1a58c6b04b1021e0438a3b13b7417c6c28a4a931b0c1c6fd408799fa28fc0438a531ace4172043c087146e417c52589e314860ec42e18a22814b34743e6409b8c1a1efa043c09b010e029484b495b98de0cb2052d05f1496290c2df85c30b6e28ec5118a3f073e278c5298d671a91022e14982990861022614882ea810f026c05286b9010e296c36b86bd0d9e289c5298a570eb23202043c09b014a290c82f8a4b0c561ae404480870116256c64f8e8d0f9625ec52f8c33131a2ea24add05f149602945218a530d761afc6ae8a568157198435040a59466417c5258a2b14a619840338a5b148618ac3e9897d1306247468487ff0b7e1a7c24a8a3b20be290c5298661149602ac0528cfb147e359c52b89db09ae1c2c2358a270cf60b9c0f48f6912b528ae04d8a2b144e33c484b4a2b8136429c4be897b12fe318461989450fc6296c52f898d175236645158a5713af0e4c7e6498d8e46295c3768d5292ef075410447e38706074a054c727176d029e20386610d82086c6c486a0813728bc6d88a2706d2101c82f8a4b084602ac0548a5f215a42bc3918a5721661e6c3ce86b90fc61bb43d8870514a628ec330821b12ee1d443a9809b12fa42d204dc40713ae029c052809b131a22046848f95069a1a8c188831301d2126409687ef144603bc40c49778dda25dc52950af810e0224045905f149642bc51750ad94be28bc390905f1496021c044808b215942d66518a42a1671d143ac87cd14a625f433086c12163086c49250af94be42b652385ff185a42a2855c27904ee075410650a98c52317a853d05f214e292a67dd05f19f5357651d8d671ab936c66d89096a14f1f4c3158a4299fb417c67e50a58e9e1e0a6d8d05f149636c482f8a4b0e161ee41d98a230b86290a851c721179142860a9842aa13f0f841838326a13b18243038bb8a1370f9484cc6170f85425e0338a5aa12b11ac2cc5093873e1ee20e3c2df038d424637387b4a11f1d3c20987cca11b032c196508b872a366a844c1fd0675060e2058182a10f1b7c613c0490702309a842c3d10f81420e1f18428a103101c5e1507f8dd62e6283ec2e7086141ee149842880cf019c521507991b2156a83bc72320e619da83ac06b085525de6c48976a0e72f144b887bea0e30d8c4aa506f91aa41b643f8bc2a0d715f47308912a0d3104c3a787d2a0cf04bc09680bd021141960f4906080cf02ac053808701161704525863f00ce195a831c0e10b3d418633d87a50651417e03380ab014e021c045905e9d2b137474a84dea0bf18fc32b505d94ae12e452f505b871a0cda82cc3d1157d415e17e8798a0a3260c3ff842880630d64018835681cb007c0724fc587fa0c3c4ec8fc50785412619c833502ca4122826c339066a1a2c34681650a3a41261558072927b1fdc49e5017856a405a823c6f5182d41163df87c30e520f6c5db503b87520eac02750398ce61cc2818c51f02d201ca776c5831dd939662fc85f102f2053472c5027923a21dc632867aa04315bc32a4fa184621ac2671c72d19c5252e5178019002e006c4a546498c92190c3e1464992ea1ffc3244f9d8f9a31640ba82b7174535de5818aed1aee2b527c0c56f0fba197a7b9c02d005619fa7b0c67318c9244651180190036005c4884f5d860e0d841a34f159e060d1c1a4821b01e629ea781cb331ec22b7a0e3c2e51775004600881c69caf00447814c038022300a348c0110d2138ae0088f14811f0044047408d80220232021c011008502460088090808b004402240478022011a4ffc01113fd326e0088c9a9bd700446f54d81802236025ebc01117ad01ce00880729b6328ec6c2c5bf14852f2e1b18e56937f18c43e549bb8a22))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1e88aa697632bb456a8b6516de2ec454f51f795ca30fc57d51f5848a0cda8afc2d722bd47ce04b84209d0f3a1c5a951f195a22a6c57f9055156d28fe51f8b6ca3df2cec8f6c5c9150547ae1b687aea38b2d6c5b88b6f238a2d8a8f4cacd06e629e28f3c1cb02ed45b6184916ca3cb25448e3c5bb129d46d65758b71236a2a726edd1c71bb5476e8ed8b2aa3c72b9c3a38ae8a3c32bb45b98a9f02362aea781cac71e062a428efc2450675477656f80f91559476e58c85b91675476606b80bea3af2b7c8eac5c914d5474e18483cf07892fde5fb89a0a15b42b455251d195ae0d9c55e51cf871a27aa8e6c7d917e546e68dc8fe8a397118c2594ed787c23b5a8e4c01700452e3e2e58b2e97032e04569836116012e065c08b8ea38f16ec2e88b08a38b12e45b451c3965216ec59c51c180de01c41fb51bf95f60f8455951bd83f20ab28ddc2e715f546e67598fb0a36f44cc3d7519d95221f8c57a519b8f9e1f348cd8747233946d608d8ab8a3671f743ce51b1a30a2caa8d7d1ad09f22bb28d6c4f915de2b9457384b915d146ae8d280e303f201ca8d4cb87162a2cdc2df8b50992f0c2464b51a7825604b40af80e6a34b09148d1c38d066946861d18edea33f0ea4896519d969a18ac5994a3f94c228745508b5f16ce2af451f8ad6a3372db459a862b169d46665b0849f1625465e59b862b16a12df65be8b5a9e733ce48cb8a710b862c7a8cbc5b7232b16f453b4f39965e3ce458d5193860e2eca8c8c515091d140e2818904a31f2e9c1a349ab935624228c6cb650c062d028c5c06f00e20fe28c4c12f1bfa388a8c3c1e906ea096286dc7dd21b546162dd8b3aa2bb00648ae45ed8fba17b28c1c41b089d460617e86f104ed45fe23e84d90a1e11a278bc073048a3c5a8bec1f5218d45ee2b7865ca2f329a42e48ac6a2c708b48b1517783fe0cf20ccc199085d45d637586b09cf304dc73c517387063b328b8c173189d45be37490f4a2db0f5c67d916b9f520f128b4c2f104dd459e080835aa2cb0f8421551638dd61ad28b0c233072a1bc482f908aa2bf0b243ce515d802e006c48b428f851e0b8412e5159a2b20d628adc41d14960e3420d801106b1456635b87650ec600428abc84d101945561c78d9aa2a706545dd515185ce369a4a8c01b002e00644a8514f871e21428a6c6dd1531452e13b827505420c0a8a4c073091a16728a3cc331b794516358823b13fd450e1508300a28343ec2cf513f83fa0ce289ece23025944ee3ae82f30f3544e61d681b702513c5e06e833690a308cc1ac46998b762cc2122c3f107de01ca0bbc3e102ee10a41928f17048a089442881ee822b101c34c866702293ee61f088ab12de25f4827842b1752332c1498f9d02a63ee263ac42918ea0c9289bc70b073a1ee289ac38f209144ce8998a6d06da29a2899c38506e62b0208ac3e106c20c1c3e6897d12f6260c43b888118661ffc1a3834919962ea478b83270396055c2858114a26307dc346512f8c3e37aa896c1f506693a5e3588e970d6944ae3ed87b6a13b159c706476d92b2255c6198c0d203242743b6874d0c6a1f2a3b6c4111dce1db440a9044a13b255c606901912b230cc77387cf18b218dc40a8ba3213a41120e4c3fd039144a637489fea24f03042d2512588d616921dbc335076e0cea891ca9107062bd2890c49f0c622c2a663c7cd18b2331a83dc29920f50a3e14a828ea23f0da418882131f29447688e8a970d962d5a88ec6bd0dae2a62818cb5d0dae2a7a033c067206140ee033903aa093019c824504d80ce413272bc0671cad300e0338c028d23019c348401980ce006200bc067002d006e033801a9937019c64d4deb80ce37aa5ebc06717ad013e033804e80a3019c0284bd180ce2f42039c06700e5446e14c9024a2331bbc3af84af0d65445e5a3891316e5445633086bd0ced444e0b08edea2230de45cd510f854e0832886c3771079442e154833a9efb019c00d8f7ca213019c1018e0b0d1a1474824510796da101c57f41c986da07243d75105854e05a41fb510385560aa419e510180d6421287fc0dd07460cda87ec3fd039135f63c38d7c9eff019c00d8f7ea0bf019c1ac86b520be1ac26d1cda30ef543ee033861d0c3e01ca3e9c7d31a1602aa87cc4070fa52f363678bcc91fb019c00c8017003623f287bc2cf050543d6033848b1eb21a243468d6b0a3e0aa403950f38b7e2ac2878c21b0d9a1a8a708c3af1c2143be2a0846709e943b60498097096643ae00f8104a1d319643c88656a1cf1b9435850e58c061efa871c6e90d613ed63848fb4a1c31f7482b485190a2212286fcaa90b8a2ab286ec3e305ca10a286dc1b70cb92ffe4318bb68393258c3ff8957175e25644478c3307a20c3c61f90851dce39341e283c30a1605345db817703922ffa7e5c5f70be205ec7e547a18e121e82136c06704da013a86cc97b1759435e206830f069d435607e808ca1a713e455250d18f7e246c62f50cf89722ada866c29b05fd432e1178cc0833306642a850c99a7e246c84250c7845a09d2862c23b0d61430e20690c191aa25ec3ea50bf8a8a292a85ec7db1561073e0e7827ea17718ec3e7817d0b6942e684290b792363fa285acc0d11621f3c3e585f1058614bc66350b3954a0c3c5514cdd86c23372857cf190f7d42b657281e91511387670e8a86a14f) (q (ReplayFast.packedGroup 6 0x2bf41bc8ab4a6ff0e9c06e81b31bf14df62fd9062a6f712e45a753798b9229e29bbca7b0b922cca9bac5bb164545a62ea8a7a845308a48b4537386f2299a946cb6b16064a34576415f82be058419b5371964a12e4594536f966a12e459c536d89c214829b5c0b3019d46f617d91bca6d346145b8481b8946206a0c5c19103154d9e18490c0a6cb0c244234939803624e277ccc6d18de3be446a5363874207fc1375361916615d459b535f879e0de4214535d95be0c24556535b82a628da9accb0f0b8a2cc29abcaa51fd22a9a9aac1e31f054ce67c69338a6a70bf41d087dd048a11229a8c6110e5a1efa7c6c72f1f194d3e4618bb6a69b1f74610534b83e60a041565349875a06dc228534781a635229a2c16700e54d0e2cb8328a68325bc7dc898f8812263a99fc751094a1a7a99ecd4d173e4cca8dec28123793dfe00b8f7ea67713e457153399f8e3a122adc8d70ab54cde51e93358b76290215acf2f0f9a0ad415f8254a6671cbc1f187c0a66318b43178ba31772184c1f287c2a65f08643a980aaa65b142c33b532b92c61ffc4ac8c3307ca42843e15013986631b4396901322294ca601f803d0d45420e1709082a64f16ec590509987d2426266cc29d19b1263e84d898ea64b11dc3968676a6471f740db917aa64322f423c4ee98ea23ba23cac7dd071a15b43ca8567048a456c224531fa2b60d5a89ad135238249aa98ec383070a2992915d22b15494c6e5688a8722e62b0298ccae9175a2b4298bc5bb16554c5630b8615176d45461e891509807080c601868ea62703fc021481f948227f440f53118b762b72341c6830e764122987c747159d4c36333869ea61716ec90350a398de30cc67d90a317c54c26554836715854c1e5558367158923460ab88d0a60b0f5c18483c29de719a4779530386fa0e1c53343b984320ee25e4cbc90651066e0cd8bbaa603171459c52ff8f9e1f2c95e874725754b2e9658b70a5fb22047ae52fb962e127c59c45618ac21e7297ccc2d0f994bde1d18f169efb005c7be52f58032006c00b89510b8a2452979c81510d60bb2978c45d00e5464e1b89192a5df415465152ed958e16ec56252eb96020f8455c4e339c663cca974cb7115d64a3c58052e7951e086c5624fe19fc22d4a8cad195165d4b9656d8a8d16222b0c6bd8af0a5c72b6c970d29d15bd4b7e58885d116454b768e18b6ea5b72c9459a85bd14f94b6696a92d79612174c53952d58b7216f453752d3961e2c842e98a78a5a30e3c19b52cf86e22b12966caab03d22a3a965cad3080e2c02964cafb18be2b325c6cb8d06da0dc4545453d8a7a15243ce52c78b6e2c92962ce530f5d4b0e2a285490d6d4b0658c92bf9d862cea910d221153d4af68838ad0a5772bf42038acea5234a4459252b983ba19fa95bcb23256b16ec59952b39622171459952b1811e024404689aaa55f2d945ae8b6b153e2c0c56a8747014d4ab625c8ae4a5374a6c5b952ab84760d52954d0b315da2d945b58a9f15762b54821821b0e8e2eb41b18d0ea54f03e455b8ab5150a299c551821b0e8e0dbc952c40d1a1e2eb2951c5bf15c5495e589925716694a862e38a66a53f2ad45428aa712da2a8a94ec5c714d54a6e5778b6716da2a845828e1f15ad4a665a992979672170c540529596ae2a6457e89df156933a63918ce8a5272c4c5a785bf16692f1e1738d20971f2f1c5848b8f16354a465b5860d169d42de85b8c3ea51f30fc48d8d3ea51b1d1c69f528ba4f62b72418c83115e535ee10d8d7aa5131f0c8fc8aa519962b62930d1f924c22a92943c10100214a167598d3ea5072b6c940c5c515bd49fe7f48f2b0f9549f658c85c5167549ee2dd8adea45734fc553412386aa048c1ae482da4562254416527982a610c293bcae901f22ada799cf3315dd49d6573840115f9465e8cb8b70a497492c3e55273962a2cdc2e38a7ea4e301cc937c0df228149b655e837916093cae7958afea4d70e3c19a526985460fe2933c03d0d4949961e1926382f2050292bc5c714f90a4e3c182930ef547f692b8db3a3fa36ca83ecafd20fa2a627c1c3c91f060f12930c3e115b13c0e56f8ac715ea0ff4781525f95d62a745b18b691602387c569525d9102224292dd15703d946ee8dd8a96a4b30c3c569425184a21eba92bcb37164e16f453f40bd817a010a92ad24f24a72ab4928c5c914cd493e1b3837f14d149365728bad1599492e925874715a238bc574524b95ce38bc567524983e609ba4d5c017212e243c00c89ab22b9491e56585c1158d49160f981daa487049c09583ad037949060498766a47f2ba46828ab6a47b1c8c67d523b83fe0cd291cc5c5163148de56684b915a148d625c8afea4672b642038abea46306bc7c0522f87ae0f22859cd6d216548b62068ac4a45729cc914c5c514dd489e3b082f52365410e576840d15a927be09789ef208604aa912cae508022bea911caed08022c0a910c1e915752ec65768b6f153e2b54581837107fa2ec290fc3a5066d487656683671565486e37e8709092148660c68010a42f13e490acae324272b6c908c5bf15bd483e8ee8b3aa41b2bac6828ab897670dc45d9520b89f22bba904cc3f15e93f8e7f18b28a40f2b7459580f9155548160b38169067547ce04a91f2a4070e3c19c5201869247fe56f80f314d547f62ea85bb14e547ee1c88338a3f3) (ReplayFast.packedGroup 6 0x4fcc5ab54b7879a52d63e794b392361f026ddcdbb1a0d52c656392d5158952be0108ed0a95b2b945738aef15d212e457654ab876206dc8335415a82a2ca2a33d4671665359e1838d66a95329ec53e84b914f148d691a8afca94f05d421554a58d1a0aa434454a395ea16e457854a195ae48dc567549f860e0d842f1549d958a526e2de8a68a933509459c523f876637f2507ca0f247d433e55a8abd1576433c55953b1a40e13e49d8933aa92f26f45048a4d177552561d78dfca927090413b549185e6523e1178276a91b34346c9548b95c62be45658d7b152952265768b03153e35ec56a548787c22f629ffc30727fd521626e84db0a2a15ca70fd3ab0ef6155c70f8b52a7534ea457454638e020ea4a314c4197ce292c6205439a8722d8454c86df1621520e1ce8daea9030d841b48a8499af0d8466b547f808601141ac4d0f9a1e1f322f1c5e30f8551f61d889b6a6e30ea4385914a9b434dc4591473f8e7e3682a3dc06d040a2f5a69bcd37171d51e670b8b18a8ef2c644ed8ad6a61b128c9865475873a37f2a39c6f91ed504561838361022a500aa38c307116551be5478375158a4b9c1838f949a6f276c79c49318e8e34dc393872505ce0dd435d8661123a2174684867b1262254c99f821508aa11e445b88bd102a1fa4032840b061a0f7c63a4d379a6e1562a36c70b27f5500e183840706c2500aa35c39f08f551a658d8b1f15e62ca45628b2b1946246c6655467a6de2cc291bd23715a94dc69b88b2aa46b48d457d4e63861e398aa32c7032211518e101942d28c309e413a82c70481517e1d287b8a8bb16dc9bd545ba8a23ce2a2cc3a91bf93f7e7ef8b52a8af1f7417a87350eba1e626e3c3af1b8d045608a8f94a83f1c1ca0f5455a5aa2cc2a29c97b1fd151461d89036a89f16dc4a8544d923638ba48ac0170036006448a544b86ee29a2740c3b31b5d2ef61b08bbd064e078c74054498a3215caa23c2f704023f6a700c56f1c0151165db880d0fd22134063832706560dd40f74ee98d823ba29ffc3e127fd00963608024a08b3b9c8225243809a490a87fc3f121fd463e1a480f701ea463a012cf73004934ce7b98d329e3f406c78f4cd38146334aa00c4072801045601e81149f3b02847ce4d9d9ee63672935c38d24d5259e1b089669a431aec69042b38d760aca979c0a125e526ae00d89aaa31326dc8c4541d8d7a289a08dc31902350876334821ca65f1b049974d818612360266ec30719b94d8e17b9362a45f0c249174b81884650724ddc319170120b63d5882c88cb11944dd40678556019a7edc3ad1fb5510e04f80a1086108763a5821d0d4151063a48ba2a87f02bc7c14c2f985e3322a1ecb1b15e629c466f8ac4a877503456e4dbb9b762c6a935c20324d6110413c5439a8721b343628a9aa8732c4c3638a8ca86f50b4101827904ea0bc412054358fb61eeaa19cb1b286329c42e38b06a85f080c9354ce18b023382a16c1fd209950ae1cc87b8a8534f9459c54138e8e10343e6897b111e30cc4be83d71002185c30a9412a84f173c5715425962e171c54054238b5e1a92a10c5bd14cd504e4c38cfb176e20d44319412a83f0ecc3dd541188025042a0ed40706d6299aa0dc3ab136d50661d989b6a82f21f466f54158b722c5aa00c30f06c25002752c7db1d49504e440830f1b2e22cc1e18f9118fa088486b541187a20c249ff4cdf861e0dac66f540fa5aa2ccaa06cadf0b7a29aaa05cb310b7a29e2a04c66110fe220c44088d5124e25f42bf8581267e32246c88ba6a80f0d841b28a6ca80b2bd42de8a6ca6f72d4c5a58b4d26f62d529b8d3711641500e4598fb8a8033ee44408cdca7ff0ddc0658c8d991a3ee29fec2a700e54fee1d987b8a7f3008410653f795e2174c53653f586f62a0a9f9c6cd152d4f8e9f18aaca7e313e457353c589f24f1456f53ef8b722cd29f6c91d17b54fae38080f8a7834f0458853e986c60dec534496792ce3d729f3c011002e469a9f2c5bd15014f8e2dc8aa8a7c316fc5a953df8b7e2aa29eec5bf16a94f6e93b8b6ca7b303e455953d796d61d1c5b953d596b21d1c5af5241812a49029e9c5b916714f469ce8a80a79f147c3a150718e4641c29e6cb2b1d633ac459d53cb840a3c3270fca951596387c57c51c9803247229e4c2a105460cea6d1cda30f7d4f1e9568aeea727005c9c953c58b6e2b8a9e1c1dd01820ce2956d2ad15d14f062dc8b3293df03841d589eea77f34341a653bd8bb229ca9ddc5c714c94ee60ea8044a76f16e456d53b58b6e2c229d9cae32763172c56d522da45a2b729d7c36315714eb61b7834aa2d70c3c1e8908507fa45aa690c2df0e9634822aac4790aaa1e129d5cae9151233cc56c53a996c22bfc5688d7b1535480e1019202a65b141c99653a79566198455a53a5929a0ff44a553a38366195a38ec71d03b5409651890249a5734ac05553a18312063409651f7a3ee1efc3e190a70e460f4457f433d874207d419e51f5874247d29cfc2f7088d4e7659485bd16714e669cc8b62a7372b749738e4d158941c618783d720e14e666bd8ad2a72f0df44f9539581ee3b229c9c0190036242232dc1b50cb54e461d6844ea71f47e43e0538d987e2b7a159c927128a1d2c05582b30ef94e2e0b881a4a7132a941bf8a6a9d3339c474c5387854e0a8c137538595564e0e2dd8aaca703))) (q (q (ReplayFast.packedGroup 6 0x6ac02683ad0256038437b958f2b72006c24942cd9b8a3a5426d94850a2a54c4039422981fa01341d6812b01c2321c6e280fd1b7e01341d6812b01a62efc22281ab0452011c25684670036320c1788e9528c209dc0ff8f87059a01cc28c871e888b11145df804d0dee12bc26e855d00e607fc17b8fda888b025c07e8dbf03560eb402690810e1644dc70b953b088a467ca49508181fa01341d6812b01c2321c5bd422983ea08a400c4bbf875a0374529c1b11bf111f69b1807281ff12ac26b40fd81fa03842d090630a3647d207ec0ff0e161c0c38480fd1b4247141a9c5bb2b6904862bb8575165903fe07e83ad009a03fc04a8101035650dc529812100424202090c0ff075a06ac6fc804d01fa037404a8e95020251840ff80730ad2294c62d8b7a81ff03f41d6804d024237e48bb81b70362316c1a98011095614ecad984df003a03fca3081ff177e01ca1a9d17701fa0eb402682f11fb609dc0fa822f2b59048607e83ad009a034c06e81212b6202f41a984db0956004408482f1291d0d4e05e847d048a01cc17b835281fb0eb402686f72b7203f400884af22ee1374069853f1902042207ec6f7075a01348be80fd031a06ac0468df9095a037426e84db0a2a09149cf8072ab7308c4178827686a756dc13b844706a60902adbc09701260bc413b8a4b088d45de1d6804d1bf2137426d81b10a2a09148bb8072ab5b090404b80932b5956d6a338b3aab67010cad8c1092b5f07d41158274ab5b12d400f81089b8703f40d58dc2a2ff12b48bf55ab9b3608cc82f4dcb86fe0c346e555a98dd21a222a4c53f0a921972960d2c1091635aa960d5a32581569e0718393193e0ce419b868502d21692ad2c3a51c81568e91f8e232227038c1d59113025d56862e38b3aab3f15dc5a4559d8766380aacdc5c3150556666c9891b251113261f082e7099210a2829c3e1080e332c7dc897510ee22043ff832520a63e52acbc377080e3b94acac8811f71564e5708cfb155d56465758d81157105c60b981710691563e375952aab1b5584593558b86d629faac4c2050d15561e18987e8a393006c8e455859c1628a2ac1c1411f0505be3758e0a828f05bc0a38c4eab0316ec5cd8b32aaff2a2c1c38a6c9f0b1ca47c24cd399a63592abec2e7042e313c217557b8ff60d1aabcc5bb2ad155de8fc8aa4a72306ac9c855759ce62e3a035cb2915ba2b145928a8f07a2357403587c4aae71bd467755718dca1abaa45d48b169955be0a081c307914c567739315208955b67ed956b83aa0902ab4cac706ce2ab2ab3cad106ce2adaab2c141079106668038198aac708cc8ba55478b7627f2a92c6db0dba2a32712c15b16d2551c5ac415b9c4a056c54e5523aa462da45ac86d51625548ea9295231629558658a847516b5557e5718acb07fa2be2a92c6cf2a4955765eb820100e52e2e1b68b8a83db212c0f654cb8dce532aaadc449089e0914155816107f15566a978b110daa2d5a8c7c3cf10f52e9e2c087a706da2e9c8c75557aa662c4436d8b60aaab0bec3cc5553a23a1ebaaa8c04d024d553e118804d04e5553664d8d42aa970e6c0269490a02b28a480a8a24aa93013474a55478dae2a6aaa2ca9f0e462a6a885c0672215550e5ae8c8b16c92e0e4dd8b83157144c63819130aa831ba4a524dbf875a36faa9fc1fd0d1d306660c87aeaa5354a4573553d895a11a2a9dc43d0886419aa9cc2c503ad338667088d4aa6f20547e45263a4c60f22a9ad52f0d921b2c39a8e0b151954ce36186c916252e9e2028ba6aa630be40ff827883f707ec345552f8d7a1b24587552d85f209e4154879aaa570e9c8845529956a0f5c5b25269889649a4227552796ba2aec7158a9eaa4b1b6c58755238da22d6a12fc2f7088e097c156552196d62a7c6798b02a3a72bb48e98b02aa3f11cc5dd551d8daa1b5c546551b87c209420cfc19f0855505e5b5941715fd3ff65818a9f16ba2bb47fe8aba9d173a2c046551986ea2992a4fc3e1293d545e2e18910aa2b247462a55138b7e29caa88c5c716254e96369907691fb4e9447e550f8b8e29b2a86c5c314d9542e5978a772a13171c58655079efe252c4b688fcaa0b16fc56d550381aa1682a80cac329ff16fc56354fd8b862b1aa7dcadf29f3170c53554f78b7e29baa7acac30b8e2b1aa0bca7d15a22d3c59a8ae91e6b505c79a54f3922a16fc49c54f1869221f48b25295a52a2b9a7d0c7651f41081e5ea8ed1040e01c424754ef84660e74a76d05f1b3553ae56d8ae90dbe2a22a74d40515e5539e1d589e2837b057c0de54e5a37610a2a71c7d917f953864408cd69a3b34743e554df9fba3ce2a6ecb03080e2b52a6dcb6d16be1b4458c54d98fca1eca165c2cb058e1ac2168c2cd05a21ac2a6bcb3b157a2b5c4c68a82a9ab3a943ed84dd1b8e013aa69c6ad0f35534682a87cc808b011402386b492cf0b9c4b354cf95660c1c5665469a8d22aaaa66c4071a1d3ca67948af8a9971ad47c386ae8a871d8c4ff45418a86150435754c98d62151c35a544b9702512aa63c7d7283d469e02683b3234d5316a548a80a9871b1c67954c196ce2db45828ad7157a2a841f082e70436259aa5fcb6516e62c0c56a8abb153e4f5ca408307297b086c687549da93a2b1a730c3071cc15086a108aaca977086ca5cc7471a1d4fce65393f3161d373e6e78c9aa7e7) (ReplayFast.packedGroup 6 0x317c759842e9d57006400b801b0082011c480894f12a216dc49c85b9122a389c01185bd1222469c1af83b1073e0eac1d9894d12963a347bf830705ce3aac37f86f31212243c0f4821b0cc2095477c885a9d57240400c801b002e253c4a885bd12220e7c4a583ab1d1a0c1c1d98f7f076225341af8041008e16e448a84931e92243c523821b1a224572713c7051d552f1606f81b3024d284e2b48e2692033df44808019002e006c5e28023234e011c020801112a24bd450985bb0b92253c48891c71d1a41943d791e5036e25647bf812d024e31b463783970182037c4a58fd1060e135c194856903ba07a40398f0d2725471e00d8019002e418c07085fb0b42425c2458ba1121141964a68f7d12a2006400d80170b76253c97a8901178a008c8d387af12b230cc83289091756425a832cf59212e17ec6654fd188d6122c83289089203006400d8017008200441af8901129a0de41c28e8d122204ac4a880e1238d240600c801b002e3f4448091e58036006400b80410022254450985c9190e24427e8c35f0032006c00b804100220e1c4888fd102592f167be80190036005c8f28f7d2926513c7be801b0032005c50980190036005c0238041178a4bd45e9c56f09ad2f165e289110b9225425e2c90f178a11ac8d380190036005c02080110bf618742cd921b212e049c0958f7f036e0d7c97a894d0df624243d78c3712b20f341f08c6d1d1a2f4c7c44bc588d6006c00c801720c63a3497a86fb0e1224247bf837d03d23e245e2895f29dd513e7be92f51efa006400d8017008e010426e856f1425469e00c801b002e011c02086b92a62243c8d38f7d0d7a1b2436194d2a34f54c448786b90032006c00b804700820044a2780230d761b143639393122a240426d91370916518c4a791a7122216f44a8544faa76245400c801b002e011c02086b9289e54c448789090d82240426e856f12722544a369516a89f54ec48a80190036005c02386b9008213742b7893909b6122ca27894eaa7754c4487801b0032005c366890112a216fc2e38939298e2442a98c6b90036005c00c8044a9df1ebc35c80190036005c023804117361af436494d3a3924e4c48a84db09ba122c2b7894f0b9a24e2a49c0190036005c023804125ea284c2b786ef09b9351631887471a8a1f2aa47c7b70f721c1c3f25485aad609e2a30c1690c45228630e88a0a86f2cac3068b729aef35dc576830f15a944068808e469e933d24748525b809a1e243c584df0d0e3f6a0dcce95012a392432a865d02c606e2485cbb71216100c1838311069a085c92d50338fb6371a61bcc370f5d2e7e3df8b9f1e0d31ae64e8c6a9daf1c8c76b4beb9fca2fac5aa8beb16762fac7e683ab2b352fae8198e4f20663f341c983ab17d6361ea7e8a6897d73f341c983ab06be1bb45f58d9312fa22043ac86b1042238cc6c3536380da1882963c969181a364a7e1cfc316e5446688c8010a4672be45658a7719be2b8a71dce3b16e547665978b390bfe2cb282ccb2d0b8629d2819c6ed258d3dbea738b8e9e673f9479994e71e713cce7f28b8e9b572b0482c8ad4824336ac0908b1a9c673ccc71992329b0f39348ff834c8f0f180c97c42d39592101c57b415d82ba07f4787415d8dda327c0ae8d870dda55c43c382d29b5704846d54d8788c651ca6bacb030c062bca16dc2db167132f67198e4c89eb0b2c65e42d39ede55c20aec6ed008a51640ae809305a635d4081903285a7057404a86ed28f6326c0398689091212cc62b415d8dda0114a2c947b17d60b4c27a815d193601cc34484892396361c04b82fe89eb1ac4a648761002d0b4eab8875f29950576376804500de5164356815d072608f404b82d109ea1cd438f415d8d5a035ca2c86ed28f62fac19b815d017e4764a0d89ff020e0b4c95551d98966025c17f87351b0d35d60a191d88f0f35d43c38e0aa58f1ecc3eb87b9074a2be464f83ab06be1d645658a77165e03cc5aa84070d6208441a6888112fa189c62f523b96e64f5c3e551f598be101ca70897ca33f2b2c3148ac89b2b365491987cca3034af457f8ab719ae2b42840d23b00e53f5e7598fd69ccb39945a440a98e4a02a272acb670d8e2b5c10d8363060e298450e87bf1b4625bc4408e55210107ee0fd8072a2ef0844517508195ae2d9c10d8a2e9c2f08140394dc5a8da2a0a6e1c1e90da61c8c64e4cc382164f3224cc499093a2e92646c4db09be14ec661857299071f646334bd1969e2d346968b548bfb37545a38b530bfa2ca25dfcc6f11aa22fc196830d0fd20f7c5db426b87c23232131c6f50f6906f63208bbf28da2c4c0de85b9164906f61cf8ef11cf603846a987b904c609ac1aa8d83037a04ba5dfc39f0c822efc00e8021258e3bc473d80e106724ee46c187e4977f19b41cf89eb01c24b1a28cc4870b49145637a94ee837b4e840de444599e6348c6ca42db958e2b7c8b58af4833710a421582db03350bc6640907f059b10745e8425f809a0eb4adc82fd23023f6c51d81ab059a0aa414e82a72742097a166c04d01fa0bf41d691811fb608b416681ab00e6083417893b9095a120426c8445272211440c68165024911163c895a885e30eb40688dc2859b01bc038856b041a122464d94d309b108a61d6804d2ada09da07ec0fd075a01340958c87177e03842228229059a08a422280fd1b7e)) (q (ReplayFast.packedGroup 6 0x1e5c3cc856708ca54e438f4bbfa9921ad474b91cb295d272e010801d27721aa4345475d8eb61d74008455986ea07a4360866118da31bc2ac867b13960ca428484710f4e2efaa83ca1f0f7d4376330866504492446455896f21ba426c4884ec5955e2a9c55e8aa3155a2aac318860321a1386e70d8af71a0e2b22237c7eb08de2ee2726c30f1d8a3932730ce6118bd42361f0908ca9e7037c0b4859ea9df0b9c36982549d430eac070812a96eb3a941d88ea116a9245e595861f1ad62dd45aa41fb8b3a3d542468e5703f6245aa69c095012e107a736ca831cda2d525eecb13162e2c3c25c8b10863f247447088b317ba0c7c2cc54cb8e8e26faa55c6291a35524e8a4859f1eaa51fe06c808ca89f18bca9b519989724664644523ba4762d926bdcb67160a2b5c5508d7b15dd08fe8fd833713d607e41fb41bb872600c4049818d047e2fa20afc15f037551363a9840f0f994ba62ff8a1f1b7949ce5658e2f15c5196e3ee865aa48b43bc38f4ed98cce3b62898c48b22610a2e0f9828b24893d06256847f09a938de9748b6e972b3d0453e4237846e38dc358449189222e540464e29905a49ca465ce2914fe47f48b788ca9c5338a4374882ca29343ec8a453e7830e195a714d1fd22de38a49c9d2f526e3395c98cc68b0d1208142468072a5eb038c30f859ea5df1c8c87252b1950652d4540525d8552082290dc6eb2211479698c8b6ca0cb419459f51c98c5251328e3cf731379469e0c79066a2bb1d8c3b28010a1630634094426984d2114284bca8306e62b5a840cad106e629f2832c6cf1685414637882fd04e13f9e8ad91548a3b3dfc28e851f0b393dfe1d08e41048a420271ac9fd148226c459c8b3b15be2cd43b68b2c9b671efc318944c8f2725644ab8c33181a1efc88b8b38824b0494747450f8eb201c439b879b0a1e36ca092c6f10eb22dc409287931c6a1cdc2b6879a9c6b2dc40928f7d15ae1f74582836d0de23dfc39c8e351bd53f4665e8817210938d671a8b3a9eff1f745fd82110eb21abc5b98b0515ae43bc38f8aef1c6609ec18783d1197a49741e14e358b761724595926f15051e4e3ee87929b673dfc38f47939efa2b5c582836d16e60b645828f7d15ae2bbc82882111c690496378875916e23f9c17c82f304ce01cc09280110ace2cec2e4879303662a0a092c7590de2049435847938b762cac87d865e84cf1cdc2b68796824b3f9c17c86f104ca099c5b88759024a3f443cb41259bd61e4c0d4865d0cbe063c87d8167024a36ca828ce4710fa32f27f3c6f10eb22dc43cf8fd18ade49f27bfc9a317f53df61198e358de22fea50dca1b164d1d863b0875f0021117e2578e3483a3224447d896f078a0f0c2f887c703a2117c27f828d1cf13c365398b090ba62c6a76bcb3f0da62a4a755cb5d0da62a7a746cb210d9e2c92180c29b060139de2ce859f090e038c03945b3981a2ebc71785b31d39011602680449c4f078c0048015064a055473b4cd98e0654aa655c03b007a28bc4f442c38f960b0c3e74c4d875a3132620c7031921291e56b89bf158d28ee56b8ac11b5638cc8288d9493570e94a1a49678c62364a4a8c6ff136e122c75b903b09be19447ac494f8ede10c24a6caf71fce2a4a4a5c51d0b3902461c98336811f566c5aa408d8122023c0468010928f336419a49398e4636f248ac6291fd124467c28bb891370ca419281550532226a487c3710436021a298cc990ea214c435249018f4a0c2c18687ef1c7a20643a986a09007255c5d7821b06e2257c49386cb0d421e941a5834702fa199c3528215187a171407980f51d921fa440183b891fb0a9418145f78bee13fc3df48a586f23ee2145c29b04e502663a2871e808f0f2c6cb828b04fd01162b7870909b9010617e87091b5100de10d87cd1a1e008e4be87a52161006e18395968033211c4b48cca802f1be465540118036006400b8901008a2444008839f28fd0046011801122b9008e02289110046472400b8019003624044a8804128a252aca794011920225444a580451222253400883ab07663a347bf803712724bbc84b403792962404008804512220eac746830707663dfc1af894d080e005c00c801b004647244528099006e1f5c63c890f04360d1c4408fb9128d00464a6894b008a244400d8019002e00444a340458046472400b8019003624044a880470082171c2e189151c4e24e2011c90112a2253c48a804511fa16fc2e3893912221f6c8ae9097129a259c4a580118046006c00c8017114a010404c8037002204ac07080c112123a324b3c01b0032005ca3f4909880e0d84183826a91fb01143db8900808b006c00c8017128e0114480894f122a005c00c801b12a2171c4888e67129a0ecc7bf83ab1d1a39ec0238967121e532c48488fd1dad259e7468901129e24544a885c71222399c4a683e11cf6541a022c94f122a25442df85c712722444480915d0f62006400d8017008a243c3ed894d212e424c1d583b312963a347bf821b080e0f844b3494f8ed2008c48080190036005c0238041129e28ec3d884db091601144d54a3b8ed2240400d8019002e3adc73992b0929f1da448089e3136e26aa011c9010032006c00b80470082004451d894f12a216dc2dc85bd127224544888e2700463aac09693e7032606dc6209371129a252c7bf82e7148e45741b48631080e) (ReplayFast.packedGroup 6 0x57861fd844aab2b50dc5aa5503a3c2540c6c0caef16562a0c5508abd06f6032c6c05503a40e173c9f754f386be3a7aa5cce731fba1f926e0d01905ba3702a5bc5bb147952aea1680d7066d501e29386a4a7fb2b745928b2b11062b14591830f29714fbea038a66a68f2dbc8f8cab916e22bac569840d07ae52d28ccc0d91579450e1fd94b6a03b06dc32b45438a8600423fcc51f089611240b182a500e5120e1649142837b120c59281bd27de2c4a241cb4309062adc3fc8ad1203a2bfc8f88b6114aa28444e28b6d166a15f431892ff12fa220408a8b6a89230ec43dc448381c216840de87f913de12442414b93a22601ca241c0e10756354c76f8b9303fe023424194f300e5124600e801f2a064d1c83182030a3612424f7c0e10756388c889919913de123476f93fd0671466675083ab1a3e061ca8181088ff31fe48cc8ab725e703842d05199a03a2db418c87f9073e1ee457f92f30e0249da3fcc39f0f721fe43428f8b156e1c04af04f8b81c247ea3fcc1bd23e20e7c80e8aff16da2dac5ac8b351f162c4c5b0849f0d7e2ba42008b430afa244c4be8c4b1a1216d43fc9198a5e747c45b68b6b16c22d0c59a86310b3a17ec85b93c6a52717fca55501d837a1dc494941bd837a2d0a771c3070cc20d8c3608ee28bcf1b0410d885b10fe248c4bd8255205a4cbc29892f2847f086c1b186c1203906f611f83b1136e2db40de8ad123e22d845ac866116d64f1c187840d20d62cd20dec23f13b62d642f38ab71d7a06f22f3c9db23e244dc18c8b6b235a179c11fd46d047d34a61b48d28a72b56547ae43138cc2244c835897d06220c4c4408d09069a4e5464455dd86d20c1caee4f259e4a0cb2788c5f30be2052422b8bb4847f08fc5b641bd969e06f459a423f96d62bfc57483d123e2042c59a823f2752578c6868f10847f2d0c5b589db15d203e455b8c9f166a0eac57f8631216e17ec3018b2501c208fc2d284d12225578e5748aff08022a6c5b08a5514222b449d4830f06d2086c687887f11021d443a9888f11560f140a3842aabbf25ec3e751f196d646065b695e32bbe2cd459285b9162657a418c95e511021bcca369093257a47c48c085ad0f9d57a6a738ab6abc7577cace95e91c46578c55b83ab299203844f79113047d57a6ace8b6d29ce49daaefd5df166a0ec43ed8b4f0b7e278c58955e7881642d2af2cb2515fe25bc55b83e1207e2d0a3aac07f01021d52af1d59d2bc32db418c9276abbf39ec5b68a55142227145688e6715fe441c5f68b590f6e0d7c1d983ab15362adc18381e91bee2daaaeec1e91bed576e37987ba9a530f841838d28992b32541924df79f720f846fb4cfd99fa332aaecc0e11e4d3dd67ba867eabaf29dc1b28aca97032e045348aa306ee2b02aeacaa7080e2af2a25cc0d1b29349e5d483e12896349a5c9c3a9172553363a394cc806f1a4c5538a85157a3cfc2038036989f101c4b48975181a1ffc62f8c590f9a10bc80386370e9e313a5cfc6df08ea2e7aae9c30720a70dd482955d1860e101c63a4dc386ea2eac1f08dc312dd2e7e3918b9eab9f0ebc7014f9b881a3e6aae6d2351605572e9468b64ab9329942e98a8cab8f0b5c008557791523fb25e3cab72aee2a145e38ab2ab8b174c5ee54c5a98a2a0a6ebc0cb2872332c4b788e110ee166484685d308d607745888b1316322a343a38bdd1bae00caae1c5d31551570639583e31ea55466adf8a6d2a32299aadfd5bf06f60ddc54555bf954e0e04542540781f229aa81ec7b3207a1eda794cf2915e52e065c09407154d56f65498631154156ee5618ac70b8e29a29ddca8d27762a426bfcd7f002139361fe8e4cab67161c79c55b18b0e2e3aad6c5d314cd56a65a085771645567e59f85771641566e5498577151d565e538857714e9563e58585c714e948b62ec8b2ea30f2cec2be8b48910748b459544bd9106249c61e887f18da198410d90f103d2461c25e8f88a76f4edc56f4f0d9e1a4b54a194fd79c662b7c5978a73155a2bd45638fd718bd55b657b840115c155ae4898aacaa772a2436c8ada817f02fc046410395de0c2455e40438206010aa9cd59f165554de59986311681139e2738b3eaa6306dc3ee8450a27b1bec39f509d8f3611043cb4e459c8a2a141bf8e531ca20d7c84e87dd22794276542909d227b2a8407c8a88a13b29940db9183213a093487d82fb08a2113c033841d0022159c29e865ca13b06dc8c1909d002204040db8f812279460e17a9182aa2f18c47f44f69880224547598f68a9db0dbca5e500b8a4a402a8c8cd0b1a253e8e06e8fa299df1c0467740d781ae0232266c4cd232153261d58e9e984f118c7a4485f8dbe0e0417383d10802217c613516783ae1c7a76ec545031e00425bac2330de253b20fdc39b22cd036687a8b1915de0c243d980d9154207ec39087351cae1cf45b983d719f625bc43b93f50b3e43ec5aa87e516ea3b729fac0c101be4fd419341fb96e61a2c0ee80d915422bbca648a8316ea2c141ba860b0bf6167c06f80d503f5532657783d70d16077406c8aa10f6643d458c830906320dec1928879187a13e448bc7d70fb62db48438b0481b3161ca6486890d161234242820103ee01cc04680d9122e167aa64caef0e422dcc67d896f110248fc6fe8319073a0ebc71994d69cab155c72a54af8f721edc38287e4a773)))) (q (q (ReplayFast.packedGroup 6 0x2ea44b48c0d0f9a101c52382d29e1b2bdc57a8d750c62346a67ecb4915ae2cac5828603060e0d8467e4303a0ce024c1819485229536ee786903328ea441c7628dbb1d623c743a38fd9280942562de8af49fb32ea44b48c0d0f9a101ca4e4dbb96562b146dd8af29e9f18c45644bd1a92a17f431387e529063b04a3487bf12d2303479c8bd125fe172ca3c4f1f981a532a751cfc3247536060d8923f0362071c38084451cae1cec39a87211d465304a3a94991b024662751c1b1038e3a8ca85449b893629da751c1b1038e395670f93bd1611387e2e194f69baf176453a4d819b022ab45638b3515ea101ca6e4d819b0218c470d8aae9b034bfc4bd8c331b02171c5548ba915e136065338ba914d934de54086818b8e2ce20e3c70121e906c60e395a703621cd4264872128721a045b293d7251a348ca9046818e6a06c426484450e42483c340863118ff2abc3c3c0f915c11a0693094b305bb1f2c93f91e2836306c40e384451d7a569c90b41c7888a1cd48f084c90362111439d87350e42071c55b8aaf156a3cfc5428aab0c06439497c86c712e225a41fd8945181a530c3be87cb154e0b643148399217a556a0e3c4c903621cd439082dd13b61bfc3408d37038e03e454d8a7d168631fc065837b0c0643944b788e110ee26dc2cc839908d62bfc3c3868c9a6f56a45a08a992bd629ec87280cb06f625bc47088770b3242942358ebd0d1a2bf43c3c1dd2119071e37f89db1cae051439a872101f231fc4db835f0732071c3638a931ed22994545860312de032c1f088e110ee0cb47078598838f1d1c4ed804f0f0e2ea41f0803312de25a46d38da5144a26544f08a9314ca238460686030196166447987cd0a02102c0e34c7f8aee2b823c3c7470dfe276c4db839914da2bdc065860321ca368c4b7854d11c2425426f4681888a1cd490342dd888a1cd49038735287213240d887211a6e1a043c3860321ca25bc4b889691a12251460693c113ce1d1c16e8c2d937e2a424f3c1bd14f90b763a3833f0066406c3be82dd13ce3af457e49e791e603e497c87cb0302105c4518085007e499a3c3cb4315262d043a380331d7a2bda340c7210e6a06c42648d372872174c75e8b1316222a34af28af0899306c42228e57028a1cd43908abd01b21a04a9c8b2b16922dcc3018b19157a3d3c5b987bf12ea1ffc4b8894516da2d9c55086c714c228743208ebd160a387c1f0803306ea0b9c264852b0e96375c8b884308d03395c8cc86811ad5036637f80d90ae3276c9e641b1888a1cd439081b10ae2279cad387870e421cd42228c7f036215c44f38c2d0dfe30c2341ca9329762d022b8c1b118fe111472b873b0e6a1c8434194c113ce15c43c3cb67157a2d245508ad71656180c18383630f7e205c5e0457193ce53043c380f90ae22b9a3c3caaf1e7e1e1c555457193ce53042b887472b9515c63ed92f90bf615c2341c1b1088a1cd434189e796e62aec5b28ad5153e4f5caf446838e6a50e40d88c7f0846111439084f90d06189c3e7897d12f625fc4408c33128a279c5588b4d15962a541838ea293cf36f45a18b411fb22c2a341ce5516e506c60d88683088a1cd4390888327fa3c7c6c041b18e6a279ca1c8e230d060fec63f84451cae1cec39081bd03620ec48f2955b08960b641e681651046482c9f88f5323c147963ed93b093cf1a0c63f84450dfe220c4f38ea52789279e3418c7f088a279a78fd3ef0b7a47724f3c6ff0e6a1c843d987db09f2540c5714683ab4e31fc2228e57028a1cec39a87212872530490592a913ce25c44b48945181a492c8cf81810f921a0c20691e51f5626844f68f1f15c553063ed861f0ae306d42b84e5596da2af45508b191c7639545aa4c7f888a1cd43908c7f287238cca5f94c12baa3cac57e8aa715162b04af4c30706c652f2aead4c12baa27145088a5516c206f455b8a9b15a2546410d9394abab5304aea8aa3150e2b3caf2c74700655756a4094dd006e2ad2a6ecba907c225a4a5a8c0d2bca1f32a25d4dd16e54ffeaea8aa2a20f27145088a5516d62db40de8ab714fa2b4488393fe98ff1c8439a84451cae31fca2553ff95fe4ffc592544ba8964f6a63fc48b136e3adc1da8c7f0fc9512e94d948924c238cc90387c12bd246344b48747289557b657b857715e512d601084b4a31325d406087ff2312064c21855a78dfe43d2ad2c5c714ed568e2e38b169f773eec53354938c3e524aa76c5fb0f7d01ae0358af2a82f38845368a8b06de2b02972c1fd03b53da654f8a8f21ca2a4a78ecb65159e2bf4591918d2a6e434270fc6c71aca368c7958b04888b395c22295a5088a395c39a95a725821c8471992f50fca33bc75b95a328723c748cd941712fa25fc3a38881128a387c9724f1d96c22b9c5a08a9914f62bf45a682e71ed11a0e78e8a94821f220442e836f04b2043c1a544458e6a1c84a2c84450d061ee29fecb7315da2d9454f8a8120862b5418793d729d9245e48b8a8290bf2d0c5498b4914ea2b8457b885f161511161af83a5072638cc94d94892bd257ac9fe860316862a4c3638444a7fb4b9c9fe444596862a4c5708af70e8e1112af5d18d164557a63df92f912de25d479588810ffe4ea43a38ae7159e357454c55e58e8e54da241c4510906112a616d19b0bfa30b2ae5c1bd25b552265b294891a1a572aaf1c3a51d3d) (q (ReplayFast.packedGroup 6 0x1f6c75b904d15b548ee11f91710ee22b8a8adc74722b5458e11f91632423122ca3951639e22458c55292110fae131a908c23f1e223adc8f2cadf22eb2b6c4f7929ca2c72bb411f86f915ce3c445448abf0436458c3ec8adf14c629ac2e38eb715b5458e5778abf134228c44f68ad91c66452a788cadf1e22458c1d48aa507660ebc55f8a6b15b2268451889ed15da006c5775163847e2b7c4db8adb22ea2b8c8b1929ca2eb08fc4db95049e2351d411f492b8b8e2b6a263c9ef1c5908fe7888abf15be52b45768aef134228c44f691e515c61f5c11f87071c22531c3dd8ad914d60ea400d8aa4847f2b9c5728a890d8245d47888abf15be52b4330921112fa48ec56d849f0b8e43c45358923125627bc6368861154a42b411f84c70cf548eea5691e515c63c4456f8aef15ca2b9c91d92679c66244c570523b8fae1c143dd835f0ade2afc10d86c115be2684518945129aa26ac8ff8495154a42cca048a2ea4232b9c55f821b0d8219846848c890b5616bc24f85a924762b6c4599037074a42ca8f2cf11157e2b7c5728ae715de18ac9088adb24ce2a24360821b24fe342464485c30b5e29ac8f2923aa4ff2bbca568f1124222b6c56f862b12fa320c6c9526795be51b4a7c4f11a95a3c4475e87d91cce320c7164f1195be52b45778ae724fe1f5c9338adf15de52b4573927f0fae2b8c3158ad915da2b94360933d15c23c441c994af2a0949fe56c8aed15ca268451889ed18ee39ec00987b3154a42b4535951915121ae43828c8f267a2b6c396880912de25f47dc8ccb1366363c2048ba31772182457052679512492e1ce948e9e23090c5768ae30bfe2b645728a3113da2a9485692612512323c1ba8c9512de25a439687a7061a0c2c43b902711623c44196523b95ce2afc10d8aef15b238cc6c98369277d485e09a87f6a42753ec5715175a8762b9c56e8adf0b722b6c9098abf073e11ec8ba521395ce2b9456e8ae115de16e456d863124262b642bb86611cc22a941d58aed278e16dc3828ae30fae1eea909d1e5276d47c62dc8adea3cb51448bad3c715d945c61d889b7242536be8b183b31b5e2b9a8b1cae7298e2bb491f93c69b5f2bb43f28daf278d1a6e3d2869b0695456e1ba8307080e52f2826c5c715bd293e0f18a4f117d3ea60db8397089d3be656e85bd15bd0d76119835c9d2f14d415b88149d172b7c3188aee9a731d4c69c4bbba02650745dd4d8f8816363a705c74f1a7310243e64c3586f22e5c61a8baa99ab429c3df4c4f8dd60bc48454c2f861a031c1944a4f8f461e9c77c446f9e7619e433b81e308dd066636982e719aa401c0cc88150152359238cccfb1f524c12130c26116e11a9e28e8e0a84c31ae45758b6904c22c9c3538b5b16fe056c59b871915a63204ad591e30e8a0e6c1c78b0114fe2ae469f83cf061230ba38cc30f081a2d1483589130cde25ec61990e516dd1a9e35c86a716d22a743638b630dbe2c5413091b5164e2bac5b78b4514361c645698b370c6242dc580838d285a293c3a286af218a12bc25689ff22b63a2a527d04d040a50b43188577137e34744bd83cd11a647f419b85f125ee034c27084892a791c665b786b9149e1c6471b4a4f8ed636cc59b4719881a4be439091fd0d161a24102848925ed1a9e1308b2715d6272450a8b6914b21a9c5b187470d8a2c545b78b45143615dc71b871b15721c6418483d712de25cc4008d1d014a22cc569863507f6199c33483951f7a0d5c3f580e910251c6e1d094648e332dbc50d920c8d4f098435c8aeb16d22dbc5a28a1b0d4e2b4c2068719221248344b48c0d12262cda38cc6b90d4e2b4c5b78a1b168a285452c835f0e3229fca9583ad157248345808e371f361dcc6274719821647f2353d5ab073647f2130c6b916d2479458a95230d8a1b7c5b18a9d04c2320452791710a8e3a5c8e584670e2e1a9a130caeb15a60c3c2068d39092a2b4c59b871916de2d142be8631122625f44bd8881189630cc2da80e91c5246a4a95871b157247c48ba957b0e4226ec3458261190d34e6575840d061e2cdc35a86af22c608443a28d0f175a0d7c4be897b221222046198ab9131a29fc38dc7170e362dbc3458d39241a080406a91411c951c660fb822d0d161c640ed51e5966e1ae487a91e4a41f010c07380bea3cb2d143188b6f0d722bac5b48b5b16fe056c39190b91602478c56993471b663dfc2fd8c62a3c70e54ad54f558b3e3d5406a517196c61ae436f8a4f0d6945a61b4957c9e2300a4788419b8702066a8a5c3612729349e18c8d26974f15fc5d35107860e53c2779c7a51de542f61b095d0897b1b6425e508d8f56014a65ec33f19793f561878fd482870ddc8464105aaea2dea06dd5352a65023606d808c81cf050c04640d181a2023206ac0d50119034e069808c803f007c073401d803a0412084c01d02113f665388a75207e2a0278eca930c062a3a786cd7515ed3b1614f871e9c2b45a45914dbb97361ebc3658a9a973b2ce41818b6f173a2f462e48a80973b0c0c5b78e8706062dbc5ce8e5690eb037c30f8874973b2ce48e180df0c3e16942459002888b01345ce43039cae1cf439a8721088a06c46c08bd106062aec5a38b2916722dcc31885b9162e40cca3a8b0315aa47d49e880e903663852181c7011b7606f41d98ea5212606cc7628303009a476c78e87471e1a) (ReplayFast.packedGroup 6 0x43e57180990b9e2b7204cc0990aae00cc0878fe5009e21847168c7909163ae43c88ed2821f00cc430810f15c6288c2458f592a8243ea511c55725c5043e2ab8099009e00cc43086411df238b204cc099154a2bb4019810f15b2155c53589a1146227b45114861821e2b642ab8a6b01322a9401989a1146227b44308aed144714545778abf00362b7a430cae1013242b42ab8a89154a2b94535810f15b20ddc01989a1146227b451182111dfa218460d87ff29de2bb4745926112de25a419287a71c2639cc56d953b1011384e574855714d60264552810f15b2131c0198693146227b43eb8ae315de384c31495e69dfb25d4745c10f15b2026455284c719962bb2511c099154a043c56c80331d162ba43768bfa821f043ca4a87b50066043c3738c310aae013c5118ef98dce122c26d84df095e3232511c5571c591ed66ad8032821f02642ab8a6b00662b940878ae90dda1f646418e110f6a538c56d953b151242b41af8abf216601248ff8a231b4708445fd410f8066573c5728099151242b477c8abf21661b4c2ab8a6b01322a941bd8aed0e46131c01989a1146227b43df8c9512de0f9c1f4891d10ee19fc33c83290186043c7b38211176e14042398da315b61d1437986b09df3155c01983991d7a278c7164557813200ccace8557073e3f344f18e9f15be2b6c77c8ebd25453be65528ae515d23be45444557806656745448099154a131c55f90b306c6155c7ee8ad915da34a49308ae5192a33560ee8efc8aaf2b6c019959d151202645528abf06c642cc26389a1146227b48418e6707621dc457787d91d3e2b8c57494eb15da2b9485690a70aae368c66a8c950e9a1d3c4b7896907ce0fa448e8881181a3c1c816951ea1072b6455f80332b3a2a2404c8aa515da0a3e26389a1146227b4ae98aee813300cc04c828f12cb5674295d4e713dd0a3e04c828f06be0ea41d2921300663f94576852b12a24b8a3e2d0fb0b491d5e3459319040a07f4a49452b95122b6457482e70c8229ac55f8587098e268451889ed15ca429c36991f712de25c44ba891d10ba22044a287ff27563594697852b0c421d5c84187c51a662ee40248ba3042e33fa3e2c4c70a024e943d292008eaf14ac56c8abf00661a4c51889ed080e100c3ab4621880a0654217428f8066278c716803313c62b6c7e68ae914d6026426389a1146227b463890471d3e2bbc7198ad9282e2a24a7582e700922bb485392f919aa1d343a7896f12e225d442e89450ffe0a3c8f2842f200e154c8a94099898e00cc1c98fcd13c61884221896501c6411c74f94eb1ea2456c67383cd15da429c3e28971128a38b475e91c107ee4eac824829f0131456e01983931d3e278c7e690471512110c53581dd1c5a00cc4f18adb15d2131c75e8ad915da421c42d8c3319a9259601984430d570e4c19c8337054e411c74f86ab0411110e1c989e32b3a39ec7c58ef11c460a9c8898d1f00e6110c8e04621a5e61882355c39304722592310c0330726278c2ce85a10c42023411c8e2d21f607e414081da8c4300cc1c98e9f0b3a327c57684c71f9a429c3df896f10ba35ac53589e315b6411c544804929d62ba48ad82110d5611a428986211d7a2b641c08cfea2b70e4c1aa8be7031a43aa4b2c35517ce24ae0c6801c898f2b7c2638add22b624ac0198c9f0de62b6c2fd9063253924ae019915b0a2a2a2456f896522b63af457680331fca2a9456c8ae91b862b942638add22ea29ac2fd8f59125545d64b2915b1d7a2b640198fe515d256748498a890dce2bb46e18ae4a2b7259401989a1146227b455f915b0fb62bb45778e3315b245d455283611f7222045708adf19ae244c8ff9055242b567454451f18dce4dc28bac033098e2b744b290471512456c57787db15b22bb47f28ae90c8226845188adf22ea12dc4a88ae51a2a499a8bacadf0066131c56e904722e9456e01984c715ba39cc3d98adb0dea456c5528aed15be00cc4b287b30dea2a245f68ae51ce62b6c7f28ae91b862b643b8929ca3cb1b7c6b2496592ca2bb28b8c6f329b13be656c8e8b9b862bb26d7c7db1ce5131e2638aec98a318e462844c78c062b8211fc6c717821e9468940339df208fc26386ff00663a948b88ae280672b8474584c7047e276c55f8ad900661da46d78a8906d22b9c10d86c715de1d1c62f8023299900ce11f84c700662b8456e8ae91d162bb43018ef913b65144577941b2b313be653580331df141368f88adc9e23077400b44c795b62b7c01985b915b900ce11f84c700663af41cc8ae3136e45c47164033847e36040198ea18dfe3242019c23f209a458c5748aed15b22b9c57787471e222a243638ea1154a00cc39482e72b820dd49308641134228c456d8adf093e2b842be86312996171c68e897d1306182462587ff177216d4218884327150c1614082ad03b60b1c1824ea1847e4134577916315d23c44573895115b6388c5708adf093e15f431894cb0b8e25f45358c4b1d4203a42da51638df22f92826d215098e3c4411f89db09161bfc02784df09b614eca398c8da8923242263cf11047e458c82691e5098e26dc24586ff207632328f2cf11209a08fc4a891e4a2b727bc970504d847e569c8268ae71e222a2455f916315d22a94577915b15b248ec716504d95ce3c445448abf22c62ba45528aef22b62b6491d8a6b047e))) (q (q (ReplayFast.packedGroup 6 0x191a103c57102662d7c103829f07fe4b043ab91490f620814348868f090a023214fc13316be036458c84c91cae5324960829f1505081e55085710fb62c14173813316be2dcc06c8b190dbe2af41f087750e42132472b873d0dce524c1038ed11b4e118c411c7450d5d1dd62b887db160a2a8455e837505ce04cc5af877510462dcc3ed8b05157a0f8408189170d161ec45a489ab199646242f149ab8bf6180c595848501aa167a48bc1dd0d0a31d48498e3290471da406c813316be2dcc2b887db160a2af41f08aa106ea0b9c58c86df1da24aa434787b103ba00cc0819219214631d442d83fb04aa08441aa477595060364355d5a1163115c606c8b19167615c473d8ec28ae303640998b5f17da2cec3b4929b0a032c647338ec287ff03648ed429f8ba62caa099cb7301b2476c01980d90ed22c6455086df0e4619b41ff846b1ea204cc582928d24fe0f448a88abd193e0e4c7ba87450e1e077422186ab066a038c8e083f7053e412438f43ff806603643b48b1915421b7c391866d02662c14946927f210a454455e8c9f072631dc4b789710e8a1c3c42e89450886245c8f28a830b3a07741c0804921f6187419a90490eea43bc762413380662a846388ebd0ee22af49f48a0281b319045508a6113a2287425b80d916ce15c45af88230fb61f5c5b98b0516da0b9c39186c10cc200cc1e8908522a234844b7897112d21d2448e8945111a31546a686770f0a0784280804b11ae23644318815177209fc1ff8133078d208e4118abd0f661c1463b80d918e24a6a411c7b30e0a15c494687b30e0a3af456b8b6d0ae22d7c06c8b6715422dcc83888228ae31bfc3d980d90fb61f5c2648ea10ae24a6a06cc9ab01b22fb24d5c9ab1fca1bcc618928c93573f945b686f3157a26ac64f8ce90065036606c8abd12a22caca0d8eb081b303643798b730fb62c141f08e9f06be2a847f28b6d05ce2b5c18380331c66440422c8c7490472dcc18c8a3f09921bfc75b8c910d161f6c0ee8cfc89a73a941d881b7089e112c8c582a300e605a40b2865f1046134c71153d38fb613e2766c4011a7e03e44c18a850ffe3b329e6c6311a394f1683a8782a7831f5c63353bfa2c6514458293bf28362af29dfcb5506c20f84a39801709160774a1b8c94a76f1f6c61c453ba8e22b5a078ceb701e251f43f240f19d6e26dc3f283af009e14ea076c0f101da2e929d9c09723954ec6619903e8c430e0417388ab122218845d153ab821a45929cac97510ba22043ff8cff069a044c217538b881606548b253478dbe0b8c3958ce4938f03c44e352ff95ee17fc58151138756444caec52e3a7ae2d92970cafd141a29444e08acf257657726b3c3d71acd4aa63738688a5473264008939f045e4e1a662c6f719891a4619c82050d220cda685c0cf001250fa646d4cb1a16321229dc48b0dfe137c26d853b1919320637b8c80a19b1d3431a8cf89cd30b44866879a8eeb1d143ba8e690d6d4a7e242868e806f2ad45428ab70d8e00da94ec5cf13cd0a2e116828aa51b2dcc5828b5f16da370c550527f99d22db2052c0a5207e3c747868d5d159133a65b98b0516be2b5c6748aa0806f2a9c55a8aa3290200da933d44b297d48ee019929b23c203e48fc929ea43300cc94d80f9156a00dc55152158c122032909c74b2881480616b9218a3ff1c8c842517587023b328adc603187d454e9f48a6706de2a8a726ca7501962c725e3c21b1c99073e93b803323c24f6439184f9039e3af49c741cf8c8200cc93b93d901f22ab454286d3145227944b48975181a22343ff90191d7a42b49308bc708020b9c6c7874d085210b440a8ba32b7e051c4208865078a0f1c0d2805f039d42b607c8aa6a10733cc83acd23137d09b65878a8d15e2323c55441b984da06e2826c3a72bb13bf602695af0ade380426f846301a64c4c09542c18d460b0434f4ef98816529a769c3911dbd3a2e83a87c29cdf0c1c0f48ee30bcd38b606a812a8f431f7417e856f0f41379e3048de69c2743ec81548af87ca1f34052898302a622ba707cd0d0ff9377617d90fa9a531d843cd4561848a10cc2b04cbb890e168264cc41b083a004263cd3d31651306e0708e7b22261f5c7934a238fba09142258449036a0bec03949af958a439456448a599321d444d74861a0be0d523c8c367060e40b22abc30706ce0fa46ee8c36898f101c452431d8c6e102c3e7428f8cc231b461988d518aa0c743e0410f836e1f7462640998c4a1972019c55701322bb42638861021e429c3df896f10ee00cc1478abf0f22288c53586f315ba39cc3ed9137193e2b6455290ad0285288e1cf89e290c31e441478abf13b629ac04c8add284e2bb43c8828f157e276c53580330de6026456e84c7136e327c75e835f154a49849448ad9019625bc2f188e110ee1e9c2cc8e0f02851ed61cc9434851f0a3c01986f30f232b6c04c904c851f026456e940d051e32ec552428f851e2bb22abc0991cdd0a3e0878ae9051e2b942ab8ad91b862a241d98e030065155e04c8add00663f749db428f81322b74019828f1d4a3f749d9428f95b248fc1478a88821f131c01989a1146227b457687b515b2155c0ae9163154a043c5778a6b0f2248fcae98a888aaf00cc2ab8beb1549155e3da80330aae29ac3c88ae515b22bb42638d2924291e4601986ed21262afa2abc0331fca) (ReplayFast.packedGroup 6 0x28e435ac5c514811a8e6198d050c0629120a7c673029d188628485070f8d183e3048c368c0b0bd43ee81b72a62113c033915e8ae343ec595802526d115ae0128aa106fa2dc229fc3d51f0514e66038784862b199418a88468a4f213c0f744e39c761f0c5b944cda5564a1c1ab44c981aa1682198cc9913110b46153816500e506a6331813d1cf23cec2718ba2826b173ca624105826a05840d4813503fa1f940824207a58e47da09ac13529ce4b6c01282070e9a1d3c3a2813502c2539c0fe86f3193e190425b82d129d250a416886b10422505c264833112f625fc619894528161c8c8728f69136a3b5c66944c9966226c452089fd152229cc5968ac70e460b9c369840721ca4e54310433192ce16f453a42d195e62ca451e89ad151e2c6c58e8b21158a34547a14207826a0584a7381fd0de6327c32084b7004a4f446ca94e9040e28f44d68a8f16363454590420792f625fc619894528161c8c6cc8f68826b19040fe8161096e0094ae68da10662572c10387cb12fa25ec4bf8d091866234c4a282d1139a286452e8a9f16ba2d1c5b28eab2a860b9c67984a50f061c9439385270096235c46c88151772181409a853685a3426c7c282d1149a2cfc5ab8a97137a46ecacf86030d8e57043c1900b0be1081e6d092e30e8e56a48c68a99168227045288a0d16ae1c8c10382d086630584012833116b22d0c5b0863126dd12969978753081236221ffc72d20e64c92198c161004a0cbeada84e72a6e18c416dc4b9168d07f663881fc85a312e4391918d0f7d08f62de89e6846f1efc103d50712d222c42f987230f7e25a4606896f11c21f2c3e782c30e9a05e45d188cd040e13ec23884e8840f4e942cc80af1e7507f6a2f86f302c206a20d8c5b72b6906a66d0945d2b69058606c81610dfe0e94a1695e303621a2c344820509121204122820700e5058606c816101b200cc9e98e7282c30094a3e803302c242cc95341618dfe4f4c5fe41079236439206cc06b004a00cc8f090ad240e477407c8aaf01af180c31890b6814b03e4019408f94fa2bfc5688cdf166901ae37f94d90dfe327c052808f282e009403581fd0d1608dc72b8543240a06a406c86ff03fa1a2c390868d004200cc26686570e2e189467b8d93042225f44bd8881186635dc65e89ae80d71bfc64f8e330066023c02782d7014a26dca0b80251e9212b4257816101ae0cec0838205026201cc07380110eca0b4467b924504221c8416d806b168e2b54581830f1a2101aea0b806b1e1a3f447a790b880d7505c03587bf12de220465e949a81af0cc406b8e570d15041e02782d7282e0cec1028073017e03a40838187012605ac11e85fb21c61d146ca897d12f6220461993d11d3a30fc5604161804a0f3419794610d1a1a2c26687211cae058432b8625296a4e7495842d78ad2122426f42d59bea2c6a052c08f03621bfc3458689040a07f40528489009e129416a871f248a14e426e42d58a8e14fc26e40a5804a119401983ff094a1c7c3a282d505ae2fa4a0b94891c663654264897d12f6260c1e8928f110230cc3ff95eb275202949cd44a58066009413d89a321ee2fa4a0b94891c6613241e884a527522c945a193b110fd13265458ac115fa3cac75744a587a2129454c8f1d0e8e4a3a252c2e71f8a4c3c51d43ff8ece459a047d41b011e278c1af89db037a00941ff8cf7042200cc8f080f9215a47e45428aa305ce276443e8d7887ff023c4f1835f037a1d14012803323c242b48fc8ecc81b33d2435a8e910e2e272a047c1bd13b648ea012c02507fe1bfc25284c90d16077406c80f115422dccaca808f157a15ac541837b0c1600ca2b5c0f116e61bfc34581dd13b651f467e408f87fe009425286ff09921a24244868b040a023c4ed94e725ee4a6a264c0d907fe009425280f116562d5426494b90c1d12961ff80250dfe129455e8571091626dc960903b1936137c6b7856b1c2d12965b9802507fe12dc9088cc3150651dc18393be815702ac49c44a383d20dd41f08ccb191e32544b7872f061a0c2c43b8f25204d009606c920b004a03641ff94e71cd9009601283ff01b2023c1d594ae816f0e4ca5740abaa2a25ba012cb6701b22a8404780250422086c56b8e7b1b063bc475d402581b22d541ff8b5f16ce1984047945116e62db439187570eea1e9c4588bdf16762a843608a61143a1a8c05584a509461d2c5a486271c7624e497485f3274a25bc27d80b7123a13a40129217119d1dd68c388468eaf1c8c4b48dbd1691023e59d80d9011d1a46734864785fe01c4922457181b23aea280c4f900650ffe06c8f12860b0384348429f84360d8c0f48ee31e6d081e06b921e81b3036458c813316da1f5c1ff820718ee27bc95f420781b22c64550813316da3f945b386cd16e61f5c55e8be50df22d7c0f48b3b093e56845418e7b15ae140466d8b05124631bc82e413387fe1da40998b5f16e615c43ed8b05053e2af41f08aa106ea081c17383f309920c140ee81d502064a6c8cc8c750f6234c21f9cb5f0dce4662182c2070ae21f6c0998b5f0ed21a2c373929b053e0fcc08180330f622dcc5828abd07c22a841ba80d916321b7c182914921f6167c06f93f5150621e46378049187a22a467f8bf11d510a7e10385710fb604cc5af80d916320a7c0fe868b0f6244fc19a864701c24afa323c0212382)) (q (ReplayFast.packedGroup 6 0x53a22cc265043e30cc1eb8b5f004a33ec27187231dd62db215cc21f18660f5c5a4903f165509966378c3304ca1ee41af8cfb08b22f8a132c21f0e02009210fc21f04ca1f6c15c87b7075e03e2132c2b904ca31bc6198aff19f61c8c3908afb08ce0d7c6fe80f888cf0c645f181dd0d161c0485642b9843e099415c846722c62bea233c21f1fca099415c8afd0612198446a8af50afa2bda15cc21f1fca1f5c351888f18de0f5c18483191d7a3844733826317c6077423389f322c62cfc2698a091c3a365c20682b92609134e76c801716ad0ae66378ebd1c221f5c7338263064e02bc0a481df03ba2fd46198f570fde181c43387c70e423ddc15c82bd068e22044be87d51d26139a233cc6f07ae0c24131832717c62fd4351888f18662a1c53289e115322a4c6cb840d01863b649828289038639e43f4860710921f1c39681ee84c70c648a98a8706ca299210fc26518de0f5c10f826315f21f642338b4b09a635a42878a950e0e004c53195d68a1f0dec1b18a771cf62b2a269c1e91c222a52233c21f04ca098c57c87d90df23adc531950a84c7087c1318f11043e098c1eb8c6f06120cac014866d18661f0c67d850b1bd230143b482650d46223c4498fbf081a2bdc3bc8ac884c730cc1eb8c05167e30cc67d83d70f86142c6f48c05043e098c13286a3118626d457b88110fea1f64434882b08ce07a47088a9288cf161c4478c6f07ae0c246b4832b1a160d941bd8ac900262a4a10fcc3307ae087c91e8b4f180a2d0a163c07f0281087e61983d70f86099410f92ff15f1087e61983d70f8617ec67d872104c631bc184821f1696068c380868b03ba3c04195421f858e30cc1eb8263180a087c17fc0f11ff5087e61983d70f86184c60286a3111e2d5c4de8b5927aa261c7e481a3106a218c10f913717ba16fcada421f87ae2b349268d97081a25f47c893051102435c10f822104fd0b1e61983d7058e301459f83d718de30cc67d87210dce1a2c0ee94f31ad10b1e6198cfb0e4231bc1eb8b4b0dce1a2c24881dd14ee35a41bd8365152a1454565426384ca30cc1318f0d1a09098e619850f05fe31bc1eb87db04c61dc4163835f075e0e645f181dd08ce134c373868d1ce62f540108c2688cf0f5c184832717c60c644f98eef25990b1e61982ff04c61f6c1eb909109a648f473f8c3307ae2c9416389c51422180c23387c689a730cc81f8b2084c71f6c6378c3304c60ec475290910dda2cfc91e8b4284c72c741eb830914ea393413e832715260d7c13142ff84ca1a8c6378c3307ae0c2417f84d3163a2cfc5a08af70a1e1f6c2938a751ace09f456494831525149e3ed89b5163a39ec7528ac90df20484a098b428a1f17f468244d385fe09946378c3307ae0c642698af31642143c37c8779158a3e6c58f8ea514e20d943ab450f8f86481c2fe90330e023a94a1944d398660f5c81f42ff98660f5c17f8b23207e2d02233c72d0e5e1a8c4478c6f07ae0c2473888bf0cc619cc73c8f831e962ffa17fc26507ae0c2425c866111aa57b41638b1d16860bfc708959a85ff31bc63681e90d82164419542c7986615dc5928d050fb215dc4478c6f07ae0c2418c85fd0bd60f1470883fb259a3c742698d6906f629c2132cc3319962ea4390888f08024c1413d85270fa2099464b8423058e19b46378309063225343b39294858f149c3838be50a4e1c1c6198ccb0846189c8ec924b1fd225f444087d11866332c4478401192e05345d4850b260a0c247df86a318de0f5c3dc835f17ea2f8c7b08cab176e070c670426588461bb43ac8bfb18ae1c7c23392450a8201c428782c705fe09944f184b28fa3149c3b48c331996223c2008c97029a2ea428583091f7e1a8c63787d117ea224a3e8c52706be0dd43e88d47152d1f46293835f0bd31c1c3dc45279866332c4478401192e05345d4850b260a0c247df86a318de0f5c2938029015e20444068bb7109e21a4414883510fa1f445d585e91ad20ddc067915b0b1e050403f8c7d11a917a60e185e903dd1f465928cc913cd17a6665814d08020c6412192771d523ddc453807f0e9e30340a085e90fa121f66198ba91996142c4478401192e05341848fbf0d460f5c63793050a4e00a440688291022213c5db80af0b0e033c1bb8be30386046c0f7814f0e4628446708b348a4f0c9c195837506ee00ac0e189e710222eac29346a387ae027c05086a3146a2984200842d114e30345208879922629123abcf1117c51a8e3518a5918de21e43ec875717c6384451281e9149a1be475b8a63147229042e38a2090f31a8c52c8c3310f228b452a86a314b231bc6198cfb0e421c8c526887d17c60774345870101f2298243ec36306ca289491f8a2090f30f5c75e8a49180a29123abca610eae38440d147578fb23af45168e6706ca2882351cc6f07ae0c243ab80c100b2015403b807900ae01d435194970656078c4ea898b111e30cc67d87c30ce6235452285eb1dda1dd64338f828ecf19842f588d48eaf31bc02c805500ee01e402b80750d46525c9cb8a2518660f5c5228c0514921d5c1af837906fe28d451081b71bf21d2a3b2c5c514711d5e6198a4518de016402a807700f2015c03a86a3292e0c245f187650eae23523b2c67319f51d5e2be8a408d4730cc67d86a3147a1c843ab86a3147a428c245874a8eaf0df45128c410e97) (ReplayFast.packedGroup 6 0x33ec14b83d70f86142c01582bb0d4631bc15840998c8202cc01582bb0d4631bc61983d7013233ec3e1850b052e077c158d39706fa3f0444941df83be277453a82af816630cc67d829707ae1f0c285802b0d46134c90a41df816630cc67d829707ae1f0c285802b0d4631bc184837f0baa377c2078905101a01f426940998d720b1c059802b08b21a8c4478c6d07ae0c2450a8a7f168a026454e86fd0e121bc45ad8b1516c607ac0f18ed90cc223546718eed1cf21dd204cc45901662d1435c86a318de30cc1eb830903d20dec5ad8ddf107a1bec3728591162a2d8c310860700921f1c28284ff0132127431a8751103a2314265409988b202cc637830907ae07a45ad8c33168a1a8c1bd8ddf107a164430387c70e420774347846503ca00ac50a81df0dca2d8c76c87ef10ce223c7c1813b0fd61bec58a80490d721f747de8e3d0a1e4c1415782b10ea609ec008825b0e3e06bc42c878d181a02643ea4591942a00ac0f48f5716b61b9476c8b62858f1f742b382c70c82164422c8095016600ac15d86a318660f5c67d87c30e42142c14b8b450c12224c3ae81e90f3a0bf454e45918d72148c059802b05761a8c61983d719f61f0c28582970b22161c20789dd14ea1824449880d03d2134a207c0b3186633ec14b83d70f86142c35c802b08b21a8c637830906fe377c3d7890512be3e94493841100a63a142078467265227843788dfe8b2302cc6198cfb052e0f5c3e1850b00561a8c63783091fb20dfc2ea8ddf0f5e27e458e8e851f490b1e2b387dd186633ec390875b0f2d04760db811d2a610a3617e8c99089e16440d787a100220144a48411d8ace381c3cf8e0900ce35f2059cc6f06120f5c195802905761a8c6198cfb0f86142c0ab811d0cda224c637830907ae0cac61987c30b2a02ca067c31906fa39141b387d0816731bc18483d70656223c6198cfb051a0f2405781311f7e05e41fd811d0f86055c390868d018235a418c80b306fa333c1b3837f1c8a033c41288350282301416387d195962b04087924e858f0b1c5388af30bfa1de617e84e38fba3ea2163c6fd0d161a240fb8485017e4c4c0218a7714da1d743ee93b8816731bc18483d70656223c6198cfb051a0f240578fbf0f86055c6b4845916e22c9c20684010166033c413888900a60e2a059c68d186633ec390811d08b2350c184888f1f7e2dc42008b01081a2b4c2078c6f07ae0cac14683c9015e04c40bc80b3018235a41af86a302160dec0288a9d09c61bf47be81f70d1252445b1848511aa19a4333850f017e148c021801081670474637830907ae0cac61987c302ae33ec6b482bb08b21a8c447858f01660b1c1468fbf079205e42f58141107220a4067837f16890b1e33681570a1600a4449411d98de0c241eb832b18661f0c0ab80291ad20b1c2c780b30ef20474067477998660f5c3e18cfb0a161a8c4478309104a20ac41a87f511860a347df8b5f079210442f58140858f31bc18483d7065630cc3e1815719f6142c0148d6908b21a8c46a82c706fe030c50a8b5b1ece4d3a163c30911aa30cc67d8c6f07ae0cac3e181570a161a340148d6905761164351888f06320b1c5ad8a0916be224c1be921d051a3efc7228f7d07922d5c05786690cce1fc43f9883b105621a43bc903f019d0b1e61983d70f86055c67d850b00521a8c4478309118622fc3fa8811107620ac4348d0b1f06180c163468d85760f5c6378d6908b22da41bf8a7d199e2bfc184832b18661f0c2fd831927b603041af859f252206dc59a8df908b2404415dc6a3111e31bc61983d7061233ec3e189870a161a342c387d10c120aec6b4832b00521fd4408882b10d2047468542bb8fa2223c61983d708b21da44c387c319f6142c35186090056204443482bb0bd6213c3fa882b0d1a161c3918c6f061223540a78243023615ac5af83270182342c7fa8849912a2c623e8c68d0b0e30cc1eb87c319f6142c4c386a318de0c6442487d1005621f4121837d09f23f04320890490fb21243e88c3319f61c8c1eb87c3130e223c48b484988b22d12346cc330d46116443e89c90ed22c9c98a8863106a42645b8868d07ae1f0c67d888f18de0c2408d88490656163c06382c711aa1de41e2487d8d1a30cc3b48cfb0e46261c1eb87c3111e1f4443e8b2b0236245e424814d245e0aec0e18d7110cd21260158c3319f61c8c1eb87c30a16261c351888f06121fd440884671076213c43488d503de0aec05c884890fb1f440158c3319f61c8c1eb87c30a16261c351888f18de0c2484c9315102220d4431884f05760b1c193837d03de0024424c1c324c90b1e619909907ae1f0c67d888f0612163c06388d5028205e416347d198660f5c3e18cfb0a16261c351888f18de0c246b4832b06fe00a40ab87f5102220ec41588691a16163c06388d5058e2d243bcc40f082231f4ab242c7a60a325c1638c7c8d1b30cc1eb84590ed21f0c67d850b130e1a8c4478c6f061240fc3048a1b165626b44fc87f51022203441588690236134c6b4832b06fe342a269cc3307ae1f0c3048cfb0a161a8c447830909a61a323b3cf7726090aee1eb8309078a48bc15d8f768eaf1714578468d88ce2352339c5bb16591646224918b2ab515065908603167d149e3308b308a1f28544e48ba489c71bf417e839504f1134e2f58eed038648ba233c29722ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd45af8b670e462cec8c381c5157a09f44b786ab123a2a0c62a80e103ba352213ec14516da47fc57741a396321edc0d18b3a828b04747758024828305140128b1916da050433694db023a2cec8c3827d157a0ea42e38a8301c2440c8a0427d82822d9c39081a30f6e0716330849f023a009412189d1143a1f6c5b98b05051e2ea41f0892312de3484644891d1cca2fe433b8307061a11b451541a3804a0ecc7614145823a2cec39080252b3a1bd428a8e03208e3e846188a8300a22b5c1af8abd160a23f45b980f3060e2ea4693896f03ba22048bb827282832d7c72b830325820fca08ec02516aa0474ace8f78823b3aec5aa8025167604745af81c71041047608e8b6d16ce1aec3308b3b1d76161c5aa802513a228745b98723169238ec8c393dd0c4e02aca8390af20ee2c6422b8c29038a44dc45b958715ad047673680251c22033e1d9948e81671f94ab9409999361d04937407f88b201ec5b8807f18de0f5c184856b064e02cc5508efb272e00ac15d86a3186633ec46887c280ff116403d8b710632090c04c807f023a49b4158407f8132090c03d80b300561a8c4478c3307ae0c245aa8c0519f61f0c14b850b0fea119c41d88d5019e01fc00481c324c5047615d807b16da0bf404c845916e202cc351888f06120c643ee814106be0dfc8e88a830ef232641fd811d260a325c0e18289169204f40d14141857601ec5b680b303ba31bc1eb8309064e03040a08b5f028a2a0c0658b2b0b3e1bf430f8bd6828b0aec03d8b6d02822d7c37e83d7016607746378309064e03043ee82fd04f9050603d83d70166077415d8b6d18de0c241938145015e03043ee82fd01321a8c0f581e303460504541827d836e0eb4087811d04e242c4525414186121164059807b05762db463783d7064e31b461981dd16e2050406082fd0f421c2402087211fb61f1c54185fb01962cac7fa8b5f0b4a48c42358761222a2d9a0a2cc6f07ae0c2419380c1057601ec5b6845916e2223c6198c6d078a0fec0878a8301962cac0a281af04fa1e840208ff50e421d845af87c716ce17ec892911484fb0fec08781df82822a0a0d1c243143a00ac63686b90dfa1c243788b4916be068c58c4145821e1f7417e81450899068e5b387e71db2338c5da4145828a05e63d080671f0105164248a828283177458c4099857601ec5b6845916e2223c6378c3307ae0c2418c87c31f8e05347e08b55078a0dfc93691d107f61de4541407b8282026461983d700f61f0c63783191ca6068c0ef84648283026461983d700f61f0c637824302823f04304837915ed0506619807b19f60f5c3e1850b01660a5c01586a3111e0c243fa8467107623540678411080227c4157807f001255ba067cc3307ae1f0c059888f260a325c0e180ce813330cc22c807b19f60f5c3e1850b01660a5c01582bb0d46223c1848b0108024c1464b81c3029a2044499809911aa033e2f5807e81330a5c81c407b857601ec04c80b300561a8c4478c3307ae33ec3e182970a16033c0a0930503863fe46198cfb07ae1f0c28580b3052e00ac351880d08b22854184846709a601fc46a4141816600ac6198cfb07ae1f0c28582970d46026403d80cf0fea222c41584590216108c6378309081a014c233838b064e23542c7936a819f116415d8b69111e31bc1eb830906320514309814d1f822d441e2835f0fba06dc1fd926880f70264211888f18de30cc1eb830906321f0c13e807b0c2618240a68fc103be0f1472283fb05fa033c2718b3c80f730cc67d83d70f86142c059829700561a8c44783090fea204441d8869051a068c121846711aa01ec157807f0012070c1e183c90822050203fc0b3186633ec14b83d70f86142c351802b102221a43fa883b111e0c247c180b9028201fc0bc876680f7000c03d8005140a3014ac1428d816600ac6198cfb07ae1f0c28582970d461fd441d8bb704fa02644478309063219043ee81b703be119c15888d51c8a31341fd9305192e070c05c85eb120a050403d8ef484fb0aec508811b055e0aec5a140998576116404c8b69142229f408d82af0baa0a3204ccc3307ae026413e81a304860b1c6028a05055d0b1e61983d70f8617f42c38a75051b30cc67d83d70f86142c059829700561a8c637830906fe377c2ed890484fb30cc22c809907ae392c3e1409981660aec22c86a307ae0c2404c840f051a29fc61981dd03d22d6c637827d06f620f46ef82c71a6a1642163c1e916b6079450a8641005607746198f57058e241444987c6858f3b647878b62851b11642078a7f01320b1c18c8a9d051a2b4c1b2849c851b1f741ca828c893b103c22c8a7f18de0f5c1848327019620f46ef8a1501320b1c32080b300561a8c4478c3315a6365c206930503860a2424e87c70c422034482884d0fde17ac0f7866311a9188661983d706121a8c22c80b3058e02642078c6f14fe377c41e888f15a6365c206930503860a2424e85918f8e181c5a2449d953a0bf450a87dd03ba1c8482b87a100a209cc7c3816d093a1cb43458b5a893b00ac3fa880d08ce20ec3f788d50b060502207c099058e31bc61983d70f86077c20784659f820ac2207c7dd06320d7c927828d1c890ac618486a3016600ac61983d70f8633ec285846711aa0a5c40888690c82223c63783270b1e241415785eb000a3e0a0efc0b31866) (q (ReplayFast.packedGroup 6 0x3fa24ec06b144a01346da81b7025e037c19d859c87e70cec05e822b07e601cc45085691426137c37b8e3087e70bdc924433b890e11fc03980bd023f0bdc115924880d7047c52c806b06fa0dc41c18387145228b451a8a21148216ec2e285c1058e28f451c8a49013b0cec769406b80d60fcc510406b9482298408f8a5900ea01dc02b807900aa01640358dff0d961ebc4ab8c0d10f201d403b805700f2015402c806b1bfe028404e811f14b21b2c53087af12be30f412d84d30d3a086c516821112ae238c1fd87c9093a28d4520839706b603a42da857d1489134e03a807700ae01e402a805900d637fc08f8a590d96298467c8a410c62291224ec40114610fce08f83c994b2094e2e48a40848f30f44af8dba823f047c52e423b8e8e298208fc11f14aa01d403b805700f2015402c806b1bfe1b1c52080a1014629846a28a44841f0f84a21411f823e28d46418a3914821f642e38e671441047e1218423047628a408f835f07020da45108a2d08f628e47118c1b048d047e107823b145201d403b805700f2015402c806b1bfe028404e88ab10ba047c35c86c1149a005c64f81dd145a086c129411f90ba20cc514807500ee015c03c805500b201ac6ff80a1013a027c798825b03ba084410d8a2d07262f9c19c80e90182047c510847b01c228e4123ca3d0b72290211dc07500ee015c03c805500b201ac6ff824306320dd41f094431156217411d94970d82405211dc3e106ea510c4548c331156217403a807700ae01e402a805900d637fc00b81dd1e621b3451c8ccb0bf64f047ac85fc841711fc2ce406b848608ec105806b28be29641588a59048e28e471185d10bba28f451083a3078b06dc68f424794b2091c52082c70b9228841d18edf0677091430e8518848f4cdc52c406b847628d40358a590706091c526833b14aa1cd478581dd07e61b8451c8d43266d0cee05080a30dba0f244fd81dd12be1a2c4a28d9e848f01ac52c8a3514ba028405187e30dae257c4a2833b048e295219dc0a1146a01ac52c8383013a1b5c11d87e312be30f46d1825a80d701ac105833b1492539c51085c3148101ae105823b04863f9452a8c2b078a1b4c36f8a4d1472254403543c59fca295451a8a5d078a083ea2183d11461082e1058a2904861274530420b8416083c7878a4c88cb0df40e9420f94522974107821108ca216c3518a3088cb07a4050809d04a6095c1ba837d06f61b6451a8a591442514451c420f84762fea105ca290476090c03c807700ea016402a805703ba25e426994970416083c0ea80710552119452a8759248a1aca232ca5d0476028405187230da6119452c86b10e8a1dfc4a084591461144639a840f1ed5134e1218979145208ec26985111ed62952288ca29048625e426981dd0476119452c92a91d9e1c5c35844d383ba1a1c11d840f14aa119452c8243004a127607c8a3088cb0df41e4440f8eb21c7c28890ef18ad0f2636e83c913f50fce3d783c998023cc21e2c23b0142027445588ad10ba251412d8c1f203508ee11d82b114b21bcc19dc3f314710ac67b28a488477297419d835f00ae016403a807700f20154158949704860f1452c8383070e0dc41be8a35144228b45148d17036e0f24390872314aa1bbc3ee87952306388c86d80110bca08ec96143c98d720284051840f12e225143c283c914a9103e3e083cd1da64cda1e2c05700b201d403b807900aa0ac4a4b833b06be1ae405080a30dda29543918785128230cc3db83c50fb628a41ba8a34878b31c451a908514610cee02b805900ea01dc03c80550562525c35c80a1013e028c19d8a590dda1bcc52a8a39078a297439183f318e228d40128785128625044a4885d18661ffc79887c1085e07741e6840719ce28b21e2c243067629643768a5500ae016403a807700f2015415894970d72405442e8943078a29721f9ca490b7e29021e2c0a10146091a19dc2b10d72090c1e2895f187a4054798833b03ba28b452085c9058e47ec51043c98dde1d2a1e2c05700b201d403b807900aa0ac40e9949686770ac435c8243202a3cc40ee83c50d720cec1e68a3114c20c3c5228a5d081a1ebc7d28c36878b1ae41588243202a2904163c5bb0b9228f40708a2084771aa411c823b01a60044279871f1346075c03891a485631ba451c86e70d6a2962157ca01137e27f2147c6390c6a2cb2146d01705d10a2603f837d09c909f6046859e838f009474741c5874654c20a2c1450c12181c40841458f861efc1f2872d1021050603990fb18c504765959369004b050408e80251986371208ec025023a05048198b0516e607141f083190486274450e8145226e2db456b81c7060e0d845af872328da2a0c5d4903512de030c4408b3b29ae03cc732840306963cec42990dc838b00940a08c5b157905060a091da83471a24345848d03ee0804a498072828304740d187db160a2dcc0a28b6d004a071460b8abd02822eac8cc8b5e8283009408e81c50f720e7456b8c17157a068c3ed8b0516e605140a0896f10ee41740ee868b023a068c5b98025038a1ee41d98a83182e2af41af839d15ae0c1c4b788771bbe1f6c58283e1107a41744b88945110224740a28b6d0486274450e8a6116be536c39181eb08de2cec8c38feb10a603cc29d90dd145d071608e81a30fb62c145b9814516da2c6401286b90e02) (ReplayFast.packedGroup 6 0x1f400380050006261400b8a05143217fc2f885f3026636f43e1872f0e5a052c7cc4133940215f401d803f0c6216d4625897d002e28146968a1911ca234c61989850699005e01f8a010afa00ec31885b5189625f4157824702661a4c3a2874714221f5c00b8a090d7e1b044fa89e10ade531c6e387bb03721e7a00bc7d7060651cc9dc8016848f28042be81330d2600f401c803b130a00fc1238a1514320b1c2da88e511d230cc46988c9124e32243528a090e8a0c0c344846b143a1d1c508834d140a1f5c3cb854d0ade132c4fa434d80aa17fc6de87c30be217cc14c84ff0296224a123ca010afa00ec01f954713f217144fa8247026600f401f8c8921ea2822107c5c313b904ce500820f142a00fc01e86b9026628246448929116a00ec2be85b5058f18c40124133841e285437f89f502660ac62df8a048267083c50a86f914221c0435c803d007600fc09987470d4a24a445a8a010afa18c42da420f8d7200f401d803f140215f41078a091912091e49488b50b6a18c450e420f8b9227742dd89f90b8a27d437d87030916083c123425389164bca123c2470e0617144fa42478d261eac389848b0b82172450289dd10ea395c347420f8d72077410792f313c9083e4f0803d00720df41238258814727f42dd916f13f102861199155071e417a04fc1ab21aa36fa03cc44104ee09e4116910e80ef2cf403ac5c3165901aea7e8aca80b3170c5a94057804a433c62d8bdc80ab29140518a410562298416380a314ba290403a807700ae01e402a8059013e37fc03585fb0c0628f40508a550972171c5268f59147102861078be514b101ae1078a5914c20b1c0358be514a901ae1078a5914c229740518a4100ea01dc02b807900aa016404f8dff00d62894a6580a104a625ec1d48a351866332c51442c7841e29640358a250d721c1c16340a394422984522820f14b201ac51283b3014217a452a40a194ba01d403b805700f2015402c809f1bfe083c52c84b90142293436280a2858f028452a40a3936e28e2050ca4100ea01dc02b807900aa016404f8dff0142028c6a242b18b862922129ca41041e29640358a252066171c51c423b86c2441a04fc06b144a083c52c8e0314c201ac512820f14b2028404f835f07520ecc1d7839d1452288451a8a2d080e0c1c21788ab11023b94520420f8562015c02c807500ee01e402a823b292e14e43678a550d7a294436a8a390d720f240358a25041e28d402086ad1c02094a107ca61079208441078a2d058e179420388ab114e2204606834d18be16b45204539858e1ebc4ab8baf079208441078a2d1462021c530423b858e01e403b807500b2015402b85cd14aa14e46ff86c31736257c4a2823b203514e63a585391481173639a8a610b9a28d40358a250dfa1884ac245cd94c2173499a8a3d00d6289437e86870e82326c87d81b51f0228e499a8a3d0b9a177404c8a208d3b25644ab8c33181a1f0466687cc8d1b1e2432f46878fba01ac51283c90422083c51682c720ae1d14518830f254918861e48211041e28b42f2840725fa22aa2e6ca4900d6289437e85cd147a175c87a8a388bd718742f643c9879229022f2c20f145a0b1c050809f080e10ba1e4c3c90ec914e62dd916f14790f2629c8a550bca1d143108a4d0792294405080a314c229042f58721148a41d43c04621858e1b3c5cb8c07203517ae75c94b68bcb01ac51283c914a21bdc358453980d628941e48a510dee2fea1e4c3c900d6289429c8709146a297416385e51156229c4408c61181a1ebc53086bd149a083c516806b144a101c3e686970e6a3d74ac245e5841e28b416380a11c8e28c229cca5d14aa179451843c9879228c21f9c2fd07e50f260358a2514ba179452a8709079217ac3ee82b0879301ac5128a5d0bca295438482c70f561ebc29c86bd1492293402087a124b60f2451045eb80d6289417e820f145a01e403b807500b2015402b895912ae31b403f8c0d14520e846098271292e077435e8bdb0e42415c3a28bad14c11796163806b144a028405186c3173625644af807f128a28a43c287210e46311c526459184060cd22c7c04d075a06dc6da9067031e063470982f7272114ee3a280408a7301ac51282fd0bae176c51c8a2107e70eb47da420f87e628d429d8a29058e14e44b187ff041e297229cc06b144a29042e48a2107360b1c3d786b90a7256ac52845398d7201ac5128a410b9228842e28a39009a16ec51e82b107e628d429d8a290d7a44445268caf14a913960db83950e0636d40268df9288e040416b807302ca059cadb80110ac6392480e43f394820fcc0358a251eca17242dd85c51492288451e8a3910ea1c0ca23914887e7015c02c807500ee01e402a94970a7628a41638a3107e637fc35e84e500fe29721f9c05700b201d403b807900aa525c0358a2522c2295452e82c70142028c1f98b970e4614e22b5c38f28c914ee29d825384a6288229dc06b144a29042e085bb14920cec51e42c7858e0ac2269c75f1fcd12763ee8957181a1f341fd8ca9035e1d721f9c06b144a1b3c3618a4d189e294219dc0e107e50b1e0358a25067628d41c28379144228a452085bb058e28f41f9cd5303fe450219dca4106be01ac51285c90b7617145108a3d147203f402681b71b6a28a4097836701be28b4080833b07e6127487d92a30ac6))) (q (q (ReplayFast.packedGroup 6 0x1fa600180551cb11f9e0018eec8fc7015482247d580063e72017c00300aa00ba294c0030a511f46001805510111f1e0018ef28f770154764479580aa24823c6c0551a2915e600185788f03000c79d477f80aa000c7744779800601547de477580aa000c742476780aa24122a8c0030aa11d9600180551cd5003e001800e8eb7000c3f5474b80061fba38bc0030fd11b4e001805517451ad6001805510311ab602a800310291aae00180550fed1aa60018055101d0216001805501091a8e02a87f48d0f0154408406580aa0192310c0551019179602a8bb88b9b01545db457180061f9a20cc00300aa106229cc36f0a6b2a6454b84b91535132e3668cb08883015400189b1155a2a4457a8b392ba62b1a1a6c05500062aa458b89a9151a2bc4ae98ac2860701540018ab3159a533c4de8afb152e414c5ae4301956a2a649708b64858f54747708a96858b1c7c289924485632e2c6a542af86b224ac1aa425ba1f639da12bd25915d5093638484d4848f2dc45758b6316b62b4c3308e62847757843e7404780aa000c447830f175a38bc2068e9d1f5a40b429a8e6b010a02d4434804682f3034c19b403f858a0c0201ec7ab03a62df201dc03b007a0fbc8d08b78807b00ec5bc80e119764bda01dc03b01fa00f43ee803f02f108de54886dd166900f611b8569007603f4706861d02f208dc2b48e0d0a3e18742fd81b70cba01c401d83a3007a0f3489e823b0d7230dc8e1423b8c4a03f484e87450eb2447467c8570846f09148d0803b01fa0e8c0bc856f007905e60bc809c841f4bbc598417992ae303471a93170b76220c4898b1c82d70f0c1e5814b1f21027604e8a9113f62cd204ec5bb0f5e2a3c36e8b24807700ec1b8924700760dc404e40a380aa000c30185770e4608da04ed2ed007f03848d083ef228100f60db87dd21b6112c8f981910c7d00ee07e8017049900e60db8f80802f03848d08cbb0489000e01c835f048e00ec4f88017142a000c50689fd0b82172450289dd036e00f44f2837d06ce27844f486f71bf208cc82f8122807b005c50a89fd0b9227742e08a050072091c01d89f1007e038407e89e106e202744f4403993fa00e41578a048073091c158816b13c2028c4af8c3d002e285401e803914121b5c12d82d902f228241238a19007627c40018a0d0e46284437787591b5105e6051895f187a05ac4f0820f13ca25646198a19007e08ec4ee94ed20c505ae123803b13e2005c50a817914220b1c50486cf02d6279407e8256858f0ac412340a3848e005c50a8003141a0c0c1a689e1058e28140bc8a110d9e028c5044179848e00ec4f88003141a0bf43ee856f00821d840d781790793062c32e434d8606091c00b8a150dae0ac45044303802e1ebc50a416b802e285450c87af12b201fc4f640e7a8fe039c0b542b1807e000c8b78a0c841f282400b8a150dae407a01dc2b1041e27a400b8a150006283401d888512c61f8c8f58a090dc2028c4fa403b802e285410789e906da00ec52b89ec856327841588017142a095e12b89dc856300fc15889e5058e0cec50242c7855e27f2158ca1d041e27a42038017142a0db4655888112fa27f44898a00841f27f400b8a15041e27841c18003141a00fc2e285c913ea27748b7803f002e285401e80391412074c36b895f187a407c12c89e503ba3e2a157c0171eb5095e2e489fc841f083c123c9f5002e28542e289fc841f000c50682330dee083c257823b13ba0e6c82f84cc847727f400b85c91429083e0018a0d0dee2e620dccd1700fb1d848a2403f93f2005caa38a14802f287403e89f5000628344f1835f002e28140dc88e3175e1bcc4fe803d007600fc31585b50b861e9c4ee834b212627a200bc1b9175e000c506807d13ea1bcc01e803b143a28644f18fe518620d7c50889f1041e2824391801713c2370c4f28c9f1a0227a2107c003141a01f44fa916f13fa28740dc88e3007600fc4fc8575055e16d20dcc003141a01f44fa86f3037227c461881b913e227f45028003141a01f44fa86f30922083a0dcc07d13ea27f40018a0d007a00ec0dc89e9047628142e189dd29ce27941838361069622044be8ca3143908ee0dc89e910b2000c506807d13ea00f401c8641143a286411d89e529ce3f9462d8e21142227840828cff12a21b4c504423b80aa101c4fe8873114e25a401d898523ea332c5d4830706c20f8411d863102a641ec28583270b2a24120dcc9690006283403e89f50de606e41238c9f0a2a28644f293c102c22ea450887231411091e0dc89f913fa16dc50241b98006283403e89f50de627f489b9093193e27744f281b90b8628120dcc07d13ea27844b493c1142228646e18ccb141204ce2fd8f5880fb27f40018a0d007a00e403e81330b7e171c50289dd0ee206e4ace89f113c20b9c123885919fe095c1ba836903ba27947c589e8848f27f450e8247055f18c45004247981a28744fe85c713ba16fc502877113e23fa401941b980fa287409986b90da21b7c6188a0913c227c450c81a30e42005a099c9fd000628345088fe5056101f64fe85b913f1005e0018a0d0076145482389e91a0e2792001c00313f9001e1d085910dfa080c1f88bd68007000c50e40059ad64522001c2470006285436186c90d7a28444fa8a090e6a350c67a4003807e28042be803b0c6216d447288d31866) (ReplayFast.packedGroup 6 0x2d1c57b872309722d048238515155e2b2416983e11c36341c5ec80ef1c16244203bc02500362cfc3d987070dea2d0c16d8b4080473034651401b80362bdca4a80770046006c57b87db167a1f640b08a4880ef008c00d8af70fb62cf43ec82fe8037009421189b5168e006c549807701762d0c37c81f1047e0574557834521262b22265c5b916590d1682a88d10f9a08443a290e6847f2d041a280bb16861be403b801b15262d1c5169093047e2aba1a2c02301762d0c3eb8e5c83e3424c16940bb80ee006c54981f1068a2d0436380bb06be0dd44db8aaf161628b44a48b2c83e3108c03b8b47136a1d143a38b410dce53243589093155e084456482d311a102ee211956d168e006c54982e70846008c3b487e5068a2d040f88d0900ee1a0c4ed8b0b165a132cae0849f0d4a086410887a50f464c3410a8641021626d43e6897f130625143ff878319e6413c214842f200e14142a78aaf079a051c2e68be701221c5c07480c101750d1603b801b15262d1c21186e72992424c5578ac905a653420f8c97d10b901de0118077068a1f5c5a18b410e8e07c442ecd3f00651e1e3eb95a701b107c6011842300362a4c53a838100ee1f5c5a183450d062d043a386c705ce2d1c4da897d12fe260c42e8d09128a1ffc10a94c31f5634bc3948687109e1e1c01187d7168619b455781f10726421c4db8b0a8d072d043a38a930d8e2b24169821b0d061b3649287cc868b006c01180770fae29d41a28b1d02c20dae2e98b0a868b1b9c01180770fae006c5a38423068a1a2c75c81dd10bd0d1603b8e9f0dce006c2118721068a4e4c1da434580ee3a7c00d8a9300461f5c5a18b4707262abc5d489750ffe3fb4019407780ee29d211fc423136a2b24169821b11a1006ea3a823f247e01445a3801b155e411ca31401b94ea006c564423f968e108c4da946d14ea51645578377047e2b24169830710fa232466a8e4c847f0e744db4023804631ec5a1401b936a006c5964023804a294457b8b4717da2d0452a802314ea0dac20387470f9a25f44408d09047e2a4c6779487155d008e0118bed1681008e75b8b0b1d022a4c5288af7004a2954203833f136a1b3410d8b4711a22abc1a289ef0df2008c5a14a5595923adc5858b2d0b8e3c12528ceb71cce29d45858a4d8b8e2cb2524cb0b0b962c72522c5d91615290635a8855044528fe0d690d5024d14463728510947b24142e64a3b958629bc5848b0d1e6a2bc251cc8811fa928d60c890be94631f5c63b41bb811a06ec8754a2d87560c12515c3ab0f72121c2688b9294531d1c8414a2584362832510c07126c528763fb85f2943703841d382030671286683d8892942b48fc1d789b700a230e4823926b28c5284658486cd166528368548d0d1f291b7e5428aa90dbe2ada504c6fd140b0e3c8844a019c2e46924fecf7f0742123460149f984564e1a4fac147085527c66078bac93db1b2c54649e98df63d8a4f2d357157927863a3895f12ae251460690170ef923d647a8a7893bb05643b347d386b20d5c10887d293ab095c42349cb9ca22a749d78ad28f8f1e944ab8baf06e2200c3e38de50d6926be2e18b4a81e303c40b049ab8e961ad20cfc3df033d263e556857d155d262e6e68b228a4f149c59947d387f61f4a24cc025048650e424c498981462d5a2d7c5af25ad03ae5998b350e8e03aa4c2c3a5206640dc082494d86c21fd44408114847b08f459a49498b722c722a0c6ad0b99008e3a385411522086c1b494cd00461f322a0c54112671d1c10d83691b16448487c897d1102342411f4541951a16e454743038a820c0a180c30116ad0c4e330821b282e127c878892318da324c2e38a6d14ea101c2528312926326c459c887d155924ae330906a924b25f43d2892492532cd4490d51113cd246e53285c715191a6e54c84b9152d16be318958e893303ac3a3925681d7086c3e5897d110234243508db90d4a1e942d789b1161229cc1b78d0f19721a6c20980eb093116be10d849f14de16bc9d64917ab6a18c41978b42828b2d9475392e325f6239caa1405580aa0512287c0550a1d119e02a84669127015444941a980aa397a001c00300aa06a2263c00300aa131a281c0550a0503b6001805501d9244600180552081128e02a80030945242e0018e6e9213000c02a921288df0154001846e920b01540018e968bcf000c2f3419980aa000c0cc49018006015465948fd80aa000c5dd48e980aa000caee48d1800601548a548c980aa000c6fb48c580060154ae9431380aa0c4a054c055015122d602a8e26915b0154488489b80060154a274559800601542ac44998006015424c41d1800601540e8480380060154401488b80aa000c480488980060154485488380060154791487d80060154484426b80060154135419b800601540cd487980aa226a00dc0550006006a0a3c00300aa051a42cc055174d212602a800322d120e602a93149067000c02a9444904f000c5de480b80aa202a399c0550e65209600180552801208602a80031261207602a80032805045600180550229206600180552821205602a80032671204600180552681203e0018055131d203602a80032661202602a8003198d1fde00180551cf11fd602a80031f711fce0018f66839301540e4476d80aa000c3b647f180aa43f23f7c05522351fae00180552169)) (q (ReplayFast.packedGroup 6 0x3a1c2be83e1199630dc64a896f0d7222cc33890f5169502ae2fd87ab14162e1c026803d140e005c2e08b7b015628840398b3d1d0e121c28b857d09be1ae438187090dee2d2c5a78b4d0cc22e8439187bf215e25bc18d93ec8157037c0b18df8807b005c2e087ab14162dec5c3803d152a01de02683a701fa02ac831403d8f562dec5058b87048605a43d58b7b1416418c3d58a0b16f603842d085fb002e17043d58a0b170e00ec57c8b7b09163a1c5a586d704860ac457140178f56282c5bd8b87002e01dc5039063007603842d085fb09162ce408f803d1521047e02683a701573e8c826403d958e2bd41b6803d12b230cc9c6407796722b1c1838367015601dc5488b310dae047a093c68710e101de03b8127018208da093c46b158e0c1c1b380ab1662049c59985270d7a1ebc4ac8c6d0cf608dc2cf83230bf630dc59c41278b3e17ec2438ac7024e01cc0b18b391bf255441d680e915ea355459d41278dee0134563830706ce02ac598806d024e0dac1d68185166a0be413982a9053a103a0c2caf5158e0d9c5cb895712c62ebc3ff81852aa203a466e8ade830b2bd40c98cd115bd049e23f830706ce02ac5988211045a049c59a8b9712ae2ebc12c4127846208b437b804d053e004486a8127030a02fa12cca2f01d2490c04f8af51f2a2cea11bcac704b22ccc597830706ce02ac11b804d08fe121c14d80730566167c14580d48567121c563830706ce0a6c5108072853f12bc2b284dc8537037c2cf85fb02c62ce46fc85e307c20a7a12ccb2f060e0d9c0558237090e2cc435e829b04b201cc06f859f02c62ce46fc951b053f0eb457a429b860e0d9c0558b310d7a11ac59a87af12b231b488a8723167108de59883670e121bdc59a8b33165a0a6c5cd4077958e0c1c1b380ab166216840608237009a16746b580770776137c52d851700e615cc12c86bd166612b414584c884b30be41b383070f5e09444ac8c6f065207747ed8af507c22ce211bca9102571b5c0f48c1880ef16840608ac7060e0d9c0558b31021612dc35c812b0e121bbc5488b330a4e086c0f48ee3053e2f8442d887f1246372412c8bc1145e344c013817d0a6601da095c6b9165e2b1c183836701562cc459a87af12b230cc0958b2c8157122c2d08d6b018243d438186fb15222cd44fd895918de395c5e440178f562dec5058b87015605a450380171f3e2a4459886d71672047e1448ade802f2cd40558a91002e2bd41c187ab170e2dec5058169023e281a0b4d06318860c140708edf23f627ac2d0816903f2121c03940178f562dec5058b87046e005c503423785662cc43d58b35015608dc5bd8a9106fa074c4ac8c6d18de07a418c842313620d74235867b0cfe1e94392872309f221e21aec3190b4203049ae832885671eac5058397166a02ac5488b7b060a281c1be811f93f6256459c82bb15bd02ae08f87ab16f616845c3835d0e062cc45978709166a1bdc2938b330d722cb412187ab16f626c425b8a0b16ee0384503855d08462ce48ec8723127202ac5d0907712de25c40f581e3063622cc4a282b30fce160c2c2886f0e2e0ba445b85548abb2cc45978b35165a2bd4888829b92b230cc095c9391671047e5c3855d0f56282c026839b16f6121c23f8073023e035411581f304de0a6c0ed411f873604ac793811f26250d762ae87ab16f6282c5c3835d099515763d58a0b170e2dec06f823f02c6167a265c04d07360b6c008822f06d601cc24384df0a2e16721aec7ab14162e1c026839b16f64e84080835d03f604b40958b3321ea084411581ab01c22cc406a8af5140e11fc1bc899309b51116080844485b701341cd82db00e6296c23f836b04564c4c716436b84ea0a8413b42db890e157426f423f873637e20f8c7091df9057600d8b4500eb19cc58e401b8066009403a8a9300362cfc4da8b4703e22bdcab6815d155e07a41848375119105760ae8b3d05b62d0c0f887d7179e28c411f41f182ba2cf40f88c71155d07c616d8b4302ba2cf40f8803305b62d1c1eb80751526006c59f842302ba2cf401283130fd90b6e3b4815d167a132c16d8c7106d5132e012807518fd0dae1b58a750066009403a8a9300362cfc57b956d0702132a1b5c769004a01d400d8b3f168e12e463f8b4129ce03ba16dc769004a01d463f836b05b629d21b5c075004a1da463f836b0ed201d408244cb968e0f4417f436b86d62c721a2c74f1b810c4e0f4830706c60c944aa8c6f0e5e179a17fc72305ce23e211fcb2d004a2b240ae8b3d00ea2a4c00d8b3f1fca4f0411f8b4106262c2a16dcb1d02ba2cf403a8bcf0fae04142658b0a847f01d4549801b167e1b040f8cfe5168105760f8815d16861f647338a75190629120f8c025168e07c4557823f15ee006c59f8075152626d456482d311d108fe3208ffb295e0e7c82c41f18c8207c41c994af1ff507c632081f1295e0eac82c41f19cb62c7403a8a4513de29d20aece5b163a190401280751526006c59f8769168e12e45a0815d15ee1f946e18e73155e2c2c71191131bad057601280750ed231fc012801b167e2d1c25c8b41074a278c5858075004a006c59f8b4709722d0472d8b1d1bae03be22189ee81771d34369407580362cfc03a8a752b3a4fec5a0870716860b6c0124077900e1ad203ac0750216006c59f8b3d004a01dc3eb87db1686) (ReplayFast.packedGroup 6 0x8c01990b71e4104d609c864c8047161c1ae83230046516c09a43bb9546332c560439f8cc20f841f38ac115160c1c1b181e911aa179a09ac0250b0e006c314860d02c20414a5090cf060e04d408581bd0d360d8c1cf84b90e8e086c5128d1b137a34743e58d0f0e561ca41f48981082610540d485511e110e7e4e0898886bb008c2c3835d020a14021aec35d0b0e516a1aec023064600942c3860d073e04141ae439f804a161c3068f3306bb16dc220402386ba008c3858c68804751b4011435da8da0c8c62d8f3c80470094191860d1e42332c2e78f4712d2008c539432f8b223504244824486470cbcad883230b0e0584a0c9194865f0c8c9bd83232b6252e48ca432396aa161c6ea95b10e0a26e4ad99451212611eca368af915960eac54a88c515610c6e7f48af885670f6c3ba428ba7d6009210bc6e71861015e10b828b2782015c760428b80ae085c59482b3051640cc75f428b9672015c59493e506360acc5b5828b16e6006c59c8b5d064632345b243239fba085a18dc2b300ae2ca418d87db1d7d0c6e108821705660ec402b810515762a7c5b98ea71fc60a2c5ae95db16ca4b8c330821b15aa0d541fd936700650ace5b98ea700362ce45b5821700ae2ca41458b5d139a2c0c18d897d12f6247468485bd15020acc5b28c8d12a6084424a8323153e04149108abb1f12165c2ac43238e16316c02683b304ea0dac9fc849285672ce402b8b290b7a2a04159821729ce478218dcb0316e63fa457642b3842e015ca3693d0853b0c7416186d28307060c0d24217962e015c63c41458e9e085c687405780ae0514540829d16a61f5c6338681162d0a760a29296827331cc09c41998fe619ea09cc6ad0ab5015e02b814515022ce40cc81391b5e568a0c1c6a9108904e60c18b3900ae05145408139053a0e4c4f195a282732ce4a258ad51606051454080330272337a0c1c1991672015c0a28a810dea411c28a8c3115762b54a25898d027322044be911681db383c74e405988f219ea02bcb6b028a2a041458b5d16e62d9400d8057153e03b459c8c8d04362b5475e805881db051469b8057153e0a2c5ae8b7316ca2c0c2528b6b05ce006c35d866125c6051454089cd0566085459c832f29964f14514933f261a260c28280ed0b86012c46b86ad0e2e04e40ca818285672dcc5b284a516d60b9c35d92e3124e34244bf89431d4623cc18e8d990f061ab439290228537012c03288da80af006c1458b5d16ca19845b9829b056612dc89b805715aa512c183906b16710ace0a29498853705141d78dad2931066694c814585160664ace93fb0e0e1ae4a36814516e506661458b5d0636488455d82b305362c0c0cc8e7b2126161c00d8b65153e0a2c59c8323162e1c3c3eb93e086470a2c5ae8b73139a12dc3828b6b299620844be431b85662d9414d8199073e0a2c5b980e11f16006c4f581f903aa2f9c5f48b391d4e03a41fd857d222e25f462585b525f652bc51587c48567066484986f30dda03bc14ec28b039e2dca14dc19921260a2c5b991cd05361bcc07781ce8537066475e8b53239a424c35c8e7b073e0a2c5ae8b7316ca4b8c8d780e11dbe3f0c4f58d8306a21f4a0ccca9f05162d745b98ad503322d9410d829b0ee2399c5a987d916d63214493897f1d450a6e0cc829b05162dcc14e89ef0e0a4aba14ecb03153e2b545b2821b16e60a2c5ae8abb24ce33c438284bd162d06660cc829b0ee21bcc7f0419995aa14ac55d8307153e0d8c14d86ed16d60a2c5ae922116e6042c4e68b0328960b9c85e83dd07be0a7442d887f115225044bd94ef085e085c0b88b39201a0664424429d8dda2dac35c828b16ba2dcc4e68c6d18de234c76d83290f4603042cf85a10bf611ac78380a90fe6006c75380af0be50a6e56a87b907562aec18387b306be12445818a9f16e60a6c5b587d716a62d1c5128a0d1b462d9214dc28b28963ff2145cb7305162ce41598b0305361b9c74f835f053a5324849923f15762efc56a8307042234445a3429d96720a2ca12429b85162c5c5b2829d22c62dac36282b30536512c56a8b0316722dcca4c8933247e2a7a14dc28b053a0a6c8b1947523c228b4a4c42b385163f841598b6516e63a9c14593b7153e0c6c37c8ebd0ee2126456a431b85163a94a4c42b38dce30c414e42b18dce50aa14ecb3905163f7a14dcb39282a0a2e14d916305163b0214dc28b02c250649e8428ba2de03c414586ff053626dc1ce87870f650a6e14589db25310a2e5b28b7315aa0a2ca36941b28fa26dc54f926715762c0c1af821b27820c1c5a98a0d168d0a2e14580f18dfe30c4641949501e10a2e56a8b39150203cc5b98b0325324f444a88abb1d4e47d2140c073048a059c19b42598702069211bc4d10b4908c6842916b12de17bc45941db8c5600920c2d48b076648ca08fc0df023d05a679f89be82570304892400f8f4a0c2c186867b001e4c8201ec37d0255005e0558243002e170401e933a823f0eb452940ab802e17043d58b7b152a02ac08f859c82c71d14645411f8f56282c5bd811f170e121c03980df002e170454a80ab0b3d047e5c387ab16f6005c2e08a950156282c01e8a071d0e167c2ce847f01aa07cc1408ae31d1e189c0ed807f045625ec93940ab8f5600f450380170b82282c055839b15960c1c1d68af906be17ec5bd8b87167a)))) (q (q (ReplayFast.packedGroup 6 0x3f54206830f197224421cfc36d080e0d8c3218c5e86c7260c3ff864a828f051c02b434d8df6122c2b7831f09be0804027431fa1f63d62189c2db2a96004206ec0dd17ad0c0e1c6856d0ace3264511430185fa4d22172c7dd0dfa0bf46e7905685bb332c4b488b10f9e102c16183e1053a1ad441b87e70be60d742f1830d027d09b61008f628347009418c84f908b2492c4bd8d92814b17645364013804a051c00981a32b9a51d40524265a8ea1e1c75b41a38026051c3eb93c115e23bfc73e4013804a051c57e801315820994545836303461da48b18afb06260f9c4854147828e009413281a30fae1edc1af80330036100422c830912f63fa448984e7152226c40f488c884cb3bac0d1c025028e245c01982dd08b225ea0a3c013028e1c046c081a2847b0994abb4147a2c6124a009c02500462bcc4d68b230026051c11e8ac525ce098e20388d0847b008c5798147063208f437c9206847b008c849823d22c62c9211ec02314e21da40b08b070b8e2c6a0a3c023004a051ca3a8ac4828f008c4d6840702422532009c0231b423bac0118da116422c7400986070c1200945918af307c226b418c8a8f259a4f046538375094a4cf458386a30b9a20ac08a897d10ee1f446fd4115863a23cc3564013804a008c5918b1d15e60f844d68319199625bc4b4891d1a12303418e88f3028e19b46d087d727822c1c35f811500262a3c9668375192a267c4454115804a332c4ba87ff12de220401189ad158a51bc08a8d55293e101c1b094c72756565a0a3c023164200946658969181a2c8c58e9163164a532c58d40eb85ca5702011c0eb004631c4136826301d6051c2c3823d07260c0459a8b3116121c8c368847500360484872860312de24744708f2d27861662180c263028e0c040de92d8860308f4136801b004a098c0a386310b7226a45878bdd01461454546428b820e244a11ec26d047a0a2c1ee42b995ea2cc45638a9107a20da417f428b81d60eac3dc86b904c6051c2c3802500360484301828b2b6a2bd45988ac7161226c470184070e4611d454890e525f2434483b836912de1d3c3a686370f4a1994331849911021ad43a58599053302b41a4428b8036180c13180250c62081a11ec263047909b60a380250036180ca51826d0c6242dc019426d804a051c07583dd2992098c0de801b2946180c5998747251e00ca131c147004603ac3eb8bcf25b1050e0d68101025903ae0a3858701d60a64969828b0036180c2bb826d04c6008c3eb80130532051c15c896f11c221dcae481e9060229bc0a18ebd27ed0c0619186d90ba6128c73e42b98036180c682803284db03ac0a382b9196e098c011830116262c3c3918ebd04d90c0600d860305720a6407581470b0e4b4c2e98a6714ca2e7c4f342b9828e0a6413180eb004a1454ae294a88533098c07581470046009473d87d7053214545ee85b928cd0a6601182631cf61f5c07581cf0049098e01182b90fb6399c01182b90fb638141318025014a299c0a395c284c70ae4708829922a6098c54242998036051c075858700460a644b783010aee161c45994b1060e12f214cc0eb0572051c0118e11003615dc01290e5207e0a641818fe5097a161c84c945529620c1c4598847107e1ea44be8919124e221481695c927e6503c649877f1a250c0e011858701d6051c180cfe5281e198496942b980460ae43eb903d00460ae43eb8769051603ac0a38587004a3f94a0f93f306020c0c00d86610aee180c1cf87c3069a25bc23a831e857303ac14584410b0e0094019849305720ecc4bd8e03122e364a220c02508f2006a145c14727c503ae011916301d60a2c00d8603028e008c01287b30f721f6c23c83b3088216e41a640eb8516006c30181470046009435c86e70e0203ac2dc92d50ee20d32075c01b0c06051c0118025152211043ed8e67158e16bc075428b828e4f8c26486f9051600ca264d09307b912f6ad68aa887bb4b640a3c01b0046051c07891630b0e0f740b09137004a51b423c449991ba238460688ad18b2382c18e86d288f3508423c8a7314da29a42038f9688f3180c0659095293e16f4563414780464f042c383dd0066009423c814715662adc5538aad0e4642e4318801a828f161c1ee847924c200cc249946d0932161c15c897b1152008c0128641097a52a453c8a6d0a2a1c8c2008b8114d240648b58c59028e459225ec4990612009406584bd004a573457d85150e462e0481a44bd903216f44d84499804a27140de8a7d10322bfa23cc58700460f743ed903308f2124e01980f9004911e673990ce87bb316c0824323805a00a42cc41b1832604a2011c1b100464734011858706460e4ca578b8e86470c8c0d8802307ba172c2e78aa928d6299a1eec3230c1a009423c801b0c5242dc1ee44798646161c0d880230c023ca21eec6290aee183466583e112de25a468e88e1181a22c4161831d0be217cc29786d3106e23341ae859908ae34f20d8c32308f206c41ee83230046189c23c81b1004a1f2c94e85cb0e8e2c444ed90a487bb25ec61983dd064618340199289292a13e223cc4790de656c223cd4d92856008a1eec02307ba11e437a80a088f3161c23c43dd8b0e0f7423cc105171d0f76011839307ba1c0488443dd83620c8a1aec0af029204fa011c0230646172c9da402386460094306801b0c52) (q (ReplayFast.packedGroup 6 0x2d022c2c01b168a1b8436586d716162d048b78b3e886b1b2c3ac8b4087bb0f3412287c10ada1c848d941c580362d140e2855c865f177453a42cd8e5a17920e2c01b168a0cfc01d843483131ae40c38b430fba006c5a2879f1ba636a41228b0b038a1b84028818915250a3e0da8dea830f2b840c38ac900362d145a38b490ae20a3c5a0832f0f5e255c5d78c0d12b230cc32089b5081a0c3c74e83dd18b240b407483a3036e247c2ad8b1c830f2b8400d8b45168e2d242b8828f16820cbc3d78957181a061c3e782cd0c762cb2166c76916922d1c00d8b45051e2d040c38571065e1ebc4ab8c0d0f9a1d142c28959186626d42ad8b1d059a45547f3851d229e3dfc19d841d09de007403890f70e3d0cbe3b4801b168a0cbc8324585871a15c42918c59193213344be8c610b09061e00d8b450ae226d41fd841122aa2a4c0c389fb163a25644ab8c33181a156c6288b2c851f2d1c5a4801b168a15c44da8b9b097230443a386c312b2255c59f8cf9186630340c085cf15922b84147855b163a27f416645cf80362d145a48b470ae22e6c4ab8c0d1dee2b82197c01b168a1b7436d8a9316160e84197458580362d143d788cb20c90f765708baf181a006c5a283dd061e3eb20aec15d030f0b342a8415f871a3264223815f030e4c7a166c38d1c8215c400d8b450b0a3b7c82d833514ea013c2e791ab140201cc046925d167e0a845268b0b08fe16742fd8ba116860c0c8d98bd3059a288a2e7c61d071a17dc0ea82ae8b0b0e342e785848c03177458545858b0a29d22f3c1530ecd173e1f790fb048a06dc0708d1f0b4a121c711457180362d141af84450aa211d458e85cf15ee15c4549838706e229d456481b701c20c147c58d1f20b60a9c4bb8e23048a43ec6c185691c1915c6222801b168a154423a8b1d067610d62b88a7486b73dfc30e83030ba61f742f68655035e179c21a85f7045600741ad45f7987609f22f3cf7f05fa112464c894b0a79174e0db85eb048a46822e7c01b168a0e0c1c28a93067629d22add0190d5a20e224ec7450939132e33088a511f91116557855b0aa106ae08f81ab09950c4e3848312835706ac222455b80362d141bc8af706ce2b241af837d15260dfc53a815d0ab6172e03f8ae08b6f19e419087c08ab725ec2db8b2d00362d142ad8b410b8a2c2c2729323167e167c5a1455b965a006c5a282330ab6170e0db804d0dee047c450836b00e516de3128b490f961f3c1fd810f16861d1c8458b408b5f006c5a28b2d0b76005c2e28b1d063e2c2a2d0d1ff15c1167e25c8b488b23006c5a286cf136a07245704311927a0c441a34585803615c45a24573a5ea4f2c8a445718b922cb22aecb2d0ab7171458545598e0643d20e0d30d0ae21a8434f81c10f761d6c82588ec8aab55b45a440758db62c2c8b780748aa3006c00b8b4485d721ac17545338cd21d2a295c6bd167d149e3b091288a4b0e84884451783ee1bac86344d181f22a12264c18f27cd11f62ce859f090e51fc0394403809a09ccaa7822d0022035451f43b58d4e286c89942c18cc232241608a4085bb181c201406b95ae0ed4567847d00d648dc16e87d718ce56ea035c2dd00d629a223ec47d05ba29a4ad394f4897b278c251c3a50a010ed61da84c9094612f44f183a509262a8a1dac4c909a212f402b8023158a2b5c3208ac115a20b742518a87133a12dc4f18ac7076a2544566878d12ce006a268c4c9159645c4a8044c989460b743768beb1ab63562251c2dd14d201ac24cc4990dea015c618904715462b5c16e8a691582380c1af8fe515a2128c5668bab12ea1ffc9c58969181a2b1c7058c510da6015c24c8fe515a2411c55186f518622b042518acd175625a46068ad705ba29a46c990b3158e0f844b78877221a26743c085a7116512f616e95ba8947126402b8023158a0b74534916f29e9126624c8acb00ae3baca50949528b2004c55144999b0e0b762648aa3097a2b0416e8fdd15861dc424c42dd89922a8c25e8ac10ee22b2c25187d905ba1ec4a5089b72a01132616e847d145a132429589ef0e0a5282264c47d145a2b3407084a305ba1ec435c87071c062b44567866120c616842fd846b20ee2b5225ec42309460b743d884bd1b5a380c5618147093112f621184a305ba1ec425e86f91d3e051c21187e4897b2a1c16e84a3159a2b546e18ad10fae1c14a808aca85bb0b743dc44a39cce3d7c5e787b315822a1c55184a315861c1475b8ad1159a370c56a44a389322f3c5518f5f150e399c56087b300ae051c37691810dce370c566447d958a0eee011805685bb0ecc54383ab15460ec45608ad505ba2b446e18acd15ae08f401942dd95aa11f45438ac9133a298c3dc87b315820d7c1d587d715ae2a8c565919f0bfe0eec4b7896910ee303445882dd1e2207a456642dd87c23254305832d0f4e0c2c2f985f11a3a052429782dc893353fc565447d8e0e4fea23cd31d2afd100e47d896f0bed08861108403068d101630a85e482e3258c3ff8957175e10140b8842a88eb006c3398b4482e71dbc484842902e610c20c4c5670ada1f749a98245184206240da8a4b08f911661f292788883182430394cb0e8e25f44bd897f1a1230cc44788d3128a4c3410a8ee70b9a1fdc43183f50e2e17e418b8f8309d21ef4292877a8577256415d876d155d0f7653a8ae106e6) (ReplayFast.packedGroup 6 0xae4295852714ca2a5c7ea881723fd14ae5368afb1faa1c8c4b5887e8a4f0bfc6ae8a79147222aa28fc03700ae0094019926124ee09944f1835f09262a145538ab308020bfa132c0570026433a01bc05712a245bc0098265006d13d6558807f10fd09a6134848289a7284454844a792622bd224ec51f0a261c7a06cc05700462c8c0128423151e2c946d082e729961d1c36380d912fa4f145838c4b08fb12fc2da447580461f5c7f28c7700262aaa226c02900560cb2222c03315d510fe0128b7088770de47db442783d238ac01e832502aa02a21acc359146600c214cc5e520f105763dd830d02b90a1e2848732816302c414c404788021f5421388370bca0a1c7c9400998b20c3c02380090ec90d8e20083630c863fa221cd313006110d636e825c87bb0c343a5432f8c5e1d543e542e583d20ad2169c6a10d4a199c25342bb871a0d5200dc55108ea006a136c1d71e15062e35286691481044e1c883048037006c15d4075a1f601d200dc1130316006c105cb3f16822d0c2cf8b4680eb082c23e401b8226062c5a18b1d00361cf418f8b1c80370c7c2458b4100ea2bdc00d8b4504da2a4c1c1868f00ea2bdc00d8b4503ba08145578ff522222d1c060895907c2256a136c70304d9062e58e818b1f3e2cfa0c5cb470ae2006c5a2807502262d0457b8641136a1af43d789591866062c3e08c370e5e1cb43b385552655062e03a8b4715ee0f4457041138226062c7be818b163a2d1c377856f00ea044c8b78b3f15ee2a4c3ac8c57218a0b4c39086910f350b4e00d8b450ae2074c4ac8c33210a2b820c5cb1d00362d1403a8af7168645bc8328b3f168e15c43d7895918661682089cb1d22de2cfc03a8af71592044c37782e48227006c5a2807515ee2b241b68b1d22de2cfc59686930c8226d40c58a930b0a2d1c2c881d3168625644af895712c615bc6198c3d181a2ebc3ff8b4905a636443e69333265631643a2832f0e421cb43cd86a310120b644228f2f1f5e10bc0d2811311110cbe00d8b45152601d457b8ac906da2d1c0e98c61136a2d242638aaf12b230cc99982d318da2c742c286410f261f044ee83cd0a0e4ae41db42e5968616445a3418b968e2d2403a8ac905a6062c00d8075168a2bdc59689b50b9216b453a833b155e5384263418b80ea2bdc8b78b3f00362d141b68b2d136a317c0c5897b1866172453a833b155e0c1c4648675175109f6105827c8577006c2ae8b44851f1e64327879a8317006c5f78b44830f0f84468830723cd01d603a8b4882bb160446a4075830e01d43a2815d168e15c45a1801b168a2abc4da8ae118fe01fc15d897b0f5e2e6c5d686b91682478c564418780ea061c3c48b47031617ec147865b1bd50a3e3128b4900ea061c5a3818b0bf615c43ee874500362d14346828f19f1062e2b88075030e1e243c587210fba006c5a28d19051e197c2a4865d00ce062cae3844c851f061c03a801b168a06d40d78c9b0ec2173a0c3c01b168a01d40c38b0b0f422a4c21a8b4702ba2abc1ee801b168a0574557818716161e847658a92838b06442104189860e3eb20c3c07500362d140ae8aaf0eb22d1c5a085710d920f743d7407582ba2abc00d8b4500ea061c5a18b4703120cbc1728a930e6a0a3c5a086cb03890a3e03a81871686062419782e515262d1c3ee815d155e006c5a286e50f2e15bc58586e1051d0cbe0ae8aaf168e2cfc19781c5838a0f762e58958865f061c5a1801b168a1b5436b8b0b00822a4a0c4cb4702ba2abc570807f12b206240e2c57100361ebc5a24189830e2d0c0c4856f161601d400d8b450dc22a4c087832e83130f340c38b430fba06243908067038a2cfc64d81b50cbd07160c38b4300ea006c5a281c51526043c020860114e907165a3857100362d140ae8aaf0dae07a46354189879a061c5a18b470ae21f7400d8b450f2e1e7435c843f186e17ec32f4187968e05744da8b49030e006c5a285710ed22e6c0e2407582ba01d42228b4680eb0fec0ae8aaf0c82006c5a28b49168e01d41ee8b430ace15bc64c8b0b15922b846b6807f10fe25ec3c88fad03110f7600d8b4516922d1c1fd815d136a1da41ee41898b8a244203ac43916920fec00d8b4500ea2d0c6088189038b07145a0443980362d145a48b4707f605744da87dd16860f766088b41030e07165a1801b168a1ebc4fd86b90db641945498b0b0b5e45bca2391fc83132d1c0ae89b5030f0aec570407580362d145a3807502ba46cc3cf87210d7206243d740759692006c5a2818707ba2d0c0e2854d05b20fec0ae8aaf136a2d1c6088b4118fe558c5648075060e1ebc4ac895f12ae30cc6378945181a2ebc4c385570f0a423c62c902d0e5215021eec15d155e006c5a282fd0ade2a4c58586e107b907160c3854d00362d140ae8aaf038a0bf42b78a93058e0f765a3828f85122b820e2cb3f05b2006c5a28b4320ca1ebc4af89450f0a1c8c5a3418992b230ccac9418787f6057455781870c4a2d245708b4700fe577a0c3c439087619720aecb49030e2d0c5a3857100362d140e28ac9060606243d789591866057417e849d23660f74147934c82bb2d1c0e2815d159106260c38b4306060e343ee801b168a1ae40c48a930dc21b2c36b8b0b16822cfc89e84f50a4e10745114189830e2d0c00d8b4505fa06242698b41000e14aa2e7cb3f0d7a))) (q (q (ReplayFast.packedGroup 6 0x24604883ab019f004ca474091804a004c0678627002600cc02b80910bfa008c85b8af2819f00cc01280130756015c01186271b2625ec61980cf08f627bc57985fd187d033e00987e5179d00de01b808f00ae008c0678b09163602cc9de40cf802639cc5f587e4806f004c01b8f6f006e004c79c40378166023c0098033006e2fac067916f00ae16fc51d40cf8036023c02b85ff006e076c1038024806f006c059808f03b600cc1c989e3004a015c2ff90b7006d02ce2218964811f004c0198af9011e042c0598a95019e03645a78b2f01de0e4c0359233110222ac6ae805681df004c059850081b3004c31380d912fa004c019831b004903660098b2f00ae00cc57c80cf011e02cc54a8381021621dc440923307262ac44ef8be31e222d2a067c08f00262cbca579508806327ac0dd80308167033c02b80b300262cbc019839d075213d40c240cf8bd2004c0678b2f011e171c89b8b0c819f02cc0098b2f011e042caaf9233110225f48cd80248167004c597808f021600cc01280570c4e0c6c4be897b110201fc9198ab113ae02ca052c8ab12fa401c2178c59063a060a047c01314ee015c0118b1f014a023c5a6850129ce02444f740a58026033c53b408f802629dc02b8023163e1a4c019808f10fe522c0488ab10c4e068a048d0930026444c0708f8b1c4602448828236811f004c53b8023163e2be40198c3300fe2ac41d59113145a1ee47118b4b0e0a47fc4f34037814a2bc2009c0570046004c01b808f1556411c02b80231dd651646d0408f806e015c0118013135a2bcc0a3808f2b3a29c2047c0570066009410f88a910fe0f4420083770856023c28a8498811f0ddc74e810d10f900de02b8023002600cc5798a8f006e2aac012821f11523fb45928fe5028d00de009805700462a3c4d68af30066009458d803706d20e040358a71212639ec35c87d7164a023c591801b05aa048415c408f80ae008c0098e7b0fae2c940198af307a2009420094c916420b5439194b4806f015c011801316362a3c579803700d6023c06c8beb020a50c206cc01300ae008c5798a8f006e01ac0478393163600941ac801b05aa0484074847501b1023e02b8023163600cc1e88025080239ec3eb8b2505fe0b9c59084292992229c5918f1f003500de0098057004600cc57983d1004a100401b8bcf0fae2c9417f896d164253245914037861e0cfc58d8af307a210044d6943d14e221fc4408c33111e22ac4be9085187e3efc62c8d8f011d004e0198057004a00dc7f291630fae3bac3d987b718ce1ae41af801314620eac719805510fe22046368c33115625f46c98c590036139ca9b86310c6e3e343308a9115ea26c45848a7319c60f440cd4055806601ac1878f151d3a3c6c78140138066015c01b8fe500262a9c55a87d718ce2aa48b193a71dd62a143db835f155a263c5e385c713ed00de01b805501de082ca3a923f00d638cc5c081be841700dc02a80ef04ca1454701959d00d638cc1af81bf80ae4984012803315ea26c45568a73094e087c412810d1a7503be82394592b690156012803700aa51648238c5b17ba171c19d94c480ab00dc0128057006603bc13285151c0656740358e3321660d7c02a40ef806e009402b803328ea48fc0358e3321662e0402ac01b122625f44bd8881043e2f0c5334037804a00cc01b805501de06fc07c820b24ee134436f82e713320094019805707a2100400d898f0c62244c4c187ff08520d7c74f8f3f047a2ad2105c1bf01de015401b83c7041624821e3ca2d1235082e51680250066015c1e8840105ce082c64f86b90dce006c318857d1226260c3ff84290702264453d82b98e8e08f6220928e841700cc02b83d1004a10040358f4d114e30340e7c913003506fe0df802524ee2a44019805701de009402a823d155906fe019805701de0f44012840100aa28b40df8c9f15222cd453986e705ce0e0459984290e8e4a120dfcb35152200cc03592f500aa015c07783d112da47c459940ef806e2bc402a802515ea00cc8568a2d2a1d015601b802500ae00cc02a8af515e203bc91a4055837e01540198057004a10041e8801b039e2a4417f8b30839f0f442008631122642e44c187230ffe53920dfc037125101560df805515fd06fe01b835f0f721c3c0198025037e2bd457880efa15a03bca8741bf806e015c012803308020f440df8a91152e5514ade94b4837f00cc02b83d1004a10041af87b90e1e0da41c0806b039e110c53c8a730e4652d4023c631003500de02b8025006e147c023835f13c6573402a869b06d20e0403594c51f163b4c0709105054e28ac2d2405593ce0e0454d4047806e00cc012804713c657342008055122e1f3a02ac057004a00dc02389e32b9a00cc15c8a9b16b22d8499e84a50cc227144f383d108021ee435c851f12fa25ec4c18d091866223c3ff908523ee10ac105850b0bf6065402a827d033621a40df875104fe1a7c1e384a10fed0ae61e884010d360bfc1738b5708524f5494240478a3e00dc0198057004a0e4c1d5806b1c66011c29382b907a229b47ea888112fa259c00d40478a3e0e4c1d58037008e2a6a047c50b0335011e019805715fe0f444e2802500d638cc59a808f10fe2204619888f115625f484291f713b210ac6c789130a16054c02345278a3e0e4c719806b075600dc0198057004a) (ReplayFast.packedGroup 6 0x272a249c0131c491246009919688f7004c4ea42578026095a23ac0130a1d091e009824684c3004c1304443802638da092c0130249110600995228833004c46543fd802656421e3c0132b190eee009956082b7004c0ad43b780264e621d9c01326c10ec600992ca875f004c97543ab80262df21d4c01313750e9600991c4873b004c5d84399802647f21c9c01324190d66009925e86af004c1db431b802646d217fc01323510b560098ffe80a7004c02942b980263db2158c013140d09ce0098a0a84cb004c54e423d80262d4211bc0131391087e0098b00842f004c569420b80262da2103c0130fbd07f60098b6e83b7004c58a41d980262cda0eac013164d06fe0098ab8837b004c53f41bb80261c4a0d8c01316c5068e009870c833f004c5ad419b80261c520c2c0130e2105f60098b7e82c309cc1d68050828f004c5bd4121957617fc558410d8026282c03b91a8820b447496240f380262dbc5768b5d231e2a7a078c67118c903be384954881db1ebc03f895881b3171458740cf80262e1456940b3802644cc569958b1601023e0098e2880d7004c744405782fa106202ac805150100ce1c28a82804b004c96e40238b9229b200ec8950027008c01280330166007425b8e55004a008c01980b3002631c424d801c806f0f340ee91a2806700cc009801d1666008c63885bf169900ce00e8013004631c401b922d006500de00e85c700670074009802318e200cca898a76806700dc121869300660094011801d096e004c2488a2d0e1d00de34980550d2600dc019801300460094638801d0b7e29dc516937a806f1a4c01b80558066008c0098a912b6a1c0450a40378b8e0072019c0131aae008a012c037002631c4011c023002600cc37a851518620094035808f00ad00ce01180331ab6004a019c0330f5649dc21f4033802600cc1af912b0a0100ce0198493150900ce067801d0066015c5018aad21e62ab400e80550025033e06784931565033e0118013042e015c012808f056201aa047c627003a00cc717897b00fe43cc5564037803a12dc5c740238f5610fc011801b003a00cc01b806b00ae3e6c7bd40378046007400991cd0b7e004cada949523b9008e00d8023002600cc3ed87d900ae2ac45a68b2f169e009403f897b2995008e00e8013004600dc55680558ee24a8201bc01d004a00cc02b807f10fe0c2425b80131cce3af43db806b06be0ebc2068f152775008e00e8013165e399cad2401d804600741dd8b0680470074009803300461bfc618803702c2361427c4037a92a004a011c01d00aa033c06c80330046023c27c402380461c1401b40d98026033c0fe870529c5033e01180131c2200da011c01307321bcc0118fcd01420412011c01300ae008c379808f163e2c6c0128033155613e403f823312f63294660408f8f6a004a02ac01d0026015402b8023011e40cc7f28985240d023e00e94df0025015603580370242009401993c100ae189c011898b1cc500de02b80231b41007600e8055002600dc0098c83002603c4ada4055803a2c22018c62d113500760098033003a00c458680571d7a1f6c3b88c71004a01ac3db8a6f21662aa4206835f00fe41b2018c013006200de6d789e3075e128a018c013190600c41cc83a521660ec41d78033254e0092018c013136e1edc3ed937a803b004c01b839900aa320c6d689b713c61ee402b80250d72006c00e81bd011e1a6a00ec64100260e644db80331b5a278c5f984f9190600c415781d503b246946738071086e0d5c00e9241093a39da047c05703b600cc2be85ff011e1d1c3a689c116ae1c8c49c914712d225ec4588c5d016f17cc3bc813d07821e04857408f99d64a4c4be897b0e461cac3948d0911a626f45ab930d042a023a02ac03700aa145402a8e1f002600cc73380b327a50156009803300aa387c73380250fb203e45ee8a2d1551023e0ed80330afa17fc50e40559c3e004c708923f17ba009201bc1db002600cc03580371cce009402b87d9081a1f3c4bd8c3300fe015455480b313de286c5ee40558026399c3ec849100ae19047ee870b28fa46b48d083cd180a006a01bc0371c3e004c641806b0c820154ad3805700660094a6280f30a7203b202ac4bd002500de00983af1b5a387a009c08f00262bd4a8680550766033a009c7ab087e00cc047801312fa245400d40138026189c06c80b700d603bc1b08037216622040198e9d01d20f3c43b8327018201540098e2f1fae260c1d987ff0362334206cc0ef021a02dc035836100660f3c43b83fd110200dc859832701621134047801301b21ff44bd89830ffe067c0a38f390b0e209c2bf86631ce1051e05b806b01de0d84019808f079e1ff44c187ff19a2064c43b8881006e42cc74e80e9064e030402a83b302510436086808f00aa004c59889af14f251b47f9410d816e01ac01981471c5e04344be41478026189a086c0b700d603bc1b08037216622047ca821110ee051c01983cf07fa01540098e2f1fae260c08687ff132d051e05b806b011e03bc01987fd12f601fc02b410d8e0200cc1d9827103ba35a2077c037155a01540478fbb28da4f7a001c665000503662008eb4816f0154009924a812301fca2940558026140401bc0b7006e03640488c5b0026189c02a40b781b2004c05b40d9811e024472a4055804a38cca0b948d00a9)) (q (ReplayFast.packedGroup 6 0x8dc2e683e90f8225bc48e88770cf20cac33282370d5a11d406285cc84eb1c840fe87bf12de21dc14283e7279e09d2261c91912d224fc46187bf0f820c841f4867f1e5a11cc4ee85e51ba2339443682e98e9e0ba21a0c1fd041608dc2db86070c120d0448c8969127e230c3e083210cfe1be43a7880b09861e1237cc4c31d8d0d06318857d181a238c4898d9118a241a41a086ad0b6a173425d83e703d63dd22dbc1fd1b66111228dc57d03b1026e24c8659096a004c1af809b0a360e9204dc01f096a154432c809b0a5512a633087471d35026e11e81d90922098410581fd097212dc0df82370e4216dc2548c6d1866230c3e0809b26a237a40328321117a3672254c7a311ca25ec6288de318ba41a435a8341118212a42da45b783fa06fc39085b712f61ff422245b798da30cc2db4659896a007c009849906be0d9c11490cf002e146e02681b71b6a419c9d0818f0a36019c9cf93ce8a371bdc32c865700f215a49cf874283db0a44405828d19c611cc436866503da19fa28bc5d722822ac2164c04d1bf236fc28b80bd095a0b2225ac6f90a72007c25a836724aa12640098e57023e15542eb851b15611be600f84b506ce4e0a311c46312f515c617b82ab269115962ff801a8a3701b493744dd809a1c0c2b18df91c923762267c91303b112d60fe801f0a560dac0ec847f12f6073a23fc1bf08c701fc222436b881a111213bc7290bc909d6893832a8483174429c4229813e15520fbc5d70aa9007e00f8555042e027e2e2857081271c2417e80970aca34a4114401f842e495400b8093042e155c24c801306be01340db812f190e007c04f94a10e060b2413a81f70179027e0268c87036e419c0c785c30b3d007e24c804d06be004c0db8571042e007c2b4812f099e0dac03980df0b7614e2049c49900260d7c10b801f0ac606dc049809f08c612d4120409f893201340098217003e158c1af81b70126004413b86f7045a136c04f847f0b3d09de24c8013042e0d7c0db855701260904a5091310b3d024e0268092803f49542ab8499009a004c0db835f0a5609dc00f80938126419a00fc04d190e06dc8d3804d036e04bc00f901d02ce118c12094a12262297a231c1b7009a08b4256809f20cd09de02681b7025e321c13b8acf0dee56e426e84df20ce3b7426485c302ce146c3114277809a06dc097827705ee48dc38182d709ba09d426f807303ee118c068427784ee1c0c91b401f809a407426e84d702ce166c381801f197d155e92a84990026155c9918045146a0fca363c6c70d86099237ac31906fa0d52379c1d906fe29ca376c07100da188a373c1af0ec11b86706808e8dbf0fec08746d18b72076a35dc0af0b310d961b281bc8d4f44f4a3d8f16849309243c1416185fa058482846a1890a1a2234dc6eb1be51a461bd81bc8d1b06fc1d482d513a60992341c13b026e1502340c08f0226376a313d52515361b84589434d955245bc9c2431f863e21d4aa6431f869a0c7c3a089e88bbf16ec5554557a4aa043c24c40f781ee1f1a282c31906fe155c03f8a8089cf15dc78c903e86d32e2c10b836904c9100e1d6845102ca04a2179c23910c10bbe3be85050f05083657a821f0aba005c2e4916f0ade29b4022804d00ee137c24381f321f601cc0d98bc501be08fc32b818f1dba0424179820d0c4d07ce02284af009a15bc7a082f908060aa40f9879b01aa28fc3b0422f95ea005c0098e5309ce2a9c1bf8a6d045e0d7c2e28af10e120134022856f1d2a151c2558e312a5a157416d90fb274508be57a8757154e0dfc5368e530026139c00b835f0bbe08bc026814300221a042ae848b05dd1a062b184df0e060bba339c57d0035196e4b48cfa8bbf2a9c1bf8a6d1ca6139c24a8af50b52196c2ef82ee8cb7139c57e855d09162bec330846b154e2bfc32d8d6112324d9456c465b95fe1c8c25042efab9a2c120e8c7a503a10a3614682ee800704ec0014001861600022b0c6c714510ed637583b4832b06542b04077867601da21ec4071299000600088b483130d9c0c441458826051203cc43d00f111be7b9846e8c674d4440a43b5940a0ed2159c3d905650d6e1d0835a8ac318cc4e341b98dde06e221bc4370ac1193e1cb8d7e8c97549c0fe4643a636085a317c8c7046d18b637e955c83e30e440f8425f8dee097a315c02d1105189e37b954e8c1b0de4a8d4601a33a076220dc41b21950a7e377829e8bfb1bdc8f1436186c2427a233c02b08cd17a61c6931e8bbb0e3cad745cf80ce1fe222fc75f08bd172e381944685e31bac17840db8d72036a086c10d028d16be47a819e8b434ddc0d8459fa5da085a0a7c297029d164639e95888b0b3a340ea4571aad207622aec831043d155e9c484448aab4c240ed4551a43a067a29cd30703a914ae8e8843e8a4f4acc0d8451fa4da10fa28ad03103f9143e71c843e8a032e240ea44f5972206fa1aace4504c90b2624085de845f004c7298aa706fe29b457f8af5045e013427393810d860d7c9368f2b06aa0fec1648d8d04ee1c0c00d892b15f5139e553837f14da005c729801306be402425ec04d028612f2268c76113a512f6119804d097900d602686f7006912f637b8851006a524488c4035846633141b580351b35128e2e28aa889432aec0fe83791605126e36186a080f738bc03d897a8027004c5c144998026) (ReplayFast.packedGroup 6 0x404c45288110b76157454887dd036e01042a480ee834f1f743d082fd00821c846f587450eba069c34e44658082113c3ae41d188ca10fc0ea81bf033e07f41cc81d90b72076c315801f0eb20744020855d07623e5c00d41d1842e07540ec85b903b615d421f81fd046e09940e8855d076223a20e8c26503d21d6410b83070ade1bbc0ea81fd046e1f7401c932300361e5c2fd86250e4219f422283d713e6103443b81d08cfb211c48c8873268619f2315c46503aa07642dc81db0dde15d421f81fd07321a4c3b4875900364314301863113fe05b468b83af207e1fac4b4446588ca2aac5948b2b164226b46ed86ef0eb218ac7be8041158a15743fd82628c572ca45558a8f0dae0a2456e44658b764e0c38387591bb600945988b3b136206645488f7d0082167c2ae84a7060e0f8426385950b1a32544598671186d066636b81e908ca25646368c3318de293c4619099205230bc2e6862b03310b960c482e5150d1c2e57a84c7158d1c1e1bc801f09a21bd225ec39b0bfa12f2382c26509a31f7417e8395089e1342381c6650cf11c062b882fe889f06bc20e844e8dff1bdc0d544cd9932133237cca7106fe2aaa351d30306a9027e1d6809e8d3715dc6f646598c622c22299ced90a66235231ec38f243500b60168029005641844cc4601a4ea2b9c55a88090f9a0adc9af45ef87061f822f6cb2115ba2c6c54786d71bdd172e6068baf063a170e7d688088b631804598458fa57a2b4454d919316c116061bc93848aff00d404e452d8c6a14b42f8442f985e1e02044c42f011210aa2b8c6f72b550ea610f837707520b542b881bc85370bbc14d4571806a09921bac37503d225644af88bf187a089ca7740a9972e25646378c6d0d5a109c520893d0152072a264c5b10991155e1858a408aab15d44598307042e00d42de81bc8aa7076c2a8c5b903a9153e0ea854d83b614fe2dc81d885370a6c3c145398c822442295c7810175146620083cf06120c9463a887305b230347f8879a87bb0c2c1ee451796ce4aec3e743df86121f9c3fb88670a7e18820b1c49502c502a61ef80a8899322fc0ae44c387362f2a25acaad0c622792117c22f070a4dca24cc1dd1b6d10862108a6c806b0e6c01a447d972a2e5c2d744738782244c6088b3282d32af40b48aac86f30de41174451a7fe55aa223d1b70b5e1b3c5ca41e783ce3672210ca7314d6545c54143c794e6244c54143c196da244c59a43bb960a2a0c56b8aef19be2cea1b5c6ef081d0da6624867e86cf038428c43658bee01ca00ec01d03b50d0611582ae86430da45c6821e85ef005c0868369043d0b3e0db85ea859300e46ee8fa8855b08e415742a98f4e0f042f94271842e111412b90c284df1a8c481425f84de09c43848050813744b4046401f8036026c0fe809b088a026c0ec801f037e14ac127c63100f5090603f90d880f3047c37b804d036e01e2114c7e7049e1d2a103c40d0e3107de84787cb0a521f32084c63103b103d6041863c81771d3c05d40ab8b7e076a04dc01f06ce2a9404d8108813f06dc164409384be0254049409b803e0d9c55e840d0136073c556409b92fa220407a801f06ce027c5588013036e0c3c24c8abd081a026c1af8aad0b8a15540268db520ce03a40c7834f0422170a04fc49904861904055409b803e0d9c12090cf0932007c1b380f50026026c04f80730212047c06f82a8813f042400f83670932026c2ac848d0aaa16742eb90fb1561026e24c801f06ce090404f83cd013603d4009835f05ee172c1008555055a4d2c2e88539253e03542eb81f7036e2ac20fbc451088e0b3c210818d2272081a04fc017064207dc04f87450212126400f8367157a026c07a801306be06dc8708f3f0452013408f80799b6a419c0c7818d114201cc2c78079273d0c8624c83210e1208a2190c09f003e0d9c24c8abd1e7e1bdc114417b82f61b4c488813d0bde1e0445941f7813e126400f8367157a07dc37e86eb1e7d07de084809f003e0d9c24c8abd013603d43508d7301aa07dc79f916f0d360aa628b855483ef026c24c809f0e8a004c17e87990fba07da04fc7ad0932090c05582412ace042424c801f06ce2aec07a801306be06dc154809f0aaa01346da8f590aa21c8c6d290670a9a1322154cabd0bf62004552424183ee155c11441f78932090c0554109aaf214e204dc0f5003e1264009835f096a026c17e8275021215541b381f715621f742b882a9048107de0848499002603d404d84b506be0bf413a81f682130424295823d03fa06fc390801f06d6393ca5a83d70889042607a835f0026126425a809b05fa54c403387dd0ae2043c0db85ed21d2197c03981910ace1e3c2018a4b04e2042488742a9836e17ac938427981be37aa13ac04d0e1242ac154827881eb007c92a8365037d03162a7874d1a4a314204dc0130cb214ac21184990486007c25a8551037e026c0ec844103b60c1c10582370e4207f425c8341098630345d788e31b22314484786ad0d6a1b4c4358855018a0c840f181eb0f820894146896f12e2369c4a2878501ea22cc2bf858108e903d63d1878101ea0d3c3e4847c818b082c62886ad10d61b4c0fe844103b608dc39080c51eea19fc1f383e918da0a342f289410aa61e12062c6ad11fe07f422081db0e4211ac1e383bb08e611b4062805f04ea16fc30c40c58d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a543148c25065e314a006ca9b02b20d0a000c1e9056a0bb412a8227001a00043328d5f00b108ee035816b96d61c8480281598fba1bbc0b1856f1ee243ea0abc50d0be105463778f8e826b055c0ac832c819709bc30d40318d2600642c38abb13322acc55e80311546032c12181510e462e5c4ac8c330f8204d42119260826b07b45d08723172e256461987c102b2255c606908f175e257c4a2888f18da1b3c09a85d70c22378c0b58275052a22e46ce41ed97421c8c5cb895918661f040ac8957181a423c4af89450d9e433430381ed0bca05ac18e827483db2e843038b9712ae30348478baf12be25144ac88d30e461b3c14a8291179a1df43d187a50cc640b413a86b5119a1e0442a84e921ba0d1c1a587c91ce9054600d8ab700622aec0a881ed047609344bd8c33271e2a92126c451157908ee559803102a24ffc55e866f155a42cc83541ed957a1ebc4ab8c0d08a10546065824300622a8c55e8ab302a207b436a8aa90126494a112cf810dce01020f6c42313322aec34987af1a322564303860918661f040b58f8d154905ae3d78957175e30344ac8c6d0bca4094429830f081a021c7d683110449054606586f10e421d6487082b0819700c45518abd1566266455d80190b0e2a1436b81d312b2257c4ab8c33128a3034065872317420b8c3e0815902a24ccc6b28c5f0c8a140a0a8cabb17422a140e9895918661c8c3e0815913322af41718957181a423c5d7895f128a223c63686d7026a19043088ff71bc613e435a902511760a549a38d9c826b0564391823b0f4a19948168275106e219444c88eb0c32018c13f83eb081a05ac74e40cb8196006a090c40d205a170a065cab3150a074c4ab8c0d00622af42288ab715662a1436b8abb0196048468c40cb88462acc54281d312c224344ab8c0d0dae00c45518abd13322aec39681ed186e032c27c8ab10fde18a46f181510586175c09a41ed956e04862fd824d024100c655e8ab3157600642c3829f0e462e845cb895912be255c6368c33128a30343e082f507ce498455d87230f821b3c4cc8aa5203207b40188ff70c661f3a0f6caa520322aec1ec84230486056439189990a061e142fe81ed15510f9e4cc8abb0eda2a9217acabd053e00645598a850b0e2aec4cc801b05c72e843918b9712b230cc3e0815912ae303436790cd0eda24e430382e3204a1734705831d0d590b8e5cb895f187a25144ac8c6d0d9e0a54171867f0f0a10d42628d32853f2acc55b829f0dae3df4542429f853e1ebc4ab82f500350ea62b786ef1cd10bd660684b515790a7e55b8ab322c22a1436b90d3156e2aec0658d190bf609360b190de8477056433c932d052a1d9a0b1c6ef007248c40278761053e36a4078c2f50021032e55b87dd0e421d6486f856f0dde1e5a00cc01902c60e940a380cb01e2058c00c81d5037e0ea42a640f182c6007c00c831b03aa17f42a640cd8212028a065c01902c6082c0658441092610fc0ea81bf033e07f4126896f10ee03341d781d901e21552066c19f0416124c22080cd12f609344b7887710fe08dc0ec857518a217f410b8307205a423c45986d30ce210ba066c46303f9032e0b1843f033e07f400c820b0e4607540df8237047622a44a0897b0196087c1d78bab18d625bc0f181eb123a238406683539c163be413a40cd8af20d4c30b80cd07d2166418684710eb50d4e20285e508de11dc1f340cb847625ec4a0887f02c610fc0cf81fd0032082c39181d5037e08dc126896f123a23841a980cb042e0c1c816908f07d209d42f2846f0c2a11dc2bd83e7818e1662065c163033e06fc0ea8019041607f439183fd0636030406581bd036e08fc2a6435387ce07ac64e42758da602ec6398ec6849b07f491e84448477058c23f81fc844715dc29941638032058c6d0816316422aac00c8b2504462c6c2e28199160d088e5948aab0df22e5a0e8c6691be2088a041c083202e0a6a0b1c01906a6376c9c1819902c61a620ccc35f003e15c437a41638b764e0c00c802520022e5c4ac807f15bd024e2fe8275012500660a3819903aa15340cc819f03a206c433081d503fa1c1c3878707003206640ea81bf033e07441268265087e1f741af81b10cc207a4360837b037a4c8c0db862503b20ecc2ba897d108e2464439867b0b2e0cac1e6823a803306640ea854d03a206640cf81b10cc2075438381630b1606fc0fe821f075e006419385e310e6162442340198b2a163400c458b833207440d8819f0d820994126c70d0731058e383856f033207440cf81b10cc207540df81fd0cd611ac2c585970b262354423892312d221cc6658329043e07a4132804102c60932335c70703a206640cf81b10cc207540df81fd073219ac132870d0e1f0ebc273801a8e1b09d43d0466b8cc207a47c4866b123216344234707833206fc184844484eb0bf41d6827487ff18541ff43e987d2185c06685e287e70f9c0f58c6a8333376c0cc8b2103a22c8c55583f30d7a2ca43d786f992b21a7603f8adc88b722fca0e8c331186404c03f88d30c62379c48985cd11fa1fa438b845b21750fce55583f30df119f61f48c3702ae0942315c58d10f9066634c8ddb27060e641f981d1004a066435e92b487e70de437a9323008a0fcc51a810e833346142b787af12b2257c4ab8c6118da30cc4938c0d196a230c0cc92b50cc2) (q (ReplayFast.packedGroup 6 0x18c44ac8957186630346f389870f82314413b829c807b00642c380310002190425b802d004e003c37b807911e9009e3678026805b003c0008b5d172e255c606802d167226fc48987451902512a016c00f0dee01e402a400f896e19040008769006200642c3815b01f2003c57280278f5e256461989871bce257c4a28c6d219a30d43918ba11ee6181c34385e50c4221c446c88bb00963674763878503d20ba2007c00102b61ebc4ab8c0d12be30f44ac8c6f219a12dc0188693139a2d7454f9221001e382c173831d0d6a097435686d3100e21540138dcb0f02109c3d3830706e9003e5ae800102b61ebc4ac8c6d00622a7c9108957181a234c4478c6f0ed203e400c8587001e192c7838a430f461e94332866308d600f406081550b4a17ec87d828507da00b444b84fb106a3f2a007c9cd096e1904392872710f201643d287a7001e19ec22b815681b32564067c07f15dd02b6067808f060e042c80483e11752341c81a896f12d202b444080af981a101c62f87cd18b205fc2d6876480d3101c0c34001803600c4000806916be02bc00b8b5d237e2bec5ac8b310afa18c408f87af0b5e03645ae89bd04861a4c25b86e3125a12f44258acd299e101c40e94b5029e232208fc957181a3df496440af800201a45ac8b3101b2024c9bc4069800201a40928b6c80d3005c03481510f5e02bc0008031023e110457f83e1166a2e542be8631006a4af456894b50cde398208fc06902a21ebc36a80af000200c408f8b0913522bc42be863102d642e456d416b8cde3df440e80ce823f01a40a887af0d7202bc00080310ade08340b58ba912d23df408f416b815e00c40a887af0d7201a4000820d07c200642c387210e5e1cb433a8f7d1aa20b6408f8969114e21cc6f38431089a0c941968621061a0464741411f8d2630345d7831d1c66244c4048189158d01a60a880af0002005c3d786d50d7201a4220847d00f300641d6811f1b6a013403c95b902020b6c0084069819605ac4b48c0d00d22c2404786df122501a63ee82fd00821e8411287450ec2019c3e681af00d105ae3ee87bf0f8217ec1e682250602023a0a8c0af000200c44ac895718c201fc0a88ae918de3df40b58029134a0d844ce416b981a3df46c986310e15054605780310002005c4ac8c3300fe2ba417e87dd01961efc3e085fb079a08949a4808e81971bc4390875921c102be000803100322dac0578b0301961ebc36a8b1700d61bc459c86310b922a0425e804d03e62b540a891f5090e03a45e280728197255c59c8c0d2446244a057cb6b0002458456a8019015e2d4c76a80cb16d502be5b580af225e2dac112900481e7255c2be86310fd5032e0499298815f1bc43d090e1162e1d1436a87af13e22bb2000c031003200045af80af01962d7457d8ba912d2303459892251225032e5ac80cb0d720b1c00b8b5d02c617ec87d87bf05f625a46d48c0d0e8a26fc59840cb96b22d7468c85fb0bfe2d2c0b19358815f2d645ae89bd0d26006439080af0d720b1c598857d0c62005c0ac856f15f646fc07980cb0a1613fc50f8cca81e72bec54b81e50a322b92065c6310afa224c3988de70c1224bc4b493cd126e1d543f540af96ba2a5c1448ae4800300c4000850f16e62a841448aee801b17045aa40018062006400680cb00021ae424986d7058e005c0578a8b152218c485c8a88815f058c2fd90fb0f7e0bec4b48da9181a1d1461640018d26161c3d78d1912b217ec2ff8c331752000454a8a8b1536058c1a140019a3218243d7895918da3dcc3038c331186188445d868710e2215c2e685e51752255c5d78c0d12be30f44698c6f03d238ac00082b50f461fcc3c88ca10da602bc31a902f19f1032e00680310032161c4e68515153e488432587af06d21e8c3d286650cc6256401e8c6d18de234c521815501e6032c581843b0c4222ec9808d9c819714543d78957181a25644478a9f0846032c01640f38a0e13ec0ab40cb87a62bb2016c155139a1a1c2e68869113a1c5c1f680af211a0f2c3e682bd04fd003601880190b0e1c8400680cb005a1ae424986d7058e19bc3ac8a8b132a2a442be881d150e1ac462b8239095a172400b8a650752035420782c50b4900b6396872f0d261ebc4ac895712c631846368c3318de234c03f8c0d0ffe379c01686870bca17344388843106a03cc1f087f519960c7420485ff0da618d467c852f02d628dc0d2883d027e17e42be8a9082d707a4681832506ba1e9c2fc40f38e5e1cb43d789591866379c31088bb0d0e21c442b8957175e30344af8c3d18de31b454580010312084a065c00d006203cc5814059939a04d4065400d8e4200c434980190b0e108c11387af00b225644af895712c231b46198c6f187a30345d7890d005a05ac397872d1bce0b942f28213150e1e443698c730c6a003454a85ff0c9a176c0d442138e5e1ebc4ac8c331bce1cb4343887105da188445d88570bca255c5d78c0d12be30f46378c6d03d2000412a899b0f22084c3de86d30fce18d43f5416b8f5e25646368c6f005a255c5d78c0d08461a4c9108ad5060e1e440b584f916a621e431485090a163fbc3f542278e42124c1638159002d016619f84230e4200c434980190b0e1ebc4ac895f12ae31b46198c6f187a3034016823b1bce1cbc396807f0d0e188442b8871114624ec45d8001001a) (ReplayFast.packedGroup 6 0xe481081b5009e18fc2a28deb142e041206cc3070de20bf40fe807f081a21fc1a383491786084407481bd02c20b3c9a482d12271032e60688e318a23f3a029c00f03fa067c0df843f00a6082c39183f303b208dc2228309247a01fc1eb896f12d225ec635888d18a2078c00d857d122622cc3bc878110ca030e09e8f8280a7003c0ec8015037e030c00d8631019611140df81fd07ae01eca5a821700a61c12065c19f03fa08dc065826501b21112061c00f03b206fc0cf81b1018611140fe8661061233ec4b786731165030e007819f036207640fe872f0e5a030c00d41058fba40842b78f81246200e471881b50eba013c50992f0818715f43188661037e07f411b844501860c2474c860920d61d443ba40d983d201fc305805310b625ec30487cf0f9a316401386371e5e1b4a061c1bf03fa08dc22283930612182c4b7896903c622cc446858307bd005600a800f03fa06fc3118491043e10fc7f48444802b003c00a80c304c1033e0fe83d700f652d410b80c987f6422a061c015001e12440df80190186067c0d884450d82099435f81db0d7210fc0fe8087042e06ac1394015801e00541d28491087e06fc0fe8445063601ec10b83950e0100560078491087e08f40cf8019002a030e222843f037e07f403d84f922c2085a00ac587002a06c2043c07f10fe090434b8086811702040cb82990c9900b648e8ce30cf219dc31081e308da1f9c1ee88b2802b19840df81fd046e1114184807f07ae248c4bd88a5144e378435a80850da620a44348015005a1f041fe8c6b12de25a47bb88b3111a48bc0a4936a805b0f5c184872f004e37a430989690bc63254446814926a900560fe81bf088a0f5c11b8015004e1f041fe8c6b12de030c0f5891d08dd009e39782cc802b0f5c18486130192178a007c00f16ba2acc0008b57002a2d640168b9a802b003c5988015002e2d7c0008b570032009c472895912f61ebc082952f0b5e15bc022804d01de125404a801b0c6215f496485b5062603a45e24027801e2d740138ab280bf30cc6658ba90a16255c4b18c0d0ffe26cc6c78d390da61ab447b88410e62017c04585c9034902a6135811922c9005600b800f00022d5c00c80a90f5e00544ac40a9a23a54bc044c7a1225e054200ac00f16ba006c598857d16be18c400b800116ae26f400c87af19f2255c3a88c0d1226171458781a7152e005456694cf1b221f1c46a401587f61f7416485ae801f005c0008015001e433c0be87af12b201fca56400f802a003c00080a901b21af43d7895918da32d404480cf1579022635e87af12b21da41218089154e01fc56c40898d7a1ebc4ab8c0d12be249c5138959202619846368c3302c6258c3ff815502ea102c99581270111055635e8661114a289c265808507ca21c49ad8c3681b3006c00080a9002a05544ac87af2ab21ae44bd800f003215bc5b38b330b4218c402680ef0a2e0b6c724861f274502a6054800f01b22cea054c0a90d7a005400087af12b231b465a801b0d7a19843d7895912ae30344af8927114a238c0ae817f02d62b7a0bfc15d1549058e39787c1052a19e20aec6bd0f5e255c606895f124e25640ae83db0c1d05766198f8d0d7a1984452901311fa1dd44e140a9801e02a44ac801502ab00040b18ab481b317242e28a830e1a2c62054c0010f5e556438685a0802b00045b286610d7a2dcc55d89cd001e090c3d7895f12ae249c6068a27114a0364581801516d64b8c6088c8519f2060420385570151005658186bd0f5e25646378c6d157627343b480151672198435e87af12ae30344af8927114a289c6c7815c802b198435e89cd0616078c00a843b064a2f6c33d8155050d057635e87af12ae2ebc4af892712b219840ae8c0905820c1c42c88d481b32d9435e86610f5e255c6068b7312be249c5138959139a2ce406c8b6b25c6254c6088cf90302132206ccb650d7a1ebc4ab8c0d01b2006a0a8c04124621d7206ccb39122626fc1fd8745021e0104047400f82a2003c000817f01b2554a0bfc00f02a200040bf41878fba1d743cb87990ace03c20bfd55312b244744af8957181a058c3308927114a01fc56f895918da447465a895711c630344af8927003605ae330857d11aa0c3422d416380fe2b9a0a8c151154904563d78957181a04542e683e50c1d055eaaa807282a3003c0008ab5150a447455e87af12b231b46a689630ffe255c60690131866266486786410032161c5568151154e4a2493084b5080242843b341518f5e255c2518a85175e243c5518c0d24a21f7499182c90c4a0fec3e7411ba64600e416490fb19321ce417d853c801f00045b2866116e6488454f8abb139a4474aa9864b12b2257c4ab8c6d18de249c6068f89144e22940078b6b02364b8c7218c11190a311467c84550302222c0548900801f2aec54f8b6524423e24284876915da27340078efb0e65047e377856f02c6056487d82ab054a1e7c3b081af079101661848c1c801f0f5443d4001806200040078b7316be03645cb402d92b2009e03f8ae4801f006c00b800f26b200043b4800f088200b401887af12b201fc32080190b0e4a04013403d8e52181c68c402da00a003e3208001006200642c384b7001e00b4013803d237e2bec4de80010ed200c43498b310c62015423e8035159a4b242638407130621dc3ff818680ab))) (q (q (ReplayFast.packedGroup 6 0x177c18f84a2825b011c00c805901222ab400f85c51552046e3ee811a808f024402c837f0dea0de40878a8300b20dfc37a8379021e29cc282804712f620b429d87ca821f1f7417e8059003e043c18081b71932159c2a4865f00ce46ca048c27305fe024400b81510ab2051a048c01705fe124421f81bf03fa04b410f8091088904b600c8059003e04b40a8c4f9088904b638481aa824f0f6c30487c2823b30cc7e38de1099503ee619903f0131021e34d8aab16362bcc4d68ac5010e0c1c3188263103a101c43b8c5f039a3acc0bb4059825a016400d8399021603ec719811d024e07f40df821f03aa3e5c0ec4127a38642cc09386310c6e18d42ae859f13622b7c5568b1b094e1fd412080c711021d92093c59f024e16ec56f807b1559049e555807b15b9034691180ab92262ce204cc1271555024e3ee81b7072e460c049841d0202113c225812905f61dda049c6e50ec2004435895710ace08e425887972626326c068812880b3024c02c8151012601648b785f5015618b430f8099011d04b604980591efa0542083cc9b02ad03ee04980ab034e0162054ca47137e2eb456f4095820e1f2a022c6fb0ade03bc022804d0736151c16b952d00e606cc26e408795e626b42638ac480b3006c02c81fd037e10fc222807f12f6079402c844503fa06fc03f88e510fe0c240d8843f0312006c05580930fba06bc04381db03b218c42be849f0b7216d40ea808f01d217ac09682fd080618b2043c1af0fba11140fe81bf00fe21fc18481b1012a024c18f81d503b216f40de8039264603bc376818f032209947568217072e04a4225816707f10166055809300b22d9c5b98abd15de01fc4ac87af0d92081c58c4059810e06240b6801b032602a44e68abb16ca2c0c911830901f62c5c36487af12b2255c637888f1db23034667805923a6513447981c3027a26aa07dc0a90156024c18f91c28153064c043801b0156024c336876924c202a44cc8ab5154e100407d8aa90d921ebc6a5895912c64cac3038c330ffe28649c740fb8802024c2b786fb063e2aac301903f251e25d43a287ff0e6a269c21440a98326021c0c4816d003602ac03f895912f61ebc05481f30a4d02a603f897b24c219040498769096e0c7c054820d01f618c47f4855c841b01fc4bd88a90c022bf207dc07f12f60c24a2688f30d5223c42f08603207e178c4b78973005203ea0c9c1930155021e0558093010e49f4103c31f2361021e0558087270a024c18f90de810f062405580930326021c0128ddb07ae0c240d787dd0ade48c432e85fb073218940c785e300f603042cf83970251021e18f9005063e025403f89590f5e05ac293808f021e1b240438c991585064e9458093063e4a0a0c4c01b031207f40df843f088a01fc4bd819303cb087c20084ce8327024c05581bf0326076c0f281e98a7e07520f2c0930156006c0df819303b607f403f88e510fe0c240d8843f03b218c42be849f0b6a07a404780e90c3e06dc64d812d0dfa05d489c86a101a904b61328e23025a0e5c7568216832706c421f86410df60c7c0ea8155030506260c490050312437c0c481930bf602ac049928307ae182c6ed8c3703ba187c35c8bd6831302ac049831f238602ac049831f270a02ac049831f236202ac049831f0df615bc0f2818881f701fc4bd944d01f61ad2054c10b0baa02a207dc8ef105e0f5c18480fb0bc2204c27386690451064e00d80ab0326437c93e9005250601fc293895912f61ebc0f481f3a0123fa4364865883d3023c3ee86e10ace18fc81541938156024c18f938503d202ac049831f003646c4049831f0df615bc0c4819315d906260498189251615744548401209e1cd43ae89a683d302ac04981e58df60552054c07f11520c2457989ad14e21004054419386120c7c37d856f16ca2c0c9118b29079e15dc0f2935f08560b640c986570e6a1d7414741e59156229c63088b3181a1ebc34a8d3e835345bc1cc41a78dca144439a945704d906963d785bb0d962a42077c56f01dd017e02f8958832f1f7437e82fd089e05520c1c1fd00fe25ec45483d7061208dc10f83e91032100469f8ef9085631643a98182831301fc945417f95b22b9c2f78a88813302647aa81758dfa35ca0b5c7af02c3134c29385c513d9055639a818682a314444bc8f0e829318ac21e41278d3a2ca2055c147002e024c11e81d90e6a350c0554117822e264206cc3070e4648f403f8207048201ec206896f10fe25ec15e874d22da3f540bd409381b21da4029800f087e06fc0cf81fd046e024c10f83af024d024e00a800f033e00640a48445001e458410b80150fba024c0ec41498fba099408f86d903b5036600781fd037e10fc02981b101b2085c043844481b300540078053033e06c435f81db0d82099421f81bf088a15bc3b481fd046e01fc1eb897b01b2087c3ee80410f420e543a287cb0f9a18941fd85cf0ca9014e007843f00a60524007819f037e087c0fe83af04161c8c63581e3175625a460689750ffe25c44a2835307e621942228e0b080209fc38c414980a6003c0fe83af043e10fc0df819f046e1da4093c0d9088904662b78709009a03bc16d8e4927450366184807f080222a44bd87cf209e1f344648ef9120a0adc0f481eb05d5024e00781fd037e01fc43f8fd5037a005400c809301b104162b78f812462) (ReplayFast.packedGroup 6 0x25a448e88b100c6000e00186091fa5018e03181e68007179430384fd055242bc00185f08187004450787c10c0e0aca032c00b002e0d7c00f801b096e1c8c2c386dd0c8200446368c331f1a283c30486070bca019426688d9117a148c0258d9d0eea092c4898d230f0902160058aad189e128c00b800b0dee01e4928402d813e007c008800b03321bd404280df012600b400d86310b8a2c3c56d872307ae0324a5a402d8022024c2208019002e26c456f935d16122cc403f83d70e4648f44a0897b12de25a480c891d10ee223400d80f504ea2194061802d026e3e0c0f1870281870a140f590fb065604ac33f402d90ca24741eb802d08de199406140f58822270a04fc09f155a128c556800b000245bc2ef409f813e2cec91c800b000245bc8d840cb8022400204fc011013e03e400591dd25060044000916f2615027e04f808f001606a4000409f8016000400b809f21be002c0008017013e49f40058001002e027c06f80cb003603dc36d80b9133a03d207bcac31612093c56d40f58f5e02e43b68abe81bf08ccab182f103f64572065c00b0002004406f40b9860e1ebc33e895912ae30cc6378c0d175e261c015908f0f220182048c6030aee1ebc866895912ae237c6198c0d175e0c8c08c908f0f221b4a042c37f24521bca030d0cd007a150202bc21b12b2255c40188d5175e1d2407b834a8017002c02b801123c1015e0058abb00ae2a041bf800f00c2156424b40619502175459440578022002c8f0800b16e6002c5768057167200445b58b65002e018400f904318210186272900280af002c59c8b6516ba198455d830900222dac9718b7300ae12a473885ab1246254a02bcb5d16ca16a42d388e712a5002e07a8b6701ea005c02b801f156a1bd4096809101ea2d5c391801700ae2ad41bf8a7b002205f400f86f5166606dc1be864108462b9ca94830900fe48f44a0897b12de25a42e28c512032043c48e8877111a149c35680850d6a1b4c6da823f10d6235c43488c101d2030419581eb03c60a343c2877d009601847c18f7708de02e4982800b0f92032a07ac01701ea00448678091157a3cfc4cc86c300ae2a945568103150a4e1400d81690c6215f44be897b0b8a342461988d315524c3410a8133025f1f8c2f9813d0e2d040e556801f0b8a2aa4272812e81eb015c1bf86f5003e005c0a18103150603d459d41038122050c00d80112b6a15f4577810316be198439188470cb5050e00d805706fa1bd404886c3003e0cfc00b84230e8e05440ab8923128225ec3e594cb11e618dc3798adf09ca513458486ad10d6059c25f814282cf0a4c146878282af1bd403f850509ca4a0a0a8c37d003e0cfc00887470d864f1cada807f124625ec3e5944d021e31442d581438d4a1a7c0e68a40825f15641cc402b805200ac650899c81eb139491c4083973625646198de70d8600f44c38957181a257c4938c3d128a234c63787471822532c86687cb030226c42f285cd0d0e188444f86d3106a0fd4427908f13c2087415f80830fce126c0f787a50cce0c9419484e90f7a3f2a02ccc110d861d1c67c818117362564619898712ae30344af8927128a31bc7c2909901ea0c1c2098bf5103e016410d853081eb267407a8119930e3e1484c85e481eb060444f890701ea105a02bc0910022015c4cc84f5157a2a943d7876d0035015e0488017084604bc077895912ae31bc03f8baf17ee2b9c5448adf023242cc55f821b1766200c02b8a2e82331904211833f023104be0078091025e2e6c4ac807f15be171456d85bb0ab20262097c00f166616ec2938559164504b629384e50b4104663618b9b12b2257c4ab8c3318de01fc4a28927181a261c5fb8adf15de31443a38c1119f218ec4809017057e126c35287a5093e19f414d40838d861d1c6088cf90c6e105c6d8821901060ee426086a481df27ec5cd8a9880b31b0c3a3908f00b103562ac8e148123004455b80910022005c077801f156e0dfc53e80d5166a2d845ac89c516da006c956857d0c6219841848e9920d622cc3a8877912de33ec6f38026821f18ec20887ce81df004400780df966a40042e285591625035627280939626171459a409196c22ba454d86cb051101662f2880b03ee1e0a023cb65008b30445b5401180b20114008804700b2004400f80451efa394a008c091008a016400f84d106aa0044033d3030d2206fa008c059003e011404884d10fba0d7c04981b70032460c08f82cf1c4604bc0a180df0ec20044039856705f6117432f80672a61011e3ac868c808b016400f835f0122011c0df8045037a0dec1bb8265043e065c0488047008a023c00c81bf00b206f41bb821f06f602241324045808e07640df809100b2007c07782d504ca043c02285530dfa1cd435081750d1603541009140821f011c0d881d9037e03bc0cf821f087e11143308401061241ac00d40ef808e076402c835f003e0244077810f0232388c2a987dd036e460c1678143025e004406f85670a92326c978411980b2007c1af809101de1bec01c831f036e055408086ed025244f49a240ef812206dc0878059003e0d7c00c811b1c4606140a1812f04f2061a023c0ef008e494a077c047155a024402c801f025a394c0778045094503be02c812d1ca6011c5568091003e006425180ef0e120b6c30f8118825b011c5568091025a)) (q (ReplayFast.packedGroup 6 0xb41f0800106f2004c00880fb0732376c4ac857e800b014c002800106f2003c009916f2472002a029c00106f2003c009916f00a900160008379001e004c8b7801b00220154002805280ab00440494053805a0f8400083790f5e30dc4ac895712c618246198c6f181a1ffc4c3844d1df2382c030404780020de43d7895900fe49ec04c40058c4e1ae4ab1907f0a8e472ca52800505fd00b6000855d00020de4007801322de402200ac6070c1217343fb80528027004c00882610026076400a81d500aa10fc008820b03621d1c000821f005a1904023897112d225146068e0b12ba1f3462884250d5a0bbc7a2878280ab004c21f81b1000206fc0168641002a07540c18444808f004c0fe8001043e06c4008820b087e03ac0ec874709720ebc0df823721363e1408c8621003225f443b8d09261a0f741d9866910650066705895d18a21b4a00ac09f0027004400080550026003c336801516e62af45b38b6d13a22c1456b86c322220f84183895912be255c4b18171186e266c33e8c33128a249c5d787ff130e2ea4110872900be18842f28db9109a1b4c0f7821b280e37c200ac00100aa004c01686410032011c00a806700d22bcc2dd805880d3019c00a80550002004c0238019001e19b4016864100f627045918acf25760c1c263887d0baa21dc44080c700d2335c05788a680f70f8400080130e8e1b0c88880eb182201ec67c8c3712b2257c20384090c2a185c6198c6f128a249c4ce86210bca1e545d4884d0a521a7c6f8814f18c90166000801300222bf45608f2b15e61b0c120809100b1019e00a80550002004c023801900222d844e28aff164a0524568401580aa000400980470032003c01686410b0e0054033807b13822b3c2638c6101de1564293407b87c2000400986c3222203ac6088c3712b2257c4ab8963080e30cc4938c0d0ffe267404187291751005602a80010026011c00c800f002227142c780150ab23184aab87ae80cf01540008013008e00640088afd15fe2b0436180b90035015602a8b672362000428f801116da27445828abd16e60f843618c372222258c3ff89591866261c5d4872900be255c5d7895f124e31bc59d80670cfa116409a830d05ce0b7c0e0406780022c1455e801116da44444af89270d86147c4e88b7307c230dc4b187ff12b230cc4c38ba90e52017c986800f0c420f7430680c11fea48e202fc94f02e6054c2f2405580aa470c02a80010b02015419f80110196017c3d795810a01017e03380cb005a190495b89591866261c4b187ff12ae30344af8927128a31bc63087470d8630443e5807b07c2332c5d48d39089a142c041909b02322044294805e80f700042ae4067802200044cc84f5156a2a9c55b8f3f15561ebc0758c11081225644af8957186625144938c0d1f0a426c407862118e62294298885503a1017e4528df108ce319202ac011000201542508b6516d6488c60840558022000402a90cf00be394c55685590945017e0088055156e2ad40008aa71822100455240558b0e0cfc016864100020de4033807b07c2017c077895912be255c4b18c3318de249c60687ff130e332c5d4844d0a16020c599907d00aa179a041c3e11df2382c3a386c3022a02143b382e708b1017e0008379001e19b40088b61166a017c6dd407b8022000403380f906f2003c336802d0c822bf457f80830035019e0008379001e00442ac95570f5e25646308c3318de019c1f08ccb089a17ec3fa83fb00f6023a042c1150ece19f43d2830b09362294520407b89863d52033c001201100b600881c7002e00b2023c0010022512c02340198002004455a93ff18222ada00ac00100224af43fa8afe8003006400a801f000201ec0428067189e0992042c07b0002004400c8015003e037c18d407b8002006400a801f00f6019c13285fd011d01ee008800102160c6c00081fd0022082c0cf872303b210fc00c8015003e0cfc0df8423048617f41c5844503b61104443807f018a25ec80c810f0d59006600c80c907310066000801903b60764064855080330064000801100f6005400f84e5063501ee00080110749006617f8019010a01e68b78146803300040fe80110416067c3918015010a06fc21f84910032019c13280cf0889006617f80010032005400f808500221bfc18d405390c63e0a00ac01b002a03dc0088001087e06fc0fe831b088a01fc4bd81d90c6226fc03d87452ac6085a00ac001046e07f4008820b00a6056c00a843f01ee06fc22085fd042e19040cf86b900f206f406c844481ef0044000843f041606fc06481d5088a07640d8823703fa0c2403f83d712f6043c80c8c510ab625bc43b83b3064e199c33480c708e903b62e381da8193000404fc09f03b1030e2e381bc813f10fc008820b03621d1c1d281bf03fa0c6c22282430ab201fc12081db124625ec362849f1962043c80c8c51031500560a38085002a45bc17f4085800210fc008802d841606c43a3823d037e07f40ec862319d5002e5848adf0db603b2000c00b005a2aec0008199200900060168025005a2ce4005800100cb45bc801402d8016027c0168abd1676066491c402d813e007c0168aad010a177c005806522de128a032c4a315661a8c1aa8011156e2664552801b0c6215f425b87230b0e1b741a28065128225ec628810f122609d445c80c312de) (ReplayFast.packedGroup 6 0x36c3d7895912ae30cc60688f300de0c7469c86ab126a01ec011908500b60174398407b8e6a350c941406f800e4022034c0010d721b2c3618a051535019e56b8e33061e2ecc6568aa080af32b400040238802008a023cae715fa49d45a683d106c6192485b4007800e2d945b9801b008e4b8c5b586c30a1a33e2023c007004a0004003800b008e0c7c2e99498808f01ac003c00b000e2bbc00d804723622d9c5b68b9b038e274402a8aa100ca2b5c1878b3b0afa015a023c00723620004003800b002e0c7c2e981de800f00040058047000e006c03380690f5e555c01d85a11c320e62034c95700b23034206847280cf006c00b8007008e002c03280670f5e027409686c32001019e317876d20010196000838d1c82280424680710e76050400093190d1e080c0dd40078036005c0328ddb0002002c00d801700ca001c01d8398800f005c6ed800106060e3400386fb00be013c033806f07e252ac5118481193212ac26c406780021bec39f8a0080cb00040058007063e05ac4ab8c0d00c202a43a28065036a0fc4071861f2112168c242803101ce0552032c0010fba326c032848d048a041c03991bd006101960008c9b2a7e1a3c10290fb00e6168c2b6808d09e21482030c0010fba0e341818e4119362804246861d2a7e168c290808d09da1a3c64c8333089611240d780f08063000424684850d0a00c202fc001071a1bec3534059933a1db4568405593fa0002023c00b15be011c3d7931115be2b9c4ab8c0d002e006ca659283063e2ba2023c00115ce1b2c3618a89000e2ba2018c08d23bd004e00083a30609002e005801316ca2dcc5ae86bd005b1ebc4ab8c0d01a2006a009c01316764c5c0098b5f00162d9c35e87af12b231b45778b051a96255c5d785fb00022d9c35e8661167617142e48b19150601dc0708d7b0b4a12648fd40138002002c0098b5715f62b9459889bd244a008c88e85bb0b5e0eac19d8b20804730443d78d4b12b2258c01b8c330ffe421400fd07b0a16224a009c00b003e27045738afd24ea2ccc009911d2ab24dd4023800080270f443d78d4b002625644ab803706c630cc6068f8d210a244c3968766803f002c33086bd0f5e25644af895712c631b46198927181a1ffc65a8163283a007c945815d023a00b408784cb006200dc579401f8002002c35e87af12ae3034330895f124e50744ac8c6d1866058c65a89630ffe007c0ae811d005a043c26583db186e17ec8318023006f1004995402d95ea2cbc1e884011df214e200fc00100161af43d78957181a19844af892712b231b46198163196a2b7c56c8d8f09960f9461b85fb20c64752005c00b16ca2bb45b98b5d1672198435e801f15aa0c3c3d7895912ae16cc46a401f80160094000800b16ba2d9435e866116722dcc57687af12b2255c4698c0d002e006c802857d0c62244c4df88d525c60d6c15487dd0bf60412005c0010016007c5ab8b5f15ca2cc45668017081a30445ac85c914f200ae2e980298076376a00fc00b003e2d9c59d8aef15ae198435e830f0f5e256433988d4803f002c014802d003d00a6000800b00522ccc2e48a7b0076149a014c0010036005c35e87af12b231b465a815d295a00a456f400d84fa0002005c00d16624c9c000800d15ca006c00b800b02fa0d6c88e400b80022d7c5ab8b310b8a2c3c00b8631071a39044de87af19f2002c3a293d51bd61f74181845d21f60412006c02b001a2d9c59993750002006c01b911d2ab2011e03b85a0806f2ccc4e087af0eda17145b08b110b42046c00b400d805a2cec98b8001005a2cec35e87af12b231b4619800d008e2db43918c55006e1f02023c0011676174c8f6402d8d7a1ebc4ac8c6d196a00b401540318c2e3eca016c15d003500aea568adf002e4c4400080298ba6475200fc00116464b7c2ea803b14f5004e1e887af1a9625644ab8963265618546198c0d0ffe3e347f48d3f1df228f4214401180020c0c3ee838d089e1c843ae879c801f00040ff81f521f60d92005c9630ffe255c606895918661db400583d1187e4214200842908561824303907b0bca1f52005c0010016057457d835b16b1002e0008afd06b62d82002c319000300142228005037e07f403f897b0002087c0ec843f0802073a002c01300220004002800b003e394c117803521bd002e0028011156e004c018800b0db60d32005c0050f5e255c4b18c0d0ffe002c5428005157a004455b8001154e2aec4f2922b24c21f248b9400b8022001455b8001154e1ebc4ab8c0d002600c455d899900162a8c3f88aa4801700040028abd0026558c3a2922a800b00148e18005167200041bc800f00ca004a002c005001646c2002c00b000a00b40008379019600a401588a912f6167c20387cd0ee6413a015c0290016032c002802d00020de4007866d00261a4c6198c6f19962ea44c387290ed600ac3018086805700ac1f0859f080e0d841cf88af0b2a1d9a014c0470017002c0008379001e004c8b78005005a0044029400b805200041bc800f002645bc002800b0db62b0c56d80ad0ed60902029cb6d13a22c6456b8aef0db60722014c005005a0f840008379001e19b400986930022271495e8ad10fea0c1c43e826310ee22040e5817719ae02c44538111015d002e00290b3000238cc01683e106f21ebc1288c6100521fd2002c0050036)))) (q (q (ReplayFast.packedGroup 6 0x2a2023c0671bb6019c93e80c100ce006c05c82c70ed2001c3499283008e1ebc4ab8c0d01ea256461980f3241102e6000876900ce001c7be81251c6602e44b49009011e4a0c6b190628173001c3498c0d175e244c05c8ade8183019c6ed800100ce030422087af12ae2ebc6068959186631b400d80c70106032c04287c1079a03148d091ee818b000403384410f5e25646198c6d019602143e083cd23420312065cc0b238d032600289a105c62b92063c0010182019c063819b000e0e3417991cf01c2023a063c0671bb60004003803d0486019c06084410f5e255c5d78c0d0036020c02c8b5f23de4df45d0405980ce11043d78957181a031c02c876d081a244c4d840c7800a001c34989a115ca07b455f403d800214747f3841b1efe1d8c03884ef0e3e075c1418f8b0079020e003869316da020c57440c180ce376c0008067002e174c04740b980ee2b1a039c001071a39043ac87dd0ba60c0c156922708ba473c1418073011a0276278871e810f2c145b691ff16bd014e0298b0481072b4403bc30f0241019e003807722de019c041801b010e02744ac8c330c5e02a42ae915b251502be6d58642810f0004003807719b2106203bc08300ce01dc057895912ae30cc60691f7010e006a057c7af200216145cb869880ef00040418067003602bc070807709261ebc4ac8c331f4e47da057c083015e38cc033844712ae30345d7842107820eec2e489b1018902be00d80af00ce020c003809909261ebc4ac89571866303404391f6815f000400380670106026424987af12b230cc00d8957181a31b405791c70f820f34769842123ae2e542e4876d167502be00380670106026424987af12b230cc8fb85fb008a2e5439185ae813300041c78570810700040038083017200ec20c40838002020c01d83990002020c01d801b01321c84033851d09261ebc4ac8c6d238e47bc0628b948107001c033809900361c842fe84930f5e34644ac860318da471c0548083015d02a659580a915b9026604c80c1073103163b691d68183006c05c809900ce001c8b780c109261ebc4ab8baf23de2e548eb80590eda045c74e40c1800e005c00086f707423dfc720861d090e15a42fb800f0a4208b438e8d4e817302641cc80af8002001c2fe804f071a019c8b78017015e0ab400691cf21f61874046859b07de469425684d70ca2194c13440af800245bc1c682f3001a473c046859b095a136a04cc001000e00ec1d180fd1a2e1334041809881531db45924099812e001c033915d0a86027489486b90c5e006c80080851a32180c595876d15b9021685387230eda2d7a041c001074613342578d1701fa45bc8d08f8b07de25dc8ac4067817202a404c806701061c8471987350036021405787be8173001c0548067015a005a058d47b000102be68c896f12d2143c6308c0d122616c2056c56f0dde1d646a88c5707520b2c32340a9800202a404c80171bd64dfc1cc40a98132005c0038399009b0004377856f1aa20be489d83a7009a45f426f828306d502660418067002e001c04c809e8143000487d836700e5027e000856f0dde027c6a8825b05460a841ab409f80024bd46f54099800e005c048c0010ade1bbc7a087591a9e003404690fb2792442c6a840879aea180c5958add2a2e2c6a041c007002e01ec0418398810b35d430185ed1655020e0008007002e1bbc1c8807f80fa0bcc0d681010252034c2568c5680f700042b786ef1e822fec03e8239001a023490790fb1bd64f246a840678002001c00b806700761f741cc806f8002047c28e87a080cf001c02fc0010dde0e341798c5708be01f4256805d808617a202dc00103721bbc1c682f322de02848d1845f04120a840af404989163d6400093cb21f5011e2fd808f008b418c000403d80020e3c1a04037988e0002011c2530001007e00080e106a2473a005c00100be00ea003c007003e2d945b99223008a007c0128001003e001c0058023195a0e72011c001173a350c340401f8002001c005801b003e008c5b389d115de2c145b686c30392352c56b86031656044c8f740238002007c00d800b004627045738b610eda1ebc077955719b20352011c001003e006c003800b0cda00dc01e84011822271401195571c321b2c54d8cd925b500f64d08ae90d86304401e80eb0812045201bcad9134a2bfc3b68b9a803f000400d80070016007c5b38aef00ce2c140238b2b0c06352c35c86cb006e2a82023c00113a21da43368a0915421b2c2f78d4b12b2257c2ff86070c1230cc61e8b55210a044c18f8a831632012444982e1052e097200fc7690036001c005805b1c66007c5738afd159e011c1e8830f00ba2c8c81f85cb12d10176187831f162200043b48cad0b962a644ab89ce80b7006c003800b003e2b9c02392b700022bf4504831f153205846f78b32806f0004101920301ba0e6200fc0010ed2006c003800b0cda32b402d805d00de007c2f781a5151d007e20083d112b2258c01b8c330ffe40fc8428c3f135a007a037c01b000e268456e817f1512180c2bb895912ae31843658c371a32237c60683e307ca23cc18e8d39022a1aa416e850910761aec09f405d95b226945798a8b1aea15dc3658c371a321ebc1ec83db12b2255c6308893181a0b7447980f5289a04f41df82230d69016e000800b0e6a1da400d866d1a86) (q (ReplayFast.packedGroup 6 0x400202dc001140201b497b402980d24532001c00f073200040078029001e46c40078025000a0184003835f099a148c00b833f003e042c0058493001e108c6ed9001251612dc2b184af00b625bc4b4891d181a22c40659019003603d435686d3110e22dc1c480030b762cc40518625000213343b18ced0a9613cc277824502f1000e34d901901962c8458d872300c618c4001891280b70184003835f099a005c0078ddb096e4a2c00590010a46190400f84931dce006c0938091135a016c4be897f123a251403f40918b76083a03fc0cb151e2c8439187bf0c0e188469988bb0f0a092c6ce405b824e406407a855b0da62c84013805a80c3003c016c00b2b6a16ec6d0400f8002007c003835f00c238fc720800f140212340548016801f000400f800700c238fc027802d00160d7c0078017055a473c046882d001b0004720800d028218741f791a5095a285c32886530905003e00794a9070e14d2030c00706be007c0308e23002e019e1e2800080c300048d090ff07de028400b401f803e0e64000801f00fd016e7c687bf024e181c2f2401f802e01dc4168001000e019c00b807700c2002c840805b076a47a4391835f010e25a4606801f22f1021e00087bf0f8217ec1e6800d067a008404d401f800e019c00b8077212e007c2068373078e006a033c06707320004033807f81fa376a033c03d00b5007e00f800680b7019c02d8ddb00d71c6c000405b8002019c035800b000e016c6d080fd0ba22f7458c406780d6005c005800700ce01de19d800080d700040358ddb01fa0e62035c06b002e002c032406b802e002c03594c500ee17546d040778002001c005801700d60d7c7208f7f00e218740a081a300a217742fb406b800203f419d8dda80cf015402dd4a106e65312005c00700b6002c035404d80024dfc6f5804c80b70004005800700ce38fc01d805b002d01ce00080d321aa04a2030cad506e62a02005c00700c20d7c0058b75002e11e401c8ddb00020d7c377807e80c301841cc8061001606e46ed40618002002c003835f002e45840308e411bd601ca007ca9f070e2a02005c0070016003c035c06b00ee001c041c59f06da157203bc00101660cec5c6406b80020bdc003400f8016001c00b800f08f200e4023d1230b7615741c18a8e807300040708ed31f160a9c8a0400f8002005c0058007001e2c0c1c28a81067600e2007c00f073200040078017007307c46ed400f8002005c005800706762824023800f0d7a29e41c28afa801f0004003800b002e0cec0238001000e0d7c504833b011e16bc05e8039001e1c242b781410bf60cd489a82f9079a097c3cd87c304221d14695403380662c12023ca7b070a2bf2015c001067609f497a822b03ea00ac0a0403980020cec04780bd04fa0504007822b00570be412f400b801600ac54084970016001c0158a81070e2a7c1b98ad505fa0d7c023800b253200ae005800100d6174c012400b8002001c00b80670056002c047800700ce002c027801706be0e64008c0010606004487d861d07de288c8d2905b193207e42cd80ff0119004600087dd204200340108e31142609148d5905a8017000400b85d31bb6000400d80170ba6019c8d880010ba600e437685fb001606dc3ee917b0c4a001c1af869b0022020c3df950712d2138460687cf07f6112c2e78076810700042e986ed0bf61f741af81b70e4201bc2898077089610743ae89470e3d01de00083cd086634743a2871f13460aea037c0010ba61bb4140401189c654c40089142805700ac71f4067802e019c41680890731019e000801701fa016e2e98dda808f1f74232402d95420e1c541401f94d60dcc55f40098002326432785e9046a4c4a003c009200a00240038047001200b45b58b7316ba2e5c4ab8c0d0036007c82180aa803f00240128001000e006c004802d16d62d745cb8957181a2dcc04c8b3901a2244c1fd8c230576007c5e8402d800e00b40428007005a0024023d16f238500b6004804716e62d7402d8b170daa00b202dc00923860024023800700d601ec048809e808f00248e1800916ba2dcc0038047162e1b543d7895700b6006c60680aa80b700041fd904321160aec611801f2931011e000800916e6001c023851d00b601763ee806e80b700245ae8a9f03a6255c5d78c0d0ed22bb4003869300b601dc56a405b80021bbc1c681b900b60ab4027824500fa117c8bf805c808f0004004800700ce017c02340678f420562023c03b253100260338ddb00ce024c0048087000e011c02986270f5e25646199009210a4a0a029c0b9000100260008067010e011c003872102de189c3d789630ffe255c5d78c0d18c2256400d80930832042c18283911c66014c04180af122636546c98c25211e1dbc31b80a500122b6205ec00125ea005a05cca1b083102c600086eb0a49024e04980671bb502a62b980008127011c0098001008e10640034087808e019c00380858dca02c43ac85111e1e3dac4d181d727661aca02cd1a10001011e023806708821ebc4ac8c33018201640438aee80b3019c0608047003611043d78959186647dc3018c6d0126032c3b6805901922a2202cc001000e011c03384410f5e25646198c6d003603048fb85fb0c0602a404980cb010a1f041e6824300b208cc8aa838f229e0114157818d21d602f496840a9935a) (ReplayFast.packedGroup 6 0x42e4331866512f61cbc4478014804f00e400180ab088a008411e843f043e0ae42b290b68043000c0558021042e1114057823d001600b421f801b0bfe18a4717897b18661f0c1e68060804302bc00481b905fd002600180ab003610fc222802103aa180c004821f021242da004c00303b200840ea86d10012008437d913d013a011c1cc40218006111400d8009087e1cd402b8d4304ca008410f840103b2244c4be808f110202cc1db4021800600240ec80030e6a350c0ed80130185004605580bd0c2a185c2f24009800602ac05e8009043e06c40cf8661087e1114200802104ca1b0499e84a5002206f40ec801b0c62244c85c90b712fa260c39686091a1206542f2933f0da5004600180ab004209940088641088a002410f819f087e042c01381d90072075406b80ab017a000c0ec857503621b04330843f07fe087c25284450052110c85b8c3f0ea218ec4b7897112d21aac1d98315119e0c5c3dd847509d611c42304029800602ac05e81b10d82198421f83ff03b2129499e86170bca00a431d86390da500a605e80ab000606c43608661087e0ffc99e86170b9a0fd40ec85751fd225f44bd8593123a34241d98f89267e0c5c01784eb1035009e0558003043e06c413284a508020f4410b8321076e029c43f88810ea2223c45589f51b2d00860108399000602ac05e802103aa004421f8009043e111420083d10362067c33081d90aea00a412b847b048e0ecc4b4863b0c7222444be908521360f0c6ca8027057a1b4a014c003011a1b42010c0ab00060044004821f088a10fc03b801b03b215f431890b7048e17ec00b802b011d004600180bd0156002410f8445087e10041e881b1033e198411e814701720994360933d094a00440de8fb1237206841c088ab11523a2c48e8c33265a2032008c0ab0006111421f8491216e17ec0224009800602ac05e808b003606c40cf8661087e111400881d50c0615dc02082650d82076431885b903b60e64004825708f609c41d989190ea21d4c47d8d4d264a1a0c29b40098ade1f7470686ed0012345c3ae40098066002439b80a480131f7401981b7230601bc24e828303ae268c010800900b600a404981228083000c00d801103aa022c3ee81b1087e009417e81d90c6216e4020846503b5010600180ab017a15dc0cf866104ae22cc47d8603088a09c429b87450ea21d4c09b813b00821b4c0ed80270d7e3052008c003088a022c00d81b1033e198421f80af037a07642be808904ca004410b8257081a0dbc8374011800602bc02781d9037a00cc00880ec8113022c0578089011d027e8c887ca8117051c001843f003608f431487690172022c28d82468117000c0558265088a10fc11e86290bfe06c40cf8661011606f404d81d9079a15f4602896f12d222cc60688b105523172045c003015602f40cf86c1088a18a42ff8661018a4a4c3e58d1d0e5e1cb44be897b079a0f6c48e8d0911a6027c310932f042a1a7c0ee87e70a5a3e2425d808a818b000c05584450c5217fc3a88753018a176404540c5800602ac05e87530ea2067c36086290bfe19846de914712de25a44bd891d116237843e78bdb0552031c35a408b800602ac05e819f0e5e1cb4064897b130230cc4868fc701160312064c0ab017a1cb43978de10f9e04e4319877512e6067478440bd800608da055c00303f901d605e80ab00e9031e0f087e7108d031601386d2818318dc20a87ce800318f400040bdaa7e000205cc10d000102ce0898000815f174c00040ad94360002055d3cb000102961408000814715ac000409fa346000204ec5910001026e7698000812f288c0004093886e0002048c5e9000102360f8800081074dc4000407f811a0002038d2e5000101b67c5800080d305bc000406388320002030c33700010016002902480b70ce40004051a29e0002025d1550001011e97b8000807f50b4000403b9c82000201ac9eb000100ce1c68000805b03840004029866a0002012c3a10001005e1c78000801f0e44000400b87460002003c7210159000e00380030016011c00080070006002c23c8b8d1f163b4c882804480170004001800706be003c05980170016480ca1791c102ca0394012848f1805009600080070006003c059856b0015005e00080070006003c059835f0016080c901856b285e44d494f80e300a202344fc83f6801700040038003001e02cc1af800b002e08cc8aa914f0132534c0c690eb0966456200bc0332b9a0e14a62400f801e001c00180830002000c0058017006a08cc8aa914f29a6480435b91cb1bb6007e0008f8b1da644142ce40178002003c00b8cd91bb5005e016800f80020cec00b40038006003c1cc40038002003c00f8007000600ec01285d1151a0dc45614025a59e2a3a001c003001e0092001c00300b6003c003835f0052133400b8ddb0abe1ba4257848909a900a600791b10002002c00f800300c200a402d8017001e376c2b48489096e190427b8071000e0d7c94592b700361cec347953f00c601a42dd8a911362012c4bd8c33207e0f341988179007e403c04e404b8e8e513447980f50ab61ad4355896f12e2230446d8d09128a0b4c025824880d31a6c3a384f7135a2a3c58d89bf0c6225f44bd8d091866234c98682151dce1fdc09785f90bf64db2031c09709de075c38f854708d210e2030c00f0016))) (q (q (ReplayFast.packedGroup 5 0x8c200cc003003610fc0ec80ab004a002c489897b1866021a00bc005013201440258233002e06348ac801929a6107c8e5801f21d9006601e800480170024055800500061c843918069033d0016001800503b600640f44005803a000c00481b10016085c132821b000a0c84363821f087e0ec43a386cd2999007601080370e4200240558003000a087c0d8843f0e8e432422240198156001c001800b000a0d640018021015a06f42ac801c8017000c00581db03d2002c01080b3011d0046001800922ea087a005c00300120084002821f036210fc3a3802303aa002c051826505ce530c4a0893f1866303436380ab017a0024001800503621d1c7c2821f01d63d4c1f285e500320762005c0030156002401181d5001619040d8843f0e8e12dc01080050e56028c13286c7000602ac05e8009043e0b9c21f844508860f442008d3f0c2e00444bf8983108625143ff829b085210b4040825880470024001800b036210fc0108005043e156400d8265004615840ec402389161c8403a4021800e000c1d24015806600ec04140058012000c0d8800503b61b1421f802104ca008c10b821b002a0762011c00700060e9400281db03b216fc11e80650aa100860038003000a076c1d2805503d1001600380030156002401082170036002c0d8843f0e8e0e94211804903aa180c03582650d8e076431889bf012a027c68e897b0e561ca433488d30009008600380030156002400d800b036210fc3a383a50846019405181d504ca1b1c30181d90c6226fc04a8d1d12fa25ec39587291a12234c10a8004802b000c00482170e8e111412b8ef7081a25f44408d0928460d3a002c009017a1d1c2bb8537029600141de87f7077e199c860400b8016051a007c09d0d121224023400b8006001c1d2802304e5002600380030415001e00180ab002a00241cc80210016003c00d81d5087e0ec40ec85b90516076c02680068017000c00a80090732002c01081d903aa16e40ed856f036e3e0430293230dde1f74007875904ce071404b400f800600540ea854d000600a4013821f002a0e640a3800f087d00a60018027002a07540048f7d028e001c2a6402780060054004805f0a9d003e00180ab00121bbc00782f300fa11140d68073219212b44114021828e0056004801522de021200ac003015602f421f8015037a067c2c3844500421904013821f07a21004014821703b2337c43f88811866223c4be9085266630fc6cb89130e5a05343b3402980420054004807b011d009e010801500120174047402184e6005600180ab017a006c010843f043e067c22283d10802009c10b825703b218c48358f43216e) (ReplayFast.packedGroup 4 0xfc00c8763099a018a00cc0050d5e451425784ad0086024200bc2ff000a01e4003c003001202f4055800703aa10fc0cf800104ca033400d4007815600240018445087e067c00d8017001202ac001801b0002001c7118445087e067c39181d90c62006410b840d296a0f3402c808e80330bfc0198067011d001e00480ab0006111421f819f0036001c00bc21f080247fc006c9690017303426740078012001c00180ab017a006c222843f033e1c8c000849304ca002c10b8257081a0d140ec86310b6e244c83594b50c12181c4bd86630cca0f642e6888f0fee218c13f83ca8017000c0028007087e000401981d90076002c11e8017055a013c01a800d00fd005e036809b054e0282005c003001202ac05e857d0c62067c39189390bfe4a4c8a389690e9a25ec45880b7122500060558003000a005c00080b1076210fc005801b0032001402980168033075414581d8802f000c00480bd0156006c0cf843f0016111400b81d50aee180c872896f12d230344468019042e095c206801f1b66423c5d68e2f062a030462c80bb02f621946cb83cb07b209fa00cc003000a075404c854c802f000c222801b033e10fc0058017042e095c206801d043e006400f823d00ee023a00fc0090156472449c401d8156002405e90c922d642e409d813d0a56)) (q (ReplayFast.packedGroup 3 0x2c10b8257081a001410f832107a20b9c6ae81451f8a22ac45488a704f62204619888f181a447c52b8f951b2e316481680e9042204c405a855b00e211d40ea845300fe02fa002c003087e11140058217081a006c00681d50a9a000c055800503aa001c37481d905161c840078398801b0014003801300c5002e0558003087e111400a821f0802006c00581d5001a456a005c0ab0006111400a843f043e10041e8801b0002099400380b3037a004400588a6802b000c0008445002e006471181db03d20014019800700ce005415680310151006600180ab000a10fc00386e922de006c0ea860303b218c485b821f0066) (ReplayFast.packedGroup 0 0x1202ac05e8003088a001c0008265087e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470580 : (runProg 6 (evenMask 217) (s2470580,get4 s2470580 0) p2470580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h107 h117 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470580 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z3961 u109 109),Z884,Z884⟩,Z1538,Z2333⟩,⟨⟨(R u7 Z296 7),Z3575,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1037 117),(R Z4030 u126 126),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1722,Z2579⟩,⟨⟨Z506,Z3743,Z506,Z506⟩,⟨Z1212,Z4099,Z1212,Z1212⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨(R u7 Z706 7),Z3885,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u57 Z2080 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3405,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3979,Z916,Z916⟩,(R (R Z1586 u93 93) u127 127),(R (R Z2379 u109 109) u126 126)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3610,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4047 u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1758,(R Z2616 u59 59)⟩,⟨⟨Z554,Z3784,Z554,Z554⟩,⟨Z1280,Z4116,Z1280,Z1280⟩,Z1952,Z2753⟩,⟨⟨Z758,(R Z3911 u93 93),Z758,Z758⟩,Z1412,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,(R Z3995 u107 107),Z950,Z950⟩,Z1628,Z2435⟩,⟨⟨Z421,Z3645,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4064,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1806,Z2651⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1328,(R Z4134 u109 109),Z1328,Z1328⟩,(R u71 Z1997 71),Z2792⟩,⟨⟨(R u1 Z795 1),Z3927,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1440,(R u44 Z2229 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3515,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,(R Z4013 u127 127),Z980,Z980⟩,Z1661,(R u57 Z2490 57)⟩,⟨⟨Z463,Z3710,Z463,Z463⟩,⟨Z1174,(R (R Z4081 u93 93) u109 109),Z1174,Z1174⟩,Z1852,Z2667⟩,⟨⟨(R u70 Z673 70),Z3863,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1376,Z4154,Z1376,Z1376⟩,Z2040,Z2839⟩,⟨⟨Z849,Z3945,Z849,Z849⟩,Z1494,(R u44 Z2245 44),(R (R Z3312 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3965,Z894,Z894⟩,Z1543,Z2339⟩,⟨⟨(R u71 Z302 71),Z3582,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),(R Z4034 u93 93),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z526 u107 107),Z3756,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1223 57),(R Z4103 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2692⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1396,(R u44 Z2118 44),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3415,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3983,Z925,Z925⟩,(R Z1609 u64 64),Z2385⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1769,Z2627⟩,⟨⟨(R Z576 u108 108),Z3791,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1293 u58 58),(R Z4121 u126 126),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),Z2767⟩,⟨⟨Z769,Z3915,Z769,Z769⟩,Z1416,(R u44 Z2172 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3488,Z161,Z161⟩,⟨Z956,Z3999,Z956,Z956⟩,Z1635,(R u44 Z2442 44)⟩,⟨⟨Z433,Z3656,Z433,Z433⟩,⟨(R u71 Z1144 71),(R Z4068 u109 109),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1817 44),Z2655⟩,⟨⟨(R u6 Z638 6),Z3832,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1345 u59 59),(R (R Z4139 u109 109) u127 127),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨(R u1 Z804 1),Z3933,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1453 u61 61),(R u44 Z2233 44),Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3524,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z4017,Z990,Z990⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨Z1184,(R Z4086 u93 93),Z1184,Z1184⟩,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨(R u70 Z679 70),Z3873,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4162,Z1380,Z1380⟩,Z2048,Z2859⟩,⟨⟨Z860,Z3949,Z860,Z860⟩,Z1500,Z2280,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3971,Z898,Z898⟩,Z1550,Z2343⟩,⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),(R Z4038 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,(R Z2593 u122 122)⟩,⟨⟨(R u44 Z531 44),Z3765,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1231 57),Z4107,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2697⟩,⟨⟨(R u71 Z732 71),Z3903,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,Z2126,Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3427,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,(R Z3987 u93 93),Z931,Z931⟩,(R Z1613 u64 64),Z2394⟩,⟨⟨(R u1 Z376 1),Z3620,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z4055,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z3811,Z580,Z580⟩,⟨Z1309,(R Z4125 u107 107),Z1309,Z1309⟩,(R u7 Z1976 7),(R Z2776 u53 53)⟩,⟨⟨Z777,(R Z3919 u107 107),Z777,Z777⟩,Z1420,Z2181,Z3096⟩⟩,⟨⟨⟨Z189,Z3498,Z189,Z189⟩,⟨Z969,Z4003,Z969,Z969⟩,Z1639,Z2475⟩,⟨⟨Z448,Z3675,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4073,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1841,Z2659⟩,⟨⟨(R u6 Z647 6),Z3839,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1356,Z4144,Z1356,Z1356⟩,Z2019,Z2823⟩,⟨⟨(R u1 Z811 1),(R Z3937 u127 127),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R u44 Z2237 44),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4021,Z999,Z999⟩,Z1701,Z2545⟩,⟨⟨Z481,Z3729,Z481,Z481⟩,⟨Z1194,Z4090,Z1194,Z1194⟩,(R u117 Z1884 117),Z2680⟩,⟨⟨(R u7 Z691 7),Z3877,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,(R Z4166 u127 127),Z1384,Z1384⟩,Z2060,Z2865⟩,⟨⟨Z870,Z3953,Z870,Z870⟩,Z1519,(R Z2297 u61 61),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R Z3975 u126 126),Z905,Z905⟩,Z1558,Z2351⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3599,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4042,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,Z2607⟩,⟨⟨(R u44 Z540 44),Z3775,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1269,(R Z4112 u127 127),Z1269,Z1269⟩,(R u70 Z1947 70),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z749,Z3907,Z749,Z749⟩,Z1408,(R Z2142 u58 58),Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z3991,Z939,Z939⟩,Z1621,Z2399⟩,⟨⟨(R u1 Z386 1),Z3633,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z4060,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,Z2647⟩,⟨⟨Z593,Z3823,Z593,Z593⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z4130 u107 107) u126 126),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1988 71),(R u117 Z2783 117)⟩,⟨⟨Z786,Z3923,Z786,Z786⟩,Z1426,(R u44 Z2225 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3508,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z4009,Z975,Z975⟩,(R u1 Z1650 1),(R Z2484 u108 108)⟩,⟨⟨Z454,Z3690,Z454,Z454⟩,⟨Z1163,(R Z4077 u93 93),Z1163,Z1163⟩,Z1848,Z2663⟩,⟨⟨(R u6 Z653 6),Z3859,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4149,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2033,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z830 65),Z3941,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u44 Z2241 44),Z3308⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3568,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4025,Z1003,Z1003⟩,Z1715,(R Z2563 u58 58)⟩,⟨⟨Z495,Z3735,Z495,Z495⟩,⟨Z1202,Z4094,Z1202,Z1202⟩,(R u6 Z1909 6),Z2684⟩,⟨⟨(R u7 Z700 7),Z3881,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u57 Z2072 57),Z2875⟩,⟨⟨Z876,Z3957,Z876,Z876⟩,(R (R Z1532 u93 93) u126 126),(R Z2302 u61 61),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z886,(R Z3962 u109 109),Z886,Z886⟩,Z1539,Z2335⟩,⟨⟨(R u7 Z297 7),Z3577,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z4031 u127 127),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1724,Z2580⟩,⟨⟨Z512,Z3746,Z512,Z512⟩,⟨Z1213,(R Z4100 u126 126),Z1213,Z1213⟩,(R u6 Z1920 6),Z2689⟩,⟨⟨Z709,Z3886,Z709,Z709⟩,Z1393,(R u57 Z2081 57),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3408,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3980,Z919,Z919⟩,Z1587,(R (R Z2380 u109 109) u126 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3611,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,(R Z2618 u59 59)⟩,⟨⟨Z556,Z3786,Z556,Z556⟩,⟨Z1286,Z4117,Z1286,Z1286⟩,Z1958,Z2764⟩,⟨⟨Z760,(R Z3912 u93 93),Z760,Z760⟩,Z1413,(R (R Z2168 u105 105) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,(R Z3996 u107 107),Z951,Z951⟩,Z1629,(R u44 Z2436 44)⟩,⟨⟨Z424,Z3651,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4065,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1810 44),Z2652⟩,⟨⟨Z607,Z3828,Z607,Z607⟩,⟨Z1330,(R Z4136 u109 109),Z1330,Z1330⟩,(R u71 Z2000 71),(R Z2805 u126 126)⟩,⟨⟨(R u1 Z798 1),Z3928,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1450 u61 61),(R u44 Z2230 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3517,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,(R Z4014 u127 127),Z981,Z981⟩,(R u65 Z1670 65),(R u57 Z2496 57)⟩,⟨⟨Z466,Z3716,Z466,Z466⟩,⟨Z1176,(R Z4082 u93 93),Z1176,Z1176⟩,Z1854,Z2670⟩,⟨⟨(R u70 Z674 70),Z3864,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1377,Z4155,Z1377,Z1377⟩,Z2042,(R u117 Z2844 117)⟩,⟨⟨Z854,Z3946,Z854,Z854⟩,Z1496,(R u44 Z2247 44),(R (R Z3313 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3966,Z895,Z895⟩,Z1544,Z2340⟩,⟨⟨(R u71 Z303 71),Z3585,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4035,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1733,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z527,Z3757,Z527,Z527⟩,⟨(R u57 Z1225 57),(R Z4104 u109 109),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2693⟩,⟨⟨(R u71 Z721 71),Z3899,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1400,(R u44 Z2119 44),Z2889⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3417,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3984,Z926,Z926⟩,(R Z1610 u64 64),Z2388⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,Z2630⟩,⟨⟨(R Z577 u108 108),Z3792,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1294 u58 58),(R Z4122 u127 127),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2768⟩,⟨⟨Z771,Z3916,Z771,Z771⟩,Z1417,(R u44 Z2175 44),Z3052⟩⟩,⟨⟨⟨Z163,Z3489,Z163,Z163⟩,⟨Z962,Z4000,Z962,Z962⟩,Z1636,(R u44 Z2448 44)⟩,⟨⟨Z437,Z3661,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4069,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1822,Z2656⟩,⟨⟨(R u6 Z641 6),Z3833,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1346 u59 59),Z4140,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2813⟩,⟨⟨(R u1 Z806 1),Z3934,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1454 u61 61),(R u44 Z2234 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3545,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,(R Z4018 u93 93),Z993,Z993⟩,Z1693,(R Z2511 u53 53)⟩,⟨⟨Z477,Z3722,Z477,Z477⟩,⟨Z1186,(R Z4087 u93 93),Z1186,Z1186⟩,(R (R Z1876 u5 5) u53 53),Z2677⟩,⟨⟨Z682,Z3874,Z682,Z682⟩,⟨Z1381,(R Z4163 u126 126),Z1381,Z1381⟩,Z2049,Z2860⟩,⟨⟨Z863,Z3950,Z863,Z863⟩,Z1502,Z2283,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3972,Z900,Z900⟩,Z1552,Z2345⟩,⟨⟨(R u71 Z311 71),Z3595,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),(R Z4039 u109 109),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,Z2594⟩,⟨⟨Z532,Z3767,Z532,Z532⟩,⟨(R u57 Z1232 57),Z4109,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),Z2698⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,Z1405,(R u44 Z2128 44),Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3434,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,(R Z3988 u93 93),Z933,Z933⟩,Z1615,Z2395⟩,⟨⟨(R u1 Z377 1),Z3623,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z4056,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1794 u107 107),(R Z2643 u113 113)⟩,⟨⟨Z583,Z3816,Z583,Z583⟩,⟨Z1312,(R Z4126 u107 107),Z1312,Z1312⟩,(R u7 Z1977 7),(R Z2777 u53 53)⟩,⟨⟨Z778,(R Z3920 u107 107),Z778,Z778⟩,Z1421,Z2183,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3500,Z190,Z190⟩,⟨Z972,Z4004,Z972,Z972⟩,Z1640,Z2476⟩,⟨⟨Z450,Z3680,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4074,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1844,Z2660⟩,⟨⟨(R u6 Z648 6),Z3841,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,(R Z4145 u126 126),Z1365,Z1365⟩,Z2023,Z2824⟩,⟨⟨Z814,(R Z3938 u127 127),Z814,Z814⟩,Z1486,(R u44 Z2238 44),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3563,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,(R Z4022 u107 107),Z1000,Z1000⟩,Z1705,Z2548⟩,⟨⟨Z484,Z3730,Z484,Z484⟩,⟨Z1196,Z4091,Z1196,Z1196⟩,(R u117 Z1890 117),Z2681⟩,⟨⟨(R u7 Z694 7),Z3878,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,(R (R Z4167 u126 126) u127 127),Z1385,Z1385⟩,Z2061,Z2866⟩,⟨⟨Z872,Z3954,Z872,Z872⟩,(R (R Z1529 u93 93) u126 126),(R Z2299 u61 61),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z3976 u126 126),Z907,Z907⟩,Z1565,Z2355⟩,⟨⟨Z315,Z3602,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4044,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2610⟩,⟨⟨(R u44 Z542 44),Z3776,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1271,(R Z4113 u107 107),Z1271,Z1271⟩,(R u70 Z1949 70),(R u125 (R u117 Z2740 117) 125)⟩,⟨⟨Z751,Z3908,Z751,Z751⟩,Z1409,Z2161,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z3992,Z942,Z942⟩,Z1622,Z2401⟩,⟨⟨Z391,Z3635,Z391,Z391⟩,⟨(R u7 Z1124 7),(R Z4061 u126 126),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u44 Z1801 44),Z2648⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z4131 u107 107) u127 127),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1991 71),(R u117 Z2785 117)⟩,⟨⟨Z787,Z3924,Z787,Z787⟩,Z1430,(R u44 Z2226 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3509,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z976,Z4010,Z976,Z976⟩,(R u1 Z1653 1),Z2485⟩,⟨⟨Z457,Z3696,Z457,Z457⟩,⟨Z1168,(R Z4078 u93 93),Z1168,Z1168⟩,(R Z1849 u108 108),Z2664⟩,⟨⟨Z656,Z3860,Z656,Z656⟩,⟨(R Z1373 u123 123),Z4150,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2034,(R u117 Z2835 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3942,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R u44 Z2242 44),Z3309⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3570,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z4026,Z1004,Z1004⟩,Z1716,(R Z2565 u58 58)⟩,⟨⟨Z496,Z3737,Z496,Z496⟩,⟨Z1204,Z4095,Z1204,Z1204⟩,(R u6 Z1912 6),Z2685⟩,⟨⟨(R u7 Z701 7),Z3882,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u57 Z2074 57),(R Z2880 u64 64)⟩,⟨⟨Z878,Z3958,Z878,Z878⟩,Z1534,Z2329,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z889,Z3963,Z889,Z889⟩,Z1540,Z2336⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3579,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4032,Z1057,Z1057⟩,Z1727,Z2583⟩,⟨⟨(R Z522 u107 107),Z3749,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1214,(R Z4101 u127 127),Z1214,Z1214⟩,(R u6 Z1921 6),Z2690⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R u57 Z2083 57),(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z921,Z3981,Z921,Z921⟩,Z1592,Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4049 u93 93),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,(R Z2619 u59 59)⟩,⟨⟨Z574,Z3787,Z574,Z574⟩,⟨(R Z1291 u58 58),Z4119,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1962 7),Z2765⟩,⟨⟨Z761,Z3913,Z761,Z761⟩,Z1414,(R (R Z2169 u108 108) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,(R Z3997 u109 109),Z952,Z952⟩,Z1633,Z2437⟩,⟨⟨Z427,Z3652,Z427,Z427⟩,⟨(R u71 Z1139 71),Z4066,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1812,Z2653⟩,⟨⟨Z633,Z3829,Z633,Z633⟩,⟨Z1339,(R Z4137 u109 109),Z1339,Z1339⟩,(R u71 Z2002 71),Z2806⟩,⟨⟨(R u1 Z800 1),Z3931,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1451 u61 61),(R u44 Z2231 44),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3519,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z4015,Z982,Z982⟩,(R u65 Z1673 65),(R u57 Z2497 57)⟩,⟨⟨Z469,Z3718,Z469,Z469⟩,⟨Z1178,(R Z4083 u93 93),Z1178,Z1178⟩,Z1857,Z2674⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1378,(R Z4156 u126 126),Z1378,Z1378⟩,Z2043,(R u117 Z2845 117)⟩,⟨⟨Z856,Z3947,Z856,Z856⟩,Z1497,(R u44 Z2248 44),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3967,Z896,Z896⟩,Z1547,Z2341⟩,⟨⟨(R u71 Z308 71),Z3589,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4036,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z528,Z3762,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4105,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1926,Z2694⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1402,(R u44 Z2121 44),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3424,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3985,Z928,Z928⟩,(R Z1611 u64 64),Z2390⟩,⟨⟨(R u1 Z370 1),Z3617,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,(R Z4053 u107 107),Z1105,Z1105⟩,Z1775,Z2639⟩,⟨⟨(R Z578 u108 108),Z3794,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1295 u58 58),(R (R Z4123 u107 107) u109 109),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2770⟩,⟨⟨Z772,Z3917,Z772,Z772⟩,Z1418,(R u44 Z2177 44),(R u44 Z3072 44)⟩⟩,⟨⟨⟨Z187,Z3491,Z187,Z187⟩,⟨Z964,Z4001,Z964,Z964⟩,Z1637,(R Z2459 u64 64)⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4070,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2657⟩,⟨⟨(R u6 Z642 6),Z3835,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1347 u59 59),Z4141,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2814⟩,⟨⟨(R u1 Z808 1),(R Z3935 u126 126),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,(R u44 Z2235 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4019,Z994,Z994⟩,Z1696,Z2541⟩,⟨⟨Z478,Z3725,Z478,Z478⟩,⟨Z1187,(R (R Z4088 u93 93) u126 126),Z1187,Z1187⟩,Z1879,Z2678⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,⟨Z1382,(R Z4164 u127 127),Z1382,Z1382⟩,Z2051,Z2862⟩,⟨⟨Z866,(R Z3951 u93 93),Z866,Z866⟩,Z1505,Z2285,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3973,Z902,Z902⟩,Z1553,Z2346⟩,⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4040,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2595⟩,⟨⟨(R u44 Z534 44),Z3769,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1234 57),Z4110,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2699⟩,⟨⟨Z745,Z3905,Z745,Z745⟩,Z1406,(R u44 Z2130 44),Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z3989,Z935,Z935⟩,Z1616,Z2396⟩,⟨⟨(R u1 Z379 1),Z3627,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4057,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1798 u107 107),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z584,Z3817,Z584,Z584⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4128 u107 107),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1978 7),(R u117 Z2780 117)⟩,⟨⟨Z781,(R Z3921 u109 109),Z781,Z781⟩,Z1422,(R Z2196 u59 59),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3501,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z4007,Z973,Z973⟩,(R u1 Z1644 1),(R Z2482 u108 108)⟩,⟨⟨Z451,Z3684,Z451,Z451⟩,⟨(R u71 Z1155 71),(R Z4075 u126 126),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1846 u108 108),Z2661⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4146 u127 127),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2025,(R Z2829 u53 53)⟩,⟨⟨(R u65 Z821 65),Z3939,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R u44 Z2239 44),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3564,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,(R Z4023 u109 109),Z1001,Z1001⟩,Z1707,Z2554⟩,⟨⟨Z490,Z3732,Z490,Z490⟩,⟨Z1198,(R Z4092 u107 107),Z1198,Z1198⟩,(R (R Z1900 u69 69) u109 109),Z2682⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R u57 Z2067 57),Z2869⟩,⟨⟨Z873,Z3955,Z873,Z873⟩,(R (R Z1530 u93 93) u126 126),(R Z2300 u61 61),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R Z3977 u127 127),Z911,Z911⟩,Z1566,Z2366⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3603,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2613⟩,⟨⟨(R u44 Z543 44),Z3778,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1274,(R Z4114 u109 109),Z1274,Z1274⟩,(R u70 Z1950 70),(R u117 Z2742 117)⟩,⟨⟨Z752,Z3909,Z752,Z752⟩,Z1410,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3456,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z3993,Z945,Z945⟩,Z1626,Z2404⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),(R Z4062 u127 127),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2649⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4132 u109 109),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1993 71),(R u117 Z2786 117)⟩,⟨⟨Z789,Z3925,Z789,Z789⟩,Z1431,(R u44 Z2227 44),Z3178⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3510,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z977,(R Z4011 u126 126),Z977,Z977⟩,(R u1 Z1656 1),(R Z2486 u108 108)⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1170,(R Z4079 u93 93),Z1170,Z1170⟩,(R Z1850 u108 108),Z2665⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4151 u126 126),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2038,(R u117 Z2836 117)⟩,⟨⟨Z845,Z3943,Z845,Z845⟩,Z1492,(R u44 Z2243 44),Z3310⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3572,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1009,Z4028,Z1009,Z1009⟩,Z1720,(R Z2566 u58 58)⟩,⟨⟨Z501,Z3739,Z501,Z501⟩,⟨Z1207,Z4096,Z1207,Z1207⟩,(R u6 Z1914 6),Z2686⟩,⟨⟨(R u7 Z703 7),Z3883,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u57 Z2076 57),(R Z2881 u64 64)⟩,⟨⟨Z880,(R Z3959 u107 107),Z880,Z880⟩,Z1535,Z2330,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,Z3964,Z892,Z892⟩,Z1541,Z2337⟩,⟨⟨(R u71 Z301 71),Z3581,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4033,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1730,Z2586⟩,⟨⟨(R Z525 u107 107),Z3752,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1220 57),Z4102,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),Z2691⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,Z2117,Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3413,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z3982,Z924,Z924⟩,Z1601,Z2383⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3614,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4050,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,Z2626⟩,⟨⟨(R Z575 u108 108),Z3789,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),Z2766⟩,⟨⟨Z768,Z3914,Z768,Z768⟩,Z1415,(R u44 Z2171 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3477,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z953,(R Z3998 u109 109),Z953,Z953⟩,Z1634,(R u44 Z2440 44)⟩,⟨⟨Z431,Z3653,Z431,Z431⟩,⟨(R u71 Z1142 71),(R Z4067 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1814 44),Z2654⟩,⟨⟨(R u6 Z635 6),Z3830,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1344 u59 59),(R (R Z4138 u109 109) u126 126),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨(R u1 Z802 1),Z3932,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1452 u61 61),(R u44 Z2232 44),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3521,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z983,Z4016,Z983,Z983⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z472,Z3719,Z472,Z472⟩,⟨Z1181,(R Z4084 u93 93),Z1181,Z1181⟩,Z1863,Z2675⟩,⟨⟨(R u70 Z677 70),Z3868,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,(R Z4157 u127 127),Z1379,Z1379⟩,Z2045,(R Z2857 u127 127)⟩,⟨⟨Z858,Z3948,Z858,Z858⟩,Z1499,(R u44 Z2249 44),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3968,Z897,Z897⟩,Z1549,Z2342⟩,⟨⟨(R u71 Z309 71),Z3591,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z529,Z3763,Z529,Z529⟩,⟨(R u57 Z1229 57),Z4106,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2696⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,Z2124,Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3425,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3986,Z929,Z929⟩,(R Z1612 u64 64),Z2392⟩,⟨⟨(R u1 Z373 1),Z3619,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,(R Z4054 u109 109),Z1110,Z1110⟩,Z1778,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z579 u108 108),Z3810,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1306,(R Z4124 u107 107),Z1306,Z1306⟩,(R u7 Z1974 7),Z2771⟩,⟨⟨Z775,Z3918,Z775,Z775⟩,Z1419,(R u44 Z2179 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3495,Z188,Z188⟩,⟨Z966,Z4002,Z966,Z966⟩,Z1638,Z2469⟩,⟨⟨Z443,Z3670,Z443,Z443⟩,⟨(R u71 Z1150 71),Z4071,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1831,Z2658⟩,⟨⟨(R u6 Z644 6),Z3837,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),Z4143,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2017,Z2815⟩,⟨⟨(R u1 Z809 1),(R Z3936 u126 126),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1482,(R u44 Z2236 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3547,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4020,Z998,Z998⟩,Z1699,Z2542⟩,⟨⟨Z480,Z3727,Z480,Z480⟩,⟨Z1189,(R (R Z4089 u93 93) u127 127),Z1189,Z1189⟩,(R u117 Z1881 117),Z2679⟩,⟨⟨(R u7 Z688 7),Z3876,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,(R Z4165 u126 126),Z1383,Z1383⟩,Z2054,Z2863⟩,⟨⟨Z868,(R Z3952 u93 93),Z868,Z868⟩,Z1518,Z2289,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3974,Z903,Z903⟩,Z1555,Z2348⟩,⟨⟨(R u71 Z313 71),Z3598,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4041,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1747,Z2601⟩,⟨⟨(R u44 Z537 44),Z3771,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1235 57),(R Z4111 u126 126),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨Z746,Z3906,Z746,Z746⟩,Z1407,(R u44 Z2132 44),Z2906⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨Z937,Z3990,Z937,Z937⟩,Z1617,Z2398⟩,⟨⟨(R u1 Z385 1),Z3632,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z4059,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z590,Z3818,Z590,Z590⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4129 u107 107),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1979,(R u117 Z2782 117)⟩,⟨⟨Z784,(R Z3922 u109 109),Z784,Z784⟩,Z1423,(R u44 Z2224 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3505,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,Z4008,Z974,Z974⟩,(R u1 Z1647 1),(R Z2483 u108 108)⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,⟨(R u71 Z1156 71),(R Z4076 u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1847 u108 108),Z2662⟩,⟨⟨(R u6 Z651 6),Z3858,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4147,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2028,(R Z2832 u53 53)⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R u44 Z2240 44),Z3307⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3566,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4024,Z1002,Z1002⟩,Z1710,(R Z2562 u58 58)⟩,⟨⟨Z493,Z3733,Z493,Z493⟩,⟨Z1200,(R Z4093 u109 109),Z1200,Z1200⟩,Z1905,Z2683⟩,⟨⟨(R u7 Z697 7),Z3880,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u57 Z2070 57),Z2871⟩,⟨⟨Z875,Z3956,Z875,Z875⟩,(R (R Z1531 u93 93) u126 126),(R Z2301 u61 61),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,(R Z3978 u127 127),Z913,Z913⟩,(R (R Z1584 u93 93) u127 127),Z2368⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3608,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4046 u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R Z2615 u59 59)⟩,⟨⟨Z548,Z3780,Z548,Z548⟩,⟨Z1277,Z4115,Z1277,Z1277⟩,(R u70 Z1951 70),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z755,Z3910,Z755,Z755⟩,Z1411,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3467,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z3994,Z947,Z947⟩,Z1627,(R (R (R Z2434 u107 107) u109 109) u127 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3644,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),(R Z4063 u93 93),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u44 Z1804 44),Z2650⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,(R Z4133 u109 109),Z1322,Z1322⟩,(R u71 Z1994 71),Z2791⟩,⟨⟨Z792,Z3926,Z792,Z792⟩,Z1434,(R u44 Z2228 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3512,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,(R Z4012 u126 126),Z979,Z979⟩,(R u1 Z1659 1),(R Z2487 u108 108)⟩,⟨⟨Z460,Z3708,Z460,Z460⟩,⟨Z1172,(R (R Z4080 u93 93) u107 107),Z1172,Z1172⟩,(R Z1851 u108 108),Z2666⟩,⟨⟨(R u70 Z670 70),Z3862,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,(R Z4152 u127 127),Z1375,Z1375⟩,Z2039,Z2838⟩,⟨⟨Z847,Z3944,Z847,Z847⟩,Z1493,(R u44 Z2244 44),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3574,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4029,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1721,(R Z2567 u58 58)⟩,⟨⟨Z503,Z3742,Z503,Z503⟩,⟨Z1210,Z4098,Z1210,Z1210⟩,(R u6 Z1915 6),Z2687⟩,⟨⟨(R u7 Z704 7),Z3884,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u57 Z2078 57),Z2882⟩,⟨⟨Z882,(R Z3960 u107 107),Z882,Z882⟩,Z1537,Z2332,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470580 ok2470580)
