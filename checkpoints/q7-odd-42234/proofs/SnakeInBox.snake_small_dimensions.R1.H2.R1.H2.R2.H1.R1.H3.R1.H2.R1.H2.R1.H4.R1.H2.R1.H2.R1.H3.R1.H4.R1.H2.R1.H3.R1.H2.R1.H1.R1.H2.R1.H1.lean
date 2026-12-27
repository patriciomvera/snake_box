import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1095566 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 12080685108) (lf 1204357) (lf 1204357)) (lf 170428463513655) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 119856968712216) (lf 99516339626131) (lf 99516339626131)) (lf 105015911276699) (lf 136904298930329) (lf 1024101)) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (lf 106115691421873) (lf 140202833862815) (lf 141304358969537)) (node (lf 101716168335497) (lf 119310502125765) (lf 196819561537606) (lf 3391829))) (node (node (node (lf 1188989886728896521) (lf 1187975) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 855784546461073558) (lf 14698569875) (lf 140203907735783)) (node (node (lf 100615985488019) (lf 123156577386536) (lf 100615985488019) (lf 100615985488019)) (lf 103916399665309) (lf 122610245066907) (lf 136904768684216)) (node (node (lf 10671579287) (lf 138551887888456) (lf 10671579287) (lf 10671579287)) (lf 14161584323) (lf 12986944728738600452128) (lf 3482023)) (node (lf 15906218149) (lf 8560262142083443769480) (lf 66527500755045) (lf 3490145))) (node (node (node (lf 1433745) (lf 16912539772) (lf 1433745) (lf 1433745)) (lf 66524279119913) (lf 999917878962176198) (lf 13577312605488510992464)) (node (node (lf 88520954929301) (lf 126455917625396) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956087) (lf 53332555767837) (lf 139105067049149)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (lf 1026932878448541828) (lf 123709622460577) (lf 3490073)) (node (lf 132504104607919) (lf 14027432139) (lf 132506789404901) (lf 3408241))) (node (node (node (lf 1712273) (lf 15302008932) (lf 1712273) (lf 1712273)) (lf 106115288703129) (lf 53332287332425) (lf 9445818464107210014896)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (lf 140200551833775) (lf 53332690034767) (lf 1720444884026638398)) (node (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 127008023109831) (lf 128108474425509) (lf 3277117)) (node (lf 837769598330101906) (lf 14027448523) (lf 136905372803241) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 13422862408) (lf 1597587) (lf 1597587)) (lf 170428463505430) (lf 132506252353743) (lf 1080994217999302828)) (node (node (lf 810733704834072708) (lf 131951596797976) (lf 810733704834072708) (lf 810733704834072708)) (lf 1126004373065261210) (lf 1117015867454570648) (lf 827445)) (node (node (lf 10805813397) (lf 131954281152576) (lf 10805813397) (lf 10805813397)) (lf 141300197744825) (lf 140202699612367) (lf 141304224751809)) (node (lf 128104447385737) (lf 128107132035271) (lf 128108608643271) (lf 3424599))) (node (node (node (lf 7379454313395251101828) (lf 12214919222) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339772813337) (lf 1761367) (lf 140203907735727)) (node (node (lf 6715326495144419672198) (lf 136350717116456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557138605) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 14966579351) (lf 15033172052) (lf 14966579351) (lf 14966579351)) (lf 15235342531) (lf 141302345490653) (lf 3178761)) (node (lf 12819243183) (lf 6107553867) (lf 62129454243913) (lf 3391845))) (node (node (node (lf 1695879) (lf 12080021521) (lf 1695879) (lf 1695879)) (lf 66524279021593) (lf 999917328870719638) (lf 13577312605488242360368)) (node (node (lf 119309428007063) (lf 139650057355316) (lf 119309428007063) (lf 119309428007063)) (lf 106115691405471) (lf 123709890977949) (lf 139104127525053)) (node (node (lf 8265006124671624773776) (lf 126458467762266) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 56630151028807) (lf 9445746397716005191840) (lf 3211553)) (node (lf 132504104607913) (lf 14027432133) (lf 136905372803303) (lf 3506545))) (node (node (node (lf 14161191059) (lf 16644186232) (lf 14161191059) (lf 14161191059)) (lf 136901614280857) (lf 48933972287513) (lf 9445818463007429755056)) (node (node (lf 102814874558611) (lf 14362820694) (lf 102814874558611) (lf 102814874558611)) (lf 9371810785588751548574) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 1035923583082487942) (lf 136354877866086) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8486466157489704943750) (lf 130307766132933) (lf 3522881)) (node (lf 103915996995749) (lf 13893198023) (lf 199018987487306) (lf 3359103)))) (node (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 105015777091735) (lf 8265082710607389065360) (lf 7584211047)) (node (node (lf 47832447000599) (lf 98967321215016) (lf 47832447000599) (lf 47832447000599)) (lf 35738221977629) (lf 12765570287955624935450) (lf 1693419987324829752)) (node (node (lf 14832345237) (lf 13422461000) (lf 14832345237) (lf 14832345237)) (lf 7121298999747529801888) (lf 8265145767599913156766) (lf 141303956250849)) (node (lf 8560081976655523119240) (lf 128107132035269) (lf 131407143297191) (lf 3391835))) (node (node (node (lf 1679505) (lf 1106004) (lf 1679505) (lf 1679505)) (lf 66524816023607) (lf 12617996333166656798742) (lf 1144046262788341934)) (node (node (lf 7896026205551422750854) (lf 12483723316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472861) (lf 1810525) (lf 16846119099)) (node (node (lf 53330676293663) (lf 16643981396) (lf 53330676293663) (lf 53330676293663)) (lf 1613893) (lf 123710025179297) (lf 3260685)) (node (lf 16040583343) (lf 120410416439491) (lf 57731273269289) (lf 3457383))) (node (node (node (lf 927837191354318982) (lf 12886089792) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297269) (lf 66526426882133) (lf 132507192107217)) (node (node (lf 119307280490633) (lf 12214501430) (lf 119307280490633) (lf 119307280490633)) (lf 140200686117047) (lf 139103322218653) (lf 1139548160517701820)) (node (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 118210990497987) (lf 15504023779) (lf 3457321)) (node (lf 8855301943827497287824) (lf 15906480325) (lf 128108608430249) (lf 3375481))) (node (node (node (lf 12013756563) (lf 92369177608216) (lf 12013756563) (lf 12013756563)) (lf 136901614182553) (lf 66526963769369) (lf 1859795)) (node (node (lf 120407194820755) (lf 15436562534) (lf 120407194820755) (lf 120407194820755)) (lf 1581121) (lf 123710025195735) (lf 1153061708313116862)) (node (node (lf 31339370061833) (lf 138554572243056) (lf 31339370061833) (lf 31339370061833)) (lf 57729259987013) (lf 1062977070778040516) (lf 3227975)) (node (lf 101716973625493) (lf 16040714439) (lf 7584194637) (lf 3473791)))) (node (node (node (node (lf 1368199) (lf 16644087928) (lf 1368199) (lf 1368199)) (lf 855785096552530086) (lf 14698602707) (lf 69826572574799)) (node (node (lf 118207768879251) (lf 109962437656616) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187757) (lf 122610379350171) (lf 136904835801273)) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (lf 9445602264933327044768) (lf 1843297) (lf 9482770504547611443392)) (node (lf 11879686309) (lf 8560262142083443769540) (lf 1071984270166769830) (lf 3375457))) (node (node (node (lf 1679533) (lf 15301927012) (lf 1679533) (lf 1679533)) (lf 35737953542185) (lf 122610110881943) (lf 1144045712428351662)) (node (node (lf 84628054252200188107210772) (lf 117659824472116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9298023808194401632412) (lf 53332555816989) (lf 141304224768237)) (node (node (lf 53330676293657) (lf 123159664394326) (lf 53330676293657) (lf 53330676293657)) (lf 125907840311491) (lf 141302345474265) (lf 3211543)) (node (lf 97318524526761) (lf 5436448843) (lf 57731139051561) (lf 3391851))) (node (node (node (lf 663569) (lf 14362484822) (lf 663569) (lf 663569)) (lf 101717107875993) (lf 53332287348761) (lf 132507057856721)) (node (node (lf 7969714099905612644488) (lf 126456051843126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911309471) (lf 1135028616763637916) (lf 210015244632158)) (node (node (lf 1026915284316102788) (lf 138553498501216) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 127008023060679) (lf 1876069) (lf 3424567)) (node (lf 12148170899) (lf 5436465227) (lf 136904835899593) (lf 3473785))) (node (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (lf 9150449853405299277976) (lf 136903762043081) (lf 1024121)) (node (node (lf 981871590655615122) (lf 17047175294) (lf 981871590655615122) (lf 981871590655615122)) (lf 11806208975238779502624) (lf 123710025162959) (lf 141304359002337)) (node (node (lf 10920940896786848227336) (lf 139654889193596) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 99135754527523827993837576) (lf 1062977070777794724) (lf 3490121)) (node (lf 828761849185206420) (lf 53331750412361) (lf 132507057823949) (lf 1089553))))) (node (node (node (node (node (lf 1597573) (lf 12214902838) (lf 1597573) (lf 1597573)) (lf 1396149973103861782) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 855787295844221082) (lf 136903761928345) (lf 1024085)) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (lf 141300197744829) (lf 122610245099727) (lf 141304358904001)) (node (lf 128104447402121) (lf 128106595147973) (lf 1612349146718330950) (lf 3424597))) (node (node (node (lf 110512261243017) (lf 10201653272) (lf 110512261243017) (lf 110512261243017)) (lf 1515577) (lf 981902380672499858) (lf 132507192058063)) (node (node (lf 118208171532435) (lf 125355600674856) (lf 118208171532435) (lf 118208171532435)) (lf 139100906021045) (lf 122610245001371) (lf 1153058409375531192)) (node (node (lf 12819095707) (lf 139651399532616) (lf 12819095707) (lf 12819095707)) (lf 15235326147) (lf 12986944728738332016672) (lf 3514795)) (node (lf 15906349229) (lf 8560262142083443753096) (lf 57731273498697) (lf 3514795))) (node (node (node (lf 1695889) (lf 17046757502) (lf 1695889) (lf 1695889)) (lf 35737953443865) (lf 999917878962176150) (lf 13577312605488510992432)) (node (node (lf 119307280507029) (lf 131953475846196) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956063) (lf 105181121517887267174711324) (lf 141304224653533)) (node (node (lf 123708011454617) (lf 138552827412566) (lf 123708011454617) (lf 123708011454617)) (lf 1026932878649892996) (lf 141302345441441) (lf 3522841)) (node (lf 106114751766697) (lf 13758980293) (lf 136904835916005) (lf 3441009))) (node (node (node (lf 10134659219) (lf 15436226662) (lf 10134659219) (lf 10134659219)) (lf 136902151184565) (lf 66526963769429) (lf 8892402629997261095088)) (node (node (lf 155033153011739) (lf 12886425664) (lf 155033153011739) (lf 155033153011739)) (lf 140200551833759) (lf 69825498701915) (lf 1720444884026638398)) (node (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 7896134315035445444742) (lf 130307497681093) (lf 3350935)) (node (lf 1482805) (lf 14027448519) (lf 136904835670185) (lf 3441021)))) (node (node (node (node (lf 106662426886276) (lf 1089620) (lf 106662426886276) (lf 106662426886276)) (lf 101717107957927) (lf 132505178579145) (lf 1135039063399170220)) (node (node (lf 810733705035423876) (lf 136349643374616) (lf 810733705035423876) (lf 810733705035423876)) (lf 1126003273486450842) (lf 1117015867454455960) (lf 696373)) (node (node (lf 12684894365) (lf 136352327729216) (lf 12684894365) (lf 12684894365)) (lf 141300197744817) (lf 140202699612319) (lf 141304224686305)) (node (lf 101716705222793) (lf 128107668906183) (lf 128108608643239) (lf 3473751))) (node (node (node (lf 147339658625040) (lf 1523847) (lf 147339658625040) (lf 147339658625040)) (lf 66524279136309) (lf 1540282755513507910) (lf 140203773452495)) (node (node (lf 7895918115861830975622) (lf 138549740404776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557138589) (lf 9224371956933029609626) (lf 16980598971)) (node (node (lf 14966841503) (lf 15301640276) (lf 14966841503) (lf 14966841503)) (lf 14161633475) (lf 123710025212065) (lf 3227913)) (node (lf 16040468655) (lf 113813212455107) (lf 62129454243881) (lf 3359079))) (node (node (node (lf 1433759) (lf 12080783412) (lf 1433759) (lf 1433759)) (lf 106115288719541) (lf 1777753) (lf 13577312604388730732592)) (node (node (lf 88520954912905) (lf 12483739702) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117051) (lf 139103053766861) (lf 1153060609606910172)) (node (node (lf 8265006124671624741008) (lf 136354072559706) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 56630687899719) (lf 9445746397716005126304) (lf 3375401)) (node (lf 7084346957107568115856) (lf 14832771277) (lf 132506789404873) (lf 3539313))) (node (node (node (lf 10403111059) (lf 16912621692) (lf 10403111059) (lf 10403111059)) (lf 106115288604825) (lf 66526426865689) (lf 2056419)) (node (node (lf 120407060603027) (lf 14631256154) (lf 120407060603027) (lf 120407060603027)) (lf 9371810785588751483038) (lf 53332690001951) (lf 1153061709118554334)) (node (node (lf 1035927981128999046) (lf 138553901154406) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1646665) (lf 130307766132901) (lf 3547567)) (node (lf 103915996995733) (lf 14966972619) (lf 1941613) (lf 3383707)))) (node (node (node (node (lf 1613957) (lf 15301910628) (lf 1613957) (lf 1613957)) (lf 101717107859607) (lf 8855378520966094717072) (lf 8523751535)) (node (node (lf 47832447049751) (lf 100066832859176) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311925) (lf 1558297154291458074) (lf 141303956185305)) (node (node (lf 14832607389) (lf 117661166649416) (lf 14832607389) (lf 14832607389)) (lf 9445602264933595545776) (lf 9371954918371161129118) (lf 141303956250817)) (node (lf 8560118005452542083208) (lf 128107668906181) (lf 1071984270166999238) (lf 3473755))) (node (node (node (lf 1417349) (lf 14362402902) (lf 1417349) (lf 1417349)) (lf 31339772715033) (lf 1540282755446259734) (lf 1080995317645164718)) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 53332555817045) (lf 1144052860663316666)) (node (node (lf 35736342732825) (lf 16912449620) (lf 35736342732825) (lf 35736342732825)) (lf 55531042054213) (lf 141302345490641) (lf 3326221)) (node (lf 1071961176731410598) (lf 113263389532354) (lf 66528037642341) (lf 3506535))) (node (node (node (lf 1187857) (lf 13422960712) (lf 1187857) (lf 1187857)) (lf 106115288719529) (lf 48934106603545) (lf 141303419363561)) (node (node (lf 119309428007061) (lf 119858981978166) (lf 119309428007061) (lf 119309428007061)) (lf 140200686117039) (lf 1135030266232520908) (lf 1153060608667254972)) (node (node (lf 125906229469349) (lf 126458870415456) (lf 125906229469349) (lf 125906229469349)) (lf 127007083520195) (lf 15369789635) (lf 3506473)) (node (lf 8855301943827363070096) (lf 15906611405) (lf 136905372803301) (lf 3408249))) (node (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (lf 7084382990303170461848) (lf 66526426767385) (lf 1859763)) (node (node (lf 120409073901723) (lf 16107651184) (lf 120409073901723) (lf 120409073901723)) (lf 35738356162593) (lf 123710025195727) (lf 1148555359906676926)) (node (node (lf 1333122668064800809) (lf 139654083887216) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 40136939708425) (lf 1062977070778040484) (lf 3375433)) (node (lf 103915996881045) (lf 16040845519) (lf 68727060930661) (lf 3506559)))) (node (node (node (node (lf 1630343) (lf 16912523388) (lf 1630343) (lf 1630343)) (lf 855785096552530070) (lf 14430134467) (lf 8523735143)) (node (node (lf 100615985504407) (lf 11274977320) (lf 100615985504407) (lf 100615985504407)) (lf 106115557187741) (lf 121510733439179) (lf 140754200363224)) (node (node (lf 10805829787) (lf 126457259802696) (lf 10805829787) (lf 10805829787)) (lf 9445602263833815416992) (lf 12986944728738600517712) (lf 9482761497348356702400)) (node (lf 12685025453) (lf 7969930299079227113608) (lf 1071983720075411622) (lf 3408225))) (node (node (node (lf 918828892453732484) (lf 15436144742) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953542169) (lf 119311441649815) (lf 1974385)) (node (node (lf 84628054252196339615170568) (lf 119858847760436) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9298023808193998979228) (lf 68725718605909) (lf 141304224768221)) (node (node (lf 87045020344130017658339344) (lf 125358687682646) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125907840344261) (lf 123709890961569) (lf 3375385)) (node (lf 106114751783085) (lf 7315529805) (lf 66528037642281) (lf 3457387))) (node (node (node (lf 1187977) (lf 14630920282) (lf 1187977) (lf 1187977)) (lf 136901614297257) (lf 66526426882121) (lf 141303419314353)) (node (node (lf 7969822186296669536392) (lf 131953610063926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866551) (lf 1135030266232406172) (lf 210015244632126)) (node (node (lf 1026919682362613892) (lf 139653010145376) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 118211393151171) (lf 1603340847951945796) (lf 3473719)) (node (lf 12550856883) (lf 5436465223) (lf 136904835899561) (lf 3506553))) (node (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 105016045559987) (lf 119311441666201) (lf 991333)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 11806208975238511067168) (lf 140202833862871) (lf 141304359002305)) (node (lf 97318121824421) (lf 99135754527527676485877768) (lf 1892455) (lf 3490127)) (node (lf 846776247694688404) (lf 62128917192783) (lf 132507057823917) (lf 1187973))))) (node (node (node (node (node (lf 1204359) (lf 1523845) (lf 1204359) (lf 1204359)) (lf 170428060852246) (lf 101553901283135817486237712) (lf 1135039063399366860)) (node (node (lf 702645114753925252) (lf 125354526933016) (lf 702645114753925252) (lf 702645114753925252)) (lf 1126004373065261234) (lf 1117015867454570696) (lf 1024053)) (node (node (lf 12684861595) (lf 125357211287616) (lf 12684861595) (lf 12684861595)) (lf 106115691389105) (lf 140202699612375) (lf 141304224751857)) (node (lf 101716705222821) (lf 110514274869385) (lf 196819964190790) (lf 3359063))) (node (node (node (lf 6198790635083801870468) (lf 11275395112) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737953558581) (lf 5704818709) (lf 132507192058031)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021037) (lf 9224371956933029675210) (lf 1153058409375531192)) (node (node (lf 14966579355) (lf 14362001492) (lf 14966579355) (lf 14966579355)) (lf 13624729795) (lf 12986944727638820388896) (lf 3547567)) (node (lf 1062952877965025444) (lf 1663051) (lf 57731273498665) (lf 3539297))) (node (node (node (lf 1302663) (lf 10201735192) (lf 1302663) (lf 1302663)) (lf 66524816023593) (lf 972895731106496662) (lf 111225344864161882050265136)) (node (node (lf 101715631349911) (lf 136351522422836) (lf 101715631349911) (lf 101715631349911)) (lf 106115691405495) (lf 123709890977997) (lf 141304224653501)) (node (node (lf 7084274890716363292816) (lf 139652339056726) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1630279) (lf 9445746397716005191888) (lf 3162395)) (node (lf 132503030833321) (lf 14832738507) (lf 128108608659657) (lf 3457393))) (node (node (node (lf 10403094675) (lf 16107315312) (lf 10403094675) (lf 10403094675)) (lf 101716973658265) (lf 53332287332377) (lf 9445818464107209818288)) (node (node (lf 87421711769747) (lf 13423296584) (lf 87421711769747) (lf 87421711769747)) (lf 7084410014100092207262) (lf 53332690034719) (lf 141304358887615)) (node (node (lf 127005875364007) (lf 139653278580836) (lf 127005875364007) (lf 127005875364007)) (lf 8486430125394151096454) (lf 130307497681061) (lf 3440961)) (node (lf 103916265447603) (lf 14966989007) (lf 8855486620552901755048) (lf 3506557)))) (node (node (node (node (lf 1122437) (lf 14362386518) (lf 1122437) (lf 1122437)) (lf 101717107957911) (lf 132506252353741) (lf 9298240007367613317292)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 1126004372998078618) (lf 1794139) (lf 13724936103171109584948)) (node (node (lf 14832378013) (lf 138551351017536) (lf 14832378013) (lf 14832378013)) (lf 141300197744801) (lf 140202699579599) (lf 141304224686273)) (node (lf 128104984289417) (lf 128106595147913) (lf 131407277777095) (lf 3490135))) (node (node (node (lf 1286289) (lf 12886007872) (lf 1286289) (lf 1286289)) (lf 35737953558569) (lf 1540282755513507862) (lf 140203773452463)) (node (node (lf 7896026202252887867526) (lf 139649252048936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139101174472885) (lf 9224362949183415074970) (lf 17114816731)) (node (node (lf 8191210140627843104918) (lf 15435874388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15235375299) (lf 123710025179345) (lf 3195149)) (node (lf 12819226791) (lf 120410416455883) (lf 66527500755017) (lf 3408231))) (node (node (node (lf 1695903) (lf 12215001142) (lf 1695903) (lf 1695903)) (lf 101717107974313) (lf 53332287348821) (lf 132507192107241)) (node (node (lf 119307817394325) (lf 105565330604086) (lf 119307817394325) (lf 119307817394325)) (lf 106115691372719) (lf 139103053766813) (lf 1153060609606910140)) (node (node (lf 8265006124671490523280) (lf 138553095848026) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1468229558850879559) (lf 9445746397715736690848) (lf 3408169)) (node (lf 8855234388183685070992) (lf 15906513101) (lf 136904835915977) (lf 3277173))) (node (node (node (lf 12013723795) (lf 17046683665) (lf 12013723795) (lf 12013723795)) (lf 136902151184553) (lf 66526963769417) (lf 2056403)) (node (node (lf 120409073885339) (lf 15033909344) (lf 120409073885339) (lf 120409073885339)) (lf 9371810785588483047582) (lf 69825364451415) (lf 1153061709118554302)) (node (node (lf 1035927981531652230) (lf 139653412798566) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 44535120453701) (lf 128108474179749) (lf 3227973)) (node (lf 103916265447589) (lf 16040714443) (lf 7584194661) (lf 3408255)))) (node (node (node (node (lf 1122439) (lf 15436128358) (lf 1122439) (lf 1122439)) (lf 105015642841239) (lf 8855446076609906966672) (lf 69826572574823)) (node (node (lf 1252047977422454807) (lf 12483625000) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1423205656064065564) (lf 122610379350227) (lf 141303956185273)) (node (node (lf 8117414157133615939732) (lf 119860189937736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9445602264933595545760) (lf 9371954918370892693662) (lf 141303956119745)) (node (lf 8560118009301034123400) (lf 119310502109321) (lf 1071984270166999206) (lf 3490139))) (node (node (node (lf 1417373) (lf 14630838362) (lf 1417373) (lf 1417373)) (lf 66524279136297) (lf 119311441748119) (lf 1144046262788145326)) (node (node (lf 18143619768341) (lf 109963242962996) (lf 18143619768341) (lf 18143619768341)) (lf 139100905971869) (lf 53332555817037) (lf 2072701)) (node (node (lf 53328528777241) (lf 17046683732) (lf 53328528777241) (lf 53328528777241)) (lf 1459221260487196741) (lf 141302345490593) (lf 3162383)) (node (lf 1450033) (lf 119860593524939) (lf 62129454227529) (lf 3539303))) (node (node (node (lf 139273) (lf 688145) (lf 139273) (lf 139273)) (lf 106115288719513) (lf 53332287348809) (lf 141303419363537)) (node (node (lf 101715631349897) (lf 123157516910646) (lf 101715631349897) (lf 101715631349897)) (lf 140200686117023) (lf 1008927827197264028) (lf 2089087)) (node (node (lf 125906229502117) (lf 131956428636256) (lf 125906229502117) (lf 125906229502117)) (lf 118211393167559) (lf 15504007363) (lf 3522857)) (node (lf 12282405043) (lf 8707854109071898132676) (lf 132506789388489) (lf 3424633))) (node (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9150449853405433594024) (lf 123709622509769) (lf 1728691)) (node (node (lf 120409073868947) (lf 16644522104) (lf 120409073868947) (lf 120409073868947)) (lf 11806208975238779568176) (lf 140202833862875) (lf 141304359002361)) (node (node (lf 1333122668064743432) (lf 138555109113976) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 44535120453641) (lf 1044961022799544484) (lf 3424585)) (node (lf 846777897163571364) (lf 8781650092566125297862) (lf 62129722662989) (lf 3539327)))) (node (node (node (node (lf 40134926082057) (lf 17046741118) (lf 40134926082057) (lf 40134926082057)) (lf 828762948696850582) (lf 14430134419) (lf 7449927759)) (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472891) (lf 121510733439131) (lf 140754200363192)) (node (node (lf 12819112095) (lf 131954818023496) (lf 12819112095) (lf 12819112095)) (lf 13356277955) (lf 106389051217826615441096736) (lf 3219847)) (node (lf 15906250925) (lf 8560226109437932765320) (lf 1908841) (lf 3440993))) (node (node (node (lf 148439304486928) (lf 16107233392) (lf 148439304486928) (lf 148439304486928)) (lf 66524816023605) (lf 122609976631447) (lf 62129856716849)) (node (node (lf 84628054252200188107210760) (lf 123157382692916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1564735) (lf 53332555767885) (lf 141304224768189)) (node (node (lf 88521357631641) (lf 126458199326806) (lf 88521357631641) (lf 88521357631641)) (lf 918844288368394372) (lf 141302345474257) (lf 3424537)) (node (lf 106114751783081) (lf 7315497029) (lf 62129453998121) (lf 3285391))) (node (node (node (lf 1319057) (lf 15033171985) (lf 1319057) (lf 1319057)) (lf 136901614297241) (lf 48934106505241) (lf 132506789224625)) (node (node (lf 7969822190145161576584) (lf 136351656640566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551866543) (lf 1826911) (lf 210015244501054)) (node (node (lf 1026919682631049348) (lf 126459138850916) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 127007486173379) (lf 130307766132963) (lf 3506487)) (node (lf 12282388627) (lf 6375989319) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 46732801155093) (lf 10201235480) (lf 46732801155093) (lf 46732801155093)) (lf 105016045559963) (lf 136903762043033) (lf 991317)) (node (node (lf 4093911069) (lf 12885590080) (lf 4093911069) (lf 4093911069)) (lf 11806208974138999439392) (lf 123710025162911) (lf 141304358969585)) (node (lf 101716168335525) (lf 99135754527527676485861384) (lf 1612349146718330950) (lf 3244369)) (node (lf 846777897163456660) (lf 53331750395977) (lf 139104396091597) (lf 10201636888))))) (node (node (node (node (node (lf 1597575) (lf 12885991488) (lf 1597575) (lf 1597575)) (lf 1396149973103861782) (lf 123709085573321) (lf 1135039063399366828)) (node (node (lf 810731505810817156) (lf 126454038577176) (lf 810731505810817156) (lf 810731505810817156)) (lf 9224227824150620029082) (lf 1008925627905540248) (lf 827477)) (node (node (lf 14832345243) (lf 126456722931776) (lf 14832345243) (lf 14832345243)) (lf 106115691389089) (lf 122610245099679) (lf 141304224751841)) (node (lf 128104984289445) (lf 119311039013063) (lf 131407277777123) (lf 3408215))) (node (node (node (lf 7379382255801213173892) (lf 12080701492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339772813353) (lf 12544200349672429617172) (lf 140203907735759)) (node (node (lf 118209782210711) (lf 131952670539816) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021021) (lf 8191345281055680184474) (lf 17114833147)) (node (node (lf 12819095703) (lf 14630469716) (lf 12819095703) (lf 12819095703)) (lf 14161600707) (lf 123710025212121) (lf 3383707)) (node (lf 11879702695) (lf 6107537483) (lf 66528037642343) (lf 3375461))) (node (node (node (lf 1433735) (lf 11275477032) (lf 1433735) (lf 1433735)) (lf 66524816023577) (lf 999917878962077846) (lf 13577312605488510795824)) (node (node (lf 119307280507017) (lf 138550545711156) (lf 119307280507017) (lf 119307280507017)) (lf 106115691405487) (lf 139103322218715) (lf 141304224522429)) (node (node (lf 8264866511433774596240) (lf 123159932829786) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 47834058006599) (lf 8302034753247350751392) (lf 3244315)) (node (lf 132504104607917) (lf 15906480331) (lf 128108608659625) (lf 3482023))) (node (node (node (lf 12013707411) (lf 16643981329) (lf 12013707411) (lf 12013707411)) (lf 136901614280873) (lf 66526426865737) (lf 9445818464106941382832)) (node (node (lf 102815008792731) (lf 1523796) (lf 102815008792731) (lf 102815008792731)) (lf 9371810785588751548590) (lf 53332690001999) (lf 141304358756543)) (node (node (lf 819750800968704134) (lf 131956831289446) (lf 819750800968704134) (lf 819750800968704134)) (lf 8486466154191170060422) (lf 125909316706469) (lf 3506497)) (node (lf 101716973740197) (lf 16040730831) (lf 9150666052579047833768) (lf 3539325)))) (node (node (node (node (lf 1220741) (lf 14630821978) (lf 1220741) (lf 1220741)) (lf 105015777091751) (lf 132506252353737) (lf 1957999)) (node (node (lf 30238650343447) (lf 139648178307096) (lf 30238650343447) (lf 30238650343447)) (lf 1548349) (lf 1558297154291458122) (lf 2039929)) (node (node (lf 12684861589) (lf 139650862661696) (lf 12684861589) (lf 12684861589)) (lf 141300197728417) (lf 140202699579551) (lf 141304224555201)) (node (lf 6789194545579406164104) (lf 119311039013061) (lf 131407143526599) (lf 3539287))) (node (node (node (lf 1417361) (lf 13422878792) (lf 1417361) (lf 1417361)) (lf 35737953558553) (lf 1540279456911376406) (lf 1144046262788341966)) (node (node (lf 7896026205551489900678) (lf 100067638165556) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139101174472877) (lf 9224371956382669815962) (lf 17114816699)) (node (node (lf 1318945) (lf 16107044948) (lf 1318945) (lf 1318945)) (lf 8338874188302428700867) (lf 141302345490649) (lf 3244301)) (node (lf 16040452263) (lf 120410282221763) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 1695919) (lf 1523857) (lf 1695919) (lf 1695919)) (lf 101717107974297) (lf 48934106603593) (lf 141303419363565)) (node (node (lf 101715094446217) (lf 109963377180726) (lf 101715094446217) (lf 101715094446217)) (lf 106115691372703) (lf 139103322218701) (lf 1153060609606779068)) (node (node (lf 99517413531813) (lf 139652607492186) (lf 99517413531813) (lf 99517413531813)) (lf 113812943986883) (lf 9445746396616225063072) (lf 3424553)) (node (lf 8855301943827497320592) (lf 14832738501) (lf 136904835915945) (lf 3252619))) (node (node (node (lf 14161207443) (lf 17046839422) (lf 14161207443) (lf 14161207443)) (lf 136902151184537) (lf 53332287234073) (lf 2056371)) (node (node (lf 102815008776339) (lf 15302344804) (lf 102815008776339) (lf 102815008776339)) (lf 9371806279240076607646) (lf 69825364418639) (lf 1153061709118423230)) (node (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (lf 48933166964805) (lf 130307497435301) (lf 3260741)) (node (lf 103916265447573) (lf 14966972615) (lf 8389533805) (lf 3441023)))) (node (node (node (node (lf 1237127) (lf 16107217008) (lf 1237127) (lf 1237127)) (lf 100617327796375) (lf 8855446076609772716176) (lf 62129856897103)) (node (node (lf 100615582834835) (lf 105564391079976) (lf 100615582834835) (lf 100615582834835)) (lf 106115557187765) (lf 138003676373211) (lf 141303956054201)) (node (node (lf 4228128799) (lf 123158724870216) (lf 4228128799) (lf 4228128799)) (lf 9445602264933595480224) (lf 9371950412022486253726) (lf 9482770506746634698944)) (node (lf 8560118009301034107016) (lf 119311039013001) (lf 1044962122311188646) (lf 3342685))) (node (node (node (lf 1679517) (lf 15033491552) (lf 1679517) (lf 1679517)) (lf 66524279136281) (lf 122610110881991) (lf 9372026984762097385646)) (node (node (lf 13745439023113) (lf 12080283700) (lf 13745439023113) (lf 13745439023113)) (lf 7084401006900703232156) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 53330676293661) (lf 119861129461846) (lf 53330676293661) (lf 53330676293661)) (lf 125907571876035) (lf 123709890961617) (lf 3211535)) (node (lf 62126769446953) (lf 119860459299010) (lf 62129454227497) (lf 3359083))) (node (node (node (lf 270353) (lf 1187924) (lf 270353) (lf 270353)) (lf 136902151184567) (lf 66526963769431) (lf 141303419347177)) (node (node (lf 6789122479188201341064) (lf 125356540198966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911309487) (lf 1135030266232520860) (lf 69826438225983)) (node (node (lf 810742502202318980) (lf 136354475212896) (lf 810742502202318980) (lf 810742502202318980)) (lf 127007486189767) (lf 126459139875010) (lf 3359031)) (node (lf 12550840499) (lf 1695823) (lf 132506789388457) (lf 3449251))) (node (node (node (lf 1220629) (lf 12483493912) (lf 1220629) (lf 1220629)) (lf 9150449853405433495704) (lf 136904298930391) (lf 137454121795762)) (node (node (lf 837756402579759250) (lf 16912957564) (lf 837756402579759250) (lf 837756402579759250)) (lf 11806208975238779568160) (lf 123710025195679) (lf 141304359002353)) (node (node (lf 10920940896786848227336) (lf 139654620758136) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 99135754527527676485877828) (lf 1062975421309026468) (lf 3457353)) (node (lf 846777897163571348) (lf 1712209) (lf 139104396091621) (lf 1106053)))) (node (node (node (node (lf 1188972293469110281) (lf 1105937) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 855785096552431766) (lf 14698569923) (lf 69826438291535)) (node (node (lf 118209782161559) (lf 119858042454056) (lf 118209782161559) (lf 118209782161559)) (lf 103916399665325) (lf 121510733373595) (lf 140754200232120)) (node (node (lf 14966595743) (lf 136352864600136) (lf 14966595743) (lf 14966595743)) (lf 13624713411) (lf 12986944728738600517664) (lf 3449251)) (node (lf 12684992677) (lf 8560262138234951729288) (lf 62129454243941) (lf 3473761))) (node (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (lf 31339638497305) (lf 122609976533143) (lf 62129454063665)) (node (node (lf 84628054252200188107194376) (lf 125356405981236) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738356211743) (lf 68725987057749) (lf 139105067180253)) (node (node (lf 123705863954585) (lf 131955757547606) (lf 123705863954585) (lf 123705863954585)) (lf 1026930679425286276) (lf 141302345474209) (lf 3473689)) (node (lf 132503030849705) (lf 7315628109) (lf 66527500509225) (lf 3375473))) (node (node (node (lf 1450129) (lf 15033573472) (lf 1450129) (lf 1450129)) (lf 106115288703145) (lf 66526426882073) (lf 9445818464107210014928)) (node (node (lf 7969822190145161560200) (lf 138550679928886) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200551866527) (lf 53332690034775) (lf 1720444884026638398)) (node (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 127008023044291) (lf 128108474425541) (lf 3522871)) (node (lf 12550824083) (lf 100949364644900102929465414) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (lf 103916399648923) (lf 136904298930377) (lf 991285)) (node (node (lf 6241394717) (lf 117660629778496) (lf 6241394717) (lf 6241394717)) (lf 106115691421881) (lf 140202833862863) (lf 141304358969569)) (node (lf 128104447402149) (lf 114912455614661) (lf 196819964199015) (lf 3375445)) (node (lf 1499191) (lf 62127843418185) (lf 139104396091565) (lf 11275378728))))))
set_option maxRecDepth 524288 in
private def p1095566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb041034b299652214c00e8b27165716742e98a6f10c92ca62ec8b278d0e2182592c85710b213742588043007e00c4016885f0a2a136c22686f51642212c51d826904c6213442288511647024409c842d0f0a1c9c3cc851e96431a2c42b4b1f8272147a58dc043007e00c4016866d092a136428b84d50df2149c58d86cd0cea215c01687fb0cfa1a2c34388691096218434d8a7d0ad607ec0348084963b01dc03e81f710952c6e24a8031005a136442b8ad916212c6601f802d00e603e258bc09108592c5633e8868962700b43fd806901112c46345884a961f06dc3214b0d89be146a585c6130db12c2621080f6960f09fc07b4b0584b60872581c2670d392c06018802d09a92bfe3548afd898e1b3a57dc3b3095d2be6355884e95ef1a9c37b86cc95eb1a9c37b86ca95e71a9c3654af18d0e215a3b4c7f505ee1c96392876895df0d2c576c61b0af92bae27486d895d31abc3764ae788061902572c4030c952b0e561831695c709243484ae183b2002a56fc5c90e0a1a7256ec75715b71fac39d4ad98546213a56bc1d7109d2b5637a86ca95a70b6c4274ad18d52129203cc13300f202e2396c72d00792b3e048820493371fac4cd4acd8c3629fa565c131057e0bea564c267032d2b1e3d880910e421d6c1024ac58c3615fa561c29d109d2afe26e84e3157d2b061658316957f129442d4abd869610aa55dc31f07860d02529c40d14a52ae603680a894030ac45004ab7879a0f242b84ab395662ad626786010d952ace50e86cb0d9a13445004ab18dd61bbc16a89c6950b0d845424aaf879e0cf2556c41b06be2aac2c984490c4a188c053805095570d7c2c985970c4a059a554c3cf068116e62dc8aa9113216dc48c4aa98b7a16d44514aa78c4a199a552c05d00c2216442f84770a992a8e00b801b089220ca2dcc5b912bd2a7654c86010c062a72550c5510ae92a7e54c85ff0bfa2a764d2803b15370ac43674a998d961b3415789a4952f08fc00e80be8b7324742dc88a6952b2a5448d85b911492a562d185a511312a4e35386a912ee138c4a54a91883212bc252844900d6133407b49a5899a2692547c3ed07c2199a546c2ad03ed2a2e1ab85929513172c2ca4a35821a0f4c51a4a878356197a3bbc7c70eed2a1631185929507137c28f4a81833e00ea53fc2c10db529f6134869e94f709a434e4a7989d229de16086dc94eb13a45268a7393be10aa3c4c7d70f1126fe4df817494e31fac3c24a6f836e05e2536c1530bae15ca534c2b5056629a2535c34b0af9282612f8a0894d317f401d4a6783ae0a5c0fa463d8dc20bec31e852294cb100c2914a638f561fac3b94a6181ea12ba51bc419146d297e18e836494bb187c36c4a5b84a21a8252cc0f50519295e2fc803a94ab0ab436747558e4a1d523a7c7d70e9d294e2fc866894a317f451a4a0b85a2282a527c6150af928861628a209453076c16d8a28949b13a436e4a4b8a1a292631586ea948f0d642c94a458db2290e4fa8798940b1bb450286ee948306b40284a3f8e3e1e7251ec5c90d3528ee128869e9473098c34f4a3789e2110a3d4c7e10f5128d62ff803a8e831e8c3a04a338bbe1a6a518c61b0b0928be38f87d48e8b1f743a24a2d8faa1f5c3b24a2b8bc627e2514c6af050d289e0ed829d050d28964fb86dc94470a8c1434a2183b6086a50fc1d504a2086a3a8c7210ea12876301803a9437173c50cc26d0d391f7e3f087de942f11dc50ac7150d3526f64de87e8871311dc37f84fb0a9a110c223841b07c61a6c1c483649427098c34e4a1188f21a6a507c6a90951283627186dc94170754125821a9413072418d4a0784da07240ca4a058a1e18a40284a038bee19a2500c2af007527fe0ea824d043927f6384869e93f71c1c34f47818fc21e024fcc2670d4127de3e889f58fd61fa24f9c67303e927c6282844893df1f6434849ed83ba002a4f5c2570d3927a6125821c93cf1bec36549e58b861a6a4f1c7230ef1278621586e313bf1e243eb87ee93bb098c389869c93b70d642cb47718f9e1dc24ecc2ad0635275e0ea8251043927561ac85cd08f2165c338844493a71fac3d549d1879e00ea4e7c6ff09021a7a4ddc3c5137527362ba857307a217ec01d49cb8aea15cc1e8833c938f0fc44e349c98c5a0fc402847b78fd61eda4e3c1b100a1271637e86ea938718444a949c182e626fe3d589bd8fd61d2a4ddc3c70d9526e616f82dd00a126de31386f70dd526d6100857f0eb626ce3e387b093630b7c28786f2935f03d425449ad868a0fd24d5c091040526a62bb85710bb6055a4d3c421083e002a4d2c4cb0075268e0ef800a8e6f1bd4377472d8e6e1c76015871d0e592686308857e933f1fac3ab499d8fa21c9c3d5857e93371eac2be499983ae0a5c143499786b211021a7c34f132b0ec419749938e6e00f24c8c7eb0fa1263e1a28580931b106c20e800a9307058c2cb4981930626024c3c23d1199260e4c1898702a623344c5c2451125262649685a7125d261e4c182350462054c44b4985930a24e42368912930b115c22d89169307088c0fa89818b66233411e88ae8b6708ac11888b28b4316844b089690b3e25ba2d0c5a112ba169c4af45a18b4216cc4b3497f92fe26044928457125126062318451127125fe4988941089a255a4bec67b0cfa24aa4bdc00f00ca040c07b803f0075) (ReplayFast.packedGroup 6 0x17402d803f005e00b43fd8821006221345f9885105821de438288650ebe1a842ce897b0cee16245f1861316de218a4bdc06d1572037c04481d712f6002c561c325095d1d7e432886f109a023411182030ebe1dac3fa8be28ef3213437184d910b2106459a886917d6215c2218441068a2fcc42882c1011a131c42f869f0d36088c2ce8b0115862d3c2e1886510a62184201846106660ddc1018b370ef12c062ce8223109a0d14046886304061d6c3e387b10b062ee45804bf38d5200fc410804300621c245f94bcb84221aa45e54bf38d3e2f2e1378bca97e31c0434f4be997d219da5f7c2730d412fb6341885697d72c9442b4be986522bea3bac7d70ee92f9e30d86da97cb1d6410147578fd61d5c1014bdf8ed61d7a561c4d90d52106437187fb1042010c018835f17be16242c78ac297c7184c36d4be182a6063a5efc67713462bec5eec03f005a2f6e03880f697b31fec410800a93db1fec41089ec97af00fc01681db03ba03da5eac55117a12f4e004835f015211225e8c1d50ced2f3e00e8846979b02341024bcb81522f26004806b15f5136626c8bc795e221825e2c6f70c422ed25e1c9b30f152f061b2800906522efe0f08676977b186c36c4bbb85460b925dcc60f1406186c4314b1188aa2c425dbc4e316152ece5a086d8954b28bc34844d9954a00b401884d8976300740ba4ba982ea00744224ba780d60a0a580c61510c92a965cd8b01154a216c371806100ba2e744328ba70b3a17642e185db10a6218c42386111752217c2018bb117662ed635386ea9767170c431886f09c61b643f787d70f5e2d125d8c6f50e1221bc42884e30db206dc5d7c7f1175b19245d5c7c70f892ea6383854c974f2a9401680310d361c1c26a4ba58696100c1bb4b01954a2c0459a88690082010c31a86330dea27925d1c041008615443194ba196e610aa5cfc1d90ced2e762fb806100be1c145bfc5d30cd12c062fb806100be00b40188b010b8219a438584d4960317dc55286e300c2017c02e80410086218c31c86f70a9a19a442f85d310d22dfc2fb806100be1bdc33485d310d21754429846d0bae211c2ce8af70c1e0ab4428824515a726743484aa58dc62c0428c853915a62a945cdcb3510d12c662a881530b8e15d2569c857164e2cd44348031005a2c0426c847f10a6120442288570a72112c42d86e3008200fc021868b109627644288b9b10de1a9c37586ef15a62c641724b9b89da2e5442682510d3a174c2e1886510c62e6630a834b172f29cc36c4b95812208bc58b82c1170b2e143c649d980be017413189d89633075c15186cd0bee18cc2a8867716320a2a5c9c5c10ae126463f489910d212e461a58b8f88561e2c3e387b10af92e362df86909717290c28f4b89937a080a5c3c79d0a491f5609c851f0faa1a425c2c7a30eba080a5c1c2a305151e863d187a09703002407a8afa96ff19fc4254b7d90421fec4d34b7b83b60b6c357828496f317bc32147278e4e1d5c1024b778e02017c02e82d104ae0c625bac1d705192dce538879896e3076c1464b6f9682160a5b6c64116d71fa45b4c7eb0f7d2d9e0eb828696cb017402d809f16c7097406e4b618c2215f25afc40308da146a5aec1db05091c8e39187a096b718443244b598eae1eac100857f16af0af430786ec9653075c14247858d12212a390cb330ced1c7e3d887210eb60802371c031005a1e1437184fb0a0a1352371cb2910ae1b8c38f886496ab11f44224b5188fa29f2561c06100be199c36186629407018402f87050b92199a38fc06100be19f443487050d0e21842e98a028dc71b8c3c2885f10de2ca442b84dd09622b0c4268b5110a62c5443784dd08f22d3c43186150db21fbc38f87af168a018402d83a10d420d1412d8b538afa16ac4234b51967a2d263cc87270fd22c2a561c86f10ae137458a8b4910c6017c02e8b4f10a62cf43cc87270fd229dc36e8851057a1c245614b4f80c2016c5a6c3590b9a11e41d04b498c2a1b643f487ef0e4e1c7c3cc87af167a214c5a4867d10d22d145a5c4790d412d2630a86d90fd21c9c3cc868b10962c541348263108a21445a3c465163d2d162ce857e967b1184588c4030a351b8e437885709ba149c2948b3510d21a7c34d8b3d10c61b8c5884b2b858229dc10089bd8fde1d663eb87588dc7088c51d8a7d1472099c426884510a2211c160868710c217642e9885310ca007430a8b2b137a1b8a5a1c57f16831fbc59fc7d70f5d2cf634d85c3164d2cd633e8856965f00b43fd809f014a0212594c785006200b426d84f109b11e1642b8043007e2ca4018802d0f0a136c27a84d88f0b2b5c3c2472395ca1c8c3e44b1b805e1fec0ab4ad790ae1a2c56b884a947f076c42747858f0a215c42c885f089a28fc5978b1b09ba20843fd86770cfa1a2c34388691096218437a855300162cd4111826904a221144268091162e2cee1028b398f1a2cde3d1875c966b1a742ec8561090e01fc0fc4b338012155a598c8210ff61554005478590ae149c3c24b2f808600fc018802d092e13643538516947f215c3c2c78516291f5651f87d48f0b010c01f8031005a1e1429485150dea136a3c2c7850d3d2ca628a8517098e2c96341886a8f0b216442b84dd164a14a45888223147609a41338263109a211442388510122114c21687850e4e1d2c594869a965b)) (q (ReplayFast.packedGroup 6 0x1e160fc81f5021e021238fc2cf0136086a326c6ad0d6223e21b7c9cb002615d2180c3cd082100ce019836f002e00640228047104e275c180864d0e3e2bda326c2ad17750c061b78033104e1bf435386ed0602193457b82a310550c0635386fd0dda0dbc019882705620e243c28a690dde13ec18080470d3a098c3fb871f906217dc5d043898bc22c0a1b7ca690f0a1a9c37e8a0514d21bf415887850d4e0e2431481a90dd613ec5f485e1071206a431486fd0d4e1e1437584fb14d20ac45f489b917ae2fd45fb86fd0d4e1e141588a6913720e2431481a905c21bac27d8be917ea2a8c37e86a70f0a0ac453489b9071218a40d486eb09f62fa45fa889507120b4c37e836f044608b4119869f08fa21e21b7c389035218a437e86a70f0a1bac27d8a6905622fa45dc86650b3a137415e803304022d643ad87eb0f8e1e9c3cc87b10b021a1c51f880b0bd62944089859d05621b3c25889111252156c1b7836d0a350e263c28a6913722f5c37e82b10d4e014428782d505c604740938bb507120c0438f841b06ca111c23e8a95131a2fd62e988ee931b1bf4019898d0f0a1a741398bf50fed26362f0869d04ce20044c64a9594d21e144dc88158d0e239a3fbcaf70cd20acc0e5471f8dfa143c5da860f024e1a9c17182d50f0a29a44dc82bd17ae0ac440a8443089211f41a28a5f06ca0ca433b8a9515ee07a40f28bf30d3a16742f087f7120a221445182430e3d1fde5fb87f717f21a1c47e88d1048606125fcc87510f208b40c24a958c1e17dc326869d0446099c38f8a95154606145fbc68712592a8e34388d08fef1a1c44d471f91ae257448c88a30b62061638f857c80672f5c53486fd05621e14353842903c600cc28284190dde2ed455189b90c5201441718127102900ce0f186fd05621a9c3448bf7000e1fdc41c85d30bee1a7434d86cb15ee11dc0898aaf00660a9426a8bf30796055c0c2866897ef29a43c286a70dfa28143448a690dfa0ac43c289b900662bdc5fac5f711dd2f5e53487850d4e1bf43108bc5147a1724376850f086e1664520c01914812f2e31482dd0dd929a6353850d136d0ac623c8a3280670ac431486270f0a1a9c37e842914d200cc282841909961bbc55180510246049c2578779089100ce53486c902261bf435387850562189c314862117ae00e4019819f17ea001c5e58839155e2fca5fac0510a1e1bbc08e8127071213525ebca6902260ac4314862703c61e1415b8bd70a1e0144345883097e7174c2bc4bd78dfa1a9c3c286270c521bbc17f82d50d3a01442e9883117431a1c41c4a698f0a1ad43478af50bee29a2180c65106010ac63c286a70dfa1bac37684fb0a1a143c1588bd70d3a1a6c23e84791742096c17281a917d3198433385fd08212e860f18ba104e52f5e2e98bc0974307fc1708ba097971a1c4184bc18d161a244954bb98cb20c0620883cb0d950ac635382d3055e0ac418080510fee294401d86cb079619923c2c84f0dfa1a9c214875f0d9e2e7443082a30f092e8641588cb00a20b8c28786ee907720fc028481597821122195c4a909560cac1d947dd9076205400547358fba1cd259bc31f076529a659b89630d4e2bd43678a690d12204c52882a711dd29a635386cf15ea29a43438a3e94d3204c53488be92c7258c3438932966f1bdc37e8974947f1a9c57a86cf116e202c53449ed8c2a15fa4bdc7dd0e6a00f2410c2db04411fa642b8b270fd22c043af84d917d6215c263885f089a25ec431842900c2016c4108043096228fc429834b166e21bc4f684e917412cde5808beb12f61b8c0208043166318cc58e47e989621b8c3af897b17d61364263885f10ae2c04432844d10c6010402186330c222c7443784e90db21fa43f5879913da147c4298483108a04e4428868b0e1227644254b1d8dea2ed2580cbeb10ae2e745934ae18dfa1a6a56dc7b30af92b5e2d48ac386962d8251fc5d907460e8419b83688ff71fec4108ae08f071f5c3c149ed90ca21bc2748b3c934f076c33b497b8062010c37184d912f619c43358b311702213a4bdcbeb09b21fec41086a915ae269c33b475f904200fc37184d910b22fac3548b3510d210644f6867712f611243af847d147e2ae24f6c8590dc613644bd8beb10ae27b42a98b2693db10643548449008600c45e48bd892f7216459a88690ebe11e442b8821008625ec19483650aa22c9a4bdcbeb09b21aa442c84190dc619dc4bd84af17ba075c4d1cb21109525ee02180310ef30c941d9475f966a21a45f584d90d52216420c86e3008200fc3fd8821008600c422184410ebe1bd4377869f1796084417287790cee0a0456189a28ef301045f58b3510d21d7c37a84d90d52216437184190086208437584410d36163419483650bbe18ca3afc4d910b210643718b3510d211041a28443011a2fac42b84c710be1aa4437875f16ca0294422846512f619dc598877910c61a7c34d8a3b0c36088c12b859d109615f4428807d0f5604e456d80b88ef321643718b3510d2136420c84430ebe02945f586a9088225ec33b84c710be215c5b2884508ca2cbc437808d0d8e1c14384886510a204e43bc82bd042207dc58e884b04762f8c05c87ef0e7b1f5c39e497b97ae2b0c4f64779807e00b402180310ce62fa414280f68ebf21bc37184d910b22cd44348beb083211041a284430d52) (ReplayFast.packedGroup 6 0x2a4c4ab4c658a1a143c0034c6387ca0fbc1d04c6198120ca42224c5f88020fec3964c5d824a03e262dc11f028d172e2e5859298b30fbc1f5832e9813006c00b844497a7222444387a710f52e0609480ae956704e42904aad87de0da2555c6110bd12a7e09280f6949f238c53b88ca944f100c00e837a8c6f0fcc31b8a2380961452421c049008a1452420c129015520fe41f884108da11cc4414841922e11c443d483f92ae222c237891e907b04a405848398aaa164a41bc15903f900a602d8028906b20cc449822f10e120ce121822d10e920c6440809111a520be052821a905b00dc07b482b803600642cd482990e60974457482783f207dc0cf8158904b173435048238bb21a8240fc13904860bf240ec70d1811206e2aa8aac90331c3c55948178aaa2aaa409c41b17a520463588b80901f1aa454f480d8b3e293a005c81700152026406882c900f202c4154803900e20a23ffc803104d1ff640d88248ff3204441147e19032207a3e7c81d0fc11f3640487ce8f7b20043e647a38ffa1ef23cac8130f451e463ff87948f1b20143c84763901e1e3202ac6ab144501461628a26802b1fe43b1400d801a0052014c00d005100960068024804f0034013401f80aa007a010c0550041001e0038050800b0014028400b907a002a416c833001520ae418800a905320b400548279052002a412c8410015208e41b800a903f20fc00547e19086002a3e7c82f00151f36413800a8f7b208c00547a39072002a3cac82500151e46415800a8f1b20d40054763903e002a023c04700150116022800a8037006c00540198032002a00ac01500150126024800a802f005c005402b8ec600aa398c7bd0e611dbe3de876e8e571f3c395476b8fc21e423a1c76b0e850f7e3d183de8ef71e8c3ca47338f461e32346c7cd0d190f7e3bd83de80571ccc01547318e6200aa556c00715592a463548a909557001c5554a3580ba28d24c6c01b13191c860388720979310845e44bd3800e2f4a5c0c42117012ac600d8ab0953f1c3454f4079847601e260fc6ab0d9d1c7e1388c1e84ab095438f4a2383ae288a513c6ab144d272600d89c88277015c09d49b78d4e26da202c05908092d2e2ec8b4a98631c246184b6584c6299a54ac25f1529276638489d8860301841804aaf88fa2d9252fc01b14bd004e0098aae9553004c5544ab9802e2ae21b4c01b06d10d8e00d836286cf006c1b3436580360d9219fc013067d00a600a802893631abc4d8441780c2105a208c061082110560308414882701842094087801e021a042c00f010902260078088839b017c0e641cb80be072a0e8c05f03a1074e02f81d2828b01740a2414b80ba052a012c0150049053602e814c804f0054013414780ba051a4e3c01b138d02a600b80a88157005c05540af802e02ba056c0170159059e00c81668163005c058433d80260cf2045c00f0115073e02f81ce829301740a4416b803205aa0b6c01902d905a600c81688683004c1a0434380260d0a0aec01102b90566008815882b700440ad41578022055a601c05d180530ae0078c2a966f0f0c59b4abb80262aea62bc5db0d41315622f8b16989b076c3eb4c4b827208ec17b4c378226136c15dc039057530463f78b0a95fb0a7457e4bff989a24aa551cc3717fe2a8c6088a1a96b32dac36d4aa3986e2d640e48c1110ae202c551893318131aac14e8a350635300633083e70cd12d66496892f181224c46008b58981330441368bfb125630242cf82cb126a2fd630a82bd17ea312a618c6ab1861314e3098c51840226f436d4c4f8c261902626c67b1261312e3f786da986b112449247c7809a18d23ddc7c70f753046608893116b2304461a4c4984da2fea3dcc7e10f71311e19d8578946b1b3451a86ce988b13ec3774c438cf224ca620c33506f930266208c091869300612f8c00988330245ff4c3f89da10aa61ec675050d30ee25b892695471a043428aa296db2db457547c58f8a1f1c3cf4c25812208a41028b39086130261368c1117f624ac405885718121aac14e86cd0d9e0c4c18a819d07a6043401d4c118e1224cc612826d152a304261cc613125d30de1368c3584be30044984c338c3624d23b6c7cf0ed930c614e86cc985f120c3524c2d8bc61a72615c06502060222614cacf10f9309e33586730509309634288b698470d142c94c2196d6190a60fc02309060372397c72f0055307601e80209837024443e4c1989d22c2a60bc9df162d30563428932974f077c5d34c1389061a82608c92b0cf61a0449887091265303e2f78932981b0f1c3054c0b86a21112604c6811265301e28286f2980b106433b4c03823604040a34c018cfe22da5ffcb5912612ff62f0869c97f7176c34e4bf9978222da5fac6150f5d2fa63d5857e96d319043d5cb690f552f5e4978bbb8c2a2ecc4f64bb98bc62d2a351c5e30d452e862f186a096b319ec33f8aa3925622dc54ac15314cd295e19d85708e6b0a5c188403d807a1cd439446078bf6295a302c6050072181a390c0730e411f5e0b182188f5f1f5c3d7857e94d316dc5874a3f806e00d430442e9894a068c08289bb00750b9e174804b05cd2816048845d085d272e5b786da937302ec05c81391142007448b498d86c60f8c1f886628fef133c268803a8fd700dc01c82b68f6304ac17547a7880618442d485ef0c81))) (q (q (ReplayFast.packedGroup 6 0x7f404280cd147236da6d9c001055a36e4022804704c6092c3f08a351b6537060008db9055a01140238dc10636098c12587e1146a29546d9cdb30d9928d63538a349b830ab4183810d02121b3c6dfc66f03ed36e61568db9062536f64038dbb8d0e1e520e3c1c71b73098c6dbcd790fc128d635582ee906f04340a3481d820e03e20e3c00117b21c3415680450032005c023881d0392071c6b0800114a217dc0ac883703ea044433786ce903b000438682ad103a0c4c18d8db7146a2944337810903ed36de57b86cd0cde08741774be184be2f826d9cd0900022f646d98a1d1b6b19ec3ca4db38d7e1b24083828b0f1936c60fb81fb04ce05626d7c30900a936b6274851a95e71be45794dab828a152a1eec42f07ba10b26d4c33b0739094e129821e9b4f024405c4da588fe31c26d1c5e10d49368637b86ec9b3f04840554d9d89da2c2a6cdc4df085536661b284489b2f029c1104d9589da10b26c9c1390171364604682bd0435363e28f879d1b1b1d3c0ba4d8b8c362e3a6c4c4ed0db9361e35386f70ddd361626f842c9b071c0434e4d818e121a726bfc3ed0765194e37986530ddd35f65e1842e9aa306b40b44d178f5619225f2c34b1a01202e6a887bc900b1f64400c9b3134100463a48766801f1fbc0488be480070a8c0fd40019a2e2004402800f00060004008878d03f60a8c4054d7b88a62c5a6bcc67d100d35de3828a3c9aeb1fbc53c4d73869618540c24d71836e35be20186489adb0b741424d6b81e60a3239cc71d0e7135a615e82870f190afe0d882ec8127089415f80930405359e09780d89acb173c3504d638d3e1a6c2ed82729ac31b34355878c9abf02ec56e82049abb1c4c2ef86a49ab7059c2cd4d59811e080a3b0c4e30dba124c15e80e1050d1cc639887609aaf07e417f81fa9aab09bc4e74d538cda1baa6a8c6850ff934560258d149a9f1ef46a6c68b100d352e34388069a930a5c1424d4783560732558c6fb156103f617d80fd05e913be37c8bb4868f13bc1a34d4589ea1bba6a1c4df162135060ed878c9a7f0b041004d3d84f60ada69dc67d0fc134e633f87bc9a6f26cc5624d358256049414444ff89fe26da699c4771a631c5451c4d2f88ee27ea696c5931a57165c31281669a531d440b94d278326065c0d381ce9a4b06dc676857e9a4711f4690c2710d3d202e3fe86831015347e2a586930a8d34762298b949a372af45b98b3c9a332f7c1024c258696309268bc68b1015082e339820b0d32165a68ac04d0c65344e16587010ddd34462f9800a9a1f1a0c3fe48059016000c00088051a1b1a2c3de480583ae2012685c66f0cea052408d8d07095134260eb878c9a0f047c0a44d0585661b3c369866f034207d2681c28f03f534062178cff97861602179ca6306f5081e048834b0b620074502878b0f1e1d443a18bdf02ee02f4179820699fb177c1d14cfb85660ad401d49d18d9a1b2c15982b513a12a0636686cb0ae6044c5404cf9857a0a1a67bc40f074133d618e836899e7054c2b94cf190be00143fc4cef84a2086208cc71d023133b63d5864299d709845334ce98e02326a673c121015104661ee811913250fe638983f8972f1774011839e87ab15ac2b683d48c33001c00b43478c320d1c5cb4ce58e2a330a671c4d10d9d338638a847f194d28763008a1c99bf337c02e80610dc6153a66fc05d00c21532664c7ed16151db62a88cc88483090411c890a8e5f17243504335866a1db43974cdd848604e417d4c5f99ba0dda5b7c483104529762b985770bb20cf230fc61f06922dbc52e405980b2317a66eca710ee5336e2e186a099b3036c06e81090291335e2e68a46904b120c4124b63813e11f45b1499788f2265a665cccb094933562108cd383ba19da668c455199f100c58880ff0a450ffe1ff85f10c8133360928074999704942564cc98b8a291a25ec4bd1325331e20c8c94998b212c00280070f7930ee25f8c3a8e931e8428f43f98ba627aa09dc749132604ec1fc85229987095c34f4cc1883211f464a4cbf8d3e17642434cbd918618544604cbb80f602fa65cc6a90d9e1b3430189a4996f13a42164cb58c262552659c55118f20d7c1b74cb18906329a657c47d18e932b61b08ca095331aa454c4aaf909a21145578858995711e46384ca98c26257a653c5d90d352a6e35484cd1535326e1378c9a994b120c6384ca388f20e8a650c007000a00623cbc01d06f917d62a885c10ae5130e2fa84010c8100ae015879709850ba635486cf0d960ba42544c9f87d62cda64ec6cd033e055a64dc47d0d3d12f626084bd0e390ff625e83fc993324142e18906992f100c237851a989f100c6274c95813e110a1fec3fd0a35324e2ba85710342055a648cab70821323e0db82f4991b027c10d4c8b836e207a644c615148a2cf2643c11309a932166428929089e245a642c44d08aa2442641c9df0db1320639287f498ff170c2ec891a98fb09bc3524c7b962e236a63cc5510b86164a63bc5f70ae131d612e869e98e704bc18c4c718b9a1a6a02bc05900ae148a42dc85b000e00143b14c6f84ba1a72636c9bb065e0f441e786ca98d722ec26f88b898d3137c492423d98d2091411e889098d3225c12088b2845708ac11a8241115d08ae448822b1125319e6338c69128e13b449c4c6989c613a449b4c6792b6251426f894e9527) (ReplayFast.packedGroup 6 0x36361608dc69a3334643da4731803a363214ac2a30da100f63988294803f00f400f4e3989b2217c231885693e310644f84e37848a1a4256cc6f515b21b3a71ac6a70df629525ecc41d08362f62719c1d504a2209a544c621151138c6510884e9c2321341258e11109d0efe11f8aae87770efc1dd85249c5f138c36c4e2d83aa33ba715c6ab134d38a620c89a6996f113465b4e27845a16942bf8e258f6a2f7c69f4e2396fa19da5acc61316b229a2710c4e314ed387e19283648c7b0b043c787890e4a1e743f7863c9aeb1e246ba4e1789da2af226cc4d910ad384616287349c1f023450f4cdf884203d435884a897bb00741218a6e89b313645924bc785fe12a433b81d717b92be633a841d140702140fd44d989b21c1c5cd4983858226aa26cc4d91735145e2e3898289b32be4030805d09b2152c26e8cdf089611dc23f885910a6145c35386cf1406218c55e878b13662f1c1a58b9d10ca16a45b04a038d4e0bfc4d18a0310c2170c0f2869c9407280c01780310ab218226f1c68b198907960f681e50aea0dbc593c3210ced145e66f885708ee1204422847f00c2017426c854b09ba00fc021851715fe2c9c354886f10a6216417f804100862e7443286350c26378c703886318f216541b1869d083e0c7433b857503ca05f458d4de38b3a170c6f1886295f3136457c86ca9c0b1b1414244d9898e13625d1c1f900c61e125aac4b310b52c06194836495a71be436742ff85fe2e6a55fc61115a5212e07a828a8f93034c045456388b62e4217fc6710cd600fc02180310fd2212c57888610aa60ecc5ec82ff10a611e423f85631c1e14422b1c7c915e221842a8886305fe214c2ec806100b6154c021884b08f20da41ce85631c2e21943088ba30ace1fa442b847f10be120c422866b00be1a0c4358b1d0d961b4443786970e120a3c36c819710a21fd4423872519151f2642582ff10a611fc42f847910b200c40218af110c2154c1d987e90ce219ac020803f09ba137c70842ff95e221845808ba3157e21bc17f84dd163a2faa17fcabf10de2c044328e0510be100c57888610aa2218c30885a91746212c22587e90cd6387c43586f50d961bb436785eb0aba190434e87c30f920bfc59f87a110a22b0c291885902722d5270fc40308961e9c3e487a10a3612fc42b4abf96022194702885f15e221842a888630c2216a401880430aa60ecc3f48abf1c3b1b6470dc7ef1c2b2cfc5624e0595e221842a888631602219430885a90062010c2a983b31096112c3f486710cd6010401f847710b238541a58b8f0a5e1bfc2528e0510dd386653d84869c2f018402f80410086198c33486fd0c71385622587e900c2017423b854b10b213745c84e138d2e0652425c84b10ad382e53b8b5382722e2a425c84b164d2b9e19183409097382c3f4866b008600c42a983b30d061a2c435884b173a1c1c37a886510be21bc55f8b0b0fde1fc459f8bab15ce17ac56c86d095cf1544431861116a6214c2d48ae696a71544431861100c2016c2ec83a114560d145a94abf8ce219ac55f4e11894a216a707c84f1c1b03d42564e0b8fd219ac34d8bc70aba1b2c5f54ac180be01745604e098d123312703c5a91bc5280e3108a029c0b13b442d4e0383e215ca700c685198937fe06f80dd00c602c2608c42d0f123042568cad110b533d61d08cf507451cd602f805d0e6937f62f08dfb84b61a72594c2a3165137e656288f89bef08746a8821a9beb04440098009010937c60fc81f5021e37c26f9c1d703ea0a7e14f82a1007537c60d1803a9bdf077c3ff4ded84ce09a40124deb81da04526f4c487004a0e726f3c2631bcb1a2c457477b8ef61fca3e3c1b10f8e0bba6f1c45d17213786210841f0ffd377e1e981130075377608080f89bb7375c35584d10fee29446ecc2a50d99375e35586cf0d960a9c52843a78be20e9c2f44dd58df61a9c6e9c62d05a61bb26e8c84d000a001c3ff4dcf8aa61ffa6e6c70d039219a26e5c59306a6006a420c06f108137264228007000a1e8a6e3c2250401371609b84c10a3d370e33a8219043a049c0554db9916a230c6dc88b893a300bc01682d105b60ada000c00113a133ee0008cfa8c33000430c4a1d80022872540c00115010ba600082e89973000465c4a9980022a62656c001195932860008ca0808f000402348438002210a022c0010089005e000801680930004024401980020062604c0011811006e000801a905700044154c6180023182303c0010c0d1fde00087f68f0b00043c24a518002294254ec00115392066000881894030004500480f8002203a4d2c0011349273600089cc935300044d4403b800200ea371c66f0cea12b437184ae9b83044c08382889b7316a46d9c6111721358627686d89a770f1c1d94d398336073a682cd390fc128d608280f693d31c2c36541c7838e1c246db41c78002071c156804713d228d412f81cd033a358251ac00113d2071c156804717b228d4682866f0d9a06741e981cd00761824088815303f93416000804703ea06640e68187100e1a7469d4a35800227a40e382ad008e1b3c682866f039a07d40c38a1902a636d43f049e980020ab40228019002e011c6dc8db30d9e19bc4f48a349b67000400c80171b6637040ea821c9b8300041568db306362f646e08db9038e01140238a350d9a28741e986090342)) (q (ReplayFast.packedGroup 6 0x1f045b7863d10891f0642c8269108a215c31ecb2509b32bc443088570fd221343b984d910be2e74432863d10de1a9c56c463d812204e4274863d196d0bfe5788861005a214c2ec837d109a136442f82ff00c2016c020803f008611e434d83a3066e1fec5f581e50dea216c710886e8ee700b44298af110c2136442f8e3910d2215c226846510b221141348b4a86fb00b44298af110c20df42258e3910d2094441146e38da61a9c38c437d82762e6a0f2c6a9180904ee0ea8af110c200b442984d910be1fa42ec8ac904a2215c34e884716962dbc42c8845027204ec3ce87a50f121c94341886b173a1bd4432886f036e32dc6c88cdc8277136442f82ff008200fc021805d0a3e12fc259886b10b61aa4711405d89b2217c274813b10dd014e271851e805b00b45f5403182ce165a016caf110c200b45ce8b9a805f0d2c1bb899b0ee500b60f2886f09b2217c432840310ae11840168beb09b2217c020803f00861aa442d861306f900b6029803106d60cf418f83210012136442f885708c20794437802f00ba219420182ff008200fc021861306fa216c5f6886b0f8219dc01f802d160e1b8a3e0c4d90da21b343f4871886fb138c2598a450a3507960178bed10d62e6c35387e915a900be5cd802f0062182c2f584d910be2194201805306d62bc4430804100861fa40f286f506f907963f4802f0062182c578886100a615a43e086a70d3a1b3c029804315e221842b4836b05fe010401f885703ca378a3e0c7e9005e00c430585eb09b2217c432840300a60dac57888610082010c1bec635067a0c8418e837c80bb014c1b5803100ba0cf239ac7090d9519165218dac80bb0174029831d06421cd45cd87e915e2218426c885f008200bc02180310bd6089c432860b0c6a100c1becc7910c616a4322405d973601743848bea80bb136442f8b9b0ebe21942018af110c2014c42b8461063a1cd41988041008618d463c886300ba16a41bb837d0696216464d8c49179e211202ec73510de136442f88650ee61dd44fa87c300ba1e9c435475f95e22184030805f16fd1cd65cd805305fe1cd400483210ebe38fc33b475f96ee1fa401780310ebe089c3058e35158207823afc7e913ce2faa39ac05306d600c419e43bd89c612dc28d405d89b2217c7228c1910b1014e5cd84d910be0bfc578886100a615c41138865080600bc018860b0bd615d402e875f10b2010402183bd10c618cc2d487350f822f6432247c18d4e1bd4367869d03da2c6a39ac8590ebe2bc443082ff005e00b45648bd90c8a1a9c37a86770d9e312469e86ec8c8b219430884d910be010401f804310de19043e087bf0f7227d42f48b0b074a13742718ad0877b215c020803f0086378c017803105fe2bc443080530ae2089c30588650bd6017442c84d910be2c644ec884710a216f40db8ae50f861d3c08b884502f311f413486a0822f0074121817880bb014c1b58af110c2136442f82ff005e00c4214805d10c615c42f5822710ca182c2018b9b13462c6442385bd022e1bd470c869a82e32c84662411790ca136442f886f0c262db202ec05315e2218426c885f05fe15c42f5822710ca100c2d4861116d22b0a029caf110c2136442f859d00ba216422a8b3510d21fa42e985db0b86219442388630696014c4378117027610ac3c589b3158504ee26c885f008200fc02184dd09be216c3568b7d178d045e59a88690b3a017442c8af110c2174c43285db108e170c431805310de0d2c26c885f08061fa422a82ff008200bc0218031022e15dc2f5860b0c66184456186f50d4e1ecc3da8b3f0dda1b3c4f18bdf0f860af44e8837b0c8a21340b88200822f2bc443085db1635014e1a584d910be100c22a805309d218544cd87990f7e1dcc66785230c9219041bd8377036e0ef400e871d0b0604ec4d981170fe21b82398c4551579017602e886515e221842e98b9a897b075404f824f04390efe00e81750ea227ba113caf110c217dc5f5405d8b3a2bc44308b3510d2176c2e1805d0eca1e743e187ef044e218c26c885f08060efc2f586110c810efe578886105fe00bc4d4422790ae218c4238041044e213439881d504a205a46fb8219165e0af40fb828f077e323c428422789b2217c42b84610806089c42284bd0c2f21444ec8bea897b08cc26c885f00a606dc09c86491596149430b84bc844f089c42881b716b5089e1348ce910de185436d82bd0e6a213a02ecb3510d22bc443085c310c6176c423859d167e089c02e8731045a08cc428884519d227b4437473190ae211c2148aaf048621441dfc9d9164901762ce8b3510d22bc443085db0b8610a411387590e9e211c02e8bb1155d0d960ea8ba31bed017657888610bb6211c2ce8ba900ba016c134847d179a0372113c7590e7a215c423842906d6017402d8041007e00b40218cc5044e0efc3988205108a023423e80d916260224222800906c90efe4238043008200fc662822709b2217c230884d155e01f454b801d027202ec428808d04ae38c2113c227077d3916214875f13ce21bc26c885f008200fc016804300622c2c27184dd10b61aa420c8a0f094a1b441d9829d001203da4f3c6a713cd2b0637d829d1581390e2e989dc989f16f46274e41864a129271fc6af109d2b2657888610bb6017c02d8ac89c7b09940fc4ac982a62b2271dc6af0ced) (q (ReplayFast.packedGroup 6 0x2ca273cc019044139de1718b289b431a9c3148da09ceb057c1104cb385c20b8c00345d18ba232ca738ce6b0a1e39c2659c62b196539ce1af801a9ce339ac28680049cdf11ac233887a9b2f0b8c6cb45178aa2145a736c1a90cc90efe23983be9977001400387ce826704cc65d4e6b814a10742244e69859e01040ea824b059a219410e4e678cce197c0ce81ca98cb143c053804b0b223194224841d008939963038662877f16fc1df4e6383aa09343eb4e6186be0d84002801a9cbf001c00288089cbb07541268e4a980f1ab46034a2d88e216ec5168cdc9cb7044404241cf832a064c0cc81ce9cb30d6c0244e5783aa09344294547806e042420985469cab1e14042803502b10efe12483be9ca706640e643e387c60d8a728c16505c20862632cc6508361122516ca2d0d21150e01480db01ae150c2424a4585b61abc3794521948a148235fc1a7039903e635f87091ca20c5c189810d04de0a241428c030236077c26380f89ca30f4c35f819d1b8200ea727c26d06260c540e1810d0075158e30d85629c9b020c0fb4e4b82c6087232dc65b0cae0692154c2ab055200ea724c41f08421f72723ca7b14fa120c2f24e4589c611645ca4e3f84ba096c0124ad38d4e2b4a71cc6a70df23112718c24d03aa364a6e1c0191b85388e35586769c3f186c70e4cdd836e3372708c6cf0d9617f62fe8ce89c0f166c2ca85c506c537ce31686ec9be30a2c09180f885370a6c14c803a9bdb171402f4de9854e0a9401d4ddf8d9e1b2c1538a1c9bb71bdc67d4cfd8e1633f26ebc22d1a7d368e4ab84b3129500b60168dde9b3f00b46f64d93805a37c26c8c02d1be534f60168de899fb00b46ed4cfb805a375a558c02d15610006016800099d300b467d4619805a186250ec02d14392a060168a8085d300b41744cb9805a32e254cc02d153132b60168cac800b00b40024007805a001a632c02d18c9181e01686068fef00b43fb481b805a206a528c02d14a12a760168a9c903300b440c4a01805a2802407c02d101d269601689a4939300b44e449cd805a2732012c02d0049009e0168026938f00b44e3403b805a00ea673c28b050a333e091881c99670d5c2cc4ca1929a36244bc4c8f805a1f04002800700361662630c4df1579317e123845f0d2130ee2a987e0980b00b467d86cd17db06840fd4beb805a001c3f0483b805a1424285883a97b300b40a98cf30aea0f446f8490992e60b044844bcf8c2a16a44e545498a9215341e58412979b10740544bcb8e220ac214fc02d053d2f1e08982b89787068c0d081fc976315543c84ba9805a17341ce8399090600925cec441089211ec0544b9b805a107c01d89a5075e12925bfc02d000e1e425bec02d19f617dc52b47e9805a08742cb87e90b292dde1f68419095e27c42528b6d820e21ba5adc6730b2e20e45a7c1af02cd2cd60ee89d704a2018c4134b2f85821b82594c02d000a001c3c64b25805a17dc52b8a8096431a0c45b4acb84da1a7c62b870915952c6e3d9873308aa13a455e4b158b62160222ec26d0e26368a218c34b08ba2b5c5e18430962719cc338812919992c362bc83a30046055a4edc5d113b52c1e052822095e3077c3de4add8c5a1bca437c12110dd1de625483c50ef12b662e0859495ab03b41454ad193ea0af45f34acb917e1a044634ac981ea0122560c6270dd51d2609c8748955f11e41134a8b88ee1102520c8c313db184c46449d98c36389a4e8c0911a0126ae01685df081e11fc6ae854504de09b40128cfd07420c7455449a3889a2c324cdc68911dd263e25784a5020e03da4c1c03509b521be03580f690d700b437787e90dd521a62d1859f1239219601680050c31218e4618611118116962be85a50b3e229a430cc3b125212ec4a3485f878a0eca1e0c3e10782105242ccabb095e129408383cf09b5215e097871e90a7057c10c485180fa08ec6c9484f8292052c084802301b5213638f80230292042406d4847889a167c1a583330806317c55e4845836218ca05cc225089a024403e813913562b7405c482f805a001c00287fc90570e7c1d083c906811fee0d481948fd3049c4e347d5835e1f060168ca0840f11741034773845e260a31ec5c30c79185e23886168c630774417462f805a040c01d44d78c5e013c31844d389a600dc26b4207845a081a2b1c5ad0ac51d7e3088e068c7b1db46594617848e1f521fec46107f913663388c6086fb1abc5e542ff8d562ca2113c3e91c3d05c60358ce6827700b400280070fb901860168005000e200a02fca8b008501760358d9e808700b40028007105501060168a40807f09745b7402d8086010401f802d02e1016e14e8c1e805b01740308869005a211c02d824510a1016e030886900ba04ec016c05d044600b44298af110c2017c02d81530bba065a09dc847046a3842030c6171592211c02e8773027608b4426405d9736185c5cd877305fe1fbc517863d167e1e2401688530fd204ec1be8227109a218c030847909062164422805d162d0186016885300c2016c4c783a0844f0df4431877302762134564884705fe1fbc3ac822686fb1dcc09d8af110c200b44298b4f10b21f045f68b6f10d6136442242278b562194113875f0dfa0df231ec02d10a62bc4430859d0bb21a44434437d9a7e21ba17fc857162a0df45788861005a214c42b82ff10b2) (ReplayFast.packedGroup 6 0x297e13c82cd1eae3c5c39a8ebb0b8617647b28a5f1ed63da477f4f6b859a140c795882e94bf170c2ed81690ba6135c12b85d90abe129c52f8eff0e2a330c2408f35043a19d43378f4094bf129c20c8a5f1e82396433784771bee21bc21d8037082e0fd27b4c4f316513d9e31a804288b7116c22889109e9f3d3c49a4f6587860c7c19e4e59888639647764f6391e218544794f6190de129a52fc86514be11227accee904960f0c79e8f01094d3d5e13c873505a6157c7ac8f569ebf25547aec9a112a53d6e15481fa9eb3107c210878c9eaf1ab478b8f411eab1424669c007000a315441742799e2e1cd42af827905ce0bac027854f166e3d1435486d1095a041466980f69ea7069401d4f5191d21fbc3c4842b11e20d2c4724f4f9246113c4a24db3924625cc4a28db312d9310e33e8c429e973d2c47b4f4d810201d27a5c6791e7325dc48f894112d22a7e5f3834b16822bb2513ca27124119962f7897284f31ab478b87350ada157c13c86e70a121ba428286cb166e010479c859b0cca176c2ec8e7b0cee12b40388f01153e00dc0828a5d196607840fe826911c623a446588e511e2225410388769e9324944688911125a21f4218892e9cf7107c21087fd18ab1a0c403466584f21cd42af86e91e2e142402085051e72166c27a882d166e1ab437386cb09ba3d2433b84ad00e23c0454f81050cca39ec0f046658abe25fc2b6859d17a20b940d480470cca0cdc0fe8eb50bce088c13286911e321f643e88bab14e23a8c4748c5510ed3d2620f8f47884236da7a2cf2b11ed09e635682791e8a107c210854f008a0b927a2c4a9094a048c59b8f43809e0b9213cc6ad0e6a15b42af82e31e8219d420f84210032003400b8f3f043a129c78080f7006e0414080833d14ba07ec1c985dd01b209e27a0c677095212940388f3f966e0c7c0244f3d83aa07e279dc503000e00146044e59814a396279cc3831e6d3c5e0268f169e6f0c741b14f3580d602aa799c8f50cfe22c2791c61b12d53c4e477867b11e9261e13281f6905b0e441e484108e6b2aec39a86b11d5a3a9c79186e7105a1c1c789482d8e6a2aec75686b1105a3ccc4c3829d0da1261e7538f230dce3c1438c84f3130d3cce39a8abb1d5a3a9c79186e70d621c2c789cf33083e3c4a799cabb067e0e4c79984190842210a799c6b1095a03d4798cc0910853c8e35886ca9ab7173c6ad4ee788c224e274ece9d0ff936d600b8df6930f001c0028db517d520b639a86b11576153c256827d0da23ab22d9c5b311ba089448545b38b66261a39acabb1e0a3c8c7738ead105a0bac39a8bfe9e4f0754546482d95763c14797882d1e4e129a797c509094a3cb620f842100913cae34188e6905b001c002882d06813ca618186d09e473b9c55d854f095a3ab40258f2317fe17343908a350da12ffe5ff86870cfa2582793c6e70d950c1e18483069e0301947804eb59d6a25d22a7c41f0842011a183c3070a9d258e78189629e4b23dc34288b09e470cfc1a1800910593c860d481b105520c0c1e486649e3f00dc01c82b89e3b0e0c18e833e9e3324844b5894312e2223421888de984b259c48e88db1112309449f4431812210c277bcef71e313c6e21b83629e3325d433f88c69e2f04ac0918b37094d3c564b2868112f13c4e368827d0959386e4ae8e1b17cd3c4646888fd125624bc496889b1e1f184c713422b84561a42769c6dd0db63b3c30a8ed29e1b1a2c4984f0b91ea3c2633e88e69e0f1c9466e4f058256048c253c4a70cda12aa781c68111dd3c0608180f69dff167477ec8e511f223a447888ed1df70d2c58d8aec9df3230445c88bd1192230c45a8b1b1de126164c2891f128211544ab4ef78d0a19e44624ef592f2387c4b54ef395ae1eac3d34ef1918222e456b88b49ddf036c06e810901113bb620c84409dd7387c4964ee98552092c0fa4ee78d523ab675689629dcb1ab428484aa95df24ec4ae8aef12313b8e18483050cc93b863e88edf93ea2f9c76986dc9dbb08f43484edb8cfa24d276cc04f009a07d40fd808519d6093c1764ecb92423b2c4b84ed784ce07d276ac979128613a44ac4eaf9d5e24ea769c95309d224f2768c9650d122322767c973127e13a44aa4ebf9d7e2512766c96d120e254c49e88a5110e30646408cdc9d9725e44a1895912d63b2658d8ad69d8f24fc762c97312ce3b046c54ec392e6387c4b34ec192ce0d2c48e4ebf924625cc4b6875f111d3af64ad8935089a251275dceb712ea3ae633e89329d6f19e475ac68312613ace4a084e912ad3ac636886cb053a1c62757c4e912a13ab6340868312553aae7558ead10fa11644944ead889a114c4414eab92722494232887e9d531a0c4924ea78d6212ac13e86d09d4b19f445b4ea3919e236c46c87a711a93a861c78e9f87920cf274ec6810f293a6e14f8ad49d33037c62b80289d2f077c14649af884226ba74ac15304be07f2671c7b90f5920663878ce310313a4e3388551088a110c1f78b0089f313f427c8cba9d230acc2ff86cc8007075c0014e4d80760aa4726445789be115c2154e8f8cee076400d4e8d80ee037a745c67303f13a0e2a88e829d131edc39d4e87883a028c2244e858aa218ac741c59b0b26171c0b34e81829e07f273fc6f10de61a9c38d4ded8aa237b273ec12516e1289e455888d12e2289c4ac4e7b85c2))))) (q (q (q (ReplayFast.packedGroup 6 0x35e659f8df8861715f447842eb800a03da115c22b079e0bac358830b1e52107c18f832307263e4c2b689a71e8235e401a8f99000e0bb461884db09e63e3a7cdc6130c36259a7cccf99053e0a947904d79934a35e401d4f9385d61ac4794841f07260c8c18f830b04560f3c1a185e3083e3d047c986b11d5a269c61882a505da3e640ad86769f2726947564f41883e1ac47c98f8e9e5308ac1e7830b1e52157c2b68a5c9e532aa4115415b83ae056a185c2eb0d6208ac1e78f41083e0c7c18e839317fe15b419b8ebb134a131c1528cb91f32001c794841706163e4c37283f49e533d0417586b1083e0e4c5ff856d04563aec4d282a51f320c8c4078af71e520bb27ccc1a9034935e60888d791e413e5e0ed828a9f2b12bc08384da9f270b7428480069f1f2894257439382560e4a7c6c5051dd935e60eb8d789e8308ac175859d1552004c2b685c50baa3d047c684c71d753e363588f8d1f1d3e4609388649f1f0af47528ced92ee25a4676896e9f1b0f3c0eb8f7b1b22136c00083090e313d061158aa9002617542ee856d0abe3d041754f879aae3c8213dc27b03493d0616e82cb03a21ac47c3849d1e8219d41e78f8b853e0a2a7c3c2dd059607443588d571e833c844d282a50349355e0eb8676805f100c0174aeb95d623a255cc1f503fa076404246e99e7624c2175c2eb0ada157c11583cf1aae04ac7a0831d066e1ba47858ab91f0e13cc2648529098e149c003803b035206947908a3b05520b9a7c3c5c31dfd2a763848a9c9573174c0958497092a137425882bd09e23d1455c847d11f21b743f987a11f0e2444494892f1f13325c43e4f8791e63e164768b3d11c93e0649a8f778d16232275aca43167939b6264803a905b04ac2818041000e06c42cd46e985d63d0419b831d0012355c095822b092e125426e856d0abe0f3c28284f50dce1ba4284867719660104003882d03c2166c736800109b6044408981fd1d6a09a47b6430b86161c626dbc1d91811355e175856d04560f3c7a08009083e0c7c19b8db7095e19bc35686a91eee3e042e185db1e420af47bd8d5705ce09441b28cc11f073e0c3418921128625ac4b88bcf12f13e0e488892f124a24d44968bcf86962f3a7becf7d12693e066db84af0d523aea7bfc1fb03ea093c0424f779e82107c18f822b001236dc25786a91eed355e6ab82a9010a09840fa4f7d97ce24b27bdc111022607ea177c04d05dd3de61268f3c9eef0bac2e98eb49de33bc44614f759242250c4b58ad712e13dce1548e949ee319e447b4f5783621baa7a0c2eb0ada157c7a0822a86170c2c0d24ea58cfe3a92774c1d51dd13d4e235845110fd3d061e78a5d1e153cee34588c49e3b1ab437d8a9c945b091c5164f17849e3cf275acf091d6939b60d88e6c85df013c1774ea783ba01221c9c04d02462cdc25742eb84560f3c55d8f1d15522b9c1a18009083e0e4c6db8ead0d52131c257812b1d4e2ffc55c8515009e0bac177870919852ae62228677042a2ae41738ed98e12326a753c6a9083e0024373850919661b34700cce9177d36de083812301ed35e614f81fa946f1a14461473588323cea13cc67b11dd08ae39a856d1e2e09e43588f5304561b2c36882a5054e09ec14e803b07860cec19c8e0d1d4e006400b84dd0dce0bb410e86951e812896140867684571cd42b682791ea63c5c2af859d0456174c2e185db0bb23d947068a25146e0bb45b28f209aa31f3c00587dd19db268452fcb4117cd28de6a886b103b619dc20f8f2d0ffa005c4eb8e00944b383435882cb1e5e0184003882f02762dfc00589a1036e18442f78cec84571cd42b682791ea61ac478b82bd0b3a297c7ab82c51ee235e426e83eb1e7e36dc20f8007067212b4279827d01da0a044bf8ed9007606940e18eb5146e28941154f7188323dac2818f6f800e00146db4f6b8d6226bc79f84a49eaf297c78b8f5705d93d4e358804f0352153c59b8e0d095a011c13e80ed06723d4a1f5c00507d638327abc55f03b61ac473dce7b0ced3d062af8e291eca38343f080490ac617047b34f2983b61ac420f86769c1b1ac42108e0c8ac71f3c40487cd0ac61f72714c6b11c5135e635889af1e7e129420f8db694bf3c5c16e8a5f1077142441d8007000a35e252fc2dd0d623c5c4d78f3f1e5e001c183cd7917d509e613c83070d523ca436543079eae09e439a856d0abe167452f83070b863d0426e82bd1ed53db67a48f198d063c627b5cf4b0dba1fbc59f8f690d062b144964f69958a25aa7a5c9790d0624d27a0cf1705de013c59b854f1e82129c3378f011aae3c865908ef792663b8e34588c696431a145904be18892110423e8170860f0c1c77b4a379ed625e2183c73504f23d5c52f8f691e2e0bbc0278b370a9e06b40d8856d146e3b8c5f0839307220cec79082a90a2a0c1c7b64be18a9e06a40d6856d0bce097c5f08f6d004e0aa419c804703b201fc6ab4f218ada0e4c1c18337181211140ec80631aad3b8e7ab8f1714be0bbc0278b370a9e06c413c87350ada0af42ce85d51e423db4771882d09e23d2a7b6c1f503fa19bc78084ac946f13742af82bd0b8217142e3859b063a3c6c1b1843f146e23dc7b586dd0fe22eac33c891f115225bc4ab85ef189d3dae33c89769ed33c5c177804f166e153c2b6855f1e82129c3378f011aae3bda6fccdf911e1) (ReplayFast.packedGroup 6 0x131c4d28a371016176c0148009099a126424b822b054a0a3402a81db186232e4044883d0d261a5406d833f1776309251bc02f0932125c1158efc8c6f3ab48069005005e125c24a84dd079e170c2ec8a370c6e288c19e8c7f1dfd3bf677e828d03be210a51bd0050bb2170c806802f092e125426e83cf0456167426484f309ee0cf4003880b1d9a1fbc59f8df90bb63fcc51b500da00a00bc1e7900b8ba6177c1a150098cfa24ba803c5090a1637cc0035005805e3aec1158f0b2007269424c849720030a941444ff583aa3dfa017c02f0012107c18f83231ffa3fd27ffc7111f5d3ff635486d1095a332c33b827f1469351e38083171a8e1bb27fdcbd11e4110c613484309feb3fd47a24eff9dfe258a7fcc5030a0e001a77fc5c3066e3bfa7fbc3f30c693fd6017841f0d623ab412a81d71e4131fe19189a706460c746ad8f4b1d9a1fbc3f987a11d5a167459f8f5f1c2a259c63f892d0c322cf251bc3230b3a0cdc2e18339134e135c405816b00763d3c7cd87ef0fe206cc59f8bab036a066c7ba828503ae2de451b4d4983ae35227f9c56d06723eb614d8fad00753fc62e98eac9fdf09fc0ad81a49fdb2ef47e84feb8212316a7f4c91108da24a2614cc2911a13f9e18b81c1000d3eee7dd86d89fcb24c44a08fe38696113c5c74fe1834e06927efc2991f593d3e36e8b0b121136ce46e82c112153416233891682ff05fc0d2480b9e9e36ca017c02f1dfa3dac682802f1dfa1ac464f8e0d10161b2c37a86930e0e3cc25d7cbaf0db12bbe49d891912ca2bbc58d89509cf72c6c535480b9dfa39ec4054fdb8dfa0df27a3c8c91c3e2302405cc9f1c1a202a766cf9b0db134160178efd1cf63dac64f8e0d1a093086585861318412e961f783f30b3500be0178fda867f3b344b6402f9e8e0cfc2ec85d31dfa1ac4198859d174a1b2c383802e9d9b259c7e88ecc9fbb25b44568923128a23844878207111d00be20c8c8508421f34724880900161fe4308802e974b39ec7904a63974a298c7ba433f8b86173419f417f82fe06ca7edce7b08421ef47ecc6890f293f5e0238049008a3d9a484c90911b53f4648382c111b1386e46b89050582386a7aec1d71eb939ee77e81d70d6208ac73d83cf1eb9034e0fd80d303e939ee77e822b1fa2383435882951cf63a724ecc92d113623f44ec88d09fab03cc27b84a69cf73bf42af86b1052a075c73d4fd391a21a0c46f4ceb967e26822b1c5630fc1280e0eb829719d6280a7e8c1d70d620f0c7aec29f05093bf678581211dfa1aa455486cb0da21c247ae87eb06813d7677e86a902422aa478586d1056a33a41e182b30d961c2438387050d2a1e14115859d067e178c2e68f5d0b9a178c7e7c8f91e223efe34388ee9ebb287c046886f02b2129c7df84dd1d863f347cd8eeb16161fbc3c48b3f0afe3d7465b893c9f9b25947e5c6871269288e0278a229f8f19bc7e34fb982ca08627b0cf991bed3d666bc86d89dfb258c090c1210d523c2c2ec85c30ada157c3c2859d14ba004c7b280370d963f1c38381e51df90c3e2bf893c84ab157c33b41219e1615b42af878504562974790830f0cde19b401c80370bb23d9400985db0b86174c2b6859d1eb2098c0fa81f904aa04843498f61010a019425384dd1f723d2a7b0c07f019a0c6402381cc82433d2c0908f6109ba3ee66bc8fb09ec33d842214121805204840428065094e1374218425584c63efc12a83649eb300dc2ce8f1f1f9207ec0fa806504a2129c7dc8f4a861f00e401b85d91eca004c2b68fcd1e4217647b28fc70bb600a42e185d30ada16741318fcb03f23d0420c8421010a09540908693019a0c642a781cc8243098c53e830f1bfe048406e4c11890234c212ac26303f2287c12a808d01863d6469884dd1e963b2c6428ec718223aa27e6c0371e3e3c847e5cfc71f9207ec2108f408f0b1e143568f0b0dea1b2c36683cf155226940cf855f14b9266e4cd88b088632394478843111e5309648e8955127e230c22a8c249dcf07440d2443191d221dc21888ca8f0b1e1440ac81511dd1e161158f0b0ba61764356855f00263d942b68a5d006e3f1c33b85db08421e147904c85990a244c77389248c3318644b54785807200dc7e48f1f0e02098c51c86ed03f21e140668d4706313f260fd81f504d202127e3c675095a332c5ed4d458d5a1bfc6a24fc19c6e3f026dbc6751b6d2e964b5894312e225645d289209f8b07643f047278e4e1dfa7e1c54f1e5a18ca7e0c67d11353efe0ea8c8d06c93ef63e08865043d3eee30d88f09f7313745278d799af21fba7dbc4211ea53cd647b8f3511d9048609481209f6b0b0447141218242129a7d7c4f71f5e129a7d9c68311ed3ec658588f295d72bac4764faf8236152a7d6c1bb0349094e00b801904a53eae47684e911d109360ea824d03e93ea60828bda9f4f293c47c4fa58d5a12a42568509166d3e8e4a98a6b122d3e8645a88bd174a23027a9c6751cf1322e43e889b191623f222fc45f128224c4229888a88bf3d4c492845f10f93e7e4d0892c9f3b24b449289290e62244242ec0811eb5015e02b885c9e6b12fc473467b8cf624aa30cc4bf12a5096630c815f0432088412c8f349f33018c00b4f9391c60b044654f41894a3d042564f8f928625ac55e89209e8304947804619800a18643e082209e53255c44584651261)) (q (ReplayFast.packedGroup 6 0x2b065308f2e94cf142456049af800e0f5614083b1095d08f615289a48457090411e859d045619cc1ea8c3b01ea385414643d5845615842a98673047a3aec1ea8eb1134a0a9465c87191d4a071c53385e781ea158e184828c87ab131c14a8ea4845708f47cd8ebb005e16742bb8eaf12d208ac2ee8151123e26943658eb10da20a9c01d83d50fc226bc26e84f11fc908ae7578ebb005e15dc5c7823d09ae179c2b18eb1134a067c65c884b0e3208ac3f04563971e131c36882a502ad0f5620f8e6d075e14cc1ea422b82ae067c425841f069e08ac16482c7000d08f611e82419db625da11ecbb30ac2154c33986711d7633f440785d50bae167411e8c3b01ea090400180551f3201fc15e848b1d263ce2120c90b115225a446282411c4a23742b1867f89ba387a2b1c0f5184a3ce415e828c847b2ecc2b086731d7633f440785d50bae167411e82950546000c0fa8a0304461a443e889f50ac6137424c8055057a1b722b1c5530ce2158c02480f500fe01542578277057a089c7358ede847b2ecc75d8cfd101e17542eb859d047a137433f8f46847b08f42a986730ce23acc2b189af0da212a40e887dd0032200c13e8e250442373a2b1cb010ce2132c40887370ac53ace026804f009203d42578227051a280c15e82ed1dba39ac7704bb397663aec4bb802f0aee2e3c33f88c897673aec0178577171e33f440785d50bae167475789691152247c48588c50c36090471288dd1c523acc5d989409c4b38945624eaf9d7600bc2bb8b8f1d49212e0ef884a971f0a540aa89a48457055c0cf8199050a08ac0ed80f3171d0d060eb83409cf7107c736c4a9094a03b41d7803a9c9b0f1426d4b8f82d62e3a1a7c34f0091385615e8cec845708ac0ab4def84c239325f5c00517d5370633a828c9b73076c6f74d99898a39b26b7c2270891341600388651b312ece5d98a6a98ff0b5c002434181ea0d044d74c259c52154c18f8bbb9cd61cda566c1df14b129861d8804894bb0ec400349838072260a501cfe908c634122b1c5530ac6202427487f893b33dec7bf473783a211221a1c67d12ed0d0625783c51f150c7e1138a61003508ae0cf828883a3154c00b402f805e0f3c07b849703a10786757896483a32ffc0e881e104561ab407b86ef1d761bec01786c7134a194c56e856d0b8e3b9a183c41f000e03cc25741d19e162ffc0178ebb134a0a9426384cd01ee0f3c2b685c10b8a32e419e87190012280c24d41219246256c6b7897281ef078411581210d52074439b812103a22a640f0802f079e03dc1a18341083e178c55d86a9095e1334115830710de266c50f88ef0d0e276449a4307805e0f3c07b83430682107c0e8900b02422a642f186a915ce16744d3867703ae31fa0e8c0f717fd048675680f783c208ac52e8acd0d521cdc0178acd098e0c1c090833703c2107c18e8a5d099a0c7c35484af10de11241e7900b1532176c00480f7009607444d2856d034a33a477c8bad8d16239a5c3cfe102d12b361838f4494bb0c1c785465b99d23dfa31bc8f911e2238c56688ca893f29ac48843078ada157c0f0802f079e08ac3588307093e176452e8d450dde3d9420f86f51f2912763588675093a0a3224fcebb005e2694358822b093e0a94142449f83ae126e75286e8872324a42018910860f196c358856d0abe078401783cf0962167418385db0bb229740148f650012107c18e89a7095e041c079803b07063c842638a99054a052465c86930d2a2f846ff8c851df20cfc1c8849b1fba127c3458928893f385427487ef1e9d126e19f89451272244c47f887f1c2a100c09c8b8687233b3c6124383853e075c7e443078cb61ac42b681e1005e0f3c1158ebb134a133426382a519721c647d6849f07060e4426b849b066e2044183449f8d623d9419e8417083e0c7426b84af07ea03cc003449b87ea126c24f8636860f0114183465b8ba61ac42b681e1005e0f3c2ea8f65067a107c257810700763aec152865b19712e3e0d9800686cf135c1b383f5197604ec6788e5f1f3639ec3e64a638036005c2234637895e0a340ef8f3e892f170c2e6834283c340140178499092e0f3c115900d03c213c428286370bb2178c2e68ae714c6258c54c81e51dfa266a531c83d2002269241ecdc109b518de0f0850509e24014806802f0932125c26e83cf096208ac1a185c30c6e269480088f91d9a1fcc3d08bbb11e51e164948f89122118de26d8dc11e89095614d828883c34034802802f092e1374258822b066218dc6a281e1134a2a6437a80010d9a1bb4152860f0f0a401c5e0859d0bb61764642883d04aa3e743458a379b72230212acc8504aa1e2c3c4877713661e747d08fa30d162c44488483d927e249449c8913113a23fc59e8403036e2eb43cf449591ca23b44738d1b11e109564b38ec1171d0786756802f079e08ac80286371a8a136c0898111201a125c24a84dd066216742af856d0b86176412a8a5d001237047fd8c8514c607840fe82690d063d2231bd00d200a00bc24c8497092a0f3c1158637098e28dc191883d0686178c2e68ed11532266c33b8efd83aa3f3a5e0cbc1116e22fe34388be95331c2454c4ed18b3a0a3402a81db186231fe7688e1b0d0e3c4241ed00d200a13742ce85c30bb2202c7cd883d1eb12eee7c288e6907b00bc31b900d200a170c26e85d90b3a) (ReplayFast.packedGroup 6 0x2a742e985db0bb2167447988f111f21854474889511ca23b4471834b0b053f2e4888faf8d1622d27d5cf9b20521fbc7d58f4e9eb31aa465c902719d136d62ed80f70d5209440ea904d08422c6e20f8db495372bfc26386a9153628044dd83cd1f5e2c22167c9a5099a132c12d8a991402070c7bf831b059e051a24fc911124a24a458d849e95730c9400d438b8716211e5d688b08cb71a1c45b438b9e8a3c2c2ce8aef0cb641541c585e31572211c478438b871623c232dc65b11e12bbe3548707098e2bfc3658ce9078e0f347d79006831f099c3548a990e1229547ac818f134a29f40688bc295733c2c13385e31e8a1aa4820902d099613344d2847d19d22ae232dcf0b0716099c2f18f450b3a196c82a88470e0e131c8188dc305d1211e5778fcb11d2239c47288ed09d2211a32dc1d51e16178c7a286a9083240b40f2869305d22ccc26584cd134a053c32d4f0f9e0a2c221c5cf0b1e8a413c1c588f31e1e414e82786a915321c241318a9b055a29544d28e47209706845e1904b03e90e2e7858f45209e1794819838b20a641521c5c1d51e1609447a2904f0bca1aa420c81e507162db41969034a0671c1c8195053a0a6167447488f911de225447688e309d2415e0db85ed184141567858f45209e23ca829c1d504a21aa454c870914aa0f4c6c981a113493c3e47c88ef112a232c78788e2a0a308b4595504f8d521c1474889a51c2117f62fe86cea09b176c1288ee117a1412e0338084a0930af4707504790ca001477750458e2a12040a1826f0a9201346ff50438f06109a820c419095212941138be0a07f25c430a8978a07b06ec0d95029967e40a418742eb808a012402382eaa0771bbc3758f431089408e1318bf09dc315842ae8ee099df075402582cf02d233ba779c6ad20463c2a68bcef31221160e20181b71a2e160a779c9291de62492179c2f30af940e612881d51bed2fd65fa8a1e9d8b321449f8ecf1d8940de59f8a6b1249408e8168693204540d67cc8826a06711fc51d4fa1800a3e825c2ca05012208cc5c25031890231d2817c143090203746ff8127062929d61a58a74a05b10642218441044e2db2815c61b124540a659f8a6b11c9408e35686eb20461bba813c60109961b2a812c9b717d5408e5bb884496db12945b684ae8f6f190c3db87bea043269436181550aed407e47e901d8d1622ca80dc6d1143a15ac80d4bdb97b63a9c01b83b2a037040c0fd4f7982a63de25dfc553177d406635686f9098e405468a901b08422bfc3778a352032211280dc4c70df20ba280cc3ed094d3d0e0268f42a02f067c082803aa02b131c37c8d5305d1404e6f288d0a0230fc41f6832f00912dde35683f116ed2f260358bc9095e0f14254500f8ce615840fa500d875e0112805c11d024e0372688c0051a221e52188c1c30621401e01b83d31611401635682df1ff72b340224ff3823a0b927f4c3c5095d17fe37b86ad1bb626942ff8dd89fcb0b545944fa1800e1e52329c5050ca63e827f0cfe112313eb6486895911be250c7d6888c9f23371c46346538d5a10647ca838b14ce194c3148f909fc3257455e893a95f723c44748abd11c9127e496849f1249189e026804f0c4e0b9437842eb85d6001c57d4fa18d5a10642828f9514ce194c3148fa11a093f3e17086ec9f431414356812702463e842574fad8272369a7d0c38b1add3e7628f88ec9f2b1ab428286ea9f170b7c7c4c007000a201a7c2cceb0fdd1da63f787590ee511c63b48be688d711c423589289eff269436181c306253dc655188e69ec310646e141a5854623d20c7c25f055a132c4d2814f0386063c774816d035a0c4c36181a49eb3097c15689a5099a2ae60a78ab8992b0eb41d78368897b10640ea8c95097a3234281850700813d1e15e82fe9b87107c2108dc29e73042408581f69e671a044a141418e1a1b4c18d814114a1195e36786570da1393625781111c992c262528b09095533c60038cf0862f0a6c1638316831f097c0a7818e9e5f2ccc0ef86769dff38344034efd80920eca135c26b02860c6a77cc0ed095d3a6e0eb8e9b00753b9e16c82d717d52dfe0028b7e9dbb33a43684ec18336072a115c22b17fd39be08d810182020512120c08d017908ae11586b1048223d271bc0a51bf30d4400d44739cde21f4239891099db27d4766424184561aa43588f70845708ac120463782aa2694368422b845618dc47a4cc78722190231bcf0904573aec1158a1d01da0a9c70a863693d3013427b832a907f0e942f446379d7608ac50e82a701da18dc300859d1d4a3e5c41f49858f761fc241fcced057a09546124637998e3aec4f485f70456203c2ea859d130a18dc41f859d0bae1754407889511c63b0471b49859d7617dc11588f4907f20fc4c246379bf22d0431b4cc79d7617dc1158f3293d317dc26389e8907f112c20c8edd107e331c7498553014a3cc2770c1d50aee07e42a98f609dbf020c0fe438b88920e2c2214cc789e220fe22584191dda331c2218227107e129425784c910dd3b7620c8bd09da339245cf87dc9d831f444fa87d913662394478861b15da29ac36c834511d2137420c8bbb17a103de2b480f692131b7436c89090c2a3f42759cf9b0db53abe3f687b90bd139b63f78b3f1eea1a147784e1583ae0a2a6d9c1d71f1530966d989769767248448884bf122d))) (q (q (ReplayFast.packedGroup 6 0xe47ae485d806e2172416c555105932b620f8fb690a3119442849a38966268a25ec24f097932562278abc98c31ac474d4a678d5a299a560c6ad15812eee3388bba8e6f19c439b4c138d5640021f5c3eb19bd2f6e22a8c6097371aa45cd4ab18d4e2ac2578c16519592aae1789016953b13c482d49f389ea4052436c6a9204d212e358884a90831aa454e45b383c616ca3dbc24b1e4d160e1f78f1a89f313ec27c42958d560a5213fc27f1f5110f60eb8af08237046c6ee41a3887a2102016c1a30059139e27581310a3d08562748bbc841b3d1435482eb041a085420c847d1612110c220902d04d20d441aa907713350ba65fb895c842b23c4106821504ba3d1417586a109060ba4383903b0b061c24059844b003e23cc47688e91d922392090c019002e087200fc94512da21b4487895b12e6248c30885a906962b5c201880b05e62cfc27384eb0f8604840db801e842b23c4106884704d208545b7821505d63d142c1903b05d21c24383820d108e23e413489f30f6e054c48e8faa8f6f1aa410b84a51eca15d42bc86730c02364a10bc671083e0dba10ac2eb1e8a40ec2c182e90e121c1c106884711f223cc1348c131f8508364f98f4505d21c1c38485832076135c35482eb20fe325420c8a0f094a3e3c1d28aaf011a21bc03580a7020a074436881e517a217ac1068215042e2f6c3508b4b14ba112c0d981b51b863e6c47888f311ca2aac2d487b69b8724d44b6888f121e256c4b988c915563a244284aaf88862abc2244c95a0fe27cc7a282e90e0e40ec1758e77108e1aa412881d51b861a8450784a517a23bcc1e08f3d03ee054c2b38ce9192a34f2623c6c5188e33a2767c8bd10e622bc0488cb698f73aac49f88891d9e31ea83fc9f31e8a1aa45e090810832283c2528f8f03aa41fc0f24f8f88323e3c8205081978227cc7a286a91cee09440ea8dc3094a19dc83fc32d0aad39de7a282e90e0e160c81d88f91d5623b447488f310ee232c2748c17183127ce7a282e905d6269436386c3108e39dc134881502aa27cc2b9507d818637da7e1cfab0b3e3f0a73bc84705d23d1436186c7134a132c383903b0d520bac40a81550ae615e433886730aa63b5c0fa81fb067a009434b8ef3095e0f0459b83e9074138de23c84431c6e1102584c47d0d410ba67a282eb07c20ba482c884695df13a454dc5ab1c3d0f8635484c715de2bfc36581a315361fac1f082b685d33d143548e770d960ba43678b09204e28740828f2d06552c267a282eb05d21a6c34e86a90d961b3c0d1841f083240ec51f860913760f441e68b09009a0da483e87eb04d2099c69e507d84de09b469e4e778b063d1435482eb099613344d28815153a32e450e819f150215e42a9869b002611e42418e76a0f71a1c4b2449f925a24d4619892b10d2127a83ccf1112693a8634588c298371c143548cb90bee306c3658553134a067c0cd8bf31d4219a281dcf45209e211a208c6a9099613344d28a510d9a066c3348c01082139de47388ed11d2238c47c8877119634762748d1c8b073d1435482eb0dea1a742c1884704c6094481d45839e8a2c7437a86a90dde06c45338e771e8a203c82782eb0dea2c7435486ef03620b9409185830ce2266c60dc6a9204e17dc5404721983624922c1c6a914ce0ba425785830996133439083b314a20cb47008af69713238c47c88cb05822e245f3507391c641cc4724d6f8d5a1bac3778a670c5235ba83bcb6d17922cdc1d981d120e141d6476846510ed30362b88c0d065d247648e85b10b52229a48ec91d0b562262839c8f911e241ac4658895058216c46bc8be6a0e30f1c2b8506f8b5615fa81bc6150b5240da836c48120cd41ae0a98267032e064c0df816ca0d3120413486a48203152c08084a6a0cf09c43525017a02e08bc4394d299a521d6a70ccae10dfa3862832cd17125d418e138869ca0c309a45b7505f9e861bca82ec6ad009a34543798123072612a42578983078a182c1d985530ae12efe1388b6e8b0712a425783c50766160c5df505b883211dc2218a8b0d5a1bfc4354c7d8e2a120463e505984a21a7282ac689118140a623b869aa02f089411488789f8716a448c4d6f8d5a106423c8d050246049c6b784ae9f1f11e40b884429e3f1a144644f0f9de607dc0fc8f1f202d3bce0328103010935fe13886a090670f4c1e5866889573b547c742eb9e8a3c2c17584ab0ba635fc26388329aff1aa437a902719721bbc58e82e90d96107c50e8d7f108a041477248339e1612ac2ec85d305d63bcc7a286f51972176c78e80f70d521bbc58e860f0b3a2694364819f0aee211481d8fc30ce60fb45b68df704ba23cc4788c8511da23a444a88e510ee0d2c201801d05e512ae255899a8e431c842c1c009084235fc25744ab85d63d143548f0b0dea1bbc58e904f108a0fb425584cb071633a42c1818f049a40ea2c1cf451e160bac37a904f163a1aa4377884507da12ac1c58e4720a640ec128836489571aa437a86ef0d9628fc787438b8d52132c4d28ce903421b32175cf0b1e8a1aa41c582eb0e0e131c57f90270d9628741f0c10502160cac25583e10a950bae7a286a91e160e2c54e85db0bb203dc2ce8583083240b434c869308fa32e481382e9099a2694364819f0aee19cc2a982eb200e23c447c88951196238c4198e24a00f02946fb45838d52) (ReplayFast.packedGroup 6 0x8ec5c78e3d0d0625e271ec00f0d1e125411d85d304d201745c781d70d4241842258e3d1d963c5e34189589d9713a47658f1720cb1a0c4b54f1789d23c5c44b8ec511f53c5e1608a750d062482765c8d91126233c762c61b0b622e4271ec5d302a641ac0688e3c963715c41e18339079e3834687405d8ba61a3c24a81d70d62094435086650ce2154c58d848719aa054c2b380251bee01740e88e1506820a7c556840b073933566c88cbf8bf20cec5f94b1b84a219942a9867103ae2c6c0a990911bed2c6e7d685f91e2e2fcc03f83cf10863daa332c25103ae1ac47b089a719aa2c6a007c68f092a08ec5c787171d8a3b2c65f833f0cca003c49488fd125e226c49984e90bde16ac610c1b718411996487897912e622b433283dd8c22418a007c7171d9632fc1ee890311aa0b0441a800e997f099c61743dd89d23b843f787891d960f72617ccbf0d390f762748eab1fa60f7458b8c2f10f13b2e38b826909563b2c341906512593b1682c859d0bb23b2c76286831a2e24b2007c95b1106003c74c4fad84d218627b0c5db04ce2f62617c44d09d22c8c341888c8c33075c14f8d9103ee0554041803a8957176461743dd889a1c5c30c84bf121a40fc76a83dd0fde1e246bd84ab111a17641348c2e971f075c3588f590546307436184cd171e3b3e4258fc8983b0a54300860318c108ee11d8925182b1a2c45c4bbf990a00fc755423b847630545cbc68b118108ee3478495178208ec5868f2090431f0400388651ba236e44104b0d9836420c3088f9b12e508ee60a823b0f7b1a2c45e4731961a15c42bc83a3033e154c425800c84772f043478495210e422411d87ef042a2322208c41119f508660ed821889d713a459743dd92f23b54597423b982a40743c48c1517821a3c24a908d0c7608ec84488bd119211342748cb70e6210ac04688b5068a17643d785ab112213ac76781db04b637ec5828f61210a086c38b815f0aa60b641ee87bc89d709c401184830e3e2e5c1d0884f0676013420a43dd87d603d4266808b00e908ee8468c1517821a3c24a823b109222f43d785ab0b52224445a8bbf10e60f7484988ae87bb04e422687890e7a2aac0488d7b07ba02f42758c1c84771a3c24a8bc12106423439e8c150d0a256422687af0b5616a44558921177e2564446807d047621447d6808d03b60b6c12d821aa127076c16d825b210a086c56681d0a123025c0e8508d978242244618c1b1e4142263458c14a06f142c16f86ee982b2f043478495206e1fbc60a89291832421c49a5037978224b460a8611206d42163589084a06f1d643478495178224b460a88b711fa24a48438935206e24448468c190fe61fd43d0872521224224755509189d21d64847908910f9423e11d81390a4618fc17e82fb05220b0e1618058a11b1ebc496508b913608e469f88d0a11300fc6c6cd8d11a1421e8418f20a10b269c12d8f60a1071bd4840ccb920ff21b46f44c15916e24bc60d8c14a0ef0d2c518506f8d623f6c37e8a671f163e2428586ee8983130409ac1350a3d419e3f78c18960b076c58250638b56349211ec6b10d9608f4366505b85ba0b7c7d0505385ba0b7c0304d7f8906178c6bf4f8b85ba3e2a826c6b101e612a461b828a8d4b11fc2ec86a4a07712046ff4fb39162239c40a8fb3204f1c1c7ac50178bb633ca80ac47f10453f163408904892b125447a4e9182a617742ba8bd9066e3f1231bc5f70d5215cc5be86368f63054c0cb8193034e05b22fec6ad0dee3a444d285fd15e912565d687b109293cd682486dc8f6322c47a2818f9082063c829449591e2083426e8bad11d222c447388ed092a40544798f35144623e43d88615143e02346418cb69e6b239c10686ad0a12142c59482e11c5a06bc37686f51f65125647488e711da1134471820d09ba232c80a88f3092a23e430a82c10dc21fbc3c48b3f162e2bec43b8fa920de225224ad01511e6232c47188e9041a137480b8895204223bc24a8f350dea3d6224ac8ed11ce113424a50218c2217b45f4501791c623b447988e911ce1134133881517f61bd479a8495892a2c8c8308876a02b239c8278fb2a00f1fbc3c48cb6985b099c616500185c23eaa5f4c59f17d229a2351c26d0d453f0e29a8dfe9f6f11fc207845d004a33d2769c1bf1da50c0633383010cc1357613784831ab93eae37e86290dd93ea624180230bc6318c28a8129023e1c7a7c7c005000e1f327bfc27117f537ee2f18dfa98371c142e98c1b0d353d7638285e120c53d3e2ef848315c13c9e1e684149da717843304e018d522062360c6c11c013a6636a8ed29cfb17b45ac42cf898e0b3a2afc55f1d3139de0ef8e768e6b141c39a4e7b825639f207cc0f918612c962ea8b2496fb17545be4e118d6239ea566c6b1159921760ec885c905b0d7c4164b078b5626820eec1dd160d2ad63858e910fee384240cc70f10322ad45004f1b8bc6120c8334c0d8aa63032700cde91c013b8636a8f4e859f1c241674ec997aa413253ac45514e93ac63558eb09a37118468d4411898e104274dc1dd200d3a662a88ee09d1300b47bf4e25847238924ecc1d513b139de3398fd69cb33cb472c45478222151a364cb6f1d3103e636480f893571c4c4d54c05807230126f3c2571bcd34460038d109bbb40847ac4d49858e35221a7cf2d069d0c1e35883069b87)) (q (ReplayFast.packedGroup 6 0x110c5e483e9095d021e5c7800f083238ac043892d11fa22dc49a8c3311a20b041128c50810f003c20c8e2303be38ac5c786b11f521b2423e8479010e236c283814b161a229c50e84cd1bd5229e26e8ffd0962269424c8c13057a3ddc25088a70fe624743d0895312ce2cf448d4b0d83be10f46dc800b0f221f3c40187dd0b56389246dc4790832410426586c119721a4c6498f3f067a12bc18e8be08d933ea400784191c56388c0ef8b8f0d623f8426e850311b612c44d2849918261b2415e827310461a842ce8f77114f12843f787f3167e1e847af8de5206e229c398cb3d1342246a364c00f1f521ac45c784191c56388c0ef8fe109ba140c46d84cd143a132c20a8c090d92176419b873091b7106471181df181238ac5c786b11ffa17ac50e80ed095a2cdc1928c93088a167404688db12da243c4b988ad161a349246dcf9b11b640dc61088a792ce230c71288a6a06f387c4834c21965e0b043f787f10eb22eac1018b0f044a224246dc8cd11b6308444946c99f5200a400784191c46077c3588b8f1c563f8426e84b10996133436084990112341c14486c901b20af4111808d206e25544ad89c318a2235281bd037094225b4487897311c222b44918b0d123a080c6b88bab0eb540de3f787f30eb21e8410188db167a233a7fec6b11ffa1b441d78de89fc31064604844108863ccc18e8325013a324c25284af099613343608c2b029232e434a86c89f53003c20c8e2303be38ac5c786b10bb63ea423e8479010e3f8480290410a0e052c81a8a1d1bd70a9c6f550358ae21b4419c8de8a00b13344d28a1d02a215ca7f0c68b08793ea62ed84191c46077c71586b118ae1a6c6048271010e3ccc283814b0152111418e8571143a1b143618dea9e6710642208443064a3c660b884ae9da31064220822709493b3e0ef80a505ae0b643e0821c9d7b076c04f825d1bed386e020821c953711f420c8cc1013e38a42818b010889003e54d8e1b127624940078f33031e3052754c31b059220da70dca9b001e210411d4d47a0ca24b254dca9b001e351c0c78eac9a8f2a6c5e04c2f85961c04577c0f900b52a6e0078e1b1c86003c70d82630d1e12540eb829703ee2d940aa8a950d622a6c38090230596351c0668c2e9537003c70d868f092a2a5454d8aef12592a6e00788410d1e125470d8a950d0625ac4bc8ed512e22a6c4554e3d84de121a70dc00f10823c82577c929125e226c5778934966709bc5b7423b9d52250a007c00f124a08ec3418942893f054c76b423b801e2494347849504762e3c343893a87171a0c417401f8d6240da007c00f0476007c8278eac86cf1bf41c4401f8476003c3478495003e3ab40f9c1d70d620a8c37a86cd0d9e28fc1c58ece803f003c00f8eac83c307cc145401f801e1a3c24a823b003e0bfc15e83dd1c32003c00f868f092a08ec0eb836716660a8c3588e1501da3f2417f82bd07ba05640d08295093212c4079855706520cb426b82511bee0b5c046886507ea0fdc0f043dd91fa24ac49789351cfa226a0f0c49f07ba1a1c0f0449f889a3af4481895112aa39f445043dd885a1e243ce851b0d0e254200fc00f06ce155c347849504760a8c0eb86b104ce3b5c0fb814f134a38547088ef309ba3ea40598c85003e0bfc7cd82bd0dc21fbc3c48fe10d0e127a1b3c68f092a08ec151884b0d1e125411d800f06ce0f7483c8e198d0e34f64ae895f12ca228c2d58e1a89433e6c37043dd83ae1ac412889a71bee107c81a43678d1e125415181d70d62099c76b81f7029e26946308e15052a0f441e380f31de60f341b384a507ba210a1b3c68f092a03cc20f854f1c92128400587950b3e35fc1b34d0f85b2028450f4c5984ce178c0e74c0f82b2067c42543dd98b21452007c68f092a08ec5c7800f07ba174c8378fdb0dfa38645338c0f0aa6401400285531a1d303e7658c61163717e452b43dd801e1a3c24a823b171e2c6c71e867107ba34f42ec85db00ba33548448cd50ce21ac4745807f0682137478c43dd8d1e125411d8b8f02a63b4449688fd125e303c1ee889a9a7b19c4347849504762e3c83190871a7a42261348b809a7b154c338868f092a1ac47458d910d4201fc243834106762ab42bc83cd1a79421e07a81d70d62099c5fd83410dce0a32831c553001a006466a826703253b4671e867116361a3c24a823b001e2e3c0a98cd51da23c5a66ac55300161ff43c8880319aa1f72768c44d0d1e12540eb86b101ea0d0470a84dd0a1607cc03a808d015e10b4830878b13661a0c7ba4e3d8d1e125411d8b8f03ae1ac47b08d179a2e19da6e7c037006a182a68bc421083e002c3fe87911da2200c66ac6110bde418a58dc68f092a08ec00781d70d620b6c50f8b1b14b2074258dc23b0d1e199424a405d925a24bc68b8932801f1a3c24a823b171e003c2e9805d1c7a3aac66a8b1b0ce22e042a98dcf0f9e1e8c3fe87f9100613a44039085897e2c8a5c0c1d70d620d0407a8b811c2a07bc03a4b1b9d962c6c6304ecb806a05544e64cd59c7a08ec00785d30d1e12545c786b120ee2c6c33885530d42121c66a833b0816054c69e8aad0682006a58dc5f90ae22c6c765507783ae0a7c77fc1f71de6385258dc5f9163538f611d800f00ba38f4496892911fa24d44688a790fde2cfc830907712213b2e1e18339079e3bfa71ec68f092a) (q (ReplayFast.packedGroup 6 0x23cc7cd85b91d9a1fc45d588e51ae22252179c4bd013e097474d8eee82bf003c0af8479019d057e12d800f010e0834283850309ba0bdc23e8439004e057c2ce85db05e51fe64ff86c98082287a0afc67f02be1fec10f467f8f82073a17bc25b010e083426e8c570d421674179cfcd1c3e0ba2067c25b1741022e12e8b08810f003c20c86b1010e1c5c067844b08fa11e47a58ead01160bcc17b81d70cee33541a084dd12121fbc3f887f3167e2eac3d085b9206e3d7c7a585b91ed23b0c5e985a5027224b41c888508b7324744b388a50b7a246a2d2cec31ed212fc39843418d62003c20c834085ef09cc34e859d05ee24b447e889b11a2389445b43c18582314217bc2f70d06243217bcb21118e25ac4558e2511bd0bce0438ead0e2e2fec1338f2083a705c40e9408b83b6003c067847908fa112c0438717083238a42a987f901ea029403a827b1bee094469d8111011509ee12d8bfa819f021c0678eac836705c40c4c4af10be12a2067c0cf010e1c5c358800f08321a6c34f859d0bb2088c7a5818909ba236c3f787f10fea2cfc5d587251ed23d7c751903705823c840eb8a7d0cee2f4c2a985611d2604e47cc8d0305ed0626007869b01ee176435884190882110c7688227130612bc07680f502e200ec0e88a7d07a626a2067c0870e2e28ec79040878d62003c20c80871e5e033c7e681b3001e11e4174847d0896062426e88db0fde2cfc13d41b3810e003c20c86b11e5e033c23c8fcd05d211f422584d7036616e41e0867f001e10647cd82e90d0e0bca1e0c1db07ba2fe415e82a31c663bcc14342f38b7224144a8895f1146221448c801d0272090c2018d7105e61f0c1a2873d04830904224427b9f3609ec434857e84f724144a8895f110a246409c840310a10626007847908321ac47979041099606246f48345078106260c4827b0b4a2fdc43484168b4b1a1c47e441785821a220c4c18911a109ee7cd895d120a257c46b8919058216a413d43c188fa2f8422481d38152049c14441b3883238ac12d86c103a606cc104c5030a0e10e43e08b0483a711e45808329009106ce12d86c1083238ac23c86b10892029c43281b3065a01220d9c4a507ea132c20b40cf810e1ac40078419019e06cc0e984dd0a0e02a422283450d9234f41e08f9b11b61fbc3f88b3f1756169410489068d933f347cd88db0fde2cfc36489f9109a24b4495880d125d21367cd8585172d1b262ce857d05d1074e20c84431e6605c405484af141e013442f41b3819e021c26b800f083238ac42686c909b210fc7e6800f0e6a140c26e8025083238ac0d981d3114e1a5411e8f2707360f4457348a7873e0c8c41541d385ae1a842ce82ff037306e470f90548373387c4ae41b3801e1cd416b8503083238ac0ed86b10bca2c0434d86a1088a06e41098e050da20a940e981b290a716e44a8895f1232228c5858b6b1ae11b2620c86c91c55213600784191c56096c36087350d933bb41948c088d83076c16b88528d13297c576427b93962572067c087001e033c49688fd125624bc49a8c330bda167c13d88d11e220b041388f7d16121fc42f18bab198d09ee75e8cc1013e2a6c12e85071099033e043800f019e09ea1e0c96d121e25cc81088ac84f73af470c420992ce22942f68a68831b1a2445740cf810e1ac4007841904e22c242f18a9b20f6060c06781d70546261c33b8ed718121364041814f011a2e6c26e88db0fde1d640c482c10411033e043800f04e22c242f1907b03062a6c26b8419019e155c19484d90882023426e88db0fde1d640c482c1031906e635884990d8e0a2a0c6c17f117d062634388d683071a1c482417f844a080a067c00f04e22c242f18a9b1a421ac420c8e231812033c26e85071ff206242f58a3f0d8605fc0448d0b074a037c256818d03060a040d9418984e23ff426689a5093202240a48c13037209ec0c480de82ff3e6c75788da819f106460486b10882110c768832506b6027443284cb134a1b0436184af03720a040bf40878d62003c20c8b8f010e19cc2a98fa91812033c1e080f5125a24a447e88b7126a30cc36484dd0a06141c36c8f890fde1fd43ac8725114e349484548a78d6203d43648503116e21f42ed88a70d36234458682c11c1a312c1d9828f0c021b427d4c0870aa619cc5c7800f0832112c23e84790ff234ec6f5c4cb1b7337a44254d3b81ea106466f8e0d0a0610e41d98075006e022a521c4cd134a004c50e81510af1229e07a841904b60294318807505ae0b6404584cd07d51fe63fc800b0f9e200c3ee8049008e01143d187cd1a0a04e420184dd10a3148c5218bbc8783021c2a98673171e1ac40078419181203d436484dd0a06141c00288a71a4a033c13988230d423a4c2ce808d07822324487895b11c222b4491888f044a118400e807d1abd0f0646d87ef0e7a1d644289037058220d410140cf8d62154c20c8c0901ea1b24281867301323a4c03a8b4b0bb232c40678b0d1c1a2cdc1e08ca29a4b03d435884191d7a029416b8075050e3086087808a914f003c35880870aa6106460480f50d92140c26e8673171e176c62b869b0446096c1388b0d1c1a34ec4534b0d8d8e212a453c0f50d621b44153808b00ea02347bb88db114e1fba428c8af119a23544288874914f229c6f248db9fda1282453c759165a407a364c4190882) (ReplayFast.packedGroup 6 0xf4c30546898036005c22442e984121ac4043800f08321c24420825319363cbc16482e908f21302174c209001e021c3848c9b04a60b2420c88410d623cbc05482c7031e0ba41a284490a0618c66f18f8885d3021c40782cf0b72094c15e88411f9a1a2417442cf810e003c1678631152a3ab2318c00f010e0b3c55186831dc5155e136871317f912fe00784190d622b3419980a9155e1124257801b01da0cb418e84db07a615c2199c6b1009a012c0798045060e0f1412a42cf84da1c2454c829d00b6326c4d28e8903863aa2104c00f0412078404382c51e42094e3848aee8413003c04382571442029c16286310432076c64686b10832082436087c104a60ec41ad84af094a03b416784db07960f4c1fa84d70e2607242f08668852727d47d340a5813e097470d8c8c810f029410684dd010e003c20c8293209e1cd42ab83330ba605e447884bf04461fe423c8b89011a11141a288f9149e1fbc59f8a308ff300942e99072897f00942e98b4b20e50cce3fc85df005223e447288ed0666199c42f433388fa09a452787f30f421fbc3c188f711da239c25f846111de3e74199812f1d1a109a3fcc17911f2239c83a87f890bf239c3fcca4f0fe61e8447188f711da12fc43b81391f39155e39a80870526413c00780a50bc227e42ab826708f2009c3d889628e6b021c149904f001e029410685070a061cd44b181d504a2174c35084391bed1cd62f089f908721fe22abc5e107190a4e14980a513350a4e0438c1b1e4a029604382930bbe003c23c86b108321a84052885f03ae367c33b8735114e0d442ab473783ae1ac456a8fc88e6b09a40eb84790d6210642a981b31e6203d4145829f03da32fa052c00f052611e404385df0d42029435884191c52094471f8735114e3cbc6fc473583b611e420c8553181238dc6928734852702943588087001e10641b8885f03ae19dc0f08885052625b449a890f12b622b44918979111e3c542d884bf106a199c09c801d068213746c74293810e0dc4442800f014a217c0f084190d62075c33b889310e222fc26e82930fde1fcc59f87a11f8a1cdc43448bf801e106435881e103ae19dc196855691470f2c44bc6690cbe06ac0e5432d865a0ca4208486990d22462438c8930aa60d0426e82930fde1fcc59f87a110e2241c47d88970b6240da438c8a30e6f21c439b892d0d0a226a438c9530d0a228239bc667097e21c428f81390d0a221a1a0c553001e0d0400d873691471f3445184dd0681224e4b5890d1156248479188df0b6215fc1608a5e90e3224c70588709147245c5d988cf10f6199c7054885801e217c043837108fa09a47f886a090d3246c81588991c4e233a0f0c4190d62075c33b8ebd04a23a6c1b281210aa638cc77981e090bf021c1b88f20907f154c40346858b622b121b8c705047a33ec2668a50814b029400780870bc20dc423c89f91781130660480a91815104620c8be1095d0dc605280870bc23ab438284108413096c360873504b61b0410441d38e0a37f2052c0870bc2003c60d80a5071a074c4bc8f1f13f241ac23c802683a7003c0438c1b03a611e45158f2085272ef47e886dc8367106422084431e660d540d941d3810e306c6a3800f010e17841c68c1b014a009c83587cb0cce0dc40e987ef0fda1fcc3fa87b90f421c9426084dd0525199e333891108ca21ea333c46108de21f2149cb3f0eb21e0c14987ca8983088c60d86b108324104258884d08961a5c80f86b109821a14160852505f60fdc0da86690cce17ac303860f01da20fc257484d8832110422182271e310dc60438c1b001e02942f0838d004e41ac3e581d3137a0dc23e5cf1712510dc60438c1b001e029462b844b0bc20e34013906b0d62074c3f787f30fea1e0c59f87a10e4a0dc482084dd05270a4c30d87ca85270a4c47e84bf12190a4e26082c1109a21f449988b70526312a426c2c1097e3e421b8c61b0962213447e88fb10f222cc03e8370909b1304406caab07811f2e28f851b0d0a23f447d8879116601f4213836d0b091a1609c88730d0a22321b8c4270afe0dc42c241d3977a13740438c1b0d62003c20c9041186e2f9c15e8acd184e074c2248aaf003612bc18e80ed0c0e15c2260c8df0d0a22ba052c6b10832076c12d8e290d82154c09080f5014a18c403a82d91d9e0fac2818e4c8587119409c85230c7e0bea0afc3a1073e0f2420a4087810e23e4043820d09ba057c26087ef167e0b0c47988f1160e2252161c087001e0b0c23c8a2b108d080e7da820289833d8c7c986e0897b178c1c6c27116110bde47e887d045e2342179c5db04ce1ec2161c087041a137447988f911e223942d48e1e82bf021c00782c30e2e057c23c8ca712c5057e0af8087041a137400782f308fa10e481c82f685e7057c01482c30e2e021c10684dd001e28ec17982f68587021c10684dd001e057c25e838d11f223b447188f311ce3e6c4788ecd0fe21fcc3fa8bab0f421c9444a88770b5606dc66e846509820b0c324438d88f2106404f825d16120bcc1c68444897b057c0078087041a141c28184dd097a11f421c82f70d931b244eb44bd82be00a4043820d09ba003c17982f704a212f42f286a0897b09446da86a085ef16e417b896d126a243c4ad8973115a223c49188c90c22007409c846500fa35c43e58743047202fa17bc8e311da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37241038b7e8537068c11ec5d30e2206fe139869c8347174c38884810d35064600785d30d621c44836802719a606fc5298191099203b41954191837e174c303803b1da605443ea819082d7174c0078711009a012c34d823d0c72132429b86070cbd03de00b85d3001e1c44818827b0d36112c07b84dd09e613dc0b582d70536068c656429b83b61ac452c829a82d705ac65d40f7801e005c388827b2062174c07b8317009e102473383ed020213142648d990c0e19a40cc8bf3139a0c8c19e4317801e005c07b871104f640c40dd82bd05ae32ec09d8f8f16fe16c454f8e5e83771ac4566829b015632b20b5ce5f1f1e04ec7628b7e802f003c00b80db975a3eca00bc00f002e13cc27b80db0e2a05ac29584c5098e366466981bb062d05ae00780db0e2a016c0b58eac860b09bc0a1903a85d307dc01d81090635096638a826f205d06e638a8ce5058a095c29883190432069c7de40db801e036c2638017098a12643588db31e41036e0b58ead002e137417480db02d6003c35887070d9e0a8c0dc82590fde236a12ccf49167e1a2c77841b9890234842f2869a81b705ac756801702d6003c35887070d9e1b2c8188de9078e0a8c26e82e903b6003c27b84f30d62036c256827d04b216e40dc42e992da248c4b985a9101505ae007825d002e13740b58f6d02d6005c35882e901b60c141a08e0d20b23d9476440db883e10840d180db19590ba6007801705d205ac297834104a20d9435085610cc90d06007801704ba137417485b9101639b476642e984b609ec2978c5682d7003c12e801709ee1204104802902d63c8453e82691f850976358870720fe1b3a0b5c48109ee13cc3588c7504ba14d406e809703a221942a789a6802f003c05480171d5902b610b8571078e00ea00bc00f015a1c5405486b1189200a400b84c502d60b148228f2104c641da0b5c00f002e366426484c501522b341744017801e02b438a8c490b7200a466f8017057a0b2416282c7208a0d0466f86b1094a29746a8401799be003c0568715189216e426b80a90d62005c1e684a502d60e942a987fd00161f743e786110bde2b1467185e8879b003c66f8029208a16e41a04383803a357a1a0c41f1c92378440387cd10121e8c1a5844f13a105ae66f86b10cee12a42528f6b02d6075c07980ed068200ec77e903d14b90d0601c83c71351005e66f86b1002e0a6a174cf21059f05541c140ad801e02a4756800f01520b3c00780ad01521ac4566849d05360ba42a98f86815b003c05482cf015a107c66f82e9002f337c20f8016815b337c35880ad060b269c14d855301b70af43e6800b0fba20245e787ce815b1ac47b584a901da129466f80ad001e02c4174855307620ebc70886770826085c0eb85db1a3e30ac01481450902036c34a854485d31f3400587dd1012200c3e787ff069616a420b429b83b6269c2a981d11cf1005e00b8f52842f15d40d08570815b003c05480ad1d5904fe7cd8a7e815b003c05480f7027e085c16780f30d622b34056812d0a763f5480689e8842f003c05480f7027e085c14d82cf857a3e0a14dc0a901ee03cc3588acd19aa02b40968dc10d6212a433b853f03ae358a10bc0f3009a1ac42ed869b047a14fc2628d99102205440568217025a12bc1c983b30aa615d211ec0f30d623f5425489e91eca19c4838413f809a003c240813f041200a411e900b024e09a406c85470112337c2628810847b003c2408209009a04fc2a480f301521ac45668cd51b82120410480290d6212a4257867709923d940eb808919261a5406f420984e2315a07bc0f30d620b645b840a98d621c1c2638aff047a016c1538de9079a26ec2a585451faa12040a2400f801e106405485050d5a083407b84791f1a110c1aa835110d61bf4104886505ba2b3434440f7801e02a428286ad041a344c07b86fd0ca635bc34d425585961bba104cd15136103de00780a90a0a083410480f71d59082635685050dea2c74377801f05b621144e383ed082103de00780a90a0a08341048255001e02a4282820d21061ab482089830e6a03dc66a8341186e212a12ac00f01521414106820908321ab484185db071a2134013905d04aa013c0b681cf0d2e3e541f683f10821095635685050832341416e8c070dde1f540d58e1284131064356850505b6269c5668bbb0aa6006a0c7c023068a057a054c0a9010e0824756818f108d082604388411e8a02a600782550a0e02a41748209010e3ab423c86b108322d2c59985d909821a6c0ef85e684ab003c054847905d208243588087083206cc220844316660d541a88bc91d3902a61748ead001e021c16782e90152137414d871319361ac420c85d31c861a7434d8439065a0c147fc8553058e07046498339062e300c12a432d8d62077c07a80750516043c3e443058f9e1f343c887dd0b62387a14dc5b91e963b343f787f3167e1e847af85a51dd502a6043829b05d21ac40078209208210641828f2f0e26326c35884190d120cb433b80a905920b1c4d740a988321a2438986b1066620dc0548aaf089212bc1ad827f1fcd0c16007871319361ac482084190ba61a7425f830505920b1c4198d0509b62a3c77c429b85d21ac400782092082260c167808708323ab439a80f70aa61a2407a84af078a0a6c42540f788321ac433b81d702ae15cc07b89a88e6b) (ReplayFast.packedGroup 6 0x10260d6859a860f10840ef8e2283831ac420b841f1c460a042578325035d035606a8371159a003c2e482530382188c2048592857f3b544ac8943121a237c6ba842a84a715542a88e9c8383094c3898acd001e172420b841f057e0ccc080800706a60704312830084a70dc4566800f0b921ac420b841f057e094c1928307095e1894076859509b6069c1e983cb0cc5105e00c801b0b2d0afe35884a5095203cc55c810084a70dc400785c90d62165c2c980190faa107c0798d5702b730dc14440d58d62003c06a8253159a104c0ad82bf082e127225fc35717511276209800f1e5a3f5c42c843986ba265220bc9830b861cd42b883cf1079104e00783838aa20b3a15fc00f01aa094c566815b13061cd475685c30ae206bc18e801a82b71ac40078cdf0532056c15f8fd68533003c2a8838282b7337c007831f01aa337c358800f094a12a40798f671fae104c3588e11064a0a640d78407050a170c0ad86051fbd104e384805a8823001c344440986ba006a15fc04f009a107c52e84a481ab03540078acd059e0afa0d7c5970b2606bc31a42bf81aa2b3435883cd083e0afa203c5cf02c2165a1e6cfd7001d0e6e1c184cb10220b3a1c1c00f19be0b3a1a7c6351ab50d0665a895a86533ddc3098ea0863f107c7eb419189d20642167c5551b790afe33b81d7178106ee0c188fc832329cc27541018b2e1f542c940d58d62003c2a885c301aa1064714867703be1a2473985970b2610445ad816107da18d206ac00f0b8615440808717159a0354027820d0322003c2e189e5090e3dfc637816681ab003c2e181010e2e1a7456685510d62035465882bf037609cc0eb8677083e15447eb41bb959a170c2a881bb1b96012c31a42bf82021c5c00786b1159a03542e18551057e260c39a8571066e3f5a15fcacd001e170c2a886b1044e03cc669854f02c212942cb8325008d035600785c30d3a27942a8848704d23dfc63780d5083e324c33b8339057d03562a880d48203003c2e1855102020834191804f0aa202b418f82ce86470fb41f48592863f1ac424e8317934e059a167c6b119be129420f8018841b16541f88596815b154435890051e5a337c50784a501da3cfc0564101801e04042e18551041a269410b849d066e39dc711420d8d62089c0768a1d0ae21b4419d8de88203003c2e1820d0202003c2e185510d62132c4d2849d134e388c10b82bf867a3cdc5ad41018aa21ac40804227894e0cac1e19070841b003c2e185510d624014080ccdf01aa3844301903481ab0d8c00c8596801f005c00784f5041a351416f86ad0dfe1bac4e3860f1a2602a4080847f0d361a7c2ec85e30bbe089c20385450a9a1814264802f028a03541cd422785be0b7482980071f42001409d882f16fe002c2f98be8840f1a1c7d04101801e005c27a820d01523ab41138017001e13d41068d4505be0b6c16e86ad1a261bfc3758a9d0536009c179820707da0f9c080825d098a13246cc8421059d0a6e13489ce844f003c00b84f5041a351435686ff0dd6089c1f68f2d04bb12bc07a8281038a19da113c2df05ba33143458f8a83c31c442f0906c837f096c36040db804603161388eee802f003c00b84f108ee083435880c50e2a326c67281b310990316007801709e20834358841908ee110c54580a9018a036c0eb8677065206fc1aa8a2b03c20c8c3588677179233520dfc00f09e208343588419063e2a2a062c6b109e2106423b844315161c445e5869b0d3e3b4411385d30bc2366425781bf109a03142a684090cb219745808fef0ced06fe35884f108322a2c5e58227095e1c4423b8e2915362c0473784090a99036e007801709e208340548f20802f003c06d800f002e06fc12e8d5d0bbe3edc2798ce11355097600781bf0e2a005c23f86a30d6209740eb8b65052e098c6a48e53063607dc0a1822884bb003c0df87151e421ac457e41bf801e005c23f81bf0e2228ca0dfc00f04ba0a6c15f81bf062e0c8e09f86811a790c5e3588707098e0a8c36741bf857e0a6c12e81bf002d0b5e2d58b0e837f003c8309015037e10845c041bf801e06fc0eb86b119aa345a09fc96b12f225c448688ab11be04fc5a08b06857f0974007801708fe40cc12888231d590a6e12e800f002e11fc515425d9782003c0df8f2084b33084145423d91fe23346bd8878838b154c024419183220d3a0dfc4c704b9064619b804882db185462840f782da073a00bc00f01b6003c00b87110d6203dc0c881d7052e098c0fb81bf058a0714114cef30515071663e82590bc200a20dfc29713320c540a18ef28323005c0c8800e8347372472f8f8f198a37445bf809108a601f4114838281ef005c0078cfd01ee3ab20b5ce091f4103de00780170e22174c07b816b09e613dc0df81a3040e08f40e282bf0352294c33085fb18c107163588b7501da181c6e1803b081a2a1c52941a3801e068c00b41bf802e003c07b87110ba641b401382f3032333f4790416b81ee005c2e9800f0e2205ac0c8804f08120bb456681c503460a6c26284c91b320b3c0df41c58812174c388906d053613246cc8607038a300214dc6b10a9639bc0a284a9021630f20c8c00f002e05ac07b8cfd0322068c14d820705ae13142648d9910220b3a16bc71119be0b5c39b81551c22011a16bc29f054210346d5420780c2397c7c7813b1ba2)) (q (ReplayFast.packedGroup 6 0x2b320adc269104902a60c182c90a121ac400780a90aa2105c27581011aae001c4e4831d0b2a058464940a983060b2428486b1001e02a437a820705ba37ca054c0a903060b2428281f301621424358800f040e18b416e854f008e20e45748555064a16546ab81610052056c0ef81dc82b71ac40ad84ac83bf03b461581df1a0e07ba0f9c1830592142428284dd0152003c18380071f120bb40f98d0c860f18b4023835310710bb672f8007104233c47c48061105e11348428417003600346e48483114d0b2605482c905160702167cf3902910a2e00785c301520b24358818305160b3c2aa8587100e012458e838a859f02a4164800f0d62060c14582cf040f081c7c442cf83061ac4007862b1e5a012421c8b1d10b10b2600786b103060a2c21080f519be0014257862b075a2c7424e428b85ba2b7212cc929191624ba107c8fb11323c1c43d41ef8d2e035a0efc0ed1856052406c41dd890e2fba0e0c1830d62003c0e085550aa2201c0238049040d070620b81b907362b7400341b98c560d742c940a983061ac400786ff09ea35145248f8b0152170c343905a8153060c6a286b1001e13d437f8a4905ba02a44178007000a105c2a8868120b5060e358800f01aa094c2aa818301e604ac15f418d887e10dc03a81ef0d41060e0c1800f04a615441b88eac8307003c12985550ce61ac40c1818d058a095c52c8120831b060c00782530aa206342e78383181e2d94790829d109506360c1800f04a6155433980d50d62063428182c9003610dc07a869b0ac61a820c6c18d0306003c12985550ce6035435885151446210c1f783f301ea1664146816714360c0c425418d8306003c12985510ce619c406a86b109e213cc38a81b9143606342e68029060a02bc1c180f5181e01d45b28258831b094c06a84f3030606e438a84f1001e15543388c7d05921a7434d8a13015e0cb400d4183801e094c2a880d503be162c1678183031a140c63f81dc831b003c129855103be083c167818301aa288c1f58253001e154416785cf0b162cd46f58f208307003c0ef82530aa2083c16780f50ce6035435882ed14460a2c00785cd04a6154416785890b9e19c406a84dd0d623ab41518de9054a0c1c18b8e0d057a26ec1ee8693088a02347bb83dd065207041ee8183031a1b843f7865b063f1d640bf4317801e094c2a88acd059d070648281c110a50c1e4d28c3685db0bb4146420f81aa003c0ef85cf0b3a094c33984dd0d62083c07a828b001e094c2a88ead0d621c1c2638de913763832107c5510aaa2ec400587cf0f2a415c40141df801e094c2a885550ce619c406a86b103be083c1f7801b0a2a03d421f8437051601d435081ef1781083e0ef800f04a615442aa867301aa1ac4164804f07e601242cc80f507d60a341768163041e303c34e87170d8e10220efc00f04a6155406a84f109e6077c1b182c985920104260859885930c1c1648c8e860f3fdc164cacd008d077e00780d504a60d3c18b84f30aa2155433986b108fe1a6c35087070592006c07a8e0d0516327c1d983a31b3e077a164c3a10732003455d8e0c857f3a5c022427f9c7a1a720bec17d057d094e358800f04fe0dc42e48252858f0fbc1f9859284ff003c1648307063e003c1648307058e035435889a704fe012c0228635075e0e4c6ad43af8d620b2406a82c704fe003c1838045035e0e4e1928ccb099637a469a427f801e1ac406a83071c460e4c7eb827f0a2a39cc41683c518260a244d283af1bd10f1600783070932128c7fe832f07a2125a13fc6b10e0e131c57f8de904fe0ebe1d784ac8727105c1c981010e0e131c1928aff04fe12b2164c2c90842107c1e643938a2a39cc08041a78356069c2ca434f8a5a14cc34d43178a4e14a434d42c781aa1ac4007804f174a0fbc1f985930b9e3cb418b40d581aa02a400782c70aa23ab216ccc2912490b263588f86858f0354054800f058e170c75642c781aa02a400786b104a713ac7c341c19952259206ac6b1001e07041b880d50ce2094c07a8cdf057612bc1d6849c85771ac407a834f19bd05f60be8932853330dc19581df806e0aea0bec959089a250a06ac00f0382172435884eb01aa188c1918593095e0d7456440d583820dc406a800f0b920e6c16482d901e61ac46ab82c7072612bc0ef8045064a164c5ad859717821724550857102fa193c34e41c18d62003c0e082990ce2155402480f519be12bc1e28413093b136c089884a8827070435882990ce2003c2aa804901ea12bc66f83c51b7110262cc820f03ea2f021eac26f10490a660e0804f01aa003c1ea82c505320fb419183e91ab50a6606a81c11e5a003c14c86b1094a12bc4c180ed01ea00ec024849d06720d7419743d581aa07043588f2d009e01344d382ec85333cb435883071c460f5402441c18d6207043388413053203d41a7cfe910210b1e3588d572099070606a800f03820b241638f668383003c0e0841f08423f5a0e0c0d50d62289400786b11aae035426284c1038212bc25483c5186e0ecc7cb832508120d3a262c1c101aa003c1cd81af098a13ae20f8421082d131607986b1001e355c82684af064a39da1cdc1010082271c2ca41c1801e07042a8839a838303540e0800e898306c431a42818bd2261436d41c1860e0c7c18381c10d62388c4d38281095e3f5c192834f0362) (ReplayFast.packedGroup 6 0x5840218067009a106484083f101322e745868cde8133010c033841902c22ffc1f889f100821ab4245846b013207146ab8ea4898b15fc254c907123635c445243f188321ab41f883e904ba301a245c3611d0911ae356848b109910461988426866711ac43e8463110509d6356848b2059077620c86ad024e048c25189f082c319f447380430832010403386ad0576133460386ef02c209d4319870303ba104213ac04300ce010420c82bb099a301c3568275098a03cc19984a8899b0b7c208416180ce01040218c071b0e18cc26280f30d5a1bbc20c8160898b21944e489f084f312b424542758de61bbc310871a829f0b8c65980050241010e75d804300ce053c78e827904ab1bec12a414f84ea053c021849505b60bfc374449d948a0b6c6c38632892f24bc6c389b705c63e2213ac67d04e9121603f8e8a84eb09d447343cd82a6311c1264275829e0b6c17f8ea4843719dc10d84ae829f010c13a8495029e17fc4b743b3803e40920a7c04304ea125446e890b0082019c31d82890766088c2d9822f045a231444588a903ae0a8c4c3807f03ea053c4d28ac08767010c13a83b311b9086e07a81c480b3184402c8993043619021d9c495128225fc78688c50546075c31d89691216255c1d985ab0b4222a40a9800303ea01dc132888b1de6024424b80550e760af43ab43b387660f16400875a876723147a38200851318cc2628bea84eb09d433e892f0bfe239a13acf090c76010c2968ea5008625fc4be82a303ae260434887d9136619f47cf421b8be21c72021c04100ce1ab402186fb0dde29241658fe48313075404d821a8087062402188f4831319f402188e6815b19c4275404380ce010435683cd00ce01040c482bd05be2ffc84085510dca010c6f680ad076609d41e28ea512ae0a2449843c5805212146ff8149099a042466f80b10a850ece3568f2d1aad0b8609c887a815b171c05642899282242c46e88c50172222a0c4c189083e1ab403386f30c5601047fd8f6e83131ab403386f30c561bbc0208f6f01e6058625486c705110106204806702c2106400789970d5a012c31680a915ba06b41e286eb163a0b84169804f076606242218f010d2611f434b839b004e19cc2a88041104e3c0c77b4161809e1024007862d00ce1ab456e81ad009602a41e28161163a3ab2204cebb093a102447a45098aa22b6224ecf09093a3aea282c9a51c21136e118898a84f309e424a440989b614142048f3a8a0f0ffc39645058cfa136e4738931093b3a94204c1d7054612721e2c0090aaa166c183c41f064a263a0b0c5511c0d019e284850b00ce05840548b28847b170c2a8810082c3019c0b0421790422ca20b0c50b1075019e356806702c2003c3808dd282c3019c2828161042e125411e8eba842f019c33e8216847b1bec169829d2006307a10bc67b1e3a3aea0b0c0671baa3aea033c5090d5a019c3148161001e3eac37e85c9035a06a451e859906020e1c553416180ce05842fe8eba82c314140b0850700ce3aec16e90031bb505860338bff0b821544284850b0736368475d406d81522052033c409047a003c316850b0a12141435685c30aa231e410b839b0b2a37cc0b281610dea324c2a78f37070a0e0433b83070676336c036807100ce09cc7d280d9021a136a11ec40901523efc20480a911cd085e007862d0152142c28485050d5a170c2a8852718f20e6c1e28f371be6107c11e8571042e1bd433b8dcf0e6a3f1a204c4090a0a14ac24a82dd0a9e126c5ff81d70d5a19dc5668c3a8a571024295852d8cfa2622295d0090cfa25f42828409093625fc47e892d100a3f043488ebb04623d6446886e71cad102624d840911ea126c2048f088a4f15442e281010a9e0d4c74744098c5a0b740eb8ae90a9e1c6c02a80f50811141e752849489ef0e4449744f38d0e24c2278c925125e2444561892c8997254c4948917192a24e2251c4a3095d131635682df0de513061708e74895b17142a8821689470fa43bc449d8d5a35b224ccb3f160d125e09c822f1b4d10fe2a88e3a8873075c47a44139dba33a45f644099c76155402343eb9922198a1bac0970437093c10d42558d5a0952120c34506ea09021f0c2bd1b8d0f7601480d6875f09945ec43998a0a1ab40278361075e39ac1cc402f8ad200ba0dcc55503710f360ff8a4505b6076c3158d6b10410ece5b683b3031200dc43743c58a12142c18b43af8c56417a1ccc98f14ba3bf2172c005000e002a020cf4305ca01043fd43938f5635c21c1c6ad0a1229221b8c6811f410cb63778feb06290ca61a58328838317240e04329962a08cc563431786c60402176c36f1926055c01c833c8593058c12d87e90fad0a66383869a85171c1c1f0423d86460c9408041f39caa209a0f7c8e911ce232c6bd887683bf08f447e40198036006402386350b3102a635881830152142c16f801f1a26351437a81dd81e60b7c285804d0d620a340eb8299051102a60c1800f0152172437e8fdb14ce07063108c8e8153060c0ee80a905b62b340c181dd01520b6c0ed81ff0d62003c0e0828b0a12208472886951be507060ee80a903fe060c00781c10a122084316804702ca15542ca41dd83061ac40078701059630bc6898df31ea902a60c182c9001e02a42e185090d62081c16e8df30dea3ab2054c18305921424054800505ba))) (q (q (ReplayFast.packedGroup 6 0xc7419b8339000e165c014803b02ce296c12881d51e72026c20f881b014e119e0958a1e8137026c2334409881223541288adf0f9504f604d813d08cf020c06b441f866e121a078c1d5014203c450f80751e0a02041e7803a881305842e485510712165c31281ff02cd0e261c4864f19e50fc62a885c9063a15c42fb87ca87db1a6c3888a5b11aa1a84570895b04c6240c16089f91142183c1f5c6db07d31fbc3ac8dd6876736dc2a885f5150a07c420b83b3020200141ac8625034e0faa1d9c41d0146333422143b18b2a198c0d38166863f29dc160831f0fdd0eb646a84e311a50e667c986da8727024422c8d84861b2d8c1868c8c871f058c4ed4135897204d21c1cda312610dde430894d12b212cc499436d8cce245c234888286b71aac1ad43618d561c1c1adc6cd0d960a943fb41cf8b9e1a72063cd6502c6392c2e780c7039d06563558b8283270f3c26a415d832a064c0e1815c86870b541cd431786a60cdc1ce43118076287452b42eb8ce619d419742bb80fe071a154c933128625342598a828517249422b89268513144400f851484fb0f4c26a422b803e08aa13cc2a9062200ea13ac17b0b2d09761548e81007508de2a885c50ae1045e2db81b7022e1d343a5874f0f5229c43e1855b140a0db432541ab84aa15c402781ab046e197a12ac571180219a411bc38f1921081e382800081bf08b44e0857e810f05bc0148207124624d428c82f10686037c35480870aa2170c2b9815509d6269433b81e90da1037e1a185bd0806037c3ce879f0eea2eac11b40df8806146459e852518ce04bc09c888f04d22d8c23e88e101be03741168077011a1c9c21342379ae20ddc307834518f218444b64227855a1c24366421b8e0e1b3436584cf19d1081e49189350896119c234846112ee223c4ad826913f5077628c8429129e319c25b8b22831f0d1450240418aa219da015c4dd003e01045ff802b12ee25d44b78613161638043f78957167e24c40c7859d03ba25fc23284610a06222c48f820712d22c1c11388a883bb063c498801f12ee25bc26e8b0b0fde2cfc3c48e0103ba086a113c47b0046057c1a2858484371674498896f123e16a42de896911521a2c10d88c4831f24c400f897712de137458587ef167e38044ab8227089625fc23284610a06222c48f8207045625a45838aed031e22a2113c01f12ee25bc26e8b0b0fe61e843f88bab0fde2cfc3c48e010c26089c48f81dd8d16231415681dd12d22c1c454815304be07d43398e9083bb237426e801f0aa217141038a2312823fdc2158d7b068a222c2cc81dd02cd089e4ab896f08062cf432084b10bd63ac447a402ba0122ffc020802b1c023aea015cebb17fe010433e8ea5005616742dd89891136086e12f821a8057007c0208bff0cfa24d426e8b0b0fe61e843f88bab0fde28bc61c885512523a94246802b1222089c348897f040e3baa113c8d1044608dc11a887d1136008c2ee87b10437154415686a916322a5474a900517b2327c33a8f40840f15442e280ff803e081a015c46d08062d7c320852301fe17c40154041808240244b74041808225d446f890d0462007c4bc82c118a501060208f0a840f140c1ac81ae83bb0994748404197fe007c84087190a52307424d401f8082007c0548f2a8083010400f84f501520a2c47b40f782aa15ca05cc5c719e5007e05c801f01ee0774533896e83bb007c05c863b1d760e0c02084f503ba406200fc0f708122fac05c801f11e9071616d86ee81ef3adc05c8eb9038a102402084f501ee081c80c84ff1651081e8408bfe83bb010427a86ad0dde131c4f983ed1dca09f457f40f7838a0104263840909ea1ab41c180f7000a2bfc51a84a713760caa0e2c04109ea1ab437784c702463c144dd89e881ef010427a83830d5a1bbc33e8f8a81eb3d5c62240c98aa23a3a05cc0410df23aea04cc6291f9d01b62258c711909019e00383168087173c5814041808601040548f448083010c00780670d5a1bd43778a490082048c03685c30aa232e44368227005a2a02036c06d0085010604c8043001e019c35686f51492010404ec23d040d0266021800f00ce2c7435686f514921bbc2c789c90b1a0774091869b0946107c1b18381013212b44d282268133010c054834500ce2ac435686f50dde003c58e89c903ba0b8c2c6869b0896048c2518a49083e0d8c65288e7057a183c5e288ed11d223cc47188cb11de21dc2f68091017210bc458878b185a2eac53488948087026447a809900860104033809d1d7603240e28bfe8193076c5228beb093a31946cb409d9d7602644ab80430082019c12a82eb12de09d404e848b12d2184406483ad076237a44258efc81931064356848b12d20fc422089f1009a25bc48584af04ba086c07a8171180e19cc5ce80c70192404448f802f0b5203dc45480f3872615fa04ec04308321ab4033804101320bac5f582bb051203cc73987e1095e27c42208505166e027413c42eb8dee0eca13ac4f312c105862a885c10b25026675d8067008605845ff8099038a01340208275152239c4530427580ce010c0b08bff0132071478e836105d61ab420c8e5906aa0fa41ad843b04ea12947538a431bee093c7524361809a10641b08399075a2a420e2c4190d5a29140ed83ed043502665ff8f1d02c2010c033809916ee3d0c603409997fe) (ReplayFast.packedGroup 6 0x7545ec427d8d4e38d41138a3f04f90a8613481d516c6323408e82ce853f154463c8293969e165a141c2ad0bee1c343664253879e3dec26a414599ea013463185450a9a04340a2423b9696367c65141f9924611bc4b9896d115a090c0d384b3126907be12d8c5683bb0ea430e85e8835b136c2368690834f16a4201801d027214943ce874f14dd05f627188ea82e325e4271894c82cf00c456f8eac8247048c4464165857a2d9a0a6c243027200746c74123921a048c46f413d9206228409e888282972204480889f027b090c4dc412392f23b543b48a7681e3164c32a83a081cf155418e8d2c81cb12cc47540d5911a243446f893312f2253409c846509c62e2c71040b192761a1c49240af89662e2a051ca4d01371fbc3c481ee80cf00c475640539f2623e2018c5510b9200c400480530e22028c52d825103aa0b2404d8c790a12372c1af831d06ba059424380290ae2019c09e86068137014c38880310c9e026a051c03101ca0d7c01880e5063a2c6402985510b9215c4327850902ce012c3038aa10e0a1bf41a280af0e222774058872f04d207b40f88a230296028c06a8f44814732142698f4b022a038405140e58aa217240b0838900bd02c602987110b9200c405784870d2e321437e8705001215444ee8b190ae2017c01486070bf2193c0418fad0a12059c0258a230162041406b866f025e0c1c1bb8c6707e2147c1498798815f0cdc1a98b1900bd028643f8939163e23fa029c55100621724581905900be0c9c34e831d1542079c33b85710c0e17dc0f6835d064a0d4c1a2869b0896205c53d848700a6165431086250ca2019c0728f4b014202ba072c4c91ffd02be4a68683124d0286307848d0d66039c14182bd047613b44f0405380621724581905900be0d4c53d869b102e121c2a8869d063a2a842b886070bee07b40f88345089627740b38591035a02841a785370a821bc408a80e100a6094c7a580a38476028c469889f1202245444082c11709028e276842b0f0e1e243b587ef0926028c53b88d10976237a051c90d097623f2029c8f91196014c3f78399149e1b5c43b88e511d22e1444a40538f1221dc4728a0511d100c62a885c9082e07647b080530062416434d805f015e11fc1c08c77014502be1f183630142059c10640a38b92154420b81d91ec200c482c805f068a1a7434d844b14f6014c76589dd090e2c6c01d838106ae0e1c55081ed014200140b380e51512028c0968127174e3d12051c66d0842385407840a1834e2a9a02fc5511a560582018c0530aa2172420b81d91ec23b2c4ee87050e22028433b806900de017c303803b0ae20cec1e480a30762188c31283630061028e0ec8a5b04a2121c0fb81051a1e0ae202fc7110e0a17242a884170142076433b842106ee014c37e8c6700de3d844ee803700be05842cb8409014e183c312864f02ce15c46878a1f177e0cf415e906111f21b7c3f987a10a3e23dc34188fd027221f202fc7110e0a17242a884170142076433b842109a6014c37e807300de01a47b089dd068a028c0578591020a052c75581150542017c0fc825101e10416134815b059e0f7202fc4d30aa2052c755811503da336c243805f02ca03c647380f112f2243c4ad88e1128a077444740f18d0605f2051c3450e221c142e48551082e02840ec867708420ddc02986fd18ce01cc03780691ec20134025836320c23aac051816714b609446878a1f070207dc15e8237051e17ac47c86dd0fde1fb43c487df08561adc4a140a38e224184755870506ee134c37e8c670aa217244ee859513ae193c2fa857107020fb439781ed022a385409788cb0a3e1e743cc878913ea077c53b8f4a81431c4437e870500a615442e4841703b23d8433680a3009a012c07880e5025a023409380a102ce16542cb860f0c9e0d8c2b8814d0702239c35983ed0c9a2bac3f78789196e23a2078c0a30096013433686fd0e0a014c2a885c9082e07647b08ecb0c0e00ec2b8833b07860d8c2cb81671a1e03c435940a380a615442e4841703b23d8476589dd014e02bc0518607007615c419d8f37131a013c0e540af8b2a08343128004814f0584311823c814717242a88417010219b437e870500a60764051825104d202bc03a80e901d61aca051c591010200dc33686fd0e0a15440ec85c91d96277466d81f7053e04145e380750146418402f80af035a3ee2051c55106c6160c19184a70d65014e2e48551082e0764542841d00a6028c080800507361f541ac81a7014e17dc303808101de0c0437e81230d2e10ec0fb810500e9048e2e480ef01022bc40bc81d9024605c47a2814d85420a0a091c41d00ea110c075851281df1c4481440a78cc619843888c90814710742e48551150a07647b08ecb13ba012c05181cb014e048c096876d19223992029c5c90aa2105c20e89dd0b2a165c30786210c4a398405189d7024604b4303857101de0cc4029412d83b203947a6412389fa11dc22140ef8aa217242b88359150a05e40ec8f611d96277464888970e0a03bc1d9872e81df028c0ec8697086e0cf401b814d025a03bc78740538146154420e8b9f02f2076415e82e70256048c3558253088601d4225847706ee1f2c03b8f4b0db61fbc3f987830f42109c47e892710fa04e402940a7814616440b384671d0d026e2a885c90ae218943118cf31d96)) (q (ReplayFast.packedGroup 6 0x4472f8005000e029c005809d027616a408d8efb1975046e0028007014e002c04e813b0022397c00f885b17b604663c589b315ad042e66280db800e001400d823d1fb1004600280070036201c0088015847a36ea008c0db000a001c40380110f22176c6dd4011802211dc6788007000a201c007885b096600546e8813b08fa372423c8f8f014e002c0528233034e018411787fd038e378a06dc0db002a3744008847719e211f46e484791f1e001c0028807014e002c052809d0276003c42d84b302322dfc11981a70216018208cc007000a201c06d80a7001a19fc085cd810715036e0088005000e201c34c8697013a036c3c88b031bc5027600280070036027206dc0db00c2088c008847719e211f46e484791f1e001c0028807014e002c052813b001e2d540d340db800a001c1318d4e8113095c03ec2d1043d00560038005002a35040904015802211f46e48007000a201c43287c113ae331403e847719e2029c00584791f1e100c052801504ae096c0308b7f027206dc00e85bd152e1cfc39e8bab0eee1d943ce8ae506f6207c66e852307760a4408c4011800e001406d808900220366410878c8113001c00280db100e022434f4011800e001406d88070022022637a838a8023001c00288070022099c6f14011844607fc00380050036219422380db09f633c4053800b03da0184604841910b6201c25984dd0cea19b4052800d16fe06dc11787fd05fa09cc04480d9025e004408540898cda0224088810f0d9d042e097814902360bec0858d6885fb07b40308005000e029c00581b70036219422380db09f633c4604841910b6201c25984dd0cda02945a88dc90272147c3d2872519ba0bf415e8b29051e015440e86ce845f00140038c5483db001c002880701b61c0451c8de281b7001c0028c090832006c4328447100e144c06d80611a66378a06dc007000a219440387c101b6059e3ff89d71bc5036e06d8007000a302420c801b10ca111c289880705320e2a06dccbb000a001c053800b0c26006c432844709ba2cbc3f78b3f0b3a036c7d085c3045d036e00380051a95029e18281431ba2397c0038005003600340f68f8f01b6059c0308cf1014a201c05384831b92347465d801f10b612cc17240a7800e0014403801b001a07b47c780db19e2177c0b3806102863744052882b0742029c1fb800f15c2216c65d84b30c8a3882182c1ed1f1e177c00380050036003406d88650f82275423c800f088e2b8428942e589be2c8a0f6c007000a201c0f68dba845f15fc09d41ed800e0014403836b02ce050c00d800d014e174c06e8cc520d60e2c2e987050bee070419e83c90072225a0e0c5710af219ac34e81ed0d99059e1728007000a00340a18dd102ce070409d801f10b602942ce85df1f1e08bc72f834b0b0234043d980910e6637245ed830519e108be0b385d300663ab20b3c7c1000e0014006822f0e260374662826302ce0b942ef85d31f1e0e1c72f8b51165210f40f943878276167465d80a5000e00141a585810f661ccc70b80170ec50d8e1948dc8869f385c69b878a85cb03744ee8cc4845f1784503414390ca1f044eb863081bb001c0028d4c81b711fc06d40a59ede112c00380050036003443287c1100e029472f844d089e114c6788f8f1b92036c005822f01ba411c09781430d9231640ad80611ba2003c14d8b7f036e216c65d822d09da0b0453b8c8105f508be00280071ede201c0528e5f08a637241348de2843b13b459540db8bbe33da052c007000a3dbc05282e501b603bc2e98dba81b7001c22580051ede302420c8a6319e2144c23086fd05623e3a052c21d000e112c0028f6f1812106433a866d14c6036c00d800d10ca1f0431d822f069e33c4289846108ca3e3c6e4815f13aa35fc13780a504d21a5409d8b7f00c2374466281b702e6037c3a5860f133e0f84376434f88963dbc1a780611a62378a1a7c007089600147b78c0914c613e4117821d0cea13741a78f8f08d237240528b2b1ba10d3e003844b000a3dbc53184f90c261374432801b001a1f044ea813b0db21fc45d5834f0d3617642f1879516fe17b416b434f8d2a14cc1d0422f88963dbc34f822f0e0e0e2a117c007089600147b78c090832298c006886519e2144c2328bf119b2372210ec007089600147b78c09083219d453188650f82088c34f821d1ba208bc678851308c22fc47c78061177208b45bf422f84463dbc2258007000a003443287150a6a018406e822f1b91036e2258007000a006c006859d070e04ec06d8beb0b5a169c1b140db870e04ec2ce844b000e001400d800d10ca0e24005859f0b5216ac7d08f8f0f22057c1d080cf05e6201c06d8dc908a6397c1a78a6287130e247c7844b000e001400d859d001a0e842078cf1070e2194570800f100e144c22684471cbd0e261c3813b0b3a112c0038005001a16c42d187911f4207bc835844b03de11741048d631b921c442378cf0870f16742258007000a006c00688650f8216641c38e5f07121f8434d83990e22195467883a108aa3e3a1ccc59d000e001400d869b047a1e54006800b003216d437f815f1f1d0e2600287c110ca001c00d844b0b3a0e1c72f8451100d0e1e26c859686c70b947c783a1081e201c2318cf0864b060c47b430792b20ddc06a42e788ea0d6422342cf8cfa26242fb8c428573) (q (ReplayFast.packedGroup 6 0x77a085c6ab0546075c0538eff0d560a8c0eb80a701b21c1c38486f50016052463380c50276127c004870504a21a5408b810b053e0af4064807300a904ee4ad894f121e223c4b684590aa22e7c49a8069096607dc591825111c1031606c87070dea052438280a705461aac0628143057a04ec7e6414981b21bd40c141438016075c15186ab00aa01946e18db08277319c09d410b9d56042c4a3888311aa305c6c4410b821622044938d1d11a504ee755813b128e220c4aa895112a636243f7874f0f1210b458b808d11aa397445081b70b6e090c0b9413b83ae042c44089271a3a234c1288efe821736243f787ed0fe61fd43c4876b0f421c94215842d011a037443e892f0e4224b466e88d11cba226a06ecdc50966268c27384930a3e0f6c07181390e8e22243b88d430699002e06c8705014e075c15180dd052a002c08581f7025f28fc042411b924e24bc46887210c2a046208bc887022e25b2085c0d90016037414a870503ae0a8c133810b147e3f2208bc93d125a236468e8952821706840ac400b81b2075c151810b03ee1a5c005410b8546075c05386ab0451002e05382a303ae127c01280dd052a02a406c87050dea1c2438386ab03ee000c12886950ade1594005867708360c9c7558c67053e0e7c2dc833f1d7e236c7c28ec681bb036437a81d705461aac0c18ce681b72c9c2b840d981b602a406c40db85461aac36686cf07a602740eb80db007638540328c0481b700d40888db081b30a8c35586cf03ae339a053c1d7054609a40fb80a9010601fc053400b8092011c022800a814f075c15186ab014d031638481ba814f37c417f40a598c6057a04ec2a30d561b343678a1d020e385203ec6f50d4e098c11382ad204638d404e807d103211fc2f2409d855a1a9c11382630dea391c044ca1d0ad63b7a03ec07d062a1bbc0868c5a80fb0b541698837063606740e64061827211bc292401b85661b3200cc5ed1255001e30882d6800b001c0028807001619f45f54015943a0a9c142401193ea2f8a006c7f70da5002e0028007014e002c432810b19e2006403080151976037466286c91ba20b0400687fd0e0e00443ca801b008639f45bf401b800e00140088795021633c400687fd0e0e219406e8cc50d92374400a8cbb00320184053800b0276050c30a8e27014a1e42008c10b19e2001c002800d0ffa1c1c00a8cbb0032018443280dd198a1b246e882c10022397c813885b1b121fbc3ac87731b92120413484ab13ca02247c7400d802a32ec00c806110ca037466286c91ba20b040028007014e002c00d86b5001a2dfc116807d013a0a7c0b6813a813b01f443280dd198a1b246e8801900c21ad40068b7f045a005465d82c10022397c0028007014e002c2ce85c30bb204ec6b98f8e80fb1ad40068b7f002a32ec00c806110ca037466286c91ba20b040028007014e002c3ca8d1116b1003606e8cc50032029c0038005001a099c33f85db1d3900560038005100e1a2c0858cf100fa11fc7c784811b92001c00288070022397c37f801b10ca33143648dd1013a2dfc19480150275027643286c9000a001c006804305e636ea03ec10b19e21bfc00c8007000a01f43c8809d198a0296133869e813b001c002800d10ca078c04e80c51b910276030809d0d5e2ca204ec0111cbe029434f869b04b616742f185cf1ba23e3c09d8091069610bc3c5878f13662f7c5358b5702fd01f6002800701b2001400380a7001601f409d85ab0022397c00c8061036e042c67886ff045a02740488dc914fa331406d8dc70f1a0af4574860f01bd036e0028007014e002c2d58d28813b01f409d801900c208b40028007014e002c2d583c5040901f600c8061000a001c053800b0022397c0858cf10dfe006c11e87950bda085c06d8cc5053631c46e481171f1d00660858cf1003201f48118cc501b628540088e5f027602742ec85db19ca35547c78b7f06c6374204ed02302d501f600c810b19e21c5434d80111cbe32ec00c810b19e21c540028007014e002c00d8d310c2601f4111826d04ae09bc5bf8dd11b92024404e8f8f065204ec11e816a823336542768c82813b1674638813b1a3215fa044c13b0022397c0028007014e002c052812e80fb1c5434f4019821633c400380050036120400c869900fa32ec0a1823d0b9e05ac68481f280fb006434c80111cbe001c002810b19e211fc7c784811b92029c00588650f8201f46e8809d02760d2c08c8a048033001c002810b19e2201c23f84810e2a21943e080190112046a00cc0a7000e001465d80190287004472f8007000a042c678847f1f1e029c00580a5027604be007885b024313b45cc411b8022001c002800d0f82284c0d18c4904da0572085c0a7000e001400d800d0a32046c7c78121025e04ec2e6815f028601843808a13021504be090811b1f1e14640538007000a006c006812f02be050c40380610e02284c6f141438242007c42d8007000a046c7c788070966120c6e480111cbe137c05288650f822c8c0b3412f800e001408d8f8f0bb215ec09080110a320a24053837116621ff2090c11b1f1e001400380a7001632ec097813b0c2a004428c8cbb000a001c053811b1f1e04bc09d8e5f09d2029400d800d02421b642ce87ef02be1e2424181431b922c5c6e8412f8b9a0062090c0111cbe32ec2748e1c8237) (ReplayFast.packedGroup 6 0x96c13d891109ee1a7c00c844b0b5219043e2851a836322dc0d8887d1efe2f020d8c929096202cc0d881a1037724947558b22836302cc494885512221e142d4879d0f3e1e943ac8bab0e4a05fc1ff8c4b011e068e148872c80c3043405484d300161aac25884dd00c222dc42a88fd1252249c27084e309ca137c49a8925176a1bbc7c581a11a4600cc525860f057a244443e892f125a16a40de879f0f4a2eac39285070522312a030c4dd021a02a4269800b0d5612c40dd8bb5038a1bbc30781b105be00141eb862b136e01843de868b18d501860d081a31a4601843c0879b02671a2c03dc8c310e622f445981bd11690186809868b109223044618873117a22ec45988b50b52100c2728aab00c21e743cf873d167e2eac5b08507026601ec1b98426837702a4269800b03763dda0dec40300c106ee05484d3001605ec27187bc834706842258d2106d906862f18a10821b02a4269800b154604340bdc68b1175043605484d300162a8c3de80a909a6002c551870918620f4c14e8e4f059604342718f76821b2a8c0bd80a90962134c0058709143630c41e9829d1c9e0af416582c504da1354086831b039206843f784a11eed068623287890d16404c58b88c9118632f456588b90dbe11e43f988b50f42325a0bdcaa30152134c005817b030f1a2c439417b954602a4269800b0e12286c61883d3053a393c15e82cb04da1354086831b03922e5c78d8c9b18ce05ec3f7818703461e2c4d981a109422b5c4b941a397b6068636e8922830f1b744a2417b80161e243458169916a325445c4147926a24a449384f70779049e1e8866f1b2615bc0f9404f8ae217ac1288153009607546fb815514b641640558045086a10ec0078bd1065e1ae41d283c7181a0ed437e804f0d6605a410c82bd1e96351c093868318660a02093cf230501012e0ea82511bee012c09381691c59030e0ea8f3d028e37dc0618ba2828f1544550857307a2364a0a0c47d0d32170c007869303aa157c74d836519de37dc02281550ada10d421d832f1d92051c0bd82d1028105ee71686bf0631051e79c8146828307541628e69059a0eac72986b319d20ba2080c45f020204a620d841d00890426366853d0da10406084845f0282112c2228441025204045ff416386663ca2080c5510b8a0b1c080414188be0d64084c473111624c4234891e8197061c13a4085806e00d415580831d2a1832024c08500920ab412f81c90e1a2944504810d0281012612f80850212012415680cb0d7205ec74a81f70cea058a0bdc0850092020c50e8bfe82c719dc0eb8f12825f39cc2c99011035d032e12f808502120ab409780cb03aa058c72e8e630f6e093406087e9030e0c6a097c2ad003e38d41e9812f02223a5451f412f807613540e1826a819701240d180ca821319cc2aa82bb1519032e04280cb0342054c30483d3021219ac52a40cb855a097c0fe81f5010619bc52a83d30076070c0cb80cb06350426156825f0342054c084860907a6016a042c2ad04be04bc04281d9151a07d404081a100760f4c02d81ba821304240ef8313037a05ec2ca820d0c69077e08e82ef0735042618d831502f61f1c2ca4085825e0ab412f80851d2a36fc52a83d304ba04345048a3e810b04bc15680851cb604240ef8a090b8e28fa0efc2ad04be2954335866f1b7e2f640428a3f1e7228220ddc04902a63c4a097c049025e068e2e38bfe825f1c3437d81bb025e077c33981d503b2068c73981af009a0b1c40941df8d7201240208bfe825f097c3388675083a2f640978a8c837706ec35c870f0e1a1bec02482ad04be17ac0e381df0aa22f620efcb1902a619cc0eb81d503b2068c0ef83371e6e06ba0efc6750ce6013419182c706ba263c2c982eb18ce23d43078337004e065c0da8edb1f621fbc3f88789175619f463d84f70c8d071e51f904b0c1106ee024860117fd068e33981d91fad01262e780478e12284a022c0450092011c00241958c4a188c002416d83a213620b5c70113d5059e2fb8a6c82cb23f434588b30d06243400588e282bb143c286800482b3098415683148293176c6c1407d80fa284a0a1c4ed1fc503d609d86a71c7213ec07a88191e863fcc2a4413b8d560d6c50e84d1054e1b3a08bc4ed1b1503662de875114dd031637f869a816311dc14c40a78c2224ba035cf430dda0fcc377400b818a042c0a4806b01b21c1c0538eab0dea02c42bd8c670546075c24f802500161c1438480e900ca28740fb829504a21a5434b84b109aa0f2c1e783a31fba3d242dc88db1d8e1fbc3f98789167e1e8439884ca80d7029c15181d7093e00940a4800b01b21c1c20e8e23021603a40358065143a07dc00182950d2a1a5c2b384d507960e8c749410b83ae0652058c1490016036438286f50e121c1c05381d705461aac058841d1c4603142a88907110e25b4496895312923e6c09c84650966138c28f879b0f321dac4fa84930dc203840b240c583ae029c15186ab0452052406c870703ae0a8c3558db1007200d426a84128163031449e80b1014e21fc06c870911fe052449b8705127e1c1c49c86f518ce002c0eb82a30d56127c2a8889d1d5624945cf84b300e602845b387a5057a3c1a062c0d90e0e1bd40a48c6700161c2405381d705461aac062813b021624044838551173e01cc0348b6703ee0af41288d8913be))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc2d4887d001e249c49484f70272078449a86a70dea21f447e8929027224bc42a80dd037a148c25c84b509ca138439640dd925e23443cf8bab0c8217ac47380dd0d9507862718850839b24b4011891100ba3c844688191124a155c01988fd126a30cc406419190fa244479088d108520d2c502878b13662b5c49785f70e0a155c6b188e706c2121a02ec0231e4223442ed892d04e22c24492834b0bb609c4584892518ae2fec6c08f5d0896120437a88fd014e24a40c88934804723442ed82670f62054c62b8023004e017406881fc8047099c62b81530bb61ec4468800f1772008c1ca8925039a15e43398d93093e18041478933004621f40a982670bb6249c62b9015072a24a41bb8579072617ac3c387df0d6d01760a982670bb6009c02e8ce90c02405c242883e80bb05e44928911001e249c496805d03c20d9c494893517b6277c10a405d82f22494488892d125e029c02e8ad7053631f44d9893511fa1fc453f421790fa23f4494813904b21c5c3b3801f0f42249c1bb8a82841b0b04628821d0c1e335c49241f391a208cc0f141ed8252355a0f1c8d110fa249416c8b390725077e18b8353082a0f9c63c41cd8bb61ec462b8575072a009a0d4c31b035207320e3c18311cd070e2e7838c837f176418841b98e662f6c49441b194d62d046b04185857a088c0c241a38e0e40c20c3c5c304fe27920c0c2ad02aa1b4425889a50a36319c094804082ff10ac21784df106104de0de85bd0f3a1d3c5ee4133819e2322086c4830046178c777871f0012213c026836902bd038e7c080cf801623e2063c7070dea24a42718934817b133c0e340958dea377a03cc0a90962134c355800b021a008438286f50d8e01e445b88c3117a22ec45988c909c602543cd87990ed627d42498a7701c222bc0ed8287057a29043704095967a22d46bf8b4710e501e6345807881270d0436d407980ae02a426980210dea1c1408684b110aa23f44948927125e24d4271807904e212f423e8b09122213dc62b8d650b3a24ac49686150c3e148436c8131026e1fc45d584c30e5901e649480a9124e134c01086f5126a1c14497810d11fa015c36386ab096201e443e892909c621543c28ab308f210041fd80cf11a20b04710831f0fea023c39281a3189501e6054892711fa1e6c3cc876b13ea388446881db0ec1015e05484d300421b1c37a810d00161aac2588c6700ae3aac7c080930d1623f44948927124a21f4591813900f22342049ceab116e21cc45e88bb116622e468e8139115e01e628f81db0f361e643b589f50ec1015e05484d300421bd46338705021a002c258827100ae22dc46188bd117622cc45c88c9089a01847108d611b1222bc65e82bd189901863f787f30f121e842168b110a3e023442b88b480af018405484d300421bd4086868b11fa249c468892500ae24d2030c0a909a6008437a8c670e0a043425881db037e35fc030868b125e070c496406184e2031a02bc2250439008605484d3001601e43de8079015212c4269800b021a018409980570bc2074c0b780931bca02a4269800b203a305405484d300162aac755863b09621a2c43988bb1a3a02441c9813911921e1c3c7878915c21dac3a1879d090e02f428e836b00421cac3be848f07720ea420240938152134c7ae813280f302a425884d300160434030813300ae17840e9816f116e23f449388d11eba2494112892910aa3aac43e8721162e04e43c3878f0f121a6c3b5874317be1e7424380bd00f2024c28e836b00421ca43a2897b01c60f6424840578bc2074c69180330d36112c02b88fd1252249c468887d126a2d4c71040578bc21a6c22580331a46068421481d30f7a40746f28faf1f020b0453b87ef0fe61d643d08dc507fa015c28f8139026221cc0bf8739012904ce05484d3001606c406e813304b63792099c0a909a6002c5fd8bc081bb06c403080a909a6002c25880dd02663c6c69187bd0d16230446188b51a3622e2099c0dd0362043405484d3001612c409981a100f71a2c46088c3116a01ec2d4879d167e218c2bf41338362018408680a909a6002c2588eab0f7a04cc05484d30016061a0bdc3f31a2a0a22099c165182903760ff81b100c2043405484d300161aac258857b0b9e073c34d8271089604cc24380dd02f62ba4377862b0512049426986ab057e0a342aa83530cea165c636818109aa37a420a8317147e1b320bdc2df05ba001431585d114920fbc1f281b91d060604554839c82cb1a2c59188b281bb02a47c0817b0f7a059453b87ef0fda1fcc3c4876b0f42028406e842a826702a426981cf04e206c4030810d00161aac25881a103923e0409982c1203904ce36e87f30f4204ca0e4ca4b03760b7c16e80048377292c0e441b180c2043405484d30d5612c447e8929124e24bc0dd81b10b9e073c34d825b04e2234424387850f3227d4710893514963e2c0e4c6ef1be6143c00241c39222249c4948925190a350c5b98abc836324b403084b10362070c46841b18152134c0058061021a23f449681b1057a029c49781bb122216a435584b1058224d43778ae907e634541448d230f0a1ebc3ce41bb925212c478d8dfb034221f475588d1164624920d8c0a7125e249c49484b1038623440d883a907f607244888f1b034206ec43e41c98b520d241ef8ada8387029c49789291bf6) (ReplayFast.packedGroup 6 0x24d4494863b124e051c2718b48817b18ec0038935126200142e18a171252156430988550e12210450d8cab1936249c44d8911072221f433384e30b7a2c2c3f787ed0fe61dd43dc87a10f2e0e9c09a8334800f24c40028701017a15442e18a131e421a9c00381bb14960d0a003c0051262001c01040bd803e3ab45e086a704fa0a6c13182ad1c6a02f411340218e02170c0c38a131e421a9c40c4007803e249c4988701000a17346d28ca502d61a74494822303c50016498800f124e0084002800701ba24a408d81b1126a073423c8483018e05ac16885d902f63ab20e6c70120461a6c2ec8bc083630374494892d0042226c002892f0b56003c493817589c6387a08dc931000e03744948005001e249c488811b125e24b43848701126624d43d384e319da1efa08dc931125a0084002892f113616ac4d08931000a0084496800f124e24bc053800701ba24a41c8811b0d3a17942ac869f0896244444d85ab0f5a1ecc3da8b3f0f72278c39987550f860e9c5ed87a7124a326c43e801d18821dbc346823f02e905260468a2111cd046e488889b0b56088c137887d003a045e4df8b0681bb24b4010889b000a24bc2d580a7001e249c38a80dd126a045c0a4871504c6046c23f869e8237037449a800f124e34cc49284ed000a24bc49689110ebe304443e41178e2a3c8475682631a661a9449281b11221037638a892d0042226c002892f0b56355443e80dd1e423ab41318d311a661a942258117124a24443d9832906961ccc7e9842f05a2383a06ec7150d4e01f440c8bc0800f24c4002892f0042226c49688fd01ba2344583822d0f6a2cfc5ef87c30066080449a82bd11ce1abc00386ff188a0b6414d8bc102763c82003c92f11fa06dc49685ab014e2de449986f5000e05ea06ec9310042226c002892f11fa06dc49685ab014e037449981ef16f10376498800511fa037408d892d0042226c49785ab0dea073400381ef99d61f0a003c92f036e16ac05380070c92006427b81e188f2329a0e6c6a70dea046c00281cd11cd05ee35386f502f61bba0e6c2db038a05ee0bd86ec829305245e041b98d4e1bfc622847709f60b8c34f84ef0422271c223411b8dfe24b4010889b000a24bc2d5811b000e1f0c59f811714762f040d0c1491e41046e37f8005125e17bc00c814912650376010889b000a24bc47e81b7125a16ac053800f124e24d408d87c30fde001c5bc8b0b0bd624cc27180dc82370014497802111361264496411788fe11dc27840dd92520d8447340058042003c493892d000a1c1437e87130e223c847568935186623f449483770ba6138c5de87ef0fe61d643d0803314b609440ea844b0a3e37dc09c808d10fa04640bc89248067226c6eb88d0800b001434d85d3011d00160078927125a001423b8929022e0264019893509c603744d987f1177903760028117013200cc49a80211136037448886851259045e0028477125211f443e8021113624b406e89110b62112c00788d10466045c5628b150afe24d430780331e423ab41bb8e4311fa04e408d875d0402239c15e8ae882371d043d0851f0a4a13746a98240822f008444d800508fa21f44688233125a0374488801d0b6226fa002c0dd1222008444d800f124e24b4492834b000a23441948b1510fa1ecc24081b8800b003c493844b124a008444d892d01ba24442d8834b022e24d404c8005125233fc5ed40999e423ab42e99058800b18ec35384ff01320014280849681bb112c31d8021001e249c496847f090611e42ef8929004a249426f80c720b227ac5e08f210bee037449a86a715ea400424b8af7164a044c2a984d5155a102c6d440dd925221f447e81391e422f042fb885107ee239c44b86ab1bb1031e43e81f311350086010808f9d5a01765e080238016239a010c00f124e24b4010827b03de008c497808f1ee20172047c44b08fe1bfc23b8911126a0484492405d91fa24b4011892f004207bc225827b001e249c494805d0dea031c49a8b0b0fe61fd43d08725011e387c45b85a9211e3f2c01f887c811f09ec37a893504b6176c7bc82b9079a20fc48880630b522fd202ec929004624bc01081ef0896096c2ed892d001e3c84499837702a63de415c85ef049a20fc147807f00c61adc43e8a1f0fc61f943f38139057a2cfc3d087251342149431f82f8804700840f7844b04f6096c2ed800f124e24b438286fd0e261c447908377126a23f44948f790572138c41f8bbd00fe1fcc3a4887c8043023c2ab805d00463c8404787051e360ac42fb88d10bb6003c49388fd004211fc20786a50cd2062c0a2402190fa249438289291c8a24d4473802115e9023e02e8d7f00463c8445b805d125e037447e8191023624a44688225125a029c007892710aa21f4755813903421bd40638f81165e0c7c16088e70fda023c23886ab00f21ee41478291074e1b4439685eb03b9064638381498276239a08dc0231e42017406e88fd116e23440078927023609c425584bd021a1bd4063808d063e24d208dc0231e42017406e892911a222dc47e8225001e249c43e8095124a068437a80c716563e0204ac4df1c8a2c8c49a84b111ce1a9c04a40dd925a003c136870919c205245dc84ab1d5624d408d892480bb008c79085db125a244402e8191124a073405380b11252199c06e87091891037647e8911125a)) (q (ReplayFast.packedGroup 6 0x143478bff0aa2310c75285c702a6239c0eb810b00060ebc77940f185e2006400280090d1e2ffc6218ea50daa039e38c8006801300146218ea50012031e15188e6801300146218009011f1aac4734009800a1a3c5ff808f0b8e226c2e2859d003215446218ea5103223f412280bd0df224d403886d1098e1fdc26885290a72249c0aa857700260024190831d1fea110446889250582116c4c88d88817b1b3436786030fed023e002868f17fe15446218ea5012a1fdc047889b017218046748ad3000a3a94621868f17fe154405c804911fa18040a98e3111a208c400c893518720f02054c0810089023e0028c431d4a1a3c5ff8551012a1fdc04788fd0e1e016c47340958c0603da047c019000a1a3c5ff8c431d4a008c3008ce900e22b4c49a4071800a310c2f5892f0b763a9461c8b0f0f7e27d436d805f9e8e239a011c0051886019c7524019800a1a3c5ff855118863a942e085f702ce3b2c00c870b0fee1b4c1568ce9156e225a00cc005003223f47528c430d1e2ffc2a88167113609142e085f70ae2008c02f891114062e343e889f500e205843078621032a24d41df86db10fa0af40c44071800a3a94621868f17fe17dc18e801300cd017e0028ea500460754494801911fa1a3c5ff85510b82310c2fb85711d96059c31b833706222df4493804501022bdc0fb8935049e138c080887d004a04e402f805d0f121e7428f84b100cf0a54473405f83aa02040fb824f0b96165c0ca8213025a04a4336848901e21b3202ec34506b2019a011c0051252006447e868f17fe3a942a885c1188617dc0b3889b0ae23b2c468805f01ce0d14011889707621bdc307893505821b6c3f78789145e0174488863706b20a2a033c457124901762df81ac80470dfc74f4019800a1a3c5ff8ea518861c34003c09d11cd00164988005000e24bc00c80671e4100664988005000e24bc4738d770e0a172467e8cfb00161aac03c8bc10aa217dc12a8c310d9a06ac7604007803224d4498800500463c8437a86a7000e07244734007803224d40118f210d4e24c437a80051782154402e800711ce04ec038808b038a0b1c73d828881171544649869d04e6329414f82ed06ba3cda038c0231e422f0400c893512621bd4473813b1252249402e869b0896007c493800711fa3dfc13d887d012a2342011c93100e2008c7564071800a24c4038805d003224d40628477124a0a6c43e86ff20b223440488b0308fe244434e82231676063c14f407180ba006449a801f124e001c47e8005126224a4473800b03ae24cc75683770bde15447b0889b036e01c40bc815b124a24446a185bd0e4501c649888e700163ab40eb80050aa23d8400c8935087e007c1bb892900ba249c00388fd0c7621f409489251d5601c426f8b2320b22342038c87d003e002c1bb81d71252249c47e89251d56137c591821711a20a3c1288a291de607da02ec0051262170c0474019800e23f400289310c2602f43f88bab00ba170c2e7892b003229a444d405d818e24c402e8931018e001405480b1125202f43f987a1000e23f430985510116070c43e8071122211e41c789f9101a2342038c1390aa21b5431d836b08de100c0de8523096204a426e84e3124e1aa40f28a0f094a01c47b2812e811724c406380a9017a1fd4392800711fa184c44d808b11a20b041f540dd8b7a35c2045c08b113602c449488fd10fa322c66e828f057a239c3558b5c8153031c49880dd1782064400280dd1782154445b8925018e02f43fa87250fde1e243ac800711fa24c436a863b125213a409888e7015204d444d81b70472051c1a28353085610cc73b844b177e3aac0468e2311a2108c1608c9300d20bec1c28d66828f037445b800711fa02f43f787590f122f040988135113608e4498800511ce02a449380c70d5624a42a887f50e4a1b5431d8c79035e0f9c25f83370676083473b8de911a2388c01f842310fa01cc67c8cdc826b249449484e9126200146bf887d1d561dcc21588d1068a145a098c925125213a400280dd178222dc05e87f30f421fc45d587ef0f121d6400388fd0c2621544888c8507220d1c668842b0a460d1409885070b7a226c28b8d8c81bb031c0118930818f02f43f88bab0fde1d6400388fd1262184c31d80051e4224cc75685ef0aa2170c063892501ba046c43e877311a2094415c9015113624442de8b0e823709a42408cda81bb249436a88fd0e2e29ec82c887d0ee62342063c931000a3ab42e189330bde3c8405e87f117561b54003863b018e11dc23c89290e2e24446278b031135031e7908931000a3ab42e18179017a1fbc3ac800711fa296c46882f71a7d02f600388fd1262184c0028b0b0db6239c16080a911a2249c27684e3124a24a423b80bd1e423ab42e18a5a817b02c400585c31781001e31d8931000a001c49a80bd124a031c2e180dd183224a438a8a13034103764988005018e170c05e863b000e1fcc3d080dd07aa09bc63e8c851b0224cc0e3814681bb1fbc3c48931000a031c2e180bd124a18ec003893501ba3c84384884113ca27ac493844b11a21c846ca40dd90fa1fbc3c48931000a031c2e180bd124a18ec003893504c6284c66d8d810e2a112c49484e9162e10b40a48fd2818f023c49840bd9262023c498863b000e00142e18a17125202f4790893304c605e45a58667038e) (q (ReplayFast.packedGroup 6 0x7ec0fa824f1de621f449a859d0046133c26886bb1cb601a403180f0807300147528c430d1e2ffc2b5815500710036387824b03ea15ac0aa800c806700146218009125a30cc49a868f17fe03ac46888fd058200143478bff1302314200dc009125a00143478bff18863a9402e88fd003617dc30080a719d200cc02f893500e2226c0a98e3111a226041e0405f8d4e1be405e4033800a1a3c5ff8c43003617dc004892d014e0b3c02e88fd0066239c07b82bd05b6017c46884db136903de0028c431d4a1a3c5ff88e7013a00cc3538e050035039e04180f680bf00cc00f892712520174002868f17fe310c00d85f7125e287407d8ea50c0233a400482cf0bd624b442a81531c62364c468898104ca21f40b186910fa61f643e887b91756267c0ee8d5900b100ce0028c431d4a1a3c5ff801b0bee0174073401b80ba23f4004892d000a1a3c5ff8c431d4a006c04a8cf30ae2226c2d7805f029224d4081892911ce0a8c14a84b1134a0f3c493803b09c60444083861703ee015443e82bd049e28344de803282071c2c3fb88970da61034674405f800a3a943478bff003615c4621809500ba017c047800518863a94347800100721c6202fc05d11fa0014752868f17fe006c679889b125e06dc1228009125a16bc2b88c43012a1a9c09a892900be28b443e810311a234a41004103803e2f441278129064237dc04b842280bf00146218ea50d1e2ffc00d8095026a1a9c00f8009125a33cc44d85af0ae2017415e805f17a204a4190812f0845017e47e892f036e0014004892d0b5e234401ac0a701bd006e0028ea518861a3c5ff805d003600d449a814900be040a0a4caf715ea1bdc67483cf079615e40a98896825f24a447e800518863a941ba887d025e2bd46c384b109ba185a097c0051d4a0dd4004812f125904d63fb8af2825f23f4497868f025d04060028009125a310c752868f0d9a1be4080812f90fa058c1238abe820700146218ea5018e00143478bff001224b40538989125e017400d8035126a007c41f866b11fa310c75286cd0da21be4494810304a615e2081c009125a00143478bff1d4a054c44d81b7145a037c43e88d1020301fc07bc24f03ed019e12986d0806b00146218ea5006a00e63fb8066806b00146218ea500ce24a4004892d0c3600146218ea50962269449384e30db21fb43b5849301c2042c473401b800a1a3c5ff883f0ce219ac02e88fd001224b46218ea5007200d40aa82b300363b740fa81fb044601fc032806310fa03dc49a8c3301e216bc44d824d0782234207bc01f0df21352078c0f112522ad426385290a7224bc4938443124a317c4fb8d9c81e312c428c861709aa137427484a318690176002868f17fe310c75282ad00ba03c4494808f05061b34368892f0df624d407b883f020200e40aa8f5b03ea0194184828d1e110406004892d0c2a12c40028c431d4a269449384e30db21fb43b5849301c2385447340f7800a1a3c5ff8ea518860024496805d011e0a0c49782ad0d9a1bec49a861513121b440788929012a33cc2b889a511360f3c4938def09c621f40b186d904922642078c2ad10321c3c33586d3012a1fda02ec00518861a3c5ff805d01d7023c40c405d800a3a94621868f17fe180c3008def10fa002449685f7014e24bc1678a1d0bd6058c00c81530ade226c12486910fb21f444e9802516c20d145d5864107ee0e7427b4019855a3d6c0fa8f7b02063c246d7805a801300143478bff18863a9433c8551003224bc004892901e223f415680f70bd601243008a1d0c06226c2dd8135025e1f645d58777029237bc080887d004a05840b98187008a154449789290bd6012444d85bb055a180450e8603025e1f645d587770d1e040443e8173004a1f44538885d010215bc3db818100ba0d5c4938ddd01d600ac195418183020e720c3c551066e0d4c18b8181873e3c9c24483e7148d05ce4888391003a19041bd860f18450586024889b143a17ac2e2856b12223dec6278e35126905260028ea5028f075c473412f91361a3c09782611bde020c0ea81d903fa2344022856b046a2d6c3488e7312fd04d600c892f000a3a9462180f111fa03dc024889b0b761a3c5ff86030c020024494866f028e37bc3f78a2f025d03de09a80050d1e2ffc07b82371222310c75280f111fa0ab400c892f001224a42a887d10fb627d43d081470d9a1b4437d84b11bba24d45af84e3124d051e35386a9126a2edc4934135826a00147528019125e0024494868f17fe154405c889b0b76310c07888fd01ee08dc5018691046a23440ea857707220ab436686d117aa1bec6ee8129126a06046338b48826b00140478c4281ef006449780050d1e2ffc2a88ea50172226c2dd8c4301e223f41568009125203dc33786a70d5224d449384e316161fbc517812f04c22a340fa808300fe055401d8339008904be347810115c621f207bc5510172226c15686cd0da21bec1e7893501ee171419b809500760444083804503b22a34184805511cd03de1e784b1066216ec49489110722280c7b2801306420c745ea88d1046a1a443ec87db0eee1e843cb8b5f1b5a21f426e84e3124a098449384490c322db2078c019125e03dc44d81b7000a09142dd80f1126a00243478bff1d4a04bc473413183b202040fd412f8d1e075c21f817302521d444bf89ee81ef) (ReplayFast.packedGroup 6 0xc60188707001a409c00590590532284c23f8053089600cc27688ea806719ac3378f610016239436e87ef0f1200045cc88f108560d1414f40318e0e086c05e82b51439000600286830cfa1a2c000896f118625c400588f28033176c5814001800200143438ead178219f44b08007801623ba000c0050d0619f400089751e4200c42e9800700321c445e586a5081e11fc83482631b3e051200cc0050d063c8433e89750ba6277400c402384662cea00cc0191fa600143418959000e3c8433e89750062003c4a6890d00461bf47a783670562223441a894301222cec1c94023800a1a0c00c80071e4219f44ba8031001e41841834019800a1a0c4ac80071e4219f44ba8031001e25342e983f914b6416401f890d089611e437e888d12863b547a5813905521e743cc878913ea3cd46ca4007800a1a0c790867d12ea00c44b5800f0ba6248400387110e261bf44ac83771e9611840b880190046054c1268f7900ee043c3038bbd17e61fbc1989042804709440ea8a5b121a25ac45585b11bee02345f2894308fa053444640199e960014341890d1e4219f44ba8fd301aa0b040bc8a751285001e002868312423c8433e8975006225ac00785d301323f4c53d888d004e0bcc455801d0b620ca4119894301de390c18380070eb623dc100837d0d5e0af40ae86ee800f1d444d981770afe06d430783010a1a271435786268003001433e868b0bee000446287050ba6006401180330cd615cc34d869d1eba120412a81ab04de001a011c70519610066002867d0d16231460d85d30e0a17dc01182b1006a00640e988af00ae0cec02086a5081e01640c586688083001434588731172114c33e88c5117a010463586a714323ddc5ca88b280af1c1415885d30bee2fcc2b881510cd61a6c2ab86cb0d9a11fc02b8113056d00662fb80050cfa1a2c4628705004600d415885d3004a016400c8bf30ae219ac64e40598ba61c14670840f08fe051200cc02306760014345867d118a1c1460d85d30bee010433580190ae501063658c870d990066382856700322c9201ac5d30aa217d411b8a3d1b4a0e0412a80cb0332055a011c0050d1619f446280230067174c38285f70d961b340198a01055e0f3c1e58bf31b9a055a019c5f70e0a1b3436585d3006633f41528de900f2228a019c5f70e0a1b2c08985d30fd60adc540819f0aa6004c5f940238d16006635588b0800f06640e54001800a19f4000866b0d5623d40b385f71c861c142e9869b1d96040c12a81ab039500062fb80010e0a174c10381c0800317dc002867d003200044b4855117250006002867d00020a0c0aa8ab50bee001c2b081490066269401140078af6001433e8019156a17dc2b8822b000e00ce002867d006625da00cc001000a19f400c8969000a19f42fb828302aa15b40a4897702a622a44858ab5006a237402c89a50da23b740f48339008a10840204059800a19f44ab894b07d2388201ac0050cfa2f54190804500e6006a00cc0050cfa17dc141800102aa15b40a489770ace054c4548ab50af600640ea8033134a079414a84948067001433e895712960e0c2718bbd0fda1dac24980e10037042c47a401992ee242c46e8c25045a186c628400185062ad42fb80050cfa17d400c8331040e00044b486f712ee006c61280330da212c430d8be70fde1e0c59f8b450ae619cc61d81fb00ee01fc0b184268067001433e85f70032081c0d2401b800a19f400c801b03aa17dc10380010dee25dc2fa896906622ad42ea8c47066e0f340fa81fb0da2019c12780771f3212c44d28163084e2e1c3bf8ad10441006e0ea80050cfa17dc00c8207003615cc2a9801300470a5447a401b800a19f42fb8019040e17d455a822b034a019a00cc5f70bea2ad4002867d17e615e44ab89690b3a08ac4a58007001305d44bb40078dee027447a4005800a3a940a3800518863a9406380071252001400c893500121a3c00d822b124e138c2ce892d17ae0014621808f000a001c00d868f17fe175450189110bae226c4948019126a0024115892718863a94141865711fa12c41228b8d0fa61f443b589f50ec2239a00cc01b000a1a3c5ff8c431d4a1a9c01180390dee008c003892900120014347801b0456249c2ce892d17fe310c7528855125e006447e803302a609342ee81f51302244450182650d2221f43ec87db02722eac3d08a65037a138427284b900b100ce0028ea518861a3c5ff80090036008c00c88fd125a226c01988d1125e06dc2ce803480731b343678a1d0ad63dea00cc6a70df61b343008a1d0ad60062019c009000a24bc0118c430d4e001c4968ea5014e00cc47e824b0f6e0b4437d8a0b065a030418a40339136001c0028023003616743478bff18863a9412281b7006617ac50e864301ce1f0c0b18aa48067008c0028c430d4e001c49480090d1e006c11589270b3a2ffc75286d1006600e40808ff4807300140038c430d4e0024347801b0b3a24b45ff8ea50ac22f44094897f133a3f02019c4b10b3a3dec073856110fa2f440948c690c2d008e0028c43018e3a92003c0050d1e2ffc6218ea5000e003602f82b3056a287409a4007800a310c75280c7126a006c002868f17fe310c7528033001a23f401c824d1136001c2fb8070800f00147528c430d1e2ffc00380051d4a006c621868f17fe00cc00688fd0072)))) (q (q (ReplayFast.packedGroup 6 0x1fbc3f88783084e03944818883122e2284121801d01b100e600c8047006a04a40bc80270016000431d80410d3a1bd40298551012a016414f803906be1aa4747405982a6349a01cc0b10071014e00c8179006a011c020869d0dea009c00580b105e600c201ac0190016000431d85d920c22d2c23c80b10446098c6cf8251006a1bd402c805d009a0d141aa83511b6e04a4029808d0886144c092811f00be19ac0b68b13031a04b40f88a1d00ce15e202fc5d9012a3a3c0df86bd0d761ae4701811480a7014c000863b000a23e47cd8eb30fde1fcc3fa8759167e1e8439288ed040621d41d688d9119a0b0c2be404d814a057c2208447009a2f3202ec4790bb22d341ac876d07ce057a02ccb4b04a211e483085d9002e1aa42a880ff0365010601a86f504ce00b400c81290082005c354829f06be0322020c019005a02c400580350dea099c01cc8ed00a6000431d800511d612cc07184e31dc2012c10787f4806b00640168f590072154400582670d3611e4058844b006900e600c802d0d3611e40948f5904ce02c4005803903ce07c433b86a700620a7c21d8e7300ea038447680010c76001434588eb096604cc2718ee10ef6124a018c0010c7616e401888f880730064016869b08f2112c7ac82670162002c1b78575063a0a7c01ac001000a00d4478402d801600b41318251007200142ec836d0b86003c2ed8001008200d647688eb096600d2020c5c311e100e62e1802d04a2098c2ce800b000218ec0068053007223e2016c0191a5e00642e185db0bb200b433585530aba15842af8e8b1f32089c74986930d9612c400588f10002002c002836d006b23b44718877112a239441a81a680631b5402e402d803204a42e1800f0bb617642ce800b000218ec01880410cee07640228059005a1bd401a805d80a6000431d8f9b1d661fbc3f88b3f17561314476402d83b2017401681eb1cb61b3a016c1fd005a0ad450e86ca80bb15ac0f486cc805b07f4674802d067215da02cc2ad0e1229541138e5b0ad607f2020c5db0bb2170c2ce800b000219bc3538041055a1c240fa856b0da612c402c888f12da248c45688e1003a08cc08b405991da003c000863b000a05f47d8804b0fde33ac48d404b8c763ad47d840418d4e170c007859d0016000431d8053006a00e66bc8eb28063006409485c3001e176c00580010c76075474d8df706ca2f44022808d0ada1a9c0188a3b028210ec19783a5006a23b400288eb0966138c7dd877b091d00d62ed85d90b8600d2018c6a70b86003c2ed85d90b3a006400580010c761c2434986bd03ee01dc0188035911e253c4ad81f9121d00c6002836d000218ec7cd803109ba11041a280350e7e26cc1854035827a138c0a54031800218ec7cd800506da3eec3f787f10fe61cf45d587a1027a052c25484b31912147c17088fa803300c401a825103aa010400c85c30bb2176c2af804b1bee121c0558a3b00de018c33b86bd03ed006601a8251008200c401c81d50032000431d905914b6121c1e680c3004a055402e81bf006e0ad40fb8059010215bc02281df009d017636a80010c762efc0028551001e3e6c6fb8c670db202343f787f30f121e8421680a1127212cc49b40598ae206fc19b80a8808300c401a803900820164041807f143a01142a980950ae20ce401d405984a2416401f81d51ef207dc01486c50d7a01646fb8a1f01ae04740824059812e074406d80448083002c0188019006a2efc01f85c3001e1b546338f511f7500e60ea82510e1227ac3db8cc31892170c2ec907d090d00d6000863b006a09a401c82ad0e12011c2ed89fd01121b343378dbf01a603340aa81a902b100e601c803520c2006401888ff120623ec002844d09d21b540058053149a1fbc3c4842b068a1fcc3d0826900021a1c59e8b990966241c64c89011eb2010414f403980321b5400580530062000431d8039001e3a6463387ef0f1201642ec8c8515f5016601880190daa000431d800b00a63a643f88bab0fde2cfc3c4800f18ce00d4134805920c2132c7cd805d02a63dfc10487b101a23a2c0fe86c5202d0176000863b0b7223942548b91061d0166134844b0d4100e601a826900321b54018800b000215442e1815b012a29ec6428041053e0d1401c84dd18ce1aa44d284eb1c82032201cca4f0fde1fc43c48bab085624e4489889d0c26037201ac019006a002c018803911da13a436a80530145015e3078c78807300c400c800b10821b5463380010c76026c7d84035801623a200cc00b11d2001434580190b8600d482c86f5026500d601c8034808315440a980b9143a1b1476f40358032170c0188a7b0d3a088c021806d1eb2002c14f834511da05fc3c78bdf11962b3c43b40198062002c000863b006a00e406786a702f6006403e806b108a2c74095828880731bd40674035801e00c4000863b0072176c13d83cd0dea00d449185a912d900e600580390dea23e201cc031177e0754128800f0016000431d90590b3a176401a86a700720ad46fb8a1d011a1b2c25888e50082270c4a98fa3069635f2020c04117ca2522020cd850f121e746a1403598ce202a018c00b001a00c447c4033884a02ea018c00b11d21c1c00580310b3a170c2ec8033006a1a7c22588f1069e239201ac031006613b42ec85c30016000431d8251086100ce813800b11d5) (ReplayFast.packedGroup 6 0x120c00b88c900220f5441282991166088c45e801989d22caa008c001000a1a2c46085ab0021005e37a8cb080230014345800f11762304000863b197a005a005c01120c2002a00bcb431ac1002e0028683001600442ec8001002e2d2c111826304a224347e98019005a3d2c160801d011a2cb43ac87ef0db6183c30a876d12d500761608001000a1a0c69f87590fde1b7436d84dd0c2a0b9c4b540198022176400b847900162d2c1288fd3000a1a0c131890d04460064012888d1156000431d895900ba0134232813912d6003c1a285ab06ee16043d687b30f6a1e043d0875517be1494537820507ee02dc208823a802f002c0028683111a006445580110bb2000431d894308a60074486801712b204e401190590e2e007c4a682a909be1e743d287890e4a10b48248cdc804700143418959121a22344a184531fa6048c00f894d06ee0b9200bc0050d06002c48684530022176423f8a5b018a3f4c7a5809105821dcc5ca875d0eb213b439987ef129a10bc36d8017068a015a00ec00b000a1a0c446801104c6007438a86a4803b002c00885d904c6360c00286831286256476a800b002217641318d831e9600142298683003222ac00e8fd300461fbc3c4842d011a288447b40239832000200ec00508a602440118b16803300442ec800b00020014341826702a630b46bf8c57202a2d2c446844b12b2250c00c8d831e963b5400e842d0f12419a00ec08d01223f4c1268303143d00660028683128625642258d7f111a30b413380010c76243438b8139003e0aa44a683770f3a1e6c26f87890ed62c8c2158d85091e3f4c1a2808d074a07541268a1f098234e437286e7029e065c1cb83f48023002c000863b0052004400c8551003a099c0a98d6501722c641b783d1063a20e40188033006a03445e1860a806715447b081d701722c641e88267057235946c18f73010a1f1c06682788063010c01384870e2a00d200ec00b000a1a0c0208031003200140058683124200444a1844f005200044a6801d023625641bb84df1a861e743cc878913ea10ac6c28345011a0a7c63c8a1f057a1b94650401d800a1a0c005894d0062248400088ab0b7a00640088943089e00a4446801d14b6121c37f87151e9624345ee874b13ea29c465090491b29007600286831156007400085bd089e3f4c14f809104660d14217878b0f1e1ddc3a1803306f100c60028683001622ac00c89210022250c014800120b21a7453d8a131fa60a7c111888d121a0d14502801d01b21e2a00cc0050d06002c0088943005224844b5801920b23f4c53d888d004e0ca417988aa80330014341800f129a25ac227800102423d2c37f895906ee137c68d40118052002c00286831242000431d8179004e00644868011006222ac13381530f62065c02c819b049900c600080050d0625ac2d4800f02f222340b7803900621d4c01687a112b20ddc0de4011803200140058683005205e401380010c7600d445580110083007c19240358aa2099c0a980b9032e067402c4011800a1a0c0058019121a24840148179111a0004008802d12b20ddc09b402d88ee0312008c0050d06002c00c890d005205e44468921000216f431d8f4b005a09447e982c117ba00443a5402d8d421a7423b8716803300140058683124200a40bc888d08d2000431d82631a66360c4ac8f4b005a25ac00c837702e2325c3ce87990eea27d436c860f18f218f41a28153144e16f445540198052098c6c18183003100b62bd800f006900a600580050d062484000863b0b3a170c2ed896b115600a4446802d006201041318d330e022fc44ac814108063f4c5838233003a11a43d987b50e82278c3aa8bdf0f2e05dc1008425036a0af463980be80830014341800b0bb622ac2ce890d00721d2c4e9800b0b3a001434185c312d626840004039800a1a0c4468bdd000100c60028683111a25ac000863b207e15fc002868312d6003c01a8d33006100d67a58001000a1a0c4ac8377006900c63da8755000a1a0c00088ab17ba2432016c00500161a0c4908029111a11a42ed88ab0b8625ac000863b12860ca41a58fd304a207546fb808d085e1e2c4d98f7480530014341800b0b8625ac2ce89210052250c227834b19fe0014341800f129a30fc6cd8f4b05362562014c5db0052170c00580050d061674490802d006100d60b88c88805b2d4413480050d0625ac000803503aa0c3401682a10dfe3d2a01ac0050d0625ac0008611115618ec7a28b07052e2cfc486813f0f860a6c06e8958806309a400286830016176c2e1800f12d61674000863b201e00640948d570d5e3d2c016813f1a663bd40b88958805b027c5fa40199e8a002e0058019006a00e42e185db005a00a45a887090e0e1bd41508030807300d400c80010c7605e40138047007209440208153049a0acc02c40418082003c01c90590dea296c0ea82510032011c01a812902f20014058836d0016030c74d8df703a2013c0468bd10662049c35e8dbf00ee014c3f787830e7a109c09e84b30295014e4768001000a23ac2598bb7115a021c48740418072416437a8a5b03aa094400c8047006a04a40bc800501620db400580010aa22f5416481e50d7a1ae46df857100ee0cc40208053057a287c21d8f991072183c47688eb1c5e038a029c0010c76014c049895a80a723ac50680e28083)) (q (ReplayFast.packedGroup 6 0x1a2c4628295134a252c27184b100020384249876b199100260aa8295134a252c15181531152255c2a8856712d2003c00686fb00110036308863b12161c640db80df16f62372005c0050cfa1a2c00388c51d762ffc47a800b001a05542b287f705290036000863b000a19f43458007118a3aec5ff800d0016154426b8c3b0aa619c447a809d0e1e242c0eb82a30d5625dc09881fb143a3e6403f8065052a04244458055098e133c29c8529002e252c1db844317c6250422f87ef09da2e543c488dd187e26b4773400b800e001433e8ebb0d1623145ff88f5013a1c3c48581d70546000400689770c26219c3418011052a131c3fb894b02aa02542bb81fb03ea088c00588a9036e00543f687f50f721c941d3801705ea03f401e401783ae0a8c0fd82bd184a015403289d8802b001433e868b000e231475d88f50546075c5ff8011052a1fdc0aa81f5098e252c268809d0e1e00344bb800117c636746128941049e2be47154011800e3aec002867d0d1623145ff88f503ae0a8c35586010c0600442b781fb0c5e3852008c0071d76001433e868b118a2ffc47a809d143a1c3c0068977000200443dd87f117c60af4612805501da252c6ce8941025238aa008c0071d762ffc50e80fb000a19f434588c511ea027436186030c021c3c48581d705461aac000800d12ee184c43386831c0a0af45f18c611c2a1fd44a5901b0c5e1c941d3857503ee054c11188a9036e00f417a400f8b3a16ac2bc81531151002e2ee82651be9001e00580050d0e2f040038eac8017000431d80050d16002c7908011001e005c45e80190029005e37a80b108ee06e42ec80f4802b002c002868b001e3c8437a86a7002200540e488b0802b002c002868b11660004007801f117612cc00a887300463c8437a80111182005c13d88910486069c0f08fca802f0014345800b0002003c00f88bb0966146400a8f210dea004431d8d6308f201ea00ac00b1e42003c37a8011000218ec002868b08fa3b6400b8caf1efe03d44f288b31f96224445e88c110c616e4079400f8022002c79080050d16008400a88731db222cc00e8001000a1a2c00588c9001e1fc45d580250022008400a887308fa082444880dd1f9600fc5b788af04460f02007c02500220014345800b00420054439847d119200a445e800f0db6336c1378829058222ca012c0050d16002c4f6800080430014345800b000218ec52080050d16002c4648029117a1fd401086d8801f000431d80050d16003c65e8e2f1175005601180050d16002c4648015005222f4010c4e30041008e008800b1e420014345846508d222f47e585d901610056002868b00160054010c03111750056002868b00163c8400a84b3003b008c45e401597be0014345800b11923c8400080150e1231244488b0b0fda1dac24980e11162016c07c8051057a22bc1198200802b0014345800b1e42008c00580050d1622cc46480010c7622f409c851f0f3227d452086d880230014345800b005222f401688b9002221cc2298f210042007400f86f511761a7425980150f4a1e3c1c98de7163e22ca00ac725003a0014345800b005222f40168f21003e22ec25988b9002221cc22980150f121e7428f81391166006661788b0802b0014345800b005222f400e801f117600b40108f210dea1a6c34e86a70032224445c801110e6114c000863b072610ac457834502d622cc0db8cdd103e0af4147817b0d9a082c00a88b0803b0014345800b005222f401680210022006401288b910e6114c00088c9183200743f787f30f061e243d0842b068a00c445d84b31346325c28f83f71f9602d4208839c8063060c458402d917231ac274801f11910086002868b001622e4008887308a6000431d802080530014345800b1e42008e38380228043170c2ec8a3680330014345800b1e4200640108023827622c2010c0050d16002c45c801110e6006413d88af0122114c00088bd003a232400f88bb18d631242598164803b401c60c4019800a1a2c00588b9002221cc2298f21000218ec38487070dea22cc45e88c90272347427488af0032003c65e88bb015e1b62008c00b1e42001434580111122176c01188bd1efe1bd4464801d0041008e383906c8043001434588b9001e22ec27680010c7632f446082711e4214642268119173202347e5810d0e123c6a00ec0050d16002c4648011112209c42ed88b91e42000431d8551039e35946c08707089622cc45e84e9003222bc53c87ef00c21e2425884b3085622ec1a286a9015a31e420386351fee0c8c25240198aa2176c16481db1161004605980050d16002c45c8f21000205bc00888af1052068c01f88bd190a3f2c20185bd003223242748b99118215442e18d8111660bb464981b7063a20e43078bae80330014345800b002222bc01f8f210346321445e80010c76007c37a8c6b18de170c51b401182de0014345800b11723c8400081ff00223f2c2de801911921bd400e88c10b860084045401d8d16007c45d86f50d4e22e41a58b150f661ccc0b48bdb09ba22f458e86ef139e183c0c240198002002c002868b117200447e585bd0c760064460800f197a050c45d4019800a1a2c00588b91e42170c00c8481117a13a482888b304de360200cc5c300163c84002868b19b60a64111826f117a0064459401180163c84002868b0bb2) (q (ReplayFast.packedGroup 5 0x231400182ad00122ffc0088601000215dc3398c3b03f60194085800c8003001c5ff8ebb0022180401b800f000a19f434588c500060ab4004800b12ae0004017833b0672004c1c1801700ce247c4f382951526012c4bb4011800a19f4003868b118a10e40038ebb000a19f434588c500060ab40048bff1eb607d41308ef300220032007c0071d76001433e868b118a000c15680090016255c5ff80010c761a0c00780150ae615e433586710ce6154461d833b0d9a019c7ad81f500ca018c774830900560154251844909290056002867d0002001c5ff8ebb0d16231400589570012000c00782ad143a04c461d8575066e0112008cdaf0139003e156891f080600542f58601143a04c461d80450aea0c74774800f003222a2007c2ad001e009c008401982de16f400c89690c222da458340198526164a00ac5730af219ac2a980130da10046156825f049a07d43d88673009215ca001c007000a19f475d868b118a0694002867d0d16001c462800303aa002c000863b17fe3aec00481fb03ea093c77988f5013a28a438c4003800218ec0038bff1d76001433e868b118a002c00880090006287400a801703f600642bb8c3b00ca006a00cc06704a61b8a00bca1d0ce619bc2bb81930da10056002867d000e1a2c46281a51d75000e00380050cfa2ffc75d868b118a002415a8131187600040058957121618ec008894b07062374001800f1116058c1728941001a1aac0f6400f84ca3b7a001c003000e001433e868b118a002401b800e8007001c75d80050cfa1a2c46280090005004600f87191eb1003e13b8d9111e9000e041800311e9002600380050cfa002447a400d800e3c2a004c00717fe001433e868b118a05540058ebb000218ec04e86ab0546075c00486011c2a18bc0fb800d0e320c24702400d800e001433e8ebb17fe00242b2868b118a075c355809d02a622a400086fb121606dc006843f17a225a446e86110b56037a006c007000a19f475d868b118a2ffc04e86fb1216055400480110d560a8c70a8a1d01d20114005860118c20e0c4a580e10ad617ac0a988a912ae00040948327128220e426f89690926184416b8bab0f250026002867d0d16001c4628ebb17fe02740aa800b000218ec14a89a5001a1c640078107002200240398ccf18ba39fa004c007000a19f434588c517fe054c0aa8ebb013a1aac0eb800100160024006890b0c761c6445481b7001e0a54083803b079e15c42ce843f17a225a446e861101bd004637282fe801f001c75d80050cfa1a2c08588c4801b001433e800717fe3aec34588c5013a055415186ab0df625dc70a8007000a19f400589571d76) (ReplayFast.packedGroup 0 0xe3aec002867d0d16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095566 : (runProg 6 (evenMask 217) (s1095566,get4 s1095566 0) p1095566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h17 h21 h53 h58 h64 h106 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095566 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),Z2025,Z2796⟩,⟨⟨Z453,Z4023,Z453,Z453⟩,Z1466,Z2268,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z661 70),Z4093,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1615,Z2418,Z3297⟩,⟨Z985,Z1827,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3708⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3942,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R Z1374 u123 123),(R u121 Z2109 121),Z2837⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,Z1513,Z2315,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4111,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1675 65),(R Z2459 u64 64),Z3335⟩,⟨(R u70 Z1102 70),Z1850,Z2649,Z3762⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3976,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1390,(R Z2217 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1541,Z2342,Z3194⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,(R Z1744 u106 106),Z2479,Z3437⟩,⟨Z1198,(R u70 Z1935 70),Z2674,Z3827⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4002,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1413,Z2234,Z2907⟩,⟨⟨Z580,Z4076,Z580,Z580⟩,Z1578,Z2384,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z931,Z4150,Z931,Z931⟩,Z1789,Z2571,Z3602⟩,⟨(R Z1263 u81 81),(R u71 Z1988 71),Z2691,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1348 u19 19) u25 25) u59 59),Z2045,(R Z2802 u117 117)⟩,⟨⟨(R Z472 u106 106),Z4028,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1478 u85 85),(R Z2272 u106 106),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u70 Z670 70),Z4098,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1620,Z2422,Z3303⟩,⟨Z993,Z1831,Z2623,Z3719⟩⟩,⟨⟨⟨Z190,Z3950,Z190,Z190⟩,Z1378,Z2170,Z2841⟩,⟨⟨Z521,Z4045,Z521,Z521⟩,Z1518,Z2325,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z730 71),(R Z4115 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1682 65),Z2464,Z3351⟩,⟨(R u71 Z1144 71),(R u53 Z1866 53),Z2653,Z3776⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3983,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1395,(R Z2222 u123 123),(R Z2884 u64 64)⟩,⟨⟨Z563,Z4062,Z563,Z563⟩,Z1563,Z2359,Z3204⟩,⟨⟨Z789,Z4134,Z789,Z789⟩,Z1752,Z2484,Z3470⟩,⟨Z1207,(R u70 Z1944 70),Z2678,Z3831⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4010,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1417,Z2238,Z2911⟩,⟨⟨Z612,(R Z4080 u29 29),Z612,Z612⟩,Z1583,Z2388,Z3257⟩,⟨⟨(R Z947 u81 81),Z4155,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1798,Z2579,Z3619⟩,⟨Z1300,(R u71 Z1997 71),(R (R u53 (R Z2721 u49 49) 53) u61 61),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1354,Z2059,(R u53 Z2807 53)⟩,⟨⟨Z484,Z4032,Z484,Z484⟩,Z1493,(R Z2298 u41 41),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),(R Z4102 u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1634,Z2430,Z3307⟩,⟨Z1000,Z1837,Z2639,Z3735⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3958 u106 106),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1382,(R Z2195 u59 59),(R Z2854 u117 117)⟩,⟨⟨Z526,(R Z4049 u29 29),Z526,Z526⟩,Z1523,Z2329,(R u121 Z3150 121)⟩,⟨⟨Z749,(R Z4120 u106 106),Z749,Z749⟩,Z1693,Z2468,Z3376⟩,⟨(R u71 Z1156 71),Z1889,Z2657,Z3789⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3990,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1405,Z2226,Z2888⟩,⟨⟨Z568,(R Z4066 u106 106),Z568,Z568⟩,Z1567,Z2371,(R Z3209 u122 122)⟩,⟨⟨Z884,Z4140,Z884,Z884⟩,Z1774,(R u121 Z2516 121),Z3512⟩,⟨Z1214,(R u70 Z1950 70),Z2683,Z3858⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4015,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1421,Z2242,(R u121 Z2942 121)⟩,⟨⟨Z619,(R Z4084 u29 29),Z619,Z619⟩,Z1587,Z2409,(R Z3262 u123 123)⟩,⟨⟨Z968,Z4163,Z968,Z968⟩,Z1802,(R Z2588 u122 122),Z3645⟩,⟨Z1309,(R u71 Z2003 71),(R u53 Z2756 53),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3934,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1370 u123 123),(R u121 Z2102 121),Z2814⟩,⟨⟨Z504,Z4036,Z504,Z504⟩,Z1509,Z2306,Z3098⟩,⟨⟨(R u7 Z706 7),Z4106,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1638,Z2435,Z3315⟩,⟨(R u70 Z1095 70),Z1846,(R Z2645 u123 123),Z3758⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3966,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1386,Z2203,(R Z2858 u117 117)⟩,⟨⟨Z550,Z4053,Z550,Z550⟩,Z1531,Z2333,Z3186⟩,⟨⟨Z758,Z4124,Z758,Z758⟩,Z1725,Z2473,Z3424⟩,⟨Z1190,(R u6 Z1909 6),Z2663,Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3996,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1409,Z2230,Z2897⟩,⟨⟨Z575,Z4071,Z575,Z575⟩,Z1572,(R Z2380 u106 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z894 u81 81),Z4145,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1780,Z2541,Z3575⟩,⟨(R u121 Z1252 121),(R u7 Z1962 7),Z2687,Z3862⟩⟩,⟨⟨⟨Z433,Z4019,Z433,Z433⟩,Z1427,Z2257,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z628 u69 69),(R Z4089 u29 29),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1611 u64 64),Z2413,Z3293⟩,⟨⟨(R Z977 u18 18),Z4167,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1823,(R Z2593 u122 122),Z3658⟩,⟨(R Z1319 u122 122),Z2016,Z2791,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1345 u25 25) u59 59),Z2028,Z2797⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R Z1475 u85 85),Z2269,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z664 70),Z4094,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1617,Z2419,Z3299⟩,⟨Z987,Z1828,(R (R Z2619 u19 19) u59 59),Z3710⟩⟩,⟨⟨⟨Z187,Z3944,Z187,Z187⟩,Z1375,(R Z2112 u106 106),Z2838⟩,⟨⟨Z513,Z4041,Z513,Z513⟩,Z1514,Z2317,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z726 71),Z4112,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1676 65),(R Z2460 u64 64),Z3337⟩,⟨(R u70 Z1103 70),Z1851,Z2650,Z3763⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3978,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1392,(R Z2219 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z557,Z4059,Z557,Z557⟩,Z1544,Z2354,Z3198⟩,⟨⟨Z784,Z4130,Z784,Z784⟩,(R Z1745 u106 106),Z2480,Z3439⟩,⟨Z1200,(R u70 Z1938 70),Z2675,Z3828⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4004,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1414,Z2235,Z2908⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R Z4077 u29 29),(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1579,Z2385,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z933,Z4151,Z933,Z933⟩,Z1794,Z2573,Z3613⟩,⟨Z1269,(R u71 Z1991 71),Z2693,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3918 u106 106),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1350,Z2049,(R Z2803 u117 117)⟩,⟨⟨(R Z473 u106 106),Z4029,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1479 u85 85),(R Z2275 u106 106),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u70 Z673 70),Z4099,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1622,Z2424,Z3304⟩,⟨Z994,Z1833,Z2624,Z3721⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R Z3952 u29 29),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1379,(R (R Z2191 u41 41) u59 59),Z2849⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,Z1519,Z2326,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z732 71),(R Z4116 u106 106),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1684 65),Z2465,Z3353⟩,⟨(R u71 Z1146 71),Z1879,Z2654,Z3784⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3984,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1402,Z2223,(R Z2885 u64 64)⟩,⟨⟨Z564,(R Z4063 u29 29),Z564,Z564⟩,Z1564,Z2363,(R Z3205 u122 122)⟩,⟨⟨Z790,Z4137,Z790,Z790⟩,Z1754,Z2485,Z3508⟩,⟨Z1210,(R u70 Z1946 70),Z2679,Z3832⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4012,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1418,Z2239,(R u121 Z2939 121)⟩,⟨⟨Z613,(R Z4081 u29 29),Z613,Z613⟩,Z1584,Z2389,(R Z3258 u123 123)⟩,⟨⟨(R Z948 u81 81),Z4156,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1799,Z2580,Z3620⟩,⟨Z1301,(R u71 Z1999 71),Z2753,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3926,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1356,Z2060,(R u53 Z2808 53)⟩,⟨⟨Z493,Z4033,Z493,Z493⟩,Z1494,(R (R Z2299 u41 41) u61 61),Z3095⟩,⟨⟨(R u70 Z679 70),Z4103,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1635,Z2432,Z3308⟩,⟨Z1001,Z1839,(R Z2641 u123 123),Z3738⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3960,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1383,(R (R Z2196 u41 41) u59 59),(R Z2855 u117 117)⟩,⟨⟨Z527,Z4050,Z527,Z527⟩,Z1525,Z2330,(R Z3155 u117 117)⟩,⟨⟨Z751,(R Z4121 u106 106),Z751,Z751⟩,Z1707,Z2469,Z3380⟩,⟨(R Z1158 u85 85),(R (R Z1901 u69 69) u117 117),Z2658,Z3791⟩⟩,⟨⟨⟨Z315,Z3992,Z315,Z315⟩,Z1406,Z2227,Z2890⟩,⟨⟨Z569,Z4068,Z569,Z569⟩,Z1569,(R Z2376 u106 106),(R Z3210 u122 122)⟩,⟨⟨Z886,Z4141,Z886,Z886⟩,Z1775,(R u121 Z2522 121),Z3514⟩,⟨Z1215,(R u70 Z1951 70),Z2684,Z3859⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4016,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1422,Z2243,(R u121 Z2943 121)⟩,⟨⟨Z622,(R Z4086 u29 29),Z622,Z622⟩,Z1595,Z2410,(R Z3263 u123 123)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4164,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1803,(R Z2589 u122 122),Z3652⟩,⟨Z1312,(R u71 Z2004 71),Z2764,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1371 u123 123),(R u121 Z2104 121),(R u53 Z2817 53)⟩,⟨⟨Z506,(R Z4037 u106 106),Z506,Z506⟩,Z1510,Z2307,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4107,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1639,(R Z2456 u64 64),Z3316⟩,⟨(R u70 Z1097 70),Z1847,(R Z2646 u123 123),Z3759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3968,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1387,Z2205,Z2859⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,Z1533,Z2335,Z3187⟩,⟨⟨Z760,Z4125,Z760,Z760⟩,Z1731,Z2474,Z3432⟩,⟨Z1191,(R u6 Z1921 6),Z2665,Z3806⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3998,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1410,Z2231,Z2903⟩,⟨⟨Z577,Z4073,Z577,Z577⟩,Z1573,(R Z2381 u106 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z895 u81 81),Z4146,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1783,(R (R Z2564 u18 18) u49 49),Z3577⟩,⟨(R u121 Z1255 121),(R u7 Z1965 7),Z2688,Z3863⟩⟩,⟨⟨⟨Z434,Z4020,Z434,Z434⟩,Z1455,Z2258,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z633,Z4090,Z633,Z633⟩,(R Z1612 u64 64),Z2414,Z3294⟩,⟨Z978,Z1824,Z2594,Z3686⟩,⟨(R Z1320 u122 122),Z2019,Z2792,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3912 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),Z2034,(R Z2800 u117 117)⟩,⟨⟨(R Z469 u106 106),Z4025,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1476 u85 85),(R Z2270 u106 106),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u70 Z667 70),Z4095,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1618,Z2420,Z3301⟩,⟨Z988,Z1829,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3716⟩⟩,⟨⟨⟨Z188,Z3946,Z188,Z188⟩,Z1376,(R u58 Z2137 58),Z2839⟩,⟨⟨Z516,Z4042,Z516,Z516⟩,Z1516,Z2323,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z727 71),(R Z4113 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1679 65),(R Z2461 u64 64),Z3339⟩,⟨(R Z1105 u85 85),Z1852,Z2651,Z3764⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3980,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1393,(R Z2220 u123 123),Z2882⟩,⟨⟨Z559,Z4060,Z559,Z559⟩,Z1561,Z2357,Z3199⟩,⟨⟨Z786,Z4131,Z786,Z786⟩,Z1746,Z2482,Z3441⟩,⟨Z1202,(R u70 Z1940 70),Z2676,Z3829⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4008,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1415,Z2236,Z2909⟩,⟨⟨Z607,(R Z4078 u29 29),Z607,Z607⟩,Z1581,Z2386,Z3246⟩,⟨⟨Z942,Z4152,Z942,Z942⟩,Z1795,Z2574,Z3616⟩,⟨Z1296,(R u71 Z1993 71),Z2696,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3920,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1351,Z2051,Z2805⟩,⟨⟨Z474,Z4030,Z474,Z474⟩,(R Z1480 u85 85),Z2276,(R u58 Z2972 58)⟩,⟨⟨(R u70 Z674 70),Z4100,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1623,Z2425,Z3305⟩,⟨Z996,Z1835,Z2626,Z3722⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3954,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1380,(R (R Z2193 u41 41) u59 59),Z2850⟩,⟨⟨Z524,Z4047,Z524,Z524⟩,Z1520,Z2327,(R u121 Z3143 121)⟩,⟨⟨Z735,(R Z4117 u106 106),Z735,Z735⟩,(R u65 Z1685 65),Z2466,Z3373⟩,⟨(R u71 Z1153 71),Z1880,Z2655,Z3786⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3986,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1403,Z2224,Z2886⟩,⟨⟨Z566,Z4064,Z566,Z566⟩,Z1565,Z2365,(R Z3206 u122 122)⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,(R (R Z1769 u3 3) u33 33),Z2486,Z3509⟩,⟨Z1212,(R u70 Z1947 70),Z2681,Z3847⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4013,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1419,Z2240,(R u121 Z2940 121)⟩,⟨⟨Z616,(R Z4082 u29 29),Z616,Z616⟩,Z1585,Z2394,(R Z3259 u123 123)⟩,⟨⟨(R Z950 u81 81),Z4157,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1800,Z2583,Z3635⟩,⟨Z1306,(R u71 Z2000 71),(R u53 Z2754 53),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1360,Z2061,Z2811⟩,⟨⟨(R (R Z496 u3 3) u9 9),(R Z4034 u29 29),(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,(R (R Z1506 u22 22) u29 29),Z2303,Z3096⟩,⟨⟨Z682,Z4104,Z682,Z682⟩,Z1636,Z2433,Z3309⟩,⟨Z1002,Z1840,(R Z2642 u123 123),Z3739⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3962,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1384,Z2200,(R Z2856 u117 117)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1526,Z2331,Z3158⟩,⟨⟨Z752,(R Z4122 u106 106),Z752,Z752⟩,(R (R Z1718 u2 2) u33 33),Z2471,Z3382⟩,⟨Z1163,(R (R Z1902 u69 69) u117 117),Z2659,Z3792⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3993 u106 106),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1407,Z2228,Z2893⟩,⟨⟨Z570,Z4069,Z570,Z570⟩,Z1570,(R Z2377 u106 106),Z3211⟩,⟨⟨Z889,Z4143,Z889,Z889⟩,Z1777,(R u121 Z2528 121),Z3515⟩,⟨(R u121 Z1246 121),Z1952,Z2685,Z3860⟩⟩,⟨⟨⟨Z417,Z4017,Z417,Z417⟩,Z1423,Z2254,(R u121 Z2944 121)⟩,⟨⟨Z625,(R Z4087 u29 29),Z625,Z625⟩,(R Z1609 u64 64),Z2411,Z3291⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4165,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1806,(R Z2591 u122 122),Z3654⟩,⟨(R Z1317 u122 122),Z2005,Z2765,Z3886⟩⟩⟩,⟨⟨⟨⟨Z161,Z3938,Z161,Z161⟩,(R Z1372 u123 123),(R u121 Z2106 121),(R u53 Z2818 53)⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,Z1511,Z2309,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4109,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1670 65),Z2457,Z3320⟩,⟨(R u70 Z1099 70),Z1848,Z2647,Z3760⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3972,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1388,Z2209,Z2869⟩,⟨⟨Z552,Z4055,Z552,Z552⟩,Z1534,Z2340,Z3188⟩,⟨⟨Z766,Z4126,Z766,Z766⟩,(R Z1741 u106 106),Z2475,Z3434⟩,⟨Z1194,(R u6 Z1924 6),Z2666,Z3823⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3999,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1411,Z2232,Z2904⟩,⟨⟨Z578,Z4074,Z578,Z578⟩,Z1575,Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z896 u81 81),Z4147,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1784,Z2568,Z3578⟩,⟨(R u121 Z1258 121),(R u7 Z1976 7),Z2689,Z3866⟩⟩,⟨⟨⟨Z437,(R Z4021 u106 106),Z437,Z437⟩,Z1457,Z2259,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u6 Z647 6),(R Z4091 u106 106),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1613 u64 64),Z2415,Z3295⟩,⟨Z979,Z1825,(R (R Z2615 u49 49) u59 59),Z3691⟩,⟨(R Z1321 u122 122),Z2022,Z2793,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1347 u19 19) u59 59),Z2042,(R Z2801 u117 117)⟩,⟨⟨(R Z471 u106 106),Z4026,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1477,(R Z2271 u106 106),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z668 70),Z4096,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1619,Z2421,Z3302⟩,⟨Z990,Z1830,Z2621,Z3718⟩⟩,⟨⟨⟨Z189,Z3948,Z189,Z189⟩,Z1377,(R Z2139 u41 41),Z2840⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,Z1517,Z2324,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z729 71),(R Z4114 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1681 65),Z2462,Z3341⟩,⟨(R u71 Z1142 71),(R u53 Z1860 53),Z2652,Z3775⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3982,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1394,(R Z2221 u123 123),(R Z2883 u64 64)⟩,⟨⟨Z562,Z4061,Z562,Z562⟩,Z1562,Z2358,Z3200⟩,⟨⟨Z787,Z4132,Z787,Z787⟩,Z1751,Z2483,Z3445⟩,⟨Z1204,(R u70 Z1941 70),Z2677,Z3830⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4009,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1416,Z2237,Z2910⟩,⟨⟨Z609,(R (R Z4079 u29 29) u106 106),Z609,Z609⟩,Z1582,Z2387,Z3247⟩,⟨⟨(R Z945 u81 81),Z4154,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1796,Z2577,Z3618⟩,⟨Z1297,(R u71 Z1994 71),Z2698,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3922,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1353,Z2054,Z2806⟩,⟨⟨Z480,Z4031,Z480,Z480⟩,Z1481,(R (R Z2297 u41 41) u61 61),Z3052⟩,⟨⟨(R u70 Z676 70),Z4101,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1629,Z2427,Z3306⟩,⟨Z998,Z1836,Z2632,Z3724⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3956,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1381,(R (R Z2194 u41 41) u59 59),(R Z2853 u117 117)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1522,Z2328,(R u121 Z3144 121)⟩,⟨⟨Z739,(R Z4119 u106 106),Z739,Z739⟩,Z1687,Z2467,Z3375⟩,⟨(R u71 Z1155 71),Z1883,Z2656,Z3787⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3988 u29 29),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1404,Z2225,Z2887⟩,⟨⟨Z567,Z4065,Z567,Z567⟩,Z1566,Z2369,(R Z3207 u122 122)⟩,⟨⟨Z882,Z4139,Z882,Z882⟩,Z1773,Z2487,Z3510⟩,⟨Z1213,(R u70 Z1949 70),Z2682,Z3854⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4014,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1420,Z2241,(R u121 Z2941 121)⟩,⟨⟨Z618,(R Z4083 u29 29),Z618,Z618⟩,Z1586,Z2399,(R Z3260 u123 123)⟩,⟨⟨Z951,Z4162,Z951,Z951⟩,Z1801,Z2586,Z3637⟩,⟨Z1307,(R u71 Z2002 71),(R u53 Z2755 53),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3932,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1362,Z2063,Z2812⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,Z1508,Z2305,Z3097⟩,⟨⟨(R u7 Z694 7),Z4105,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1637,Z2434,Z3314⟩,⟨Z1003,Z1843,(R Z2644 u123 123),Z3749⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3964,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1385,Z2201,Z2857⟩,⟨⟨Z529,(R Z4052 u106 106),Z529,Z529⟩,Z1528,Z2332,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z755,Z4123,Z755,Z755⟩,Z1722,Z2472,Z3384⟩,⟨Z1181,(R (R Z1903 u69 69) u117 117),Z2660,Z3801⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3994 u106 106),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1408,Z2229,Z2896⟩,⟨⟨Z574,Z4070,Z574,Z574⟩,Z1571,(R Z2378 u106 106),Z3231⟩,⟨⟨(R Z892 u81 81),Z4144,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1778,(R (R Z2537 u81 81) u117 117),Z3572⟩,⟨(R u121 Z1249 121),Z1958,Z2686,Z3861⟩⟩,⟨⟨⟨Z421,(R Z4018 u29 29),Z421,Z421⟩,Z1426,Z2255,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),(R Z4088 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1610 u64 64),Z2412,Z3292⟩,⟨⟨(R Z976 u19 19),Z4166,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1820,(R Z2592 u122 122),Z3656⟩,⟨(R Z1318 u122 122),Z2011,Z2790,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3941,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R Z1373 u123 123),(R u121 Z2107 121),Z2823⟩,⟨⟨Z510,Z4039,Z510,Z510⟩,Z1512,Z2311,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4110,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1673 65),(R Z2458 u64 64),Z3333⟩,⟨(R u70 Z1100 70),Z1849,Z2648,Z3761⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3974,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1389,Z2214,Z2878⟩,⟨⟨Z553,Z4056,Z553,Z553⟩,Z1540,Z2341,Z3192⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,(R Z1743 u106 106),Z2477,Z3436⟩,⟨Z1196,(R u6 Z1925 6),Z2667,Z3826⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4000,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1412,Z2233,Z2906⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,Z1576,Z2383,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z929,Z4149,Z929,Z929⟩,Z1786,Z2570,Z3579⟩,⟨(R u121 Z1261 121),Z1979,Z2690,Z3874⟩⟩,⟨⟨⟨Z450,Z4022,Z450,Z450⟩,Z1460,Z2266,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u6 Z648 6),Z4092,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1614,Z2416,Z3296⟩,⟨Z981,Z1826,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3707⟩,⟨Z1322,Z2023,Z2794,Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095566 ok1095566)
