import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 128106595131529) (lf 8855486620552901755048)) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 1387141674337476644) (lf 53331750395977) (lf 140203773485263)) (node (node (lf 120409073868947) (lf 16644489270) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 12765570287955624935450) (lf 2089087)) (node (node (lf 93469629776035) (lf 17047683198) (lf 93469629776035) (lf 93469629776035)) (lf 7121298999747529801888) (lf 106390194929471083827036192) (lf 3162391))) (node (node (node (lf 303109) (lf 3539287) (lf 303109) (lf 303109)) (lf 11879686309) (lf 120410282221763) (lf 62129722712109)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 8855446076609906933904) (lf 111225898279995991730552880)) (node (node (lf 10805813397) (lf 126456722931776) (lf 10805813397) (lf 10805813397)) (lf 35738356211759) (lf 6510321693) (lf 141304359002361)) (node (lf 56628540153895) (lf 6778560579) (lf 15906709733) (lf 3375401))) (node (node (node (lf 79790579942186610048679940) (lf 3506533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 100344827939109294114947140) (lf 132507057823917)) (node (node (lf 118208171532435) (lf 15033573472) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184567) (lf 122610110881991) (lf 2072825)) (node (node (lf 14966595743) (lf 128657222615126) (lf 14966595743) (lf 14966595743)) (lf 140200686117023) (lf 53332690001999) (lf 141303419248833)) (node (lf 6715398561535624495238) (lf 56630687899719) (lf 127558852591782) (lf 3359031))) (node (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 97318524526761) (lf 6375989319) (lf 61030076833839)) (node (node (lf 7969822190145161576584) (lf 131952670539816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 6510288921) (lf 1040491)) (node (node (lf 123705863954585) (lf 16644866148) (lf 123705863954585) (lf 123705863954585)) (lf 96718788228421268288241712) (lf 140202699612375) (lf 3178761)) (node (lf 8560118005452542083208) (lf 127008023109831) (lf 128108608659625) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 10134659219) (lf 12214902838) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 101553901283135817486237712) (lf 9372026984762366017742)) (node (node (lf 1946378261) (lf 117660227125306) (lf 1946378261) (lf 1946378261)) (lf 139100906021045) (lf 122610245001371) (lf 141304358887615)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 123709622460577) (lf 3408153))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 129206509461699) (lf 62129722662957)) (node (node (lf 30238650327059) (lf 13422878792) (lf 30238650327059) (lf 30238650327059)) (lf 31339772813337) (lf 186923151458324) (lf 132507192074417)) (node (node (lf 14832345237) (lf 16913006656) (lf 14832345237) (lf 14832345237)) (lf 69823350956063) (lf 123709890977949) (lf 141304358969585)) (node (lf 56628540203047) (lf 125907571876035) (lf 1612349146718330950) (lf 3506473))) (node (node (node (lf 6198790635083801870468) (lf 3424615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452267) (lf 15906480331) (lf 9298226494919463764140)) (node (node (lf 7895918115861830975622) (lf 2064529) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184565) (lf 122060287959190) (lf 2072757)) (node (node (lf 12819095703) (lf 123159932829786) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 69825498701855) (lf 9482761497348356702400)) (node (lf 1384489) (lf 56630687948871) (lf 57731273498697) (lf 3506487))) (node (node (node (lf 1695903) (lf 3539313) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 14027448519) (lf 132507192090855)) (node (node (lf 50029859659795) (lf 102266661453876) (lf 50029859659795) (lf 50029859659795)) (lf 103366643761306) (lf 136903762043081) (lf 876603)) (node (node (lf 7084274890716363292816) (lf 131956831289446) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421881) (lf 140202699579599) (lf 3195149)) (node (lf 10994520702001000833058) (lf 1646665) (lf 136904835915977) (lf 3457347)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 1663051) (lf 130857723322570)) (node (node (lf 1220629) (lf 15301910628) (lf 1220629) (lf 1220629)) (lf 1396149973103861782) (lf 132506252353743) (lf 9372026984762097385646)) (node (node (lf 4093878293) (lf 128655343566906) (lf 4093878293) (lf 4093878293)) (lf 139101174472861) (lf 999920078253801626) (lf 140754603065534)) (node (lf 6641602578041397330052) (lf 5033746499) (lf 9445746397716005126304) (lf 3522841))) (node (node (node (lf 319495) (lf 3473761) (lf 319495) (lf 319495)) (lf 3288719399) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 84022336846697872777953286) (lf 16107233392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953542185) (lf 1761367) (lf 141303419314353)) (node (node (lf 2214846487) (lf 125357748158536) (lf 2214846487) (lf 2214846487)) (lf 106115691405495) (lf 139103322218653) (lf 141304358904001)) (node (lf 127004935774371) (lf 8412634141899923931268) (lf 13208364209916567142438) (lf 3309867))) (node (node (node (lf 630829) (lf 3391851) (lf 630829) (lf 630829)) (lf 8781505959783715651750) (lf 14832738501) (lf 69826572574827)) (node (node (lf 84628054252200188107194376) (lf 16644243480) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614182553) (lf 1777753) (lf 17249018041)) (node (node (lf 1318945) (lf 139652607492186) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 123710025195735) (lf 3219847)) (node (lf 128105521160359) (lf 118210990497987) (lf 57731273269289) (lf 3473723))) (node (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 132504104607917) (lf 14966972619) (lf 140203907735783)) (node (node (lf 102815008792731) (lf 16912908340) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026797) (lf 123709622395033) (lf 17249050845)) (node (node (lf 1335331) (lf 131957099724906) (lf 1335331) (lf 1335331)) (lf 106115691323553) (lf 1843297) (lf 3326221)) (node (lf 129204361732267) (lf 128106595147973) (lf 132506789388489) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 12175328513094859710530) (lf 130857655943338)) (node (node (lf 3557007381) (lf 2031749) (lf 3557007381) (lf 3557007381)) (lf 104465954168998) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 6510321755) (lf 70927023743073)) (node (lf 1368103) (lf 13624729795) (lf 59930162274341) (lf 3277089))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 7315529805) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 2064519) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974313) (lf 1540282755513507862) (lf 8892402629997261095088)) (node (node (lf 6375596055) (lf 16644636744) (lf 6375596055) (lf 6375596055)) (lf 106115691372719) (lf 53332690034775) (lf 141304224555201)) (node (lf 100617059360931) (lf 1630279) (lf 131407143297191) (lf 3424565))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 62125695672361) (lf 1695823) (lf 62129856897071)) (node (node (lf 6789122479188201341064) (lf 109962437656616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 53332287348809) (lf 141303956185305)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 35738356260897) (lf 140202833862871) (lf 3482023)) (node (lf 128104984289417) (lf 127008023060679) (lf 62129453998121) (lf 3375425))) (node (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (lf 8855301943827497320592) (lf 16040845519) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (lf 11658630518499585654812) (lf 1008925627905540248) (lf 16980484317)) (node (node (lf 1306066984232058915) (lf 16644964464) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557105825) (lf 53332555735073) (lf 3293455)) (node (lf 102816082649251) (lf 114912455614601) (lf 132506789159081) (lf 3457353))))) (node (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 128107668971721) (lf 9150634525732254580904)) (node (node (lf 1812111379) (lf 10201636888) (lf 1812111379) (lf 1812111379)) (lf 1387141674337476628) (lf 62128917192781) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 16912924726) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 122610379350219) (lf 8523604031)) (node (node (lf 1351717) (lf 17047715966) (lf 1351717) (lf 1351717)) (lf 9445602264933595545776) (lf 106390194929469984315408416) (lf 3211543))) (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (lf 12685025453) (lf 129206375243971) (lf 59930565189709)) (node (node (lf 47830433718291) (lf 12080701492) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 5973254165) (lf 111225898279994892218925104)) (node (node (lf 12684894365) (lf 128655746220096) (lf 12684894365) (lf 12684894365)) (lf 35738356211743) (lf 12839366271999406604316) (lf 141304359002353)) (node (lf 30239724199971) (lf 6778593349) (lf 15638241477) (lf 3408169))) (node (node (node (lf 79791760533807327459983364) (lf 3539301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 14027432139) (lf 9298240007368016167116)) (node (node (lf 118209782145171) (lf 2031633) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 122610110881943) (lf 2040037)) (node (node (lf 10671579287) (lf 16644751446) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 69825498701911) (lf 9482770506747171700960)) (node (lf 8486285992611741450374) (lf 47834057990211) (lf 130857387475110) (lf 3408183))) (node (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 7449731143) (lf 69826438291535)) (node (node (lf 7969822190145161560200) (lf 16644374568) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466222637226) (lf 5973286937) (lf 1040475)) (node (node (lf 123708011454623) (lf 16913301604) (lf 123708011454623) (lf 123708011454623)) (lf 96718788228421268288241696) (lf 122610245099679) (lf 3211529)) (node (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 136905372803303) (lf 3359043)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (lf 3020251173) (lf 8560262138234951729288) (lf 131407546245323)) (node (node (lf 10403094675) (lf 12885991488) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 2214830101) (lf 119859250413626) (lf 2214830101) (lf 2214830101)) (lf 139100906021037) (lf 122060556427466) (lf 141304358756543)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3424537))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 129207314800843) (lf 13429734148749316948012)) (node (node (lf 47830836371475) (lf 15033491552) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 186922882859028) (lf 141303419363537)) (node (node (lf 14832607389) (lf 139650862661696) (lf 14832607389) (lf 14832607389)) (lf 69823216705591) (lf 139103053766861) (lf 141304358969569)) (node (lf 88858040197222780681601030) (lf 125907840311491) (lf 1612349146718330918) (lf 3522857))) (node (node (node (lf 7379382255801213173892) (lf 3457383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 14027432133) (lf 9298240007367613317292)) (node (node (lf 7896026205551422750854) (lf 109961363914776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288604825) (lf 118761685827734) (lf 138555109966004)) (node (node (lf 14966579351) (lf 128657491050586) (lf 14966579351) (lf 14966579351)) (lf 140200551866527) (lf 69825364451415) (lf 3162371)) (node (lf 89464347826477860678582308) (lf 98530627489893313900199942) (lf 57731273498665) (lf 3522871))) (node (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 14966989007) (lf 140203907735787)) (node (node (lf 10404224882845128286226) (lf 128654940913716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466155389082) (lf 119311441666201) (lf 745531)) (node (node (lf 8264866511433774596240) (lf 16644882534) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421873) (lf 140202699579551) (lf 3244301)) (node (lf 10994736874783114616866) (lf 99135754527527676485877828) (lf 136904835915945) (lf 3490115)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 50032947060803) (lf 130857723322538)) (node (node (lf 3556941843) (lf 15704563818) (lf 3556941843) (lf 3556941843)) (lf 1396146674501730326) (lf 123709085556937) (lf 1974385)) (node (node (lf 6241361941) (lf 131953878499386) (lf 6241361941) (lf 6241361941)) (lf 7084401006900703232156) (lf 120960977551514) (lf 140754602934462)) (node (lf 8412526037914533249156) (lf 1450199766641705027) (lf 9445746397715736690848) (lf 3162395))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (lf 7449485359) (lf 5167996997) (lf 132507057873069)) (node (node (lf 84023517438318590189256710) (lf 2031623) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953542169) (lf 52232775721031) (lf 132506789224625)) (node (node (lf 2080595991) (lf 126457259802696) (lf 2080595991) (lf 2080595991)) (lf 106115691405487) (lf 1008927827197264028) (lf 141304358772929)) (node (lf 100617059377319) (lf 1026930679425286276) (lf 131407277777095) (lf 3211569))) (node (node (node (lf 9887797121271134814212) (lf 3506539) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 15906480325) (lf 62129856929839)) (node (node (lf 119307280507017) (lf 16912678936) (lf 119307280507017) (lf 119307280507017)) (lf 7084382990303170461848) (lf 6510288983) (lf 16712016089)) (node (node (lf 53328528793625) (lf 131956428636256) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588483047582) (lf 123710025195727) (lf 3227907)) (node (lf 128105521160357) (lf 127007083520195) (lf 62129454227529) (lf 3178813))) (node (node (node (lf 401425) (lf 3277179) (lf 401425) (lf 401425)) (lf 132504104607913) (lf 16040714443) (lf 132507192058063)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 136904298930329) (lf 17249050813)) (node (node (lf 2617548835) (lf 16644915306) (lf 2617548835) (lf 2617548835)) (lf 141300197744817) (lf 53332690051153) (lf 3162383)) (node (lf 102815948431523) (lf 110514274869385) (lf 128108474212521) (lf 3375433)))) (node (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 12175328519692063703115) (lf 1941613)) (node (node (lf 86321931657363) (lf 2064389) (lf 86321931657363) (lf 86321931657363)) (lf 104465954168982) (lf 8265082710607389065360) (lf 62129722499121)) (node (node (lf 10537361557) (lf 109964048269376) (lf 10537361557) (lf 10537361557)) (lf 35738356244535) (lf 6241869901) (lf 70927023743041)) (node (lf 30239321546787) (lf 111063963566275) (lf 1603340847951945796) (lf 3391779))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 6241755205) (lf 139104127639757)) (node (node (lf 100615985504407) (lf 10201735192) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297269) (lf 1540279456911376406) (lf 9445818464107209818288)) (node (node (lf 10805829787) (lf 16913072200) (lf 10805829787) (lf 10805829787)) (lf 106115691372703) (lf 53332690034767) (lf 141303956250849)) (node (lf 127005338427555) (lf 56629748359235) (lf 130857454854342) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 3342703) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 5436465223) (lf 69826572574799)) (node (node (lf 7969714099905612644488) (lf 125355600674856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455803985946) (lf 53332287348761) (lf 141303956185273)) (node (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (lf 35738356228145) (lf 140202833862863) (lf 3514795)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 132506789404901) (lf 3408193))) (node (node (node (lf 1450129) (lf 3441023) (lf 1450129) (lf 1450129)) (lf 8855301943827497287824) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 11658617006051033448476) (lf 1117015867454455960) (lf 16980484285)) (node (node (lf 11208532131) (lf 16913399920) (lf 11208532131) (lf 11208532131)) (lf 141300197728433) (lf 106390194929471084095537232) (lf 3326223)) (node (lf 129204361715875) (lf 128107668906183) (lf 136904835670185) (lf 3490121))))) (node (node (node (node (node (lf 548899) (lf 3440973) (lf 548899) (lf 548899)) (lf 1053944578930204834) (lf 8560262142083443769540) (lf 9150666052578913616040)) (node (node (lf 1812127763) (lf 11275378728) (lf 1812127763) (lf 1812127763)) (lf 1387139475112755220) (lf 62128917192777) (lf 140203773452495)) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 122610379350171) (lf 14093889002892771967038)) (node (lf 55528894275619) (lf 9445602264933595545760) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 1122437) (lf 3391835) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 129207314784459) (lf 59930565189677)) (node (node (lf 47830836387863) (lf 12214919222) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558581) (lf 6241689621) (lf 141303419363561)) (node (node (lf 14832378013) (lf 131954281152576) (lf 14832378013) (lf 14832378013)) (lf 69823350956087) (lf 123709890977997) (lf 141304359002337)) (node (lf 56628003266595) (lf 6778626117) (lf 128108474179749) (lf 3424553))) (node (node (node (lf 79791760605864921497911300) (lf 3359079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 13758980293) (lf 9298240007368016167084)) (node (node (lf 118209782210711) (lf 2031761) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 122609976533143) (lf 2039989)) (node (node (lf 12819095707) (lf 16913186902) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 53332690001951) (lf 9482770506746634698944)) (node (lf 8486322024707362447494) (lf 56630151012419) (lf 1908841) (lf 3424567))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 132503030849709) (lf 7449862223) (lf 69826438291503)) (node (node (lf 1269787) (lf 16912810024) (lf 1269787) (lf 1269787)) (lf 104466222637210) (lf 53332287234073) (lf 1040443)) (node (node (lf 106113677893785) (lf 139653278580836) (lf 106113677893785) (lf 106113677893785)) (lf 96718788228421268019740704) (lf 140202699612367) (lf 3227913)) (node (lf 8560118009301034107016) (lf 8486430125394151096454) (lf 132506789404873) (lf 3391811)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 8560262142083443769480) (lf 130307900137643)) (node (node (lf 10403111059) (lf 13422862408) (lf 10403111059) (lf 10403111059)) (lf 34638441930775) (lf 123709085573321) (lf 8855513644349823500462)) (node (node (lf 4093911069) (lf 123157785346106) (lf 4093911069) (lf 4093911069)) (lf 139100906021021) (lf 999920078253801626) (lf 140203773386943)) (node (lf 95119098552483) (lf 1597507) (lf 8302034753247350751392) (lf 3473689))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 129207314768067) (lf 13429720636300764741676)) (node (node (lf 47832446984211) (lf 15301927012) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 186923151294484) (lf 141303419347177)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 139103053766813) (lf 141304358969537)) (node (lf 96218610196643) (lf 125907840344261) (lf 13208364209916567142438) (lf 3162411))) (node (node (node (lf 7379454313395251101828) (lf 3506535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 14832771277) (lf 1957999)) (node (node (lf 1253401) (lf 128653061865496) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 999917878962077846) (lf 17249018089)) (node (node (lf 14966841503) (lf 16644784218) (lf 14966841503) (lf 14966841503)) (lf 140200551833775) (lf 69825364418639) (lf 3187075)) (node (lf 89464347826477860678565896) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3359035))) (node (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 16040730831) (lf 132507192090831)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 136903762043033) (lf 1702429935492874298)) (node (node (lf 8265006124671624773776) (lf 16913317990) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691389105) (lf 8265145767599913156766) (lf 3260685)) (node (lf 10994736881380318609451) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 50033081278531) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 16107217008) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091735) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 6241624093) (lf 16644522042) (lf 6241624093) (lf 6241624093)) (lf 9298010295745849426076) (lf 122060489179290) (lf 140203706269886)) (node (lf 8412526040113556504708) (lf 13356277955) (lf 9445746396616225063072) (lf 3277083))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 5436448837) (lf 139104127639781)) (node (node (lf 87421443301523) (lf 2031751) (lf 87421443301523) (lf 87421443301523)) (lf 31339638497305) (lf 1540282755513507910) (lf 9445818464107210014928)) (node (node (lf 4228112411) (lf 128656283091016) (lf 4228112411) (lf 4228112411)) (lf 106115691405471) (lf 1135030266232406172) (lf 141304224686305)) (node (lf 127005338443943) (lf 1026932878448541828) (lf 131407277777063) (lf 3375413))) (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 35737416622121) (lf 15906611405) (lf 69826572574823)) (node (node (lf 119309428007063) (lf 100066832859176) (lf 119309428007063) (lf 119309428007063)) (lf 9150449853405433594024) (lf 5973401673) (lf 16712016057)) (node (node (lf 53330676293663) (lf 16644833376) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 140202833862875) (lf 3350935)) (node (lf 101716705222793) (lf 118211393167559) (lf 62129454227497) (lf 3277117))) (node (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (lf 7084346957107568115856) (lf 14966972615) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 136903761928345) (lf 141304224653533)) (node (node (lf 2885984291) (lf 16913350762) (lf 2885984291) (lf 2885984291)) (lf 141300197744801) (lf 53332690051105) (lf 3211535)) (node (lf 129204227498147) (lf 119311039013063) (lf 136905372803273) (lf 3408201)))) (node (node (node (node (lf 73733) (lf 3473751) (lf 73733) (lf 73733)) (lf 12684992683) (lf 120410416455883) (lf 62129722712165)) (node (node (lf 810733704834072708) (lf 2064517) (lf 810733704834072708) (lf 810733704834072708)) (lf 101167352037526) (lf 8855378520966094717072) (lf 111225898279995991999184976)) (node (node (lf 12684861595) (lf 123158187999296) (lf 12684861595) (lf 12684861595)) (lf 35738356244527) (lf 6241869853) (lf 70927023611969)) (node (lf 56627600613411) (lf 1613893) (lf 1603340847951945764) (lf 3227943))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 7315497029) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 12080783412) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719529) (lf 12617996333166656798742) (lf 9445818464106941382832)) (node (node (lf 10805829783) (lf 119861129461846) (lf 10805829783) (lf 10805829783)) (lf 140200686117047) (lf 69825498701915) (lf 141303956250817)) (node (lf 127005875298467) (lf 47834058006599) (lf 130857454854310) (lf 3506485))) (node (node (node (lf 647215) (lf 3375473) (lf 647215) (lf 647215)) (lf 62126769446953) (lf 5302214727) (lf 69826572574767)) (node (node (lf 7969822190145161576596) (lf 126455112319016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559963) (lf 48934106505241) (lf 141303956054201)) (node (node (lf 87045020344130017658339344) (lf 128658162139236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356162593) (lf 140202833862815) (lf 3547567)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 136904835916005) (lf 3440961))) (node (node (node (lf 1712273) (lf 3473791) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 1712209) (lf 131407411994831)) (node (node (lf 120407194820755) (lf 128655075131446) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 1794139) (lf 16980353213)) (node (node (lf 11476967587) (lf 139654083887216) (lf 11476967587) (lf 11476967587)) (lf 141300197728417) (lf 106390194929471084095537184) (lf 3391763)) (node (lf 129205167055019) (lf 128107132035269) (lf 9150666052579048063176) (lf 3539273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 1234000593027235859) (lf 12080685108) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387141674136010772) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 121510733373595) (lf 141304358887647)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 141302345474209) (lf 3375385))) (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 120410416439491) (lf 62129722662989)) (node (node (lf 47832447000599) (lf 12886007872) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813353) (lf 186923151458372) (lf 132507192074449)) (node (node (lf 12684861589) (lf 16644571200) (lf 12684861589) (lf 12684861589)) (lf 69823350956079) (lf 139103322218715) (lf 141304359002305)) (node (lf 56628540137507) (lf 112713432342723) (lf 1892455) (lf 3457321))) (node (node (node (lf 110512261243017) (lf 3408231) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 14832738507) (lf 8855504637150434525356)) (node (node (lf 6715326495144419672198) (lf 2064401) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 122060287959238) (lf 2072805)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 140200551866551) (lf 69825498701903) (lf 9482770504547611443392)) (node (lf 8486322024707295297670) (lf 56630687883331) (lf 62129454243941) (lf 3473719))) (node (node (node (lf 1433759) (lf 3506545) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 14027448523) (lf 110621361574202983892762670)) (node (node (lf 50029725442067) (lf 139649252048936) (lf 50029725442067) (lf 50029725442067)) (lf 855787295844155546) (lf 136904298930391) (lf 876635)) (node (node (lf 123708011454617) (lf 128658296356966) (lf 123708011454617) (lf 123708011454617)) (lf 96718788228420168508112928) (lf 140202699612319) (lf 3178765)) (node (lf 1400875) (lf 8486466157489704943750) (lf 132506789404841) (lf 3424579)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 8560262142083443753096) (lf 131407411765419)) (node (node (lf 84672462880915) (lf 15033475168) (lf 84672462880915) (lf 84672462880915)) (lf 1396149973103861798) (lf 132505178595529) (lf 9372026984762365821102)) (node (node (lf 6241394717) (lf 125356808634426) (lf 6241394717) (lf 6241394717)) (lf 139101174472877) (lf 122060556427418) (lf 140754603065566)) (node (lf 125905692598437) (lf 5033730115) (lf 9445746397716005191840) (lf 3490073))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (lf 1433647) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 47832447049751) (lf 15704580202) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 1531274456746983444) (lf 141303419314385)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 139103322218701) (lf 141304358904033)) (node (lf 100616656707747) (lf 918844288368394372) (lf 1612345848116068390) (lf 3195179))) (node (node (node (lf 630813) (lf 3539303) (lf 630813) (lf 630813)) (lf 16040583343) (lf 15906513101) (lf 62129856929895)) (node (node (lf 84628054252200188107210772) (lf 131951596797976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184537) (lf 122060220711062) (lf 17249018073)) (node (node (lf 8191210140627843104918) (lf 16913219674) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833759) (lf 69825364418591) (lf 3195139)) (node (lf 128104447402149) (lf 113812943986883) (lf 62129454243881) (lf 3391803))) (node (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 13893198023) (lf 132507192090799)) (node (node (lf 10404369013426501156891) (lf 16644472884) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738222026805) (lf 136904298930377) (lf 17249050861)) (node (node (lf 8265006124671624741008) (lf 139653412798566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197744825) (lf 9371954918370892693662) (lf 3293453)) (node (lf 102816082665643) (lf 99135754527527676485861384) (lf 136905372803301) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 12175256455500821782594) (lf 129758144315562)) (node (node (lf 3556974613) (lf 2031621) (lf 3556974613) (lf 3556974613)) (lf 105015642742935) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 85837127663781805736280084) (lf 16912957498) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808193998979228) (lf 1810525) (lf 2105473)) (node (lf 8412526040113757855876) (lf 13624713411) (lf 1876069) (lf 3490077))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 6241787981) (lf 130307900350669)) (node (node (lf 100615582834835) (lf 2064391) (lf 100615582834835) (lf 100615582834835)) (lf 35737953443865) (lf 12617996333166656798742) (lf 9445818464107210014896)) (node (node (lf 4228112407) (lf 131954818023496) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 1826911) (lf 141304224686273)) (node (lf 127005875314855) (lf 1026932878649892996) (lf 128108608413863) (lf 3391797))) (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 62126769446959) (lf 8707854109071898132676) (lf 62129856897103)) (node (node (lf 101715631349897) (lf 102265856147496) (lf 101715631349897) (lf 101715631349897)) (lf 9150449853405299277976) (lf 5973401625) (lf 16711884985)) (node (node (lf 35736342732825) (lf 16913268832) (lf 35736342732825) (lf 35736342732825)) (lf 35738356260913) (lf 123710025195679) (lf 3449251)) (node (lf 128105521225897) (lf 127007486189767) (lf 57731139051561) (lf 3350935))) (node (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 16040714439) (lf 140203907735759)) (node (node (lf 120407060603027) (lf 123157516910646) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977629) (lf 1117015867454570696) (lf 141304224522429)) (node (node (lf 2886000675) (lf 139653681234026) (lf 2886000675) (lf 2886000675)) (lf 106115557171377) (lf 53332689952801) (lf 3244303)) (node (lf 129205167038635) (lf 128107132035271) (lf 136905372803241) (lf 3424585)))) (node (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (lf 15906218155) (lf 129206509478091) (lf 62129722712141)) (node (node (lf 810733705035423876) (lf 10201653272) (lf 810733705035423876) (lf 810733705035423876)) (lf 855785096552431766) (lf 8855446076609906966672) (lf 111225898279995991999184944)) (node (node (lf 14832345243) (lf 125357211287616) (lf 14832345243) (lf 14832345243)) (lf 35738356244511) (lf 6510321741) (lf 70926084087873)) (node (lf 56628003282983) (lf 5167947843) (lf 1603338648727093284) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3457381) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 7315628109) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 12215001142) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719513) (lf 1540282755446259734) (lf 9445818463007429755056)) (node (node (lf 12819112095) (lf 123159664394326) (lf 12819112095) (lf 12819112095)) (lf 140200686117039) (lf 53332690034719) (lf 141303956119745)) (node (lf 127005875364007) (lf 56630151028807) (lf 1071984270166769830) (lf 3522869))) (node (node (node (lf 9961593105864873607174) (lf 3408241) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91880723694654925561987088) (lf 6375989323) (lf 69826438324327)) (node (node (lf 7969822186296669536392) (lf 128654135607336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399583387) (lf 6510288969) (lf 1153058409375531192)) (node (node (lf 106113677910169) (lf 131956697071716) (lf 106113677910169) (lf 106113677910169)) (lf 35738221944865) (lf 122610245099727) (lf 3383707)) (node (lf 8560081976655523119240) (lf 127008023044291) (lf 128108608659657) (lf 3522881))) (node (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 31339638464533) (lf 62128917192783) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 131953610063926) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 6376087579) (lf 1153060608667254972)) (node (node (lf 11476983971) (lf 2064632) (lf 11476983971) (lf 11476983971)) (lf 141300197630113) (lf 106390194929471084095471648) (lf 3522835)) (node (lf 129205167022243) (lf 128107668906181) (lf 9150666052579048063144) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139c2634b17843209e258ac15b05660d8a589c12b0a6a2c4602c8316961f011c0704b0d8856142a585c47908d61af2584c6b708da1afa583c42b0cfa1842582c42b08f52c0e02380e29603183428947b990da1ee2428c87510a12bfe0a382e495fb18c4319805a90c707dc17147738ee6017a11dc23b04720a3a3b7c05310561dba2c4c5890d7d113e35b844f0d791ece431886510611d460a08388897b029c1548293150612f23a7c74f000d097e12f80530ea21eca57dc1fd05c52be60b2838495ef17ec27a86de95eb022c08d809c95e705f40ca4af1808e0362577c17f05c52bb602384f501c12bae0d385aa95d317ec27486de95cf07fc17149af87a2132a42ec5610e29058e09d811902d5053e0b180ff029d211634e885d108919162fd86de8c830bac171811d135d18fe320863e8c87190c02c86448fdb21bc3f64ae58caa16aa571c1b705312b862ea8a7a95bf06f4150464780ae01543234add87c611a423b86b88a6314bc298805a95b715042c0845b09690c4e02b805906252b6626984a686770cec05d829a95af113c24d4ad586360a3a50bc039142d2b4e33c83490e212b4613486790d792b3e26f8a78959b0d3c3894acb83122b1c54b4ac9916a01b23b9c86f0ee52b1e4f58280958b0e5c2184a298b5228a42cd4ac38a722aba560c4a7107e167a55fc34705412af655684b49577272414749f18b8e0e8c1f589f1094d2ae6390870e956f09743514ab58b8e166a407c86d101d20f6436883c8f1721b43c54a958b962a523fbc86d0fed1f2e3f087ca8fbf005c04687de95670b2c1c04ab18e4619c43874aaf896a16a4556c84b10392a2626c8a88955719343084aa990ca218a553c3c113e712141f54813902627cc1414aa58c3a1672551c0a7055a29f41928a8305212a8614889cb051d1dde3bb805e953f1c9c51f4833906a20ca54ec01702021f7a42ec87910b92a6e34886109533193c2d44a978312167254ac1890b3d2a4e4f1880a952313840ad857c951f025c1424a8d834216aa545c4df151312142bd47c590da1f12543c87b109321b44244a85817e0382541c81f106a1f22540c3c1074629fe25a89b5094d28b651684a8945706245154a7d814e12e253bca77050529ee12e869e94f30e8c2534a77902e1ed253ac64d0e1d054e0a9858094e706f42e14a71837a17023efc4310a291d763ae87de94df10c42894a6d890a1a72535c71f090a1a8a534c65f0b551f0618d82908f0f06842d746238c460e942cd41578f8221e43c3409582ae0254067474f90e21d3a3bac77500bd299e109820d06cd299651383ea94c7055419183649193025c25548c591921b0446247678ece014a530c5370b21297e04b84a894bb0e8c2cd474d93f2166a3a5c74d0e95296e1e084b494b3025c1414a578746166c52ac83f094d1ffe43787fe94a70e5c22283b494a30af4527c1b703c527ee18889fa949b19d40dd85bc94971c3c389834113b128d61f08a34949311441d74a4788a20ed2522c6750d79290e15a803f01a124ce52189330bae2372521c5c90b9623621fac4c907ea133a520c13d02920e1a4d9c52d136528fe19e8712947b0b2c0b380e0947713c42c94a3987ae16ea51bc5e50b791fe643287f8946b19cc2dd4a338772170a518c199051d28be33589d6903721b440d4a2d936a12d240bc879102d28ae12e81cc9453278c41c477b878216a23aac05f0eaa1dea513c84510f21fca50aca15095d2036406887510591d5e3ab87f6944b0404175463f8c7e016a3d5c75d0f551e9643687a4944719542d44a2186620a6a50fc1b70b7928761a382e4943715a450cc6850e1d285e125806c942b203c2c187578eae20ba509c7b70fb51f4e3e982f88f6f21d43db4a118aa2132241dc87510751e3e41a878e941f15643894a0d8f8221e43ec479390de1e4a505c14d06a5282628b850e940f0c2417247a78046007c25547598eb21e9a502c55f08561452501c30305c928064d087b493ff0b1414e49fd885a14523dfc75d0f7d27ee187805a8eb71d6c40949f9895620fe41f8865102127de14289f5902627ce41a87bc93e31fd44f7c875101927b62cf89eb937a1eea43bc87910ed27a62b084ce8f3b21ac3ce47cd912e1b0444d475f8ebe1f323fdc75b0ff511961e484b508ca16a24f3c3d90b811fc643587f093cb1ed44f1c879108927861d1859e93b311dc4ec49df83fe18624eec1b10bd617024edc6690c312766127806c93af1ca438749d58892144a4e9c2a50b8e09740d081890b56072c42288790f4127460f782e6939f19dc4e6c7230e1d272e05780ad138d27263e3884b90ca212a4e3c1a70352263e4c78006938b0b8428a49c3869615ac38a49c18202143a4dfc33505c926f63ac883e9377029c14849b983420a3a4dac9b5102d26de378870e8e1b1c3417249b58ebe202a4d1c0070316268a4d9c52b00b526c6186899e935f184c30c822b0892016a4d6c24b030126ae34186128eeb1dd43b4c0530ea31d443b449a98c9e16aa3a5c74b000d269e2168616934b001c4d1c0530e9621bc3b349a190f21f024cfc63d0c76016a4cec42b13371594285499985fa0b924cbc9570d8225524cac3cf1327109c1cd49918de21c4a4c7c05f0e9e21c43ba498d8eea017a4c5c3970c21262605f84ca930f25844b585c712f126164a184d312a9) (q (ReplayFast.packedGroup 6 0x102a5c3c011002600da105c6690b7907ae13886ba82eb05d410581ea970b1e4441040858f26021252cc2b314b10ec61f8839507612a962ea818915492e0e360897a97031a5c0e5407580ea01cc3504b7f8ee61d840164b7d8a4e15442c74b7b80a620225bcc61d0b35146e28d84a696ef0ac44934b1d85de2c725bac4d309692dce31386a296e30adc0ad836496df18a434f4b6d872e11141d84b6b8eca1daa5b4cb6907d510f6241843d0d3902ce0ac81130af9020604080b2915301d44544b69902e1fca409c2b310252d9e3dd884b10450f2e3f783ca94af0bbc52b4b6396c6142a5b2c5210f330264254415d890615ea098c57d0af604c40ae84830f312d8e0a3851296c3160421b857c96bf06e414c4b5d8a3225325adcb27131922f6221849a81db22f4007801300221f5a042c133010a03b25acc5cb0b3d2d5e008806c96ab00443f44b5384e21afa5a8c08509712d3e2768b1e969b024c2544b4b8a8612e2594cb290dca260a53ccb2710ad290e3de878f0eb61eec3fc809709c200fc1d18a79148615e41f74b498ee626343bb80070ece2c9c1cf4b4782fe0802594c6e51651204e1778b148473204c2544233846608e40e544af8ee626343b38b27074a12ba1cfc39f094d2d16363896096870e8c2574b15812e2c545098282968307d43094b3f85de2cf60aa836285e70bcc59dc09905052ce60a08386966f004c0078038966b00fc1f74b338c4e120c34e4b3188e22b12597c8f10d8223ba596c6690b752cae4c18b298d822602593c5210a3e1da2592c6c1129927de04b89f710ad2c8e2eb89e09643239436088e290af138452f462b8c56014c42b4b1f817e13220cec19f033a263a58ec25d06c12c6e05f829a94d306845344b178d8e1b0c4bf4af7901a129a579c9790ca225ca497c4d309aa24ba565c2ab051d2a061e08aae94af09741588360948f0cac1484a238bba16ea506c6210ed1280e03a80710b01254648b86c11229252612e8834928f1b044c1493d8d8223c23ccc7530f3122e63608944916b147c1d284a690db0bbc436454b916a22e44a4854b127d22e629e8543127922d64ac89470a722542458c1f10c2922be2b4856b002522b62358475081922ae0ff86409153120c23f8774914f05040b548a5849209340c048a38376170a450c1ff15fa184a44fcafd0c21227603584710c3221941004899807600dc265489588d6127a449c1470205224623c8691111f019c2b7488d80ca01842b7488b8d4a1ab4308488982960322443c4b915060a4a442c14b019501de2ea8960809701dc025488381860a6a43cc277044a21d610c861290e7015c0814871807600e42e1486f8c222194325419182fa0642436c2b103120a02435c42d07352196308821f0c3121660ad82b706cd064610d8190906b0c6c15581a1051e28341b0482b8b962b2a412c4d51501208e2e38a228037225400d481f911620aa402c8891049200644e88228fd7223c40f47e9913220123f3c89310011f9644687ea8faf221c3f4407b91061f9a037c8910fc901b644287d6806b0cc45014025804a00d2014c029148d013611e807a809700940264049804a0122022c025009500b6037802c808301bc020404380de0112016c02d008501060168040808b00b40224013802601b2008c01100d9003e007806c803722c400d482b914e006a412c8a50035208e45c801a903f22ac00d4805916a006a400c8af00351fae454801a8fd3228c00d47e7913e006a3f2c8ad00351f5e450801a80c7018c00d406180c2006a01dc03b003500e601c801a806b00d400d406580ca006a01bc0370035014e3eb805280bf20ac02f475390b21d4a003c86b000d1e1643587848ecb21ac3b247e390e220023d7c8710f5d1eb643787ac8f0321bc3c0477d90da1df23bfc8750efd05e643a8178810f21d404347e190ea20923e7c8750f9d1dc643c87708f3721e4411476d8fc21db23c8c7e10f211de641a8778822f20d408b4797906a207a1c9c86507251bb643986ec8883201422043938fd20e4a3bfc7e507251df63f383928ef31fac1c947718fc60e4a0bcc79b02f1045e3cb8116810f1df4043476d8efe021a02fc77900bd014e3b880528ed71dac02947538eda014a003c753000d272e2e48a56805f00bc4e549c78062271a56ec03b15b9292e01d8a4a812b0acc04a4aed85a22bda572c5c715c92b5e1688aec952f0afc19d4a498b962a5a059c02f01650576038815c816300bc05841ab806206aa1e5c03307950f3601983cc890f01d42434043803a010a020c01d0081122603a8488808b00740224a4784362bca03dc07b162d01f603e8ad6805700ac52444a18056291a24fc07d09410f9e01d83e687c700ec1f143e580760f921d9c02b0765013601a804c893701f424d449d80fa127a04ec07d0939009e013809c84ef01ec13b427580f609d213dc07b04f505a638c899680f301e40b4416f80f205ba024c0350091012e01a804a82d701e40b549d980762762063c037018d032601b80c8838b00e40e241c180720702065c03701950ebe01583ae813f009c04f427980f609e20cbc029032d05b603c816c838f00e40e341c38072070a1dac02b07690ec601583b0876f00ac1db4195805206520c9c02903250646014819082c701e40b14af5804e2bd2562c4451589294e0158a529633) (ReplayFast.packedGroup 6 0x1a0c645c6e712e9322646280110026003c400476d854a231c45b80a7012e135c53b86eb14fa0bb417b89171032208417289ef0f6e03942558a8f0daf1db423044dd918a14dc360894512da1b0c4b1829905420b1436b86d5058e239402488d31112172c26e801712760f9c205840d08960ed22acc72b141e2314273855909921c3c2638c8782922762642c8c5069e0d3450b80110026003c44c8b870dae0a725f0c5690e261c543678be09907011c0f24c81808e078a63fc24d166f231459b4c7d8d8225b2521c2b514852e6e30e8b9a8d170aa44dd46258c4a2ea2344c68900d61a2a098ca0302612fee38f8bfa988f174c6234b9585622e52521c5d7148511860108460974300cc5d04b9b8e362e6a63dc70116510676018819c94ef0aa453b4c178562305a5f9c2b117e5227623c889c977717345dd4c538cf6170a5a3c245168d086e2378c5282fb05f410d4b8d811a2e3263cc40b08d2103a40fc8c50022003c009881e947328e463b4b23811a2c8a63bc8c5001e004c008887098eb240c360890098e7238c0db896a942f231450b4b3780222cda638c98316962512637c791102931b6152828098d70d1c14c4b5b8cb22d6a634c01702051f561928c2a85f71f5417d4c6783fe184a632c9ef094d318e0d7829898c300540134755866e1c42333c7550ccd28de3388a3698bf2a1c38242b78bae00fc15b815b04ba12142c0882f10621e943fb8aa9039a2cd42cc8a6a98bb032442d4c5b832e06025a5c4d316953166314876698af0aac2e581a10b56213c3e58bbe98ab07940f1817b0329314e1cc83e498a32c9c3b1477584ae1dd22a7c7a503990296052854f0971313e216850a97f72fec2c04c4d84220d820e8c2a103a20a6a625c10105d12dee5bd848894bb174c52e4c498202144a623c48507461a745cb859a988b0a9c4154c4395de070232ec32d0cba1c12620c0e301c202240654b9f881a2e7c2074c3f84e61ada5fec311133d216e14e8bfd05350c1e0ff8616860b0c14183805a8eab1d5442d49ad8c1608a44d68640987b0c0407c812c94bf135c52f44dd89ba2a0252ec61d14b930ee22a812b00b530e60da85bc986f0d043894c358e4e22fe343833f0e21201645f8011001e004c4024c339252245c56a8902985f16f461785ba98630f4c01d4c2f87a606f401d4c2d89a602645c8880d095122ee45d80110026003c03d4c2b854a0a3a25dc4830a3e12ea5c8c1590a4215f241ac25d0e3e20d23bac25b0ee900260048b90970f00245c34b3780122cda450c009114122ae00488aa80c70024031488d8012223244fc009113d01860048060806f002401b40658012019201cc0090071226600488988077002401d4871801221c231fc0090c7d14c600485308c8300243204afd80122bf24fdc00913f526ce00489b280b7002402d499f8012267a4d8c009136129e604b815b0512034453c8763008530a6095811f05cd309e08e8102840f081c116421b84360802612c12502d5268e2a783290e0912ee2a1857a88c30e941d089a2846712ec23084b8833f067c11985aa94c312e453080ce984706241424c21830a0a1215ec2bd053d27e604b89f8983f17dc36f4bc18cfe2f0260ec67b0e21306e39187109647050c06449f9874627e4591428985ea062c1444c1987ca133a60bc2ef1055305606282a097cb2f940e1400d801a20025f2c24d17c9304e0ad80ce98231c8c3894c0f8a7212e25d2c3c1174930362858c0b88f21842604c6810aca1c52603c24104f1301638a86a50e25300e03380c898030d843ae881497fb092c0e14237846e2ff25ffc17305012ff6118836097f71a6c1b34a6182a229825fcc4d714f92fde12e8bf5890a1a825f9c2f5030e0a025f8c34905c52fbe17a8281041b08341b0476d81261db25f6c5e70b792fae0fe82ea97d313142034be796d601025f2c2450c252f8e0fe861897c311dc2634bdf849e0d4a5eec1fd06920baa5edc20305d12f661528323015e0a4259dc2f716752f5e2a683bd09692d0e2718b429487025c5214bd58e7a17d436f4b2383122c8a5e9c1c10b792f460e085c285f30be43eac7530fa92f36148841794020a0a1c7c38f082d003636087e8801702bc25c4009801a002c0048bcd0fd12f3e07f85150c1e0baa5e6c00d00160024360880097970cdc5e4c30305c52cfe12182768cb70c7c59f44378e4e292a21ac65b0a9a1c121b1c539151104361b2810d06c10456392870e821f10d421b84a6821704541b1810f021612a208ac115022212a25e3c4eb0991229e16588a6978b15543894bc38a722eaa5e0c1fd0c252efe192828e977b156c4e74a438312290c1424bbb87822a6253bc4d7012e29dc53e4aa389ae2a8a5cac1890baa09745ca87dd06c12ee6269815b14be20342be4bb7874606245604bb58bd20f8a5d9c3370e5a1c4a5d8c3a5074226924dac4d314fa26d442b4baf828a0d425d6c14102d92eae38f8a889753062c2ce4ba780ae01543244ba589762ab42d743ed944e0fb25d1c5f5081d2e861e383c9131d2e7e1ca83e6973b12642ca423585ca08741754177846a05dc0f44b9b8baa19442cd8b9995c22e5e41d885e972b20f42ce4b93868e0b8a460c8c10022003c3f54b918a1e1454095844700b5268e0c289a2971f292c2634b8d8286031a5c5c291046e0a4a5c4c5f3008e))) (q (ReplayFast.packedGroup 6 0x2a4c49d80cf0142052c25c8819103a208440d883b13de1edc3ac87910eba20bc5c884dd11a620ac03f87fd02a205b4091857d02320b9425289170b360bbc5fd482b854a0ac448188e50532011c0d988ad19111ff603f80911606038c472803d145501fe0a5894509a6231c45b889b095212ac61082890a32147c1d0894f18461d9c2b288e50e96322403f80cb0edb06cc14c44dd812e0acc60940cf8d821b0c4b1895712f614dc549893b09a624a436288f1053631d415284dd12ea193c37389d3129e23942b3816f15ae234c053809702b629f45c280ce82df05b40b78121008e037a26ec6c30d82258c36288f112ae24a44bd8537053631d4549893b09ba1db46448641122e0bbc18d88131292234c4728ad7008e05b409080de8c8323140fe86408edb231429b892911e205042b38147129e1db437588d3122e037432082e503ee1e1e093831689bb11d42358471080a21bc2298610851b1b042ac896d051a1374388871308f219ac33c89751912159c64844dd8d82255c36189630d8a23c43c38c750ffa327c4158929066e0cfc26e482b993e0c641aa82ef122e0d2464486770e1e14dc2b4856508e225144a781570a32234c373882512ea24ec43285f515da09d458547fd8d821ff44ba882b0e1e093c33b8c890696325a415c14d105632242b28c9090572b4c64b47fd8d861b044b189570f0e31d436288f1145e19ac0a6882b19122b4c19f87fd125120ae29b86c50d8223c4361896317c215942388945129e184428c861b104a326a3fec917145e053429b866b06aa0a941a8806b048e184c30d882b11ca17dc568807d188a29844a247878d820d3c1a6834709bb322448b86770e1e15943fe428d8d8215644ab86c511e225b44bd8a4b051a240c6428b8109ba0cf41a38c9c89bb1b044b6855912ae25ec525828d120632145c082ed16d21e1c36288f10e221c4c326868109ba32240e1814b15de0a6c48b82c1191932161628c850e221c4c14c829b0d02052c63f4c8596d21b043c389450d8a23c4361896306320d3c19e8347191224a448b86810e3e1c3c409853711a62a4c64a4b818d8225b42ac895712f6292c14689030d8a23c4361896311ca2e0418c833d068e24a448b871f05622c764368a1316392e0636186c112c61b1447888e50312292c4b6855912ae25ec146890316d21e1c2e387110e26193434084dd191206640a585ab0536211c15187b705012da61a68a648f0f2f8464287110d062e02146c6c30d82258c2e386c511e20a344a28b690f0e23940d082a7031220ac14087bb0eb2212c0e586970b552da65f086c50d8223c45b48b811912327e1a0834b193b24a4177891696d31a0c5b48711122e0cfc646c2ef12511e1e36086c312c61b14478828d128a2f84646868316d21c4448b833f0f0e24a2646c6c50d8223c43618963170232241a0834b12521e1c48b4be18ad21a043874b818d821c4c5f0856b19112da61a48a658d061c423c3c71f054a0c6c40988d309da2bb449d84df074612143c383b9098e29862b087fd8dd6253a3c3c5c707d61fd43f987fd1076278c3ae859b0b521a5c1b0428d8b8e134c14687130e1e0c64326824f0d0232241a0834b1252245c38f815705de234c4a488e515da24ec1e083a3090a29942d4428d89a6171c29b8a9312761e1c1e483c716d21eec3e3881d14c229f425c8319051a234c3888aed0c9a1a0c34088e5191206244e98141050224a417682cf07092da629b8a931276134c2e388c7113626f43ac884b16d229f425c88d3005e2bb42d588e5054e06245c08a4896d3134c463889b103220844f787cb14c20c64388864d0d061a042d58c89025e159c4e3894f0a322d32530c8c7116e226c550868b054e29823c3caaf096a193440e88210e22212c3e583190f0e1a2c530ca6111c92a4e26985c707820e8c2428b6914b5292e36186c112c625b44bd85c70ab2255c36288f112ea193c30e8a4b0e221c4c29b84790d1a09241268a93128a13742698c75155e32341e08c9b988a24ea646c6c105da0b8c64b4c4594ee234c5768c4511c92a4e64d871294971b0c360896312f625d430e896d0c9e15644ab86c511e22a4c63a8c8d128a292c494871f188e24ec2748c9319321c3c64dc56119213266127868c992715a45c7c3d5098d292e4628341067e32242b4870f14962e3c23984cf09da2e3428a8c918dce253a646c319191a24a419b8c96991b1874327871f188e24ec0ab88d315da324a0abc2a509a6029c04b815b1376055c0674a9386321874327833d068e24a448b871f182e311c40988e51276298657688d28ab31b044b686c312c61b14478872b0ab22514646831919221c3c326824f1526322422c86810cee11b44ba897b14c2240c1a38c978dd2245a530c5c7118e22dc44d8a6111a613cc2c9816712520a9464b883913c626842d483c71541325e5528a5d11ca3256576893a94c3029c04b84d7055226ec3e187c913de1e3c3cb84a90a2e2982549c72b19221c3c32683190d8215644a286c511e21b0c4b18341069e052409f834b125231d448b82a505de2a4c4698097082f105c4dd4a9389e6163c2c98517192a24ec1e084d50b920e8c2d48a93094d325624c8ad712f6324e4e988e499231b042ad814d0aaa32244a78349191f1bac48b4c8d8d821cac38887130ab615742aa894f1912) (q (ReplayFast.packedGroup 6 0x1abc2c7430186020bfc02d4217861a0c2c02d4213842e3132106c2130419330e0f982e297fb1c44389824908f2003a5aecb5d12a923164628bfc9877231461d4437918a10da004c8c500112e1e4628b869143231445048ab918a22aa44fc8c5113d00464628010801f23140074013918a004a457c8c5115d18fe462863e8a6323142984afd918a2bf24fdc8c513f526ce46289b2809323140244045918a01124ecc8c513b1016e462805a933f23144cf49b1918a26c2660c6c112f6234c49d892911ca13d460f4cbf962e32f64b186c112c132ee46282e305ca07dc07c805a820b231439383370e221bfc17182e50e26092423c81370a0a003c0824cb9918a2cdc0078013002200ec2df4a378ce228dc2dd83d7142d2a161618a84996f089c0ca4b55918a004c5aa4ac9918a15942b38ac8996b2fcc3b44cb38e2231fc1504b7b8b1e164c226809c860b231418240b38af602cc5bd4cb1918a17a4204840509ea0122657c8c5133e184a5abc4c7099e13ac0634aff918a016c4d984210a151f4e462801316ad118e239820f8a2a27a4285819f823e156209bc14d15fd044615381a10b9606242cf88391086278c4d087ab0f7e16ac2d7828f0526067c0e58281050a118c09b820f06ae04443b987d2988b005c00a83b500b206522d0c14d063225ec4c186e5122e1b844ba8cab11ca14dc19883431252322412e871b08e211d42d085c312da19542e7870510fa2aa434f861b0c2116864ef834303862c1c30c85bb05c21684622851289b3136452d4a878e0a2a1c2d54c5f8caa317c5724cad8e360c943824cab93061b8c4a74ca9929a1b8c4c04ca78c2e1844124820096df096c5b74ca5909a1e5c26c854314b5307e166873d183d328e2378399085d328600c84290405327e462842500b614a4079850e93cf17b44f34c9d81860a8264dc6870e2915660a18558992b053464a4c978bbe16f264ac1450a1d324e07c82e8991f17e46404aa188ca2a82646c6770e1d322e13286ba927b1b1449e4c878292023a642c2d1160522f623388bc988b11544374c23816a0182610c2c11827052c0a6829a97f713a410d49f3874627ca5d1c1bf0b792e160a685bd0b7611d450b49ad918a10b421280f90202016c4d680629703197c62b4b7585820a62568c1bb03012aae21683e294c323142fa849909de2f542c582cf059a0124525cba3081a0e542504a2b87460f044f9c5c91451272e26a89ca93a717d42778404934b111c218494989a614e42bd47c1854a1f0246ac90f0312235a415c2a505622352412c14906a11f1e28a850b023e040a384c0550a69156604681028a9f23143898c870e1d0fe62e983a309be27ca1f9c5c90b8e24da146c8c5001e2e1a0cec0b9004e038a067c3f307f2115a03fc6c30d821b144b1896d11e2226c45b88c70ab2255c14687170e5a1ca436686cf125225ec2e3807f019e253c0ce893b09be0e8c242854f128a131c1dc821b07d6142c3fa851718c906763608559051a1ca44b6807f12ae1c5c36686cf0e5a24a44bd80cf129e1dc4361840b12c61b14202840f033a11bc1cc83e709921c242878143011a322401287c700ae0164081831710491f1e0a18c89011a10c434187150f8e0d24325805502051c2636784c90d821cb449487290e2e255c36288f10d86111c29a843100aa192c3e387090d06183c6148c89122e031405e82ef18ea234c152831b16291f1e38a86130292091c644419d877225b42e3892912ae23c428a850b0a2e2c4c08f853508aa1f1c23b8c930c2225144ba864f0c3a2a645148847074227bc0ce47c78f8e13241e88143011a32240818025104b0d243fec1f905c51f1e1dc896d0b8e25141f3838d033a202c4f18a990b522aac4ba419d89a600f42e388c7116e226c42b84a915b22d34469809908c2011c472825d056207343d089e3102e16bc25a84650a8a06723b8c6950a2a142c08f844d0a691a5623384430939153e26985c707820e8c24283eb13e21fd43f985170a42147c41d89ef0a16167c2558411030a062c04987711349102e52985150a16047c2288534819f1b0c36089630b8e1b144788519019e131c4a284d30a7220945dc893b11a6102c405881113de205c4de882d181e15f42bd80a102a211f456b840511ca0e7454a440b9772234c61684d3118e22dc56c8b4d073a11842058405007a011c23e88e50af60974158854f105d033e28c85c7118e22dc1dc80cf12061f1c4a284d30a7230b455784b51032206c41d89ef105e2b645a6857b08c21a542ce47c78a32132458f80a10ff9033e1dc85190b8e22dc44d82a50dce25d40678715063220ac4a485390a7e251426480a10dd60a4448b87c30f8e1f141a487b710961f746448b3b0b522fbc6498659115224ec26f89f0929320ac18c82a50a32231c45b889b1292251426480a10dd60a4448b87c9069220cc6448a8b192624ea4a4c5190b8e134c55784b50cae206441089ef0f962b641d08aa090570d2c64740cf8772146432684770d0616a46448847109a27bc3cb885711a6033c29c8945017a1322067c0cf09922dd44a240cf814202f425f894480ff1b04394872d0d9e1b4436687170e161c1c03f85690ac215ac64480cf129d1ff646984e110ae31bc26e40cf8dd6245c3208c8a80ff14dc36186c112c625ec2e3892912ae1b14478894509a6) (ReplayFast.packedGroup 6 0x24a241ac91712ae240c494896d12f620d447246fd80d205145628514875f04741ce8a530942005c1d78d530a2a171437e8312924309c463446fd829a149c4d985170ac21594009824704821bf411681830d82261452a8d2891bb2374490895a9aff047452984a1002e35f61d785149a7f20ec6a643af823e0514081411d8b460ebc08e8a530c2e0b842894d3b8bea17a434843af8b460eba586cb0d001d0ebe08e83af14a634fc6bd8d3b113a142a69dca531a7535ee1278610823b168c08e4d69938235a42854d79801e11c46244d7798921fa26bac975120625b453488e49ae7133c26384ed171935c63478c769adf1b944c04d61899235842634d6d8aca322214ac0db052a038a6b5c06b06a135a6562839700c9359e1e08a289ac7157c009800f113135860618d2187b600ea358c08d01911a964ba865f12d90da61fe844b09350476529811d1ac6351c366811d14a6358c2858d470e161b246b08d3f075e0c641ce86a50d620cc41b4873906ea2cbc289810115ea359c009855f1a22261469080dd07fe13da6b3c3b3111a0ffc44c46b18a16351c3858d3f0e8e154c5aa46a5823a294c6b1850b1a8e1c2c29b86c91ac234fc1d787370d4a1ac439a83531ace004c289855f05c20b7407c8af502da2cbc6b483a70bf2016c0c9822c9ad3261454385c509ee35a44c0896b12e624e44a1865f150135a62f385c300960a5c06d89611272238c4fc88d09acf294c1d983ff0a2604046b2c8991119351e6a386fe9ac735846b18d3497a317ac5e8493f89be24fa6b1ca531a7e266c6444d61823a0d246afcd350d82356a6aec901054a249a6adc9811aaf1b844b9411d823a355c1894d59930205a44bc436986de0da437f4d5794a634fc4cd8d3b8a2621ce009800f10e60ed2634c7370d75047652985131aa6142c08e83138626246637286e112210c4e48c86e912ed0476033833f0e161bfc3648313023a31a41da408b811634ea6aac97b12521c7c4ab4d53922e1ba44ba4d51930625ec38c89569a9b35344b14d4f87660edc00b88729a970ff422583b69737112c35d4a8787e20e541d945f1930625ec38d89288b43352c4b143af8b4200645438b9b0b4a316c6a7801101fe05342868ac5084a07fc1d786130bbe17c43484d4f849635260fc818098b70d241a5801097372a1c2d08019073a0ed452983b300ae016418383ff0802142c0a68011142e07e419983491a9217ec2fa8b9b0d92316a5cdc98312c625d4472897b173624a26a6c59b1a9725d430e897a9a930534008834306920ccc0fc8a170a6e00544bf86c9004e06040cb81d30bf2352406580df15472604493894312022a8c4684d498aa2144c3a382dd0dfd351e16e85129a8b26044bc896111c625cc5cd8926924325a44b38b9b12412a1e2d18a869a872ca448a4d41849e091c3094a8780320ed45298057150e34fe0a681450a192a1e00a8a869a7b2ca448b4d3b8236040a2d0c5a30b4134e606f80e10242009a69bc3ff07e2131a2d0c5a100d2294c00a8019076a015c543c1030a2514462b285108b43168400c8a870bea17bc1d94a878b46168400c85c5076a294c1d98059089617942fc8a869a53167c4b04a87860e01ac289850b05c214dc2b28479150e34a40c04a87863206640e2833104ea1aec38b8981150e25aa698c6e112b92a1e543865f12e534ae4b188b7118e25b44728903022223c2691c983128a150c4ab45a19a561b0c6958d2300320ed452983b300b2112c1f885e90bf616846984d3593061b844ba45a1860e144c17085a10d8a065a2d0c06b0d1206040e286c10b4134ae2d18d2a9a6729dc4694d31860e1a2423d4d2f9286150c4aa4d2d84da08b2695cd2300320e741da8a530766015c1ff8401002a0c6428585130abe154c16e898512fe1b2437f8027165e1d1c1ba836f0662038c690c8d11a4227bc4644d29832e349e364897e9a4b1bfc4bf4d2380321594285841d1a3d34863e1890111a21a2c4a14d1f8b460ed268ec30d00b5346e4e3828e96ab003c5aa4d1988aa184244fc05b084a227a68bc6130c622bf41828c929a2b05240a182ea9a27092c1a94d1182860234065431580ae016418a4d0f84ce0ce41c44d0d84e6179c0f14d0b8cda19bc1464d09874e1024221839a9477126451d4d078cf61c52682c5bb0b8617840e04be782b2056c5f34d038bc216f2680c24b038133fe529840899fb2a9430e8b9899f7051c1758137043a080a64ec1bf0542327426288a299f3146442b4cf7857e0a7a67ac679183533ce0d9829e97db19c45f64cf1885a1842675c3df0075327660a82a1193a33546758036982b0d3c60a4cef8586012c06d4ced98fe1702675c3df0b8533a619882e499cf27ec37f4ce584821aea671c56b018a16e426742b985722b8a670c3df07c2337e007803a99bb1dcc3b0804299b7078c0f0822104f1336623483e299af06fc1a6829899ab1a14343828c99a7012c27b80de915f22bc2674c9f868e1c524dac557193d0be64da80a7151e29dc290851f09ba062c17c4cd1857e2882356c6b10d5a08b2667c50f0a1603e4212805a94270d845098280999b0b1c162804890c70c2c4314a0f8e4a283a485c6e90dce242a57bc51907462bdc4a44ccb94c622a25b8c71f04ba2dc20fdc1fb002133262f683e2998f170c2de85df07c533163438710989b)))) (q (q (ReplayFast.packedGroup 6 0x17ec0cb4d1f8e522b4a661c6ad1a692f2e14c8d2a96db1ab4132816b023a1b045b68d691986375a5b6cb3118922d8c69a856510021ff400843f196620fc2356cd1f04ca1b0408e816b0dfa0fc41fec5a314a50fc6624880084cb09940b5811d07e20ff435646fd860e14246e446ad84ca05ac08e8ae707e205ac08e86ac87fb16d422285b50a12372417581f703fa016c09387e907fa35e2356cd770a120b922dac51305be185a1fec14b011d0fc6132816b199e07dc28780ff0a1610ac08e82e31382089c3f488ab114a0042132c2651ab5074e0d7829903a60602132cd450b4605ac08e8ac501fe0fc413285f916da266c008867903f206b4134825084cb0fc40b58ac501fe35142d185b51b8a047430183fd179615941328cf50021099656280f905b20e74356867903f20b8c37e831704ca09440dc8d2a8dfb19e439886fc979704746ca43f182d62b1407c80ff1a8a00542d185b51b8a04742ff85fd07fe10041f88d8d1ba614dc2b28555002207e417182ed12fe2f2c0b680270d62344668888ef01b624046d589429ba7374c6ebc50b0a1e111407c805a9bab23f419289229ba707cc171830b12fd35160b58d69166235da2dac16b023a16d45838bc11a8a07fc0088dd181fe0baa68fc50b088a347a6a2c5a302d61fa45298c488b6b168c2da85e507652a1e23a84790b8516d62d1816b1b8a04741ce83b50766294c54380590bda31245b1850b032e16d43f48dcf08f225fc2e18aef060635126e7cd49037600422dac5650fd235242da8dac9af707cc0c04a27925a2a9c5138d7a9b9b1c4c3888565114a1a320e7c1cf04a1227644e88e49b97018c03280611ae137260ff82ea9b8f0c944934dc58d8a349a497c5a1125d370e00881b91a91370607f85570a192e965d2893a9a9335240084dbb860e01946cfc6111b4a1a420b5cd9f0d8205aa064cdbb0191223e035888e9537260c4b6896312f6239449489030caa315a0b5c16b1a790c566d28c0d153505ae18a816a927f17742f483b2862b1b046cf416b823a367c5e2839d0b8a168c1da83b300ae01642fa85fb127e1cb436287130e220c542b38b3f07060e1c167816a9a9b255c4b188e5128a23c40c489ed89a62b0249fc9170d8a258c472892911e206244f6886c925f35544b6897b11ca24a44ba8d4d04ba193c41d885f0d3d24b6497893f12592f163958bc49b3f168c6cf4aa792da25144bd8957154e24ea359c6b3071136fe59b828d053d36f63fd88669b77052c0a1850c981b10ac6064db984c608b215ec03700720af2605c42b1815366e0348d9b0ac6143a6dbcdb50aae366c2874db58856154c2854ac58a1e144c2b28ac49b670b6c3af87f284231a84108869c9b63250c26b88d09b47003c07b8da29b5f0e0c1c382cb02c536b663b88a310e1367e6cf8da88113022401b4d9f8942294c6cf850a9b5729dc4684da9922a369e37489729b4b184412486169b47366402d4da18402184a6cfc4a1076a294c02b80590a26224c00a8ca691631a0c45848c991e223244694d9d831a06026cdc0670d2235d26ccc68303e2184a4b4c0fd00c11ac64b481b305320a8416186b09b2f1a1c0da85c29b2b1c546c5850a9b2735744774d8b88e62b123e7c7cf05b5306e3358c1a9aff34bc4c041fb83f6184a6bac0f301fa35d402d408b8a16022c2894d759682018252dc94512da296c49d4b8785360a6401b81b90519022e0a3808a92d3003c5c38b370541259e4aa84e111a122760c488f08dfb09ac35d46ad8aca159c64443af801e040a08ec5a302390a5614a86550ca2259a14ac9690cbe25c208ec3af1b16227437e8395072e0a5408e8451073a17141db8d4b0bea17ec2f486ad0d1235fc02a86c10a6a364c1a18d749b27004c6c8c55308f535d64c18d3f108e35d26bfc9b31a691ab600c8349066e1ab413d8515023e0b8416e805b045a1b140c94bdb868a0d0c64442958b460a525c0c34317b50a561d78d8b052a22761cb86171a82262c1708515029a227214ac11d08a20edc1ff8d4b052a362c1ca8397075e145c1ce85c50dfa25fc2938b811afe1a246c88c5d1b260ccc009855f08f5364e4d9830b06a6091c263850505d136461a18d9118b935fe6c68c5c970317145c08c5d930a2de652a896112e62de44bc4b819afe131a490c59b1076217c34f897a8d5b0d242b28012852b362c1cb83af023a25fc4d9829505af07dc30b429592fe0ebc08e89b3061614b42938451076e17e42f2840107fe352c6c58395072e006437e82950666248400986c908f2064c28a82e10d590a566ca8b811b260d4c00c8017068a05b43648027052a0b5c62e4b81868625844c0897311c625ac4808b81124d1ab6356822d19ca1aa423d80129b2b0d241a580130aca19dc23d46fd829a1bf26c9cd9106a605240a684cc9b230d14263855f1b1f00446b14d8d8ac2131a6c5c11d1b13168c2504d879a8207dc6c2c6130c2e10ac34843af8b460eba6c1c9b312fd35f6281861108f21a424acc017085a35f24a9c9591b06254c38d891c9b071c6438e892492b325644be871f12553606294805a9aff05342af8a170026093c2e14d7b92ea24ec4a2896d177625ea694c95512f21c7c493489d88f2004a1d7c3af023a35fc2818d7b029a128400c889d002520d648b892911e20bbc41a4ce5849e3392634c9570e3a) (q (ReplayFast.packedGroup 6 0x35040a68b54932b10b41cd861108ee367a4c5c30703fe06042158613049a1a42490c3d107352376287850b01f2108402d48738202270411a82e50a2a169409584470a6917be11a85ee8e13265403246a985fe2bbc6bd45ef80120b922f0c5910806163a2efcd4115f516962928d808b4735041b443f18436133a1b4c66f0c810b26009828d183109ee215866d0c21081e1988cf683e7109c00941c380b21c220b5c227062d047628a810103e607bc01d83db076100ae0b58451038617bc0e1836902d6114428b811d073a17141648d07180a25fc293802b076e34dc62e402b85920da408e81c30e2625fc393816b0dee26cc68387151b161a146028c9b0b4a177c2f0802b04f6006410383b1802603fc28a42c99a8605ac4bf85271366070c1b484510a2e0e742e285a30762294c1db82d707fe17942638c5c839f20f441741c385921b040b58369059204744c885a314a605ac22883b506d20b2428a85270a5a005c1db83ff0762145c1ce85c5039e131c081898500d2070c6cf8b788387168c529816b08a20ed41b482c90a2a005c29681cf020604ec033852707620edc1ff84c70ab226cc00c811d0626262c4d386a9043a35fc0e141cf8b46294c0b58451076a0da416485151366352c1d8811d06160b5c07f83f10bfe1a2423d801304c2073a1f8c5a302d611441b482c90a4e0edc1ff83b10a2e0e742fc86c9098e0fc2200c8b3118625ac471840112c10fc64c28a5512d6238c4b08a9511dd0b262d18369023a25fc1648bc508150b2669e816b08a2168c1db897f0bf60fc41da8d4b14a60ec41b4811d073a171420585150a5203fc02d82d70d1211ec00981ef11ba1cfc164887291bb1a242d085f1130634fc14a88dd108e217c2d5819904a2094c490869f12bd133601d8037099924be18081f715ce064c1388301045917be2ee85e9076d0da61b4816b0a0617bc49785610abe27442f48d9f15471b0469a49d182d611442d183b692830c04173492f86d21b04497811d06d22f140b584510a2e0e742e28941076e17ec3628d4c92831b0c1b4492f86d21b042f7836902d611444978941111e0edc2f48d7d1a692506497816b0a0612845138da51a6924be2f7836902d6140c2ee892f1122184469a492f86d217742f7816b0a06154c6cf8d348bdf0da40b5845107e317bc2fa83b686d30fc41b485611ab5229e12482450b851c1e4fd8387114e0e0a1b4c16b12fe149c4c2836907e2145c1ce85c50b462de21cbc30b13a10da61b4816b12fe26cc1f88505023a1c1a1b4c16b12fe149c4d983970aca159c3918369002619e46454707846a0c4a200c11112010fc61cb816b0a06269c6058da50026159c1f88d428387329c02a888b0cd21b1c3648387076e009c1ff84010bf2036c0e182a115450fc60fb8d82872f36240b5c16b072e1c1c36083f10a15224e63488f087e30fc40b5839704ca1c1c00b811d073a17144a08b9b178a2b142b38893184e015408c8c4d1a8a17ec2f4892f0e5a0e1c59f87109a8b2b144498057076d31365e2856118992f2e6a88b749663157c2b18012944f154c2ab8012928325040b5839716c60fc41328707023a0e742e28b31173615942b08013179617ec2f58a26979731341ce85c517961804688c6cd198931a649d88e512c6255c52188d2989b0e742e283a90bba289a5e5c5e9125d2cc64a0816b072e144c07c8b6307e20994383811d073a17145cd85650ac21cb400982c9198a21cc2fd8a2690e72cc400c81930c020e9c4394b9b82d60e5c1328d3496eb260c328c5a112f625d449d89630ca2255a164c2fd059224d24a0c16b072e099408e8707178a34d249ac2e3047a0e0a466c93511be250447588cd173627e2598c5a5075621ce1808b3100b50fc60b5839707e21c1c2fa85ef002e0edc02b88930a250fc638386c107e11ab6634898287e31c1c2f785f5076e01640b5839716c6344428980f9189a04745ba86ad0abe004c36686c507e221ca356c5f70ade01ac36686ac96eb313438385e30bde05ac1cb8b631a2217dc00c8d4b05b204741ce873d0d8a2dd42af801304d61b5435d8c7f17952dd616c856f00d6070c5ba8d2a9a23159468f8012989b1c1c360816b072e155c2a980131b4a154408e8707178a178c2fa85370b8a197e4c18975127625b432f89449737135426b88ca90e70c5c171458d989a1632383c16b072e142c0b58395072e005c08e8537173625fc2898b6304ca022c4498c2702321bfc2d186c91a9e0ffc2008d45062615942b087270e0e21cc6c685c3037e34426c6c5ff0d62344668888ef122a0bbc4934d458e46350a32fc65f1a8935de4c089790e36249a6b4c981124e1c744aa4d45878213545574b9b82d60e5c28980f912fe1b2400b80270b462d8c29b8395003204746a285650ac215540098cf51ad21a1c61a8d970b862eb43028193048a08fc0df83ff08020e9c6888b9b00b535a667a85fd0bfe0e9c02d830b04c21bfc38381ce8ca319446234d4582d60e5c1328d5a9987365c3024b9b85da08b25b6c2ff166307bc6dc493f9b8e24020e7c1ef039e08b2356c01304ea0ff21f8c23d07e10ff623584790d750fc60f782491736016a132cb63181a3694009416b82d60ff4285416b84ca1b040b58b6d0d5a2cc45b182651b8a04741f88cc30aca004468f85a3127e1b346e682270766) (ReplayFast.packedGroup 6 0x26546068db716aa350421f848e804b30344fd8cbb066a27ec37f8cbb0bbe0dbc50b8d8700222cfc01289d0893b1a5424e846d0c2104d60fb8c4a81bf037c6ab411b848a05fc0e340df92d602cc4bc86551a4e23bc46188b3112e322c2ff85fd12fe1be438389550b8a13f406f8d2f1286046c30d863b133e041c2968165147a134455786e5078e0f2448a80f9187a31a404889010e9a04d440c8847097200bc5724135874a1b9441d859d031611843a980ad010e1e545a580ef103604d443d8704947b1be44bf896b01be046c4cf81650a5a18f430d8943191602cc2ff85fd0e0e34bc4bc86550596011c2e280e301c202443728985155e24543a683b9199e0e74203846b029615ba08dcc8b016617fc2fe897f0e0e011c2e2802b0236100c3728915060624bc69f8603197610ac582492f860626cc13689951a39046e4a18d2f12d625e432a811b130a2abc1dc84070d2a123c301cc49060e26543f4411b928634bc4bc86550a5626cc4c28aaf0772101c34a849d08da185437281f71229037e64580b30bfe17f44bf86f90e0e0b2c02384eb0236322c05985fd09d617fc4bf86f90596011c015892f01be02cc64585ff0bfa25fc37c802b125e248418a8c0d084a366c301492f924214ac4d989fb04da3474247411b8c76267c296816501c6038408d8a05125d037e18189fb06221094289808b0ab2037a4e8c19503b6099c1b98691087e3682497c49d0a26143c5298be89053040403247078596011c293873902ce13c451e85e116fa154c2ab8c411a1e0a3237ccd5712fe322c05985fd0df2123c4d883f78056085c295842518f634fc62483f707361fa237cc0b312fe1be43a38591133e14b437dc5f9091d1646059897f0dfe164424746f992fe149c37c899f0c7a123c07c8ccf0aa6155c5aa81fd05d11be64bf85270166322c2fe802b0a4626546da8db70c072d542ef848e8bf303e45808c928b2326cc31e852b1b0e10fa291c4931a7d0ff602988290a450ce601481da85bb2f7c437426f8a4a124c2c540b3816626020e9c303066636bc17241238c6231ea059c0b312fe048c13781d30e2e35a42a9855716aa123c29382170df6125c0158ce508ae14241758249047a1aea091c26f12fe048c0e9c303091d048e137897f0166322c6b4848f12c21b244778527124e0bb42e2830b042e0c344e086fb15fe002428581230fd20b7c16e80ff083a180c49c8011035a074c0c083a31202060c195c59f13d631b2137c97f01661c5c2c8826f065616d46ab432b8d92171429589b30a5a149c28185050df209c41fe892f13a20e1c5aa8339065617e4383849b19c90e1e0a68b3886732d5419c838707060afc61249d19b4a274459c8b54925f2c14172426f891e322c059871712fe16446ab86c90c5e16d413d8d4b04de14ac49745918e2e35a429385910dfd35ee64980f91a8f091c1724cf1907e2922460c1ef05c516d6317827b11821bfc2898b630b6a369418883ae918318bc2128ce68d5f004c46046a786020ccc1c340b39aae25fc059848f0c5e00ac6bd8d81084a34fc62486af0d4e351c6784d818c5e085c65d827b13a102ce059897f091e09be1378d4a9af726cc28182d69af3085c37f426f84de18bc4e2830b1a3935161808cba9a3b07dc625818d0fd107d613d80110cde07ea0c6c18d03ea08b2643c2cb02ce0e2a63dc425060d2d064398c87001d2716216827b0b460ec23e4c0f90a2902ce059897f0b2318bc6ab40b38166355a091c5270e6a12642c886ff0b16048c278850f01fe01e2059cc8b0c0625fc0158d1d01661cdc4fd86c90dfe09ec4d98c7b1af502ce059848f8dca2452200c6c911dd02ce645860312fe123c0158d1d07d21a4c16c86c911de10043e48955016610fc0a6834304f62d523e4c5570aa635e2200c97f1916180c0158d1d0d9223bc16c848f07d21a4c6a289550166271421f40b391c62ddc4b08189124e25ac4618897120224fc20081a118ae30ac1d286630f861f243db8833050a2fcc25284a30165123e29b8d451afe123c0158d1d16821cdc4fd86c90dfe2ca44d98d7b925e24525a0c5371a8a35fc01589211a86352c18581f718961fa45738b41138a0ba407f8bde99e322ac67887e8938b0d141a18b55085619b44e286149af3168c5aa4d5b820221cc50282eb0ac607f40074d4f860e2b9c2128300925f2c14497415380a61da440481528913198c1e485a882a726342448152960b0ccc19a8b54891f19b424783d51609248621689209a9b00b40e6407380e201cc1b247d3801e1f4a22dc45b0b5134763178425092a14ac22b443f9976218c68e4033887e166a018c033006216ba6a5c9b3199d351631785270e6a126437f85e10b16048c278850f0a1604ec21289fb00f134fe2128456967b1da417d8b3d131934de59381590b05117e22f838e99ef236c54688f899d3030c1e8803a99171b1c4bf4abb8aae143a051c0a3174129a605b803683732f9453481b91b090fee26783fb099103de07b850e94d305fc5f249e593ca0a0a195c96b12e6238c4778901122a0a9c53481a106562aea634c30119d1317630682e8989b25ec4b689031252195465640c985420a6415f80c898330bfc10f82e2927f24fc4c04c0b886231225cdc0f9062d2cfe6bc89c095f715946464ac5868a0d0c0084a9585d6094407f801093a3))) (q (ReplayFast.packedGroup 6 0x29562e28a549933143c285821b1ae530064bd865513052f3644d88c712f6258c49d839312892d6e44d88c712f6258c49d8983128a19541c94aa794be234a550c4550c95295610a896284ef09dc1c44a3f852a193c4bb422d810a178436c822c87db0fb42d443f18bc21b64389822d0e1e0fc45f0824f05910e4e1d184d50ef6359c42386290c4e0e4a10ac957128a134c4bd88c7116e226c49d83a3078212145498aa713e215042a287f50fe620ec4f189e10b361dec10a8b5a945f1cb4389870f0d02309242bc00f10ad283e3968a3e9323354c0428a2f1a791ace36280848b1b163439d85f50bee012c167816709e603842c98c4102921aca2c6c2c10bea17dc025816709e60384071858d016e14a401347c182f600e22f0c5e109910e4e4f784a7072612aa2f0c4c70436067a042c025010a1c5c6d4897f0b2225a42f087c092d316444bc89550e3e249c3e8cd2f03a21a046c447c18d8e17f2116c70f045a1c4a2ffc9cf16a90e4e08983fc85e70a9c477422d88c632620cfc50b033e1452104c18f0459021664580851b5105d63748914810b02140ba80250d021a0c5aa834112fe0746393871281e72c9c5a640859b5225fc364808512fe05d401286830d022d54493896b12c22bfc2ff891512f223bc3e089430726249c47782ef0d061a045aa812f0c9a230c45988970b8a143c2858c9501fa03cc0a1842502e2074402d89011aba082418d899108062e8451485a907420e9442380070f6e0bcc3b543939286245449388ef05de258446188b3112e171428b8527130a25543e889011aba0c6c1c9408592fe1b2404240fd989e25a4287408592fe05d401286830d022d54493896b15fe17fc4bc88ef0f82250c48a892711de0bbc4b086270c521a0c3408b55025e193446188b3112e17140428c4f0a1e142c64a80fd028610443f4817103a224046ae831b080626445d085a9108e1edc63682f30b321dac3bf80069323095c0d483610b56278c3ec40859286245449388ef05de258431386290c0e230c45988970b8a13f428b8527130a25543e889011aba0c6c2018d8b010a166412b8c01094d1f46341868116aa0d3c4c847c182ea2bfc2fe8915004a33941fd80bd141e0314468895512021d7e18d88128ab302640594175922a369c012897f1a5e05d2201c0ad01262f320bac97f004a1d7c627899d0a1e142c21286c90ab200943af899d12fe143c4cf80f316aa08bc30d8927122a2bfc08a87c112020c6c285841101ca313c4aa860712d625842fe8979118622cc44b85c509fa23bc6ae82ef102623442018943130a0bbc18d83930fa21d341958093031605d23e8c3a1094a0a0c3dd8aa10f690e4e11c8093072515666ba8d1916a9100e2e28d8107f6100c0fd80a10ab2186c14881070f8620ec3db859b0b3a02cc1414175863605d41c985210a3e1d9c1b7883913c6268440b846517b21dca1c9c2391b16026423082db94aa0dba0bac31b0c4e0214290876b0ece1eb46ab832b030a05d400382db078e0e4c3e84d57894a0e842308283000e284c3dd81a70d2e212c2d54085863608e46c5809908c21d9c04287ad02e91f066ab8d8316a91d7e4bf89b700490216177831b14aa129c2cd880b0c4e26843af87670f82021416d4d8b98da27b43dd87b507422a8642589a1102e2a826c4c33f06822d526c2c1150a4e1c94285847319321c4a6b5c0691ad5360e1a687149b030fc442e4d57869e1c5269fc069002e109c08185148bc3149c2f081150d021a0c09d850e93770c6c4dd4d2f8e4e1c3a019c43b0065347623b8473073601924dac733186d1f7e2d289b50a15118e23b8462811b02343ef8515088e143a68cc1fb1b46018a687c42b10c91be6389824f0df1339e215886e99cb093c1f883fb13b2118c1464c69827e05240704c3d884a3462612c33f06823222606c26d0701301622a850a94bf251452f88f0875f0d2c4398060827704ec08c83ae960b111c28a4aff804a2bfc4bf8b0517d32b245bec34919e92ce62828234960b1c8c4d8c71306920d2c4d84aff804a25fc57f8c0519ea2b2257fc02512fe245457f8ac91b4e2c063178d4095ff00946d485918e46164251ecafd04f527461a7834d13632bec5aa492f867e33d242bc011002601ba383c01708611bee1a687108df30d3c64443f18ac205240a2851507f60fc2301c2cb071117e61a488ab00c51646335870e84cb10b413245238ac21c3a21fc0b9006d100e2b084eb099a02e41fd4025804a2602118c84b155219642d582310d3d0fde20180e281bf0a142cc84aa8167024c23040258166322c2fe897f004a25e438d89270e3225546ab80df07ed0096645802512c10fde39c85270056148c6734025804a355a144c9ef10ad00964bf802501bf123c4cf852d136217e2012cc8b016617fc4bf8d270056037c1448025091d0dbe2ce84610b350096301842d0c061094012428981be00ac059897f19160a242ff40df81be02cc4bf8c8b0bfa1d1c2c883f7091d0a26497848e81bf25ac05989791a4e23bc06f897f06de18f421f8943133e041c30d85270ae2234446188b3112e171427e8db10512249c18886fa8513025c3a683a50caa0a2440c884710be0294572869f0462096c3b384890ee50a26159809713de1edc52f828907f910fe2a88d4b091d0dbe4bf85270166322c2fe802b0a46) (q (ReplayFast.packedGroup 6 0x1ada019c7590066106c2aa8d4288371d6448a8033083635bc2b28ac91b1225fc39386e914ca25ca20dcb17083522b61618cf288371d644aa8943122a249c01984fd1ade25fc45689790a6e1c7c4da8ac9130a1ba420d82a305623574471834d0ed922b656486e912e61e3e5808cf48c8b0b34322475189de2e72024c049173d16261668589183d021613480848e371cf41668273161615bc0a6875080fb1af403e86b68b2f0bbc53b458f867e2992247c2cf09ea2f52232c2c1067a36fa1c9c33f063b1ca433c871085b713d402385fb115a15bc0a5814115ad09fe3278a0e8147003c00980110fc902565a6836e810b17dc35b403380661d6413f89148067021451d8759124e250c0198b450e2e149c48a82ef0ae225ac461889709fa0c744bc81750e3625cc4c081150c9a1a0c340839316aa24e423288d114b21ed44d082ad159a2402019ccbf010a28ec2938759122a249c1778571128625ac461889709fa165c18e8979130e05d44b9848f13020454392864d0d061a041c98b55127204bc07e817108ca23446d8809714b20acc3dd87bd0f6e08e44de884b0f1e1f6c01980b30b520b6c1fe80a30129119627881610b1d02163ac8915010a09fe232897e818722d40598769164e1e62059c629175102163ac896b1286245413e808512720f0427e8927130a255445988c3112e25fc52d8979149617343038cbf07460fe406187f5107627bc4f084ab0126044c13f80b294b71d6452d891485f3134c17c4a7989a62bda15bc4e5056d27e62b18d6280e301c44fc49d3869a274a4d6c14d135912ee38c84ba8ef717243bd47d18d261f4250dc67b0a46307450d870f0ad629e256dc67b0e561c3c2aa855b0e22053453cca170b8631dc12386191a8211246514a75852202bc0568d1a94c30acc53c4a0380e62cf20a9ca0302a50be615482f88727174c1c945898e82162251fc101168128de1598b148187137c06141d384ce074a15bc71f056d04ee269813a8463171c1184935866624d24fcc01d17cd274e3438c9c935b019c67d460d8c1a26b24dbc73d14c126d62908c2c8977134c25d495989c627e206eccef01b9137627084dc929314644a4420f8ac2083a082c30302091ffe2f28a368b6b1cdc2da45f98d0617e23f4c55d13691f462d38a3e8efb2564627445f8932274a08ac555022910ce219845e8cb701ac650438f88660e3a2d7c22b1875119637489730dca1f444c041a58ed21d9c4c681a50e950c7637486e512e616444c040b78596320a042ca7514761d644c28085112e22cc4618955128623bc4938d6f12f20bbc38f831d11a2292c05b8465027702642908238816f23bc1518b771aba238c02385af027602dc14d829d069e0d3450b8b0d0d0226da09dc7e9189e10b429689b30a2a067c4cf80271a7e366409d8af08b5f318c0d7834d19b512be0aa857c834b19640d285aa88cb181c27e86c7083725e438f82ef128625ac46188b3112e261c4b080b301260a0c3dd87b50f7a1edc4de884b102e1d6c3ed84650956196c20d859d0c520b6c257441b8316166411884ae81671c7c17780b30f761ed43de87b7137a212c40b875b0fb60dbc23288b50cb618a43b3877305b7196411b85aa81670bbc141828103160614059841b0c4e147c16d441b8e3e0bbc3b387690ffe1d2c1e3877d0fba196c20d884d0b5e16a411b87798cae263220dc7970ef212d42a0841a8efb0f1c40d88490efa119420d4ac192f2230c459898712c218741b74a758eb229d448a4665864e19943824a758eb228ec52dca5b0b2235ba52dc75914962452330c66114ab06a42d54a4b8eb2369a4e8c72313a2304251dc97f0eb31b043ac4a2f89922fec267491d89d2132467484c692372474491891b141f18746234a018d7e2c2424d49f198fe078a21dc43b07f9105e04b82a9082d26ee27a8c84863f13cc16886de863b0bbc269815b012e0acc4098a5904720c7c18e87b50f7a1edc40b88330fb62b6c1b3898d04b62c9a4c8cda502fa185a46dcd6b0e2904f639d8499027a1b7a42cc6c511e120d639f84f3059e1b7a156c2ad137504f641a85930b16049409e8078906b1cec24c8a3b0b16035c525458984e6078c0f2817b196e06541c582290b111d6603f8d3c881f13d4023840b0ee2103a37cc6ad128a348c4948bb911a51ace35986f90a691ace22a86b28df304ac092838a8d67113435f45e195ea03622e8c5d111b5153e6918a5a81870f0424289f0810b021436080c287f70e8c56043f199962ada061c0c312d908b612e8a128187021436180c2842b0a340078d3881871acc4c880851a7a030c10a822d0bf60fec27484c70a9e1cac3968834845b0fc404242158d66030c69e8085042a17ec48b896311ca240c47882a70342354c51789291866280443642159a7a02144c885c509fa226c463897b12c624ec4a282150ae21cac53a8392818734f404286b31322171427e8a0f01861d642b8872b0e1e08b42fd891712c6239447889290df2305c34085a0845b19345e640c3810a08b41fd84e90186031426383d507a2153c14684cd0db60d345af422d810a08b42f086d90e262da45f0834f05911d666aa85c514aa0fa42fd8917116e231c4bd896311ca255c4a288f1113a24a4269886d0562097417787bb0f6a1edc50987591096205c3ed831f063a0734232885916fd) (ReplayFast.packedGroup 6 0x24ec46380970746056c19285c91686285451b881109020bd417b89bd0c56166a479c0af011a0b143b686c10d8a130c4738d34835f130c16289ff099e28bc14d81af0a2a0d1450b81011a41130e162876d098622e2473c7c914960b22261c2c50eda130a3a2c4c70992172c1ea87449197137c27088ca8ae7131c264821b0ae50236046875881bf2cdc66d408d815e037c360808d09d21b0c5e5408d8d82037c47386c3011a2a823a2cb8d060b14544d2850e811b254c06f86c10d862f2c1f4895711ce1d1405781c915da1b1449e808d0a6e260c18289631252226c46388d310f60c5e2708432811b13245c7808d062d239e06f86c10e8a254c05786c50d862f2c47b87d191f225bc495896512fa239c4bb87d111e523e614a8d3112ea23c4494897b19fa239247bc2c515d1236630e827f15c22362261c55f0ac6130c59b89fe91eb138453048b98abe158c6c7476d86861db23e8c7d119f9221e47e88f911f623dc47f827f11e9216e492891b123d1e461528290860b0c143708dd48cbb0bb417145cb898e13241cc8573971a145206fc6c501bd153e4c585df0a8f089c0cb44bb9396143c28580ff0856183416444318452065a20dc4c70436142a18bc4c9171e292c06343158486078a153c22b062d04e611589d481bf1b0c4a980af02721b044ab8963125225b4478889b1306231c45b897b153623942e38c0105621f8c30d821311a6025c27080df127602bc18a82a703fe262c1838613032e10ac34882270bbd0a9e2748801123a27e41a18d5a84272d3c05f82c71636157c562885a82731b0c4a980af03920a9c36089570e8a258c494896d11e2226c4c188c7116e25ec46985c71802025c15984e102b6037c49d843315d21f74417886110f60b145998c4d18ea15242a383251616263409c8a3704262c9a06fc485188e189c3148573101e1ee406f4393942e0a72153c1c912a6033416886c10e8a258c494896d1136260c46388b712f62ba42e38c011276255c1d184df090a311c31386290ae6203c3fb83ef008231442534259967a0b5a057c8b90d8a10c405786c10e7a278412c86c112da10c405786c10d86278416c8393054e255a1c9c6c112ae2784218833105820a6c0508299033202bc360841b086202bc4f0833105820a6c050829903320e4c36086930d860d544b1898318e21a9440c881d13de212c2d5877b0b9624ec66088e5091e297c38d8b231411106e26985c50bea2e921c9c6c112da1b044ab80af07261b0c21886c113c20b64153c4d30e7a23c44b1889b1a460a9c247893b0a9e0e8c2e488191a562a0441d82730bee193420d859a872710c44f0833105820a6414d8d4500ae01643188c7b113e2f9468585f70e362f3a057c6c500fe02ba153c8c712060be446940af8d82354436189570862278416c896d11e2258c44d89831a46231c45b897b18022a4c49d82a712060be446980af11ca17ec16d840e85f32fe440c88210f6e1e4417c42a793060cc41608a21053202840cc8c71155a2b9212cc393161902be26982a70342173c44385ab15022abc05380af108e2134427884b079227bc41987ab10fa2d9425d865d0ee6061c12c8766961b2bec5864aa193061a945a24305852a1c12091c1ff1542345c336801101fe0ba40918304968b25b449489631306239462b890284f704041a9800f167e0b942d7827a954319bc0fe8d1693ab192c55089d4862b10b418a89951b4a35f420544318d8a10c25a0c24503b92cf628382e6957f17345fa4805966e0a3455f8804964f0bdc3b44b15846a080a586cb0119112c2e190825706c91e562428b0a81df1e540774b0b8eea1a823b0c3c70b51061e3b08767005a061c0e64b0981f20baa580c56715ef0d2c38949e38eea1d741b24573905e218435082570ae615242a3898d1a6e1dd22b9c87b10c220bc2b98580908b05542c045738e0a0d7435040c3907627bc06141398566171c34e869f0ae6095c09c415382b62d840a947e3973229223d7c325054a29d2218c6c108610a26327848517761734422413982b6025c144857d0f121374068813919b910ce407878b0f722982218c43111e105de23f864f0b8e134c4c688a90f5e1f8c04c89b516ca1d34219880b0c12278c0bb89a8875f0d2c1d745f98bf204045ee43af81fe37240338567075e299621683b08bf31a0c0fe85f9085a1862218c4311aaa25144ab896d1252226c45b88c700fe32fc600897b09a6260c69185c7136a2abc1e483c713da1ee440d884918e22b940508199005e31d414e82a3058e0b14469889d151d27b626985c7155e0f24417886110f612ec33289a30ee62dbc3b349cb83862a823c3c3490d06190237cc137046a1e1c047446b8ab20a02218c6c1128a1b0449e807f14ca10c4235847508e2278469a8a3d04f603e430d85130a2e255c4b68cbf0df2272c49d85f509ea0b6c20288e5113a0e742e589ec94cb1b0403f843113c234d43e4c42b0f9228f2218c07f0d822784532856f111e04dc0a3814b029a2c4c17582350a260c5c02b8127011e10c2532c9e10d82292c03f8c891a6a296e2d1863315fa333c5898d7a9497019c07f850f0a2a111c58981c30a6a0ba40948a3f0863292c21880190405292e21681ff00c128ee2798c4093c327840198a3a9163140c4d986f5116128ee69388ee93c300cc49e441b8c36))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec02d43cf8052016c3548b6d10020f3c644474d9a66251235fc96d12c623946788aa683ab17d40ea8c890d7a1afc12486fd974e0a9c17143f397be0fcc1a946b38bea0754644866f0d791ab629284251b822f7c1a982470c31173e62482651b7507162e78a7a82c70d4c2ab80ff02c607143ef468b9a82361c1a985a50aae333a21dc42108ad0c964a2889b1306231c494890311e2234c192868b09ae0bdc17a87c313de2a9c21d88c8852b0a54207c96d12c625ec49488f10fc62392192c929064a103a1e7c48d079e07cc6c8466392da258c4bd8aa70c6320fc55a462b8aae048a300c191161205aa2e8c58903e9153e499854f1261172e466895c8b131cec2fb8589063e01122a7c5d112b513a62a984cd8aae322225dc963127623c4472895911a503b645d87d310ae028c4ac80ec843309d410c822305c51206114819488f7230402d44338b4a2372213c2a71181105e033806b049231fc17582e303be03e40b5440f928a23c420b88d287e7090435e43db938207e40f788dd00c5098e13186a6872718040ec8388859f0b3c0b38a3a86fb0b144ff8a1705350af62d28cce84f710b462785a50b5e0b5a109c2c7164507166c381f70b5e0ba20b1c0ff0a1d054e4b6896307e62d6c4b64123815e03fc4398dc900c102be033806914c9023607f8345046a169455d400980fe0022044c3370e2501ee0348a4a80df1cf41668c1f04e617dc276807d008a27c2004c7590d82002469a4037807600dc26740098d82058c04680af001213a4091848f0112157c2b1843300de01ec44c408989922e3c2e58b8d011217bc00a8335018d048e057800909d21b040a9808d0246157c2b1806f0d8a1b0c644833303fa19046a28c7f00b210940cb86171a92114c4908d64824713a426384c907aa0f4404481ff1a2a1b143618c890666153c3208c19032e2292044c4cd0112356c1998a3e80131b040a98163011a02bc36182bd0012157c2b1843300de1b14036807b80220ccc1b4406d9aca13b4036406f8ac6157c6ad8333001d01b603687e500de1fac03d8a430fad00260578c99038609ec109801903fe048c3e4819707ca06046b981c500121722109c0af042610943188481138a00ea15ec6c10d86023405783db0d820af2109c0af042632620a9c6c5015e023436082cd02c61b0c1c9855f0ac60df421384e90bf62f543448c890666099c207815303f206b454a415382a6040411a82eb032a2d02207c047016e078c014817b081d109e1668bcb183e09cc2fb84ed008a078c0f28a17166e09140d6840f996e0b8a1bec0af0726158c2af808d0d820b340b1840f09d217ec5748bd519120ccc13381fd0c820b8c1758c7f06fa2bd40ee89bb03062e3426583b912da260c65f897b16ce18aa207c0af0726158c2af86c3011a1b0416683db183e09cc2fb843309da01140f181e5142e356c3e043db8ac6157c4ab8c8908f60ccc32084270df90e4e36180af011a1b041668163081e32641c983da881f1b0c057808d0d820b340b184e90bf62e3c5ea84c9081e2e342f78335066632221c9c0af011a1b04166816319320e4c15ec6c3011a02bc15e84bb03fe0c1c6a7861308560ccc348462b91e2240c46984c385522a3a23dc95719120ccc0fe8d5b100210b44d38619084f186c3268d5112c625ec623893a87b72f2c1c9c73d04e617dc359432b80d2019c07f80610762080c2238940857b02bc2058163011a32644e58995100209ee6ad8101066a0ccc50282c8842714d407c8515145e10b401b41638d8a023419886c1015e0b0451080c511060a6458d86c30426157c2628dbf18fe2e1c11f82450c820b8c17583010a12058c1cd8389074e1cf45e54213811a0cc410986c10d860b040578a21018a2c6c44984e9123a2e3c5af8010842702bc04682c11442031419888830532130c3b68c63166e0af421383db0a2a142c07c86c10a6a1134228845508f621ac344873d04e617dc35f40c1817e0b1c1c98b1a811b1d6404680c10d8224f436286c30426260c550860705b21a4c494882b0655084e36086c5011a084c05784e91a6a085445c827a8b93351c1744433885a2cc43378be2865725b444d88f11252239446389031a56258c0d083a5177e1f0c41d87b714922cec5f9862a8427030416c86c10d8a1b0c0fa86c10d861b1406080af0426224a10ac34306d107d64b1893b074634aa060c947154602bc046832b09d21b141f486c303921b0449e86ad035e08544ab827b0ac6234c494890301820c940ff81f5146e2bf41768c9284f7296c5c784c914960a3210ac6c109d21b14168804704f6296c5c78a4b042909ee023855f0ac608541b48269142e323a0d7c4e9058a130c0d7876d171e031414641539132031c4d740c18d2625b444d88d311e2258c4948903118e22dc2708325086628dc417887b05da0bd417b80c10a6e1994382866302a5030626485cb099a03046ad827b048e312a195c6c113061b1419544819ae61452195c8f30d86023436086ad1a6a17dc36080af0c0e24f43a6855f0ac625b419582d10902255a195ccbf1252240c49d8c890b920e8c1b481fd04d2168c50b8afd03ba324c0c182ed06551d3652d88e68903232c349889b11a623c44b18929120624ec4638481012e0c942e483a30a3e148451b82f50c561d32240c89b11a623c44b189291206) (q (ReplayFast.packedGroup 6 0xbfc5738039007621c403185c11a76058a0b5c0090d8606bc0b586c110e6272c205824d00d20f8458384c7099e090427680c70da629c2126c009035e1b0443986c3081605ac4e5822b04821b145258b130ffa35c2120c1c31b9633ac1cd84470a6a30a44538202845721cc0918bc1042b004c008803682d72704285850f02d60f840f984731ae629cc01b416b9382143c36286c101f203fc10a8d7107b60b8c0b58dcf043733ac26386d30371085628780f901fe142c4e08c4f084a00dc65d816b1b9d06be0d7806b00d21b0c00482150bd20f5c51c846d04361b04439822b003227742508cb08457102c384421b835e002410a85e900f2142a10ac1af0d86254c00486c1042a02345ba42158d820852046cb07011a272a10ac6c3001206bc0ef81f59306254c32841f380d601a40f9850a83bf270433e8c4f115601920d7c6c300121b0436288731496077c2f481af13962c4c0c882e31ae206e40fc8c30835f00240ef85e90bde03e436086c5149621cc0d78d7103720f6c1e9803b05c605ac56841df8d821b0c4a981f51396077a0fac6c10d86254c0d78b74832321cc0918bc10026004401d819083bf2dd4439800902462f040eac01302c506e62e085bb049a1a3a0d7c8730012048c62781630bd2064401d81ad915619fc008419199da36b20b1c3e31b5a054e33f8c88827b16f40dd817f1ba232e206bc5e9185e06f406b411d8b8636b40bf8dd081af2b7c14c868f058e300a046c52b042e26cc296899f03ee0962042c5c118fe16ea022c5eb07c62774022407988e611bc2dd40498b7a11dc2e0404587c600e42e0400980fe002201fc349191100263ac86c30d8a1b0400480450aa2139c58c84c900f200fc39f8049171e26dc137828d0666035a024c551099201e420d821b0a4a1694180811d05c60cc419985730592059c2348592807f0024022855109ce1324361803f009217d409e4049808a00242738551007e2e3c2648079051a012458c83d10d861b1436085f1010a344c5ef8241011a1d143e880e38bf60b44640408d84260af46c3886f00aa0a9c20240858aa2132403c828d10e609ec01b868903f21f5c0d68aa080f303fc0a485ee80931b14360891d035e03145628dc303221804171403f808a00242a88b190772139c16c86c30d8a1b0420d821b0a4a00fc2b9831f0a2a03fc35f82dd04f500fe00480450aa22c6410d851501fe139c20d85a5023a14a41dc84c90d861b045a7807900921cec3ef859308fa124414a854f127625b44c186a511ca234c01f84e307d9012600480450aa22c6410d851501fe139c20d85a5023a132436186c50d8201245ed89d9052e35844328d9d03710126360855116320ee436186c504f61afa022c93d0d82002427e80450e7e021404685370aa6155c07184ef1206322413180490daa24d417683010a4a16540b3874c81c70b6436186c50d8217442b88152811b0114004873f0d861b14360808d09de19144db826f01ae0cd41998c89091a162c2c985170b4a059c35440d7860217bc43980d705c603fc07c86890c860f3a046c045010a0b6436186c50d8202340fa40d784263512046c0450d861b1436080090ae213f42c48152810b002439f83310582288414c808d010a154c2ab8dbe810b0b0419880090e7e0df4042816709e209bc1808384811b091411f82eb0712059c591408585820cc4004873f0d861b142f7837d15ea20d40b384f30b1a0e4c07140458d861b14360800902c61cec04685530aae085402284ef0bea126436f8b9f07e6021416980d70ea22ce42d240858bea0fcc35981d4808b085416c86c30d8a1b040fa8215001202342ab855302c61cec36186c50d8215c42fb82c5008a3224134822b053a0fcc6898bdf092e077c04282290c910a7613485f70d861b143608417076a2e9c042422b89fa08ac1b44215801202342a981630e76085427785f509321b7c6668b9e842b002404685530aae0a5429b81630d861b04274854f042a197a14ac29505390236360808d1a690ed613484170d6e113c213864886fb17bc591829a853b0a341be408d82c60b6436186c50d8200243e48213011a0af40fb863305ae269c2d18a5307ce117c14e831f83ea0b1639d85f7063d0a763e48c890ae213f4091822b86320c92046c6c30d8a002410a808d00260a3459b83e7076a0df414e845f058e03b20b1c6c10012058c1158d34852b0b143b6422b8d86155c360855319121b1432081fd052a1ab43458bdf04550a5617182eb01f2141428482a70b9d058e36081631a6906e62d085f1052a260a0b1c6c30d8a1b0400481b9042609ec0b1868b049e08ae325822b10de101630685c884f7084c2f7887301f232ec13d82a702d6262c400421380b2149466741b980121b0404687e309de17c436186c512da30040dc8bdb091a36d421585170a4a16944378d8713b2186c20785fb080a10341ce80470cc506e6360896d1802002404687e30be21b0c36285ef15ea161c207861b03720a8410982988b0f13bc2fd82c50d621b7c14d8db50b0e26ec59147e38d821b0c004857109fa054a320c3430c8207f463f8a2505420a6416388888fbf342c57e86148faf2a5417182eb04462e6a35fc5a113061a9449d896d13e6258a354c6a90c36361c2d046a98d7e23c2024c73f09de191441a804884c7124c2c2830104c6) (ReplayFast.packedGroup 6 0x2120b1c163023a00dc00481af042615bc042808d1ab633aa109c1af02c60024362803701fe080e0a681ef043610b45b18b1305c907be0a5814d0df106e62b78ce1010906be0b1811d006e00240dc81af00ce223c09a808d144a33aa0d7c009023a00dc6b880ff029a064658a82ea82c7002408e80370aae0214046814f1a6a054e33f81fd0c322894216803a829f155c513800f043504fe121823f0b7904d612282490b7904763608009023a05ac69a411d80121b1401b847508f2288c2dd84710aa601ac03486d3023a2c1c43789cb08a62cfc0718d64823b157c2a9806b00d2190c01580e3111a2cfc0e18b130406312a03dc07b11d901f616784ba80f7257c46788e112b224da01bc00900f600dc551842b0cfa343c2d2850a80f700dc004807b0bc6047403e8019149a0044091c0ff060901f6004803700f6047439d85e300f2086c0d784330a4a01f418082710246004c19a8a41029d01f601b800900f6178c08e8079043610cc09a812307620e6403e41238bc6019c0f7808d05c501f609a800900f6178c01b811d00f201f436086c509fa16ec04285c10cea03fc2b8812305c904d6004807b0bc600dc08e8079035e086c219807d0d821b1439d857109fa088c2d786b70cea004c1d880ff073217bc2e0812386320d140e082c50649047633482bd015f07dc3198612813b006400a8067066a1a3c08e407d99d62c6203dcaa3006e002403d807d0bd21b0404e82bd0d9a1b4c5bd813f0022373c1148bc0813b048c0d6407d80f607fc01b86c100120af4362893d00fa0c640468345066a03fc2f882e905da089c0c081b102c501f609181910452373a03dc00900f617a42ee80370d82084c15e809d00fa02bc4e08135001e16bc5e040af82a621c4216886e80fb0af402a86c50d82019c057862b00c228fc09f809f0d9a13cc2c9407b806e1b040048213057a1b1402a807d00ce02bc3158061147e052419a809f00f613b4508407d811a21cc0c8821b0c7210b4009867f10dd01ee00480370d82084c36282bd00aa01ec2f88067015e18ac0308c95147e0c640a4813f026a145c048809f05da24f403e85c107c62b5c0b1ccbf12f631d44728929113a0a94116407d927a070456b894518ea24a449d82a509aa08e203dc07b011a06441538cba80f70d143154079820201ec4e04037801200dc2f1807d00f2005400c8a4d02c601a43398a35009228e42dd81b1037a05fc66c804b06a6032c362873d0d7a0dc41b6836b0dbe0ba42f084f8843316e435c41d580ae2c420cbc95709a6251203cc009006e178c0b1867300f216ec28a83dd1051058e01b86c100fa00242f181628257070c29a82030256312a0b5c42b03a900de3608d51032e00dc004816b0d8609642058771001201240d8824c83ab19f44ef4197806e01ac03e8009032e0cc40ea847300f211bc5e841d5806e0024360816b0a1614540e180f90202016c03281d507560f741cd416b80121b0c0b54197801201f401b86c10d8a01ac03483530d8605ac0ea81011382070c5898b8082d72c1c21589cb0a1501ee5828a9c806f01f401b807b066a0ccc008407b8d8200240b585dd0bd235445ba800902d617742f580370d820024362807b0022373c2188bc082d701f4360800902c7023419a807b8d8a292a01bc07d001201ec19a8333011a00dc6b8407b8d82002403d85e90bba2f2c01bc0090bd21774360807d02c603fc08082e1006e313c4e589a682c700242f485dd0d8201f428a850f088e10b44e585351a8204a451f8061006f00dc0b1407b8d8201f4004808d0d8a01ea046c085142e27642de407d801202342f1816b146a01f20b5c08d0d8221cc00485e302d601a40358673009201e451c85bb07ba11a403281b102fe2bbc17580f9032e1cf41808c050d69065e2f1821915ba1b14153416b8012178c03ec16b04c61cf436088730012178c0cb821b035e070c195808500260f4c135867500f905ae00485e302d6098e5268011045703fc2f7416b8d8221cc00485e3032e086c0d7816b07320ec428a867501f216f429a823f08aa113435c421b807200ec2e041af8a16143c07f8085073200ea0cbc873032219a457e887101f227f20b5c6c1038600242f185c10b7619d463f820301fe1b1406bcb1305cd0236004816b0d8221cc04680d700d20f8426384cf09da031c16082990d861b4c0de840b1a3a16ea06bc00902d61b0404686c51aa21b0c06b81af0bde03fc6b88dcf03f206ec17182ff032e279c5ba41af80121b0404688730d86086c06bc873001208ac4e5850b189e182c4558036811b00240b586c110e606bc06b86c3011a075413180490bd22f2a134c6cd0705098e00c84a10d822bbc0d88301089a09365e583d7196107560048dcb0816038e1ee899281af06bc004816b0d8221cc6a881d50d86093412c801900121b040e186c3037204f41f185b90d1e090c452824901ae0b8c17682fd032e038c120424d83aa002436088730d8635446e5824d04b317a45ba424d9aa206e41e98b7483bf0b340da826703b907560d7800902d61b04439812303be272c0c88bc10bd207520efc6c10bba064431b8d44835f05ac00489c1035e077c0f98dcb0a1601ac2398079083a11bc53985eb0602310c2e142419a46251448188d314ee23c20d7c6c11a6a143c07f816b0d8227040048c4f199e))) (q (ReplayFast.packedGroup 6 0x25544bc828912d506461a08c7682d7330c04241538e2a037c046414f8ba625820a5c8e3124e33f4477413f802e0e642db851304a2040c02a8204827b1a1c61c41398aca159c63b40e381c6004a095c68516a904760af8ab281db20f42ce818911dd00de2b28567006d037e34288da81af19c44eb40cf869a331204fc92911ca258c48b8b1d11e101f606f8c7f062901b62b28a188077178c01d40618e5a159c61b40498cfe30e201fc67d19cd00de1f18084802b00dc00a8567069608aa00ac037001200542f187291a3e2bec01dc6711971005601b8009009200fc01d828b068e01b403080170202005451282e50aca2ff4402872119ae17e415d804480db0d1c56f81bd19aa31ac2de86db0e21018601b804900760d1c145800900c2027c2b2880519ae1b6c6624061809200ec1458037001201842b288050d0e2e8a024c03700121cb419b86c1176633146b6403b806e002402485610aca01f42f480190076003c1a48d108033006400883e30d0e228a01dc03700921584065800900fa17a42f5804b0bba17142b2803f00760d2466287210db21b6c362806c8077004c3578b37103e215c05187d3003600ec242871f18a61f9c04ec61d14ba2e5c55b407d806e01242b28009013a01f4007834903e902760088c5b0d0e04f203ec6c3006e01242b2800900fa1c840678349198901f601f80370092158407680cb0aca002406786870692018c2dd8711073216f409a86c5036a012c04e807d0975027606b851280fb03e457a807d175a0272076c0370092159400480af019f004c10d40af8d0e018c1e985ba809300fc01b800900de0054024809f00221b3450c409f801217a42ee803f002a002401b806f013e004c3578c77103e215c051801b0c9a19ec38f8a0f0fcd027e01b80090d0a01940718ab908150056004803700de005408089c1001e1454342842b083a2ae4095406f8692326a024c6c30d8a01840088009006e1a142dd83e1019601240d88a39157201bc50c409d8dba036203ec0f915ea05b406d406f80961b3c368806d9a7212ea030c0370012086c030808d1936004a030c68507ba16ea01fc03700121cac2aa8bc514321b0401f404583aa2c4c6054037806e01842ab8009008a178c05785630e36053407f8067184201b43348dc917a501b600480af008a018403380370aae158c07f814d0bc61c6c610806d0d8a058c360806f026e0bac176817f0b820f8c247824080df019c0c8406d8bc600640e085bd0cd20642030c009006e01142f1816300c229340084061815e002402285e30e7a00dc0b1808500c215bc36183d900de0f7c04686c5037207d4036406182c60184008814e80c319d41358a45089e16143534045806e01140a680ff001202bc0a0806700c217ac11a86cd0daa09da030c6c3006e01142b186c10aae01a429b809d00c20ee41f1839916c6145c0674061806e01142ab8563013a24b40a680ff00fa372400486c11aa2052c29b85bb013e0184512808f0c1e02445b1851712f6251449d895709522034544409f885a0e6c0648b62813b00dc0228563015e053407f807d1b92002436089990aae052c29b809d00c2023c09b8d450122049c212809f16c60b6c28b84a1089a32c41dc8945032e28b2067cd5112f6258c4a2893b12ae0fe43ab8a88819311441db409d80fa10b401b8045001202bc0a68b6307a60e6c2288d4480fb00dc022814d01fe158c03380af0012064403380690d1e006404e8bb50279011605780450d8200dc004807d0192177409c80cf02d60042067c009006e02bc02286c100fa03242ee813919121b042ee81390bd62a1c2388479160e343c0e0861910f2275419882c105be09a2064c163011a02142b783df0982356c44c86c30272004203ec0090d8a1b042a8855300fa17ac2ee85e90272012c59b828d01da081c167407d8aa6023404281ad0aa6054c0a740458d82002402285dd0bd217ac05780370d8a01f436686d50192154c5e540c99ae2373c2a3893480fb002402285dd0bd22f2c00480450bd6177436281930c8617a405780370aa2154c6b8833316da01f46e583e3114e289203ec5a5015e002401b85531ae201142ee86430056005c06785b7073202bc00480370aa635c419985510d8a01142ee85e90bd6012c064807c819f0ccc453839b0a1210844a04045801200dc0b1808d1ae204d4512813f010a02bc362811d0032373c0dd82eb05c61b0c28285090602190c2a382cd03c6033c02283b30aa2127c22b411d801200dc0b1808d1ae204d45128085007606bc1e982e3001202bc41a86c505fe1b0c0ca81df097502be01b8009023a178c3608163015e006452680110aae03fc0a681371b921b1458981d514dd02be0048037023a178c0b186c10d8a07bc3348b2d015e227c07c82130aae080a109c08d02a632e20f7c009006e04744d685e30d8a058c360808d03de086c00781f5826a28920f7c5e302c6023400b8013035e19d409a813f0e761b0c37e86b682c711d423c85ba823b1b0401b8163023a03fc0a68dc91a6904760048037023a058c3618011027234d20b1c0090d8a047401b81630bba084c0fa8139191203fc0f78061085a2d8c4e58611005616cc43541f5842600240b185e90bba07d2109c00902c6177408e80371a6a133409ccbc10cfe07f430c8509027217220d7c56f19d6) (q (ReplayFast.packedGroup 6 0x212c363834910ba1934035802b0bf201e40378067130e16a41dc89e9098e2d5c063888710b617f406980d5151a01f446f8cf711b22382017c3d116ad002e2a2800a803325fc258801913c200ac04f802f124e03de1a481d0813f19e44e6402f896200644f0801909622614117802b09fa17e41a4895512e6011447786c7000325ac4bc864f118622cc44b82d9130e258430e80010a8a15044c680c310be2ccc34e869f04b61dd40bb8b650eb6214a000c98712d625e432782d9155e0004017404586120112000c9ef130e2d9400040738d2a33fa022c1ef03ea26ca00ccc35124e12c4343802b1936092c033806f008a091c3878ab1130a255407b891512f2006404f8da6803315042a2822f1166230c3bb8765131a01ac25886870496331c4b0834d1202225c123831900ce018c04680190b8a0fa40ea88e304ba0aac08187db10be0d94086857716e601ca081c2ab04ba22cc44b89ef116a040c3ee87a50f8a060415681831a99040e085807380e61dd43b482f106c1011600b80450b8503de4aa84b10056326c125806f130a245407b83b918a6369a07bcc9b069a240403789150d0e2ac44bc84b5103a20843fc875d0dd225cc08c810311c5027e3098caf0dea03da022c3990f8d00ae2b28567005632243608ac9005715840158045001202bc60e87210242065c04f4121801202bc60e8683037e1b342de409f8056011400480dd015e3074390872d063a17e42b0853712f6251449489171206239418d82ab013e0ee425a88210eba295c49e409f815e0c740048c1d0e4225ec06e872d0d0617e451186c5013d03762f58048815f002434185670aca15841258247011a314c30c85e915550116015804512fe022e393858e808b158401585f913c200ac022878f12fd01164bf8561128625e401585f9122a249c4aa89850d06159429b80af16d206fc2e188b1008a0ee44b0808b11c61b24477886d0f6a205c25a408b805606fc34185c3077216f41a685f9122a15844a18955130a159429b82b9023217b447787f50fe61fe427b893907c60bbc3db8817106212142168a59096e160404588d10142054406e40af8ac217e448a86830a6e240405787d90fe604844718d9707720462090c5f90206245208cc049036a340c2f6896107f224e2081c31b14ae1002057c8171342250c48084b506360ee46298d9703322b2c47140458c6a325c13283e2805700ac02280090e5a22fa022c02b0ac201144f0897f013b1c9c19f830305c609243884045805630d44bf402b805619e40228009063a01ee2f18b84808b158402289e100562df44bf40458aca159c01580450bb6023408c40459a4e00ac2b2807b040e29340578da9002e0d240808cf5008a172203dc02b00f60274081834d023333d44bf4103922a158416a80cb0dd2172a065c04b0ac213dc2b38565188205b408c812100ae049466985130e0e221204ec34919ea1b2a03dc5e7027900ae015801500f625c4374891280f700ac00486c3013a0054362807b0196257203dc6e9121e01ec2ea88d6813b00ac3618b8300560054004809d12ba1b14065c911124623ac065807b11bd032e12e82ef03120ac4509897506321c84662409d8056005400485610d8a0274374890d09a6242204ec09d0dd217a43438537120a2424474890f0c3a01ec46a88d70b3a0ac412e88391086205c3d581cb033216fc1dc84b4813b01ec04e86e9120d027604e86e912090276374890d121e235c242809c80f717ac09e402b9a4e00aa01bc97312f2258430e8943124e255446188b3112e26141f48a5d006e20e4420883b0a3e148440b883310be12d424283bd14d606bc2c0402b8ac22614015897312aa23bc49389e100f62c5c4c3407b86920b644bc896b0c9e14dc2b08943136a08bc27e8aaf005e2c5c000402f8c9e2abc1e383c91186225c40c8847097226a40508199005e0a84480400192f2258430e896b0c9e230c44b883b10a22b0431286230002014c3b788030f6207a40ef402b9b521a1c0158561130a14dc1a487110e921b1c4b9897911de250c4938961019601dc03d40cb8d0e0754471407b954a0624158825d1072210c40b87ab0396066451984b48057158409a89e10ac214dc0158517191600de49c897312f225544a1892712c22eac0e78a5c805725fc09a803700561c2c36385650ac2159c0b583e30732005c2898103184e191c37f40378d8e158409e804b0ace1a1c27b85370b7a00dc0df801701960b5469c807a80571b1c2b285610ace00643438135112a14dc30281b503ae00ac2e183e3027e0e6421d82610a26016c08c81bc83af18140da86870a6e191c5d681bd04a2087c10241bd8c0a13dc0eb81d919ae310447789151286249c480859711a104d62b081350d0e06f44bf41df8c12077c2cd413586921c443a4821b026a084a10dc9b30a0a0e5a109c5610e9206f63638192826b06f41a487110e9204d437982e280f701ec49c8955124e258447182b711a106f64bf83490e222254109802b037a115c28486f30b9106f610b81bc84270d2437787108407080c28a42078bca2bfa101c46f07320c120fcc2cb161d07d61a488c083df0f6c5f841df88ba0e3a0eac5ed187106f66bd847a83770ebc5aa41b9989e143c1f2814313d106be0aa8774835b00440fc8c5b05c5064e4b9897912c2187449c894312e6) (ReplayFast.packedGroup 6 0x16ea022c015001201b439680de8017000400280151aa50016360800192fe001448a8955000200ac005859112f20114604868108562f84502899d0d920c64697820f01ca1bd4477892707720f5430a82ef197e24e40f38db307f10116005800512aa000400c802b16aa011404f86c7069e217432680c513d20ee44b58a9f124e164448a898700ea03dc46886c9182a0a6c477819905460bbc04b89e50b5901d61a787130de206e2022cb55122a240402289e9017a052446881d10d92249c3af88ee808b1b1c4808915086e249c18d83b9017225ac5aa859112f225844c380750c9a16a442687fb07f224e407b804480eb2d5442e80750e1d02e65aa8d07143601d63788c94801725cc0ba800580020064015800512fe0d1c3898c9f00ea002c23980c88017327c5aa800b00cb338c60a400592fe2554000801900560014363807512e625844bc861d01aa27a426380fd16aa01944b5827f127213ac05c406596aa01b40328b8d0de2143a07ec0a10006249c1a589c301fe2c0405e864d0a2a143c50388d108221bdc47782e709ba079c3c488510c1103564bc807512e603f44b580d504fe0f5449c40fd87c20f7c0918b5481732d5c5c689c10a2a1bc4239852280cb0f8426389e90d0a273c03480b909d6019430285ba81ef02f45e340ef8292051410189e880ef003c10a40018056000403b895513c2341c33d870f01de10ac5838d0f01ee18644bc8b470b860ee41eb893912fe10ac30c81e7063224546978cbf0d921bd449383f911de14443fa82ef01ca1f3a077c00100ee00ac4f08955130a00644bf80ef013e341c5aa81450efa0c6433d89150b2214544bc8411197e1b244778901124e250c6ae82ef0276043c20182ef0f6e0a0414189ef118622cc44b88b510da238c081818b030a156428b876701fa1d2c0d88a330efd043e3e187db15aa295c0cc88e30b7a33242e1410393de1edc23584a681ef10ac4ed8d0f11162d1c2de40f381222bc2077cd070cf60642076c65914a9038e0bf81c081a7267c30b409f9a0e19ec1a78c7680ef000400c802b00ea06ec340842b133614540e180f9187a016a03ac07516aa0d2c5e7809e80eb1a04387842b1336352c37a81f70c2900de05b817b038d001e3b58767000e01dc0568b8a800325fc015803700022784001c7270111000601b802b000625ac4e8897901da000c01b89e10056327c4e886c911de1934493898509fa1b1c4bc834712d625cc4a189551186225c0c9896100020fa430e8cfd04ae08c4471869f10221e343dd886111ea212446889a905860664635400b993e0d1c608868c800700dc00c802b13c2000c4bc80058e462c042ff40038006357420040038056006401b89e10d2603544a1890112e6261400287c31032211c42f840112e625ac4aa800b0056006434980d508b2249c46188b3112e000c40a87bf167603b432780d30cc222a44c6869d0c3e1da2001c4590d26000c363898680072d94005864f00ea000a002c0e30801000e3278a75051e000c002876103522d24424886101a5038e4b580e301db171c65f40e393de11644b5864f124e250c4aa88c31166225c4c280e3103a2084554884b0f96034c54c866115d62f645d080f31319038e4a189ef130a25545b289e105b213f400586c710761a4c461889712c22b040598623015a024c3a980ef010d0356346809f16a9034e12d86210d3d01d603a87a700160c844c680c70c3e2832063c0750f4e1a7c34e810f0ee9027e1a58714806f00ac01b87270e2628646c440778ee61d2c0568232806f36a40158019006e0a2c64f83470d0a08ac40240378d8e00da037c0d312a900de04f834b003204ac0158ab112f2031c04f834b006e01bc00c807701c6258413e834b06320b644c288971166230c4aa8b5512e6249c48088e308b218741558ae110c221a441e880f0eba188c2ce810b041a0352071c961018e027c1a5803700de052c4b940c780562ac4063897881ab280c17d825506c1031e04f834b006e01bc18c807712aa25cc49389610ca6187436488e304ba240415588b3112e23bc0768b950fba218417a82f707e101be00c85ed147100de04f834b00562ac400c80370c9a1a14007806e80e301c41f740378d92031c0158ab112f200640158ab1013e0c641a58cb908b2261403e88971166230c4aa894312e6249c49c896111de01e401b8a5d1aba2de42a288430a42147c2ba89e281a7250c493890111de055c46840c7803200ac558809f0b8a18144c280c70a1e145c03c8b78818f0d2c0808b5500cb1c3c06380650362170c23780c98de2142a063c1f30192038a051c97900ef01dc471409f80561c5400c822b025501f60a7893880f324e41d1896080df1abc00980110146215c3f38a0f0035006600c800900560054033868719361c3c1a6833f0d9a054a00cc01912fd0116468881308010066015801912860114341885d0e1e1bbc6a04045808a36a2017c017005d018e1dc83f8808b00ac1a487130e2a092402286f317250116015804511de006407b89271286027c4aa8d5d00fa20443c687bb16761b1c037890112f225ac2fc89730c9e01ac03c88c31166225c0338961130e187413f8cfd127223d40178b5711a20c1403183b909d603940d68a9914521324176884f01421b5c636407d805601bc00c896b01ee250c04f89551552)))) (q (q (ReplayFast.packedGroup 6 0x26fa0dcc47f0a7615ea0a7c53f029d06d6337861303e2227a00accab002a34f20d7c2e3035b0d141a1806e82c7065c5d18a390da20d3c609871480ef2ae403b8162834b1cb40cbc711170a1c3a0a4c475157102362dd83e109921c540a4808c832b17b45274193822a2bdc03741918cb21de20c7c7110e1e0d2408a418180fe2b6c0a5417d8bd6287a0bdc72f15a605de08a870e82eb0a5c2e140858996131c05e808481931cc433587110e1e184423880c882df19a41058011168d05b62f38273187e1ae43a088bc82470324091412588e204920b4c549108904d605084be825705a4095400b801619ac3178c1b1a8204d41a8409189be174c1d1862904b6319442f8a6a811f0244047416b82fe184a0b4c001062502be16184eb015d059e049828482c71c843884027804e12a20abc957090a25ea018c0310349054e38e89ec82431c7c3ca40c38b8e030a05ac67b016903d638f81208167171c05940ed8b8e03b2006c0f5001903ee07d800c8137026c0064101820200320a7c519095d01ae396858f0e1e1c4c340834100d505364a289570a72253a024c04900de19f451c40b590ca02d2060c2c709da2c7c4c480c11106053a060c4ed13120f8458f814d0181053e67584c515bd01de0a6808c80e72e0c4bc404d83ca0784026823f04f201dc02c8617194601ca0a5c14b00022a8a0a5c6c1192225d20a2c271043a0e1a0a0c569191904fe340868300dd01ee406807a827b14bc4fd413b867601ba09cc2711401002e5de813900160272047c08f001904e667a8115182104d6388814d0e1d04ae48589110dd6252a094c72d0ea9049e0b384f10b29029e05382af14fa2a0c5234125829a006a091c09f0e2504562ad8114824317645fb411988f2006a08ac55d00dd043e336866f00dd03f615881890f6e0a12077c5c70cae116c34e40e58c2611cc30b40df8c261864224842e81af0d0c5f540d585d20b8c0a28352812b20ec4f7809481a30d2c1a4806e819f1ecc2bd407b8e3e121403d40cb83fe0ba2064c341067e01ba042c163010902d633d80b518a5031633e867f00dd02e619a806e816f133c26483d909f502d65a38618815f011c58f80bf150a05040b7409f8ad615a4037409d869e01ba045c48514f101ee0ad84e50b0501de112827880eb14644fb406f80d62d52036cabd0b6101ae3608c8880c31064280404580aa07dc657403f87823294411403b805201340ed4037894e00ae49d83a312c5009e63780d0802f189c62c401387760efc4c7400f929e14644ab4003808e0b2c004800f09a213ac2788002801f103463483d319bd000e0098047059600246e2803b00722cdc0af800304da02dc113838a8007371401d8195016e0dac02382cb001200e459b8335040205240af80d9012205140a6834100262bb40078017000604a41e985bb00e61934286854b063225e44c0803702d200aa00bc05b004e005c01f897f195e36a201fc5b90812114c2508d248073078c0f0826d0329000e59b8003007100ee0098aed1915004e0078047059600246e2837306ea078c05b8b3718d2052419a834109ea13c406c817d0e86004c3638194802701540c78027188a10242dc8caf002500de5ae84a8801f011c1658009091e09cc68680b7166e057c007822707161cdc4bf400f808e371413982cb1a1a02dc0d8803702be2944004805b032a000c3e083d30752102401d800f0716052409380d880771aac68240038596026c001403780ae016424a8195075a18fc10c84088057202c43b8705130100961658047006e078a00dc56d000215ba00cc0010049004e48c8980801306d413381e2800b01ac033826703c6285c1c04003816a057c578400180060054000800915b61b046a940038002000c0028681022a25fa008c63310ea1ada001c003000a004457d897880230014001869312fe01b400085551b0900160028b55000625fc00085550e26149c64a4005800625fc0008555022a093c389400380021c944bf400180021c5c00180050012307433d870f015e04e2002c00512fe000c0008ac912d100164bf80030002022c3c78d288007000438b80030ac21c3c389824f01de01dc2318afb002a0cdc694400380021c5c0018005001201b40088c890ace018406b8d5480231c5c45f8cc50d0e355403d89d6801f057c301400592fe000e000871700060064002800900da033c01d800f00260044357801b0e3e119440f400580021c5c001801900562a7c19e8565000a24bc1468cb2800b0004001802b153e159438b833d0e220014346809d13c100ae0008717003234a457d800b16a900662b38acc801719e437d40038d82002c00c802b00062782015c0010e2e01b46c487128033002c00189e1000b159c2b28004801700040018d2900162ac44f0400b8d92000c4f080011a5215942b38b550e2e331412583190ffe2fb416a80cb00dd000e00a800b000615942b3809d16a9002e00a80010e2e34a44d88001002a2fa46944005986a2d52000c0010d8600040158009001619ec387872d1a0e035c0028015003200fc5d78825008a143c26480750db216f2022c001002a006401580090016341c33d870f0e5a001406b803f175e01142f485bd0a1e01d60e189cb168e184a01fc09f08562c1c602803e808b00040158009001619ec38780151a0e1df402283e30d9a) (q (ReplayFast.packedGroup 6 0x175c5db40038bda000a09dc2bf0275064602c81d0803f007c0c841698e3a05a2011c023037506f628c8ace801b07fc00641b78e6606f20cac0470bda06dc0ca81d9180e2b8a0dfc073132e038455f811e80ff1b944a8400180fe00020dac07f1b25065e03f81be814701fc051418180fe070a05bc07f016d05de03f8d7682eb01fc4b3407980fe01e203ec07f00f905ae03f893e82c701fc6b4416180fe35720abc07f1ab1052e03f8db0829301fc6a1414780fe31ca0a0c07f16ed04a603f8926824b01fc3a3412380fe25ca08fc07f1271042603f894281fb01fc4c240fb80fe234207ac07f0bf9027603f898680cf0f5404e82a0801701fc4bf862f0e46002c33589cd00ce0492005c00f01ea1cbc08f800a81eb1cbc0bb40b58c26003430840a782b2073a032c0b500ca029c38a40d58bbe185c30980d508e606ba044c3030e4e0cdc04487110232051c386407797c2163c091402f805e10fa020c0770525006602081490ec500360fe81f7003201bc20f865b001902e619980b880c30184376400f801e25fa071c1fd00dd00066b48d2912fe1c5c071800101ea0504569806f013e2bda000c97300021b9c4a640f58c5e19ac092870e81c724546b480010dd62532010c1a906420a3a00ec01d00420732070cc7d12d5037e0b080bb01c103060c484c2816b274c04f40658d0a1a1c032806e814f02741f08175099d020e041810901d501ee28c807b159d01fe360800e80d7135c05381b4809b2d6425180fc802b03ec172400f801e005201bc48700a62022007c00f00fd00ae2e3884710be16a457580ef02920f2a007c0f5001e00ac0a5867b02c6000433d85bd0b760f5c1e980df048a038a015c00f0bd201fa007c00f00fe1ca42f18671032d003e0b5896d12f624ec03586c312c6174c0c0895711a613940ab8001001e00dc0158811137a1fe452e8b3512ea0134472406b92f624ec0c0895700020304494872d001e137c0b5896d0d86258c01b8811137a1fe452e83f912ea0ee4035867b183a04a405a8c2482d7169c03f40c180fe030447280f5809a052a060c93b0302255c26f8001001e25ec38f815703ae07242ec81e9178615ec4a2853701821b0c4b18037005620444de8aa90ff2297455b80f507d625d430d864d0772314c683816b1a0107a6417880f0d8600da0c8c093013206420f2c00103ad078e6de83ee83bf060c2cf41d983c208840f140b588e202d2092c711024a18420ebcb25129d075609c879d035507464fd8d2c8193032442a862c819f12140678a6c813b0d3404e41cf82aa064a0e3c14b15e5070e4aa89431afe14e4000894c837f238c179890083230514042404b809606fc0c84017837e005a04ac04b037e0252009c04b037e004a0e0c1bf0096199a0ddc04b037e2ec2061c1bf0185001e02581bf000d040e0df804b0205031e02580c6836b06fc17c4121809606fc0904031837e00c20d8c1bf04bd054e02581bf02a5061e0df8186834b06fc3d7419f837e0c5a0c9c04b037e1dd20bfc1bf009615620bec1bf07f905ee0df804b06dd04460df804b022105be0df8cb482db012c0df8460829b012c454414980961d3a0a2c04b0e95050e02581bf131904e602581bf0eed03760df804b0ee5017e02581bf00bd03660df8752819306fc3b74053837e014a046c1bf0ed5022e0df8768810b06fc3b34077837e271a024c5ed009101a62f683d909d60212033c7110e1e350404f404b91661b0445b403386960b94171801915ce03ec078899f0c2204dc38987250e421c5c335864d03ee016c0a18d070002019c0348979129a25ac4aa86f10d8e25844c38033072a0e9c45789390116250a019c95508ae0e6c24f83f50772250c4c28ac2803307fc0fb80fb01e2108c02d40118e6e18bc36086c911de004400c80770dfe012c3088617021e03744d9808d03760514019819f07e9012e360862f019232a439b862f0d821b244778011003201dc37f89b30a5a28f40da808d0a0609c40378a4103760fd401940118e6e18bc00886690c22012c37f844701b22c1c4d98527093607aa06cc62f0cd2184439b804b0dfe111c360801102da238c3098939197e1b244778ca30b8625640bf824511a2070454b8b550852119c53481eb19a22d1a025c0110cd218bc308816d00961b044718613127232fc39b86c911de0c0c4fd830f06222d1c211841f08861aec2e1826b06ee0de44ac83e3040201bc4688c61017a036200cc6c10e6e18bc03b86ff01ba006429589b30a4e04e206ec6c10c5e0324654408d8e6e1b0400c8b5313650046334801080ef1b044fd8303122a01dc3758b2480ef14ac2da40118e6e17943178c3f0021013606e85eb0002060433d81a50b7616f41dc81b1011a01dc0a482d102de1b0c362814d009a00a42408612829b00040c0892d001e25140a6802b14fd05be3948196829317ac33d807701ba05f42de808d033216ec1dc8181000205bc4a28957129e240c0a4885882df17ac33d807711a5052629c816e80ef16ec0a4807682df136c25e408d8cf6027c50d86cf01190136023804c808706fc00e8b6b0085047e397817b15a619dc0c9400d801a016a008c6690c5e184c30886b70d6a004411e8467088609d403789fb00b61bfc08f89bf02dd06fe46186c1118d06f6388870f067e04520bbc7e9021e163c0bb41bb81fe) (ReplayFast.packedGroup 6 0x46e0c980170d3d031e00b80c6821f07c40374037806e1a82064c1e9020a011406441058cfe19f407ac06f01fe0812072c01701c903b61d2851a81cb121c0c986a2819f267c12040c983d208a40e181cf042e016c11380f9019502960f582288137029407d402181da27240104003965e079415180030562051c63540598846184202bc1c303ae001600280ff021d00f6161819480730764103400581f2001445081008053193403981c70caa09140704013800607940094003836a000c00780110441004e0da80031abe00440074005839e1842001c00f043e065c0098047047a06d4151800513f62c5c00186ff0e4e2cac01c86e3005204140a4809b00b630340fb80e5017100e60da823d000a27ec00186ff0e4e357a001c005036a065c10f823d00260a8c01c8003165500e64fd803903ca1c9c0b2820a80071b8c0da8197000a080c02d826d0e022c5c4fd821f047a004c01c8047054608940c680030292046c004c0e50079000e02385ed001208cc24e806f00060472002c21f0026065c00281b5047a17b406487271656011c15182250dc6016400c81c3019d001607a81b501921c9c5958197043e08f40098039132e001429b853d040e070c112400581ea06d406487271656087c0cb8013008e08f415180050be61b8c0938057074e11141ff86e1020a048c62081f902920c1c61141278e4e1b8409181c308ae122c6cf4105836a1c9c0cb82a306ea0dfc08d8bc90291015e02b8047020a0dd41bf811b179201fa08dc11b067104162758047033a08d2002cb17020a06d40648727165601cc070865500b2015c0cb821f047a004c01c80470546061c62a837306f60dfc002810901fa2abc37081490772048c1728ae71a120402082c1b501921c9c06640f58de2032606481f500ae08fc0da823d020a03363718b2a819306d411e86ff0606016402b8197043e004c02382a301921114066812b1322185c653811b18c207840ed83ff06f22c0a066c197043e08f402382a30bda033c09540c9847a032422b81b50dfe0c0c4a8812b0dd6070a064c1b5032e087c11e801300721a5424580c902be01bc6d280cc8193004c0da8197043e08f401c869500b20a8c07a8127019104f61098b2a824f1bfc181805900ae011c4c88617194e046c63083f703c103d60da8197043e08f400980390d2a1bfc1818047054617b406680cf9322185c5a381e0819b06d411e80c984461bfa01cc739048604f4093849313f5004e11e821f032e06d400782471656004c4cb80390485004e1238b2b0dc6004a01ec1f705ae02e410089408027004c1238b2b001e08f40da8029048e2cac0398719023e048c0e38a0f197d00a603f8019860609145e0867d017208640374013848e2cac007811f00e62cbc3e6823d043e033463a8197039206d415180e100521c5c39c89970dca2544181803d197e09fc01f81230212177c009851903e6081c10281d90d2202d2009c4df090a19541aa801300322afc41782531516160c29b853d02a2081c1c081d9017100f626f85cd165e1f3411e821f019a31d40cb81c9036a0d5428b86e1024600644178a8b0a7a080c0fa805b03ee08240c88cbd03060fea00cc6550b9a12140098211157e033c26f880f0fee21240648b4d15d6026401e843d073e00641f7401389be19542e6886110ce203c4248833169a2a2c2a48012819f137c32a85cd14da033c4308549101e21245a680128193203c26f84a8807b06c407680c88053091c595800f036a00a401cc30300fd00a61238b2b00fe01cc08f81b5032e087c11e800f0486265c24286ff0a2e091c0ab8b2b01c219542e682a30d8e32fc07a807904fe137c09182490172039408d81ff0052077401c8253007a078c0df424980e6047c4cb8485070a0e0c0a882530b061ecc0df4247801e08f410f81b505461c9c1238337020a0c0c57c4247847e07920d4c1fd1355004e57585ab0b5206a4009420984da0bfc0fb8208848b2f04633861103b2073c0e180b900de0c0400a42338cfa08ca120c2410c21090e39c8c870dfe09b429842418386016a11ec23d043f31d410f8b2e847b08f40f28241044103ce28c84d3097212a405080f284830a8c0da823d03ca003c393899f118a05960b28385066e08fe3758950847b06d4595800f0dc21b94371812312a2267c462812d82ca080c04dc0f9019604b404d81cf03ad08d627581f884670764308423183b207bc10340258386081a002c4eb03f202f40238005004a01bc1368c7907aa016c225840c845b03e40eb422b842e0b92114c1e9040d089e0808204844b1b840914113822605f2111c303025508863738122843f0aa407d421d932e04a40008a90805f2c7c26480f7005d086e09182150dc22caa10cc0ff05c902de4cb80fb016e028426e41f383e6074403742158246084e37381e4841f0f1c1d08a7e841b1a7c21c86a0835f13c402384071712124c246803b042e06ba0a9c54302a502d663380b4841713f429941d78a26075a103c50b03ad081628781d6820304040eb42038a5a075a100c50703ad03e607c81d681ff03fc0eb41f58a56075a0f9c56303ad07c62ab81d683df154c0eb41eb8aa2075a0f4c52703ad076621581d683a3157c0eb41cf885a075a0e1c42503ad061e349809c82a719540a9406b8a8601aa00ec01d030d040e08182388377))) (q (ReplayFast.packedGroup 6 0x32f40b687b71076079463a805718da008c17682ef02e22544031859d0b8a028c37381230cf601242dd834b07a60052031c61b043619ec30981e702f206640cd85bd0bda2c8202ec23b038100fe00281e500ba00fc11f405d842a001202bc18b05ea31b201fc7250f0e063c08a8af7027d00ee407881b01e5006e09b801a800f02d41154005819a357c0038b2b000a00ec03f4005965601fc0038d5f0c5e00fc6af80070c5e001402b822b1a82282a02bc62f000a085c01b81f705d100ee3178005007600fe0fa80568077035c10b82e505d20d140fb806f00b60764101822c806f0094102820300b5001e3638b2b0dc600ec0a480071abe00dc09280a500ba085c01f8203045a182c37f405d8c76070c01281d11b3d00fe10b8d5f133e01e2012c1f5004900ee00380e1197a02740648073006e265c09487cd1abe0494595816301fa04240c08aaf0d920f1c1e48b2f136a1b940a98951107a02cc063889100ba21f443f8881155220cc3ae803b06520c9c0af403b80e632f43e6812902a62124572819910362d2c0508b2f0f8a069463a803f023e1b8c03180fb011e0a8c0a0829f164206b402381d9007200ec10180d2811f054c40d8b4b101e22d441e80b31092023c0aa816901560d9434d817a811f064c01883650d4215e45a6406396e2067a02ec9a30cca057a003c6c71abe01cc01b8997025204945958cbd0d920354597887b0f161fdc37180c70cfe0314031803716561f34094899700e6032465e80d510f6206c43e8aa91abe049406380c5025e03f4084887f106602f40b18b91101e22d407286e30dca25445a580a101be05ac3dc88810eba1b24597801317de026c3f68c75015a1f143ea84b501fe169c003805d034608dc1e6802305da0e3425580cb011d001e01b8163017a04a44cb807301aa21fc41987cd01fa357c59586e30dca254409280c710f6206c08480df02d61ee4440875d0d922cbc0098bef01361f1463a87d5096a32f440788b51722031407f812f0cfe053406e857b0786145c003810503ae2ffc505860f0cb903962e98bd70241018e0f98063016d037e062867d01fe06b406f40bd81aa21ec3fb878b0d922cbc65e8d5f00e600dc4cb8129024a2cac29b8181016e018c06280c680c702f407b84cf00c6047a06acd5f019200dc0928b2b02c6035438286e50632254437180c70cfe19f403780ff01bf0b9417582170c1e07d40eb40d59abe00dc4cb8125165614dc29e86e5018e2544082820303ea267c10b807980f2016a064c037165604946af864d018f1b8c3728951008a033c101830d01f21bfc62e822c814b01140678203061a03e410285c903e5026e5c880850a3e057203cc1f701a9013e28e8798806f00dc5958d5f00fe1b8c317873503d2015c6bc40378d8e2cac03f8b2b1abe00dc371804e80a30f642e1404d83120132027c11d0c7a029201bcb2b00fe357c03c81770f9a04a40398cbd0212051c3648b2f009e21ec43e8881107a1f144248aa90eba031c04e80e10b522b943b08489077206640d28c75006e2cbc65e812905460acc0a080fb1642011c0d7803b073a294c2cd861b0c2d00de3e68109109203843b08129165e1f1424481a518ea01cc57281990b520ee441e80b310361ee41f4857100a22cec0af803704a60974590809b0586011c0d781db073a077a04dc1090296026a063c10f1abd017e09482b302c2050409580fa80a30c9c12b810d0d3e18a401b404f965e32f403981290f9a357c03c81770dc6032404e80e100a20a8c1598161028203ec59084f1008e037c02784590a9a12241e481ad00de213445687970269013e0bb80791abe1b8c151816109e2011c06f805f0282032404e81e907d215c402788470b522b941dc8199035e294c114822d03de267c6cf404f93461b8c41d87b7009d017e0f4822f018e1992027c0b3054a0a8c02f80dd02be1e7c403804f05ee02642438287030606140d58ae510922184350825306b6076c38281b3018f14dc01c806e80a31b8c06480e113461f342b880510a9a10d424483c9195a211c4268849155e20ec4f787b70f2e218426b80b3097e061c59d808b02fa1e0c058816701260a0c25683570b321a7a028c7cd0dc6032407083e90ae205943e187db108e217c2d48ae50ec20694028832704ae08dc08682f5006d01464d186e307d215c406e80510e0a0c6443180c710861efc59d8017038a1a7c08981d4818f037440381e907d215c4059815f009e041c243899f00b61a8424981c308ae09741ce81d502e6167a028c0dd0e0612cc08580e5018e014440889bd02bd042e59d89f5021505964d186e3107627bc3db80b31676057c12b8665006e218442485a90ec212cc0b28187874a189c2cd416582fa2d340184037841a00da0afc14301ba022c00b83a51569051e0398d5f0caa043c070412b807a2c82089c35717fd039640380e480f31b1c03c8b2b1abe040637186e512a2044c052c1e9014a04740f582050072073c18581f701fe01bc08082e3049e07ea089c63d0dc6047203cc11f0212135465e807900e62cac3e685710256038432a86e30ef628ac42386290c4e27bc2538113095504ae5958d5f00fe043e37180c983d2032408781f103de0114067806f061a03e42e441278f02037419080b0823b14c40f580a5040a070c07c805a821f19fc33e810f0209) (q (ReplayFast.packedGroup 6 0x4e10d801300220002009c6c90026006c59581010026357c00dc1e5002e0882009c0010026006639380770429004e595822500171b1c005800d96560524371800c80172cbc00c8b21197a06240ab8b2b132e01cc3e6800106aa004c63a8b29001603840d0811115ca211c426884f10761edc41987cb0166030414289b90526026425184a50e0604c2005cb2b02921b8c00a82030015006659586e3000601fa00bc001036e1fa409f400d80020cc401a8863179207f400680ff01f201bc4cf805b0c2211e40124015933e0064000400980020c0c096400380020c0c00480030bbe005c0f981370232005402280ce802f00e407a401580020c0c02a80f9045a00dc0ec801a8007002400086ef133e074c001822d03b201ba004c001040607d44cf805b03ee0022005c00100321bbc00180c50149001e00087390172218c5e485310006038a002c1e90461000e0008303066a1bfc17280f1133d000636380050d92079401f80030016265c26f811f09a6138407e817509a2000465e8129165e01cc00a809d000e1e8c00b80af017e2c840a0818904ba072c0cc80670995005e41687db01c2079428c87cd165e31d4009801702b2026417b8b3b06ce1ef43ad8117095a13fc07383a10afe1a6c34c802a802f00f4010885f108e20b43e181e50a321f3400e814d002e14ec32b857f0b521a841ae83b905220284265401d908e20b43ed87c30a3214fc0aa832314c615fc14886990d3604cc05485a9005605ec1c888390f36140200bc51902be05340a180dd0272210441e808b002e1e143ad83a5088212b4209809301020102003c0e1132e137c08f80fd02ea00040948b2f1076001c057804d1641001e0708b2f107602cc3db89ef09be047c26881e50a321f3463a80130dce0084091800716761bac5908951008e008c4178831106e1f144248aa90eba00740af865701de16a45758b33078a007c2568599050900763db8b3b0fc2146429f8323003a298c148828f002e1a5c09980a9034e05142d483910a01008e0f28b2f0dd61edc59d8021107602cc3f085190046057c0a684590a76195c2bf80d1005a0a0c049817b0c4e005c3c98026805b054459782ed06be0d6457386a1005e218404f87c503fa1e4417380a115ea036a013cc6d05060614041801f082a1402011c7b716760794097813f003a186c633802f0352027a00ec83b0b3a2ad40bd817f015203a4043401580e6137c08f8cbd0252017c03483d91642028c0c4825d000e1e8c0e5819918a6086a003c18910761edc14284a30b3d000e002801d197a000c070800503ca00fc4cb8519000204a43648b2f0e0201cc04e801500ae009c151814105662c8407d80070fea20644168847004602bc08f848500ba160a011c9970a3206e40a780e100ae1f34084818109b2083c4da857d023e054410d80f30076181c4088827137a02cc02980d90062200c5a886eb00c1001e00286c9165e04a401382b301f60a8c0f28cbd007e00044cb800300e6027400a80e10a3220ec4f780b3009e2d3425380950046186c10d81710dd625441a3829b017629a409f8059000d009e00281e50d922cbc0948cbd007e00044cb800300e6027400a851900661e8c3ed8819105a217c0248051132e01cc0f28519000206e4094814f01c2015c3e681930086009c046808b01f61d940258121037e00b40578b210312073202bc627074a18c407640438166062c17a8ac6804f14640ad809700ea01ec0138a670312010a024c99703ca14640dc814f0f9a04240c086eb177226d4607894912a203ec0508483068e0a6c1508193058606645908189039500ce00281e50d922cbc0948cbd007e00044cb800300e6027400a851913de1edc0278b4d094e02540b6861b04360a0417682ef12a228745c98033001a04fc308401581c214643e68c75002600840288015105a053c0dc80dd007a02140af883f01d900f605989eb00ad005602880210f9a20ec4f786e7020602540598b4d094e0bbc00b802302da1eb40d381ed02f1000e00281e502521b242d38015000608fa00ac005007e1b245978015000a00760f2800b8016088200ac1e5132e14640008cbd025201cc00a87890f461f0c3ed8819105a217c0248065021206044da83631772007408f80fb007a028a00ec99700e6146400081b90252053c3e6810903020d8c5dc89490afa047c07d8483014e00f45908189039a00740e5802d01ba08dc3b182f50115012603985a703ca265c28c8001197a04a402880490b8a01f405185d300c601a407d80b70a6e0872031c9970a3231d402881b9029e1f34084818117f2252460784b501f611f424180ad0772011c204839d15b2202c40a879b0f7e015c04680850fe21e4c1e686eb072203ac280405181320bdc11c404998ea265c03981e50a3206e40a78051009101761d181bb090a024403840518b4e32f43e681e50e020884303867b00ba2ccc090811b023e037402883211461012663a899700e6079428c81b9029e169c65e87cd0e0204240c08bf91292303c25a8483015a0ee410d860718a601740cc811b024e30aa00ac0730b4e07944cb8519000232f409487cd13de1edc02780ed19f206f45a684a701f6047c0b683a1002a0a2c01e8b21014609740b787630f061fbc032802d021206040e687a10f52205c419814f037202c41e684b6802b) (ReplayFast.packedGroup 3 0x3c10d80030002001400380170291000e000821b002e0332000c6c9000603f40008019000603f40008d5f0022002a001c6c70002000c0f28727042a01dc00d4003997a2cbc4cb80031642003463a87cd00022cac6af8011001601cc0518157021206040a4806b01f61b8c004899f002a00a407081a118be2b94036832d065e211c1e480c3028500363638003164232f400686c9165e062410d8001153e1c9c19e871108f207944cb800316422da409d80fb0a320ad44fb400d9656003411240038006048c09e82250007004c00080031656079400b801b811208fa001c70100361b8c001814880371b8c002800700fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h42 h60 h61 h62 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),Z1841,Z2696⟩,⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1291 u25 25) u58 58),Z2022,Z2846⟩,⟨⟨Z625,(R Z4074 u60 60),Z625,Z625⟩,Z1510,(R Z2298 u41 41),Z3211⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4166 u60 60),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1634,Z2460,Z3422⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3724,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),Z1883,Z2757⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),Z2062,Z2884⟩,⟨⟨(R u70 Z670 70),Z4096,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1539,(R u42 Z2342 42),Z3291⟩,⟨Z907,(R u42 Z1701 42),(R u122 Z2578 122),Z3508⟩⟩,⟨⟨⟨Z162,Z3782,Z162,Z162⟩,(R u71 Z1144 71),Z1926,Z2792⟩,⟨⟨Z513,Z4000,Z513,Z513⟩,Z1408,Z2201,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4127,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1570,Z2387,Z3310⟩,⟨Z945,Z1754,(R (R Z2644 u113 113) u123 123),Z3572⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3828,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1190,(R u7 Z1976 7),Z2819⟩,⟨⟨Z578,Z4044,Z578,Z578⟩,Z1468,(R u42 Z2236 42),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z772,(R Z4150 u60 60),Z772,Z772⟩,Z1609,Z2420,Z3351⟩,⟨Z1001,Z1789,Z2677,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1057,Z1848,(R Z2723 u49 49)⟩,⟨⟨(R u65 Z396 65),Z3910,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1295 u58 58),Z2034,Z2853⟩,⟨⟨(R u6 Z638 6),Z4080,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1514,Z2317,Z3246⟩,⟨Z860,Z1638,Z2479,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3749,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),Z1890,Z2766⟩,⟨⟨Z486,Z3956,Z486,Z486⟩,Z1378,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z2892⟩,⟨⟨(R u70 Z677 70),(R Z4100 u62 62),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1544,Z2359,Z3295⟩,⟨Z916,Z1722,(R (R Z2615 u49 49) u59 59),Z3514⟩⟩,⟨⟨⟨Z188,Z3787,Z188,Z188⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2804⟩,⟨⟨Z522,(R Z4012 u62 62),Z522,Z522⟩,Z1414,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z729 71),Z4132,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,Z2392,Z3316⟩,⟨Z951,Z1763,Z2650,Z3578⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3832,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1196,(R u71 Z1991 71),Z2833⟩,⟨⟨Z593,Z4049,Z593,Z593⟩,(R (R Z1479 u89 89) u125 125),Z2257,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z786,Z4154,Z786,Z786⟩,Z1614,Z2425,Z3373⟩,⟨(R Z1025 u5 5),Z1799,Z2681,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1073 6),Z1852,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z421,Z3926,Z421,Z421⟩,(R (R Z1345 u25 25) u59 59),Z2045,Z2857⟩,⟨⟨(R u6 Z650 6),Z4085,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1523,(R Z2326 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨Z892,(R u1 Z1653 1),Z2485,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3761,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1116 7),(R Z1901 u69 69),Z2782⟩,⟨⟨Z495,Z3972,Z495,Z495⟩,Z1386,Z2170,Z2903⟩,⟨⟨(R u7 Z691 7),Z4106,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1561,Z2371,Z3299⟩,⟨Z928,Z1742,(R Z2619 u59 59),Z3524⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3803,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1158,(R u70 Z1949 70),Z2808⟩,⟨⟨Z553,(R Z4029 u60 60),Z553,Z553⟩,Z1421,Z2223,(R u122 Z3091 122)⟩,⟨⟨Z739,Z4139,Z739,Z739⟩,Z1581,Z2409,Z3320⟩,⟨Z986,Z1774,Z2657,Z3594⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1204,(R u71 Z1999 71),Z2837⟩,⟨⟨Z609,(R Z4061 u62 62),Z609,Z609⟩,Z1483,Z2267,(R u122 Z3196 122)⟩,⟨⟨Z792,Z4158,Z792,Z792⟩,Z1621,Z2435,Z3380⟩,⟨Z1034,Z1828,Z2685,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R Z1875 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u42 Z440 42),(R Z3934 u60 60),(R u42 Z440 42),(R u42 Z440 42)⟩,(R (R Z1370 u89 89) u123 123),Z2054,Z2869⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,(R u42 Z2330 42),Z3272⟩,⟨Z898,(R u65 Z1679 65),Z2560,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),(R u6 Z1921 6),Z2786⟩,⟨⟨Z504,(R Z3976 u62 62),Z504,Z504⟩,Z1403,(R (R Z2193 u41 41) u59 59),Z2908⟩,⟨⟨(R u7 Z704 7),(R Z4110 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1565,Z2383,Z3306⟩,⟨Z935,Z1746,Z2639,Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1176,Z1958,Z2813⟩,⟨⟨Z574,Z4036,Z574,Z574⟩,Z1428,Z2228,Z3095⟩,⟨⟨Z755,Z4146,Z755,Z755⟩,Z1590,Z2414,Z3335⟩,⟨Z996,Z1780,Z2666,Z3614⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3881,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1213,(R u71 Z2004 71),Z2841⟩,⟨⟨Z616,Z4070,Z616,Z616⟩,(R Z1505 u62 62),(R Z2271 u106 106),(R u122 Z3201 122)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4162 u60 60),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1627,Z2450,Z3388⟩,⟨Z1041,Z1832,Z2692,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1053 u69 69),Z1842,Z2697⟩,⟨⟨(R u1 Z373 1),Z3904,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1292 u25 25) u58 58),Z2025,Z2847⟩,⟨⟨(R Z627 u69 69),(R Z4075 u62 62),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1511,Z2304,(R u61 Z3227 61)⟩,⟨⟨Z845,(R Z4167 u62 62),Z845,Z845⟩,Z1635,Z2461,Z3424⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3733,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),Z1884,Z2759⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1375,(R u42 Z2132 42),Z2885⟩,⟨⟨(R u70 Z673 70),Z4097,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1540,(R Z2353 u62 62),Z3292⟩,⟨Z909,(R u42 Z1707 42),(R u122 Z2581 122),Z3509⟩⟩,⟨⟨⟨Z163,Z3783,Z163,Z163⟩,(R u71 Z1146 71),(R u70 Z1935 70),Z2800⟩,⟨⟨Z516,(R Z4009 u60 60),Z516,Z516⟩,Z1409,Z2203,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z723 71),(R Z4129 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1571,Z2388,Z3311⟩,⟨Z947,Z1757,(R (R Z2646 u113 113) u123 123),Z3574⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3829,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1191,(R u7 Z1977 7),Z2823⟩,⟨⟨Z579,(R Z4045 u60 60),Z579,Z579⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2238 42),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z775,(R Z4151 u62 62),Z775,Z775⟩,Z1610,Z2421,Z3352⟩,⟨Z1002,Z1794,Z2678,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1063 6),Z1849,Z2729⟩,⟨⟨(R u65 Z399 65),Z3914,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,Z2038,Z2854⟩,⟨⟨(R u6 Z644 6),Z4081,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1516,(R (R Z2323 u105 105) u125 125),Z3247⟩,⟨Z863,Z1639,Z2482,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3756,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),Z1892,(R Z2777 u62 62)⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,Z1380,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z2893⟩,⟨⟨(R u70 Z679 70),Z4101,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1547,Z2363,Z3296⟩,⟨Z919,Z1725,(R (R Z2616 u49 49) u59 59),Z3515⟩⟩,⟨⟨⟨Z189,Z3789,Z189,Z189⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2805⟩,⟨⟨Z526,Z4020,Z526,Z526⟩,Z1418,(R (R Z2220 u105 105) u123 123),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨(R u71 Z730 71),Z4135,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1576,Z2394,Z3317⟩,⟨Z973,Z1768,Z2651,Z3579⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3854,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1198,(R u71 Z1993 71),Z2834⟩,⟨⟨(R Z601 u5 5),Z4058,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1480 u89 89) u125 125),Z2258,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z787,(R Z4155 u60 60),Z787,Z787⟩,Z1615,Z2427,Z3375⟩,⟨(R Z1027 u5 5),Z1820,Z2682,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1074 6),Z1857,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u42 Z431 42),Z3930,(R u42 Z431 42),(R u42 Z431 42)⟩,(R (R Z1346 u25 25) u59 59),Z2048,Z2859⟩,⟨⟨(R u6 Z651 6),Z4086,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1528,(R (R Z2327 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z895,(R (R Z1661 u41 41) u49 49),Z2486,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2783⟩,⟨⟨Z496,(R Z3973 u60 60),Z496,Z496⟩,Z1387,Z2175,Z2904⟩,⟨⟨(R u7 Z697 7),Z4107,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1562,(R Z2377 u106 106),Z3300⟩,⟨Z929,(R Z1743 u106 106),Z2626,Z3546⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3808,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,(R u70 Z1950 70),Z2810⟩,⟨⟨Z562,(R Z4030 u62 62),Z562,Z562⟩,Z1422,(R u42 Z2224 42),(R u122 Z3092 122)⟩,⟨⟨Z746,Z4143,Z746,Z746⟩,Z1585,Z2410,Z3321⟩,⟨Z992,Z1775,Z2659,Z3598⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3870,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1207,(R u71 Z2000 71),Z2838⟩,⟨⟨Z610,Z4062,Z610,Z610⟩,Z1487,Z2268,(R u122 Z3197 122)⟩,⟨⟨(R u1 Z795 1),(R Z4159 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1622,Z2437,Z3382⟩,⟨Z1035,Z1829,Z2689,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),(R Z1876 u5 5),Z2753⟩,⟨⟨Z448,(R Z3935 u62 62),Z448,Z448⟩,(R (R Z1371 u89 89) u123 123),Z2059,Z2875⟩,⟨⟨(R u70 Z664 70),Z4090,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1535,(R u42 Z2334 42),Z3273⟩,⟨Z900,(R (R Z1687 u105 105) u113 113),(R (R Z2562 u49 49) u58 58),Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),(R u6 Z1923 6),Z2787⟩,⟨⟨Z506,Z3980,Z506,Z506⟩,Z1405,(R (R Z2194 u41 41) u59 59),Z2909⟩,⟨⟨(R u71 Z714 71),(R Z4111 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1566,Z2384,Z3307⟩,⟨Z937,Z1749,(R (R Z2641 u113 113) u123 123),Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3825,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,(R u7 Z1965 7),Z2814⟩,⟨⟨Z575,Z4041,Z575,Z575⟩,(R Z1449 u25 25),Z2230,Z3096⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,Z1592,Z2416,Z3337⟩,⟨Z998,Z1783,Z2674,Z3615⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3883,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1214,Z2005,Z2843⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,(R Z1506 u62 62),(R Z2275 u106 106),(R u122 Z3202 122)⟩,⟨⟨(R u65 Z821 65),(R Z4163 u62 62),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1628,Z2456,Z3390⟩,⟨Z1043,Z1833,Z2693,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1055 u69 69),Z1846,Z2699⟩,⟨⟨(R u1 Z379 1),Z3906,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1293 u25 25) u58 58),Z2028,Z2849⟩,⟨⟨(R Z628 u69 69),Z4077,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,Z2306,(R Z3236 u59 59)⟩,⟨Z854,Z1636,Z2470,Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3735,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),Z1886,Z2760⟩,⟨⟨Z481,Z3950,Z481,Z481⟩,Z1376,(R u42 Z2135 42),Z2890⟩,⟨⟨(R u70 Z674 70),Z4098,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1541,Z2357,Z3293⟩,⟨Z911,(R u42 Z1710 42),Z2583,Z3510⟩⟩,⟨⟨⟨Z164,Z3784,Z164,Z164⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2801⟩,⟨⟨Z519,(R Z4010 u60 60),Z519,Z519⟩,Z1410,Z2214,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z726 71),(R Z4130 u62 62),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,Z2389,Z3314⟩,⟨Z949,Z1758,Z2647,Z3575⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1193,(R u7 Z1978 7),Z2824⟩,⟨⟨Z580,(R Z4046 u62 62),Z580,Z580⟩,(R (R Z1477 u89 89) u125 125),Z2241,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1612,Z2422,Z3353⟩,⟨Z1003,Z1795,Z2679,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),Z1850,Z2736⟩,⟨⟨(R u65 Z405 65),Z3916,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1328,Z2042,Z2855⟩,⟨⟨(R u6 Z647 6),Z4082,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1517,(R Z2324 u105 105),Z3257⟩,⟨Z872,Z1640,Z2483,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,Z1895,(R Z2778 u62 62)⟩,⟨⟨Z490,Z3966,Z490,Z490⟩,Z1381,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2896⟩,⟨⟨Z682,Z4103,Z682,Z682⟩,Z1552,Z2365,Z3297⟩,⟨Z925,Z1731,(R Z2617 u49 49),Z3517⟩⟩,⟨⟨⟨Z190,Z3791,Z190,Z190⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2806⟩,⟨⟨Z527,Z4027,Z527,Z527⟩,Z1419,(R Z2221 u123 123),(R u122 Z3089 122)⟩,⟨⟨(R u71 Z732 71),(R Z4137 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1578,Z2399,Z3318⟩,⟨Z977,Z1769,Z2653,Z3589⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3861,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1200,(R u71 Z1994 71),Z2835⟩,⟨⟨(R Z602 u5 5),Z4059,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2259,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z789,(R Z4156 u62 62),Z789,Z789⟩,Z1618,Z2430,Z3376⟩,⟨(R Z1028 u5 5),Z1824,Z2683,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),Z1863,(R Z2750 u125 125)⟩,⟨⟨Z433,Z3932,Z433,Z433⟩,Z1354,Z2049,Z2862⟩,⟨⟨(R u6 Z653 6),(R Z4087 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1532,(R (R Z2328 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨Z896,(R u65 Z1670 65),Z2487,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),(R u6 Z1918 6),Z2784⟩,⟨⟨Z501,(R Z3974 u60 60),Z501,Z501⟩,Z1389,(R (R Z2191 u41 41) u59 59),Z2906⟩,⟨⟨(R u7 Z700 7),Z4108,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1563,(R Z2381 u106 106),Z3304⟩,⟨Z931,(R Z1744 u106 106),Z2627,Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1168,(R u70 Z1951 70),Z2811⟩,⟨⟨Z563,Z4033,Z563,Z563⟩,Z1423,(R u42 Z2225 42),(R u122 Z3093 122)⟩,⟨⟨Z749,(R Z4144 u60 60),Z749,Z749⟩,Z1587,Z2411,Z3328⟩,⟨Z994,Z1777,Z2660,Z3602⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1210,(R u71 Z2002 71),Z2839⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,Z1492,Z2269,Z3198⟩,⟨⟨(R u1 Z798 1),(R Z4160 u62 62),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1623,Z2439,Z3384⟩,⟨Z1037,Z1830,Z2690,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3721,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),Z1880,Z2754⟩,⟨⟨(R Z472 u106 106),(R Z3936 u62 62),(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1372 u89 89) u123 123),Z2060,Z2880⟩,⟨⟨(R u70 Z667 70),Z4094,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1536,(R u42 Z2336 42),Z3274⟩,⟨Z902,Z1693,(R (R Z2563 u49 49) u58 58),Z3501⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,(R u71 Z1139 71),(R u6 Z1924 6),Z2788⟩,⟨⟨Z507,Z3984,Z507,Z507⟩,Z1406,(R Z2195 u59 59),Z2910⟩,⟨⟨(R u71 Z717 71),Z4123,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1567,Z2385,Z3308⟩,⟨Z939,Z1751,(R (R Z2642 u113 113) u123 123),Z3569⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3826,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1181,(R u7 Z1971 7),Z2815⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,Z1457,Z2232,Z3097⟩,⟨⟨Z760,Z4148,Z760,Z760⟩,Z1595,Z2418,Z3339⟩,⟨Z999,Z1784,Z2675,Z3616⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3884,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,Z2011,Z2844⟩,⟨⟨Z619,Z4072,Z619,Z619⟩,Z1508,Z2276,(R u122 Z3203 122)⟩,⟨⟨(R u65 Z824 65),Z4164,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1629,Z2458,Z3403⟩,⟨Z1045,Z1837,Z2694,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1056 u69 69),Z1847,Z2700⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3908,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1294 u25 25) u58 58),Z2033,Z2850⟩,⟨⟨Z633,Z4078,Z633,Z633⟩,Z1513,Z2311,Z3245⟩,⟨Z856,Z1637,Z2477,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3737,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),Z1889,Z2765⟩,⟨⟨Z484,Z3954,Z484,Z484⟩,Z1377,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z2891⟩,⟨⟨(R u70 Z676 70),(R Z4099 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1543,Z2358,Z3294⟩,⟨Z913,Z1720,Z2594,Z3512⟩⟩,⟨⟨⟨Z187,Z3786,Z187,Z187⟩,(R u71 Z1150 71),(R u70 Z1940 70),Z2802⟩,⟨⟨Z521,(R Z4011 u62 62),Z521,Z521⟩,Z1411,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z727 71),Z4131,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1573,Z2390,Z3315⟩,⟨Z950,Z1760,Z2648,Z3577⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3831,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,(R u71 Z1988 71),Z2832⟩,⟨⟨Z587,Z4047,Z587,Z587⟩,(R Z1478 u125 125),Z2255,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z784,Z4153,Z784,Z784⟩,Z1613,Z2424,Z3372⟩,⟨Z1004,Z1798,Z2680,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1071 6),Z1851,Z2742⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3924,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1344 u25 25) u59 59),Z2043,Z2856⟩,⟨⟨(R u6 Z648 6),Z4083,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1522,(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨Z884,(R u1 Z1647 1),Z2484,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,(R Z1900 u69 69),Z2781⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,Z1383,(R (R u42 Z2143 42) u58 58),Z2902⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,Z1553,Z2369,Z3298⟩,⟨Z926,(R Z1741 u106 106),(R (R Z2618 u49 49) u59 59),Z3519⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3792,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2807⟩,⟨⟨Z550,Z4028,Z550,Z550⟩,Z1420,(R (R Z2222 u105 105) u123 123),(R u122 Z3090 122)⟩,⟨⟨Z735,(R Z4138 u62 62),Z735,Z735⟩,Z1579,Z2401,Z3319⟩,⟨Z981,Z1773,Z2654,Z3591⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,(R u71 Z1997 71),Z2836⟩,⟨⟨(R Z604 u5 5),(R Z4060 u60 60),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1482,Z2266,(R u122 Z3195 122)⟩,⟨⟨Z790,Z4157,Z790,Z790⟩,Z1620,Z2433,Z3378⟩,⟨Z1032,Z1825,Z2684,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R Z1874 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u42 Z437 42),(R Z3933 u60 60),(R u42 Z437 42),(R u42 Z437 42)⟩,Z1365,Z2051,Z2863⟩,⟨⟨Z656,(R Z4088 u62 62),Z656,Z656⟩,Z1533,Z2329,Z3264⟩,⟨Z897,(R u65 Z1673 65),Z2541,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R u6 Z1920 6),Z2785⟩,⟨⟨Z503,(R Z3975 u62 62),Z503,Z503⟩,Z1392,(R Z2192 u41 41),Z2907⟩,⟨⟨(R u7 Z703 7),Z4109,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1564,Z2382,Z3305⟩,⟨Z933,(R Z1745 u106 106),Z2630,Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1172,Z1952,Z2812⟩,⟨⟨Z570,Z4034,Z570,Z570⟩,Z1427,(R u42 Z2227 42),(R u122 Z3094 122)⟩,⟨⟨Z751,(R Z4145 u62 62),Z751,Z751⟩,Z1589,Z2412,Z3333⟩,⟨Z995,Z1778,Z2663,Z3613⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3880,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1212,(R u71 Z2003 71),Z2840⟩,⟨⟨Z613,Z4069,Z613,Z613⟩,Z1493,(R Z2270 u106 106),Z3200⟩,⟨⟨(R u1 Z804 1),Z4161,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1624,Z2444,Z3385⟩,⟨Z1039,Z1831,Z2691,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3722,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),Z1881,Z2756⟩,⟨⟨(R Z473 u106 106),Z3944,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1373 u123 123),Z2061,Z2881⟩,⟨⟨(R u70 Z668 70),Z4095,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1537,(R u42 Z2340 42),Z3284⟩,⟨Z905,(R u42 Z1698 42),(R (R Z2565 u49 49) u58 58),Z3505⟩⟩,⟨⟨⟨Z161,Z3780,Z161,Z161⟩,(R u71 Z1142 71),(R u6 Z1925 6),Z2791⟩,⟨⟨Z510,Z3986,Z510,Z510⟩,Z1407,(R (R Z2196 u41 41) u59 59),Z2911⟩,⟨⟨(R u71 Z720 71),Z4124,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1569,Z2386,Z3309⟩,⟨Z942,Z1752,(R Z2643 u113 113),Z3570⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3827,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1184,(R u7 Z1973 7),Z2817⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,Z1462,(R u42 Z2234 42),(R Z3103 u123 123)⟩,⟨⟨Z771,Z4149,Z771,Z771⟩,Z1601,Z2419,Z3341⟩,⟨Z1000,Z1786,Z2676,Z3619⟩⟩,⟨⟨⟨Z368,Z3885,Z368,Z368⟩,Z1283,Z2019,Z2845⟩,⟨⟨Z622,Z4073,Z622,Z622⟩,Z1509,(R u61 Z2292 61),(R Z3208 u125 125)⟩,⟨⟨(R u65 Z830 65),(R (R Z4165 u60 60) u62 62),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1633,Z2459,Z3410⟩,⟨Z1048,Z1839,Z2695,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
