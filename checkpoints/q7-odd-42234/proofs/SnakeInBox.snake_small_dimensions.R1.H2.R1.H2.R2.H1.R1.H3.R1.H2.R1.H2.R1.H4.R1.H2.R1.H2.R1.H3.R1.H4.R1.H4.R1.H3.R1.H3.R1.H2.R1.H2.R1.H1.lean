import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2461013 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15704662122) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226795) (lf 15906480331) (lf 139104396091565)) (node (node (lf 1319057) (lf 125356540198966) (lf 1319057) (lf 1319057)) (lf 35737953542169) (lf 122060220711062) (lf 1135043460841767092)) (node (node (lf 102814874558611) (lf 126458467762266) (lf 102814874558611) (lf 102814874558611)) (lf 7084401006900703232156) (lf 69825498701915) (lf 8121098337)) (node (lf 56628540137507) (lf 125908377247941) (lf 62129454227497) (lf 16912523388))) (node (node (node (lf 1351813) (lf 117657945423896) (lf 1351813) (lf 1351813)) (lf 132504104607917) (lf 14966972619) (lf 132507192090799)) (node (node (lf 99516071190675) (lf 131953878499386) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 48933972287513) (lf 16712016089)) (node (node (lf 14832378013) (lf 136354743648356) (lf 14832378013) (lf 14832378013)) (lf 140200686117039) (lf 1144036915261587614) (lf 3244301)) (node (lf 8486322024707295297670) (lf 127007486189767) (lf 128108608430249) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 117659019165736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103915996881045) (lf 6107603027) (lf 9372026984762365821102)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 105016045559963) (lf 977398781112287384) (lf 563017030879117372)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (lf 106115691421873) (lf 468429893160960036) (lf 3162443)) (node (lf 102816082665643) (lf 128106595147913) (lf 4501501009324950700106) (lf 16107233392))) (node (node (node (lf 385041) (lf 119858847760436) (lf 385041) (lf 385041)) (lf 104465954168982) (lf 14832803989) (lf 974931)) (node (node (lf 88520954929301) (lf 128657088397396) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810909) (lf 53332555767885) (lf 8523849849)) (node (lf 55528894341157) (lf 13624729795) (lf 1071984270166769830) (lf 12885991488)) (node (lf 15906218155) (lf 120410282221763) (lf 68727060930661) (lf 12483436602)))) (node (node (node (node (lf 1204359) (lf 16644186232) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 14832738501) (lf 9298240007367613317292)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 66524279119897) (lf 66526426882133) (lf 8121147447)) (node (node (lf 120409073901723) (lf 138553095848026) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244535) (lf 69825498701855) (lf 14167666970339222224960)) (node (lf 100616656707747) (lf 8412670172895966150788) (lf 66528037642313) (lf 10201653272))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 8855301943827497320592) (lf 16040845519) (lf 140203907735759)) (node (node (lf 117108525703317) (lf 109964048269376) (lf 117108525703317) (lf 117108525703317)) (lf 101716973658265) (lf 66526963769369) (lf 8523849851)) (node (node (lf 1302559) (lf 131956831289446) (lf 1302559) (lf 1302559)) (lf 140200551866551) (lf 6913040483) (lf 3211535)) (node (lf 3837174995301750308872) (lf 127008023044291) (lf 136904835899561) (lf 14362402902))) (node (node (node (lf 630801) (lf 126455112319016) (lf 630801) (lf 630801)) (lf 1499191) (lf 5839151171) (lf 62129856946225)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 104466222637210) (lf 122610379350171) (lf 139104060407996)) (node (lf 864779649745649808) (lf 106115557171377) (lf 128108474179749) (lf 3285391)) (node (lf 129205167038635) (lf 128107668971721) (lf 131407411765419) (lf 16912539772))) (node (node (node (lf 1433745) (lf 128654940913716) (lf 1433745) (lf 1433745)) (lf 1515577) (lf 4353854988144777773078) (lf 679987)) (node (node (lf 119307817394327) (lf 139652204838996) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187741) (lf 121510733455565) (lf 8523817073)) (node (lf 125905424130211) (lf 55531042021443) (lf 62129454243941) (lf 14630821978)) (node (lf 12684992677) (lf 129206509461699) (lf 68726792429613) (lf 14227767313)))) (node (node (node (node (lf 1597587) (lf 17046839422) (lf 1597587) (lf 1597587)) (lf 97318524526761) (lf 1695823) (lf 69826438324327)) (node (node (lf 84672462880915) (lf 109963645616186) (lf 84672462880915) (lf 84672462880915)) (lf 106115288719541) (lf 53332287348761) (lf 7986798679)) (node (node (lf 981886983952629915) (lf 15704342624) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216672799) (lf 140202699612375) (lf 3219847)) (node (lf 127005875314855) (lf 56630687899719) (lf 136904835916005) (lf 12080701492))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 3557187619) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 7822230220957885309060) (lf 12885688384) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136902151184537) (lf 119311441764505) (lf 8523833451)) (node (node (lf 12819112095) (lf 131957099724906) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 7181492323) (lf 3326245)) (node (lf 8560081976655523119240) (lf 8486466157489704943750) (lf 132506789159081) (lf 1106016))) (node (node (node (lf 1286277) (lf 138549740404776) (lf 1286277) (lf 1286277)) (lf 4353683833214512447510) (lf 48933972254741) (lf 132507057856689)) (node (node (lf 118209782210711) (lf 136352864600136) (lf 118209782210711) (lf 118209782210711)) (lf 1548349) (lf 999920078253801626) (lf 4686022498755334094910)) (node (lf 11476967587) (lf 869299194305118368) (lf 4353927054535982596134) (lf 3211649)) (node (lf 129205167022243) (lf 8560262138234951729288) (lf 129758144315562) (lf 10201735192))) (node (node (node (lf 1695879) (lf 139650057355316) (lf 1695879) (lf 1695879)) (lf 66524279136309) (lf 122610110881991) (lf 2040021)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021045) (lf 139103053766813) (lf 8523751489)) (node (lf 8412526037914533249156) (lf 55531042086981) (lf 66528037642343) (lf 15301910628)) (node (lf 1433647) (lf 1053955576194228418) (lf 132507057873101) (lf 14630469649)))) (node (node (node (node (lf 172037) (lf 102264782405656) (lf 172037) (lf 172037)) (lf 132503030849705) (lf 14027448519) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 12483035194) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719513) (lf 53332287332425) (lf 8121147497)) (node (node (lf 12684861595) (lf 17046683744) (lf 12684861595) (lf 12684861595)) (lf 140200686117051) (lf 140202699579599) (lf 3227913)) (node (lf 127005875364007) (lf 113812943986883) (lf 132506789404873) (lf 12483354682))) (node (node (node (lf 79790579942186610048679940) (lf 102265856147496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 270246767524986916) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 119311307448473) (lf 8255266875)) (node (node (lf 14966579355) (lf 136355548954736) (lf 14966579355) (lf 14966579355)) (lf 9371806279240076607646) (lf 59930430971973) (lf 3277117)) (node (lf 58827831877675) (lf 3837319128084159954952) (lf 8855486620552901755048) (lf 15436144742))) (node (node (node (lf 1679517) (lf 105565196386356) (lf 1679517) (lf 1679517)) (lf 105015777091735) (lf 414377900465750036) (lf 1085498367919390896)) (node (node (lf 1253401) (lf 119860995244116) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 1810525) (lf 17114579134)) (node (lf 55528088969251) (lf 5033730115) (lf 128108608413863) (lf 11275378728)) (node (lf 7315365933) (lf 12175256455500821782594) (lf 68727060930667) (lf 12080783412))) (node (node (node (lf 927837191354318982) (lf 116560447045686) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772715033) (lf 122060287959238) (lf 2072757)) (node (node (lf 7969822190145161560200) (lf 138552827412566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557138589) (lf 1135028616763637916) (lf 8389599297)) (node (lf 30239321546787) (lf 125908377182403) (lf 66527500754985) (lf 16107217008)) (node (lf 11879702695) (lf 7315628109) (lf 139104396091621) (lf 15301640209))))) (node (node (node (node (node (lf 1204357) (lf 16107044881) (lf 1204357) (lf 1204357)) (lf 16040452267) (lf 14027432133) (lf 9298240007368016167116)) (node (node (lf 1450129) (lf 126456051843126) (lf 1450129) (lf 1450129)) (lf 66524816023605) (lf 1777753) (lf 8523817079)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 9298010295745849426076) (lf 69825498701911) (lf 8121098305)) (node (lf 56628540203047) (lf 7822338331541218279556) (lf 66527500738633) (lf 17046683653))) (node (node (node (lf 1613957) (lf 119856968712216) (lf 1613957) (lf 1613957)) (lf 132504104607913) (lf 16040714443) (lf 140203907735783)) (node (node (lf 117108257235091) (lf 136351925076026) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 66526426865689) (lf 16712016057)) (node (node (lf 12684861589) (lf 138553766936676) (lf 12684861589) (lf 12684861589)) (lf 140200686117023) (lf 6510338141) (lf 3260685)) (node (lf 1384489) (lf 127008023060679) (lf 136905372803301) (lf 14227767303))) (node (node (node (lf 7379454313395251101828) (lf 119858042454056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685058197) (lf 5704933443) (lf 9372026984762097385646)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 103916399583387) (lf 1117012018828214424) (lf 16980484317)) (node (node (lf 106113677910169) (lf 139654889193596) (lf 106113677910169) (lf 106113677910169)) (lf 106115691421857) (lf 486444291670442020) (lf 3195211)) (node (lf 129204361732267) (lf 128107132035269) (lf 4501501009324950700074) (lf 16643981319))) (node (node (node (lf 647185) (lf 12080382004) (lf 647185) (lf 647185)) (lf 101167352037526) (lf 990910679573102740) (lf 974899)) (node (node (lf 84122774184073) (lf 131955623329876) (lf 84122774184073) (lf 84122774184073)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 8523849841)) (node (lf 88253503491431971867082756) (lf 111063963566275) (lf 127558852591782) (lf 13422862408)) (node (lf 11879686309) (lf 129206375243971) (lf 62129722662989) (lf 12885426193)))) (node (node (node (node (lf 1335431) (lf 16912449553) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 15906480325) (lf 1957999)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 66524816023593) (lf 48934106603545) (lf 8523800679)) (node (node (lf 120409073868947) (lf 139652607492186) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 52232909938767) (lf 3162371)) (node (lf 127004935774371) (lf 8412670172896167501956) (lf 66528037642281) (lf 11274616839))) (node (node (node (lf 581639) (lf 128653061865496) (lf 581639) (lf 581639)) (lf 8855301943827497287824) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280873) (lf 66526426767385) (lf 8389615723)) (node (node (lf 6375858207) (lf 136354877866086) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 7181475939) (lf 3244303)) (node (lf 128104447402149) (lf 127008023109831) (lf 128108474212521) (lf 14630469639))) (node (node (node (lf 9887797121271134814212) (lf 128654135607336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 31339772698647) (lf 5839151123) (lf 132507192107241)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 855787295844155546) (lf 121510733373595) (lf 2089087)) (node (lf 1335331) (lf 106115557105825) (lf 1062977070777794724) (lf 3252619)) (node (lf 102816082649251) (lf 8560262142083443769540) (lf 130857723322570) (lf 17046683655))) (node (node (node (lf 1695889) (lf 131953475846196) (lf 1695889) (lf 1695889)) (lf 35737953558581) (lf 4353827965996922093590) (lf 549504032302579762)) (node (node (lf 88520954912905) (lf 119861129461846) (lf 88520954912905) (lf 88520954912905)) (lf 139101174472891) (lf 139103053766869) (lf 8523817057)) (node (lf 99517413531813) (lf 46734412161093) (lf 66527500755045) (lf 786437)) (node (lf 15906218149) (lf 129207314800843) (lf 110016824881924623630434348) (lf 14228267092)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 106114751783085) (lf 6375989319) (lf 61030076833839)) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 101717107974297) (lf 66526426882121) (lf 7986798647)) (node (node (lf 4093878293) (lf 16107044960) (lf 4093878293) (lf 4093878293)) (lf 106115691405495) (lf 122610245099679) (lf 3227907)) (node (lf 100617059360931) (lf 56630687883331) (lf 128108608659657) (lf 12214255623))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 3959873587) (lf 132505178595533) (lf 140203773485263)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 136903762043081) (lf 8523833435)) (node (node (lf 14966595743) (lf 136355146301546) (lf 14966595743) (lf 14966595743)) (lf 7084410014100092207262) (lf 6913024035) (lf 3211559)) (node (lf 8560118005452542083208) (lf 1646665) (lf 136904835670185) (lf 15301640199))) (node (node (node (lf 1417349) (lf 139649252048936) (lf 1417349) (lf 1417349)) (lf 4353710855362368028694) (lf 414379549934633028) (lf 1085498367919587536)) (node (node (lf 6715326495144419672198) (lf 138551887888456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738222026805) (lf 122060556427418) (lf 140203773386943)) (node (lf 11476983971) (lf 869299194305052832) (lf 4353900032388126785574) (lf 1106053)) (node (lf 837765199746654370) (lf 8560262142083443769480) (lf 130857655943338) (lf 11274616849))) (node (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 35737953558569) (lf 122610110881943) (lf 2039989)) (node (node (lf 7969822190145161576596) (lf 128657222615126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021037) (lf 139103053717709) (lf 8523620417)) (node (lf 8412526040113556504708) (lf 112713432342723) (lf 62129454243913) (lf 15435874309)) (node (lf 3288719399) (lf 5167996997) (lf 132507057873069) (lf 14630920282)))) (node (node (node (node (lf 303109) (lf 105563317338136) (lf 303109) (lf 303109)) (lf 132504104607919) (lf 14966989007) (lf 132507192090855)) (node (node (lf 46732801155093) (lf 125356808634426) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184567) (lf 66526963769429) (lf 8121147481)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (lf 106115691372719) (lf 140202699579551) (lf 3260681)) (node (lf 6715398561535624495238) (lf 118210990497987) (lf 132506789404841) (lf 12885426183))) (node (node (node (lf 79791760533807327459983364) (lf 105564391079976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 270246767524986900) (lf 1080978823360118928) (lf 9372026984762366017742)) (node (node (lf 47830836371475) (lf 136352327729216) (lf 47830836371475) (lf 47830836371475)) (lf 4501284810151336230954) (lf 136903762026649) (lf 8255135803)) (node (node (lf 12819095703) (lf 138554572243056) (lf 12819095703) (lf 12819095703)) (lf 1581121) (lf 59930162274341) (lf 3350935)) (node (lf 58827026554915) (lf 128106595147973) (lf 9150634525732254580904) (lf 15704342535))) (node (node (node (lf 1679533) (lf 109963242962996) (lf 1679533) (lf 1679533)) (lf 101717107859607) (lf 414379549934518292) (lf 1085498367650955440)) (node (node (lf 3246879176145877778452) (lf 14227865684) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 35738221977629) (lf 53332555817045) (lf 140203706269886)) (node (lf 55528894275619) (lf 3615931174303144902723) (lf 131407143297191) (lf 12080685108)) (node (lf 11879686315) (lf 12175328519692063703115) (lf 68726792478821) (lf 12214255633))) (node (node (node (lf 139273) (lf 117659958689846) (lf 139273) (lf 139273)) (lf 66524279136297) (lf 122060287959190) (lf 1876181)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 1135028616360984732) (lf 8389533793)) (node (lf 56627600613411) (lf 117111747322053) (lf 57731273269289) (lf 16643981317)) (node (lf 12819243183) (lf 14027432139) (lf 132507057823949) (lf 15302008932))))) (node (node (node (node (node (lf 1335429) (lf 16107315312) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 14832771277) (lf 9298240007368016167084)) (node (node (lf 1712273) (lf 128655075131446) (lf 1712273) (lf 1712273)) (lf 31339638497305) (lf 53332287348821) (lf 8121147495)) (node (node (lf 102815008776339) (lf 131956025983066) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808193998979228) (lf 53332690001951) (lf 8120967233)) (node (lf 88859811120685952352403462) (lf 8412634141899923931268) (lf 66527500738601) (lf 17046741118))) (node (node (node (lf 73735) (lf 10201333784) (lf 73735) (lf 73735)) (lf 7084346957107568115856) (lf 14966972615) (lf 132507192058063)) (node (node (lf 99516339626131) (lf 138550948364346) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703129) (lf 66526963769417) (lf 16711884985)) (node (node (lf 14832345237) (lf 139653278580836) (lf 14832345237) (lf 14832345237)) (lf 105015911309487) (lf 6510338129) (lf 3326221)) (node (lf 3837174995301750325284) (lf 118211393151171) (lf 132506789388489) (lf 14228185172))) (node (node (node (lf 237585) (lf 11275075624) (lf 237585) (lf 237585)) (lf 12148056213) (lf 5704933395) (lf 9372022478413690945710)) (node (node (lf 118207768879251) (lf 119860189937736) (lf 118207768879251) (lf 118207768879251)) (lf 105015911211163) (lf 1794139) (lf 16980484285)) (node (lf 106113677893785) (lf 106115691389105) (lf 486445941139210276) (lf 3342667)) (node (lf 102815948431523) (lf 128107668906181) (lf 4501501008774590709802) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 125356405981236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552431766) (lf 1761367) (lf 811091)) (node (node (lf 88520954929289) (lf 136353669906516) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187765) (lf 53332555767837) (lf 8523849825)) (node (lf 95119098552483) (lf 1613893) (lf 130857387475110) (lf 14228168788)) (node (lf 12685025453) (lf 129207314784459) (lf 62129722662957) (lf 12886089792)))) (node (node (node (node (lf 1597575) (lf 16912621692) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 15906611405) (lf 62129856929895)) (node (node (lf 10403094675) (lf 139650191573046) (lf 10403094675) (lf 10403094675)) (lf 66524816023577) (lf 53332287348809) (lf 8523800663)) (node (node (lf 837756402579759250) (lf 15301640288) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956087) (lf 69825364451415) (lf 3187075)) (node (lf 100617059377319) (lf 1630279) (lf 66527500509225) (lf 11275395112))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 3691421747) (lf 1712209) (lf 140203773485287)) (node (node (lf 7822122132367603810436) (lf 117660629778496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288604825) (lf 119311441764553) (lf 8389615707)) (node (node (lf 10805829787) (lf 138553901154406) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 6778806339) (lf 3326223)) (node (lf 6789194545579406164104) (lf 7896134315035445444742) (lf 136905372803273) (lf 14630838362))) (node (node (node (lf 1417361) (lf 131952670539816) (lf 1417361) (lf 1417361)) (lf 4353710855362368127014) (lf 1744981) (lf 132507192107185)) (node (node (lf 118208171532435) (lf 128656283091016) (lf 118208171532435) (lf 118208171532435)) (lf 103366643761306) (lf 122610245001371) (lf 8523735135)) (node (lf 3615787041520735256611) (lf 7121298999747529801888) (lf 1892455) (lf 3187075)) (node (lf 129204361715875) (lf 7969930299079227113608) (lf 130857723322538) (lf 17046757502))) (node (node (node (lf 1302663) (lf 136351522422836) (lf 1302663) (lf 1302663)) (lf 31339772813353) (lf 4353854988144777674774) (lf 2072825)) (node (node (lf 119307817394325) (lf 14362083414) (lf 119307817394325) (lf 119307817394325)) (lf 103916399665325) (lf 121510733455517) (lf 8523817025)) (node (lf 125905692598437) (lf 55530505183301) (lf 57731273498697) (lf 1089632)) (node (lf 15906349229) (lf 129207314768067) (lf 132507057873125) (lf 14362001425)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849709) (lf 7449862223) (lf 69826438324271)) (node (node (lf 29138736029715) (lf 117660227125306) (lf 29138736029715) (lf 29138736029715)) (lf 136901614297269) (lf 48934106505241) (lf 7986667575)) (node (node (lf 10805813403) (lf 16643981408) (lf 10805813403) (lf 10805813403)) (lf 106115691405487) (lf 140202699612367) (lf 3350935)) (node (lf 127005338427555) (lf 56630687948871) (lf 128108608659625) (lf 12214919222))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 30238247673875) (lf 126456722931776) (lf 30238247673875) (lf 30238247673875)) (lf 9150449853405433594024) (lf 119311441666201) (lf 8523833403)) (node (node (lf 10671579287) (lf 138554169589866) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751483038) (lf 7181459523) (lf 3178801)) (node (lf 8560118009301034123400) (lf 3837319128084159971396) (lf 9150666052579048063176) (lf 15301927012))) (node (node (node (lf 1679493) (lf 100067638165556) (lf 1679493) (lf 1679493)) (lf 4353710854812276670486) (lf 414379549934632980) (lf 1085498367919587504)) (node (node (lf 7895918115861830975622) (lf 139651399532616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311931) (lf 120960977551514) (lf 17114710238)) (node (lf 93469629776035) (lf 869299194036617376) (lf 4353927053985891008550) (lf 1187973)) (node (lf 1053937981860438178) (lf 8560262142083443753096) (lf 1941613) (lf 11275477032))) (node (node (node (lf 1695903) (lf 105565330604086) (lf 1695903) (lf 1695903)) (lf 35737953558553) (lf 119311441649815) (lf 2072805)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021021) (lf 139103053717661) (lf 8389599345)) (node (lf 8412526040113757855876) (lf 117111478853827) (lf 62129454243881) (lf 15436128358)) (node (lf 4228243495) (lf 7315497035) (lf 139104127639757) (lf 786449)))) (node (node (node (node (lf 1122437) (lf 109961363914776) (lf 1122437) (lf 1122437)) (lf 106114751766697) (lf 16040730831) (lf 140203907735787)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 101717107875993) (lf 53332287332377) (lf 8121147449)) (node (node (lf 10805813397) (lf 128658162139236) (lf 10805813397) (lf 10805813397)) (lf 106115691372703) (lf 1004422578034032798) (lf 3178765)) (node (lf 8486285992611741450374) (lf 127007083520195) (lf 136904835915977) (lf 12886007872))) (node (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 252230719546621972) (lf 1080978823225868432) (lf 9372026984762366017710)) (node (node (lf 47832446984211) (lf 138551351017536) (lf 47832446984211) (lf 47832446984211)) (lf 4501284810151336230938) (lf 136903761928345) (lf 2072701)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 4362477601) (lf 486445941139456068) (lf 3211591)) (node (lf 58827831894059) (lf 119311039013063) (lf 9150666052578913616040) (lf 15704580202))) (node (node (node (lf 918828892453732484) (lf 116560312827956) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015642742935) (lf 14832804037) (lf 1085497268139327664)) (node (node (lf 3246879172297385738248) (lf 125358553464916) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 68723839311925) (lf 68725987057755) (lf 140203706269886)) (node (lf 55528357437477) (lf 13356277955) (lf 130857454854342) (lf 12214902838)) (node (lf 11611234469) (lf 120410416455883) (lf 59930565189709) (lf 12215001142))) (node (node (node (lf 401425) (lf 119858981978166) (lf 401425) (lf 401425)) (lf 66524279136281) (lf 118761685827734) (lf 1876149)) (node (node (lf 87421711769747) (lf 14630518874) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472877) (lf 1826911) (lf 8389533761)) (node (lf 56628003282983) (lf 125907840344261) (lf 66528037642341) (lf 16644087928)) (node (lf 16040468655) (lf 13758980293) (lf 132507057823917) (lf 15435874321))))) (node (node (node (node (node (lf 1597573) (lf 16643981329) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 66524279119913) (lf 48934106603593) (lf 8121147479)) (node (node (lf 120407194820755) (lf 136354072559706) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 69825498701903) (lf 7584096321)) (node (lf 96218610196643) (lf 8412670170696942895236) (lf 57731139051561) (lf 10200743943))) (node (node (node (lf 188423) (lf 125354526933016) (lf 188423) (lf 188423)) (lf 8855234388183685070992) (lf 16040714439) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 139650460008506) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184565) (lf 53332287234073) (lf 136904768684216)) (node (node (lf 14832607389) (lf 128658296356966) (lf 14832607389) (lf 14832607389)) (lf 105015911309471) (lf 6510321745) (lf 3162383)) (node (lf 3837174991453258285064) (lf 127007486173379) (lf 132506789388457) (lf 14362001415))) (node (node (node (lf 368657) (lf 125355600674856) (lf 368657) (lf 368657)) (lf 846777897163456660) (lf 6107619411) (lf 1974385)) (node (node (lf 100615985504407) (lf 13422559304) (lf 100615985504407) (lf 100615985504407)) (lf 104466222637226) (lf 122610379350219) (lf 16980353213)) (node (lf 725166411895472272) (lf 106115691323553) (lf 15638241477) (lf 3342701)) (node (lf 129204227498147) (lf 128106595131529) (lf 131407546245291) (lf 16912449543))) (node (node (node (lf 1302673) (lf 126455917625396) (lf 1302673) (lf 1302673)) (lf 104465886920854) (lf 4353854988144777773126) (lf 811059)) (node (node (lf 101715631349911) (lf 138552693194836) (lf 101715631349911) (lf 101715631349911)) (lf 106115557187757) (lf 68725718556749) (lf 8523849793)) (node (lf 99517145063587) (lf 55530236715075) (lf 1908841) (lf 14362386518)) (node (lf 15906250925) (lf 120410416439491) (lf 68726792429645) (lf 13422362641)))) (node (node (node (node (lf 1335443) (lf 17046683665) (lf 1335443) (lf 1335443)) (lf 91882494649641645491191824) (lf 8707854109071898132676) (lf 69826572574823)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 66526963769431) (lf 8523800631)) (node (node (lf 981871590655615122) (lf 15435874400) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705591) (lf 122610245099727) (lf 3195139)) (node (lf 127005338443943) (lf 56630151028807) (lf 132506789404901) (lf 12080021511))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 3959857203) (lf 62128917192777) (lf 131407411994831)) (node (node (lf 7822230220957683957892) (lf 119859653066816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184553) (lf 136903762043093) (lf 8389615675)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 6778806307) (lf 3277077)) (node (lf 8560118009301034123428) (lf 8486430125394151096454) (lf 136905372803241) (lf 786439))) (node (node (node (lf 1679505) (lf 136350717116456) (lf 1679505) (lf 1679505)) (lf 4353710855362368126998) (lf 51132995624981) (lf 132507192074417)) (node (node (lf 118209782145171) (lf 131954818023496) (lf 118209782145171) (lf 118209782145171)) (lf 104466155389082) (lf 122060556427466) (lf 69826975227999)) (node (lf 11208532131) (lf 869299194305118384) (lf 4353927054535982596166) (lf 3219847)) (node (lf 129205167055019) (lf 8560226109437932765320) (lf 1071986469458493610) (lf 10200743953))) (node (node (node (lf 1433735) (lf 138550545711156) (lf 1433735) (lf 1433735)) (lf 31339772813337) (lf 4353854987594686316566) (lf 2040037)) (node (node (lf 6789122479188201341064) (lf 125358687682646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399665309) (lf 139103053766861) (lf 8523751521)) (node (lf 8412490009117514285188) (lf 55531042054213) (lf 57731273498665) (lf 15301640197)) (node (lf 8707709976289488486564) (lf 981897982156300482) (lf 139104396091627) (lf 14362484822)))) (node (node (node (node (lf 73733) (lf 100065759117336) (lf 73733) (lf 73733)) (lf 106114751783081) (lf 14027448523) (lf 69826438291535)) (node (node (lf 46732801122323) (lf 119859250413626) (lf 46732801122323) (lf 46732801122323)) (lf 106115288719529) (lf 66526426882073) (lf 2039929)) (node (node (lf 10537361557) (lf 16912449632) (lf 10537361557) (lf 10537361557)) (lf 106115691405471) (lf 140202699612319) (lf 3211529)) (node (lf 127005875298467) (lf 98530627489893313900199942) (lf 136905372803303) (lf 12482723847))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (lf 31339638464533) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 30238650343447) (lf 128655746220096) (lf 30238650343447) (lf 30238650343447)) (lf 9150449853405299277976) (lf 136903762043033) (lf 8255266907)) (node (node (lf 12819095707) (lf 139653681234026) (lf 12819095707) (lf 12819095707)) (lf 9371810785588483047582) (lf 1876069) (lf 3260721)) (node (lf 8560118009301034107016) (lf 3837319124235667931144) (lf 9150666052579048063144) (lf 15435874311))) (node (node (node (lf 1417373) (lf 102266661453876) (lf 1417373) (lf 1417373)) (lf 105015777091751) (lf 396363501956268052) (lf 8892402629997261095088)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064504349) (lf 122060489179290) (lf 17114710206)) (node (lf 1351717) (lf 869298094524989600) (lf 131407277777063) (lf 10201636888)) (node (lf 1417261) (lf 1663051) (lf 62129722712165) (lf 12080021521))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 66524816023607) (lf 122609976533143) (lf 2072789)) (node (node (lf 7969822190145161576584) (lf 136353804124246) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557138605) (lf 995415378645057692) (lf 8389599329)) (node (lf 1368103) (lf 125907840311491) (lf 66527500755017) (lf 15704563818)) (node (lf 11879702699) (lf 6241755205) (lf 139104127639725) (lf 1187936)))) (node (node (node (node (lf 1220741) (lf 116558433779736) (lf 1220741) (lf 1220741)) (lf 132503030833321) (lf 13893198023) (lf 132507192090831)) (node (node (lf 83418980732527781374738436) (lf 128655343566906) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297257) (lf 66526426865737) (lf 545000433077911608)) (node (node (lf 12684894365) (lf 131956697071716) (lf 12684894365) (lf 12684894365)) (lf 140200686117047) (lf 1144036915530023070) (lf 3195149)) (node (lf 8486322024707362447494) (lf 118211393167559) (lf 136904835915945) (lf 13422362631))) (node (node (node (lf 6198790635083801870468) (lf 116559507521576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 270245118056103956) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 47832447049751) (lf 139650862661696) (lf 47832447049751) (lf 47832447049751)) (lf 105016045559979) (lf 1117012018962530504) (lf 8389501021)) (node (node (lf 14966841503) (lf 138555109113976) (lf 14966841503) (lf 14966841503)) (lf 106115691421881) (lf 486445941139456036) (lf 3342663)) (node (lf 58827831861283) (lf 128107668906183) (lf 1925227) (lf 16107044871))) (node (node (node (lf 253969) (lf 117659824472116) (lf 253969) (lf 253969)) (lf 104465954168998) (lf 121510330671253) (lf 974947)) (node (node (lf 3246879176145877778440) (lf 126458065109076) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 68723570810925) (lf 68725718605909) (lf 140203706269886)) (node (lf 55528894308389) (lf 13624713411) (lf 130857454854310) (lf 12483338298)) (node (lf 12684992683) (lf 129206509478091) (lf 59930565189677) (lf 12482723857))) (node (node (node (lf 1187977) (lf 12214599734) (lf 1187977) (lf 1187977)) (lf 35737953542185) (lf 999917878962077846) (lf 1745077)) (node (node (lf 102815008792731) (lf 125358956118106) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 53332690034775) (lf 8389402689)) (node (lf 56628540153895) (lf 125908377215173) (lf 62129454227529) (lf 16912449541)) (node (lf 11745452199) (lf 14832738507) (lf 139104396091597) (lf 15436226662))))))
set_option maxRecDepth 524288 in
private def p2461013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c32d46dd864218ac36e4a1d8c5210d432d4a1b863e1b6250cc3a10ab9285e258847c942b16642af4a1384460d3a508c1870365283e312855c941b05dc1264a0b861a0932504c61d0da9281e1c8854e93af0a8c4f1472d8546275a38ac0650e2a1cb215ec2d90579281608582ce940717ec02e4a018bfe19724f5c5ff13d527fe18f89d893fb183c4fdc5290a9d27e6294855293ef0c4c13049f58322157a4f9c51913e318dc36a49ef874615724f6c20500f127ae300805c93d318442aa49e7846609324f2c2eb0591278e111835485e30bc416449e1887e115a4efc50f07d6135a4eec6230dad276e0c8826292db0c644b649d9852209824ebc22306ad27561f684d693a70abc11181b493a3188c36a49cf85fa01724e6c5110901272e331823c93930e8c4e14415872a119c20a854e938f0e8c2b1450b8d22111c285839508cd27162208456938712b423e49c18b26158a4dfc6230cb526f617d835693770a5413149b9874616742b149b7845e0b6411c49b5845a09b411e49b386de15024d8c5290a7d26be35b89ad888219aa4cbc427132d26ae31c842700f126a629585d70b85269e30d85d2934b14ac2ed85c0932f082403c49638a56171215fc2bf12221ac448c89630daa0afc48886b711fa1ac448c87b10fee265c19589630dad26560bf855092c70afc48886ab122e1ac448c89630da61ec43fb86b711fa265c10182c705d622c4315899492c7258c15f89110d62246435b88fd0fee1ec44d289930846133a4d2c2bf12221ac436c891893270cb4195807892c70afc48886ab122e1adc47e84ef0fee1db4278805d05e61ec44c982c705920704084896293270afc48886b711fa1fdc35889190f620c64196832b116201e44cb8992934718a436a49938d62246436a862912261aac4c98916934302fc05e8980933f11544cec8250136218a4c0c181030625864b0800092c7258c03c42bf857e268448c497f865a146c36f42bf933a245c15f897f039e07440e487f70f621db4359898111fa0fb41f583e5002a01e402e810b09e2267a4d0c97f057e17240e787f70f622684196807908421b524d0c97f057e172436b499d857e25fc0e781d103921fdc3d8876d0d521ab448c88fd07da0fac1f2801500f201744ce810b065a049c164499f859204fc269499d857e25fc0e781d10fee1ec43b686a90d5a246447e83ed132e00544cdc10b09a5266618b82c89313057c42249858172093a394c17f0499171e05c8468857f25fc0e781c90fee1ec43b68989057e246435486b3122e23f4084810300f217dc02e85cb09de10a426742bf931225fc0e781c90fee1ec43b682bf122e1ab447e81090206265c394805d099e10342e542bf92fe262416286d7130a25fc15f85c70d9126164bf8989058a1fdc3d88999130a1ca24ccc7f70eda046c2fb85ca93130afc3fb87b11312135c47e86b312320b2419687290da9262615f897f039e07244c488fd0d661ab448c89171316172c2f7891313320c644c988b093330afc164498b8da60b224c4c7f70f621db426a899712321aa448b898909e2017215fc97f039e1fdc3d882c31316246415f89170d5a23f426b89978a2e145403c42bf931624644bf82bf05d622c44c889959226264e33687031229264630e86d6931f121c2294975800205844ba498b92fe0b0c0e487f70eda1aa4359891711fa0bd402e898989de13524c3c4ef00b925fe4bf82cd0f621fdc4c3891913161ca42e985cd12fe1db44c489170d5a23f41f58079131b0cac167498b930e24644bf832d059d262617a85f6930f25fc3fb876d0d52245c4c382cd13031aa448b82f51301261e2e885f705ea0b324bfc7f70f621db44c3811912fe04244c1872912321aa44c089170bee17424c1c5cd0ba607b4200805c92ff261c08c87f70eda23f44c186ad12fd261e3fb876d1312042c08088fd058e1ab44c389170bee17324c4c7f70f621db44c5810902060b1c4c385cd0ba617dc1f5891700f21aa44c4498b9316245447e86b30d5a246448b82c7130e0c642e688b10bde1c0c489498b8eda1ec43fb82c7026e261c2e685d30802262c00a898d02060fac02e807903d608140aa498d91fa1ab4336891693171fdc3d883ed07d223f403c86b313130cac48c4987826e1fdc3d8876d041201e431984231232174435486b3122e23f408185f6930723f435689170d6624642e887f70eda0b0408c82f300ba0f7c4c1898582721b624c1c8fd0d6624643fb87b100f218d42e649818fee1db435486b3122e23f417983e500b91ca631a863300f11c7e394871180961c4438f497f8bee245a4bec60d0aa11c2e385800092f70fb42e84979812e02744bbc00112eb012c385874d0e3925ce0f082c68bef17dc2fa805c92e30fac4b7c515099d25b617282c892d70e8c23c496986de231a4b3c6e30dd2245c336891492cb1a442a749638d621adc48c88fd0a2a1b5421184d7058a1b624b0c0650e1e1d3c394495f8e5201924aec2330cd5256e1af85ca92b30e342a94957819611f24aac28310e9254e4a988ed094a230a4a9c48f0926231a4a8c94f10ea0a0c42a494f84e209dc42c494d929a24844958569127125364a6891b0ae2247a4a6c56b0afa24a24a5c8ef091e24324a3c9471292235c24788da9293126c24488ec928f239447b848512292516086800300b9) (ReplayFast.packedGroup 6 0x236c5a285b316b12d960468117015d2d8e0a8817296c300f40774b5f82a60b1a5aec03d097a03da501c22d140606da5adc03501bd2d6601e81b7036a19cc5ac4b498eca2d24339881f007a06dc0da8b59829e05cc0f481dd058d2d5e5a082c896ab07441634b4f873611f25a2c6f711c9280e0ab823893272d144728993140623a25a6c3650a81264e5a288e511ae1e943f586d70db2146446d89930e0218ac4714b459696235a5a0c12d022a051a59fc2970fd6097c0c888df168223945ab8b3f0ace19bc35388dd0ada15a446088e3097a088c5a74b3f96ae0a5c4fb8b4111ca1fac5aa866f167e238c2d782230d4e0d3c0748b4c967f0a5c4fb825f02ee064446f87eb0f4a06345a28b3f11d12d5e14b89f7025e2d5614b89f70fd61e9412f818d168a23a41aa83510446238c1758b538dc6239a5a8c66f11b92d3e1aa834f169b047c0a34b3f967e23725a5c5b309661a9a5a4c483092a23045a3c5b30d4d2d0614b825f031a27dc3d287eb168223a45a2c6d70db210a409e80789687111c46c4b41852e280e37486e111c6239c11182eb069d260e05982648c0b0b3c1638119130517f62fe8a028c07180c02d8604967f14a4345860f0aa12cf60c8825e96771a1c344887a967324bc34688f0966f065c1334b35817212542354b33875a106421386569663080c0ea4b2f89ea13cc02e430180b2016c1804b2d890a2a22595c31d018e0982594c693164f14c43354b25880e10e2026c61d0c56013403c4b238a52292a590c5310aa12c7e184824c93db00c44f64b1d8c562c6e19586d69633086458bc62b0cb52c5624c8b1388822a32588c26d15492c3e19886d8961b08bc116887296171ffc2b385af15621f524c9c07913262c1a584c331160f146c36c4b058f8a01e2581c56d0a792c0609d848095ff111c3354afd8a5214ac4934a598d2a29623a6c15f0a7d1c9e3a6872695f708bc3354af986be0fc257bc39115eb13fc5784a53845e08e24dec269137a294c3ee4af38652099a578c69108cd2bbe116898495db0d9429e4aeb8c1a1702217c42f09320dbc1da49b582be26d2557c5290ade2aba574c4ad12d51f9638287e495cf1bdc4064ae58c5a1b52571c52915c317845254adf855a0d3256ec08f05912b6e0c5855e95b30e4456bc42f07692b56295853e93c3093c4d0824c937b09a44f089bd0fb11cae395806495a70e442354ad1860e1b4254bc0850106159c54b4acf888e11a2566c44709fe11a2565c6af15930b643604ac79002187432c4ac582a60752561c5d50d812b0635586c0957f057c0d34abd8c86172a529c0830102294a55dc60d0a62153a55cc22d04712ade1c68a86956b182c36b4ab38196285a558c15f13612abe0af8540955b165c32d4aab813608f2554c4a106de116a553c22d0cd52a960af823895470dbc2a24aa182be151254fc5290cd52a76251869e937b020c040826904ee26f43f24a9b8e02201252dc69114b52a66348843f14b52a5e32d865d0c4617e43ff856b0ff52a560af823c8b8f1a542e34a63890a298a549c48b14c52a460498a7c951f0214041861d0bde1962546c36f08a52a2e2ed853e951310fc2294a878c16153a542c52b0bae14fa541c60b0da92a0614f826294ff0d9422b4a7d887e115253dc43f0cd529e60cb856494ef065c2b14a7589b21152539c3f109ad29c61f884d494df18442a74a6d8c221542534c29106ad0db61b6853c94cb176c3604977888611144bb4a598d722572399c52b0bae15f429e471f80021ccc387c74f0e1d171638f80648b8702e412843f58b8a170c1fa83d893c3020c040828304e229643f247ef81362782386c6850d3d0136026870d0fde1f9252bc6850ad61a7a4dfc085010626fa3f7c66d10121c143fb47e189b6114a386c04d0cee1fac33a87fb0cf21f64336880909062004042808300d601a453286c505d61f8452b870d10221a0c34f82870faa1ba4402865d0cb2166c322471d8e3a012a386c6b90a561c343f786d68e1b29a418f870d04e21f72534c08301020d54134869f0d0a1ffc31188050e021fda52bc0850106159c2be8a5694cb013433a87fb0cda2024041808114ca29a41ab4a6b82be26ca534c26909061c344088a678dd61fda386c08501060c7c3ee86890d3e159c2b5857d0e191fbe18c831f0daa1f843ee822f0d1226bc33587f3087e14443f74a65810602041a9404d8fee20340268a5f8cde1bdc40446a1863e013e0c88a3a809b1fdc40680850106013c026860714be2024350865d0df62012531c43f14c3026c22a4a5f901a1bdc3fb4a5d8b06292a386c805137e1ffa385c70d0e15296e1c8846694b3294c3ee4a578cba201252ac57d1009294e18f835494a30a1c34f4a4f813608ea526c5db14970dbc29e4a498cc6291e04d815f050a08f2522c5db0a791d063a6874094870d7c1fe8388948314a4295892b0c3624ca51fc1910369273e17f89ce947b189c0ca855e94770a5c12f4a398daa1b641918996941f0eac5074a37875228dc2ae84810c4e18940688078946f004c1d4855d0ac6189c0cd4a35918e28ce25988ec946310241c44a2f8c4e196a516c04d009e0214303865c945723542c389249453289c46585871091289e2b6856f1079289626b84cf0902023c278810c944711ec1de8480944304bc09d8352930f13c44c34a1f8846)) (q (ReplayFast.packedGroup 6 0x2efe13e827b10252ef644285db11012eee09c810e977324942c28852976f04cc0404bb58406081c0aa4bb3832a15925d8c7270b952ebe03b84210ba607840e94bad8b3215725d5c6af0d56227a5d4c42508420d8a5d3c033005e11f25d2c42507612e8e35686ab120529b6298868b14d92e765ce8ba1926e176c4924b9f827204325cec93717322492522cafd14892e6e3b48749173314ac29e4b8f971e24c42ed891e972f01cc2904b9580e201b42904b938d5e1aa44534b91827a03525b1c375079927a65b189e88b1704f406b407f8b02162c490404380fe010a5c7c5d90bc224725c6c8810f8a21525b1cb6311da125c4124b8b819e09825c4c6ad0d5e225a5b3c1db0b992d8e24784a9104128c63c6848f0f3927a648a88f7092220ba4f2c86310be123c43647cd80b204323e4c033006215923e2c15f136d1f0644082a1104d1ef611787b984fe2a923d8c3ed06c507862e581e10ba51eb6349827384660c2413987288f5312442e3415d82ba26c23d2c48715311e8634589e8802b1de400a479d8ece1ea23ccc7650f491e563b0879c8f231d743ca47818f021ec23c6c76d0f591e263be87a08eeb1e143cc47698eee1e423b1c7630f191d663ad87888e9f1d5c3a7474b8eea1d2a3a4c7710e911d0e3ac87428e771d7c39d47378ed21cda3dac31313c901e63aa8078805b00740164753804228c2021c01d008500fe00e803e80830074020401780f6005a01cc07b0071005e01280168073009401c40798ea601e2006c00d00f1002e00580788013002403c40158f8200523d4c7a900291e963d280148f3b1e7400a47958f2a00523d8c7c900291eb63d880148f431f1400a47998f9a00523c8c7bd00291e363d080148f131e4400a474f8f1200523a5c7b900291d263da80148e871e3400a473b8f32005239bc7ad002901be037801480db01b400a403380660052018c031002900b6016801480e301c400a402f805e0052025c73b00951cc639d87308e271d2438947258e921cda38dc7490e3500063a580008e331d2c38c47238e9e1d0a025c72500951c86390804a8e271c8c02540018e2600024f0c69313c12d7629589ae964715b45914a37801a28da20ac6910829268601389a0930300a44c04b3380662cca571c57315c52a761448a9c947300cc51c4b358d2a2cd2516c083145927a629889e8964b0acc5b34ab185662d724d5c29916550e5e2b78ab0841f00cc4d5409f80fa083a00cc019013d058e00d8162830b00a40c2403b80560e5a00bc017007500e600b8038934b1aac4d24a3183ba2d8a4b3c0851649008e0118a30876300cc1d843ad80660eb21d7c033075d0e1e0118386808700b4021443d810a10f221cc085087110ee042843a815b007c05640af803e02ba113c083044d089604182248457020c11541478dde259a01fc02d007d01060168040810302040a349978066265a069c02f01a5035601780d4833f00c40cf419b8062066a06bc02f01ad0e0e01183828163007c0584229810608a20bac02102e905260408148834300c40d0419d806206721c4c02307110e1601183848717008c1c54173804205ca0b7c02102dd05c60108170968302045a04b65803e2d9257cc3fd15f1290e0118a42970f125c2e34b85824e13ec5c1c05b06092e0601e80f696d70eac2b2404d809a0c6447488db0dd61b945b54b7f828a0d5a5bec4290836196a5bac655083a19725b9c8e911c61ba43718b6b91ca19b44734a0387d618bc2e542e18b8e207a026c04d05c2088c4718b6b140623925b5c57d0dea2dd446e4a0396d60b8650182e111b9280e501804d16e623942be88e313ba2de65b688e896e7280c02687a50fd60abc5b98b790cda0d544738b7d0b51280e46f82e114052dd633a88e685c319bc47287eb11b60b8437b82eb11cd280e5ba88c1009a23742b588e5055e2d2c5014b75809a15dc2b68b7496fb18e431b807902661b625bdc03d01f12de646085670fd619bc46e855d0afe238c11186550cb610645924b73855e2d2c5b94a0396ce280c46b4b77822a0d425bacb5111c92dce46b866f16ce280a5b8c12d05912d6e09c82c896af111c46b47278be217cc02e40658e4e0192026c04d11b52cfe134869e809b013447287eb0e021bdc47188e704460bac170c34f055a2d5a04cc09905c208ea543c44708cd27f626e88d8809b19b4473804d0b5323a437288da880f1954203865a809b16a415787a50dae1b64353842916b6238c111804d132704cc1aa45a9967e21e45b888d70d2a264c46085a90b3e16bc46e88df11c60e4454389fd11d12a1e1c885290d2a2a1c36b4b71855e264c3d287eb0eca19bc5ad88e30b5e088c353834f06aa12dc33982e7168201041678b63036d2dbe37d88e696db1bac46d4993967e21e44c98269055e23941568b6d103d1c3e387800096af2d5c1a94b6d8d12236c254869e968b073c1634993967e21e45a2867d10ba264c34a84650cde23944a38b4984e21a7a5a2cb3f10f2264c34a8b45103e2d245b588e5092e09f434f4b6b84462da64718b5b8cda239c37d88da96932cfc43c8993168a207c34a834f05ca21741378a0311ca125c34f4a03967e21e440f834f05ca2174137835502820b4405c85b316922d6c5014b45968a088c4718b6711ca1c0446d4b678b662d6625e86a6968b1d941a782eb11ce) (ReplayFast.packedGroup 6 0xc00e805100aa1d9418c8321064601e428c85150e6e1d9c22386950006001400387810ebe1abc1198baf0eee1ea43be866f17ae1dc23d4c76d000600140038cde8ecb007436b435986b20f623adc447170d01563ae801d00a2331c3b38695000e001400186790cea19dc36b87590ee21d9418c8321064608b4673875f00f214545d787370eee1aec5eb40518daa00763ae805100aa00743ad8007000a000c3d487890eda19e466fc6f70f012c1e1918b06803b001c002800300a20c8c00e8b070f39007e084801f09ad00763ae805100aa00723abc2710d121a7a2e4c517099d007e2e482ce803b1194003800500061ea43c482710d120c8c00f801d19e61d5c0a186d9027a28c407782ad0e8633dc3c0867519be1dc267bc6f70ed933ce003800500061ea43c483230db213f45c347a98646001c00280030db213f428d813d02661db43b38cf30f521d3a67ac581150933ce00f801d056203ba678c09b190d0156028805509630c8c36c4055800e001400185170a3612c2028c75d00a218ac10183210c7218d43bb8cf119ea01546794cf5800e001400186ab0d721e044a2873a99e71d74003800500062ca43a54cf1800e000c00286d919ce1e64338867719e21e22673c007000a000c220843f19cd33c600380050006005437a8780928b0c643aac2eb058d01560038005000608cc02a83190e7512c639b84470ecd014603c842900a21b6202ac007000a000c119822d0e761d6c029c2e5058d014603c863300aa014c31b8007000a1ddc001874b0846109c214875d0eaa014418c875f128a08cc35c8b290eaa001c002800309ae1cdc22384410f3a1e6464484810962034a677c6bb0cd533b60fe822699d712d423d4ce9855a2eda673c79d0a221cda672c63900f1338e0c6831b04c933860e785cc99bf161434f4cdd8b0a2b5266dc61b1865336611e853b08b5335e18f89dc95ab057c56a4021803a008411181b699ab18ac314807899a7111c52c4cd18e0e0052667c69304993336296852f0e15332e168823a999305fc3498550998f1b5c28d8519064201e2662c6e30029330e34a8a9e99830e44653c531194d32fe21f8cbd8916171a65dc0f901ea04bc0a44cb98bde172a62dc3d118b60f5265bc3190db132d62b68cb38a5225961c8896499631bec00a4caf8bc20052656c485087e171a655c42109a932a613a89858d2a2612653c60d12c9329602c80570c0d32863488ca099470e4c1ca896099430e4464fc57b0aa5327621f848b0a65326e1ae83b099330b240ef82ce992f16045cc4c9586520b1a649c2bf0d762262648c6af191f0afc44c4c8d8fee002c004878c9917134c26b812707fe01724bac15b12e904ae01587110255322651c8478990f0b6411d4c858a3218dc36f4413826a034a095c4130256257a0fac24f03ea0942641c03d07a125f6298897c9903002c006802e98ff186c2af4c7d82be0dbc6254c7b82be2ff263cc22106a531de110865898eb15f44234c7381360372638c66f0f6531be0f2822697f70a645fd4c6d8502293a635c3bb06ba0e12542c15f150931a6336893a8c9319240d24c67804a00a455f87b294df01ec0af87f883e714c453741a98352069c0f9809e987b08bc16b8c3c95430dc42f18aa098cb0a1c13f88ba8a67026c22b417b8a6605ec2a84c6386be0ff41c24c6187220ed262fc44108a531761428a4e92d712cc4b54c5b883210ea62acc55099d3166272809d14f9315e499852b1241315609c84d48327064c12f4c538b2627ba2f4c1330a4105762f4815c97b308cc5ec4c5187f610e23ecc7d9001200340058758989f123c47d49fd89c627f2626c67111b5312e294856f0a81312633d890c988f002c3a14c4580161e22621c5e113613106110865c987f18444954b518ce22d4261ec09d047d30ee25b8bec9873111404b8454986f1f144864c358cde209a619c59913dd1c3e297852d0e1d30c63088910985f169432a4c2d888611143874c2b82a6074a614c2b1096e1a9c4d580cb08f611f413082630a1e156418d800b0339309e21f88fa984b2a544924c2381963072610c5031829307e60d81970902143c6074c1d896a0e8c23e4c1b832e0eac607407b80f601f40d44c1986de161c22986651365305e24c8a8c8a6b110c29a866a982b10fc2344c13813a08ea608c13306a5303e00680090061303649c815f00fe2a12605c42115f1302630d855c980f22c43d6887e980b13942708710980719b44834c0189b611045304bff888611143854bfd8b0e26ca5fdc0cb01e5298624e8a608e8f012c3a34bf98cee24225fbc671127d2fd63fe87b70b892fce21289ab0a3d2fc62c688c897df12c45f6c0cb08f52fae0be817b12c12fa62fc865297cf0a645f2c0cb04c12f8e14d88b097c305fc5364bdf887e119a5eecbdd11b6121c4634bdd890a12344604bdb8a6229625ecc30f049d0de61bc836297af14ac3354bd5921a23bc27f88fe8fe71fcc006800900161cda5e9c66d12852f463368908979f13841b88452979b236c46c84ff11ad20ee41d828b050620d241dc83b050e21625e5cbcb04f60a1c42a4bcb906a09c441b47bd85a61ef25e4c6b50d66225a5e3cbc7179223f428688ec9793140428188ea978f246447d84ff12152f1628c851b00192f0e20d842507a52f060e88604977f2efc41b828f102d))) (q (q (ReplayFast.packedGroup 6 0x2a3c4278811101a0a5c45d82d311460ca41648267026a2b7406a4a8f8cea248433b88e511a219e4436865f18f526fe343867910da19d449089bf151e0a6445d8a9b06521ef44514a9b8d0e19d433c886d0d2224ac49086d71a2a188c6068932951f19e4436867711ca19d44908a49105d26fe03386870d2224ac42788110b42158c2af820f066226fa533c2690d0e1194331836f154a3274406882e94bf019c004800d00161f2252ac6870d2a26f433786710cda0a5414f82a11246239c4378a2d90a227b65248830937f019c36c86d7041e156c09e8266937b222c33688889023213c0c8892a901b0a8414e88410d0e213a404c06713d9201600589ea8ff7239c4a18c2111f11fde18789e680d709ac55c406780ce1fec33a806a89cf0ca412f406b80d62032041c011021901ae3fb806714be1fea034c09b04de08ea033c4e70106299c408806900ce01ac40288090fb2351c5568b0b145920263398082900b19b404144e781062b1c2734801891e2b323ffc0cb13fd1fae0e885cc8107202453388110106159c2be8a551009020e40487f701062b9a3f2c1910196098a041c8090fee020c54d47d58312097a154c00f015d021615484b901562dea041ca6710220214041806900ce01ac54788010fca1ffc4df86230b3619643ea85d50cf22b543ec47e58fee1f9424d87ea8fcb299c40887f70e1a26f43f24805945a2012563ca671022178456388049a9b18746a5c3190dad28b653388110a6e0214041865b0c3a28b26a4c22d04a1351e40287f70e021bec27388088fd719dc3f54d45863e28ea50ac6231429299e6a28a671011351627386e50fed350e06a8cf89a8314a42a84d3f82ea0552684c2811a1130862428c209a7b179438e4d3b8d1e14a42b789949a7306dc0da8d37829e05ca69ac361075d139e336880c86d7139c1b58452955b02140418623155934ce0a982ce9a630fb42674d2f83a6174a696c10b059934ae2ea8b229a53178429e4cd58afe3352693c10b09a92b1e04280830baa176c5634d258d0a348e2bb869e9a430e346044d1f81f203dc04580d69a3b0f4c64d83d49a37088c32a4d1985fe17da67cc26319f20982177c1d10ba10bb617682ef00b933ee260803f079d2eee08c8bba892b125452d4cd58bae292a663c40d024e0172660c49f0d3d32ae2cd85e7831e157a1b6c5e706d9322e19186d70db2146c43d887f0d22220c31186fb110d32064f98c1f160e1f7260fc63918370c8436b47dd8fba002c004800d0f21303e111865c97832ec445e86ed12852ec637086f9117d2c7e45e88a5163e222a5d3c55f0aba0e740cb8032972b32ac26947d18fa2002c00680090e9d2a5e1168cc294ab2a5c52a40038006322a597c00319012bde0018c1a93d7000c60749cf8006307a4dac003178101be001806e931b000c5ca498780062ec2036c00300d900be001802e80e3000c0384031800600c24bac003174d00ce00180328f93000c3e4478580062cba2fec0030bf9181600186048e4f000c393477d800627aa3bcc003139d1dc6001898680bb000c02e45f7800617da3b6c44715ed15ce2b98cc08ec30ff41f74231823204320eec1dd03a501e6090808080ab0dc41b489748043000c018802f045a08bc3c88af30e7500760ad82310479001e18f8005852e0992001c0210ee2015400e8007000a000c03c876d0ec21e2467d87050ef2335c3ca4079803a26d42328007000a000c3b687610f1233ec38280790ef21e5414c829714360c7c5c886d704ce18ac0ce4079800e001400187050dd601e23b0c66d004101e63ca80790f090086003800500061e0401087610dfe1db2028c09b0ccd00860018005000e1e04028876d003a0c7c0018005000e1e0437b86fb0efa1de414d802104be263413049b5803a001c00280030f3a1db468d8779136a1e0437b86ff0dca1df43ca878505360c7c68c8cd50dad26d63b68cc7136a1d82663c003000e00143ce8d1b0ef21db400e866d0f121bac3c28a1b0a3633546634d1b8eda0074003800500061c0438386ef0efa1e543c2829b00f1346600e831d01a2098268bc5af0d4d33863188ce09a2b18b436b4d13826a0352333c5870ccd34461d784809a1f0344133498d8dae1b6409e898c8f531ea40ce4d0d89c62a4a03cc01d063e286c03c813d04c101e600e831f1436097c36b820700f11ea610387a8952b111c686466782be2a5433389b29a1b14342344d0b89c62cb2684c4e30ebe19a45304cf386521b5a57ac44715e92636002898d19e501e6214807898431a346104d07887e11aa682c4cf0852172a681c6330a2a1b7a680c55b090133fe2b2825d090133f614c80cb13ed33ee380876c99f308140ce4cf7894231ca679c2070339339e0ce826699cb0c7c36b4cdf8882137c22a4c138b36157a00ec01d0006001c002876d0ec2304c3be866d0dfe1e02609c01d0ec21c143b64b878d6e19aa4dac7050ee1263631b8ce48f5307fc2e64777839e174a3b8c66d0ef91d9e0e7898c85b70b6c60947658d6e2f5a3afc2dd149d1d762818cac8e7316b435340218b5e0082389c09b1369093e0cd855e816f1a3c18880b7049d0b8e17187130e7101563ae8784803b00743c28007000a000c02a87890ebb1bac3b640558006001400380550e6f19b43c04055803a01463c286e50ed900763ae8007000a) (ReplayFast.packedGroup 6 0x351e6b18d470dae18d46a84d5786460cb445e82d311491926336866f124619c4473867310de192447c8d631aca18d436b83211aad35963368d511a6a0c8c6ab4d638a32358631986d49aa319b436c8a2d0a3634d264ac6350dad19262b485290c921b6436a83070c1608243198d3506460cb445e88a515de20c43d68851164a281c4694649890a10fc27e8af1072a0e4c27e8c8911a6121421f85690a52202c3bf85c7182a20c44d08b250aa22144136815f0c920e5a644c485153126be337866d124624b449d89170a5219cc437867111ce197c34b89350bae322436b86d909fa10a431f8203040e26bc47c8495087e12144de8af107222eee4698cbf10622c941cb8850935f1b642888909135e08b4117888b114a099c64a82cf019e2eea644c66f0cda248c49d8935122e19cc437867111ce197c34b8d59137a08b46a888f91912355a6afc2090c7d357628c8d5b873e11e2644c06706460c8469a85190daa28e46448423090212dc20984d716ba24226a8c3071aa12bbe1358aee9ab30c7c6abc70711793546570883119ea2c2c4288b2511a534d6033800b001a00243c0449580ce13f4338866d11ce23e421f892d0cde097c133829f0d4a1a8c150803f10622e4424a801111a6299e1d8880d87a20f4c20183888cbf19b440687b90cbe23e4496869311160c7c6a388bd122e28d628c866d0daa18a4383893a8cbf20343dc86630ce219bc3398d3514ce146432f86930daa18cc3148427171e11e425b84b3146a35446aac6fb11c535465c78d511646354e37d891e9aa321dc42d881d063e1d7c4544a358ce219bc46d890d164628d25f1c6fd1155197e32f88b50ce2237c33988671a6a299c28c86630daa109c3af8479096e20a232fc0670cde246c33888df1a6a299c28c865f19121b542598629119601544944a679a6a20345f18a67116a0c8c19089be94cf203469a8be314cd353e09d899697c7351c33186710ce61a4c42a887917c61f7419088750dfe21fa5f1c3230276146c43a847b096e2f8a6a3c06706620cbc404800b001a00244ba8b2f0d4a098a69ac80d0f7223c4349887b063e344e45686ff11d920364068c978db210a436b4a2d8a321b62406c80d145a325a678c4db14c1338e01e81b699ab00f40da4cab840e20125f1c75f102d28b634986710cde19cc36b86d9145a23bc43d88d710be32ac1038805027a2f8c130480580ce2012655c673145a217c33888d70d2621ec33788ef04be2f8e14f82a1108229244104a2d8db21b5c34986710cde19b43398c9d040e2f8c49188e710de222c12f829f054228b25f1c6d7040e18ac34986710cde19cc5f1891f11c621ac443825f053e0a844268ca3949220b264ec0670a362f1400580090fba00c4017826697c71b5c34982070df621fc12f86fd17c5325e406866d11e224b436b86d9121e146c4df862b155b1bec494480d8dae1a5434888830ce2237c3398867155a203433186d9192e24a431589bf027a0984150829b10521d7c45a4c978d222034645c6fb121d321e2f083969887175c64b4a458b7e2912570c26f15dd18f62b48c4283e71a2c0f9463b8c7601dc31e40558afe2b8200dc01b00a930ae0158ca2981b08bc6434beb80522faa5fac22f19e11dce3b98bf494171a3c5054aef8d2a2bba3afc2810ebd2a862c08aa0975f10a45d7415d8ade0572585c52b19a92b9e3138caa952b1a3454a4add8c5a159256ac29719c52b1e0ff8c2a9573107c69a41dd82a20772209c08f08252ab63dc8aad08521b62556c6d70f73203434886950f72220c18f8a9b916a299e37f890e93d70f4420c83d4937f019c0058009001a1d2a3dcc80d0d2a26fc3dc86370c72188c3ee888719161bf443a47b98ce61a544df88550cde220440689eb0f72295609f86d48f73198c52f88090642157c43a859f05ba1ee441b49eb8d2a20344f688870d2a1bec43f49bf901a0cc418f832f0652295453389eb14be27b433989bf0dfa21aa533c067065e0cc431b8a67001220243518b2f04c526fe3378a5f13da2a6c4df86fd123d2a6e3388b51107e224c13f87c493db1b542cb84250ab926fe4f689bf0cbe159c2cb859d109a2b8441e49ed85ba198c3dc49eb902218dc4f589bf937e15724f5c6370cde22cc33888ab101a19842ce86d5115214541b78487116227f4229481180ce002c004800d0f29203634886950d0e26f440688110cde19b43398923125a21bc4f5831f153622f24f5c0670cda19cc437867111ce19bc491826104be2cf40cc819710a21b5c31b89eb018e27b254dc66306620ca445282d314aa1ee44284a199432297a533c0670c6e083c404856294ab019c0c8859f15712046033880d0d0e1a544de8691125624fc33a8679124221b452a88d114ce22ec54d83310652228c4088aad109e168455cc9f5041e158a556c7bd124120463438329114622ec34887bd10212a6e3438695137a2034348893f04be2a6c4084a8f811e344a533c067183e0c7c50d826104be1b5c09e8a6694ab1a1c49f867910da19dc47286751242197c63d8a5494cf065c31b89ea94ab019c343893f0cee239433a892106de19e443686911256203434a89bd109e204459e826306620cbc64e882f01862cbc31b8565137f109436a480d8d0e1a544de869108ca295449f86750cee19e449088e510da26fc4688a6705a2)) (q (ReplayFast.packedGroup 6 0x35b609a8d6c830304fc0c04da38b1e157a6c0c103059935fe2b5886699ab16c466a4cff84fa21520c0c13709a5058e0bf818102c52cfe1d58cfe8c9b0f2c436864d10de1bdc431464d9b5621c41e5886d0c9a2cfc36a82091afe21ac4d187d9064636c26bfc3cb1b6621b259fc64d1b5621c41e5886d167e21543448db5079621b46d588710c9a2cfc42a867710ba36a409f867510ca35fc18c832110ae1f6411985190a2a25244308dad0d7617bc5eb88689aff0f2c6d8886c967f0c7c6d8464d9b4619d4432867710ba36ac43883cb10da1b6436b84291b52218c382849b0e022164435862b0c3a188c3ec886915fa219c28b81330d0a15ac43086b70c9a2cfc695464d879621b43428d810c9a35fc36482eb10ad36061e5886d0d0a0d4c1758d809b470f2c4368da31b6b21ac6d9c70110c5368e1e5886d1b4636c642c870510c536be10a86589b471b1c361867510ca19dc42e8dab10e20f2c4368863093636b436c86d7085218ac31187d910ce04cc2b58da306a136b66d58871079621b418f8323064221543ec86890c52268c20d86590ca6088c2b38da09b570f2c4368da78dd6218a6d1c2690e1936865e5869e819b03340364d95827602424f6c5d5085a194a1e5c673079621a44f68d9510d628246d04c51882e31424f6c6730cda21bc43189ed0df621aa6c7c29b1a5527b633989ed0cda21bc1e5886910c6187437288709a5704f409f826093db19cc336886f13da3662525c56d149533ee0c68a3a93db19cc1e588690cda21bc4318d8f0dae34ac42d8da30be227b46d380670b5a04fc33983cb10d219c4337831906421f64212841b16fa2ebc1a2822300261a9c1c484bd19f527b6339813f10c619b4437851913d936a621f844110be14444304da3827e19cc1e588690b96173421082010fb134ae3398d8f0dae365c433813f09fa0f2c434867110ba19bc43287a510be14643ec82011a5617326cbc5971b25363e3398d9510d5360e21f848508cd32f624c8452879719cc6d18d8310c6365c27e8d9510d619b4437866f10ca176c355867110ba36ac42f83cb085218ac36987d902661b0437f82d110b232f41a843cb8ce636ac42f8da31b06218c336886f0dae04fc1e589ed9b521f621e5c0670ce6368c6c188630ce2217427e8d9510d616fc336886f0cde109420d89ed10ce1e946c7885b0b5a194c0f38ca500ba102c1e583cf097a00fc1118da69b5719cc6d18d8310c63654435866d10de146428d87d90c561b5c6d4c3211b4f1bfc42c4d838ce636544358da30ce2217436a86d90c4618a4315865f0fb2360c09d8137087e110442f886108f6120426b8da589662ae26d1c6731b4319b44378d999b3221c26cfc18b036536762c3853c9b3706642af4d998dca218a6cbc6730cda21bc338885d09c6218a6cac6730cda21bc37d88629b2704fc2af855d1b2310944044d3b8c2234ea6c7c43f0cb616b442d848714b532f621f829b0562215465e88149b1b0fac6c5c3ed07593626243868d087e14a41c8856d14b61b342a74d87872227ea6c2c3910ada27ea6c1c2090ce619b4437866f10ca2824311862915fa21a43ec86ab065a0cc46c0c8571aff257442a4d7d90ae08cc42a4d7b87fe0fc26bcc8a1113620e4643889c9aef226c0af8838971b2e3441b4d7589ae133c08d810c9ae711e46b8cd6b08f535be02b84fa9adb023c0864d6b80ce1b646a786d4885f15fc2174d5980ce00245974d0991be219c48788b51a1220a24fec9fd11b6137c47e4d579646233a6a8cad709ae133c08d840509f52b5e20b83fb0875293e2b4839106de2b5a4f0ca4309ae133c08d840909f50da61b489e0935f063412f460580ce073c302464982460c1224ac66d125a19bc49185290ce2239c32f8649135e1b5c36c84290c3a18ac49a8d511a6a23e428b843f12121adc335866d1a6a04e409e867310de08b4117888b114a12541308a35853e0b3c0a9819c935f19b448b866f124614a4339886f0ce2239c34b89af137a28d46ab8a4f117a0c6419088a51a6a18a436a85190a2a23e4484843f17771aec54b4a4f9aae08b4183852906760b4c452832b1a6a18a436a84fd0a32145421088f912122bbc53d88310d6e1e9449a88d303c216b4592822516f928d6339866d10de1a5c33789230a52245c4d789bd045a19c44738a4f126a2eec36a82090c5234d4191813b065a22f4452826b0d72356447c847b096e28d26acc22d1a8f14a453d4bbb8a5204fc5dd8d350a32145447c8909087e1adc54b4bbb845a2c7445286b914f623e428889ad1211293e34b866f0cda248c2948917135e26f4339886f0ce2239c504861d027e2eec69a8b1d0642293c45e4bbb89fa19cc336886f0ce2239c33789231ac6108447c85cb0baa1e945dd4a4f941204fc30e822d067609ac1998077040217342ea839710a216bc58c8967164a28d65278830935f19b4339886f0ce2239c198831f065e0ca469a88bd114a18a451a822f0daa23e428a843f19de2422324c66d125a245c49d89af0cbe19244458d47053e356436b86d904be09843198d69827a32aa6acc66d1ab1351e336865f125a245c49d89af0c92222c339886f0cde248c4288d47063e0ca445e87bd1149351e337866d124626bc32f892d122e24ec324888b1a8e15a436b86d90c1618cc24a8d6782ee35026b2c32f1929) (ReplayFast.packedGroup 6 0x24f438188bf012a12047228004812b034471a8b0b126d00de34e869b0d32276434188710d0a24bc34388fb0346044405980cb01a2033c419803f012a05dc12e825b0332065c4028af70eea00dc492867b11d2026c06d8363084619d42ae89430b1e037637a893c81b7198453f403782be069c0d28037041a235406e88e90136036c0a0833d06aa22fa06ecae9095a106c5b140958d061a1c47d8111019620cc0678685125e034434e869b0d321f2c4ec88710f06037449e8e330aca157c619838d07560ea42c788d51ab21dd4492803703e2052c0af89cb012a069c1db818506ce1c7a06ec6830d0e23ec08880cb106602cc4ec88710dea250c33b88e901ba292449240dd8d0627644388685125e1a1c47d80dd11aa0e8c4e040dd81361a7434d803701b904463418e470d061a14497868711f604440cb8b37063a0c6c00583ab1c821202088c6830222156441989d910e21a14497868711f619843ba83a9090211f41bc826703322464380893d0ca227242cc88e9141e00342898cf11215194634189190dee250c34b867709850de6343868311f61a1449783a910661a7434c89d910e21a5c18e831b1c8a00342ae8565175210840bb83c5098623541bc8037157e24922acc6830d0a24bc723829904c2098c3f08e3884af07ec32c411183461a0c342892f0d0e23ec04882571c8e0a64088826284af003c3418685125e1a1c47d8e4704ae36ac09b831b1c3a38fc722856484af1a0c34388fb0d0a24bc0d18e470222095c328848108f638ac1d1855b0ab203f434b891909861c0437b893d12861df432a822106921e14364465183321a5c09c800915ee24645a0841b085211f438086f7127a250c328877d0ca619dc2cc84c28ca3046c08c86c90ca20d4a088c19904c227dc09b8809139e38ac57b84290222015c08d8119022a24641ab86f71c26250c36486518ca21572724c6f71285391e45f87051231391609f84290412390e004800d0ee939062b28429027e08240054e3f819e120271ecd5904c538ee0058e1c9c73065c3ba49d98d06276433c8e3792861bdc48c40df8282037a71ac6310c5e3562719c6250c4e3562680c65b0ca6079c1124bc58a36034468049d9978a2c245e286871c3e0cc44ec813d143538c631186da9c3b0ea41d58009006532160cb800b0c6e2daa5e2cc850d0a2f144ff8e1a978b32144ff8687178a387a70cc00d0012002c3ce4bc5990a27fc70c832f178a1b544cb86370c46387464680091022002c6684bc5990a38644ff832f0a322f146468e2f8e0a2042716cc8d0012002c713c70100293866642868504ce38647134e2b83322bdc2404e298c5232aa642c685190a389e48786f71c4d0be617c80809c4f19e44964dfb881a0172114c1b50366078c1144c859c4e388c6428565075611dc6fd4c859c4e033c12e8199190a2cba713ce270d0e1a144788e231c520cbc12e8d59084a1592714c6870d0a23c471186d69bf737ec6ac4e278d0e1a144788e230da9389620c83ac9c4718dc31c8d589c43010c25f80f49c3f22b438288ec9c3b2f142404e1b916a1c1448747e18d061a1449781990d0e23ec06586610752285c23e848111d2120c09f89191012273c5d4890b06ca1f8270cc199100a18dc36b4e178ad62d2270ac43f0d1a19aa709c1f9044d38462c6869e9c1f0a644fb4e0d8b36303a705c3230dad382658e86d70c52356217bc2f905ee0172703c4d3099e040c1f2805c9c0b07845634e0385420a7c01f4e018d0a1a244414dff9bfe206c13b88169bff0a3413e88749bfb1ae435b88969bf70cbc6d441cd839a002a6fcc6390dad37de17482e700b90bd617a82f300b937d6189825e9be7187c31080089be337c44238579123537c62b58585109137be491858510a1346648a84db120d019e0338d18998f019c663400380ce000a597c067165d30a60338c2895ef019c57b49cf80ce273a4dac0671369261e03389868017019c005400980ce0022006c06700192f160338bc48f0b019c3c245fd80ce17f2393c0670e4d28de0338a368efb019c3be4a3980ce28e23bcc0670ef11dc60338770841f019c107403f80ce00fa020c0670081265e033899680bb019c02e45f780ce17da6f6cdeb124619b44904deb8cea19bc49f4de9879621b433e89209bcf110c22289809bcb019c16382c90392040c02e4de380ce0c6436b86c9058e0b2436c820308522d6c2648009021d37861d085609bbf019c4028009001a002c01985609bbb188c50a855d074220226edc06709da13a402e4ad389262b4a0c2c6850d120612545c52b151537660f481729baf0a745f24c4580ce00346224b0580ce145428b8b049bab019c6ea851b0a3200226eac0670a3614640058bc50f11374e36b8cab04cd374643f817f121d0bb603382ec9b9f019c2fb85cc9b9b11e424084b501a5311e033800d188d353e03382630ac6353c2af4dcb8846135c4e684cf1b93046c6b64dc79b8e1bd437b89129b8f245437d89389b8b1bd437c88b896b704fc5ad4dc3840e066a6e0c011001e0e2402d81729b7f13a426a4dbd9b7a250c356890a9b7b1aa435989089b77241c35989409b7317442e5820303a536de033800b0012003439d4db5978224fa64fc17f193d345e1578d169b67107c1b083ee9b5b004c1f481d4938f16844e34dab819e099a6d4c6390dbd)))) (q (q (q (ReplayFast.packedGroup 6 0x39ee73881fb041201cc1c18013001e1a0c08680590cee0e141e18e5d8cb2310e3388c9c8707343c0098e5d1886152469f8e7b0016042409f84d115f20f940e883830b9a164c2d286429cf7081473bc1cb02a934fe195832d0015310e72e8d0f00260d942b3838914860e1c02d82ef099e04fc005880903960c541958e770b6616b462186791a7d310e6f08e3b124624d44288c43127538ee3718e3a9cf324d42eb893a9cef04fc005832b062a1aac4e74e75997e20ba355c4d505821b22354c6ab0d5139762a38e5c9ce72e4c35a88a49ce3082410085cc9cbb004c1c48a4300b23972354c6a9128539be345868f11052d8e5b188e89cbb3974736c13f026e134272ec00f1cb936d6198832f0015343e6da8d0f0cee39ae3388e489cd3254c46888f7091a24526dac5471b69399e07a80f7023a02ba732c0371cbe23da731c8e10a62237a6e8cdd11089391672288fa9cc3225421f88929cbf00dc348892a9b6b36d403a8a43001e004c1c480591cbb043426a4e53948613526dace530ce236d271ac6731c9e378472d8afd1c69396e48e88ef123623241c881f29c6b1504522886902be212a6f0cb9d12852ce671a8b3911f536d672986771bc2395c72446a98d521ac449a49cf939e36d261fcc3f1265396648e86111235395e28a89a29ca737840098e530b5a168c1c34e538a8e3784009838914860e1c02d84030b3216c403b84d5099e0b1428a84291ca605540ba8e558cf239267248e519ca224fc37589169c93246472489409ca7067c1898e429ca31b8437289149c87089432c4de19bc219c47214e4f924624b44288aaf10dd39364a188f90a06245a700ce0111dd392e4298925125e321c4384e439bc219bc7214e4591aa23a454c892e9c87378468780130ace0e24521838700b616742d98e4296731a2c59c4afd95fa2474298891a9c870bbc26a82c51c8619cc0ba4e4380ee390a71fce3f127a1b944894e4382aa05dc0cf83130cda39044a1893514da24b2720ce3b1c7f051c37d89189c7724f437388b89c6f38dc47d46ab8d521aac49b4de18a8e378271cc88b197e20c271bc9191a1623a271ac6911671384e47b8503122937866f086771939313e48c8c4f128137865218de09c03140c4864de189aa0b046cfc6c91939360637e86fb116112466c0848b103e124446d448b890a122c4124d8191da235c24e88209a47348c34a869311e1348e43d86911105343e28a84cf1997108c36a4c9d9b8e24ec49f8701122d321627188b0990300dc444869511ed309633b8c1b8a8e0e22609c26904e2098c3ee4c0d80ba0f944c34bc18b9a17c439382ed1b012ec609d8135059d2e5602c805b0605069e0af827f034d2d8e24d8918967700dc1448d2295ef05f4309855094ff002c721443d8446166c0da43b580b619b44a0803711aa19d4492836f0b0619e44388919093210b421c843d083610641da8af70d3e29fc4974af7806e160c3868e1707220a2444688fb10662afe065848094ff1b24336894115ee214c53f88bf05062afa57bc66d12820a1c55fc67910e129fe20282230b3629d65ba84388d131dc417e84f10f6a0c4c084834f06a60a640404683972a2be426a4037806e1a2434149db8c3e18846ac49d98cb2194c0fb81db0b4e08924e7cbb111761b9c4a049cb9512114c22088ea93930fec1b1468782ce367a341cb3b0d0622347008c810d0d1a760b582468d0f1a1c34e8886938f1bd4445469d8e0621d22cac5950abd1a1e34480370d06223470086230daa1a2401b8b3b0d06223470086230d0e21d428d851918361f72343c689006e0662342c51b0a3220120ccc70510fd00de34380370d0a066434e49c182720b3c5ad81df03a91a7634e862311ea1f8638088ec8d3b1b5c18f8e1e83331a1401b868906cd02560cc8267012a11dc5d9436786ce146428d869d0dae0cbc52f469d86ce146431c86d319390d9e4f98a1b0db21b54328832f0662188c642800906cd1a1634e8685006e286c45a87e10e0624a23f0c6d9065e1b644d18331137d1c7e37b892c8d3b00dc342868711e2146428d89bf065e243c34c870112511a6e065829904c91a6631586d68ca30cbc198800c867b0a7419e4559863e375a299c217035912b637b890e876f18dc6f043798322271a1b3c8110e06005219ec331018e099212dc6231825083604d888f181a22f20c2c3a9006502560b482671b56388c04a802e82d30cc468741419956158a06dc3ab063a0c6c71d40958752159201bc683006e24f43808918806f1a0c71b8683028223a401b80930d36198453a8683006e024c34e89d910e2198c04a8853030a332c36440958d0605044748685125e1a1c47d8191012a036c0b482971c8d05063418140830b198c2fc8c248223064414b859b022105a613180cf0ee9052e3bc86c8806f1a0c01b81418cee38da088cd4f009d00de3418685125e00dc42981910d0e23ec474809501b61dd406780911b56276c09b8297117e1c0c49e859b15ce283c00440db8d0623a4342892f0d0e23ec06d89250b2a05a453b89f507562ed433a800b17820c7402740db8d061a14497868711f606444e388d50d362764438866106de044406580da82231a0c342892f0d362764438866113b60a7406dc533106502563418685125e064434388fb00260ea44e385650ac623542ca859b124a) (ReplayFast.packedGroup 6 0xc64752822b09ae046c16282c100ba07bc33981709cd7168c2d68384856f151c07d82b71d6e13ac64e495b86be1744738895b058a135c09f8e6a9d6f03ec204838b078a0adc762835d066a13641b28e9b06323b1c4a38eb69da70c646e24ea58656145400642b7856e117407d4d43910209c443242b79d8a0d7c19a80fb1dae1dc415b864f8392174215bced7066a03ec3b882f309e210241c585b10b320f1c1e28e811d8a0d741af801307060adc18a8c77001a19e4214817109ae0b1432742b79daa095c76983370026004419381490cf202bc75282b71a85193e0f782570c9e10ac0064ed7866a3b141af835d1d02392476ac32b065a003428a862908553b1607d845d1d890e0e09f83829da73b4c19b813b027e11fa769c32708f2143c741c00b1d053b462888ec7132e1b52767cecd122e24fc38288bc9d9b3b2c45d86ff12293b2e37b8ec98df222c2763c51108f13b1607d8ec38a8e008a760c13b1ab10cd62a383349a5300441f68d288de33b0476189130de222c2761c6ef0de622e2760c919127a1c1c45f4ebf90a621c462e88329cff239c21f88f89c83390473f4ebd91ca23dc46884871cd93aee47d8a8911d12e6e03a8b9a9d6f3ad475b8eb9922a24e438388ba9d6f2a2470f4eb591c6236c38388aa9b8b3ad46e289390dfa22ea75ac8bd127e1c0c49d4e6b8852003219ac33501f639ac2638eb1027e11740118013175e0032735c0fb08ba39aa759c2d905aa216219ac0fb08ba0cd212bc20904ad3a5674889170de622f2748c6e70dca22c25cdc077067125c669a800d001600245cd46d3922e123c47c438380ea04dc57c84d6866b03ec1b28a43139e3a040118011070625c426b866d0ace1b4c09f87711d22003419a842918ee3a6a748c20903f6196474d46d3827e136436985110a2a003432888090642159469186790c9a19b44a389550d3e39b64728a8911ed25c607d84090716008c74089cf14860d944b88e949cd7290c01180111a530e0c26b497180220e0c2b384d7027e1b4c28a8809001a15940fd832115fa196473c8d810a7a248a1c1c11b026e043207dc5471d2219dc7358e91030225c46948eb31d5e03ec1c18e6d06ea1dd43c08e490b5a3312736cc631cd939ae748818112e234a475980fb06321b4c28a881112b619dc64686ff1a69392e725893c9a533a440c0897101f60e0c698899b1c0e133c3a481c918c619dc69485cd0eea01bc0388e6b1a6934a61c180fb12e2266c698806f00e2060433b8d351c0e07242b38d3100de0604038803100662b744df852906ca173430e8d2900293a464b880fb148639b62e882c509a939ae74885ad0b3a190a4b8c54701f60e0c7368677070603ec7368e6b1d660e0c07d8e6d030225c400680091a6a19c462286f719193ace73880fa9cdb290c7368eb11d662ebc2674eb394863a32758c2090b9503ee2a380fa9ca71a4c72946ab93361aac2674eaf801210846934ead890211e425b84129d57318447b4e7d806e39f44a04ea98c82297a753c4930912230206ec0dd128624fc374893a9d4b03c412c80f89d47250c345892c866701dc1994ca182fe3282355caf906be01c207dc0fb0cee1aaa6bbcd7710ad3a86446827110e11aae3558e6b01f53a3e30886d09d07143c0068e5d801225d271dc3bb06ba0eb206ac08f01a938d649a861112591aae07d838306ca159c34181370d5614543698ccb1d0607ec72e4d819b0222e437f891299970f0c20184388d57133c6658af881f7290c07d86ab1c6926364ba898c9c6b38ec1c18e8f1c6a3a1a74fc00900293a7624c88ec9c6b0e0c71d8e9d1d1e290c73683650ace16b42d78597070e0034267850f1c690cfe372833f11b53a767478e488e671ccc3c44e918dc23112399c7690e921ccc00a4e8f948639b41b2856712de3a0e00680091a6a2e6e3b487490bb62e6a729c17f12f938ee07d8a4304120c5419581fb09aa0b043648e3a92ab2554444826b117525564a789549c773a041b285670cb238ea07dca431cda3a0407d8e831d1e0cd472987cd099e10a4748866d1d373a5c0a3c14712723a6637589129d2f24f448c870112813a4632c83410d913a3e5218e6d1d1d3a0e5218e6d1d22394c7418e959c923a4e2d68e869d23290c747c96f1d1b13543e6c00d00121f341c4433f8dca231c48787a511d903ee74089cf14860e0c0398209040a07ec26a8e83078e03ec74686590cda15942db86790d92376419f81ac9d1b01cc52184d5010603ea744ce890d6a1ac444f4e89914e1ae449b4d79806e35e44a04e85806e24ac345894081071b2433c83010232020c1c440fb9486135474480fb1d0d39ee49189351276214467a886e81bb037474289409c77378471d8e7a9af31a3447b40fb975601cc7418307065e0c8464e859d0b6603ec15ec93b117a1c1c48b40fb81f60f2c6bc8b0d05792eae5d588a50d7224d2745c43f16513a260fd82091d021962743ce3f128624ec377891690cf198c34588df1092246c4338a4710513a1637189389d070e1c1c580110f993a061e184030715273e1dd835d070d0e0e1c18671139d39fe4a18e7b92761bc445e4e6f97420e5a687ce6f111a1a4c49749cf9cf60e0c33b8d0f0302002c1958315139d39ee6878181001608044048e7b0a92055206ec6e101b939e65c78e79124539f601b868f1111)) (q (ReplayFast.packedGroup 6 0x244c47a88e3110e32b441643bb8f021e343ce86fb0d06005219ac0d50cda133474342c39c9e1b944888dd114da243a06ec0fb00460cd416180dd0dae1e343c0861d19610b0e07d8023066a03541dd85570586349c77943878a8e3bec784867103d20e1c2d981748d07159c2d185ad0b2e1d243b18f050e95155e01180f10a8e03543388a42899b03541ddc5a30b5a3be206ac02301aa0eec6cf8c9d0cea13321ddc0fb004603541dd8547099b03c41fe8a430cee37dc76743bb96aa1b241dd899b0f121e043708b770ee90eee5aa82c31a4e3bfa19ac2ef099a3c1a161c4cd059103c626a82c30ba1037628b810b0ece3aba06ac0231d26151c07880dd066a302c62a80d50d920bcc1758677070e3a042d881751d6e01dc2148e4281ab0354724433581aa133c1fe8c251c91037606a802301ba1bc436440d581e2008c57c810901aa0cd428a8b1d00150cd607d899081ab008c57c8103021203c42a385571d2603ec2b385b70b6a0f141dd8ec71cca264428a800b03960b1c64e82f3128a01741bd80d50c9a255473a8eb881e3008c3558c0b1a4e1e2407887751c921bb436482eb0f2903c6011854701f61aac6058d271d261354081807100de00b40178c5509fa0d942b385110f3a0cd436486771ba60bac1c38799015e1e4465f8149078a03c22abc02301f6155c5018ce10a8e1ccc34181d10016318e08482ce8e6716642cd8c628d07155c341854700461ccc71d8ea51a4d38ee3c480150dd21dd2399c55701ba1a0e07d8d148aaf151c2ab8599070e19dc2ab80fb13ba39222abc02301f6155c341810902161ccc33b80dc939f109421485648e67264428885151c763c4400586390105155e2a380231d2603ec1b28389070e290c4e7805b0b42349c62a84cf02ea155c3998f13085232742b28b5f0de30bac3784f139cee065400545578a2a3c4473b855701053c463c48f0f802a1c043c64f0d838a0552785c92510a62abc4384f098db21b5c28a8bb50c7d06ae0d5820a8b9317244284ef19de2238a078c0f10e9d3c1e0e882ce9d2719fc7494f058d221b5c781c3910c1627ea780cbe111153b0e45985db116d3a4e76186730cf23a4c7244eb7801639dc5da81f90cb13a4e07d80231d2619e46938eff12de3adc00581cb058e0b947674eff8f121e0437b878c9dfb19e464e4e779cee002a77bc61d18193a4e2a38a428047008c3368e92980f301c44c4b9780ee2e5a779c06f00e201b46624e93804619c42a38ef300463a4c1c34abd9db6341455e4ef39dee3bca77dc5910b3a3be633883869def19b40114ef3804619c47794ef5909a1f14435463d913635dc44e863d11411eb642388b30f5a2202779c0fb0046151c1c4838700b2016c2d685b3057a19cc36c86d7172a145c676834f06a60ac40404e9d990e217215ecd8105792f765ee88c31d3a235a1e3c3c711f1301e60388449de324ec27189128047151c0114eab91a239a47554eef8dfe223a56cc92d11f224ec48b8ad911a537067598dc110ad3bb6499884f12562f844444eeb8a6229ea774c8051ab20992047c08f005d3b9e452889909c6224a772ce131281309e61388e893b327642e64ee3843a0d4a682c3eb1a093b8610981ee800b00bc01880049dbf21c414188be95f3134c26a851515f13b764878a07118d3b66489870311611fbe46d88ed10c61fbc4124eb78a2e03ec36c4dc185ba223a5bbc61d0db526f608c8b768f9b1bdc69a43c791da138c46b43c3869e0d4c1568b40845708cc444408394be2ecc3e440239db20f0c011807518aa2be41f28c248047020c76c86770045022e045802e80470f0c5218023099d020e76c83c31d6e08ac07d85670f9a16d42db83c70cee0e24521805909aa3a6c086867709fa1af428a85110582399433c80d51b82020c36b8217040e06b413482ad137a39d64a3869e937b26f447b8e7511c91f363e6822b1d351f3676c83c31d6e145457c84d50cee1f3460f80829db7172c10185d09afb09c41448816998b002469a800b198a29fa011c0230712290c02c805b1af92cbe31a81c30b99041e083806c81ab2cbc0c6825f04ce0a7406a4ed9845632724c8c6df1322133a76bc6e3110d26462118af8845726441e1822b0cee0e245218059099e135462a85cb1be62e7a4c8c9911c9107360e685cc9d8b071c2e84d7d89aa2e7c0078db898c7318c2dd861b0b95264607d89910455339e47c892d14b6234a4adcb0d1af908ae4ad83c31d6e3b141e286770712290c26a80590b3208ac7428afd0b620eec74480fb0ace339c76b89470cf2368443688f711ca2c3453d4ed79ada11f276ac27b0e19339e1e18677148613541c48059173e003c09c8d6d08fa148403b8ce69d8b256c33b83869d6f133c752c67714852cbe0048b2f100a099a746c915105e1274472494f929e255442a4dbf861e22224b8c8a5061e222a4adc22b1c9117260af886e845703ec11583c30cee1b6434c8a430a2e145474643c389d6008a115c22b078603ec1b285671d9e1b6419a83858c560e0e10d8658866b145428b89708583002408642b799ca18ac6558d5904cd08ae07d89dd18c60e141c385bb00b2100c2048dbf12de172408680090c56086432c40fb8a8e03ec22e83351d8a256c1c1835f056e03ec204838b0b5a16cc11582c100ae19b427d42c18ee23a1a115c0130656) (ReplayFast.packedGroup 6 0x1bac74281710b7639243b8821f0cf21d2c0d5890d121e218c3448e1710fd05c637581710ace16c472487710e96243c110868901f505c663581710b76392427787710bde0bd410f81c91d26071c696878c82e316c472484ef0ee217bc17a867903921d2c74981711a5a37843c6430d9c261cca06ec4ef05ea1dc410f830701ba0c341e18a4281bb375c64c82c70986132c06e847885e70bcc6ed4eaf860e0c2c18788bb1d5e2222752c77109de17bc77042f3843e17bc74982f31d493b8663b809f08713ade44c822f10c53ac60e18dce9d5f1de414b8a1286db0634402436b86da19941b54a4586de29124bbc45b08a602744bb4ea5839234b40e38788956f027c0058621039907be1f68363156e261a0e3c165038e07ba74cc3e505dd36564cd8d9500113a4e1f6809f08ba0842740c10309ad39ae08184d29cb719fc1cb886c9c8f042c4cd89df059e144c0e780089c8737940b846178c2e0e542a74e3b9d6204dc3ca4de5862a0c5c3ca4c1b87da306a647cdf71bc9311e0048c468c331ad4647417d82fa18646a043f987f214f2708c02b0052154a6f0c09f08ba0b3409b800a9bb71dc47034daf85d61b226cfc847132a22026b7c0cf1aa70e6c0194d279122127c4494d11818600ba682c481077e11ea674c85b04e221da4b8c85d04e221e2394c88b12e21ca2665c83904f621ca4b9c2e712e50c361868940841718ac10d820a98f309ec34f4c6b8cea3922622c2cf041604240054c259ce204fc3ca464385de07440aa83eb0b9a081c3214c1b87360d8a4cdc10b1336326416484d71bb6049c1ff84fa98170424521cc9914852d161738b5f1e19290e00182c88f2b00246224735893e38422a3c00b001a002470c84930ec513ae7388b4488bb39c41c3438b957212021c3c6210c0909ce0068d591a21027e1f5861f0b9501960328735013d07161f3800c8383016c6b741ab8f2a126c1c340fb908a24445f0887e81bb135c08581c5038200cc1d2821081ab24ac0f989328047035420480dd004611741394023804603ec36c81aa8423003408484d68357037406a8409181613ac2a3838b0b323a6a06ec0dd0cda302a06ec02301f61b6406e85471486035420483890046302c26b84f10ee2004407d81ab021a04b460d85b70e961de477141ab81ba151c52180d508120e240118c0b09ae1dc47408c6b01f60bcc3278109183616dc31d842b001a08440d54c1b81ba151c06a84090046302c1c583c518d613641b285b10cf211e44a3864d184a306c785892e984b24ac4278aaf1241306e37588db151223b2605c0dd0a8e008c4f04bb798f201725cfc84111e223cc43d817f16412be601b892b0d26222256cc83f02fe21e24bdc033005e11fa2f4c22112f6077c1e141719bee07245aa8171044237dc0f742738b2216741c5402381aa102401182730bd203ec56c8b9f071616cc57c4b9f8cde008a57cc66d09f60af402b8121024e302a56cc0d50812008c13985e90f3b19b474345e98b4616b41c542c39bee0b2a139c67100450856448883d119621dc13988a88047085406a82c309e21dc4011840901f619d42f48e9b0d57145428b8df9001917a62db85e9122a24e438388bb043a1a0a2f4c5e91d2e145428b800d04220ddc341c77906a633a41a745e98dd23a621bbced90e0a0d7638088b8842b035416184f10ee20374011835d081203ec1bb85e90c8208543a586750d060f141c546838ef20d4c1a78bb701ce11f22f4c37701aa0b0c3b8840901f61d2c3bc822106a60cd42f4437781aa0b0c3b880230a2a145c665800d0c5636ba161c0231c92145c34140dd88ba0352011c0d501f6008c2048c1b099232646ed40d581aa0d7c355866d01ba133a118c94510dd037616180d506be0374355801101f60ddc3ce8af90a2e2e7c1188057022a151c56c85b3057a302e1a98ced0dad2b6657c8b9f00b219c41c5479d85863a1a378cafd0de119062878513001916e6214864086ef0b0c06a835f01ba1aac07d83650ace135462a81031d0e0af428a8511001a0ddc3ce8df91cf22bf433885b90b662f7456c853d1323354c486494591ce21444918a47106116e61bb801302e216e41b985568f3b0b9415385488de314f472d4549858e07dc1a743778a920ddc2abcdf70aae0172161c0d506be0b0c35585ad0b4600443ce838b00b22e7c26a42c38d5619b406a835f18aa1bc4161833f9d2a250c48c86ff117d0b0e35585a301aa0d7c06e8c550de20d942b38de10d5616bc2d180d50b5a1e743398e8106be315406e859701f60d942b3833f0a1e003410d86a30cb232ac12f82c2867f13f419f8e4e8f3b19c435546f18a2a2c7400646ab81aa0d7c26780d506be004437886ab09aa315411886c88f2b230425288da8eeb171c41245c390f2170c40f46f181aa0d7c07d84d518aa040c35585470d920bac3a585150dae003431c86f08e971bb44a088bb0de62452376ce470dda1bac45847338f4a23da378c6990b6a0dcc02e82f30d911aae06a835f18aa3924341cc9d0a2a00347678ccb0709155e0e08ee0861b222418688ba8777057c5454387893e231a0d5c1c1035607ba19ac41b0852196206ecc551a0a3b6c00640d581f6035433680dd099e0ff473586d91d0d037601180d50cda3a4c07d80dd1816349c62a83350a2a14441dd800b03962c741c382c6899b))) (q (q (ReplayFast.packedGroup 6 0x276463b838503a504b609681150581170e46f8ad90b850da62f78e708303008c5288889060e1c6433b85671412060426c867910da25544a3892b0a5223dc472843f114608cc40387c30ef639b420a836894e71c9c04f4a5d92ba2222528c331065e395c3ca4a3b86421a62512c8e7091223e24dac3291c12374a399c00b001a1d2238cc5110e661c62395c72b11911d1e00883f08e6717046828e570db218ac760472b9236237454c88ee8c97227444a88911cc2296a180c7631b0e1d220e2c2c1001a29ca0c0ce570daa1b64325862b0d9219e418084cf030207141f847198a22170472b86d90c561a2413946c39cae1b0a363c32f0dad1b1624189471d8e14446b846c38daa1b6431583311a691a26288813b026e135c682838a8d070ab41aa4619865626d403745eb9412145421c45e980b2016c77b420b8642082a2e0c5110da9153e19185170db514ce1968d3f001a00243cc4147818a00ba011c023028e3a5a1e4c3c901f1006e04b801a828f008c0a345258a5226c400d853c87c312a425188da876b07fc0a981a0871f19dc4a3436d821601c219ac271110d0bd648b84a91061075e371891281f7061c29940dd96a6238a011ce850ace008c497894101f613f472480dd0b6223540eb86770cf22d8c4388e450a1e144c53f869f167609a4750883306362f92179c2eb062a0f0c16441d79c9219dc0118e4912823a142b38b630cf23b7c34f40fb98d6008c492892f12823a143a58e490cee19e447488711232126c06e85b1044623541b780fb03ae133c2698ab9167620cc15681f305fe35b424088fb184e3aec1c8852315e107ce3648357028a1df20ebc67910e22354111867711d2246424d84d90ee21b1c3618b3b076a20cc63b82ad14260d5c12b814314fe265c2118a251d7503ee33c887105d607cc3448e171119037601189411c9219dc4748919093619e44388e850ace294442940d58be23a62011ce4901aa03743a587790d8e1b1401180fb0842106c20740fb81f63a144958c6b1c92037406a874b0d8e0bac45180f11266184435a84fd03ae16ec3688307061e222414b8a3b1a560db20ebc0fb18d6392406e80d50e961de436382fb01e21b1401182fd0ace16c421b81751dda103c1f081d7172e14843228d2b069219620ebc5130f2a086c12b865919562ed46d5806e81bb03547248c6b01f6248449585670e9619dc17d82eb05fa0bfc32686c711ca228c00184cf1ada245406e88d115720dbc2408ebd0a4e3aaa06ec22f0d6a23942948d0505e903567248c6b01f624844958e850e9619e432680d509fa075c36480f10baa17fc3be89330d62184406e88a305e6213c75786d085e70e5c49540dd8206135421080dc83af159c277877109e2131c3618221066a075c186879505e63bb42d886830872095a186c13f18210bce3ca831b06a60d3c14c807883af3b6c6128c110f2903766f282c881ab392407d892b18d62484294874b01ba228c35a80d50d9203c426785d512660f5c30885c081ab037407d8e49125631ac49086770e9619e432688e50ace1dc411081d705e616ec468830d01aa0e3423c8481098603a4156835685e724ac451822f0d6a239429485670b623bb417982f59c2a23da179cd051442032c03c835704b20d4a0ebce490ee2075c07d892b18d6248433b874b0d8613c426c86790c9a239435e85bf013e0bcc17a85bb11a20c342408ab9075e135c71d85e885eb245447288070ef6191c2d8884f1a0a23dc4a38b2d06e20e5c53e85eb013a1d1a179c2211442276c7588d5881bb392406e81f38d9239ac3be40dd81f624ac6358e491d0a248433b874b03e624cc30886b1122a239440387c30ace1dc4110868911122f8442785b111a20dbc24c830d01ba035453686d1071a0e3c0c185090a4a11e439583b909861c6406c803883e719e42f780f1013e376c17984ef1c8507be10082c8829717541cb40fb81f619dc72440fb8dd631ac74280fb03e613f4724874b121a243c46d86790a52193407889110c22052c16882eb0d8a3adc44c81ef108a16c411181ab118e0cd459d8825055a0bd4183830f06aa21fc0998be50a410bd630c86d083df057c1438238829703c448886c90baa07bc42285b114ba231a078c5ef013e052c36484d518aa03c476d82ff058107ce07d8c6b0dd63a142b38e490e96243448788db0cf214a432684d3099e052c488861103e6231c55c8a5d0baa1b2417582ff1ada120476e88ec83e7133c0a5891109a6159c2d88845050e07bc36482eb05fe35b46828e7483df175466e414b8bde0f940a541718c020bf436440fb98d61bac742856702e2131c72484ef0ee213c430086790e96243448788630046088419a80fb0b621a0c21c813f04ae071a07dc52911b62114143869f0906251c2518513104a07bc48880fb03e6032c1c6847c83df3b6c0f78c8c838f0034646417198d61bac742856702e20bd42dd8e4909de1dc410f86790e9606ac486890f118e218c3bc852916762094156834f06ae04c40e389110c22281c2a78e1711da0e3455f887e838f13bc3bc8771043e180475281c71a5237cc3c642f58dd63a142b385b11c9213bc3b886010cf21d2c422890f11b6218c01182210ef20a1c34f8483128e128c17a847b104a032c07d42f591b6120c4a384a308f6306c41280c514422adc017417198d6) (ReplayFast.packedGroup 6 0xc062b381b90aa6291463c8d2312b61abc36a860b184a14a4180868914f6249a63cca450372286c15e4c2b95c61bf44544c2591ea32cc4674b9f9a0a12cc5cecd6b08f12d2673c86c095ef134c2678ab91d592b4e4718d57123d183e49d860f12851826206860894a329444184a9991d229ae47d8a4d952620ca522c1b91d0d1eb63d6889a8d13238434488c0947328e436c86d50f620c8c1908633140f002c74f46898ae6235a1c2c6d9070a1b543448d63041209ca4d4c36f11a9265636c86d50c662d4a4a7c84d132a221a4a5cd5511b5251636c86d506420c8c319873380121cca493c8f511862b8c46b47e195c6231a180c6d90daa0c8419186330012002c0068c250ec62c8c3cc41b9860224b40dc8a090f1b24bc372890e8e3f1ad43354301817a19c405e85a30372282418089250a5216b446a85af10a6159c474867314d621c2180c0bd0ce20c0447380bd0b46248c29485ad11a616bc2b386730b9226ca180c0bd0ce20c0238cc95b0cd519460a78030860302f40dc8a090b5e16b432886e5108a231c46d88991b1223b433983011b323adc25b82d90e1b2a9414288248a9f225444988910a9e2262180c30108f5194605e85a30ca1154e33980bc837306e433880bc837306e42a98703921e24bc372892c8aa706e419f81b9017a168c2d785ad0ace154c452893511ce234c48b84990e06393454c88f88e0721444a18f01185219cc437822f1289154e05e85a30372154c378c9250ca31b944864553817a06e42d6855311aa1b9446345538ace06e42d4836f0aa6291437289108aa702f42d181b90ace2e721fccbdd07f224944778e0115310fe61b78e3707f223cc488854f8a061e921fcc5db0de10d7637288e886b31b9c459430188f22ae46d542158dfe22a20dcc0bd0ce202f436a862b0c16395c38c86d90b4616b42b381b9042a0cc46da8651137e38640048691060108562d1860b15fa16bc2d6856706b2085457e8927149a24b21accd230c162e7a10acd23140e08520dcca1b0646348c4df8e190016002400687631b0a1d2205ec023017a060650481811272245438388bb0daa1b643198d70830328241ae81b90daa1b6431a863302c70c8c0058009001a3c3a0acc6db1d9e1b742a78b5300160024006878d0dee1e5205ec0bd0cee05641fc80bd0046058c2d28181017a19dc0118719128e39940ac85670aa60d622ddc8990a0b1c1444743598cf236820b1c0bd0cee056433a85ba82b302f40118567098a05642d885ab070a2bf43628e6502c61dec3e18807114624ac49988e511ee248449c89150d7210fc2eb87071176286c4448abb0a7a0e541c9837112fa2bac0c189a106b211a43a285050e29058e1c285e906ba06e40b189290e02243a1aec7030e0a244a0dcc35d1161058e50d860d02c61f840dc460d910e17ae380887e8bd322842dac7011131058e2da86b902c516d649887011221058e57e84c503721c04488890d0bae058a0dcc91f1c2e19e443541639226244448688db0c1a14f455d8371072a26c44be8aeb1352385c1ac81b902c5056605e81590cea16d21c2c6d51abe1b620acc0bd0046169c0ac818192421b640c086dd0646268c3ca4159804602f438c8e650356154c0ac83851c35154e2f485eb13461b6438283310ca232321c2c023017a1c64732838502b31b740ac89a30db20c8c3ee4385817a159c33c894f0e1905662b386791692193205ec0230ace02f464e87190aa605641c28ad30b4a10444248a250e3e252c2478917108a24442ed83970cfe2792569c385004602f464e855302b219ec2dd4a2591f21bdc476484991161bdc43f471f90921bdc38f48499daa21121c2c023017a32742a981590e3200dc2b38a251092237c47883851105289651286f7128e211476a887e944b24b4512888b0e3f3b5442846c3806e19aa2a9c6c30df217aa0accc9d0b4e2bf40118719017a0564208444b914a112637b889888231c7c48741598b62169c7678e69006e159c57b892311f2222c469839102b210445694159806e0562208c8f90b62234c1c880370ace1b6c5a984110aa623e4225844911a60e44405877f122e39a401b89a1130214142364af78b6200dc2b386f711da231c0ac86d495a72b4c4fc824b0d3d293648d88df149a232a2f5ca1b0bd21b6472b833110210e162448c7884ab32bc2a740bd975624ac499893f0a6232746e4884f017a095449085db1cb509561c2884e82b3182c50340bf84da21b205ecdc9109e008c38c88f71cca24ac298893f1146159c472843f070a248405e86290bd6297205ec5db0a62201c3bd89d90db62224183823302fe095457b89f9136202fc05e815918550e16011871911ee399449585a511a20e4472b85eb07093726011871911ee399449585670b62169c46889211e061b526afcc9f1abd36ae2678dc909ad1cc61178d2c82c71d1439881629ae30c8419187949a5b399453d88f69a53108c1f8433380ea0cca66ec07500220f9c08684d687f319d42db43f787ee0fe2657c07500e618fa64fc4271b952bae2988aea98d704c409d80f6984b00240058caf0e9130461518167048d2d4e19083231a692afe10e834c956f10342674a5191ce23e4549886e93b3294436b45eb8bd21b6419887948bd30cbc36c4385993e2222160c32d133601b20e6c61d0bda17a42f585cd039a)) (q (ReplayFast.packedGroup 6 0x6c4688391122a23946098939085e37b2609c0ad11461d2c4728a09185501f66ac807c819f003c0674095865e02524e0c13f138105f6345817c8aeb15d47294735806e1cd25ecc62d0b8234544f986d50a3620242b28a5f0402174c73884011b652cee34a8a7a839b027c0e647298d161ca2597c10b1b292c8601b8cc085e7085c17947ef89221fba03ec8051825019603e80648a930c542a44a9d801a331204ac6390129270603989c094a71a4c70b46178d1a185a0bec56f02f928e62558b3a92ab0bac6f147e18b3237723b6c0371539186631a8618891b12343b647898d1e2f623b0c0370d3d1d0619d8a388e6308d44aa470b80ee36b21afc35f0ec114960f68cc687b7395c1adcd710db108a635c86b5126628244a040af855a338a00dcb21184a1af40568947017a24ac472891511ee21b445d874b0fc220bc39880af18b2006c2948dec815f21b41348c6512aa213c01e8229015e030c13082630662358440440af8f1234c41f684f10ee2135c6d585f7015e3374597812d16c108a63ea8189065e08a200dc5bf098a19d449c82d3045e239447b892b100e1f0c3bd894d1242006c04b823a80370b4c117843f0476294c0b0815b00360d6c2f1852486b71c743a0870b07260d6c20a83da8e6302b439888e4987724e449588070f86253449085d70a4930960568dc4964302b45908a090e952c860568c250c2716ec45141838c26060c5904c25815a39946128c3b121e23b44888eb718c130ee0568e65187622d442c88b7115a08bc630c6b91dd530ee3828c2b815a1cc6436892b126614c435c8730984b02b4612409f8bda027a612c8e517c7236c38288aa815b19b40564bab88f636942404b9f896611ec6b78478949f23a449e892511f624bc48c8a4f11a9247648e892496532ca44874a7594ea1972056c66f01592d9636a86d91cae18ac1c54b49995606d258fc49105c129965308856948b0acc3534a3984d609d440a47e185a61f820eecedb03ba1742184c309104927b646d86ff1155153e24386910a9d2786357866a8fc308bc6364051850a014231ec8b318da209a184c3090c7909ae135826f103518f61198ca8815b02b424a8a4513da1f8413482a7055e18f44c88ef50df617844878863072e21124a5c8dd10ba1f1441f47e193da29ac4f68991129602f40568a450d4e299425e89e107961abc16c8a39121e1f844894a6593da2994535c8a10df62262532c9ed129602b45228a1b0ce6256c4f083cb0d5e0b6451c887f00d2209251cc6fb09c628e45a44a518dfa22c2522c9ed05790e2e2598273026e04ec1c584d693db02b436a862b14122eac72b86d90ce60f2c24a810d026e0c8c26984d913da1bfc16e890d14ca24424f6c88f116622dc7598a64821b00240068d751a5201641ff810d09a5075e48b81d7123102b60568e8690cf20cc420c4e314c1045e25e803d13c235441ea40ad867e19cc0568269055e0a6c1588117122e243444c886304631f14422411792b62c7a056c2310ce6045c59c80ad122e243446d890f192223b475b8d468a9f14a41b7856d1b0e318429e860b13d902b61188117015a1c0a08bc0bd0d4e12cc26984cf15ee2ae424080d11ada016402b89bd063635641f58423082e181c32940ad817a19cc34b83cb015a3b9c11783c7022e37b447389430a5239cc70a411789c62912056c6a7015a291452883cb0dca29aa056c483097a29142a786e516c902360468117015908c6118833e8a9f23e472687a511a508c61e58673017a08c43318b391a1e30ec14d81270446219c4748841124908c61e58673017a08c413482af05360ac4381854f121a236c42288250e2621fa2a7c95b148a153c372872910a1153e492885310661c4c44642318d4e049c11187030a9e12dc118870d914e2294372889884630f2c339822f04620b645cf890d0e1a21125cfc22f04622c7c3728853050a20ca2a7c3cb09b22e7c44a8893114e153c25e8a9310312e7e1e5822f173e245c48688db123223b442282d91b12231c25e8c5d10492e7e33983cb045e120c5228b9f1286249416c8301097a3afa5cfc6971ce61b946f68d4711f12d9618089249653243448c8845122234ec43f41279652049c27d4b29881a2ca2093c12702420d5a594c4050cb92c7e1188ad315c31b944534ad38dca291c6cc8925154a214a55dc8db150706e44314a4785b23662522c35d11cd26565b280ee929f23242bdc57b108d25167268ce6924f2b4c49441b991da2a4c41240bd817a19b40dc40cf819e33e248ec8711083214c5238832860323546138a8c83730c0449681b9191624a2180c0bd0cde0c023d6c26d050a205a180c0bd0ce20c02344c3071309154e5708824870b0c1c5704301837202f45228301173e0e12180c55318f2256c52281b9017a348c18085b30d1224ec4918851111621bc136817f0f5a265458f47ad99ea24d2344c0bd0b66256c31e86af0d12237444088ef087e2ca448e89450f591a2605e85b30c7a348c4ad85670d12178449385e10a5216cc69186af14f6217c1cb8840924f21741cb883e8d1314a4541894e860329142b383011246234c47c8a8319650c060dc8c791a4629142b38301123e23244778391157624744a282bc860329140dc856706021a246158be28d132a0c612430198f2348c52286d50c160c0444a8d851121) (q (ReplayFast.packedGroup 6 0x8a434b89d906260a6c12f8261191e016402d85f11d3230343d489db0b5e260c00f40018ce619bc114869713b204cc00083190db2095436b84fd0a2a182c65584e70cda173c21f82c5121e218c4868913122e21fc65a8c87118e211459284910ee9173e46f804d10ba237447188e7190e20fa162ce7906321b5c30586d909fa2bf416284950df6264444384cd124e2c94426856f19910b1649486fb125904ce33782290d2e2764336800106321b6416285cf085e1d9c27e89b1001a071c5588d590e4200243d28cad005a1d8c3e882b1097a399a000c66d0cde075c06e84850002138c1e5860f149e392c0998a4c8c1f19b437281d6800319bc06e81d7167208a434b89d9125a21bc491877f1286393440587c71276183c64488d315e62ab465f883100022144099c5b30266045a579c29b154327dc05987fa89cf0a6c27342ed963a395c2178e1881ab07445508bc10c3e002c08482cd01aa0bb2550c621039e2f024d8c5cf001634fc1604253860e094a4b7c1ff035d1d9e2e78d03058226fa390c8051ab22bcc3ee45e599320752299c82d163a395c3e8842f8a2e0e5619686d8845319bc11440bb963a395c2998ab10a2e1b62000c569090a140c21f8af107260e542178aa10bca26c4610817d02f61c844af80bb000108a633682290579173e2e7810b0ecd0b060848f0700e6145c30482c08c330cac19688108c130fb410845cf8c6a073c30c83ed0ba50b1628a8d0307d618cc4b784d70382182416285ce8a670cac299464996b632643248090946b098451a8266974b0fac7408a72845319b4114833e87f315b41fc4b6f80e6042426984d707fe2e140e084fb059a04945978b6f07e2004c0ea4b6f87da07440364229879619b434b89d9163a125472b8b6f09fa145c00489bf156200340058e19005a00841148ba50f4a1d8c2d684bd10192dbe58e86d9065a204437f81c6955b3b5c44540dd81ba23a2357c6af0d6a250a4ecc01b13b221b472a8aad13b2006c4368efd07b70f6c72b8b051ae21a62556c9d900362ab25a3c1b7036607e40d04b3b94ba228a556c86d0cf23b3a4ecc01b07951c7e2ea8654839b0cbc34c414b8c42195200dc14b1256006c38f85290a62248449989d9039a250433a8e50839b248428b8b050cea327431a821b0bda30bc0e649d9829624ac38f8529124219d4767471f8296228c11788e511ee10fc732801b13b22ab438f8940955b08bc73288f70a2a2c146b88a7b0d72325449949d98296239448a88f7114622ec00d874b0dfe24fc4ec870712712766582822f0c5627644448b3b0d7224cc1b4c3690d312a6e1578b468de316bc522414b8036052c33686f1121e24b43868a9b0dca24ba54dc92d121e145428b89bf14762ab2386ca9b12591bc638685290cda19bc3784983855e088c5be8521027e264a378c6f112451c3629485150a2e1c344c1866d0a622dbc19086d70c6a2dce49a89310df624425b7c009001a071c0058b69996234d24c1c5170a2a28ec325470d8cda14a433789230e1a24324bec65b12cf259c32a470d8a521bfc459464b80120034005866f0e910f1e71c88f8845320443e8875f1a69052e0a588df11e2227421f822f045224bc59c871e8453197c47888df113a08a4336892c8297006c0a5864b078e1c3447d88ed0dde23d2386c3c712fa19b4386497d93060f1c59c866d12f9260e1e3864b16e50f1e32f864b078e228433688990df622921e3c64b0a2a145c5b4898305622dbc70c83210dae07f431a834f05a219b447986b911ea23e41e385d90d812dbe114849496a70c8464a49838a2e145427e866d0922260c4768a5991f21bec47a4983887e2dbc69a8b530dae32ac31a893514b2222c60a829b13052dbe21f822f05b230540598b6f104a071c2e38c5d10fe2b544224b6f89c62a4c37d882c93c3236c5b788e28c97192c59c86911cae145c51d8e188c9719b427e89e1112a398444988991dce1214530881918c2192a4f0c66d045e31644f08c3b12fb08bc114897c98c30ac425e873893c3316433685150a2e28ec70c8d35087e278262cc66d11ce16a428a851714762ac24bec97d128530ee47d88ed18731b9447c4c2b904a32fc43f4c1385360c7c7744ab1801200346094133897a00f42d98bc30a4204f40998ab08ec70024006800b0ec5309635c8b3a9827002c3cc4bcf8cda22920a5c14b171b19b419f497d8d6a385210ac2d318d9052e00d84951b021af410a889511263b9c19f889909fa298c40c85150a2e36dc31586d703f6052c291c66f1135052e3d288910b5a2c9432a814b1071105635e833e842b08d411784fd13da344c3d28523082a08542d684bd164a1a9c13482a10cde1abc59d8b8c842b08544634523846a3acc1178c6d190a2a4a20ac8250dfe206a114c6af045e29ea0b6c6ff11b5056610e816d015d027e1be805c803702b4495801b0a52248404f86751939027e29489210cea14a449085311266027c724861d02b1006e0568947122a23dc472843f114624ac73288070ef6006c11486470dde327474b8a1b0cea0604444894d126626c420a8ca712fa30ec1c989a11872148c2344229845e23dc1148938940310dc50049b1813a139422a45e5979e10bc3888c05013a1152217c5e502c226c2114c22907b638544a0401b815a245445d86ff015a24ac47b88a3046a) (ReplayFast.packedGroup 6 0x1d44bf832d058232ba095c07516dd02c62118228800700045c68003015a143c289866d079619bc0ae84b30f3a16b40588d170e0604ac4298943124a29fc1cb821b0baa052c5d0412b8e0604ac3728b29108a24340e38621072e086c38f415d8cde19cc1e5866d0002000c05685130a1e2e343ce80b1022e1c0c586815d114e24644298943111a09b4569415d961a04ac372889910fe21144868a47162104ae586888b10a209b43944117855e345c11185af096e25f40208b4881630a6c04c800500cb201471e403f813608fa002c21b06360192001cb8d00021a5c00281170cda000c0ae84b3030e143c28986730cde04ac63085ad007e02c41f9800b03960c5410d82c71bee0b9c17484068163144c28780110216002440681ef08ee02c2095cb29025605d20c3c00102ba12cc3368003000a2e341768c611d0d05d649689431bda214449a8d3b11150576001866d022e00141e586730cde2ca422e86e5125e214c737892482671dbc3d987f90b89034e019802f0901000e3368005171a000400184b302663184069850f0a2611cc0c3819312e9034e23d8d5b02ba104c0fa8a43001e0c5c06941338002000c259866d022e2e34099850f0a26061c339866f153a0c540e78605191e32ac02d83e502ea174473b840b18362632099c4b308f211ec1cf839b03ea07445d886730cde2a7418a81330c0a25cc174c175176907d64bd808b1c8e0c5459740038cda045c0028b8d000219bc3ce80030a1e144c23981870ce603540c9c00b062a0e1a06ac98d096e03520c3c5130a1e391c18a800881ab1e643a187490f221d3c38987588007000457b81c103ea061c00981d101aa2e940ba83af02aa3ab40cf800303dd061e000818707ca17c41148e930065061e000819315ed045e3398001171a19b415780050cde045c287851305d210ac25985b30e7218ec54e8315042e0f7421981cb030e3112219c3f302163264167817312dd0f7601e80af036a1d4c0a783dc88570abc7438d17044616bc25b8041036a06dc404880503fe061c1eecdd9058d0ba60008b8d055e2d2c00081170a26143c5c6866d055e3a1c68b82230b5e11cc25b8041036a06dc4048e470ca1045e0008b8d0cda0abc002811707ba2bda08bc66f00022e3433682af000a12cc2d98d5b0e7211ec08b841314860c5c18a8a9c8163024417480b087cf09bc55543dd9d0e088c2d7812684e701d4039810900da08440ea83ff058507d6723810b062e0c544ef8272832713ec08184d717560fb401740058ce62e341898001053627dc068825f17ca00142878ee903f207fc1678b4106a900165c68313000a19b4337829b04be05dc00089f701a22f945218b4103ea2bf40c9846b0b523a1c1aa8351043637dc40283dd08661e341f386630d1624721f3c3e708ea10ac3058551144e253a1f3c6a708f2159c4ac419389662e7c6ad8193001507d6647805b07ca381c20682ef0f5100160008b8d053627dc06883131716097c0fa81a50faa201400283e7074a135c26781030cda13ec2028409081a10ac3d8863b044616bc32e409981960a8404c44a7831a06d204cc09917c907be0f782cc88e70fb432086210eed11ae473883110de248c428805111a51176473892311a60dbc72743f98bb621a21f9c97501a62d3a114cead09ad07d614f81a503ea0a7c0d2822885db11e423d815d073e0bb2188c3111182127440e43118932129c40f430587a60f44201843a8603243448988c716162442176c413058b135c6bd84d284ab0a7c5a542298a1e144c2398805150107d628785131d05069619289ae82bb11e423d83610826135a099c64309d607a40ba412b8dca392a05dc2c7017307b418240999012098a00fc02f0062098a000c69713b20004476801f05da19b452c406586aa0d3c08f8080803f000447688fb0cda30e2000c67304520004323869713b2007c18c80bb1476395c36c842f137e13f439081c70f4a32b43b18c610a65007e3368703003e08a4000866d0cde1a5c4ec80650132013446e88e1107e23a456c856f14d9026659c843f0266218c3b587f5121a24644888917165221fc3088d17045a32d424188c718c226943f7882507e609bc05c85c700d2261404c81f508d60b7c09541338266138c12a86e510e22e8459188d518c22932032c01f04520004337869713b20c4c14d825f02ee0574032804d11ba23844748a2914d9019634b89d90452000400f815d0cda19bc032890d122e0fe4463415d86260a6c130825f18c22a3c52182cf19322e5c56240658d2e27641148313053609840598001003e19bc1e5806502ba30845d08b2311aa3184686883282bb1b94492406584521a5c4ec831305360984059866d0ff5007e59c866f04520004336869713b2007c38183cb034a057434b89d90452000433786470cda2ce400f8703034a0f2c19d82c50f5e243448c891710fe21146e88529045a0192162c43f04520004337866d003e0f2c242813309c6095437282c4834b19b411185af055e260c0938ba51c0e134c02d80570be60b9c084845d0cba0d5c402843919aa02020aec8dd107e21e4136822d02ba31842e1415d90f214a465088c080cb057c2b7826d02fa05740d2824d0c2e0c4403242c586022984630883284ab121444089250a0632b44138c610e5504ce242843f1c9a38e46308944803f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c68387a68be323dc45d888910da2bbc417445d80fe24e42f8891e80ff01fc63a884e886710cc49c891f0b06233a219c45d08662342324c8d106de2482321c8db12d2243231dc0110c751906449849b113111762be845c8c770e6c6e646358d722f5a2cac59103250c0e0e280010c6a145c28a8511040a080405c8add0ba616746c541ed8cf221b208fc34f06aa37dc17b81ed023e0c0a2c5c32105d60b1c10186d6897f243c2bb88c688cf11d44658583123505264a38e6108ce225208ec5c7105d04560218511038a12fc28b85151a3e052408a811d00b2048471084d50e8e162a2bdc695110d13a611984e889db28342b044e98d2a19aa239cc8114b90e2e1c68bde85d3168417441c58716071430e84e908e61b52274c5950389139e5a98ece88e7145c28a86770ce20f1a0e2c671071619dc76784e709da13a423986dd0af61b5431481c48c63243437b89228c2f0e9c1ed44e7871619dc3388ecf0c2e11cc27346178af60e2c33b86711d9e145428b83db163a0e9a307c07906a5071625881c4876f06441db42c5858a135a25cc4b91905182631185990ac118163eb8a6f0fa517c62c2884c8bcf248c4fd892c8bcb1cc44a8886c86c335f467f8814858b107c1b082c48b9f0ab45c045c5926a14ac49145c384da22222e0c8ed196a24322cacb530ce2162633b8ece8aff09a43b044e78dba139a2bdc6770ce214ce65b8ece821b1b5431484b1021913ee10f816b036d139e23984d30db204dc36a8629021911d62b58577119111ce33b85170a2a19c41e3838b0cee19c451d8ece8397002c0e58d3f058d11c61bb8eb888bb162446444338afe2482215c93b0afa248a1f9c6390da90fb660f8ece87bb145428b8a5e878f2c141d3c7cd038d0e2e33b8c42870f050c56f436d926624842ed893e868b160c2c2883c85db063c2ca42e9831e1582173c32f1bf10b0664d8304849f145428b800c845314544f84211863e0a6c13040d58b2e03520fec5170961076e1a0818709ad065631885e682bb064414f81179a9e2cf205dc003085e000c00080bb0b2e2c7472b80d58c46377a05dc0bb0006000418c866d196e37e43558515038e002c0048b688177000c00080bb0a22145406a859d032a057408b8008832b004c00583ad0c722eca0aec0030176000406a859d0b22145408b800d100a2ac43998763002a00cc56e8b0b0ed1035600180bb0a2a00040ae80d500120cac1a2415d801634fc31c819481ab000c05d85150002035408bc6391635035600682e68177000c00080d5017627c400540bb822e000400180d5017600340e38cd11021045e000800301aa27c400440d5865636a205dc00113e2000a056c4050875000e00180d500021e742cb80bb0a26260c09f810900e6363c056861b1e0e093a056c00101761e7406a80730006144c084813f0b2e260c6c78117068219b427e815d059e054c2b183ad18c202b40ed822911cd076e2d486e5185623b20aec0730421045e2cb80130336157c30d821081ab0004001879d0b2e0d0406a8a3d0015035605d80010f3a165c00183410326148423886a7053619bc1d18117075202e433982e9068a0352095c1db03a902ee001800102ba165c33683410176004c51e800b021204fc5ad8f070ce62e141608a7081770004001815d0b2e0d0433686730176186c604812b181a040c17680b903fa377a05dc0010006057405d8073021204fc10840bb8b2e19cc1a0866d017202ec1738009068b05d450240bb8b2e0d0405c800d0c4e05d40fc866f017619521a0c4250852157219bc93d124a15fc46a42ed827e0bb417383ed18aa2e1416442ed827a04fc32442e98a4238740c942118bca0b3a0fec631039e174c50283ed006507e60fe81f90abd05d60ff82030abd04ae0e485f30b99000e000879d0b2e000c108800f002628f409580750c4a283c0ba8a190aba062c0cb81531c4a010c19b80d70ce6196c1a3834506821a9c166899509810b2e2ad865684e709cc47342c180b22e0a139c917090a23e2108c0010f3a165c0958625030e157426b83a706d904ae3ce866d000600042cb80b9062e19cc5b740b9832620244cb855e800700043ce85970172283c00140b98f3a19b44cd80010b2e084403a80770c4a05d40c38a190aba0e9c20c80710316054c5af82cf020602e46fb8ab70ca502e62cb812b166619cc05c42118002165c001c211058219b44cd80010b2e000c17382cb038209cc0c9800d073a086c313897c842300042cb8211058328f4605800a842319b44cd80010b2e000c17382cb05820d8410884d70c4e040c2af84fb03f21034202865685cf00c401985628597133c269810903260d8401940039336000c30d87270f92040c4ea42c18cda070400085970ac615743138cab03aa04243398b85059508a672683c683eb003400580d283df219411688808007266c0018ce1001a079600580330283050404141958abe06540a98c631bbd064e2b18cab0ab9061e211841f0ab905d62af84270ac505763368e408177329405d414b945223242bd891a825708940ed81e5058d02c60f58172815b23a447d888d197e20ca034c22d00d1000e001810913363c1c036400380e601d430440018002000c28880ad196e19b433980b102562d9476886d8816314443368d730296170436c832b0652265c058838a8297) (ReplayFast.packedGroup 6 0x12f41ed83c7015e0304120831d070d0306156803d0d7206d2055c08b097a0ab401e80ab014200241bb821707b606d46558c9d086e195c20583ce8157022c25e83db007a0ab407d808b097a3274018c2ad007a13ec02e82ad007a088c21b8cd5079e0dcc018408b805e0ab401e80f501a6173c05081430cf2059c0d080fb04ba022c060808b034200bc2e78143007a0ab407a80ab0b4219f40c7800d101903060608d1d07a20c1420184fb00b9022e33c80c1005e173c01e82ad01ea02840d0814301f600cc1ce800d15aa022a12ec47f073625ea122c16b043a02ba0d0c235079619e4017803d055a03d405083db193a0ab401e8223086a06d405783d3029e0e6401841678cf200f40b380c11785059e01785cf028600f415680f50142063407d8d53005e173c0a181a081f7059c07d800a834311f40c6c51d00fa148206bc4731145034e15680a7018b05145bd40c18b660f6a011c07d004500be01785b30b623bf2042c441087e23aa017c0c105f600f401780750192050c33e8085018a004c53340c585f60ab4017814316f60304063803d011709145a3402f81820bec156803d01162dec1d88673018a35641cf8bc30732109c017800f018619e40d081b5068e1b6c72440c585f60ec406082ad007a085c05781b502ce063418480c5073611dc069408b81820bec156803d0156028405380e1083a022c12e83d107320e6c6ac80d7042e129a20ec01302ce19f4508800b005e0e7c406425d81160dcc17b805d043a0972060c2fb055a00f42d0818f018235641d083b107a6028420e89f513de035a060c5a1055a00f434382fb018204ec0a1806d16f60e7405383d307a2100c17b8abf00b9063e0c7821703690f761d08431079d0f1e1118c9c85f712f407482fb0e5a3bf217dc3c7055a03a425e82fb07b632741118a1d19aa275c191880887b716c464e43c7897a395212ec3c7036a0d3412e81a0878f01dc0398217036a20241a643b1855a00f45bd83d307a20514201837785ee1a7402e4309834201dc0398308805f00bc06b8167031206ca1b4c40b0cba3272184c3b10022035a181c38d13f10b9e11a83ca858b110448542758d4e0aac43888e9053e223411682b310660abc45f866d0ebe250a127c671000108a611686c283fb23a44d4892483eb192447241cb84ea20ba0e2c5f316ce19520c0c00d140d058e19486d8822b0034004800b0ed1035631586d4817b0c841a7407d838a01f405e80011a2a18b436a830307b902f605e807d01aa32741bb8a0881ab01f40c085150a2e2c143b3824f0bde03c430e84c70b9502f603e84e700fa2d4c1b4847080fb071403e85110daa1b6410482c503ea327c72b80bb063211c203ec1c500fa02f40008229022a035428b81fd13a20af206ac009001a002c0e380d516d1045660f8df90c720af46cb86d4817b01f464e8ecf017a04540e68e570c2d02f603e825b02c63b3c0e286c5193a0c241bb83c7017a2764424841105ce0f6c0e586f70a66153c52b88d304d209ec13e88510e0620c21edc8490822236c48b891107b614ce33e8630885f15e43b043db8ad6153c52b8a8b118e09a413d827d02ae2114412822319c50b9e20888490896096c7678c9d05ce0f6a1f6c1430d050f6e46d891710c60b6413887610af212fc4db8069108a055c4128223015d0f1e29983778a2a145c1e3430980fa3b3c51d8c9c85cf072c37b843f17b624d215bc5670ec1096e51288f68397239437b88e682c73b3c64e83ed045227441ed8517074d01f60e2807d022a058c000822905ce0354004800d0016071c00a8707182620420b1c07d022a058c50d831f0a2a0adc03e81631436145418f86d7061218fc2c581c513b219d44a6811519561b142bf825e82c704542388e57039a1d9a08ac517161d01f6336807c821b15ec47a407d8396045403e81630dba04320b1c1150cea01f40b181cb038a096c4ec41638452274460f86d902c635c203ec1c5022a19d436281cb0a2a145c18489d906ee19e43268a3b00fa1ccc52b89be86ef072c0e281150612276433a825b8d8a19e4306825b0e02247c4358a531251096e431827104b5093e28b8515049e38b2184c5170a2a307c12787950012002c0e38701002a188c52f4115838a1b140e584710cf204544e889d912a219d415ac25b0e0a22d452b88b2822b19e40e286c5039604544ec86750b76254470f895b15fa096c38288ab116e309443a425b921e295c486411588e2145428b87670c56256c64081c51bf208146d18115115622b445b888f1166052621f8634822b11c428a85170ece18ac6fc8205060e13f464081c50aca1f8412d838d056a052408a85f10e0a0c220e5c1c5017619d43628377085e32dc17585150a2e162c0e5824f0e661e543908009137e19e45298758885f071405d84710ede10bc72b86190db11dbe0e280bb08e2145428b8b1d0ecf1e5471781c686ef071405d8229085e0ddc60f8cb70632093c3ca80090016071c4ee8e2686ef0ddc36b8619865618643ca8705038d0dde31c862306ee1e523a7c94b11250c26476887f061222c20b4cbc502d11d1e2c7855c87c30f8440f849b10491d0e0648cea8e73301c48742c5827604dc16289cc83eb00240fa47298d7a37b238fc15303351c0e1118cd50d7302bc0a781a08d5721ec138885e89c3138438e46638056)) (q (ReplayFast.packedGroup 6 0x1e54205800b001a002436586e10f0219e43ec8287010605041c387488107007c3ca86e903020e9c4df800b001a0024019861b010505061d389bf0016003400480330282163c75442e38b0a0eea0ecc23d0472044c0ec82e2874f0454623801f0f2a15e4205800d001600241d387810cf21f6421ec2870ec10e9e1d38a7f003e1b843ca441d822a311c00f87951ab20034005880500120a2c20e8810874f0454623801f0f2a15e42058d59001a002c4028009074e20443b0841d84d209ec1328790874f0454623801f0f2a102c145876083cb160c3b04115803e1d9c003c1c7003e1e5400386eb14fd00b61f285f509de03c455e4007838e007c3ca800b001a0024016880500fa1fcc00385670042060411181b505460ab43ec87d118021e6433b83a6800f356440280070fba007c3ca840b0ec209c43ec8679074d008600f8795001600340048033100a159c2b88563137d007e006800b0012007c00a8021083a29fa010c6730fb219bc006800b0012008404b8e1900fa1fcc2238115137e1a443a485290cd601f43f981150d5a125208ac43d14fe07942cf8115188d10f6005800d0012007c00a841d8dc61cda08ac3cb001a002c00480330b2a1d2400f8015100a2b7408a4097883a071c25b87d10016003400480970f32007c00a86ef0df629fc3c0807d0cf210f43f94265863e099221ecc010fb1007e006800b0012007c04b847e803f19c400f87dd1c32002c0068009094e1d8c0e38799087a12f425787d0887b002c0068009006600b425387630b5a10f223fc4a70ec616b4005800d001200cc016847e895f1d7453f807d084e1fca253c671094d12ae27f85c6894f002c00680090f32129c2cb80010fe619bc3a48737088212aa253c00b001a00243cc866f0e920dbc20584af0fe6110433684a71a6912be005800d001200cc4028563000112ae1b7840b094f137c229447f896610f2213c4ff195908562d789d280cb165c604401f801a002c00480650536007a032c67100c9025e257897480cb002c00680090f320854032829f1ab220144dd87d9084e1f4404d8811050200cc23f8e19012e000425384b30a3e11e2253c00b001a00243cc8c471ab220144dd87d90ec6199c3254097988e1f643e8800b001a00243cc809b0066201404b89b90e92199c3b1447f8016003400484270fa2356440289bb0fb200cc23f8597028111fe005800d00121e6423f809b081629f223fc0010fe6002c00680090f32136c0e342159ab220144dd87d91022109c3e8800d001600244da8021042a1cea213c00d00160024150801e8817102c3388426822b33d408a4427801600240068799084e386424281c688a3114411e443d8cde2032213c483083b00340058e5c88171e54005800d001200cc6ac840b0ec6151c24f84ab0f32285c3e8440b8f2a002c0068009006635640e38a310936270c3cc41e5801a00240f2440380ae07246e743098612245a1fbc2730da62fda1f8c21718be24220fcc16103f2189c4b343d188ee04f40c943c789660e8c2ce83bf88f20d040c9813d08f90ef626d8b128763370c2b14399983a30cc0648e32870f16143b0437d80fa21f445789051206187467243778fe201f4407436b8a0613fc446807d10f90da602b84f8868f250c2808908866f08cc5ae4309917a1bcc4a142fb91b6190c09d845285970dbc685427591da10fc46d425d984e01f404241fd86de272a042c1fd010a235a122cbbd111509065d08942846f23fc48485db1205085e469836f124507f60428b4282c307e451740978e8e18942ca403f82ea1c7a01cc9250766203c3e5878311d207f401f89410b06127c3b0816108ae00e411b809d012e15045518ccd0bc634f20b0c8e9101e1f2c3c186651366056c0b0823717fe116c48c84e507ee1c7201cc49f0b061d841438289042e0cec3e5878308ae114c11b80970a822a8c38786bf0e2e1d4401c87090a4e0ee201fc3b303fa23a44928241048a246401f815f02b6058442985af04ba23a440787cb0f06309c5ff8275096e20cc04d8aa909ca138201fc92511d20ecc0fe824112320b2c4d985671456214c12e8669184e110448580bb04ea229c25b8833007e0b645e942cb8cca097622984e317a5091612083b303fa23a4492880f0f961e0c49e83370cda250c1b585e10a7a1514332852f0a5a05844bc8456848323a424c8918842f08d42c1849f1dbe1d820d0c09b0942115a0c3c0b304a1059e68c88e482bb27f4484891709b6239a09dc311118e1284412412384e203ee2c18b2081db167c0ae40d3898a120c25e84bb119e238c1b784db139502ae0c383f0813f04f40c6408b82b2027a018c03d055a063c111843d015e20140a1803103d20d5a018c03d005e088c156843d015e062c018814300ba0fb41ab813b024603ba018c05900b610dc0b9837d0bfa0b2c1e7402f855a00f401780fb015616840c7868701a601740458223087a02bc0768805028603bc0508031073a1942076c43707ba189420586568117022c25e8efc81a702ac2d08244815719e404584bd005e02ac1df83bd193a088c72489ff16320302055c08b02ce03b407d80d3015601dc25e83db078e0304057824114d1059e07d80d30156022c25e82ad007a0ddc1ed83c708620da41e740fb805e0ab4053814516c1034e017803d055a050c07780730116) (ReplayFast.packedGroup 6 0x109409f851e8893112421ec89910e6229433b86750cda19e4449889b1146215c24d85b50a0a20e42c2843c8d5f01f474445059142229444c866d11461abc4538505000f07346728297063e286c3148261027a001a3b4cce5135638a46a246af914a226433686eb114516d6452866d0b6a228a07ec88f0cda229437f8898812303f404846878912294a093c099024d00b603e802c8c5f1ac434343678cda3aba0c2c07d1c91060e1248366821f18b40c241018d26060a036c10100d903f607e806c820b041403640a3814601b2050c0a100d9042e085806c810f021c03640118022043a007c00f021d0cc61988808872b242448b84ff11f10c46061882c82770c4409d88da803f102c1ca801e8a672d4c20e8d630a36007a20ecb530daa1b643198323003d06561f58532830f06540c3436b8d5e2e4c4524187804218bc50c418583c21072061c66d0185034e0c380f48187034c3388001120a238c49d84df01860dac489412781960a84067c043019e19cc73340c381a606140698929024e221c1e5822d018619bc3368671123e24ec47185290b171ab44d641278b16049c3b3c2b1063e097c36c86d7135610a465545918a522bea2c5cd8118d10616127890480d7057c03540d3830a22e4069893d0de6244a0c2c18511ea0ac4338866f11c6247c33683ab119e0dbc49d88e31a16244a069cc691b0201f448286bd056219c433788e312263bc406986a70b3a162a069c185122601f4482866f01a626421e8c31906a10eae25e859d0d4d0616336893b030a167c4268591123e159c093867317b221ac1dd8930830b19b449d85171b01049e3368e3f1275026615084b717da255c04c810d9716043204cc4b712ae0eac5f6813f013104360c28477166d02e609f80b88187030c1e8893c818700dc49c865f018600dc49c859d01da049c08640c3806e24e42ce884d0cde19c41e58127123e238c47a810d0f72328c2ce82a104c2030c0638e23174d0f4601b89390d161a3449483c711e90dae337858a8567243c618891884d719c40014173816205cc02d8a74826309ac40b8855050221d2096c87f06d621ea001c7670ed200042cf85170005049e1e889ee800719b43b481310002167c159807d0006088c0938983099e134c5738a1f025a008409b81808ed300042cf866d00fa04c43b382af04462b9c3b48983024e134c2678b41143e0d5409b80208ed3000457380ed04460abc68b859f0966283c0938041004225f410a85130ab63ab4269476780fa2e323b1c07d1d0d04c603e879c80f30d5c1a7813100f11d7e1d4855c8ebb1d7403e866d0d511d76336820487e71b644f883f30e830cb4010420597461d0449a419f840a067a3acc84500a22432005c31114c2114c005882683bf08840ef830c8ea320b44358bf511411d2628c89a28dd31ba441847418d6e2422106c8ab1036083442c46e9922e2984473426b8e8209ac42c46858dd2225a2dcc6850b711cee68a862d15ca04fc0c6800d175e109453c473784c2097c5c8800f03391cce59580208e43136c58a471791fe110446e417180b6015c27b81708e1f2abc48747098696050c30686588ddb1bb44644707844229d2381c07500e61912376c85b112220f43de88a88dd3215c4498c0110310246048806c8d8b295436b40d58042063406a46b9914e08bc438469d9bfa227c35d8902858b0b144744687861e3a3a1e8c4b30b3a0e8c4b5842907a11a0e36c83230041001603980048c97099432588448ccf086c19083548c971bdc33c885084cb09a441a8bcb10760a2440988450c961bac38080cb10a621341328a1b14761a12332c84b0bb6211a328c2270dad192e42286eb0e02214c4268a1b063e3394314809f04c1002e005881e87630ec42ae463f8f6a2222313cb090041186609f818c814b0294036461781662a52113c429031907ee1a8835703f6089a08bc1910b36045a306c61f0c4200822f9c5010da1108e2e684230ba117c63178b6a880317342e9840107dd178e36a86d7163a04fc0104595852e27da02ac6650882241448488c500aa23fa2c6ca611059162e4678b15123d02b60568d1c8b0314c4488457f8d6e3a2a2bdc9f30a9e15c6196832b0041153e4f986d91bf2151e28d802087cf08b41f342cd83a20b321d3c32306420e9a1e8c47d07a211e21f0c3e11d1915161a08192883b18b420e8adc8a6701dc3178d2e8a5f231c28088d48a5b0c5c0104527906609f444641af890211ec1d184c280e304fc580406f8b36088c0d7406d80da01c403780208a4339244a08e970c36166c2f78d1b0dd9147624487608a2f0ac425b86a68a2b12dc065847d17e611ea288c6270c4a0082286c50d121113ee3128ae51a9a10844e78e05134d13e61d08bac89cf24342c0884489c323fc2c08842895f146428d83a305d20082149c29317c9129e3118c3288ff22fc03e88ae876f0cbc19883b70041107656385d28817146c28c83a68667009c0148d490f25060615689e2822b143457840838f9e1f4c4038b250fcd00ce1988020802b14343d2400d8666325a005c36f103900260068009001600cc00a801f0dea1e52010c08314fe002c004800d00660054010841d003e1e5420587608067020c53f800b001a002401983a7137e201420e8115188e007c3ca840b0c121d8c0a0c58d0ec1020e08a8c47003e))) (q (q (ReplayFast.packedGroup 6 0x1e4647a86fb11d909e611a8279106e09bc409478d8df61fd23c1c24702df19f40b7474181da000239dc73511a91c6634b8e488e2f00e4429828712810dae0848998858b18842e681c3181903366de80bb06d502460668090807319c438b867310e200e448c88e900020b145c6866d12863a1c63088668e2f2e3401c83c700721c5c630879c8e2f19cc4388919106619b4338894311d2097442040398ce219cc43888d50cde00e2193c137001d0c961638327064a00822a9c8ed10fe154c43146bf8dae364c36a46af895e2ba2332c8451222243454288628c8b19c446c45e38a6e1a5c5dc856b0a4224ba2b0c5a1147d151e147876088ff13fc281847e89771b5436b832b0029107e251876087f327c401042798f5a205413c885487e720d441f8bf510250916214809e84831d0436c401f963a1d2400f4237801212ea0bfc4df162903d605180f4802b14642a340098d7a1ea433886bf00122e3c35e8791000208dc220817f18c200543c6836f197a176a0bfc17f0e75025e51d8749160e025a0bfc7910d7a0024000823708821afc2ed8673048100265c786bd02fe1af41228b8f0d7a09fc1b685970baa194c2ed800907e6106c2f140fd884a107c26740098ce603f400483f889f3166c0c8856086b3189427c427f8d7a1e620bfc6230489045632a8b750c8900263388791171e05fc2cb86bd0012045433282d9045e2a945fa80150e7505fe37f8ec30d7a002408a823506b21af408a8665048a2e3c28b827f0d7a175403e82370e2e1abc3dc86231c15002635e817f171e16bc35e85d500fa08dc26e86ff1d86088c5ba8a3b0ce200243c88323088229841f6873a86b31cec5fa83588e2f176c26e83f9171e12ec38b878d18c219c439d8a930f211c5e3e2848d123512ee2ed86ff1d850d663388790848b05fc2ed424194c20fe20bfc6e50481052e3118718819f165c35340158d2e2e3c1ac80150de2052a00ac245002a05fc4594015848a1af412082a10ce2000411b879112362e3c630878d019e005413f417f8d7a1b9c120414b8d7a0db40a582b102fd033e3388359171e032c37880ce86b3120c25b84bb097a00043c142458ece05fe45986ff1219052e35e836d0ce2000438b891b15fa199408a824502fe052c1208359090612dc25e8bd504fe296c3c643598d2619cc35381ef0ace333c1838ab51b3d052e48d86bd048a0db457e8665171e39641ac8c61029633223dcc5110012086c32a47b1853a1f922a2c47d08f203242a24777880a10e232bc5110cad176e2ed890c822b1ddc08a87a986da1e6631886f70bb7176c488477f863e0b9e36b8227143509fe47985db11dd045617387770cca09fc3bf8e790baa0fe41368287048a0db408a8597135614443298d9b0aba106401041158eee1dfc13f8e790cca0fe4143836d04da0914338879118c21e3428a8001046e021426f879911de246c2438391022a1d9c12047998bb60dbc4c788f28f2323842ed88dc8f1b23342ed88c88f072f54395451598521d9c28a477784fe1dfc73c85c5124621443bb886f0b920a1c1b68c6111a619c42c389b311cd1dde4288777048a09ec339836c8f030c6c18e80208eef1ddc1738e488eef1dfc13f82e706da00dc03e831f13fe08dc14980b311f2245c3698acc84ff09fc4288777117909fe332878111660a2c13f8de88f0319942ed88b70eef0a2c13f87768eff1e0439d877f0cc90fe61fc88648f032144418877f850a0a3c3bbc3cb06d91cee41585db104d1abe311865308362742309c27b070d04d63118d4a811f023c09a800e811f023c09a8010887b168401142778c2609dc448851d0cea226c16588a30b0619e442b849f0eae10f2309c8930596228c33b844a8bd3187436b86d50b9610841d345bb8c3631fc0e28ac68b6b166c68d42778596228c28e86790cea19dc42b889b04ee22742f4843c84ef147435e82770b3216d4450451d8596112c45142778596228c22585bb112a184c44e82cb114619d433b843d1136224c13b856b0a3916ee309889d0596228c2dd86af114d09de16588a304ee1cec44745e98c82294a2ddc2cb114616ec2f4874914761dbe1d3840b0db11cee12482cb114609c413e8ccb10ae00bc40c46138c26229c16588a30d5f1bac44c46138c260b2c45185e9183e188c7058a188c270b2c309404f8322013c14b8d4e8d4b2f6468a831f0e751a7614d86a68a47108430c42cb979e29ac07ec0fd05961a742cb8671112619cc68b88570d4e19bc6bb82b1053620641f38872859719c444986a5059612f42598899103239843398a648597224435784b7112a148c44c866d114a19c416588928e3327746c989d08d5f20644488671112619cc42b809b0d4a2aa429146a58d4a19c444946a5889a19b4773469d8cde1a72093c4b7024d1a76338843d0002225c34e88a71792226c44986730492227434584410a521c6234ec8930002225c220889d113614a432f866d08920f2c553843c8aef15dc59046858d5e1a72224c8a506d601f45c442f984460c7c4ff844913ae04bc17c4449863e0a5c1a7443d887a1124451889910e61dbc34286a50eeb286c18f86d71b1e089a352ceef11311a16342831f1ddd1a163388673145a1a1413086a508f6146c6e9468580fa032c342476f887a2b8444c45058ce20a8404c84b701962f94000847d17da) (ReplayFast.packedGroup 6 0x1eec29881e50f5e12a4217878b01be1e4c112823f04f328ec00a42538dee1f1a11fc1710f9600dc014802b0db6182c2aa4225806e00a4013825283a718740e940df82e21f2c18f87af0952077c0f28025004e0a5c11180df06a9079606c827d05120a3414787930f1e1e6c17c878a83bf1efc38087ae83a7358c1d386d683a30b9465b8549002905c637587ae82c30a3c13d878705261e4a082c46502c103c607887ab088e1a44013802b08de13fc3d740f181e21f0c3488465020a1e8c0b0c4890cc5041607887c30d2200a4015867b0f6615ac4fc40f18a9a093a077c59902c1035649d886b04f21d42041cb890d762422016cea71186127c46b402383a2072408280ff07c6017200dc5ef0cda19dc33c88e510da1ca4041892b0046035436485e909b22504742801b005a0ffc2048c031b76172c2e889150882182c30f860d0a0203bc0e88de5059204141b1839b071a23dc4a38af481df228c36880f11b7d006e2f7866d0cf221b4394808300460354364867701de172c2e8860d02e21dc4112836b03be006c6d58a2282e317bc336867910da1ca4041802301aa03bc2e5860d0c1624ac2f48e8512821b2433b88e5180636ec0b8844109b2017448a811b0a0203c444486d1060e0c3c16488a281e326ac530882e81df020c336892b0bde19e44368729004603542f48e850d9214a433b88e501de300c6dd844101e2017408d866b15f608b431f88a281e319dc0b840ef8bde19b433c886d0e52020c01180d50d9219dc3b884f114e60b1411284c704420084510836b1446006a041c5ef0106186c2e580ef0d920ffc0788a030ee210e463b40f18bde186c2e580ef0d920ffc33680830b6a213c2e688d10e5219e4436867711ca36cc2b2805102a607fc417819b13561e541f484171a2231dc7078ac681df020c30d85ef0b9616d4021866d109e173446887290cf221b433b88e505d61de417e82ff158e0f8c1ef83fb0cb2159410d8349069601441d681d3004220bc15480c901dd008e33688d10bde03c436481e5004613bc383877083cb19b42f788d101e21b2433b88e5180611040f242258cda008c620877083cb136446888e506de114c24c891481e319b43bc80f1180619dc472844106de245468c8cbc81ab1de42f7866d086e19d449080831256035442785b1181d020e30d808281ab19b40f280d5128107962f785e881ab057c06a866d0cee0bac451822f05a2079447b8239044a170a078c4ef01e108963bc84370cda0bac451822f05a219dc47285ef18ba08fc4178093096a1c245fd41e58cda228c35a854d045e23942328d2c826716c468d40d58cda2904294852b125624cc041c5990bde346c0fb407b92fa106432d40638a1a23e202ac15d00aa002c17d406197ba23e41ca888b11ce1a545ef405f8b3e012631686be808f32dc36c86d51b020cb431480d4808b04cc40387d100be01840238063008a01240f287730266201c03d87d30f921e343f188030fea1b9440780970fda19c400387d90fd21f6c3d28cad010507960f28133100e1fd437287d083cb203c099880700f61f4c2cf866d0d7e202c31185ae826701ec3e9806300c2017c0248045008e0ddc32a813303ca159c2b5857d0ffa200c3fa87e10e0a203c3f1862313a2277411186c516fa20220f2c2250f9a011c024805f00c2018c022865502660ddc03d87d304461814407807d0fea1bdc3d6880b0fd205c433c81e50fae1f9c3b685b10f9e34dc05746058f721f7c1bb81770f521f6c30280370fed1ee63dc87e1101d1ee61bb87a9026a0c641da86d90dae0b3c214813919550dde1bb87e70f721fa40f287f90cab19543fa47b98fea1eb637b87b883cb127c0f243778fea1f841bb807b0fa61c1438086f70fc6200c40586790cee1f743d687d68fbb088c3ee47e18dd61fd23eec2ad19a901b6036805c8f7319dc40547a98fea1ea438287e28f531ee43eb807b0fa61fd438086f70dd6200c405880f06ee088c33b87a90f5b1eb43e746558dee19523ecc4ff0a060dda0f2c1e50c0b18143e6c7e30e0a1fd2302c605044b089440147a9863e286c36b83ed0852089c655869a8c0b1fd403d87d304461ee43eb828904e21f3c3ed86eb101e286c18f8a3b0dae0fb410ac015044d01ee3d4880b0c0a201c10a87a9101619dc3f487f50c0a201c24d805f00c2011c0318045009201ec21787728f5318143d447ad98021fa2302c7d10b5e017c030804700c60114024807b0ee6068c3e487e30cde0f2c339867102661fa42b787ad0fce31843e782850c091eb602f8061008e018c022804900f631f43b946558cea202a03dc7cd100e01ec32a880a80f71eb43eb87cd100e0a1c023806300920184022805f0cea04cc0af858500f51f363e687d18cda202a3e6c78d1006165c3fa86e50296203a3e4c6ff0fe91eb63d687b98caa19e440547ad8ce6201a3d4c8070cab1bdc3fa45af8f1a200a112c7010fe9085614386790fad07de30d85ef0b9a172c32a8653038a07dc20b83fb044a00843bc805d0d92046c4cc85ba82e70abc11185af042a19cc0db814f02e51e7620b835e832339f47428297032201ba2a5c34f172a047a1c0c7c30ef625820e3c2230b4e346c5ba83810c56071c46d83ed13390e062d382230a962dd432e838106fe10e23ccc9070dee23f21a0c8fd0df6241205cc3410171)) (q (ReplayFast.packedGroup 6 0x25c33788ff18c2231433888d906de19b40ae88fd165a23aa162c5970d7d0abe337828d09c22414155884311fe159c2b7814b12010aae47e8697180600e43728908851b1a5c601867102ba19141558823164a231414689090cde23fc16284b70de2069c15742c591fa19bc47f82ab10462c94462836f0932272a155c2ab07950abe4828ae312010aae155849d11f90aae336890905560abc04d866f11fe2a4c55488eb16962312155c09b115e0a0416e84550cd208ea152c3290dae10a40e689b5027a04e451a42938dae148c2e5428d8d2e300a145c07700e6063212ac6b715f621b2129c9f106b509464f98dd506b5090e4d688e4821f2b9468a83191ae21084212810e8457208c27f8824825f04bc1304225918a13fc463421b80b60da2019c32f0065084e50785111b360082105c93310d209c444242018d16359c13141fb922a23dc77284ff00fa241a05fcbcb109e02fc44441e58a5213a20efc8510dca2112022c0450701076602281d8804b01140128976833f01146f34187804a30b20c1c02517fd05c60228c0482df0094022895e82ab00940228714809701140254151808a1c420a3c0450e3904160228bea81f301144d040f7808a2602079c8b108fe22b2075c34517e2211a072ca8b01c7248c070c8e70b8a085c2a040bd8272089a053c87f10ea1bfc336888a814308ac45140838b42061a015c083089100a601582f7005219e40a384b5054a1a5c12180f302c2028407c80a70686008434c8e48814312d421b80a70042028410d80e508fa11ec1e08b170a3d029e34b8d5d1c91028634b80210cce3922015c1470cf200a425a82a50d2e029c123802b073e028407580e308f6058405e851b1c9102f601086670a3d028634b8c9d014211ec07b81430a3e008410d80bc81431a5c064847700421b74724402b854a029c123802b00b600a433f8679096a00bc34b80e108f211f40718105014219f440681fb0b320d440cf815504020054724410586e627241e640a78056016c017816f02a2053c053867900521c64082801482c31a5c64e41058d2e082c64e40f38286032407940a78cf200a434b87431c921a5c64e80278e92009a015c029014e00ac1528105002a0c840b0814500ba084c1a74161802a0c841528350820b12d433f802f054a11e43a1863b08f60e7c010867d0dba0c841c4843b07aa03941a6821319da1b7a053c029096a00bc34b80a7028600ac0b08479020a0e7c0134161828a01741528015042602f2082c105074619f42db40e181c2091a053c029096a0a940b0839f078203dc07c80c9014e008402e821306ad058633c8029096a0a9434b8e49193a11e43338014828f19e434b8184814302840a380f281c3038423e4105896a11e2014c6790051004603e82a505ca25b418c8105137a0d3c0a182210022003c05087828263236427f88da820b0b941e840df81be2142014c02f005219fc33e810480ff1a5c3b0807f109a0e1c48f41058d2e251c3188761070e37bc06fc6f7108900ae34b8e54805300a413d8679109100a6017864a804b00943e380290f861bdc3d740278dba0082012c677004a1f2c01481710f8500963d180290f8600943c581050f2609ec01387af00561e9c06f87b700521f0c25387010f7d0416082878f004a1e2c01587a70f4600a43e180df0f6e0584098879f0f5e126c0c183870f65060e1d18c530b2618dc2b18bc5032504c601587a7004a1e2c082878f02c204c43d1416180521f0c0b0828b063e1e6a098c0290e6a1f0a082c0250f1600ac3d380290f8600dc06f87b7050e060c19940278e6a1e7a012c02b0f4e1e8c01487c301be1edc0128027020a1e3c3d7849b02621e7c1bc80f10f0e35f4639413183be1ebc01587a701be1edc01487c302621efc31185830f660bb400a86d483bf1ebc3d180290f86126c082878f00561e9c06f87b70eda1e1c3d887570f2504c601487010f8504163d780290f8619e412940f18b420e8c25a854480571e8c01487c3006e0412014c1310f36037c3db80f10f3e1ebc014807d0ce61eac3c786710f4630043c382b1075500a601487a70f5e1f2c281868d005619c46c187a282631ebc33686ff0f8d03c633887af0f4619bc3d9836f00521e9c3368d0b0f8d00a633981df0f3603c43c580df0f6e0f1c3cf866f0f66161c01440f183be03c43c380df0f6e0f1c3cf8025004e19cc076878f0ce204c467b87a283bf037c3db83c701e2010433781df02e619b43df87c70df61eba0efc78b01be1edc1e3879f0cde1ecc2c380f10f0e19cc3c7828518cd03c606f87b7078e1e7c33787b3013212dc33987930f1e069c3c5826d01e1069e2cf8a4481e3161c63340298f1e00a401281a681bf153406f80f10d16197c3e540f181be03c43d381df03ca1ecc2b6856f0f3e1e2c12a8b2509662a6c5a582ab079604c419941e58cde037a0efc0df1c2214a463841d38dae1b54738801481bf1f0c01b80f10f4e05c43e581df01be1e1c0f281d30f7614c4112823f051a1e2c156879301e21e9c0148027066609443c7823303a21e5a146c0370af2384211fc299063e2f92112c0f10f4e08943c5827b050e1e4c3ff878e844b03c43d381d30f7614c401b85590f2609c43c7802f0cfa11d470841e58f3607943e140df8f86037c3cd81e58e0a1eba06fc0f10f4e05c43e581df03a6) (q (ReplayFast.packedGroup 6 0x21e33888d3122e239c24c807d02ba19bc1f840478ce621ba01fc119011d006635e84fd007e00640798d81067e1bfc504804705960b54488807d0ce219bc4fe82371581006601f8087178e09ac35e803f010e2f1c74380390dca19cc6cc81df003219c463080bb0b5220941658eb7148e317200cc6bd007e021c5e38e870032093c057812d05361a9c33884c1135614446cd855d0042106407e81db0ca6070408d8dfa815f00fc04380390dca1af40ef8bc70ce6366413680af017619bc61b82ca815f19c401f4019807e021c01c86e50d9a1af474385970b5a168c00c408789fa021c3c889d111e202b636c86d50c520e9a043c4fd0db200fc27e831f025a0c841918021060e107403e81d109fe2444043890f015a08940578c610ce204c44fe84910ce6267453e40af922615d44228b250ce6154a056c41d122201f40e88447072215cc59a89a30621021e27e832106460fe201fc6bd09fa07ec6e3825b1d9e392400b86f700fa23f4648803f04562744043407b8446166c03d855c810f13f450d884900fa23f422386dd002e00dc208808704e209ec431864b0cfa088c5ea80a90a52008431486db06322574225408789fa1b74043876081530c8c1f64087882215e404380df074e0084051c22307d9021e2088567097e15e450e822301bd00fe22386f719261af401f8849063e32dc718844b0822021c4318eb705120b64217823b0472037c52b815704460a5c486854b038d021e06c82f901be15e42a3403f81b209f401f8233045a112c431896d026a0b945a084110e5a10bc06f403f84fa1b0c3448e3116ee16042084019918e1704487401783c6123c00b891301a61bd436940178d2e251c33b80a30d2e0a9c4f281e3091e254c4a380170cf6068c36980af1d9e392430e85cd19ca00fc2f4890e802f1a5c4a3801712a60dd400c867b0cee32947678e4916a6187436a8e0b1752008200cc0a30d2e0a9c4f281e3091e17f4393877d121a244417186d2802f028c34b82a713ca078c24789e912a625244a380a90032021c36980ad002e17f439380af921a0b8c48840179922021c20685250baa136402b811b002e2b2444c40178cf6243430382cd002d02b634b89470152006404382a713ca078c24789e9045a3adc056887e810f13d43be40198d2e0a9c4f281e3091e251c00c822d1d6e21fc33b8697015a27a200cc0a30d2e0a9c4f281e3091e251c00c89110cee1b4c1718c4880331a5c4a386770152028c34b82a713ca078c24789e91292251c4a986d3015e312400bc0870c8e03641d9815f0b0a0a1c11e823902260b7c16e80190e5e1c9438d8017035102be143867b121a057c11c87c505a222641668b5505de046c265832681531a5c15389e501460a1c0f1848f13d2251c05480930cf624340af823d045a3adc43f8677015b3b3c7248299063e286c4fb82450dad02a634b80a30346078c247894712a6120c231837f121a02a4294852b121e02b4488403f8b3200fc50a40ad8b32186c0fb8ecf1c9213ec03e8135142a10043528b530e3d02a60518697054e27940f1848f128e254c241846306fe24340af85851699028e34b81e3091e27a44a389530906211405180ad06f6017405480af0b1102b60f1848f0906254c34b8947108a02b44f4803d0146118c054805d018a034c64e40c58b6210dc1ea40af855a0312051c1e3091e211406986d300b6120c4a98697128e19ec48689e9007a028c488827f0a5603d405781211226316c2be8aec824300f414680311d9102be33d827f1222016c486803d0d2e243c090821f1d96392415680af143a07a41d3834e8243243c2b5852b15da316a07ac8450d2e0f6a051c0d312a61a5c1ed812100b61a5c4f48953007a251c24180a31b6612e43ce83d28147034c02d848312a61a5c4a389e9007a028c1ba8c5b036a0782051c48312a61a5c4f4803d128e078c24780d302b2059405180f482cb015c02d81651d8a078439381e718b60c14160855b036103d624189530d2e251c4f481e3091e02b406981590242015c02d846303c2075c07a8c9c83af27a401e8483058206d630e8e4882b3078430f863303ad048634b818501a71a5c1c740ad8d2e27a44a380ad055a19dc06940f58b4200f4146861b130e0d7c6d984b881a7078c24788b10df21b4a056c69713d2254c01e894709060484056878500ba0dec20283db07a902b6176848312a61a5c4a389e902420a9c4f281e3091e08740ac80d3015a10f433b821a815b00f4056807701ea0302069c21d00b600f401b85a10ac206d462d887f02ee117c116827101a50566176869713d2254c01e84830b620564146803082b3078c24782ed12a61a5c4f485b102b2243401e82af02ae1f740bb8947006e243c294856b169a243c486830309710bb624189530d2e251c4f48121007a118465d42af8b62087c0db4121815204845bd42a78d2e19fc4a3428d874210d41e941e38d2e251c33b8a24831319ec4a340f5807a0a74146805d13d60dd40da81891a2203d20dac1b303c606d2146c37b08620f52077c5990c4603bc68041d197a20a341a040bd854e25b465b81d1017a352a146c8fd0cda242414686ff115d0a3633988610556191c19d82ed10460bdc475828d12060df430e83850dad0a363398861051a210c33788ff0cda242415783ba85ef025c15542ed8556) (ReplayFast.packedGroup 6 0x3424294863c8133017c02a80868017002c02f82a1097a026405382d1019e22a418f835101d20842067c67305ba216a053c0010df6002c25e809900be01f40e886ad0002138c061866f0d8208dc37f861d19ca22a204cc00b097a120c02a8019089a0264337872a8133017c03e81d102fe000204bc65f00bd002e02f80550eea002c6c040878db234ac328400b80aa017c005831f0536001c3b380050e6e1b62005c05f00ca0b2c339866f00aa092422686bd0796002c2d686a704d20a8414f83f317ea08343de87c08017017c337801900fa0744220800109c611345ee872b00162c5437886ec80ab021c337805f00fa0744220800109c611341e580550966002a02ac05f012e2e7402a805f012e034428c80150066097c65586c680ab017c04b83cb00fa113435e86a31c06096436c8519002a11dc0e6830500a9025e23d85190a3600cc6e9408780be0a8425b80cb17da2f941318519066101a637f820c80cb0a940b1405f80021b9401c400390be32fc42a40018cde19cc00180010b3a2434487852900ca16cc4228567122617843a6886280030194489890d0bc2000c226805f0002243c4fe85290ad201a433988630e9a21145928a9b104a2a4c519406980ca360202fc003089a01a44fe805f146612f441286731526218a02fc0650d7a3a1c032891300be1bf434e88b080bf113403489fd010e0194489800300be025c27386730cc9025e0018673164a2a0a02fc05f01a5021e1e3800280d3025c032c00300ca12cc33783cb121a021c412809910fe01a416e88b107ce2a6c4c440998006019404c85ad09661af4353829b067d02662598d5d039a189a043c5ad096619bc48680870795019600185ad089a019400089fd0cde0f2c48681b9097a021e6308b250d4e22c442282a105ba01ac43f406591da000c2d6806509163184458814b0dce00e2032c0030b5a01940a5891880cb3a4403281d100063184339899d19bd01962268275003223b400186bd00fa00e4346833f18c2124460a8bdf01660e3463088250b8e21fc14d8bad04c20c7428840038132029c226866f0c8624340328003096e145c68b83cb0b2e1c3c4224003819e00e4053844d0006231c5ee88ed0032021c34685971a422f7a067c0a70006026446385330c3a0b1404340a7889a19bc32180030132244c04b89fd0dc624642998bdd1395025e35e8762800719bc0014087810e243a001c0971222243429585db089a190c5ee88c7014e000c6ce8844814f11344fe81fc812f24440328099096e19bc48680a71a2e145c42285150b2e21fc04b890f1a7600e2053c66f060101961e5809900ca19bc0534065846a019471f40cd9a960a6c0b18df513ee10a46b440a78082209446381730eb1026635e88b10ce6218c5288913013220944ce833f05020b745fa823b059608b40538163065227741524099889a294448984150132231c04380af121d026605784b7121e1bc4093801f0e71021e47680190f490196226813b00fa23f4220844d13fa267a031c6f30071011e33680438086021c1844043810e03d433880470ce621bc02188e70cde248c6308831078e026c47c89171c9a018c42885c9050a32fc445829b047a08bc55088a480c7010c02380f5078e021c726891711f23184418867111ce03b4656888a808f011c33888e70002021c0ae82ab0882010c07a89430dd2318474a40618c2e0802021c061019e0a8406f804301ea018c25b80cb17ca255c5f6826318d63642031c099019a19c447388d3010e250c47c80630d1a121c3d28bdf125a0e3403240df80c203b449680cf019a0184469867111ce021c48b83470f4a141447c40cf91a619bc043867310de19c447380cd0556110410b81a110610266469867111ce026447c8487010e250c0668063019e2144155844100c203b46734099819e2144043806111a619bc49189430ce621bc06f8099096e255c751892d1c6a0e342b685e681bf0184337867111ce085c469883101da128407940cf8cde248c0d180cf0ce61722067c66f1246234c2c389350ce20392066c06111a619c433789230ce61d0442885c90b0e03843388001010e19bc03087410ce602ec235833f1d0e165c30d8c7f038a366c4d58197032a0082030c6730ce2018405d8001019a037c25b866f1246234c06788510b0e021c2e480e31d0e186c2cb85bb181236342e94061819a037c04384b71c9a19c447c866f1246234c06788510b0e239c03087a5071a24b474386730b2e172460480e2819f19bc04380cf00820c240b98e86819f033425b8671090619bc47382170ce239fc33888e704d6057422940cd81be033406781a710a1033e066888b0cde19c446989230b0e0f2c0af80cf117a038c15e859718fe05dc136822d010e282c4a140cf819a037c15880cf01eb021c74340cd8ce2239c0438001055611043378923125a14a44a1888b0d1e033455383ca81e7026c07940df808e222c418867111ce19bc491871310a2000c33788d30ce2239c418809b010e128410b80de81e7021c33888e70002037e4e282aa81b31094131813f1011021e043849481a701f4316855f0aba0e841ce8401018b07fc38f4087810e245c03e8671078e057447388f9018a20c43398a6310dd03160628087164a19bc33986bf0c5a188c73d40c5810e167424a40af8b2e052a047cc6f06a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1244000801901e503b633880ec81e70b8446b40ed8cda010c00085a8819b002416586970d761ad406640dd8daa1b1c00a40cd814601f405b40bd8a622e1a05dc2370d8102165ee808511ae2f3452d406380fa028a01cc66d0086000462640098796011c0008009019a026411680391a4603b43ae867101760214731866a807319b4021800100c619bc004867111be20fc46e856f017a19b4021807100720004031800901da033404c867101e502f633880bd012e3ad205ec66d00c619bc0048043000219c447180dd11be20fc46e80bd1d39018e3388097009a22ac46d8eb500e2018a079c8e111be2f8441f40098ce2025c02389ed01e60f1c00440f38176033404c808511ae00240798c61179a2c7a079c04d0ce6217441f80ed11c2238c67a8b50801319cc460804d107e03b4470885d0cde237429585870e9a002402340ed8ce219b4021800101c6013441f80ed0cde2374339885d190e238c6a685a881db19c433680430002038c46f85a90c5a352a071c66d0086000433889ec819b19c433680430002038c45580cd0b51038e3368043000205b2067c2cb114502de01c89408147074448380a3019e22ba05ac39f0041028e051890111fa074448386eb0e02038c4858905002e02d406b89dd0c4621f4191818d084a03a43a380b7108503a6111859b16f9039660f801481af307c4f8868281ab0bac18c8cb70dae089c09c898a81a7358c5a9876e8147028c06b8bf88147035447f81d1120e034c43088fd11b2126c375870101c6294c52b890b120a21f41438289063e210c41180a305cd038e47e81d1120e1bac3808905004e242a06ac0d501af07443cc40d383a2034a013c2790962009a069c79901ad02de30988fe801f046400740b583a2241c47e80d3115e0c7c4ee8701120900fe192803f059d01b63c480b7016a03da011c1cf0392008c01083df0e1601b2070c3150a59037e11182a3069d035e33c890881ab19d448440d383a2241c067c70511f9030e36c89a3006502e6497807d120102be47f807d124902b60ba81d4814f02644448677109102663388879012f0004023409580fa241c032831911461aec18f8d71012a24cc6b1810f11ee32044958447012e32746e386791bda1644326409780ca0254499810f125635c431980970a5224842f685cb084202b204ac0651ae202643a480950b7e14c462b892b04a6163c05c40998b7e01f448380650632228c18f8d71193a19dc33a867911ca315c220809913e6320412a4099888216fc62b88a315f2095204bc07d120e019418c88a30d760c7c05083211ae20254128874915f2327433b8242812b01f448388f7088e019418f8c81063202844518cef120d0196767867700bf1d2c03e84711d9e059c02f8071128e01941838329065a0cac01080990cf201f4483893319022224472844110da1794116809713a2106c212809508a607d412681770c1102660388098812f24ac47b857f11c9019602f84710e9601c476786d70db218743148227013e04e41788065138234cc133406590da1b5c30e893300fa241c35b8889045a025a02fc74b08e23b3c03280a7018624cc02f80af0a6224aa061c5ef0c3a074a057c4710e96019445180a100fa241c35d88e50882017c57c866a80bf017c47240a791ca029c03e890711461aec472844101ad029e04c89330a62017c49540998bde187414986d4812f2774495888911ca1b6436b86990816187447b8e8b126501963a58471039a01943a4862680cb3b340328dec812b188c2c78be880cb1d2c03e890711ca11040b38471122a01944e889dd00d200cc20d80ef182e2342034c9d10c46277427c84250065019645188f712563994294874b00fa241c35d84471d9e19ac11781ec80bf277431186c513a201f468c8907122a0034404818d1b46248402a8b1511a101561d18608803f0ab45bf400b8dd60aca001c869013620aa000c6730cde0f2c001805f00fa0744220800109c61bec061858c80070f2c00180550016017c00084e300d2007c32f806480e32c743a480150481007e1168b0d003e220a034c07d03a21ab457e85330c3a12ec0e98dc11585019602f807d0b160742001c0010df619bc001805f00fa074400084e30186019403488ef115a318458a88c280d3019400180c30cde002c02a805f00fa07443568001079601a424684e3162a246a034c0691196318445a406980fa0744220806918c222cc54b887480d301f40e8844111922a5c43b40658dfe0002001c00b00320194001806500be01f40e88c010001019640a882100aa20a4005881700be01f40e886ad08822a5c61a405580d2019400c80550016017c000844d00e101a602a844d00ca006400580010b2e01a2038c14b00d31bec266406580be01942cf86bf00d2017c311820f1b020c8c2a7406980be01a431b8639004201c42a7406980ca167c35f805e80cb017c02a80af0af619cc000800b0d7a1bec06a405580ca017c00089dd00a9019602f800100ca165c02a40658172274402ac6fb0185002e005805f00aa025403480650db5025604a801480d318dc31c81690041019659f803280ab017c00587750d7a02bc15e400b812e0a54134805f00aa002c226877500021af46c0806500d1025e02f805500161dd404b807d03a21ab4220809906520b2c339866f07963704117844d0cd6) (ReplayFast.packedGroup 6 0x29240e3837902d10a160b3819104c3110426d817f037f300408c41918616058c183844d04c205a45f3811900a204e42cc8213049e03440d74149826206840a4417f982e308c09c417982ae057c0c88168813b027422c853b1879053605b85df0bba17540d48679029a046c0ac830f089a1ac4295816500be1b4430585b502d2057c61e8147030619aa0a6c11b02b21ac429581bf02b60c3c368814d00ca182c0bc85b502d105ee0ae8089016e044c0bf8537038205742958089016e041413281a30002044c3588679023609e457d81650bbe1ac42ee843f026205ec0c18147051a0a140b4428d82be30f20bdc28d02d215bc0bd428d8d620a163688261852e088c183836706aa01646eb826101a20202141c6b1135909e6226805e847308bc0f4c679023505fe11c8158825332d42b681311a8205dc0f441058a6e03e40e040898a6e070404480f98cee0472044c0630a6e11040ae86b704ca14ac13c8623011204c40e68071036a0284335408982ce018c242853702ba1adc132852b08ca07840b2860b0c56188c314811302fe008409480f9150e02242858169072615bc082855081f314dc132816700c6136c242815d038203e429c8a8881f3188c089806302ce121423281e102fe2a1c1c9844708d2142c31586290042182c26d852b02ca19e42a8811b02ee03e40ac833d04ff298408c4279812a1b5a132c15d02a6175c07e40c582ba17640a94013818a066c2e685d3002617d4210826484db00dc40041cd8186073400a40238fd6008a135c02701a9099e26284f684cb13141f740a389aa028a12fc4cf0145096e26980a2820f041c051410b8216028a12cc4f10145095626580a284a7132405141038206028a084c1090145094627780a2849f144c051424987d6028a122c50f0145090e1f280a28483004c1d483b0847b191c07a41f980ee07e211dc2990e6508e6349862e811716ac04540318b4200c2119c31b19f5013e2d0804e8457081c2dc42258b420eda10fc2f5027508762f180b683af029c0eb421b897e059a10bc6ab0261085631880fc84231904067420f885604ea106c84902b1082e2088112840b2894098420399d204e2100cd4301f907fe4b8811c83fb349c06741fb9d4202da063cbb9016d01f61328168807f20ec0f28db1050600fc45a81b100d2071201fcdb1050600dc0f281b1038a073403e80a3007e030c00a88b7115a1adc2988447018e19ac113822f19e6223a0fbc4d1014507d626b80a2818f079414182891036031c03a8269036200cc13041ed8902106451183ae83d3032c14e82628003000461f40958002025202fc00100bd0196000806483cf000410541e58002179205fc001017d078e000845c83c300040fd410f8002043a0efc00104a9064600081908143000405041af800206ba022c0010089076e0008c5683af000429041d3800210ca0e8c00107c1073e0008472839700040fa41c7800219220e2c00108e10706000836c837300046b841b580022be20d8c0010e9506a60008e7c834f000439841a380023a120d0c0011af106760008e48832f000474d4195800232020c4c0011cc906160008c4e82ff000472f4175800239420b9c0011b8d05b60008a4082d300044274167800224520b2c0010ef5058e00088ba82bb00044994159800222220a9c001127104f600086808277000449f413980022342098c00111ed049e000894682430004261411d8002239208dc00110d90466000882e8227000449540fd8002248207bc0010b7903d6000894c81db06c4156804081132b3c22380890cd5029e00080ed007e0cec767403f807e000407680a71a9a22ea01fc001007e03b4053892111760394495852900fa028c01388f7088e18746728c8100562cea076c5ef0c3a1b540e98292814f00047678d4d01c6112c07280270c3a339401f802b00fa028c07680a7144a1044318844703c903b6365802704ba039430e8ce5007e00ac51284111092079431840e5804e18744e884fb1c160632071c0011d9d033637c88b2817700046ff8889039622ea04cc0011112047447b408f805a1d8201fca09007e18742f68292807f18742f681d2801f003c6798163007e0262039c001127e00dc03e80a309fa005400b8acf11f1003e00780010652277464e400f8652099c03e807302a6003c1674073807e0ca4133808f033900fe0398077065201f46798dd3040600fa04cc13d0429003e007813902c5023e00085951d9d010e0008188801f0b1c00782ce805700ac102807d0d5100ae00080431b7a00ac30e8c9c8047173401185ca8057010c047802b0dae36f204bc001193900ae000804300563b4c6de408f808600ac6de80011a9a3b3a021c001030900263158020800319cc00486710cda010c00089e0801319c4004866d0b2e010c000814b0b5102160478354808f01e4364403981ca035a004c24f012e19c442e804701c6033400482cb0cde19b4021815d05b200e429980ba8073025c338804306ba00e2023c8df008e0ecc04240478ce2011c04b88c0808f038c076804701320a6c079c31f010f021c36c80dd04be081c00a40478ce203b433780470b3a16cc339866d07961254079800104da20fa079c00901ea010a023c0e3001219cc079804709660f1c3538a9b04d2125407ac0010e9d03ce07182b116b1011e365825d008e)) (q (ReplayFast.packedGroup 6 0x7ea0a5c6ef02a504a60e4864f01c20954161411f832e018c0a781550cee07fc0b384db0272126422086bd151a37b203bc16302a501d608f85ca806300c403a8076823f090c02e410f829604ca033c0350252079405f80e700ce047c01a811b045a05c4087811c82e3047c073806702f2059c0f280bf025604ec03184dd02e209a4111816f0272126462f417983ca02fc0738067025606720b8c11f04d202fc073806703ca088c0b781cb006a046c116810e8257088c095410f8446043c095819c821f018c053867703b600ac013810e82df00f42d88d3903d606da073c03506c2039c08d41638df6059a033c14f0236047c01a81e5032e018c03381e70c06076c0b18039036a03e4085c6b70215058e0cb806300ce079c35b814f023e076c0adc035023608b4087c131032a2bfa033c14f04d2079408f819700c600d408d822d0402055433b85f700ce07fc087814506a21104089831901a6033c09886bb198505560a7815182ce054c37d813a829f00d4094c2710c99032606484b50b9d047e08f8675012d047e01a80bf03ca088c2fc85fb023e05d40fd411f84d219341388095023d00d60f280bf02b20d8401a8129110e088c2d3814f111a02a400485f9041900261118d1b16ea00220a7c15902a219d401a4129806a19d40a7403582b204a401a815906c202fc0f282690446055444680a9003e0d3c19080210c52083403181f30efa19dc32c840504cd05560ac812d8dd621fa058c24304bd00d605f803502aa221c2cd887f110602c4101815903ca056c375888d0cee009c0ff8217025a1e9201ac159006a04a20aac5eb02b100d610080b1040605642c1836103ca02fc1348223041a051c17e842d1a7221fc01a84a50cee05520adc88b0dee05620aac1ff06de0ee20a8c6e11115053e4e381588163056443f80b10dd607ea0a5c7dd0b62088c10380c10c4a00c203bc5b1044601dc21a8657018105260a18510816305641b080bf007a07941348149044616c43ee80a9143a06dc65584071012053c68d811f0bf202c20a4c159025304a443f41478446303c095c5ff0efa1de400f40a38206028a094c64d0e020cd203ec235050e01f2086caa702b1042e2208aa681db2a9c08d40e784de0462022c1a9004e065200ec01d008a03b206eca1b063e0374115869a818b2bfc098404581ce02dc00e815d008a0314032806301fa19ec08e8441022614c435b8027031219aa062c0e7016e007407e8ded018a163c0a540ab83ea096c1ff80aa820b090451b824f042503b60628dec80df088c076806e8203053412d40e78d96007407e80db8cea067204dc1a903420a645598bef01b60432044c6ff02c500ee12c803a80f308b4067800f02b1011600e80fd008a033c117867d0235011600e8045003a03f433a800f033901160ac822d1bd100760b385d50a6e07040828045019e007433480790cf20bac6d7811b09b208b40ac805f053209fa02fc313058e37d42a4834f16be04aa01dc25100b900962418bed024d007629b81c1008a033c082844d02ba022405b82650a56175400e81a30506009421f813100760c1c02f867905d636bc3aa82c904b209443a9810904a601742ab8b4504420084085834f06a60e9404080e7090100ee0828025087e04c42ea815d0a5614dc0e08089016e0114067801d03460a0c132803b02b201e41758daf19fa1ed4189825904a22d045db407984f2041201dc105004a022405b801d0002068c089815d0d62059c01d804b8a0e1b4201dc6b102ce00ec28486d0807714ac1418165033e10fc22186b10bba1e84536856d00761cf439f8723030e05541ec81bb12c5009604480b7003a068c0ae86b117ad007629b81c1020a05740448265003a009403c802502ce136c22080b70d6214ac39084550272012c0d4866a8097308c08c809b03d1009622080b70d6214ac0d0866a803b04140ae8089016e1ac429582850a6e070433c853704ca04140e08045019e02240ae811b00f2177c2ee81650baa009408c809b003a058c1758daf04b2094402e82210095007604d828105b62aac00e81470a76060c22b402580f202dc358852b02ce05941cc8139004a136427281471b5e04043d88c7b02d104060d481a70cd6113c00e8182804b14dc22681cb0272059c0b2802502b630640b4809d0de6058a04ec2eb0b6a383436486250eed01e6226816703a212641cc81388097136429b845b19b2071c134839900f1011629b810502ba022405b86b104ca07042ef85dd0a56059c0b285d5047205240f085010a12141c33c811b020204a4022809d02de06f4025866b02f206a2025c52b08860544025874507e9054616b82ba813b05c40a8809d187a056c0c340458d6214ac30a86cf0cd614d4222804482530c3c0c881588203046c0f08167016e141c28484fd02ba14ac05b81a3000209e4089844d0d6219ac29a8445008a07c40be8169044604542b385b1020227ec09c8159071a04a40908478808b05940b7804502a2056c61e414982ba14dc0e082650112041411c817b029207a20a6c24f048a00820a4c0b70d6214ac0a4814d050b04c40d08a7a829b182c29585d504f216d40b4815f17fa30cc09c4149829a02dc3588149050a0a3433086d0851b02dc358852b0da205e613c828d02f21ec4611816917fa04e2146c537089a04640e8809b08ae) (ReplayFast.packedGroup 6 0x3de0cb864d00b601f40068039002e01fa009c00d01ae307c031862d0d8a004c4e7802080b7065c02d80ef801a0a5c07940c98d42003202dc059006a016c07a80b5806e244c33b88e309361a7a051c197001a01d407b405b832e193402c8887045a247c0068063006e00e402488f51262111c3b240598cee0164380805a80eb358c5a980150d05016e0cb864d00c600dc486887f11b6243c649822d08822a7a024c00d01ae00e460f862d0092035436285a1004210940648bae80b300d40cb800d00721c0400b8037121a15f434f40578196015c02d8ad50169015e25a8956807b0034175803c80ab21fc412875b11d900f602c805509d600f40a68b5b044e015c2018074807b00f4077405d88f211ec55c841303e9015e00682eb00ae040c051815b0492058a02ac059001a17dc1798055014609240104059801a096412885f700ba072402c40db8be20382035c73b10a501a610e876080cb11045ab4055801a0bac18b86c9059203fc2fb403f83c6247c5cc893080670e1c429400d8cea01940d88677001a00cc09381cd038900ce33c803f056a06c40068679007e07140e6862300d233cc01980e6801b06c400680a7038900360d880630cee00342208be2801b06c433c864d0cee01540aa822d00c6054435b800d15fa1b0a02ac00d0cf200fc15a400d8cf206c43268677001a07440938149035605540788055093624344228ed900d601c4169821080ab19dc5f1400d8362003433c803f038a2774311807101b61d24362880900aa039a006c1b102e200340e24171836219e401f80370c9a07144ee862313a20c1c2b8842502e208b407b856709d905c60cc887482db033c35d84e882c72d6c0c6415b8162096c12c805c82ab21e424d887e82a3238424d8910829f15e442240b184a202c20a4c8ab093622c209fc22f0c6904de228854080c315ac3088a5704d20182094cdf10ec104966bf8864823f00d43b0410d8eda20ca077c0210212096a03ac5f700e900ce4ee800d044a00cc21a80ee81ef00dc00b869e81cf03ac3b040db93a2188c006859b13e60054257821912f900364ee89d1001a1862069c1950219032656e862d031603dc2ae40bf8ad62492049c60d130e373c1f481c30041022e27f850111f5000e001845680cf214c1c38924807b092412f40358116032403181fb006a036c0934035817e079401e806701ce043c0a7808b03c2032403181fb032a02fc0f2803d0446039c049860b006a006c306802b01a500d6049860b029e022c0f080c900c607ec0ca80bf03ca00f411180e703ce1ac401a811301a61442085c1430446197453a8181080a04fc09b81f681b719dc0ba40d38da20c1c1f64035829e024c305813901b6022c0f081950262034c01a4093829e04e406d808b03c2032403181fb032a04c401e8067006a02fc0f280930b6a044c00080d38722034c23640938192018c0a781e5012600f206dc0db007a053c03380bf03ca0804294816d0b6a044a06dc0c900c6036a069c24b0aa903260a7808b03ca00f4064813b0036079c06986b702b5034e09d801b1bd6076a064c14f0116079405f80e700ce00d408d822d007a065435680bd03f61b940b340bd8446029c05480090b4e076c062408b83ca00f4013814f03ca00f4045809380360672045c1e5017e019c01e808b012602f404e819c817b079405f80e700ce00f404985b5029200d40fd814f019e0c3c0f280bf01ce019c01e809302ce166c0f386b10352022c11185b50cba29d40c0860b0a223144202813f026e17cc0fb409383f6022c049814f0276079c0898531003a04e433b86751bda072c581409f86862e6c19c86c90eee095a049c6bd02e9022e05f81e5007a019c08780e680b7050c064403d829e054403381e5007a1de43648677007a079405f80e7023e053c134819700c6099c0a2812516f62d8424184b5016604c40ca81e1159d01662118128807b053c0f280bf01ce047c01e826900b61364279840903fe01642d080f1031e0f740988127004229f40a1809316c2027c06b819680b3016c27981ff04a2110402c814f03ca00d408d8113011602f406786bb032e19d40698201152e04c205ec1e500ce25540cb408b829e044c0da84f303fe09442208035023608b405e81e680b719dc0f280670d920bac02d8059017e039c08f803d029e054c134810b06ca022c1fe820102aa044c11e816303ba17446dc83b5055206cc0d683c506962dea0b1c529029e007429e415583fe053c06780bf01ce019c01e811b04d216840788131032a10fc0b1868503b62bea085c1ff0216053c05f80e7023e00f40aa85a101e20f3c098819503c2049c1c5415580ce042c20783d703fe053c0f286c905d6033c0a9811b036a044c0aa81e7003a1a1457541558d7a090c6f686bb08821642085c05b03ca039c033811f15ae10c433b81ff02aa05c40a180211db606d40a7811b021600d20b8c11f03ca02fc073806715ae053c02d811b006a09a40ff8155036a05c4085c1e7022614c40a981670dde02dc085806282e31b24175805b00b200f40ee85d11b720ed415483c9036505560f280bf01ce019c08f8ad70d920bac01e82690b4205540b1c1dd0ba22b1c0d9415583fe053c07380bf023e03c4098843f03ca019c0ca86c905d6033c0f3815500c619d40ed81de82ab053c0b381530dde))) (q (q (ReplayFast.packedGroup 6 0xf60058005001a000c111800100c619e405780b7111a19dc01a887111d2097401e804105e6015c3438061125d010649b852b111a08b405b86850d8500f60318001030a01a405b400b800a0034001822300020a5c02088fb000a0004001800d04460a5c020805d001600f457e86790006012434284470d7219aa020c00d01860c7c4c9877e807b0034111801b0cee19e4053804b11d221c4492860d043a0c741f6810c8017000c02e8049000a00040318679015e02e4453867710e2097400586850b21002e00682970446012c306831d1a560d3c0588778800b000c33c8041008e00140068223000219dc01e82f3001623c402b80618c4a0d6403d4057801a0bac0a880e116e20082005c677000200140238679007a002c37582be801700140238679001a19dc000803d009a10fc375890d122214ac005887f0cf2218c11686c3000900f602b812d0d0a042c295803c80af1bac13a4041800a000400b800b0081011e0028057000603dc0234057801619e40028001002e010601a8a570259002e001805d000a011c001800500ae0174365800b00810176088800c808f1bac4874041800a015c001804700ae00140008040808f153400086cb00ba011c2a6846715fa1bac4b288c680bb00341198297044616c450081150ef204ac50983570f022d045be8a1f03e9015e001800d052e088c025860d063a04bc1aa404b8bde003411186590266314465c4049801a0a5c17583131425010600b8041008f1bac4764041807a0184096403d8dd62442002c00d00060004098801b02ba076c3588677023a10fc00281590cf203b200fccbf02310016001800d01fa0a5c0028117022500160068297000204c4001801b02ba1ac41118611196a04e40f085b114021de45688a12800719d402d8003000a03bc05b400380b6056407e8003022614a40008131001a001405b806301aa111c0b640058d96065a001c00301de065a001c05b000605740ed867700b60004098811d087e001405b80630cf2193435b80d2800b052c0b340038092065a000c00300020034111804501e2068c2cd83790081000e0cb8001001a03bc01c81b4800319e433a86770006028c078800d04460004095803d000a246405b892511aa23a40d58467003e032c56a83bd00ad007e08f80b6800b011c5b6800d01460004095803d008e000c00f82230096032c67e8ad50d0a001402bc14d090226ac6eb89970042106432c404b88ce06ac08f40478006007c000800d014604ac02e803d80ae043a00fc0010006028c0788047003e00f448c892511aa1c84474403d8146000c000801f008e003400d804b16d9007e023800d055a04ac0788223007a05240a680b10ef207cc00f8357142600ec0a1809f0126183406581ed0cb1012e0d586b301a233f4002c6eb121a11044318147121d000600180a301e2074400080b710e2249441980fb125d000605180f100060014023807f0efa180400682230b6228043bc81d100de00ec036804b04ee000409680350dd6295c487400195fa0474000811880970a5c1198357029a2d0412d4001823608bc0ae86b10002044c0b38165006a05645538443009501b6006810305e60402025c30f049a012c036407f801a088c2d88a010ef204cc08a86c90e060824307406f8146001402381d100de2db4359800315fa110405a807f02171bac75b86c2816b11043598afd023e049404e890d1802209a04ec56b154e220a023c00d044616c450087790bde04cc607860d14420c3451140058006028c0788005013a02da002c12103a2000c0518047016a0174233811f001a0a5c03f8005029a11ec23c8ab904be07d412c8d6c81a3119c08f40b5808e000c02e810b00fe02d202ecafd01fa04e408e801d1496044a023c1210006028c0238149029a11ec23c805d01a22ae43068cb8829317bc00686211db631441c140478006028c006801b0bde088c0858297008e0bac05acb6d1b4e11043598467016a052437581478b222262085c46703a2047a07dc28914ad03c6013800c80bf0034175805e813b21c446a8833147224ba001c6770146166c0068223000603c41d18a010ef20274288865b05d210d4010409d94420c340d7406f823604740df81668007003401c806f16f201bc00680a30446166c020803501ee00e4001812b028e02742da8c510c16144408583ed060e058c342812d0da203ec297400383560034111859b008203dc01c812102b6000c0b1c871124a2354091888c82b703dc0ad4003800604b6375890c800711040018da70d6604b4220822880df003405182230b36010401a80f7007203f408d80b7039600740ed815902c604ac04e806e82c7003405180f70446166c0208167023a048408c8c0102b7166c57383bf029a0ea40d784130155055607d88d482a3003417580e106a5000e29588cd06de000a020c2970f62010451f406f819e0c3c2cd89e702ee150c0ab806e81ef003430d85ef0b69028e33c805b001a065c01c811300ea057403186b70a62046c0778159045a19dc4d6811c80ff003414b82eb06261ed40d287d50eaa2d0455f81d480b719e402cc675014600340cb80f700b20c7c36b8caf1436016c326822701ba19dc03e81d100fd052646e876d104d02d646f876d10510166326805b00fa078c02c80b481ff126c3b040a38c9a016c03e81e30145) (ReplayFast.packedGroup 6 0x2442004c5a704460ab405480090bfa051433380c10356020200ac1f9037200547184007804619340538063001e01fc0038055003a033c08e82d909be00c2003c02319ae008c03f80850c9a0014041804b00da10bc003800c81070c7c0078017010616943b086f700ce09dc2bc88db108a2fd4111882507da28740c68a1a810b009c0114083802e02063b086f7043501fe33d8005800a046c011808100b601740b3805500c6137407e807f0312065409a8111019e1f140b4408180b6029c00d81db02ce015403184dd00fa01fe053801d00aa01c456580ce8007000c593407d80060312000c001043d01ce0008072801f0004007407b8006073a03cc001042901d6000870c80df0004107406d800209ca034c0010419019e000820a80c30004102405f80022dca02ec00101c5016e000809680b3000449a40578002222a02ac001027501460008830809f0004473404b800224b2024c001122d011e0008942808b00044694041800223e201ec001124500c600186c0801b00044284005800200c449180050dea247a002c0010062248c0668003006200f4053800515fa0034031803700822bfc4774041804e00f6000803112461b84492403180020014105800102c2000401180e314ae004e0138016800b000410a8001000a008c031809701c6188c01880250222004c357820d040a005c01c803b8dee006402a40398002111c48b84ab106100c600080970046038c09a851d0c9a00c437b823080630004011809701c621440138030806712941c3403180020fdc1c3402b81060cb468a4013809e004c01840258c4601ea011c0010339006e000822f00f1004e11182ad02dd0036000864d03de08bc007889a80171b840eb4005800204f2001c02b000319e433a8005006e046c00981190002002c0028037001a068c0da818900060372000c005006e004c08c800b0002003400d8039183e065414c831f0efe050c042401b8016065a009c005006e03e40028037023600040b48a4901f9002e33c80050046004c00680370016026c33a811d003603f2011c005034603c40c4401b801a0014022800b053200dc0b38661002606840bf80cb09b62f9c4d58046802700140068cd70089002e35e8005006e04646f68005006e03e40028037023600040b48167001a006c0228c0100a2018c09c81a300820682002c6790cee19d4005811d023600040028159001a03f4011806308820094009807501aa044c0988bbb019d009600580fd023600140ac822d000205a4006815d19ea054c1358635019d008e005800d0046006c0cb4023801602dc07e811d023600140ac822d000205a400e815d03b61ac469d8113004a008c08e874d02be161c09c839907ce0462012c15d02d203f467a8152804729ec098400b8cea19dc02c8005006a0004006800b002e008c01280d713ba188c191818d084a0adc2ae40259be21a7a011c025000a00d400080230dd600960058017000a00d4000803a8017002c02c80f1000a00d400080250047031c01140258dd6002a011c0ff11d1002e02c80f1001a001401a8001121a211443f886311b608b4005890f004a24442f7803d0c36338417587eb0046066c06d82c8804b057c2c2852b026e1d82005c8db10c6001443f822d121a0004422815f0b0a016407889190ed600d4006833b0d7a34ec29489110e9a00f415c854106e20762002c6790cea001401981cd001600040068677004900f603e803d124a214c5b18386807b01f4375890d108a3adc46d815f007a06ac66d890f08a2312a012c64d00fa0094033803d80fa00f2012c48303a200944ab80cb053203645f340338016005c0068005000200cc18f864d13ba01f40944033802e0004024892510e21c5c01940498dd6218c000807d002e00f6375803b921a0e1c422400b801a001400081690036046c07e801d03b6002c05b831f13ba00f2005c00502ce002c01d800d003600740008169007a19dc130811c8077002c002800d0036059c01d80cf0cee047402f8299037d00ee0058131088e0014006801b02ba1ac457d400b800a003400d801d000205a433b811d0076033c005803d008204e40288119019626ac14c8be7008f098c3c082451c5501061ac85990746064c0828a77049e041c055403d872e044a01dc00d05d60c4c3da805f0206042414c877d010236bc1a982210075002e00680050cee0474098843f003604fc0ae40058cea016c000816903c603f40cb86790236057c001801d03b614fa001c00d14360c7c36b842900c61b2c0b38d650cee01d411d825d023a33c408c40018002000c0ca81a101920622001c675000a00340018001001619e401e813111f623b4477887b10be018c33b88d71802048c410804b118500f6001800b001a000401a8047002e012401e804101ae277407486188083119c34f403d80060014005803d00820034024826b0d0a193433b8001008e005c01a8447044616c45008a1d0ef2015c030805d183e035c186802080bb2bf402e4061921a23744408427104d017604e876080af0034025c12b021d01260058003000a00f40208447124a223449b8871045a1d92023c003000a002c01e8041088e000400680b703c2057408d81590cee1adc1168127013204ac05e4041801a000433b8679014e075c2f788e910e2246449784db01162a643d2810f11a9)) (q (ReplayFast.packedGroup 5 0x9e1728002804305ac00140138546000a006c05d00b6000c000800d0022008a006c0010046002e001822305ca25b418c83c2800f137c01882d1000614fc0ab8a91048d000602e8001000e003401386f70015003600180070046018c0008013001a27fc05980cb009209b40204013800e000400986f70041004e011831f000209a404340078002001c01680290dee004a003c003005e001401180630cfa06ac003803d009e01141de8048800f06ac0118063000e1bdc03c88db1626231a016c003004600b417c805a805b008c3b4805a801b003413d80568053015c13e8050804f00341478050804b214c14788328043211413d887e802721fc13e88248017211414788248003016c011800b004201040008027008a124c02e8045004a004a013c05d0006335c02b802900a2125c01c80628043016c02e800b0002008c2538045004a003400b8049006600f2009c1410019002e00b805d0042002c11b80130002001401a81d3005a009c37a88cf123e238c1b7803e804f018c01b86a1004d00d600280210026000401280eb006900b600981fd0ec1008600980050dc224940aa88e8801705cc00580a70361002e0b9801300020084002802d0016039a010c00101ca004c00280430076000c393861b0b362b9c5078adb0ebe008405280908087001400080e50026010c01d400789be001a021c61b0b6900ee370806b11d1009e37a805f123e238c19b8886802705cc02e80030026008c0318029004e00ea009c0010046335c02e400180b60174009804b004600040228049094a3492000c0030cfa012c021800114ae00f2021c003005227fc11f8a1b01660a2c0394035804e023a009c0170025006e066856b00e9004e009805c803312443b0401380ce004c2b586f71219004e3b080130045005e33e8002802b000c52b8577094623540148832801302fc49740058cfe000e02d805d000600d4011826901e5000e0118063014e19340018037003a00140ca800f019e015416c8008800b005c00280030046163c01b805502ce022450784a70029005e00180370046193402a80a7036a003c06782d9003a018c004c16709ba00c2003c4dd11b5000e02e80230c9a001404280030262018c0f080070c461d1c1c68043150d001e03180a702ba006c089853100f9000e0428007004619340538063000a005c03f806500120104027805700b2012411684ff0006012c311838b0e8d002604280170046018c00280090c461d1c1c6806100322a1a004c08500fe001c00480170ec212b437b814e801300140118063014e01b40048069009a137c37b8aba80d3019c030827700d214c4669406d8dee) (q (ReplayFast.packedGroup 4 0xc66b8022800f018c011400380ba005c00080850262062407e81130046029c0ae853103c2001408e8127000605a42b78007001e004400f8158800f00040048131003a018c005802f000d002e0008063014201f2001c0010012008c031816709ba029c00e809500620b44001400980aa000600a8001001600e2000c017001a002400a800103c60064012800d802e006c005801503a6001401081c50012000400a8567001a009c0098035063202345a0803700662afc0564021801200ac000401b832e002e00480010032008a004c017002a008400d80151be203d4000800b00421b8400480148043005401e856b0095005600b800d002a0144002804f09460004010800f00521d82010c015008e00543758048802b016c01180150002006609a805c802b016c002800d002a0004010800f177e01c400c4025800a00b400686e1004900b63708b62804b214c4928025070d00860028015001a1b844748833004a107a00ac005002a00840068001001e02ec0e88760804300040068027002600d418c808d006e00cc016802100762cc436b403b814e016a00ac1b1000a00340008027009a1b840cb8003124a24bc1898527002900e600b806e8007037c001403780a6000a008c011000500d64b6800280673044001402f8522000a016c2470005) (ReplayFast.packedGroup 1 0x12000403b801700ba00040058085000a047400384410006008c053813503b601ec067400b80ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461013 : (runProg 6 (evenMask 217) (s2461013,get4 s2461013 0) p2461013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h64 h112 h122 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2461013 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2794⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4070,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1387,(R (R Z2222 u105 105) u123 123),(R u122 Z2998 122)⟩,⟨⟨Z612,Z4134,Z612,Z612⟩,Z1528,Z2385,(R u64 Z3281 64)⟩,⟨Z913,Z1736,Z2660,Z3936⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4022,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1204,(R u71 Z1999 71),Z2836⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,Z1411,Z2238,(R u122 Z3092 122)⟩,⟨⟨(R u70 Z674 70),Z4150,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1569,(R Z2433 u112 112),Z3375⟩,⟨Z950,Z1778,Z2683,Z3956⟩⟩,⟨⟨⟨Z189,Z4038,Z189,Z189⟩,Z1312,(R u57 Z2070 57),Z2856⟩,⟨⟨Z501,Z4102,Z501,Z501⟩,Z1457,(R Z2271 u112 112),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z739,Z4166,Z739,Z739⟩,Z1615,(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨Z1032,Z1835,(R Z2721 u181 181),Z3972⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4054,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1371 u89 89) u123 123),(R u122 Z2162 122),(R u57 Z2921 57)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,Z1500,Z2340,(R u64 Z3265 64)⟩,⟨Z863,(R u65 Z1679 65),(R Z2643 u113 113),Z3914⟩,⟨(R u70 Z1093 70),Z1883,Z2764,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2805⟩,⟨⟨(R u1 Z382 1),Z4074,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1391,Z2226,(R u57 Z3003 57)⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,Z1535,Z2392,(R u64 Z3288 64)⟩,⟨Z926,Z1744,Z2664,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,(R u71 Z2004 71),Z2840⟩,⟨⟨Z460,Z4090,Z460,Z460⟩,Z1415,Z2242,(R u57 Z3106 57)⟩,⟨⟨Z686,Z4154,Z686,Z686⟩,Z1573,(R u57 Z2490 57),Z3384⟩,⟨(R Z977 u148 148),Z1786,Z2688,Z3960⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4042,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1322,(R u57 Z2078 57),Z2863⟩,⟨⟨Z507,Z4106,Z507,Z507⟩,(R (R Z1477 u89 89) u125 125),Z2306,(R (R Z3208 u125 125) u128 128)⟩,⟨(R Z789 u112 112),Z1624,Z2583,Z3823⟩,⟨Z1039,Z1842,Z2742,Z3976⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4058,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1375,(R Z2193 u171 171),(R u57 Z2928 57)⟩,⟨⟨Z560,Z4122,Z560,Z560⟩,Z1510,Z2360,(R u64 Z3269 64)⟩,⟨Z875,Z1701,Z2648,Z3922⟩,⟨(R u70 Z1100 70),Z1890,Z2771,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,Z1958,Z2817⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4078,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1402,Z2230,(R u57 Z3013 57)⟩,⟨⟨(R Z630 u69 69),(R Z4142 u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1553,Z2420,Z3320⟩,⟨Z933,Z1754,Z2675,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1225 57),Z2038,Z2845⟩,⟨⟨Z473,(R Z4094 u112 112),Z473,Z473⟩,Z1420,Z2253,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z720 71),Z4158,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1579,(R u57 Z2499 57),Z3496⟩,⟨Z1000,Z1798,Z2692,(R Z3964 u112 112)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4046,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1346 u155 155),Z2132,Z2898⟩,⟨⟨Z519,Z4110,Z519,Z519⟩,Z1481,(R Z2324 u105 105),(R Z3237 u191 191)⟩,⟨(R u65 Z824 65),(R Z1636 u128 128),(R Z2616 u179 179),Z3888⟩,⟨Z1048,Z1849,(R (R Z2751 u113 113) u125 125),Z3980⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4062,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1379,Z2201,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z575,Z4126,Z575,Z575⟩,Z1514,Z2365,(R u64 Z3273 64)⟩,⟨Z895,Z1710,Z2652,Z3926⟩,⟨Z1110,(R Z1901 u69 69),Z2782,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4018,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1196,(R u71 Z1991 71),Z2824⟩,⟨⟨Z433,(R Z4082 u112 112),Z433,Z433⟩,Z1407,Z2234,(R u64 Z3057 64)⟩,⟨⟨(R u70 Z667 70),(R Z4146 u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1564,Z2425,Z3353⟩,⟨Z942,Z1773,Z2679,Z3952⟩⟩,⟨⟨⟨Z162,Z4034,Z162,Z162⟩,(R (R Z1291 u58 58) u154 154),(R Z2059 u112 112),Z2850⟩,⟨⟨Z484,Z4098,Z484,Z484⟩,Z1428,Z2264,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z727 71),Z4162,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1586,Z2553,Z3602⟩,⟨Z1013,(R Z1825 u164 164),Z2696,Z3968⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4050,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1354,(R (R Z2142 u58 58) u170 170),(R Z2909 u128 128)⟩,⟨⟨Z527,Z4114,Z527,Z527⟩,Z1488,Z2329,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z849,(R u1 Z1647 1),Z2630,Z3906⟩,⟨(R u6 Z1077 6),(R Z1874 u5 5),Z2755,Z3984⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4066,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1383,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z579,Z4130,Z579,Z579⟩,Z1519,(R Z2379 u112 112),(R u64 Z3277 64)⟩,⟨Z900,Z1727,Z2656,Z3932⟩,⟨(R u71 Z1142 71),(R u6 Z1925 6),Z2790,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2800⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4071,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1388,Z2223,(R u57 Z3000 57)⟩,⟨⟨Z616,Z4135,Z616,Z616⟩,Z1532,Z2388,(R u64 Z3282 64)⟩,⟨Z916,Z1741,Z2661,Z3937⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4023,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1207,(R u71 Z2000 71),Z2837⟩,⟨⟨Z451,Z4087,Z451,Z451⟩,Z1412,Z2239,(R u122 Z3093 122)⟩,⟨⟨(R u70 Z676 70),Z4151,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1570,(R u64 Z2438 64),Z3376⟩,⟨Z951,Z1780,Z2684,Z3957⟩⟩,⟨⟨⟨Z190,Z4039,Z190,Z190⟩,(R u122 Z1314 122),(R u57 Z2072 57),Z2857⟩,⟨⟨Z503,Z4103,Z503,Z503⟩,Z1462,(R Z2275 u112 112),(R u122 Z3201 122)⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,Z1616,(R (R Z2566 u58 58) u178 178),Z3663⟩,⟨Z1034,Z1837,(R Z2722 u181 181),Z3973⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4055 u112 112),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1372 u89 89) u123 123),(R Z2165 u105 105),(R u57 Z2922 57)⟩,⟨⟨Z555,Z4119,Z555,Z555⟩,Z1505,Z2341,(R u64 Z3266 64)⟩,⟨Z866,(R (R Z1687 u105 105) u113 113),(R (R Z2644 u113 113) u123 123),Z3916⟩,⟨(R u70 Z1095 70),Z1884,Z2765,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R u70 Z1950 70),Z2806⟩,⟨⟨(R u65 Z396 65),Z4075,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1393,Z2227,(R u57 Z3010 57)⟩,⟨⟨Z625,Z4139,Z625,Z625⟩,Z1538,Z2393,Z3317⟩,⟨Z928,Z1745,Z2665,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4027,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1214,Z2005,Z2841⟩,⟨⟨Z463,Z4091,Z463,Z463⟩,Z1416,Z2243,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z706 7),Z4155,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1575,(R u57 Z2493 57),Z3385⟩,⟨Z981,Z1789,Z2689,Z3961⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4043,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1330,(R u57 Z2080 57),Z2886⟩,⟨⟨Z510,Z4107,Z510,Z510⟩,(R Z1478 u125 125),Z2311,Z3211⟩,⟨Z792,Z1627,(R Z2590 u113 113),Z3854⟩,⟨Z1041,Z1846,(R (R Z2747 u113 113) u125 125),Z3977⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4059,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1376,(R Z2194 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z564,Z4123,Z564,Z564⟩,Z1511,Z2361,(R u64 Z3270 64)⟩,⟨Z882,Z1704,Z2649,(R Z3923 u112 112)⟩,⟨(R u70 Z1102 70),Z1892,Z2777,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1191,(R u7 Z1976 7),Z2819⟩,⟨⟨Z421,Z4079,Z421,Z421⟩,Z1404,Z2231,(R u57 Z3014 57)⟩,⟨⟨(R u6 Z650 6),(R Z4143 u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1561,Z2421,Z3321⟩,⟨Z935,Z1760,Z2676,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4031,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1229 57),Z2040,Z2846⟩,⟨⟨Z474,Z4095,Z474,Z474⟩,Z1421,Z2257,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z721 71),Z4159,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1581,(R u57 Z2503 57),Z3500⟩,⟨Z1001,Z1799,Z2693,Z3965⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4047,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1347 u155 155),(R (R Z2138 u58 58) u170 170),(R Z2906 u128 128)⟩,⟨⟨Z521,Z4111,Z521,Z521⟩,Z1482,(R (R Z2325 u105 105) u125 125),Z3257⟩,⟨(R u65 Z830 65),(R Z1637 u128 128),(R Z2618 u179 179),Z3898⟩,⟨(R Z1051 u69 69),Z1850,(R (R Z2752 u113 113) u125 125),Z3981⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4063,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1380,Z2203,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z576,Z4127,Z576,Z576⟩,Z1516,Z2372,(R u64 Z3274 64)⟩,⟨Z896,Z1720,Z2653,Z3927⟩,⟨(R u7 Z1116 7),(R u6 Z1912 6),Z2783,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4019,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1198,(R u71 Z1993 71),Z2833⟩,⟨⟨Z437,Z4083,Z437,Z437⟩,Z1408,Z2235,(R u64 Z3058 64)⟩,⟨⟨(R u70 Z668 70),Z4147,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1565,Z2427,Z3355⟩,⟨Z945,Z1774,Z2680,Z3953⟩⟩,⟨⟨⟨Z163,Z4035,Z163,Z163⟩,(R (R Z1292 u58 58) u154 154),(R Z2061 u112 112),Z2853⟩,⟨⟨Z487,Z4099,Z487,Z487⟩,(R Z1450 u157 157),Z2265,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z729 71),Z4163,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1587,Z2560,Z3613⟩,⟨Z1017,Z1828,Z2697,Z3969⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4051,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1356,(R (R Z2143 u58 58) u170 170),(R Z2910 u128 128)⟩,⟨⟨(R Z550 u140 140),(R Z4115 u112 112),(R Z550 u140 140),(R Z550 u140 140)⟩,Z1493,Z2330,(R (R Z3261 u125 125) u128 128)⟩,⟨Z854,(R Z1661 u161 161),Z2639,Z3908⟩,⟨(R u70 Z1086 70),(R Z1876 u5 5),Z2758,Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4067,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1384,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z580,Z4131,Z580,Z580⟩,Z1520,(R Z2381 u112 112),(R u64 Z3278 64)⟩,⟨Z902,Z1730,Z2657,Z3933⟩,⟨(R u71 Z1144 71),(R u70 Z1935 70),Z2791,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2801⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4072,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1389,Z2224,(R u57 Z3001 57)⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,Z1533,Z2389,(R u64 Z3283 64)⟩,⟨Z924,Z1742,Z2662,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4024 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,(R u71 Z2002 71),Z2838⟩,⟨⟨Z453,Z4088,Z453,Z453⟩,Z1413,Z2240,(R u122 Z3094 122)⟩,⟨⟨(R u70 Z677 70),Z4152,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1571,(R u64 Z2443 64),Z3380⟩,⟨(R Z973 u148 148),Z1783,Z2685,Z3958⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4040 u112 112),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u122 Z1315 122),(R u57 Z2074 57),Z2858⟩,⟨⟨Z504,Z4104,Z504,Z504⟩,Z1468,Z2276,(R u122 Z3202 122)⟩,⟨Z777,Z1618,(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨Z1035,Z1839,(R Z2726 u181 181),Z3974⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4056,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1373 u123 123),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z558,Z4120,Z558,Z558⟩,Z1508,Z2342,(R u64 Z3267 64)⟩,⟨Z872,Z1693,(R (R Z2646 u113 113) u123 123),Z3918⟩,⟨(R u70 Z1097 70),Z1886,Z2766,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,(R u70 Z1951 70),Z2807⟩,⟨⟨(R u65 Z399 65),Z4076,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1394,Z2228,(R u57 Z3011 57)⟩,⟨⟨(R Z627 u69 69),(R Z4140 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1541,Z2394,Z3318⟩,⟨Z929,Z1746,Z2667,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4028,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1220 57),Z2011,Z2843⟩,⟨⟨Z469,Z4092,Z469,Z469⟩,Z1418,Z2251,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z714 71),Z4156,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1576,(R u57 Z2496 57),Z3390⟩,⟨Z998,Z1794,Z2690,Z3962⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4044,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1344 u155 155),Z2117,Z2889⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,(R (R Z1479 u89 89) u125 125),Z2317,(R u64 Z3219 64)⟩,⟨(R Z814 u145 145),Z1634,Z2594,Z3866⟩,⟨Z1043,Z1847,(R (R Z2748 u113 113) u125 125),Z3978⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4060,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1377,(R Z2195 u171 171),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z566,(R Z4124 u112 112),Z566,Z566⟩,Z1512,Z2362,(R u64 Z3271 64)⟩,⟨Z884,Z1705,Z2650,(R Z3924 u112 112)⟩,⟨(R u70 Z1103 70),Z1895,Z2780,Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,(R u7 Z1978 7),Z2821⟩,⟨⟨Z424,Z4080,Z424,Z424⟩,Z1405,Z2232,(R u57 Z3015 57)⟩,⟨⟨(R u70 Z661 70),(R Z4144 u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1562,Z2422,Z3328⟩,⟨Z937,Z1763,Z2677,Z3950⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,Z1269,Z2043,Z2847⟩,⟨⟨Z477,Z4096,Z477,Z477⟩,Z1423,Z2258,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z723 71),Z4160,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1584,(R u57 Z2505 57),Z3545⟩,⟨Z1002,(R Z1820 u164 164),Z2694,Z3966⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4048,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1348 u155 155),(R (R Z2140 u58 58) u170 170),(R Z2907 u128 128)⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1485,(R (R Z2327 u105 105) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1638 u128 128),(R Z2620 u179 179),Z3902⟩,⟨(R Z1053 u69 69),Z1851,Z2753,Z3982⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4064,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1381,Z2205,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z577,Z4128,Z577,Z577⟩,Z1517,Z2374,(R u64 Z3275 64)⟩,⟨Z897,Z1721,Z2654,Z3928⟩,⟨(R u7 Z1127 7),(R u6 Z1915 6),Z2787,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4020,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1200,(R u71 Z1994 71),Z2834⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,Z1409,Z2236,(R u64 Z3059 64)⟩,⟨⟨(R u70 Z670 70),Z4148,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1566,(R Z2430 u112 112),Z3372⟩,⟨Z947,Z1775,Z2681,Z3954⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,(R (R Z1293 u58 58) u154 154),(R Z2063 u112 112),Z2854⟩,⟨⟨Z490,Z4100,Z490,Z490⟩,(R Z1451 u157 157),Z2269,Z3158⟩,⟨⟨(R u71 Z730 71),Z4164,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u64 Z1607 64),(R (R Z2562 u58 58) u178 178),Z3644⟩,⟨Z1019,Z1830,Z2699,Z3970⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4052,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1365,(R u122 Z2160 122),(R Z2911 u128 128)⟩,⟨⟨(R Z551 u140 140),Z4116,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1494,Z2332,(R (R Z3262 u123 123) u128 128)⟩,⟨Z858,(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123),Z3910⟩,⟨(R u70 Z1089 70),Z1880,Z2759,Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4068,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1385,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z607,(R Z4132 u112 112),Z607,Z607⟩,Z1522,Z2382,(R u64 Z3279 64)⟩,⟨Z905,Z1731,Z2658,Z3934⟩,⟨(R u71 Z1146 71),(R u70 Z1938 70),Z2792,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1155 71),(R u70 Z1947 70),Z2804⟩,⟨⟨Z368,Z4073,Z368,Z368⟩,Z1390,Z2225,(R u57 Z3002 57)⟩,⟨⟨Z619,Z4137,Z619,Z619⟩,Z1534,Z2390,(R u64 Z3284 64)⟩,⟨Z925,Z1743,Z2663,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4025,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,(R u71 Z2003 71),Z2839⟩,⟨⟨Z459,Z4089,Z459,Z459⟩,Z1414,Z2241,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u70 Z679 70),Z4153,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1572,(R u64 Z2449 64),Z3382⟩,⟨(R Z975 u148 148),Z1784,Z2686,Z3959⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4041,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1316 u89 89),(R u57 Z2076 57),Z2859⟩,⟨⟨Z506,(R Z4105 u112 112),Z506,Z506⟩,(R (R Z1476 u89 89) u125 125),Z2304,(R u122 Z3203 122)⟩,⟨(R Z787 u112 112),Z1621,(R u122 Z2581 122),Z3817⟩,⟨Z1037,Z1841,Z2730,Z3975⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4057,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1374 u89 89) u123 123),(R Z2191 u171 171),(R u57 Z2927 57)⟩,⟨⟨Z559,Z4121,Z559,Z559⟩,Z1509,Z2346,(R u64 Z3268 64)⟩,⟨Z873,Z1696,Z2647,Z3920⟩,⟨(R u70 Z1099 70),Z1889,Z2770,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,Z1952,Z2811⟩,⟨⟨(R u65 Z405 65),Z4077,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1395,Z2229,(R u57 Z3012 57)⟩,⟨⟨(R Z628 u69 69),(R Z4141 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1547,Z2419,Z3319⟩,⟨Z931,Z1752,Z2674,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4029,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1223 57),Z2028,Z2844⟩,⟨⟨Z472,Z4093,Z472,Z472⟩,Z1419,Z2252,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z717 71),Z4157,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1578,(R u57 Z2497 57),Z3417⟩,⟨Z999,Z1795,Z2691,(R Z3963 u112 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4045,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1345 u155 155),Z2124,Z2892⟩,⟨⟨Z516,Z4109,Z516,Z516⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3228⟩,⟨(R u65 Z821 65),(R Z1635 u128 128),(R Z2615 u179 179),Z3868⟩,⟨Z1045,Z1848,(R Z2750 u125 125),Z3979⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4061,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1378,(R Z2196 u171 171),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z574,Z4125,Z574,Z574⟩,Z1513,Z2363,(R u64 Z3272 64)⟩,⟨Z894,Z1707,Z2651,Z3925⟩,⟨Z1105,(R Z1900 u69 69),Z2781,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4017,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1194,(R u71 Z1988 71),Z2823⟩,⟨⟨Z431,Z4081,Z431,Z431⟩,Z1406,Z2233,Z3052⟩,⟨⟨(R u70 Z664 70),(R Z4145 u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1563,Z2424,Z3352⟩,⟨Z939,Z1768,Z2678,Z3951⟩⟩,⟨⟨⟨Z161,Z4033,Z161,Z161⟩,Z1283,Z2049,Z2849⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,Z1427,Z2259,(R u57 Z3122 57)⟩,⟨⟨(R u71 Z726 71),Z4161,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1585,Z2541,Z3548⟩,⟨Z1003,(R Z1823 u164 164),Z2695,Z3967⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4049,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1353,(R (R Z2141 u58 58) u170 170),Z2908⟩,⟨⟨Z526,Z4113,Z526,Z526⟩,Z1487,(R (R Z2328 u105 105) u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z845,(R Z1639 u128 128),Z2627,Z3904⟩,⟨Z1057,Z1852,Z2754,Z3983⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1382,Z2214,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z578,Z4129,Z578,Z578⟩,Z1518,(R Z2377 u112 112),(R u64 Z3276 64)⟩,⟨Z898,Z1725,Z2655,Z3930⟩,⟨(R u71 Z1139 71),(R u6 Z1923 6),Z2788,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4021,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1202,(R u71 Z1997 71),Z2835⟩,⟨⟨Z443,Z4085,Z443,Z443⟩,Z1410,Z2237,(R (R Z3076 u58 58) u188 188)⟩,⟨⟨(R u70 Z673 70),Z4149,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1567,(R Z2432 u112 112),Z3373⟩,⟨Z949,Z1777,Z2682,Z3955⟩⟩,⟨⟨⟨Z188,Z4037,Z188,Z188⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2067 57),Z2855⟩,⟨⟨Z493,Z4101,Z493,Z493⟩,Z1456,(R Z2270 u112 112),(R u64 Z3172 64)⟩,⟨⟨(R u71 Z732 71),Z4165,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1614,(R (R Z2563 u58 58) u178 178),Z3651⟩,⟨Z1022,Z1833,Z2700,Z3971⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4053,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1370 u89 89) u123 123),Z2161,(R u57 Z2920 57)⟩,⟨⟨(R Z552 u140 140),Z4117,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1499,Z2335,(R (R Z3263 u123 123) u125 125)⟩,⟨Z860,(R u65 Z1673 65),(R (R Z2642 u113 113) u123 123),Z3912⟩,⟨(R u70 Z1091 70),Z1881,Z2760,Z3987⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4069 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1386,(R Z2221 u123 123),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z609,Z4133,Z609,Z609⟩,Z1523,Z2383,(R u64 Z3280 64)⟩,⟨Z907,Z1733,Z2659,Z3935⟩,⟨(R u71 Z1148 71),(R u70 Z1940 70),Z2793,Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461013 ok2461013)
