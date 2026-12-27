import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466154191170060422) (lf 15504007331)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (lf 101717107957911) (lf 7449862223) (lf 61030076604459)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 66526426882073) (lf 17248936145)) (node (node (lf 15235080355) (lf 119858042454056) (lf 15235080355) (lf 15235080355)) (lf 96718788228421268288241696) (lf 16980353229) (lf 1153060609606910140))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 1062977070777794724)) (node (node (lf 100615582834835) (lf 3506535) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 12396576851988690042896) (lf 68726792478821)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 139101174472861) (lf 16711950553) (lf 2056419)) (node (node (lf 56628003266595) (lf 15704342580) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545776) (lf 123710025195727) (lf 1148555359906676926))) (node (node (node (lf 1679517) (lf 3506487) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 129206509461699) (lf 66527500755045)) (node (node (lf 84628054252200188107210772) (lf 3539321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184567) (lf 14564352197) (lf 16980484269)) (node (node (lf 12819095703) (lf 10201735192) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 1558296054712582170) (lf 141303956185305)) (node (node (lf 8486285992611741450374) (lf 105565599039546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 8265145767599913156766) (lf 17249067257))) (node (node (node (lf 1319057) (lf 3408201) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 13758980293) (lf 136904835915977)) (node (node (lf 50029859676187) (lf 1089543) (lf 50029859676187) (lf 50029859676187)) (lf 105016045559963) (lf 12617996333166656798742) (lf 16040911023)) (node (node (lf 123708011454623) (lf 10200973336) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866543) (lf 68725987057755) (lf 16846250203)) (node (node (lf 8560118009301034123400) (lf 136352327729216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 123709890961617) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 123159932829786) (lf 7315234859) (lf 7315234859)) (lf 57729796874311) (lf 6778560549)) (node (node (lf 10268876947) (lf 3178845) (lf 10268876947) (lf 10268876947)) (lf 855785096552530086) (lf 14966989007) (lf 131407546245323)) (node (node (lf 6241361947) (lf 16643981317) (lf 6241361947) (lf 6241361947)) (lf 68723570860085) (lf 66526426767385) (lf 17248919761)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 106115691421873) (lf 53332690034775) (lf 2089087))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769480) (lf 1612345848116068390)) (node (node (lf 118209782161559) (lf 3457387) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542185) (lf 15101206733) (lf 16980484331)) (node (node (lf 6375612447) (lf 14362402902) (lf 6375612447) (lf 6375612447)) (lf 1135011022429847708) (lf 16711884953) (lf 1859763)) (node (node (lf 88859811084653856798556166) (lf 102266795671606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 140202833862871) (lf 70927023841345))) (node (node (node (lf 1302663) (lf 3473723) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 1053955576194228418) (lf 66527500754985)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184553) (lf 14832836757) (lf 69826438324327)) (node (node (lf 1318945) (lf 13422362641) (lf 1318945) (lf 1318945)) (lf 106115691405495) (lf 138003542139035) (lf 140754200363224)) (node (node (lf 89464347826474012186542088) (lf 125356808634426) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13758931139) (lf 9371950412022486253726) (lf 17249050873))) (node (node (node (lf 1543675923) (lf 3440975) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 14832771277) (lf 15638241449)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276715) (lf 122609976533143) (lf 140203773485263)) (node (node (lf 7084274890716363292816) (lf 109961363914776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084410014100092207262) (lf 139103322218715) (lf 2072701)) (node (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 9445746397716005191888) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 3473689) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 138553095848026) (lf 4094009381) (lf 4094009381)) (lf 99135754527527676485877768) (lf 125909316706469)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 16040714443) (lf 129207851638955)) (node (node (lf 10537361557) (lf 17046741118) (lf 10537361557) (lf 10537361557)) (lf 68723839311917) (lf 14564384921) (lf 17248886961)) (node (node (lf 774711505958748292) (lf 12482723892) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197744825) (lf 53332690001951) (lf 14093889002892771967038))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 58829979639883) (lf 131407277777063)) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119913) (lf 1794259) (lf 130307900350669)) (node (node (lf 86441664369572614550798358) (lf 15301927012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244527) (lf 9150593986187843141784) (lf 991333)) (node (node (lf 127004935774371) (lf 119858981978166) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 122610245099727) (lf 70926889590881))) (node (node (node (lf 1695903) (lf 3408193) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 5436448843) (lf 66527500509225)) (node (node (lf 101715094446217) (lf 3359103) (lf 101715094446217) (lf 101715094446217)) (lf 1116998273120780456) (lf 120960776290452) (lf 69826438324271)) (node (node (lf 35736342732825) (lf 15301640209) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372719) (lf 9224371956933029675210) (lf 1153058409375531192)) (node (node (lf 101716168335525) (lf 139650460008506) (lf 101716168335525) (lf 101716168335525)) (lf 125907840344261) (lf 106390194929471084095471648) (lf 17249050817))) (node (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 15906611405) (lf 16712016073)) (node (node (lf 102814874558611) (lf 12214902838) (lf 102814874558611) (lf 102814874558611)) (lf 7010609527555859234970) (lf 999917878962077846) (lf 9372022478413690945710)) (node (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (lf 9371810785588483047582) (lf 14832853149) (lf 141304224768221)) (node (node (lf 129204361732267) (lf 128656283091016) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 9445746397715736690848) (lf 3383707)))) (node (node (node (node (lf 565253) (lf 3522845) (lf 565253) (lf 565253)) (node (lf 11611234469) (lf 128657893703776) (lf 11611234469) (lf 11611234469)) (lf 128107668906183) (lf 1062977070778040516)) (node (node (lf 47832447000599) (lf 3359079) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 8781650092566125297862) (lf 9224444023324234301610)) (node (node (lf 12684894365) (lf 11275395112) (lf 12684894365) (lf 12684894365)) (lf 139101174472891) (lf 136903762043081) (lf 1071986469257216176)) (node (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 52232909938719) (lf 1153061709118554334))) (node (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 120410282221763) (lf 1044962122311188646)) (node (node (lf 7896026205551422750854) (lf 3424633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023577) (lf 14430134467) (lf 16980484325)) (node (node (lf 14966595743) (lf 16644104312) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 52232909840411) (lf 827445)) (node (node (lf 127005338427555) (lf 128655075131446) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 140202699612319) (lf 141304359002361))) (node (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (lf 106114751766697) (lf 6241787981) (lf 128108608659625)) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414164371881812010) (lf 1761367) (lf 16040943823)) (node (node (lf 87045020344130017658339344) (lf 16644186232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117023) (lf 9224362949183415074970) (lf 16980598971)) (node (node (lf 128105521160357) (lf 123158187999296) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 123710025212065) (lf 141303956119745))) (node (node (node (lf 14161207443) (lf 3473751) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 5436465223) (lf 9150634525732254580904)) (node (node (lf 120407194820755) (lf 14362001413) (lf 120407194820755) (lf 120407194820755)) (lf 9224218816401005428890) (lf 66526963769431) (lf 16040960177)) (node (node (lf 12013838499) (lf 100066832859176) (lf 12013838499) (lf 12013838499)) (lf 70922862583841) (lf 16980386013) (lf 141304224653501)) (node (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 127008023044291) (lf 15369789635) (lf 3326221))))) (node (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489772093574) (lf 15772442819)) (node (node (lf 29138736029715) (lf 3440987) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091751) (lf 100949364644900102929465414) (lf 1630363545496281162)) (node (node (lf 981886983818403986) (lf 15301910628) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026781) (lf 66526963769417) (lf 17248936113)) (node (node (lf 12013887651) (lf 123156577386536) (lf 12013887651) (lf 12013887651)) (lf 96718788228421268019740704) (lf 16980353181) (lf 1153060609606779068))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 128658162139236) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 1892455)) (node (node (lf 118207768879251) (lf 3539303) (lf 118207768879251) (lf 118207768879251)) (lf 31339772715033) (lf 12396644407632502292496) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 12886007872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864795044787617948) (lf 15101272217) (lf 2056403)) (node (node (lf 56628540137507) (lf 16643981364) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595480224) (lf 140202833862875) (lf 2105473))) (node (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 129207314800843) (lf 57731273498697)) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107875993) (lf 14832787653) (lf 139104127590605)) (node (node (lf 14966579351) (lf 426001) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 1558297154224209946) (lf 141303956185273)) (node (node (lf 8486322024707362447494) (lf 109963645616186) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530236715075) (lf 9371954918371161194654) (lf 141304358969537))) (node (node (node (lf 1450129) (lf 3424585) (lf 1450129) (lf 1450129)) (lf 12550856883) (lf 14832738507) (lf 136904835915945)) (node (node (lf 50031738724379) (lf 1106053) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648939) (lf 1540282755446259734) (lf 17114718415)) (node (node (lf 123705863938201) (lf 100065759117336) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866527) (lf 53332555816989) (lf 16846250171)) (node (node (lf 8560118009301034107016) (lf 138551351017536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687899719) (lf 141302345474257) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 125358956118106) (lf 3288703013) (lf 3288703013)) (lf 57729796874249) (lf 128108474425541)) (node (node (lf 10537312403) (lf 3318163) (lf 10537312403) (lf 10537312403)) (lf 855785096552530070) (lf 16040730831) (lf 131407546245291)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 35738221977645) (lf 15101272279) (lf 17248919729)) (node (node (lf 125905424130211) (lf 138549740404776) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421857) (lf 69825498701915) (lf 1720445434923434078))) (node (node (node (lf 1122439) (lf 3178801) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443753096) (lf 13208364209916567142438)) (node (node (lf 100615985488019) (lf 3342701) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542169) (lf 15101206729) (lf 15906726093)) (node (node (lf 2080595991) (lf 14630838362) (lf 2080595991) (lf 2080595991)) (lf 1135012671898615964) (lf 136904298930377) (lf 1728691)) (node (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4765294659) (lf 123710025162911) (lf 70927023808609))) (node (node (node (lf 1433735) (lf 3522875) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 101715094462613) (lf 3441021) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184537) (lf 14564237461) (lf 61030076833871)) (node (node (lf 35736342749209) (lf 14362001425) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 122610245066955) (lf 140754200363192)) (node (node (lf 89464347826477860678582280) (lf 126456320278586) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311491) (lf 1843297) (lf 141304224751841))) (node (node (node (lf 1812127763) (lf 3457359) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 15906513101) (lf 136904835899593)) (node (node (lf 87421711769747) (lf 11275378728) (lf 87421711769747) (lf 87421711769747)) (lf 105015911276699) (lf 999917878962176198) (lf 140203773485231)) (node (node (lf 8264866511433774596240) (lf 117657945423896) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588751548590) (lf 123709890977949) (lf 8389500989)) (node (node (lf 58827831861283) (lf 123158724870216) (lf 58827831861283) (lf 58827831861283)) (lf 98531217821735768159698950) (lf 8302034753247350751392) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3490073) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 139652607492186) (lf 7315234853) (lf 7315234853)) (lf 99135754527527676485861384) (lf 130307766132933)) (node (node (lf 47830433718291) (lf 3440993) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 14966972615) (lf 9224444023324234498250)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 68723839311901) (lf 123709622509769) (lf 15638077617)) (node (node (lf 1026913085091496068) (lf 12885426228) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115691323553) (lf 69825498701903) (lf 1720444884026638398))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 138555109113976) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279119897) (lf 1728707) (lf 130307900350637)) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 1794139) (lf 991285)) (node (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (lf 15235326147) (lf 140202699612375) (lf 70926889590849))) (node (node (node (lf 1695919) (lf 3440961) (lf 1695919) (lf 1695919)) (lf 11215841098488869093392) (lf 5167996997) (lf 15638257893)) (node (node (lf 119307280490633) (lf 3383707) (lf 119307280490633) (lf 119307280490633)) (lf 1116994424628641944) (lf 118761350267028) (lf 13503516619794991923246)) (node (node (lf 53328528777241) (lf 15302008932) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 8191345281055680184474) (lf 17114833147)) (node (node (lf 101716705222823) (lf 109964048269376) (lf 101716705222823) (lf 101716705222823)) (lf 15369576645) (lf 106390194929471083827036192) (lf 141304224555201))) (node (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 8707854109071898132676) (lf 16712016041)) (node (node (lf 120407060603027) (lf 12483338298) (lf 120407060603027) (lf 120407060603027)) (lf 9224227824150620029098) (lf 999917328870719638) (lf 16040960233)) (node (node (lf 2617548835) (lf 136349643374616) (lf 2617548835) (lf 2617548835)) (lf 9371806279240076607646) (lf 139103053766861) (lf 141304224768189)) (node (node (lf 102815948431523) (lf 136352864600136) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 9445746396616225063072) (lf 3178765)))) (node (node (node (node (lf 1122437) (lf 3408159) (lf 1122437) (lf 1122437)) (node (lf 12684992683) (lf 136354475212896) (lf 12684992683) (lf 12684992683)) (lf 119310502125705) (lf 1062977070778040484)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 1712209) (lf 9224435015574619766954)) (node (node (lf 14832378013) (lf 425991) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 119311441666201) (lf 1153052362329948336)) (node (node (lf 56627600613411) (lf 15033172020) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728441) (lf 69825364418591) (lf 1153061709118554302))) (node (node (node (lf 7379454313395251101828) (lf 3408183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 14430134419) (lf 15906676941)) (node (node (lf 10671579287) (lf 16912449543) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 1558297154291458122) (lf 2039929)) (node (node (lf 127005875298467) (lf 136351656640566) (lf 127005875298467) (lf 127005875298467)) (lf 14161633475) (lf 140202699579599) (lf 17249067261))) (node (node (node (lf 401425) (lf 3195205) (lf 401425) (lf 401425)) (lf 11879686313) (lf 7315529805) (lf 16712016103)) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371881811994) (lf 1540282755513507910) (lf 16040943791)) (node (node (lf 87046200935750735069642768) (lf 16912449553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105015911309487) (lf 9224371956382669815962) (lf 17114816747)) (node (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47833655337027) (lf 123710025179345) (lf 17248821441))) (node (node (node (lf 12013756563) (lf 3490135) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 6376005711) (lf 1925227)) (node (node (lf 120409073901723) (lf 14362386518) (lf 120409073901723) (lf 120409073901723)) (lf 9224227823600260169882) (lf 53332287348761) (lf 17248936169)) (node (node (lf 15235063971) (lf 105564391079976) (lf 15235063971) (lf 15235063971)) (lf 70922862469153) (lf 15101304989) (lf 141304224522429)) (node (node (lf 129204361715875) (lf 123159664394326) (lf 129204361715875) (lf 129204361715875)) (lf 127008023109831) (lf 15369789603) (lf 3162383))))) (node (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 1053944579064422562) (lf 138552827412566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8486466157489704943750) (lf 15772442787)) (node (node (lf 29139004465171) (lf 3490139) (lf 29139004465171) (lf 29139004465171)) (lf 101717107859607) (lf 14027448523) (lf 1630363545496281130)) (node (node (lf 1286173) (lf 15436128358) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 53332287234073) (lf 17248919785)) (node (node (lf 15235113123) (lf 125355600674856) (lf 15235113123) (lf 15235113123)) (lf 96718788228420168508112928) (lf 9298167940976811278492) (lf 1139548160517701820))) (node (node (node (lf 188423) (lf 3424553) (lf 188423) (lf 188423)) (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 119310502109321) (lf 1612349146718330950)) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136297) (lf 15101206735) (lf 13429788191944442740780)) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (lf 1135012671898730668) (lf 16711885001) (lf 2056371)) (node (node (lf 56628540203047) (lf 16912449588) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933327044768) (lf 123710025195679) (lf 70927023841401))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297257) (lf 14161584277) (lf 139104127590573)) (node (node (lf 14966841503) (lf 1187892) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 138003676373211) (lf 141303956054201)) (node (node (lf 8486322024707295297670) (lf 117660227125306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11953940561512599404548) (lf 9371954918371161129118) (lf 17249067233))) (node (node (node (lf 1712273) (lf 3457353) (lf 1712273) (lf 1712273)) (lf 12282388643) (lf 15906480331) (lf 16712016101)) (node (node (lf 50031738740763) (lf 1089553) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 122610110881991) (lf 17114718383)) (node (node (lf 123708011454621) (lf 102264782405656) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833775) (lf 12839492372788972978204) (lf 16846119099)) (node (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 47834057990211) (lf 123709890896033) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1597575) (lf 1597575)) (node (lf 4094042157) (lf 126458467762266) (lf 4094042157) (lf 4094042157)) (lf 99135754491495030974873608) (lf 128108474425509)) (node (node (lf 10537345173) (lf 3342687) (lf 10537345173) (lf 10537345173)) (lf 828762948696850582) (lf 13893198023) (lf 131407411962027)) (node (node (lf 85837127663781805736280084) (lf 16912449541) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 14564384969) (lf 15906513073)) (node (node (lf 125905692565667) (lf 139649252048936) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 53332690001999) (lf 1720445434923434046))) (node (node (node (lf 1237127) (lf 3211569) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 138553901154406) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023605) (lf 8265082710607389065360) (lf 15906726061)) (node (node (lf 4228112411) (lf 15033491552) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 136904298930329) (lf 137454121795762)) (node (node (lf 96218610196643) (lf 109963377180726) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 140202833862863) (lf 70927023808577))) (node (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 1053962173398212802) (lf 66527500738601)) (node (node (lf 101715094462601) (lf 3506557) (lf 101715094462601) (lf 101715094462601)) (lf 136901614182553) (lf 14832672917) (lf 61030076833839)) (node (node (lf 53328528793625) (lf 14630920282) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 122610245001371) (lf 140754200232120)) (node (node (lf 89464347826477860678565896) (lf 136351925076026) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369543875) (lf 106390194929471084095537232) (lf 141304224751809))) (node (node (node (lf 1234000593027235859) (lf 3490127) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 837769598262853778) (lf 14832738501) (lf 136904835899561)) (node (node (lf 102815008792731) (lf 425989) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 999917878962176150) (lf 140203773452495)) (node (node (lf 8265006124671624773776) (lf 123155503644696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588751548574) (lf 14832853197) (lf 8389369917)) (node (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118210990497987) (lf 9445746397716005191840) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3522841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315365933) (lf 125359358771296) (lf 7315365933) (lf 7315365933)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 30238650343447) (lf 3490145) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 16040714439) (lf 9224444023324234498218)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 106115557187757) (lf 136904298930391) (lf 1153052362330144976)) (node (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 141300197744801) (lf 69825498701855) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468967) (lf 139654620758136) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 1071984270166999238)) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953443865) (lf 1728659) (lf 139104127639757)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 52233044189259) (lf 1024101)) (node (node (lf 127005338443943) (lf 125356540198966) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 122610245099679) (lf 70926889394241))) (node (node (node (lf 927837191354318982) (lf 3506497) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702697) (lf 7315497035) (lf 136904835916005)) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120665752) (lf 120960373522580) (lf 16040943847)) (node (node (lf 53330676293661) (lf 15435874321) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117047) (lf 9224371956933029675162) (lf 16980599019)) (node (node (lf 101716705222821) (lf 117660629778496) (lf 101716705222821) (lf 101716705222821)) (lf 15369609413) (lf 106390194929469984315408416) (lf 17249018081))) (node (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861798) (lf 1695823) (lf 15638012073)) (node (node (lf 120409073885339) (lf 12885991488) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029082) (lf 1777753) (lf 17248936173)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 139103053766813) (lf 139105067049149)) (node (node (lf 129204227498147) (lf 138551887888456) (lf 129204227498147) (lf 129204227498147)) (lf 118211393151171) (lf 15504023779) (lf 3195149)))) (node (node (node (node (lf 1220741) (lf 3277089) (lf 1220741) (lf 1220741)) (node (lf 15906218155) (lf 138553498501216) (lf 15906218155) (lf 15906218155)) (lf 119311039013061) (lf 1044961022799544484)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 53331750412361) (lf 9224444022773874507946)) (node (node (lf 12684861589) (lf 1105972) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 136903762043033) (lf 1153052362061512880)) (node (node (lf 56628003282983) (lf 15301640244) (lf 56628003282983) (lf 56628003282983)) (lf 106115557105825) (lf 105784551419033653416149022) (lf 1153061709118423230))) (node (node (node (lf 9887797121271134814212) (lf 3424567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 129207314784459) (lf 1071983720075411622)) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719529) (lf 14698569923) (lf 15906676909)) (node (node (lf 12819095707) (lf 16912539772) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 1558297154291458074) (lf 8121032761)) (node (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (lf 15235375299) (lf 140202699579551) (lf 141304359002337))) (node (node (node (lf 663569) (lf 3342663) (lf 663569) (lf 663569)) (lf 12953460909) (lf 7315628109) (lf 15638257865)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414163272302936090) (lf 1540282755513507862) (lf 17114718439)) (node (node (lf 106113677910173) (lf 16912621692) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309471) (lf 1810525) (lf 17114816731)) (node (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56629748359235) (lf 141302345490649) (lf 9482770506747171569856))) (node (node (node (lf 14161240211) (lf 3539287) (lf 14161240211) (lf 14161240211)) (lf 105015777091763) (lf 7449747535) (lf 61030211084331)) (node (node (lf 120409073868947) (lf 14630821978) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 66526426882121) (lf 16040927441)) (node (node (lf 11476983971) (lf 109962437656616) (lf 11476983971) (lf 11476983971)) (lf 96716463925156082222497824) (lf 139103322218701) (lf 139104127525053)) (node (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 7896134315035445444742) (lf 15772475619) (lf 3211535))))) (node (node (node (node (node (lf 1597573) (lf 3424531) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 1876069)) (node (node (lf 29139004497941) (lf 3539291) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 14027448519) (lf 1630363545428901930)) (node (node (lf 2214830107) (lf 15704563818) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 66526963769369) (lf 15906709713)) (node (node (lf 8338730055520019054755) (lf 126455112319016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691421881) (lf 1826911) (lf 1153060608667254972))) (node (node (node (lf 319495) (lf 3457321) (lf 319495) (lf 319495)) (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 8560262138234951729288) (lf 1612349146718330918)) (node (node (lf 118208171548823) (lf 3441003) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136281) (lf 14027432137) (lf 15906726117)) (node (node (lf 2214846491) (lf 14362001415) (lf 2214846491) (lf 2214846491)) (lf 1135012671898730652) (lf 14564270233) (lf 1859795)) (node (node (lf 88858040197222780681601030) (lf 17046683700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602263833815416992) (lf 123710025162959) (lf 70927023841377))) (node (node (node (lf 9961593105864873607174) (lf 3440955) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 84628054252200188107194376) (lf 3391869) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614297241) (lf 14832836805) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 12215001142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 122610379350171) (lf 136904835801273)) (node (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (lf 13490495683) (lf 9371954918370892693662) (lf 17249067201))) (node (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 14027432133) (lf 15638241481)) (node (node (lf 50031738707987) (lf 1187973) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 122610110881943) (lf 140203773485287)) (node (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (lf 140200551833759) (lf 15101305051) (lf 9372081034554964132026)) (node (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 141302345441489) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 7315267629) (lf 136354072559706) (lf 7315267629) (lf 7315267629)) (lf 99135754527523827993837576) (lf 130307497681093)) (node (node (lf 702645114753925252) (lf 3375457) (lf 702645114753925252) (lf 702645114753925252)) (lf 855785096552431766) (lf 14966972619) (lf 131407411765419)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 16711885015) (lf 17248886993)) (node (node (lf 125905692598437) (lf 12214255668) (lf 125905692598437) (lf 125905692598437)) (lf 106115691389105) (lf 69825498701911) (lf 1720445434923302974))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (lf 58829979623499) (lf 131407277777095)) (node (node (lf 118209782145171) (lf 3309935) (lf 118209782145171) (lf 118209782145171)) (lf 31339638497305) (lf 1761491) (lf 139104127639781)) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 136903761928345) (lf 1024121)) (node (node (lf 100616656707747) (lf 117659958689846) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 140202833862815) (lf 70927023611969))) (node (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 1679437) (lf 57731139051561)) (node (node (lf 119309428007063) (lf 3539325) (lf 119309428007063) (lf 119309428007063)) (lf 864792845495894168) (lf 120960776290500) (lf 69826438324303)) (node (node (lf 53330676293663) (lf 15033573472) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 138003676356763) (lf 136904768684216)) (node (node (lf 97318121824421) (lf 138550948364346) (lf 97318121824421) (lf 97318121824421)) (lf 13758963909) (lf 106390194929471084095537184) (lf 17249050849))) (node (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (lf 3557072917) (lf 15906480325) (lf 128108474212521)) (node (node (lf 120407194837147) (lf 1089588) (lf 120407194837147) (lf 120407194837147)) (lf 102816351084699) (lf 972895731106496662) (lf 140203773452463)) (node (node (lf 8265006124671624741008) (lf 125354526933016) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371810785588751483038) (lf 16980353243) (lf 14020102025498287898684)) (node (node (lf 102816082665643) (lf 126457259802696) (lf 102816082665643) (lf 102816082665643)) (lf 118211393167559) (lf 9445746397716005126304) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 126458870415456) (lf 11879686315) (lf 11879686315)) (lf 114912455614601) (lf 130307497435301)) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 16040845519) (lf 8781713157805590528170)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 106115557187741) (lf 123709622509721) (lf 1153052362330144944)) (node (node (lf 1026915284316102788) (lf 14362001460) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115557171377) (lf 69825364451415) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 3506485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 1071984270166999206)) (node (node (lf 7896026202252887867526) (lf 3408249) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524816023593) (lf 14698602707) (lf 139104127639725)) (node (node (lf 12819112095) (lf 16643981319) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 51133398212635) (lf 1024053)) (node (node (lf 127005875314855) (lf 126456051843126) (lf 127005875314855) (lf 127005875314855)) (lf 14161600707) (lf 140202699612367) (lf 70926620958785))) (node (node (node (lf 139273) (lf 3522881) (lf 139273) (lf 139273)) (lf 12953460911) (lf 5436448837) (lf 128108608659657)) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 120960776175764) (lf 17114718443)) (node (node (lf 53330676293657) (lf 16643981329) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117039) (lf 9224371956933029609626) (lf 16980599003)) (node (node (lf 101716168319113) (lf 119859653066816) (lf 101716168319113) (lf 101716168319113)) (lf 8412634141899923931268) (lf 141302345490653) (lf 17249018049))) (node (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (lf 1396149973103861782) (lf 5436465227) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 13422862408) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150619963546) (lf 53332287348809) (lf 16040960209)) (node (node (lf 11476967587) (lf 11274715176) (lf 11476967587) (lf 11476967587)) (lf 35738356162593) (lf 15101305037) (lf 141304224653533)) (node (node (lf 129205167038635) (lf 139651399532616) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 15772459235) (lf 3260685)))) (node (node (node (node (lf 1351813) (lf 3211559) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 139653010145376) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 1062975421309026468)) (node (node (lf 84023517546408279781031942) (lf 3457383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953558553) (lf 53331750395977) (lf 1941613)) (node (node (lf 14832345237) (lf 12214919222) (lf 14832345237) (lf 14832345237)) (lf 139101174472877) (lf 15101272265) (lf 1153051262549885104)) (node (node (lf 56628540153895) (lf 15435874356) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728433) (lf 105785658223678075989245982) (lf 1153061708313116862))) (node (node (node (lf 1417373) (lf 3473719) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 120410416439491) (lf 1908841)) (node (node (lf 84626873552489231146975240) (lf 3506553) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288719513) (lf 14698569875) (lf 16980484301)) (node (node (lf 14966579355) (lf 17046757502) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 12765570287955624935450) (lf 13872528070709319761976)) (node (node (lf 6715398561535624495238) (lf 139650191573046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8338874188302428700867) (lf 9371954918371161194702) (lf 141304359002305))) (node (node (node (lf 1187977) (lf 3375433) (lf 1187977) (lf 1187977)) (lf 12953460905) (lf 14027432139) (lf 15638257833)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 1540279456911376406) (lf 16040911055)) (node (node (lf 123705863954585) (lf 92369177608216) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866551) (lf 53332555817037) (lf 17114816699)) (node (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834058006599) (lf 141302345490641) (lf 3162371))) (node (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 5302214727) (lf 59930564976683)) (node (node (lf 837756402579759250) (lf 15033475168) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 48934106505241) (lf 16040927409)) (node (node (lf 12013854883) (lf 117659019165736) (lf 12013854883) (lf 12013854883)) (lf 96718788228421268288241712) (lf 139103322218653) (lf 1153060609606910172)) (node (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 8486430125394151096454) (lf 15504007363) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fee46187fa97f30ec422449e9941e14944f44bf7803a047435b4bf5803a008426a4bf386be0a425f8c7b917992fbe3e0874897db1b5431a4beb84c61cb25f4c8d7101f22ec4074be78fae2b7a5f2c6650e9d218e45d8862977714345dd484390b2210a348c69105f52f8e03d80fe97c31eec36e8bcc97bf136c3128bdd94ee21e25edc26d0e592f665d0878a97af17dc3b1872c97ab195431b4bd38a121cfa5e8c5f70d4e1a4a5e7c3d909b52f363a987989797199c5974bc98d72019403187c90cca1c7a5e3c4af09d52f1619a878c9787026414f8b9706762f0645c82768fff1ffc0234a498ca61862468c8d114921cfa5dfc6b914b92ef6328873e962b2c542e747e982ae1edc2e787e90e7d225644b8894977712bc5274bb9802203f45c64bb7879a18be30c862f077d2ed60ab8b971767173c5d8c873111d25764ae873712892ebe16380da975b0cb43cd495992b21ccc4a2489f81522b623f5c89f0fd620fc13a4bab8fe6254a346c68d05f52ea628c874e974f055c2e74ba5833e189a5d1c8d7107b22ec41e4ba191ae2e7e45d889c973b17f43494b9b8152036a5ccc6b90c3522e643d889710811fa63f488b8972f026426e4b95858a2dd25a2c7af16892e4e2b7855097230b141464b8f837618e25c6c4490ab52b4619a8ad094bb1d4c52e47fd8ea61ff25c5c7530efd215e46e83810fdf1fbc42b4b898d9218925c3c58f0f152e163af879a97071b2431343c387860f6c2074b8181322dfe197827696fb15741e084d4907320e4469880a8fc723143f148af82aa1fd63fa80468fe71ce44a247e18fe600f23efc7e10fbd1b4e02386d31006222c457432783ce07ac29e853b01c6039c219842f14ad0c96193803f06492dee258855495cf1f445bc8ac70d7e2b9a5bcc7830f02160c35b4b2b89522caa5bbc07701652dd60db81e0958f0c845634b7388d6119c30c4b718dc206e431b4b6f857a0a225b6c57d0d861dfa5b3c465088d2d4e1fd8b5296c72d8c36186c516cd2dae2fa861c96d32d8c36086bf16cf298c0228b6586421e0a5b1c77f0f020c7c5314b61855e00cc0634b5f96be27bc327898696bf190c322897c96bb1d4c3ab8a350b16283a531c57514c52d6e36e863495b3144456c4b598cba18da5abc4ab08512d560d7828c90cb22c44324b538dbe18d25a8c65f0c6d2d3e0dd828c969b08940224b4b83320a325a4c6d715092d1e338874e968b163c5a1c33b0f1d2d062c78b251542136a43bc8bb10ed21ce4698872967f0f8c3124b0d8bee1cb223dc47b1619201644687e7808e1f9c4024b3d86120b6a44cc89911a6217a59dc7290d292ce607e855a966f0ebc1ff4b358ec21cb2599c6bb0089209645d882496630b14339874e965f0f4c30c4b2d8d7e1c7a595c6bb0e3d1ade35f86b696530f8c26d4b27836e18da592c58f0f1d2c8e3ea8b089643125438e4b1f8b762c76376879896370fcc31a4b198fae2c2a58bc78b162b2afc4474ac98f362b243ce4b13848a01523f4c7e911252c462b085ce906720cc4284b0f828a2a42586c47d0f1520ce4648832961719cc3a54813912e204a584c6710e912c1e46b87e9107a09d2316c6c90c592c161e784ce960720e4469884e96031fa445c4aff917222ec42944818f1e12043c64afd867609d257dc72309d9205e462881695f30b043ec8af88fe31fc4468878e95f314843a64af78b5a2bd63a98a7c95e719943a44af1899e1c8c3bf4aef87aa0112413c7eb104d2bb6362804495d70b243a54ae98dba1e6a573c5810efd231e46488c695cb17d432a863495c71f643a44831957e20c2570c50f0e9d2b7e32d874895bb19543a74adb8a1e2b6625784ee95af14643a44ad58eae1552569c7ab15a3162c3c74acf8b0e13b2566c5b509e52b2e3638636957b0b2455e4ac98b7a1b9402a4ac7863e0112562c515152d2b0e1e684ce95830f4c2bc84ce957f234c4684abd84be078255dc8bd0e7d2ae61f08624916714843a448219166208255bc2c10e952ad63eb8ab38a1e1d22558c6650e952abe35c8780955b1efc3bf4aab85821d32433c6550e911fb63f6886695531abc3aa8780954f14943a44aa58d721dfa551c793154321dc45d88d6953f1b243c64a9d87b2189254dc3f3153312bc28684ee952f1f543a44a9591a62262549c1210b0a118c238869a88cb118c2324a91895e143c2764a8f8c3a186c23786bd00892a1e24a8a86951b1bbc24a805495171b5434e4a898f4a1e32543c24900a92a163e0879888cb11943bf4a8386c60d8402a4a818f761e7253fc5fb0e5929f63dd8a7b8dc61e6253cc83f14ef22c444f4a7583460694526ca4d000129ce3dd879a94e3048417a4a6f85ea05142aa4a6d81fa1552535c09904ed29a60cf827494cf17f43964a658c3e1864336819094c715cc0224a61863a1ad252fc6950d3a08a4232804494bb1eec3c04a5b8dae1a523fec7bb0efd1fd63fe87e5807a1f943fa47df8fbe000252cc603088a1a6a52bc001007a1f7c46187f294ab234c41c46b78d82011235ac6b70d6a0112529c4430b6e1542528c3410f19293e1f984ea949b011c3f188c50ff9292e3fe80469493234c45a4a4787660ec43494a45815213ba521c1b70c71290615689aa947f0adc4bc4a3d947a27ec28189e6947b13e427e89ea947728e44d582ad131d28e614d82a11325) (q (ReplayFast.packedGroup 6 0xab44bb4a0992f60ac44c9497992f20a94158898e92f325dc14d8978940f281c5098a090b2e27ea509c58b0b1e27e2503ca1f140e16245094b5d96ba286a5dbc1f10d312e1e50d8561141d2dde2dd85bd00192d2649283b909dd2cde0ff8b76927f1cbc456493d81321382350c9b90d4226d249ccb33008a0f5430f49358486091c0c3493383fe1aac34a49318d561a4a496c053091e24ae34e88e7040124a6024804d0b812496018802d09dd248e0ab85d0923b170c48e4921866a0d044d545c38f1e170c60c491f827e03fa48ec9c1168626a22e1c3410f1d16fe2e180510b7d246602680490b8d245e25986030e5924560a180b4920b22e413c48fb91f62414281850912d924164f5850712d123ee50d89730a0a27ca02fc90511f500ee02f803a9227244c4bc829f12bd244e15a829d12c5241648289fb0a0225b2488c90f0b0a133a487c4d3023e133a483c0af0515241627c850712d523fe45884f9002923f64268561116123ee50d8a0309f625ca47bc99b132e13e44d148f5806200bc31e48f38c3e23960bb88e491e32584163898e91df26d4163896e91d71494474c66b0e9d239e349821d0d39239610c819091c31d945a448df8eae2cda469c7a7170d005647d8014919323d448948c391e2237a45dc90f11a522c647f88c8915b242c4614897922222ea445c9071161221647b88ac910323bc44b487f91d2222a43dc905110921b6481888090d723ac43f486991e621ea426c8fd10d90156473886a80572394434401b803600aa011c8e10045005e00b884c8077006c01d4037803600da01cc01b0071003600680548017002c02a40098012015200ac9290029244e491801491bf247c00a48d3927a0052464c92d0029230e49c8014917724fc00a48b1926a0052456c9250029225e48e80149117245c00a488592660052440c931002921fe48c801490f7248400a486d92560052435c915002921a648980148097012c00a404980920052018c031002900be0178014805700ac00a402380460052426c8df002901360268014805b00b400a403d909a00f2404c84d1011011e44580468ff322b43fc47f7915a1fda414c8c3105101b645d806c90b32324440484591922112425c8d310fd043642c810c90372164425481590b22052401c8971005206644b8884900f225c43d4483916221ac241480390da120a400c869090504c640d8130821b2064086406d900e01b2023c803008d1fe64008046807b1fe401e47f78fee00f25bbc76318412dc62ff8bb68c5f17fc3174a75804e29d25b4c03118212d2625f8bb8966f1f445b448c58ec62312546c5f718792a2e3368aea87d7099460b42538c022dc20adc031151905662fe8a8a80b7016c129405980b2056204fc05902b50096012809e8353009c0d441a7804e069a0d5c02703550f1601483ea803300641e24a538ec2294a251c05d0945128602e84a088d71d6c533406580ca11aa256c75b169110160188b36880700b45bb4401806210121fec03107f90ffe018840084c300c4201416980620ffa01dc02b0075023e03284ac803b0074047406380c60982030c06102d105be030816e806f00ac01b4039805600e20b5c06102d52a1e0188a86816700b405940b5805a02d205bc02d016d070e01781c2837f00bc0df40b9805a02e20cbc01f032d05b6030816c838b00bc0e241c1805e070252cc76114b10f5e01083d6832b007c0ca4193803e064a0c8c01f03212fe62308bf898a319b43a74c4f8a022e5a626c2631835312e0ab82ab07013126021832a988f110c2a84c458d521e02621c49709121c72620c71709161c7a61ac759186930fe36e8b84915322c44544835917620d2452c8c9114930f6358869308c2186261dc4a90bdd1aae35586ad008930e60fb82f28ff71fec0234235846e08d413a45958b2a1e3a61bc59709b52cee04c829904f222e427047e382ca0e8a000c7e30001231659d82f2845f08bc116827490b7231442d4c3586321e02619c55d0b9d30c60cc8278985f1b243c54c2d83fe0bca615c3ed09dd30a633b874e984f16cc3d04c258cda1d2a611c441077d0f461e8861898430bec179811314bd2cce35e8b32983f011c3fd882a983b1d8434a4c1b836e0a2244ec8bb113a189a60cc3351355305e0dd8290982b12c42b7878317832dec2a88229022611940224b0f81322f04609436d82822c3a1b5c36d009e0daa5c7c601171d304e04c84ff09bd30461fe8487092a1c62607c5830b020112606c57d0afe01120ebc1d903ae10aa53ec04100860c8a235c46b09590e2653e891d0711302e14e8bab865e09d2564c7c115652a0e0c5861a8fd7192c0cf87eb0c4929f63e08739071224c43328ab2871329f45d587530f822b2453e8bab1506143c1c44b13805e2c4a604c6e5180f0d843cd4a7d8ea616ec53e4adb84aa1b9438e43898f820e243a98bab095e2de400e802109a50e263e0875317560e2437186e515b601542de879d02822a42602c6650c41300e3bf871f0242238e110832287131f0455987c117561d4c3cd87990b7616f41c485a90ce2238c601836500aa2b6e016803115b5300e1b4823b0e361df45fb8c01895e143c26848e38e0e12b4234877e87131d4c1ab831f06420e2402a88e30d6e01143bf84690e352eae5e48baa97ff24e402a4bfd828213ca5fdc1130ab1) (ReplayFast.packedGroup 6 0xaf41a48c4c9b4b0af414740c1813203026d1c489011d36861628b0a9b3f19cc3a84d9d827602d26cdc6f70bdd366632f8b26920702c400fc5b509d9001e0b484f2800b024414840038006001c002801f1205365e6b288ac9b2b02c41484d93826a0e925a5c091169536462cb84dc9b1f0244196828a9b1b165c3c74a818ea62a026b3c58909b9354e3e1874a83bf198c0ef490b8aa2125c34940218f421bec3ce401f8042007c6b3890b1aa61ae46024d8b848a07026a9c003000a001c6a988ba9b131f1c1aa879a845b08cc116837e99a717dc66944a38e6222b223cc4790945082e105837e998314446604d8783fa0bea6c2c24906e1360e14a8339013a09da57fcaff070136063ac87849aff198c3a74d7d8e9a1d2433982ce9af71d343a4866d059d35e6061883904f135de0cf83e3167535d6165852f0fae19c43a84d7384061b8411f86369ae31b3c3fd4aaf8fa62aba1a3c23f040502561a3809504ed35be2b78d6d896213526b5c199120935a642182789acf001400180071acb1ccc4404c99866632626b1c2e30401358636f86369abf051409f82f68fdb1fb442a4d5d8c6a356e31c86e1037d3566166874c9aaf037406c813502d9240e481873911013556196879b0d8e2f7a6a9c7371101354609e855a9a9f123c2ac4d21827205b2359c50b1a411ac635986b10089353626f8bdd0c510dde0cf809907c6192c0198c1310f221f441388151086072c062837704f50fa61db848708010f9e1f383e914992d363c0877f0c3604845a64d4b86360c74607804508de1dfa6a4c0f50ab1351e39b8a369a8b0bd410d82fa9a8704e4030494f929e002c00488b097db17f45f64d41827602ca0efc1b7058a077a63cc7d718f12bbe26884d302422bba495c7250e5224aa69fc3cf1a0934f6005800d005934ee2778493080934e628484ff140534de33286188e0f1c1c2f94d3587aa2922699c4a90be534c6037801c9a5f097438d4d2d8e461f3c3c14d2b818a205443e4d29882a0ebc1eb48058962159c268459d900a1672693cb9f167d34962bb83d695db1b0c5764d238af2348625784d096c71d5c5b14d1f893617ca68ec72309a1335e2fa8cd69a3731b43c742b185620aa44f04d198a3e159c2588cae9a2f196c3a74ccd856a33321d5c5050755345633385f7165d344e15a8157070534460cd86269a1f0ec4686c46107ad342e66e84d4998b0cd46624cc38cae330a684c3db09b5341e1e98d05895e14342674d038a22134266ac4b10ade13423fcc75519a9027e3fc809e9a0314bc4744cff88c2156267ec4af0962281a67dc3d309a52ebe054851d175d293e28c8a4e9097212c4474cf9866a1e3a67bc525195d207640e855099eb1a9c30c4cf38c3e239434d4cf1897e33be133872c9733194c2fa8b9899cb158c6724ced866a33ae17f8c4a99d30994673c6050e593396071853c99c721642a14ce18066103a40ec13f0ab11fe63fc881c88b3174c22c85ce99bf06f431e4cdd822201c400e4cdb822213521d5c03308220eac2094cd98d821e1266bc65716353356357878499a71abc30f4cd1896e321a667c49d07be1042666c335198d332e2938cae8c9b18fc32686490ca226744cf8cc31329332622f808e998f0c14662c157070125164a28009001a002c4404cc38bea2cba660c4af09a532fe15f81aa997b002c4354cbb801622b265ac9bb196a25ca65cc6c9145532de24e85d2996b161c2c78c89140532ce287852912d532c61e98620995f0f4c267447b8b2611ea656c7570f061e043628a629957055c4b04ca9833e263a653c9950cba2c6a652c5f70c35328e0be8200959f20ec46a82770f1e02445674ca182920e9a4dfc9e5065e26fa62ac51d18a9327e0dd83fb1929327615f83a088f711ec2e64c8b8596322a64dc519085507d630281f51839326617f814f0701325e09c83a2992b0034004802e99271a1422a868697eb17d43538bf4982b17d45fac6530c352f063ab878317821dfa48fc7570ade1e0c3bf822909622fd460a891f0d5e1b0c0228113023a156426a8c91891e2fe25fdcc8d05b5247e3ab856f0f061dfc11484b117ea30545fd811d008a11942ac8071123d2fee11484b10ade2fd43ab84d109aa149423783d7008a0ec45fd4c8f844a0642646c81b11b9322e28e874c878b161c0488a9087570eac1e24c89895e1444643c0a909d932160ce819b1499320e28884ce8abf157c24f85cc9903187430c8227032131fe35c871496e72dcc04741ab81520a2a0b9c1cd039605cc0d54c7b8eaa1abc63d8c0f0efd31f60cf8b8298f71b142fb87550f02089410d861f0d2a1a6c1e6849116cd31e63328ab698ef22542e64c75908e220c639c32705b131c6550878a98df2c946258c6d8fde2372635c3e317bd31a6332861a98cf0b2c3a84c65868209da631c8d50f15318624a83fc98bf194c4cf4c5d8d72186262dc4b3079a0efa62cc6530c690d16243808e86870d141a187f498af14a462ac2c70e99295e0738a56902f14a440b4c538cb61d2a61ec6610e9130863aa8c198d521dfa5dcc7551772160c2c086b5158e1e0260bca1513fa1624505494d929a0034004800b1099205e165874c81d3205c0744c11858e1d2a5dcc7550efe1e0c19086b48fef09940e0405980b21fdc40e4a13933216244cb4817902e292a504ca09056e))) (q (q (ReplayFast.packedGroup 6 0x1c9c3908a7f0bf221aa735c7f30d6a1a526cdc6f51b3532f63f9800d197938863f9828d0c72388431b4e6980de02ca733c3e1093a1042732c7f30aee15ec0224e638ada1562730c69b0d26090c1004e5f8fe6002c004800d10d1396e3498e5b0d3139763f986d712621a643cd8e5b8c0a39661208200995b32b451942278fe60f4c65786190c3a243c23882270089395e0cf864b0c51367e16487d71b3d2f765ee84e09cab12341da84469ca7004c22082029ca302bc1484935831624d271bc13b1c6d12661fd84a50931393e08b80609c9b195c31b4e4b87de13aa724c25b03c1391e36489a0854f0a9c4c74e4586ce0d944a24e438fe61c5c38a825d09522b1c5308786815b02b40244cc9890a3322720c33513252dbe0d98b6e9c7f14542754e3d837a18da71dc22505e538e6231844896ff0a545bf4e3780ea03fa71ac7f30f3a38843cc4e339326263c4b089911c630a7c1978cc6981f1fcc0048c0e9c5f090434e4e2d814e13b2715c1b3051105be0b6816f022e00d406c4e29823a0caa713c2c505f605f40e04e258dd61e6a711c7f30016003400488ba9c4305045434e1f848e2de26f2c0b109d92de63f98b7886ef13fc1bb4dd9853e37623f4c5070fd1321614c8a6a920f099c48343e78fe604440224377853a0dda014c02907cd009e0138c8492a7191c4a94ccd8f5e3332662c7af1989331e3da8cc68fd30ae43f44d358d7634d2676c7af19d9333e27b8cce925b125c4964b498e4e2d225b8c4b316e106d637081b498131d7c6044dc18c0a3702691c50b1a45316e2fc8c5a994708fc6514dad891a3792639c60f18e5008e0c1802282ef05dc6d64d4180ea350270ec7f300160024006887a9c371fcc0058009001a23226cec0751b392c4e3f98b1296f3002c5bc4e198322187a70bc2c71a0138561e984d49c270d0413a4e1184d21cb2457c14f115d383e257872c87770eec2234e0d94ee18a2705c4f716513826007801c955b1d4c5564e078cca2fba702c63907fa004c1e68c809c070cec64f4e018ca618da0bfc17f037d2b2e0cc8aca98cf1f5c6334dff8f86205a585c2cd161537f629384d09bf707fc34a4df9835e0a225acc6dd16b137de18c87d10f0d37d6008801c870b14a468b420f841e08541c24df388ba116c2ea4cb78b2632da6f8c50f1a2d37be2c5878a9bdb1d645f54deb896e2faa6f4c8a310862bf26f3c7af0b162d0a6f2c3b502d1378e2cb8b288fef0a2c3fb828e9bc30d543ce4ddf8caa1d2a6eec4bd0e59166e04b859b09b9376e25f80fd0eca15526ecc33b14d5375e2228550948719645214dd58e6625126e9c3b902d110061dc84009793083c1bf49598f7a1e0a3f9c7f312b1257607e82f892a713f463547f38fe6254c5e4895c9ba329dc46c88d29b9f0bf41384dcd81fa15626e5c3b307ad31ce1d98c729b931ce44a24dc780f201dc3964dc58e6e251206ec0dd01b601bc05c41a7808e208c0d34dc384be1c5a686ca471a19362e1468d8b051537063b181ff0d3536fe134826b1185206640c88da9b7b13fc6354dbb895e143c2674db988e2048402244998dbe169c24c4db79b6a1d642bf8ac70d6e04b618d878081d3150c29d812d021203a26dac7590f061dfc18e86b69b6712ac28f85e8836b197c0da86369ac70d643ce4947928e002c004800d1185353e2fc85fb1185352e3e8825f0e3d34f62b386b2995b1e944f187ad146d1e963d287b313c925062588d4f16f521fe4a0800b001a002443f4c9f852a09d21f4c42b07d2109a64ac11d003931ee53489fe8007000c6a54c0f800634f2576c00315d91ac600186b09773000c5dc4b4d80062d32577c00315dd2f060018bc0981b000c6564c038006327a5bcc003192924e6001893896c7000c63d4933800624ca59bc003166d012e001804a9233000c48c4931800624c2024c003009100b6001802c809b000c026402f800600ba492c003124900c6001803091eb000c47a4b4980062d22599c003181d2b9e0018b32958f000c6064a8f80062d8a355c0030d5529960018b788d6f000c35b4a6380062b9a530c003158d237e00188de94bf000c531492980062a3a3bec00314c9011600180448e13000c52f46b580061ad2251c00314c10156090811505ed005e494886d0e12005c29284a2802f1df439280170f0601543e488ac80ab24a4398886c802f1df4494801700aa300a639c46f07ad300e39586bf17ee0f5c26a47098006005c02a86b70006005c395877d099e11bc49483d709a21c94018801b023a1e0c384870508511c26384801692531ae400b48818b2e1e2a3bec003002e1c9402a87770efa2de2426c461088d008e10d8d62802f1c9400b80230efd00ae08980fe802f000c02a8725002e2de4011c7c91b2d005e001804d0b0215bc223884d00aa303c2ae8db311621c9457388c90e561ca4024802d0062008c015801705fa0c6c10d88690d36222c44088970b8a1ebc2c5833509e6005459288d5108a2164639488180061c9402685810ade0154607831b04da22043bd855d1b6622c457388c90e5600b40188929071213cc4928ad9153222b42c384f510fe023c15687e90c7e300a494c00312522a0413e87330e7222b4558886c9b671c946d8c5791b5f1f3c3bf4dad843208026d5ca5d0f021d641b94da9823605aa6d3c58f0b992e2e3de8b8a989b) (ReplayFast.packedGroup 6 0x28b279fcba118f93cf64bc873e9e77092412086949e731f6c38d4f37847609243ca871a9e433c842abc145027a154e2a987230aad3c860058b131e42090479ac725030d3c86007800b162603fc12085590e56061a78dcf1b1e42108c02884b1001e3cd44a08f2909a13cd63388f338eae3c3a794c11101fd3c860288f1b00a63c841b78f2907aa3c747974f31947a27cc50184f714353cbe3328f0f9e1e3cb639b872f13453cae55f8a9e9e53014478d8013001e0f5c02080ff12821d5c78a4f2793361e9c4d34f25946e28c44938a2c9e4312c478d805300a2003c3ae85b70aa2250421a849101fe04447908f2388461342790c75d0962004c1eb85fb0e5a09943cc87c706d13c7e25b84ea9e3b1d5c53087849e371d9413484b114fe1d944a08f1985c21e1478a4f1787220e3c38d4cad9e2e289e6fe8a268f4b1e946564f17944a1cd45194f159bfa3c1a65cccb9145d3c4e51186c914413c46504873e9e1f28cc39989a4944f1cc45134f0d946a1cc45144f0b946a3c2639989a69e0f289c39c89a49e0b28dc502858f14393c0e50b858f13fd3c06300872c9dff1b245ef4efd9406163c50d4b5b94ea09d2498c045087a24c234cc7210cb62d6a34bc6990e421a5a194c04100860ca2499c7631265375e3b084bd1bad29b625f8a6c9df71c9c2fa84ef09da124c6e94ef9829a173c09780c4833b067436686269d93002c7644d338fb634ca77bc4b112822fe42ac4ef58ade12c4606877f0d5e2bb4089811d128215645fc84d4842f1c6c38a8239042e19a403147a58f4a27843d48a349de7162427c84da9de317d432c863694af038c52b4eef848a06fa776c5a917c13bae05082d49dd3099c13280169dcf17d432b82269dcb09940244ee38ca22f4a770c6f50c353b7e3a986e514e5392e2868e4a9dbb06cc1484edb86ca0d9c006401d89a6243c00e4ed9815232241618b7703660a3a76bc5dd1dad029616180a49daf175c26740a586ce02941474b518dba2d4276ac3f900613b2e18783809d8f3b1c7654ed385aa0a32521c5f514853b461fc863c9d9f0d2417a4ecd84761c6a765c145092e0924764c009001a225a763c497028a0924005420b841609440e64ec5815e12ec2794ec38de61dfa111c71d0e2a088c03141cb904e21940e58411049a126c38e4eb58dba3ad2760c00d0012002c00a4ebf837a300c2794c278eba309a23cc40f08f2104a75ec75b0dd21e8275dc04507aa133a75cc48707f93ade2918e6509a13ad63e3879e9d671b6c12a8718962f2c5c2e84d718da235c2758c6c912a53abe604879b0dc6303a756c1b705193aae388870504553aa66008dbb023a11bc0224ea7811a0112752c4b11d432dec2a880f5087a01126a1c2c7058a00da659c50f178d30e63b1831b187125662bc875312b12f6633b8525058a1d3a4fcc5f31a8617a247cc5250ce22fba44ec7590e5911fe0c5861c835f12bc2588e95140612d425980150e561c8c393878919660cb419a834113aa26bc57c82c10512281c0cc817d02ea06bc0dd897f13fe11fc47c892714021a54363878b113a235a493c6c917b22e0a47cc63f0c8a186c4fe447f895e12d4259801519660d044d7832d0e560cd44ea8e9514060b0414481bb13fe0664258878915f2281c4fd89f91296249c47c869f1d422804364878b11ae23545cf8859114a18b467286830d0a11fc21781e706853a862578cb3066a275474a8a031d422814751c7cd17713a861a089af066a275474ecc791bf9346e16c81e50d2932ce2578e9b095e3a744ea878909623a545018d1b0a4232cc4fd8a070f1e23743f78ced132d346e68d84af1d2a280c3e4874c9a3712bc4cb8293095e3a744ea878909623a5450182ff0f923a842908cb313f6281c68d8cc49d4312bc74a8a030e92199474fc73913f93a762578e9d1d373a6c5024e9d8e46298a630c63718c218e274dc737132d07ee0fd800a9d3315e45c54e978dde1e6a74ac4af0e66265a18bc317062a0112749c31d1d230c6c0224e8f8f061dfc18e8aec9d1b10bc3fa4e8b8f7636dc5328e8986362cca6dbc7bb1b692f263e78db68da71e3424086d2842308545e4420b8422082a743c101008a04f418d81f305e537f639a8737133936e60448dfc8fe71fcc6dc4db78fe636da6dac7f31b69000e3f9800295db1fcc57646b18fe61ac25dcc7f317712d363f98b4c95df1fcc5774bc18fe62f02606c7f31819247e3f9891e98071fcc60149398fe624e25b1c7f316c524ce3f98932966f1fcc59b49318fe624c2005c7f3001500263f98008801b1fcc0064b778fe62dda599c7f316652b9e3f98ae6958f1fcc5634a8f8fe62a3a355c7f30d552fde3f98bf694cb1fcc53246b78fe61ada531c7f314c529863f98a6091bf1fcc46f4a5f8fe6297a0adc7f302b524a63f98928806f1fcc01b40398fe600e2543c7f3150d01163f980448e131fcc38446b58fe61ad2251c7f309453a165088d8d146d2d663f98b790012003400580310c750fc636e8b590c6a0fc45894b9b85862e6a741c7550d521a62740c7f30ae215b40224e7f8b122ca273ec225032939ee16181aa9cf317e42fd88ac99771fcc0068cba9cef1d843494bff8fe616dc2dc8bfe9ce71fcc73985bd0b76002273ac5870f3939ce3f985bd0b76002c5bb88ac9ce31e6c70f82909cdf0cec13b4e6d8e52)) (q (ReplayFast.packedGroup 6 0x276a78dcd0f07ae11b42a84ecd939e0cd44f14ec784ae1c6a72cc00901fd39162a881d900a22fe26dcc32f13b5311e2588cb3188e13ba20fc665083d34360fb869a99ff19a433a83d6940328042c78a18988f16c460741f9828a07e25dbc72d04d609a449247b18f62287451987b713c52cf650289a5137a32144ba47b18f6227843da8a1a8f631ec43d989d89513050460749c594be0c6c606493f8ade3c3a0c9c1930ade3cbc49f4965938a02644b24a53828204f4024826700fd0c2618483051325289e1248ecc927f064c44bc56f1e29153e2a78a1d0f5e278a2a7c7a90f4e276220fc67107ad0e361328267009907e6028813d17f2156a0cbc25d1e35064e0cb81f90ec2064c1c6860b0c2a3cec20f83cd1e86153c63d804d127d153e3b08ea516f607dc1708c1d0dfe08aa20fc7f906360c7416f804508c21a6a1c6c19303f21d84258838d0f0a0c6c18e82e119fe01121c6c54f1e86064c529838d18f607e40cb863f083e0f1c43687351175107e7a18c7b0b0e12c43b0832d1a1e107c2ac86c7092e3b1c176800d0d36221444b85fd1c3a1e4c46b8b9f167e3d9c760454f9e86064c529838d18f607e43b081970f2a1e5c523841f1a1e1dfc513854e871b12c40c981f90ec2065c12482411e760e3420f872901fa10f468782f9084613440458045063619c47874a539e86064c0fc8761032e375c5368b7b009621b402682e10f0a24b639a8e22883f1d8473b86970e4e0bb42ac438d8492291c025419383f21d840cb81930c163cec1e68f4307aa0e3420f8193079a065c7a181f90ec2182c79d838d125a24fe3328897801224fa1c6c4b10ec23cec1968b7b0aa20e3406f80ff088621a401f81131cb21e1460e88bb0d8e1b5c44b8945167a211446a8a890cca22b220fc77f1e3a107a3eec4b71eb90e363b084bf188e00221b9c13d009212fc2aa419383f21d847a1819306e61e143bf81d9071a107e3ca836e86e7064c0fc8f4309621d840ec8373002200244a084971e323c8c20f43738326065c0fc8f430fba0dcc1b784b114a6108c1e38f5d009a246457c8f6494a71d84687855901fe010401f8dcb1cc11f760c9819703f23d0c2588a531ea9153e33888ac883f34345db83d683b312c42a885551a1e3c647914193832e07e47a184b10ec2014c124824104763cec2a78a471a1a1ca421e804b0846105420f8db909a23c64037808b16f62a640228f370b8e076433b8193045639144fc87cb0fb939163ec8f2883b312c42688daf03b137ae398899c83b308ec12481d91e720daa0ecc06f047609041228351051a1f740ec82d4976f010c72d454f84922edc72d41f983f21d942a7878505c23bda49fc93f117537365d08a9e99df1d945368f630aa131ee004848f0f4b1d9425f8dcc8b43225c00a888b110a3ac443d45578eca37aa0fcc1f90a9e1d5c3bf838d0f09153e79785a084fb26bc63d897e83f3155c2d0860b032e09f41b5836f00a607e45fc854f0eae1e142ac811319de03fa2eec2db1399153e3d2855704fa0dbc029819703f208ec120824906d6168430a860b079a0f5402587dd09a2099c396854f00fe139c2ee85c68fbb022c192822b00891e962ab827d06de014c5fc819703f208ec122824906d61684305832d0c7e15442a987250eae3c6426883cd07a613d47ab804b0f4a01d414682930fba3d6c31e8d3d0e7e1cbc45a8a311e5628da69eca35145e27cc5018a2b153e0f8c5d08b888fbb34f43ee427d8aae16843058197065a1d741e684b11dee037c78c8f4f0f2a16dc2d18ef50e5a01ec07f804b119222ec00d802d10d222c40878369060a1ed413e82db1c8a0354422887f10a2312a7a7c75d1e9d155e0288bf90aad3d8617f82da9ea7014c1b44f4f8e5a15542a8807b1ec516860cb84b11e863d843b28ef701fa0b8417587851ec615447a7834b069e3d4c2d08f6f12313d4e2d88f529e9f12c47b08765032e3bdc07e8f630aa20b843c282eb1e863da47a7837100963dbe1d9872c9edb1b243c94f6b89621cb27a7c76506c23d3c7a94f698eca0d6c1af8f690b4316847a9c00d1ea53da62588cad0e5a0ecc48c8f678a1e24927b2ca2719753d8e5fc83b100993d867a18f150eae1e1477b877f1e32044c1c68cd501fe108c0088a7d07ad3d7e2588f5f0aa5391e723899e9ebf3c642684f5d8b62003400489249eb710547ac45dd8bb6177438d4f499e9233e27a1c0511e853d661d783fc9eaf30042948747051a01d405a4f5194621b2451647dd9ea21c6c3a087dc9eab00340048f539c461cd44364f51883e119c0474a41832608aa51cca3913760a544f04a39947229027a7c5b70aa23d0625e84bf00993ca61c585f29e371f4438d402b80561e1278cc0711e5107e625e84bf0095065e78d8f430016065c3b281f91e823c620fcc5fb0c2a07e278cc1970eca3c6477b4f4d94523c8639c89a6832f3c6c7a1800b0482092458981970bf6185460e8f3517f23bdc79081130f0a3cba7a5c73713453d1e27283fc9e87051409e8b7b0aa61d845fc4197832e18143b08f3a832f065c338804f032e108c00784b11e8e3d0a79ac7211e69065e78d8bf9009e004c00783d70082010c07f8ef70e423c847a38673032d3d266368ccc9e8f1d5c6564f458e621ccc4ce4f4389a23ca477b4f418c0a3cea0fcc269048a07e40c34f2b9e56) (ReplayFast.packedGroup 6 0x3c3c1a385f70c3e15342d0c5f70cd21bec2abc8e5183915364e2877e886b0d741ad800a868f3c2c21a85fb0bf21ca43938f0f1792237c7bb86670cd218fc1a38e79145e27844c48a2b13460ac42a589bb0a9a161c49381991dd60cb41ae835b1a7a16c4004454d81fa29b42ab8a5f1a7a0cb46a24347886a17ec2fc87291e1e2f2446f8f770cce19a4015863f0b42161c43d856f0efe1e14387831d06360114239854d1aca23241a3835d16710d1e17d83471dd52326399899f12ee32a46cb487b80a2014c02685b118f603f47988a5f1a8a3c441968a008b4328242fd85f90e521c9c6f485a114da1e142aa8f751cda222c43d802f11920b842a582911a9d16866e987270ae623847c285a09bd301342b78a6c8a97067c6f48c7c886b19a40158f0f0c3e23947c78269031a05d452f877f0f0a1c3c37d8711063a011423984351f220b845bd854b14fd280645a87f1957e1fc47818a9f14013e4613482fb049603ec0054f8f8cd23c3c015861f032208947c6c56f0f092576135895c9f1703f44588a6c9f0323947c081909977002465d44fd801600340048ec109fa22126dfc2631b7d38ee71d81909f1336b42794007801a303c0034e7788861b6473b4f878e7e1cbc4c582bb12e92ce61ad80088aaf155c2fc85fb16723b167628f849163351474045a18bf217ec2d080150b1e22c27c2cf7509e53e0e112832a967336b459c80309f03089417b4f758bf217ec0164f0d897a003407d855a924324844df491980762462623c97f13fe2e944d745e58bca0e8a085c10b0fc12f7639b89a0943f086c34d49c3862e0bda49fcb3f07c62f72015c02b127e199444b49ad938625f44f789ad061e274a49fc93f00550b9e2878c46805700ac17387571ee927963b081d89373153c51b8a1f0f6a2792173c1a70055064e3c586c905cd00ae0c983b1097a004478689b90eae156440e802a96df1c945b74db99b7227227bbcf77146a27843d78a1a9eef3ddc3d687ab13b13dde50f87b713c93a463c283c91d213c360c983c903261d941d884bd0ab203d44dc8e910f09277e4dd833b13c126e60c983cd1959242e24484970e350b9e4ef8b431371076625e881d12160acc0064193832607643b28f7505cd3a863e08c089b2f269c4cf892713410cf6177869a85cf064c0d3c6651e29064e750819303b2069c19e8d9709620b9a6cbc7651b82153433c42e785ce365c348c7290eca15343484c2d84d230b2750c1d90eca1e1478742e785ce11847498f0e85cf1d942ac82e70d3519e61348f76867b069c7508f0e834f07643b281a70f461dfc7c541ad80c61c6a0d3cf811f123e0c0b88f87096207643b281930c7e3e142c38c910ab220747c58679038e19d43c28a6300060b9c37d8711035a002c23a85b11e1a3d1449b8957145e27845158d3d067a0cfc19d81a7124d06b60d6824a8cf33e2c0ec876509623e14648855901ea3e047c386790f0a0c6c1e780449f173e1c78a4f8583b23e0c1348f8709621d940c98f8503e60bcc18d8f149f133e1c3fe8f149d8f1b943e38ec69f0f182c7c181d90eca12c47084f858eca15442aa846101ea01127c1c4b103b233bc6488d978f4a365a750c4b103b21d94750831b0f093e0625881d90eca194c32e8d0f0f4a365c7bfc2691e013df63dd8cac9ef707cc0c34f7993ba0cec4db4f7783fe0bea722c60b0e5916862d088ac83b3076472287570ade3dd63e4877e9c8b391478a4f5792ee2e944c74f4b89623d0c77b8bf900a23c6279eca211dd31ce44cf4e458cca076649f81d898173d2c5194ad5861e391441f430f833e302a184c309061e26420ecc1d90ca63cf456a81d91e1e1d5c3bf878505fa1e8c7ab89cd145e28ac51a86c907aa3bdc53080df1dd227827abcf3d15aa076478787570efe1e1417e87a307aa3bdc53080df1e121ccc4c889931c8e3ba619a8bfb17893356774872c95ab076479e8f0f0cd21d5c3bf878505fa1e8c30a860b0c7e237c37d8c1d03ca086c25889390226047456a8cd50b0e3dd44e68a3513c20cd47ab8cf89eeb13d42c38f11116a2afc3998f73934e3dc64c88cf9132534e614b89a292d325a469c850113cd3dbe5bc8c0f051d2746249816880eb01d401649bf937e27427b4c9cd1ed234f2566c4b715993da619a89e093830cec4e04efd9dfa28d27b3c21718393d9659f8a0292171d84221890a9e9f269c15689e49e7b1ff47874f37942e2cfc4f5430f861e2702772c6d70f3d391653b8e5692330b4406a4029834a026c014442380de00b2159c69304861a6a14dc29b0566258a0fac2671dc907667228761195a15bc25881d91e6e33fa0ecce451e9e197420a842303261d84656856f0ffa18fc60c88df0f0a1e8c37d87cf079e33547a181d9023a0c8c221858703ea086c73587291eaa171c48c804f028602240e0829100be3c3448e88d716023cf47aeca250e72268a7adc9c1067626a27abcc8d05b13d56277806f124907ee30281fb18393bae14882891dd600b27a1c5511e8615627a7cd0f0cf21b542fe8e7683b31d842aa81d907ce01c40fa80489e7328145168b2913e939162588cad0ade391479c84230eae3bdc66a8f43827e3c6279cccad0ade1d5c1eb8f378f0a298c53e4e458eae39124b4c96b09fa25a2797c1bd05213cae4e7834113793ca62a985eb02663d7a791c9c9066a)))) (q (q (q (ReplayFast.packedGroup 6 0xcd45e28c8d1ec12a3e28c84ed151e13aa78fc51d0e9d3c4e1108ef98e3e31040474ecf9336264c3d789a69d5f055c42b4eab93660c3c4c14ea58f821d2a3a8c52d059a1d4273bc6bd0c3139c66b4829f12c139763ea852b0e91378615981770d35331e6638b0317030a7c5c04d69852a0a644b34d51865a0b6a623c2cd0e9d247e23884690e3d1d063258984804300844fb87570962247c2b7874109a22dec267811100561ad47a54c27802212fc2d0855a983331b4676427d988e29e413e4297852e0abc4b1412b865e04aa5ffc24503891e565cf8795188d2f8e25885670a42133a20cc00908312f063e18de09683228c15180991ad109ee5d1827a95ab1ce44c84abb82ea00ba52fc3e3168127de0d3802093e3004405949ad9c8e269a4aac9f10d9227da473cf131451231e510873514591e5641e8b9f0f2922364e789f51316278c2b589bc90131ed44e94795967e26b2388c21f044a0e8a010c0210f463c3c258856f17811c3e36185730efd1836362818d0c3d168624884488b3f2bb43c2861f0ad30894191443f80a23d4a07fc051002210fc07f855a8a9b044c02243258886239a182c9c9060a276a15bc1370282036a125c35706b2388a010cea50a9a3a9433382b713e628ac1a380210b66280c1f18bff0dca168c79885870cd2262453d824b0ad226ec1928e568ad31d744aa879a84971f1c4f087950e221c1433389f30b66280c1f18bff0dca168c7988587139a19a44c4863f15aa26ec1258199071b18a4192c8a1100e2ca2125c24b11e61ca42fc85fb1dd500967388a2a80430d1c3ae8569056e28ac1a38ea5139a199c4f9866913121d74012838d13760c940038a0307c62b544f0859f19760d64010459f8dca0d5c3cf4325856e0d1c3ae8025071a26ec5158ea5139a199c4f9866913121f1c19289e1140615ae1f18ad4871b0e34010836719750e361b28020864b0adc4e68a33068e1f1c4f083050df600945158ea514f6168451784b10cd226243ae863f184e0cb47c28f1f0aba32ec1b289bb061e20ec41f88c7108a29dc3b782d90cfa2e92012c3470eba23241a386e308ea014c02882b7146628ac7528a7b139a199c4f9866913121f143e389e1004a280c1f1832515aa26ea192c7c700a601442d084b10eba00847c285711d020c94396838d17c61c3a192c5fb0c1a08141928eaa804b278450d89cd13e61d743c4853309b2309c1968f8506d21574139856b191225cc0ab82b5198e00cc4298855101e225406380c50b9e3be4034859f004a202444645a18eba17dc36b86a71f16187c2d0879e856f3a9415b854d868e3c3c3ae86b90f76153251ec5f71ced0ade1a3875d056e15a63dd8c18856f0d1c2b48ea50cce19a431f82b683f71d742fb86d70d4e3974767869503f63d9c6978ec704010ade2d185b3147a16e42db85870eba1cbc516898b13ea388c50283e30dca0adc6c489bd1cae0a9453b8aba856f28f44c589e3056e1cfc45a88731e7115a6752866714f60d1c3ae8f0f0d7215a43dd8eaf0ffa297457a8a5f0ae615d41108225011e187c38d87270bf21b940108b8d089235427c5c6d70d4e3df27c4cceb13493e165bd8d6d027a3c627bec5f71e761a547bac1770c3d3abe3dd86d7179939c618789ba92ab1d741b38365119232ea4a4c2631ce1015e4aa8057129139c61af8eaf1ce11066005800d10d9001e2d98419000d22c62a388b09ed3278c50e89bd140a3da44ba4ea5868e1d747ba8c19195910663ae84b71d4a106446480210dca2a225c6ce59001a2e32003c75d096e16cc75288c900421b9478f80069ef70d943cd4f1f8b661d740a0813d1e3e156a7bacf7d068d3da60ab80c09e3f10647c44f0b82ca17ba781cdc51c453b3e76785b7011d397602080431cb93b3e36b875d0f310766301844503b13a963ae85b30f3139763ae8e5d008939e6051802c9cbb10f472e4e6d9e8635b242bc857153d128e25187829c6f266c28389609bf310f474942ad93ba0ab44cf4bf797ee1dfa6f4c2691ef5374e13482f8992f051464b4dcf84820bd26cbc757183315bc5328c190efe1adc5fb81131dee35b26b2c6c1063e1e1a69ec1e50d0d253e006894e929712c4267405d84ca37e202bc05d00ae252c1f1841099a3181473b800b0db607ea654c603088a239a438c7611a7920c63c588311951128643884a0868f33441a38f5c966f18141348b369a9f09ac7c544a1949612840a785d09a7b3a047524cbd801232f2685c4a708e533461a38f4499531d5c2b78d6d0f0a02046e74c7b8f9e1e1a5bfc09101892a3e05783ed00610d1e7998f0b1e1e0d1c3d18a8f0ad23dda2b5c56b1e6104ae7b08b7f025601ac53a48df915223621a3cf0f0ad21ae41a388df0cce19a453d863f18f632a451589cd13c2268c5178a1b1ed20cd436484b70f1a23742b784cf0a221fbc67689729953282439984b10ade133c4c889931c8e13d44688bc498f71ae42fb861f0b421dfc606822514bd15a635c85691b5d0286050802c883313cc20c84ec8ad713d425b8f1f19a213b46d688fb0aa2156c2b58e36825f23847408d0a825304bc0944b398106009a094c129018905460a887f494f7184c0154a01862e2802536c8a50d0528061318ece93bf3a044a049c593be28d2470ce8116f523262db8a7a90f727d41f18a048e1f10fc2ad43478056) (ReplayFast.packedGroup 6 0x32f41f18305833e192c4a28c9f1c1a20fa0fdc021095a168c2dc88f903f63f8a13ecd0f18e61a72010c8c91396001c010852917de199413e8c0d1f361ce420c427d800e00842948bef1ab2315c47c8d97139600544fb888d0b723712003c0071565008647c8d97139600846d0875d04fa1e743cd85870b721b1c70e887f110a3b0465e84ff1f4909f61b38f028043365c4e58021181a388c39b8f9a84ef09dc5818eca8043365c4e58bf9002a12c43ae8e31004219cc3a5829304fa1e742dc8e1b10fe253c7118ec1128e397c1978cc684fb1d741b48797027a156c71c801100260ef45ed4021802a008433282cf0e95008600a89cb1c621b1c6cb88f917f212c43ae8741111a3cdc2dc879d00420cb40fc813d0e963e142ad82930aba15b4216827d011e231c467879510a6229c4e983050d3e1a8438f824d10121dac1bf480990123ca43da8b4113050c1634183050f6a286279bce1d10fe22147608947168232f2718c75d150a1e6c2dc836893bb1ce44cd49cb97f223e43ae86e51e9608ec4e5806493a727744b389d513a625ec5a089aa939719947f143058ede1cd418248cf9196233c5cf87950fde3cdc4b889dd139638c44db4fe39b2e3c52446c88d14593d9e639802a97f312c43ae856717c6168c5fc85509ac70f34640874700392a9e3ae85b71639230e3358aa6802b358c6ff87c30eba232447c8f671632002c65e8c0f001a0024442887f00620b9c00a8fdd1c3a1fdc5a088c28fef0d5416087f696830f8c5a04fdd8cb63f725a0ce57033e2d026b1c7c30eba16e46b14fe187fa38aa7efc1b7058a388460d40ff8ab6154408a80fe9fbb1b745ac4fdb8dda0fdc31a4fd98fae2ada7ebc83d1f713f56027804904d63e82129c25300153f4e4f1833b13793f464d28e0313c53f3e24984970c693e867d082fa8bbf176c2ef87489f9b27f44da8c8512dd1ab60fb86ad0d2931260208c489f9707cc17c4faf9c562c4c543863691bf1a0c46f878c805f00bc01886389c5718e470f863496bf1244246863493df2c8c5af495592aa27ba5afcc0f1f5d1d463ea86730ea12c8e1628e2a8a5714ac591474196be27b43a08a209117251465e8e1b001a387444589469f93088438f488b8a96222a06ec2cb02ce0372358c5f703ee1ac434d4faf84c60b145c88b1305150dde5028a2d13ea25d44c5837713793c9678680fb1a9e19e40244f0d809e01447864e35859a31424a8c7c11c6905ae12b835102d524be516898b137a067c7924901920224bc4a887f496330b2458c4c298a3230a27b7c0a9058e3ebc0d54eab86de3dba4e3c9c71d5627627dec6731f7938462fd8e109b9f373c17c4fc78e3e1c5411e80629f8b02c46074c2b924a02cc6154fc3945a28744ba89e3137a28c40ab829f0676215a673c26919cd3de60c98f790f1d3ece25b84eb09da36b47d94fc192c21cdc4ba4fbf937a1cdc4c74fbd859a3c7a4e0c27718ca2702662ccc512c130961628c249c73156c71c85548fbb16c42da800b0fb938ae131835b1c5537366e68b88852b0a5414e89769f771e142398e929f730a5413b4fb7831e18827dac18f0c353ece6a0855a9f6308a41954b5581522d527d7cb1305193eb6016802f051905ae1d283a1023205aa1e5c3cb0c312c1e583878c9e83110c7a085589f570b2c6804fa99d421f044648ec1181b1d946064fa793721e2a1e8c6bb07a13e963258c6a9f33187c015861a83db07b46494dbf8f822e125f9cb79001a303c4a38dbf17e53e5e3b28ea10f8223247cb8f991c353e8e39b8a1c9f4335141014f9f937a385c4fa4f9b8eca3e6a7cec66519e93e6e75087c111922514606c5b906c61e72387cc0d0e1e3a4a5bfc15716fd3e662dc879c82a7054c2e74b9184c62e425adc33b052a2d6a7cbc36106c6386a623c52f0cee311a786c4451e19389e222869c9b07098c1458e27052100a614a883d10ee360c64f82770052136a6eec78f0f160cb43638b368a5b180c6ee40dd8a5a037267ac5f719e93e5604c89049f2725bc4da8f91972e22e45c0488d911a2812032c71d00ca1c5a7c7c7371c4538961ab8e249ecf0d5c7a54f5386ca3d2e3e086e50f352216004800d001622127a4c5f70d4e3cea585c7c916153d1e44a8c3284db0044009826c901320244f54f2992da1ed44b34b2d894e2cb2081c00f02051f762da87dc9d53190c59f4d4f8eca353a4f2c44513c939463f98ea896db099c7284b639ca62d8a557c7d3155e2db45304b5b84ee027404d8b5a83f728f40fd4a5f89ee297a743c7a71e91040e74381029d231d64748454b8552152a4a4c5671e5122c63af89488a8b15144584f0d8eca3c321b9c14506e524c63b089309c871f6c72143f18cba0fc2192c7610649279630189e49a1b1d8c68648c98eba2322762c7271d89065e36081969d5308a47544e4b895e392a726c5f51c9924d62fd89349cff13dc73f4e638962398a735c7551cd5000e3ac8002980706f460149338c0a24ca490c2d7124139c61ba8e709acb1f446b2460d8bf618324a5c56f12951c3e3ab870e96df0d445b7495d8eca2572616c763185919e63b1867892d31cec4b44ef589263d1a729c7571de934d60298e52994b17d469a484d876221323f9c2290fe516463578ca4829f16440a785ce834306843134c8d8b1e30ba5c6c367171928f63538a3c978b)) (q (ReplayFast.packedGroup 6 0xa4c4ba895b1276143c5628b5317de28744dc8e23146e055c092833b13822eb43b28a111cb2379c6dc88d711b62374048883d112a1fbc54d8c4b070627d4106822f00b6141465b8c1e975b143c257872d176e01cc00e83cd123927064dc89c0818318d44d28b1901021c842fa891d018224f65f78adf1cbe1f5450e40c1940a278c4ba89bd0a421d1450e8e5f01821b745d64635852625d404089bd131618d400882cf0fae2acc3a48a0509ea149404c89f5006635e40cc8c610bea3c5231ac975137a3b6c49e800717de1b7450884f50a1e148431a8637140a28741ec81990b122cec4d24edb8bfe180445d493d810226f44c5829312ea0b3c3eb8ab30e92281427a85250a4202644fa8f050066030c6bc880b033221cc31c83d91279056e0ad81e29cbf172c71cca05137238e217bc52315850bc617b872505e138ae0328e5f0445356e05380a304a600b25b6c4e9028638aa49ac5f51ab62b922f8c037085500be52183f9036e19642fa8d6111ea2db4017826507d624d47e240618bd217c408d8060992b15e46918c950f0d3b2e1628c50943f1fcc090860308da0ec450f80449d4b1d5434d4e97895e300426983d50b0931de63b88da9cc729ec5f14dd19ba22cfa402c5211009397e047804300c52e763ad8b9c860700fc2c2430186060c0272cca370b16284271cc97513c626f451b8f051c7138a67148b449c7338a45a14e3192ea262c50e89e3137a28444fa8a0502ae0e5401980991a5538a646b883d1bb12c562ff83af1ab9275e58a8de69167196c3ea88b2937f0ff475c80531c5124864df89211eb526c64d8833b13ad38a636f822292d725ac4fd8ba713a9383649082748e17286436f870a9c03351471482f49b732d0c19d8fd711ad359e3b28b7a938328dc50e8975137a26944f189cf078a33b248ecc851e290f164278abf10a620f448e83c51381331e25784ef09d6050c6634d639a1e39a24d4c9d91382263c4b189ab19da26a26a7c50f13a2353c69d49d9933627644d9833b1f7135661348fca9a77143c2578d3b1521353e28784af198e343e028814319e310146594cc79cd202cc26880110b020f5a642c6730f922aca4e8c4af09a600740378011152227442774395813213ec6b341ab975e0e540d54c7395ce16dc0224c598e42004c613c17518c1306e35c8bca981b062413843e187ba0f845264b098fae2c220a9c56302a520e63ac87810efe0c6c56340c1990a13ec41c80c09047198c7ef415186fe0e041278150903f050c2e045c78bea2c9c5218353150d0efe394872b077d17062e080070b8d0d1e00383468b1b1c943908c1b036e38820d4c3e50c32014c11e81a90e290f9630c8c410e3e06a620e8b72800306a440f88230002011c2c683e509b52e2e231804492b325645c5811d15d9301e3e78db28f2f17d439641279dce2652083c6eb0f2d027e0938107013d2fe60c7892897e70d7c3ce4bdb8dde1e625c6c6e51ef50d3e1a78c3e96b30ed41fe4b03908a3d82553c0fb1c7128fe35e8718943317d462c49c7938e285a4fbc4050c31274e1ac89cb8f8e3b924a8c17d037d056e0ba81c4814b290c0db88f5014a056a47ac1b71de1233e2fa8e00919324a40c7804485430a8451f430186021f92385c6550bea38aa11cc70b04721a52246c48d0ab51e963d2899c88ff28e451d89a2854f19bc23f429b85360a9c4b048a7831e076a404c6570bea39da246c48d076a38e2060c157053e03023d2c9b51b723f323b5c61b0e3208e40bb475d8bee39da2dcc9fb1d5228522dbc5fb031a186a13fcaed008a1e14112861a800f001c13f8f0e8b6728744e78f8913c503e607c8e3884ff1eec6cb40158bea0f3470880150e5903fe2ff8fda802b09ac017400791f21d7400385b315222544659400781fe001c00a85b70f82196c36e8bef154e1d743cc879b0b720da4122827f1f5d16de003875d0f82232432d86dd181a16da350c155070116de6038b5888d71f04629427f8c7617fc77a412f8dba2a1207fc00709621d7444680ff0bfa1b9c2358cf117d623d42228f53125503fe3ae84b1000e223440482c7058a03fc2fa865519e2358c01740ff9012001c258875d025e343c3d280ff0b6e16e47ac827f008215b473182771cb21d14453427f87ae372c3b586ef19bd03fe687875d0d423c6c2ff80ff1db61cb43ce827f0e8618e23d2cd0f0eba12c4003888d04e62fac2ff8dcb1e3615b42db85b90f4a012c5f9412f858e1d7400388cf13961d1455388a7025e16e47ee412f8eba001c4538aa7096204bc3ce8043007e2e324e5c4b1000e133c269801d0ada3374133806f139616dc2dc800906ca3cba4e5c75d184e2a12467c2c704e6001c3ae835f04c6233c3a28aa7181a229c5f948cf8962133c00e85451a9d229e1b28e9690132024752488d84ca3c02404c65b000f1f04003479786ca1e82154c2a912bd04be258812e8f2b099453f476b8b6e16e400646a1875e3c6a2d1c5291c6912b60b681170236134213ec5f7044d09de2588f4309a107ee29482ce8043343c13e8696800f008400a875d1b2e232447c80070dae12b43cd85b90b460cb40fd86731b422fbc3a580650a520a4c12a887f1c463b0470d894f128a251c0ab80990f6a09da0fdc75d00421b5c3cd832d095a16e400388f9119200540fd8ea11f523e5c5f988851c3a) (ReplayFast.packedGroup 6 0x5a4a6c4d709aa12bc29840ef8ec203bc2ac4947862e0d341d1415b8ce614a46d0803902b60782496c6e1125925162cb8a10925b1b7c00b49258f862ada47fc7231c5923f63d887531eed126654d8bbb0cba12645b640a38e422d4c3918bc709da028c05382531da922ee3e285a90f3d22b63918169080a222e008801c910b05d40df487f8a4610a214fcd8d154236420b7cc7d14f20a7a01ac035190e02a45cd813902dd00be47a802f036e290c5438141051a0fe40fa486d8b7a16ec00b486b9d0239b211bc78b046e1e3a434c66d1aa520e63378b2e905b1d6441c8aed0afe0c743c148298b2e3bfa3a8c5f70d5e1d543bf86190e1311b45a6470186ce005a322c739141519063e58642877b1a5c384871b077a1294223463593fa276c7c989c888df10fc3cd84970f39106623784ce8807014c1b843ef89f62ed2182c4cf09a211bc1f342a598c20edc31c429f854a067c709416d80860642098c6af0bee33ca06ec6590bea18e2018c6b50f09006e3a98a62802f00241f7400d81ca052c1998599012e2c0c098400b9b22165c6384009801a002c0048017110a19c400d80310a4a109c1e98700802f003400580091b9210640b6887f002e168c43540178012002c00684031d8200c46e484190e1638741f18017128e037470d829f1d920cec182416d8016003400484031d820a7c76480dd1c36005c4a3816d001a002c00480991b8a22ec3e48d97129a165c6c88f9110ee21a446b8bc91bce253a14fc40701ba005c006800b001218d445d8945053e1f043a986650d722fbc3a5877f0a4214a45998581059e096c77c4635800e2534004800b001a100c76080dd1c36005c4a3816d0e6a10643328bef0a4214a44a788fd10fe1ed42c48bb481bb1f5c06e863515663b0231ac6350c8223e444246418c6a037400b89471fba38745bc800d0016002400d8641197a1f5c5a0887f05961d2a06ecb79001a002c004801b0c8232f400b89470c6a3f7470e819f000e25340b6863f0ce222143228ec107c618a46a688a10132201c43f8e7f01ba253a322c00d00160024201463596f2003400580090036190431a89448c8319cc55e46359d9232f400b89470fae003400580090806205c760887f06de221431a894f0a422b7c5a08e1c8c6b0dbc44287d7102e21fc004800b001a100c7608cbd002e251c0b680310b1e35dc70e870b0cb621b46ae872114c624b21b7c5251611005e006800b0012251400b8c79053d005e4a2800b001a002400b87d50a421d24332829e802f0024005800d08063b0431a887f128a253c2e08017000e3f743e088f9129a38746d088850b1232f43258dbd0d8e1cdc5f888ba802f18d443f8e1b129e055c004800b001a100c7608c0f16f225140b68ec90f5e19042c787371176005c148832d06de2c946da8f4711b5100e28784028c8325143e48f8e8c6b0b1c32087c118ad05b6607800d00162de400483ef0c6a21fc0b68c57058e3eb414787c10fae098c1b7416d8012002c00684f507de19140b68ec917de1994380c29f1289191631a887f0012002c00684f507de100c760801b1aea037444284f7129d05b6004800b001a13d41f784031d8200c400d894502da253c27b88850ce2109c1e9829f8e7221b20b6c3ef02da18d443f8945059a0024005800d09ea0a7c3ea8adf11161cdc45d86438af230820b6c63510fe0fbc14f84f5001a002c004801b181e345c06d80d91b8a045c45d816d0f9e15e43a88c21111518d6004800b001a13d41f784031d8200c400d84ff09f618d2320c00d001600247d682631d5518d64a788850ce22d5a27ec08d02c6035a214c57909a1100e257892487df375465d429f89ea002c00680090062006c31f829f1c3a0fbc2018cba87df002c00680090062303c27e8885153213f444284f5001600340048031003618fc1f7829f1c3a21b4322886b085212ac4a78ec1188e13ec43f43ef89fa221427a800b001a0024018863f00360fba27ec29f1c3a003400580090c96190c435841909ea3b2c6cf8e351af621fc3ea8505129d0a7e31f84f50016003400480310036303c5bc863b09fa3b0414f88ad0e921f54380894f085213dc442429f80122de40058c0f001a00c427a863f053e13f65a48638880719043238419110a0fbe1e98426853f002c00680090062006c27e88ff0956197421441ed8d721ff20c9c51f1581030678a8a1d1cbe12bc4f1897502ae26f414f8a37067626e44ad890d134a270416b86650e9e0b3c0e380c1145a0fbc41e8fd11f72068c0d280911522161c2018a311ea23f0c0c98acf06160c3446e88a50fde0e0c02d882b105a20a40f687e4880719942578f9d04fa34ea1f7ca2d134a25d44de833b10a6235c6258de7153e0bf45088a3107de0db42da8f2487df1d8c257840307de339c71181fd12ba007461580b31a750fbe24983ef1f65100e27584ef0b6a16c46a08c0f0806373a106c4d308da3002060c65b052625d44de8b1913c6269410684af0a1e2b1455980c117de28743d184d109a628dc4e081570aba275c4fa891d0a0a00543b2863493af2a6c5dd8091127b161c6dc4635946e284472c89d6841b26f458c89e3052625d4502820d09ea14843a28a1d1cbe001c5088589072a3e4443e89cf108630fc1968a6a841b196c49e40c1937a196c31a89a51632278c06081b5038e))) (q (q (ReplayFast.packedGroup 6 0x1ce448ac0ab0ce2196c33981d5130a27b451089b512de353c5a089fc91430a2c1448915001e0702383c5791a4632547278706835b22b46948053092a121c02186bf035920fe532872d14fa372a320c097004d18d629480ab03aa1f243a683bd0b0e2a445e380cb09a2134c2c08d2889c713ac2778cc7028639a426943bd91de02ac32d86730c7e07543e484e3071218d44ce8985136a276c5058a211452067c2a5833b193e288c41e8c210d521d5446b87811bce1e4c0908a150d8e2b1c2be821b04420ef231ac0ab0cb63ba427183890c6a1ce40558673134e25dc4c7899306760a5453446358156196c271838911de19cc31f883f107a29dc46b8739134e26644c789931eae379c72386411335138e055867103aa25f43d280ab0cb619cc0ea84e3130a27244fe89b513b615ac51044e39c3602ac32d81d51e7a257c3e481d5015619cc32d8671007623bc31a85290f4a138c1f18e570c8b1ce44bb44fd8c8a2662271ca7711b2228c42188a1100e0f8c70584e3138e02442bc84fd18421adc3fe89211e9a1ce4723879292fb27b44b2c739132923be3e48d968c6b02ac33982cf0f9218d43a647f594ca15e45fb84288c6b13d40ea85210f4a18d44af86351c5a1ce46cd47a58f921d645d68a64815707543e480ab0ea61d5c3ac874b0e920a4c27a850f0a4214a450387f515d6368431a88ef0f4a257e39c898e8f4b281c49086350f4a1ce46e947a591ae237441e87ef13521e944b247f581561d5c3a987c90e92143c2908a070a5213d43a5875903aa1fd416088ef12be1ce44c289c913fa26d445c896e92bf25dc4cb898f132222e44b048ef8ea63d323fac7c901561d2429485210a4a143c27a874b0eb21d5c3a981d50fea23bc51447f5859e09cc327899d1e462c2c6368cc48c9f281c39c89771286246c4768999132e266c4c889931d9e25844ca8f711a2600cc32788d711aa236c127825110c621dc42c8895199e166c672855f0fe923be3a98f208bbf3a7c4cb441d80a2013c37843e595ee388c5c6870081571f243a4874b083a0f9435b8e050f060c8417e8db503aa365c28785210a5202ac2ef8f2311de1ce44c948ef866a2b52055c41d0f9238143a583e50d6e1e0c19087490a520b3c13985210a4a143c6cb86c103aa257c60b89fd145223bc4f68b8d00c602ac71586c70dba1d046de8a2092bf365c509895f1302260c4c6897d12fe16245c68063015638ac36386dd0e8236f44c34a139b2e1ce44d389971336284c4b08995171a193c03180ab1c561b1c36e8dbd133d177e2ef8dd30e72331650a89fd198a276a6e9c7891332265c7678d8c998b1ebc59245df859e09cc14988dd0fde177c39c8b0b942a27244778ced13b5177e4cd8991198a264a03fc07f009110763e487490a420f9435b87c91c0a1e0c1908db51b4210743a484f5161607546cb8c851bae281c39c8634883b1f243a484f5161638146da8da107ca1adc3c181190642075400383890bbe10746e98e2d93221ce44e44dd39b361ce46e94d9b932e266c50989931f2225823d2c7a50e72265c4c98b8112c1177e2ef8d9b1509177e2d685df15b5388e76f85ad15012f363cd81451799387600b85c10dca2a1270dc739132d02ae6218af4805b02ac0164e0587ca376e3608b328bc30d047b6441d931e1ce44da43e58f921dfc3c081210e92160402282210e3e17842928ef883ab1f2433286b907ca1074390874b0efe1e040908221072e01142368469180a07547e3441d8cca1f2420e87488e131c243bf441d8a420f9433286b90c3618643e4874b03aa06a41cb84c70f0d0f9635c86650f9210743a4852107c9375e4d38961132626644c88997131e247e2cb8f90883b1ae433287c90e3e1c843a4877f0f02178448f81211df2011420e8225180906a61f281a90c35293e28c866107e6293c24b89c0966b12dc59a416b809e05aa1e8c66707a131ee2bc8c7a80631d540184d13866a2b446368d129bab1f4c3c34dd3982e18d263bcc7719f137264cb8a130b1e001c4d348b981320a8c5cb88b918c9361e1ec8d86961b1d545864dc5903214ea6c3c6c715c9241604c8905072935ee52f8a04835306a410f8062949317d45244d798b0e1fa22d7c8ab0d4916b62d685ae9aef0f645214b398ea62aba0a6c0910015030e15780c50186053459c4d758cd639726a9c5f70d4e31a2679ce930ff132f6232846d026116be2d7801697432cfc5d0888084d709ac0244b2187fa3ae45904385859a0e1265dc0130c02318265bc52504f931f63b185f719ce2f5c640826b079a0122638c01519012aee6b08e048dfb1bf437d85f3027217a2318c013001e2aec318861a987f1b6436d8016983f12ec3cb440380a2100a53cc6a70d523c52212ca791749106e16681dd0072106c21283be981f1c8c3938bfd8d2a124434d44bb897612e40244bbb8f321e6c6048145002d2ed63b1835b1b0d2eb674987c90b0236d25cdc3fb1f9e32ca5abc52918cd2d2617c82f3027a0dc2581c8d71bcd022e045804880df01bc00e4ac19bae376c0244abd8ec607fc6e94a998fb63c2a153c4b50966012439383d3054d275e2ff83f909d6169c4e0c4ef16da13aa4b4c969140625cc27f89f292bb399475d494f869a0bca25ec34d002d012e76a863d00962c4a026c4bf097a0122025c14517f90126024804d0096) (ReplayFast.packedGroup 6 0xd4c00b4c078b5a1e7a1a7c7c7069d0046008813b001d004603a813b002122be2e685cf08b622ba321c7cf0c852fde3aa8a6297e3334473c4bdf8cb20d1a5edc9910c5a1ccc4e64bcd8a2e29125dcc2c5005d2b8e2908ae2976b1f5c40b4bb38a5237d25d6c525187919860ba81908c6b198425b8634973b148454bc665152d2e260578d3a9697161c58b462d9322015c39b89ce89c330bc46b8877173e13845a5862c96eb158458e4b558f8236825a7cd3b09a52c762c48bb31cfd2c6e294874e95b72a640b28497192e0e8c12480168b532cac35c8a61182a1e1c0c78ac68a371ccc4c843e58ea60f9201ac2c30a3600d2237c75317c2197c36e8ae908de2f342d485ad12022c4c56d85ff0c7612ac75c4b15934626ec6dc89e095d71c840468aed0c320f541e68aeb00892c2e286822695ef10a42bc808d04ce2bb44ae8aeb8b6e022256ac02d01d703ac03f4ad18a2e321a561c1010e59054615a8150835b06b44cf43c584e60f12489c9131c612aae3c48fa6954f03c47754a8f8f5e31da435c4b110d52a1e1398e0c949f004c58a49878972261a0b7c64902dd08f63d78ad0847308f411c426584ca2d52514c0f71fa9284e25d8f549417013467749638962258a4ebc4b913ad27762bc8c0692b315e44ac49db89762a3a4eac263176912d63738b9c84cf12cc56141018966099a078c26502010126078804881d703ac02440f781ee0122057c0af00910226044804881fb03f4024407b80f60122039c073009101f603e804880ef01dc0244267896a0122038c07100910406133804880f301e4024406780ce0122008c011020102de00880b6801f003c08040b3801e02ca05ac00f016902e600780b89393161c3cc41078eb6014c02785c1020d271e046857b07a6135a4daca11143a162450249af84d62f5a4d5c66d054e32da4d4cba1140926367e98a3681f303e44c7498796ee13aa4c2c75b0f8638943cc879d0dd20d640044983943a278c0ab897492f7371c05b437786ee278a4b3c08d0a52035a489c91312ce25ec15189aa92ff165c4d7833b13a925f627f8f90917328dc4e789bd140a262c45c897481e703cc024426b84d209aa4b7c7850c420bf460649658e520a340c08d8a92c702342b884d092bf1d8c5f549158a52219a483c76517362edc1fc89c089d3004c1fc893480970b1c054804b0e562d3c25d404b858e14746438a4507f613a40a2804b0e523dba274c90709d1012e28e8a4507f6321c0a28f6f150e0994133804a89d33b5427483ea920305147d743e789623a0426784d11dee0f3c1f348ef8a4a2d1a41fc7371c8d019633982c91b3e1f5c12f852502b6014c032482382aa174a3e4cd8f16491e966178b890b0e0f646594707925a18ea0efc663058a077a327c0571e2919161288963131e0aac4d540f993260cec4d3401d896203e42ad8f63003919063b28aa6803f12dc28e80a7003d18d65278b1a83bf077c5ba821f032912fe31b81d30e3903e625f801100a203e21d3c3a7074204dc6d445df89da348406b456b858a35fa2b4c11d0ad113f63ce8b1d17b611d61b1801687870be46e78202825b075459986c50259070e12281c2877b3e8c4cd43898b521e621bec72b0e4e208a154c37d12ce0aa44b0437d86fa0abc155897a86fb264c15a897680c305a4243805100c10d9e37486eb002d0a0625c8013002230a428c83ed058a13ac2778143185509467388d691325093e2c58c2e83ab1d6474740ab88623a3202bc1d50156196c79e88ef077a1f2402b8aab0a1e148400d8a0701562ee40ea88170ce225f432d863f035a1ce44b789fd11ce36f20d6c961132e26b46de4057815619c40ea897d0156196c0ea8f3d0f4a1f241de805718aa0e2405586710cb619cc0ea850f095e1d344e882931a76024405780b1050220fc3aa81ad19661c1c1288587049d0946511899d139225bc4ed8a1514520bfc19a87af1d5d093e322824f0c9e14144ee424f9e421d34149864f0066277439c89931d9e3dc40ab88d7101e031202bc7a503aa015c7164069866a297a02bc8ef03aa13f4055865b03aa3cf40ea80ab0ce6196c2b585df0f920ef462b86710c7e0f8c31a8753171a299417e891506ce387423a86e315ea1e6c2c3832d12be2ca443a887910fa21644328a77102a1fbc02b864f00d226744c289db142a00cc157800d02ae3394208837d093e093c128890080d30f8c314873912ee23b44c9899b00660ad40ab83c3018e0314034864092bf13fc32743678ea62e3448a83e3179a0d9c3638a810b0e2f7c6de84f712d9245657b87011c4518d60ea80ab0ce6196c2b585df0f920ef462b88ef0ce218fc7a685970c6a15e4610864f1b7a239c39c89ac8c9f25bc39c89608c6b18d427b84ff12d918d66f1887711ae193c7918cc4871b0f8c1c6456b815619c40ea897c877b02ac33881d512fa2454055867303aa18d43d2895f077a26144e489b513b615ac4fe43bd922a075431a83bd0b0e257c47785df12ca3aa43638bf11e9a165c27e496583aa23bc451884309fa2454055867303aa0ef42c3865b0f4a1f242cb85891e9a271c3a98a850af23b0a48ac9150f92205a4afc0ab0cb6075479e4635922a12bc31a4915922a02ac32d8ee9122a257c05589150ce619140558671122a259405586710cb607546a7897f12c226065a0899692ff)) (q (ReplayFast.packedGroup 6 0x134a627c0070f95311607e82f897f33a042b88bf8941701343b28a0b1922156260cc653068d128e25187591d123112251c76309461dfa077c04d02420474077844500fd2e067878f450a4615e413345a58eca159c07d85a516f529463c5888114a2161c4cb8ad1131d2dfe04484d296fb004c302849096d71d5c7c64b35844a04740224b1f8ad21e1256bc0f10e592b063ab80f301163bdc6b749b18eae013407e85591bf2115a498c6db183a07c4498497f8f161e344bf89b0953705dc029884c951319ac56b40eb815a03aa543c76304d61cb2537c3cd135d29ae25984d1099e023435a8e9094ab015c4dc49f180ae27263d18c8b137126760ab82b50189257e56e8be7059d23062878be713a122fe257850f196613bc0a18a88902712a440948a38d8e2f5242ec08909a11ef63b1895f04c6245c08081ff0922303c3de484187822f8a409c57713f1201e09e800e8f971f2c4d347e784c60a523e5c0571a8d124634a869b0922111a3decc490e570bcc1ae835b002d1c16029804f0b911bbe3c482731326267c4cb899901f225dc3d48d8d174629a2376c6911c991b4e0038057146d1a462928ee707a604040ba8b6a8ca302045be45bd858e2c6a2cec61d02ea320228ac58907dd142604880df00fd141e60c823c8a031d9431644e99a56364225cc529095a022406b449f8c16134a1b9c76104c614b4258876112be33a456080fd13aa15644a0801706e61a4223ec515097238fc27785ab13e111d632a84e888af115c6e785550ab2123c00b445781f629ba208c72b099d0f0e27f8de28757337470043018ebe0f0a14fc73313250a563b28f6a84f7320430e861902ea1bd45ea420b80861b0c70c41278eca0bea085c5c50272035c32a8ca512ce31cc044402b821626944bb802b134602544cf86491326263c7a28127134e1d4c1058ba5114629dc42188bd061e264409687a30f7a38dc788420b934a1d4c4bb89a3133e19244b089930d8e1eec35c87fd1d3215744cd89c90fd105463dd8b62824f049c4cc810b134a025401589a312c2263c4c9829512ee29ac0a88e470c86266a093c10b134a025401589a3131e264c14a8977000e0d1c4d38a6b1c8e1b1c3548f450b2217dc2ab410b80563cb204ac02b1e1e042c04a802b134625844c9898f024e265c28080991702264410589a701f21eb414f420b8eb2082c4cd87bd192e1bb437782358b5a11d2105c99713261edc6e483ef0aba36da093c10b012a00ac4d18961131e264c14a8977024e269c5358151131e1b1c4cd8f450f9e233c4168199150e26420a8c9930f5a25dc2838de711ae2c04788873102522672093c75317c21b743dd8b1f15d216f458988cf1bd5042e04a802b134625844c9898f0216265c09387b30f6e26944cd8eed0f5a269a093c98f12c200ac4d180950216265c42188c113260a544bb8731133a3c3c25781291e222f4c27a812682531ae4326410b9082201c627872f0b0e165c4d28be1134d025601589a312c2263c4c9829512ee266400389a70f5a02542808e291336042c42188c10e622ef44ce8d191329042e4c78961000e269c6ec8992812b265c01589a312ee263c4c982951332001c4d38a6b0d8e03e44b0827b09ea042c2fe8b35194e1b1c3d6894311da246c019865117a622f445a88c1104e219452a87ef15fa08d404a820b033218f41ec83f90822103c135847d08ae2644525830102a1042e27a89970d8e268c4cc8007134e1eb4311898f052a25dc4a188ed1236268436886cf0a122654019865117a622f445a88bf1182209c4328abf10261fbc3c7820b025235c43f3859d10ba055c1d580c70702127c08545098a12268a13dc999132e00ac4d18977131e264c14a8007134e29ac36380f912c209ec4ca850999ae3d1213dc9931332265c25b8007134e1eb44a1891b006619445e98509116a22fc55f881304f6268436886cf0f1e161c09484ed16fe167213dca55157e264c00389a70f5a188c4a1891b0cf608d404a86d280570b3c015846b0f96269a015c2cf11de263c4bb8993052a0b3c4cf819f12c226545a089970a1e274469d874f0e9a024438287d50f8200ac4cd89a701f2266413d8de68f970b3c3e5899f00ae3c54475866515c21fda3e5c2cf12c2263c4c987cb133638a46f889968f97148456e874d0f963c52535c9610f1203e44c9898f0f5a353c4cf878d11ae20f45808e6f14d602444cb8a9b1dc626526a7c19f160d2f066fa8e0914252a2673489f107ae134a4c0c11d05e1087610e82f092fb148454b864e88cf011473285e908ce133a450c2491511207e4fa897d12e91fde4c786ff932a25844c0897686ab058400b42a38bea195436e8b5115ca07447ac8b6a852f0a5c4b082a3131d07061d78c8082d7198c59340b58cb61f5c160816b06aa1fdc40f8725051222840e0879f016a1bfc6c9481f9782362424b881e88eb11d43ce4599810e04322cac599012e137219fc33f0b2934862d38e4a9a2716ac6f24cef808212a423689f8998f143c6634cd18a1e1d3c663c2c713a1331624d8b1695bf14a456f4c53859e314a27ec7c10ebe13f42448bba996f1f1464bc75f181216b43cc4c958cb63f6263bc5a70b56005a636c92d162618ea62ac0f705e130f63928d94985716d42d8801698531c5c62086f0982f0fe41fd8d5a981b1f5c629435386a2) (ReplayFast.packedGroup 6 0x15743db837511ae16247a28733085a0cac3fe8f73134e1d64749878b194a1b1c4d685318bee1a4a246c3d30bee20e40984237856e053c2ae87b711ae16247a286b906ea1ccc3c287590ea63dca0a7c7b711260adc2c48f450e6610b42e785cd02ae114423b814f12c105561ea86c308e5053e3db88930b12173424d85cf02aa220c29e80df029e1ccc11b848d0d722ccc1ba88d70a62269c7b887591d260f547dd453196661ff2246c2fd11da0dd446b820704520c6c10d87e513223dc45258331134e31d43a989a10bee1a6a11bc73311261edc2e7814911da173424d8155029e235c24682070d8a1f94525823714ba269a246cb33091a2bb402283d508e51236046812288a70b6c21cc2d90a6e0c9a1a6c15705722bfc5e942b78e6610b415b834d08723d14258856f0eae156406f85510b0e20743bf845307aa11cc6b7894b1dae122466e85110b81114e00389a70ade1d5c3bf87a316d60bf478e8e9313263dc44c8833517f510e63998998869b0adc195c6b91e890ade39d8f0e8033114c00c418581fa282a0a0c66f1b860a9c70a413784c6050400b40ef830a03bc00980fb09621d9409b856f103a359c5058439056e3a4c66c421d896230ac2468cb2830b03bc25887651e1a1114301881d1d0207dc68682291abd05061ae8fa0826f007478a40cf819e032c26940ef803a03ec07788971acd03be09b826b09621d940a281430a8a03bc40e413789621d9413580510c82051407d812714520614396401d89621d9409b801d02820872077c76501f60bd46a2843d0cf203bc02241418eca05043538a5903b207dc7404141879a17e40098137003a03ec3b28141056e23820a0c7651cee2f7c0a042b78026013c25887651d02080c40e84d51abe10e4749811d062e0caa09bc0fb009e12c43b28e11026e3a04470881d028a07e426a821d087211140228203023a357a10ece11135e28a20fcc4b10eca0f344d78ef6826f03ec2588765026e0f3413589af03f2351209bc4b10eca384407d81371a8a1ca473b866d02833e0430f8229043904de25881450cca1d7200ec76501f6051447084b1003a20c43ae8347096205143b280fb11c20074418875d17be134c1ae834d1ace050409b85a5056e202448c853090631d9407d814511c205042588a7b03f20f34353826b0b6e01fa298c4c7101214c215bc765159a1e5c1fc826a803b03ec1ae834d028a359c3b288e109621324266875d068e195c00e8bdf00760b4415b401d89621d9407d8d67099215c47048df5135e00723aec0511cee1d742fc86408e1f1d942fc85fb188905ee72e817b134501363b2804d01fa15620bdcc190632278438787790ef63a4c0c487a3000e28d41ea8ca51ade186467a8a2b0bf205ec51786c901fa02246b389730b0e0aac4184e5d8e1e1dec3bc8f990bee17d42fc85fb068e03f450586209caf2dac78740eb8e4a1c8c0754c038e4a1c8c56a8c029a73286c5018efd0b12001c50748218e461c843338b0a8fff20843ff497992f2262469c89ba88af1d9425884569cab1cdc4cc4e4d8e6e266a725c737132538fe02b8737142138c670589948d430c343504e2d932e26545a089609c4b1f7c3f04e1d853a29a270dcf510fd538664a1898a8787265c4cc896107862652526c2f90c59250e50289f5168225d248dc943149901664a18058915f246c4a188ae8157250c48d80aa8187250c06143e19236250c1f040019236250c000409f9236250c04f4029928600a25adc94316b504ae4a1812a8943246c4a184a094af246c4a18a569ae3246c4a18d7081d3246c4a180e88687250c48d834298eb250c48d8c748fbf246c3ef4a4b9236250c52547ff9236250c3ff47fb9286246c3fd40479236250c023403d928600f23f2c9430fc91f864a187e0804f250c01343279236250c1934a75928629d26cfc21f1df1056e714896080cb1f5c0328d9f0592097c36d852502b538363258b3e9c0b1cdc4bb4df98e6e267a3f5c98b137a28b44fa887b0fd537c614987370dde23c26f5c9950e6e27d26f2c7631b82118c5be43d787ae133a677ce650d650f5e67783d69bb3004427748ff828a23fa6ebcef90f0e097459945a984be197c2d44dd384ba2b1a6e5c75b0f361e6479d886c9277239434b49378b4e2b42132c2c304c9246e48d893b0e6624da6e1ccb1031e2cca49dc0571b8624ea6e3cdb5044d370e39b891a9b6b17ec2fc8b7e9b5337244cd4d9783fe07dc07b80ed08760112395c04f00a21cac5a44d9580ae283a4a2c9451409364e2c48d8f89f62cea661c2cd0ce62c6a65bc6b914c231ea604c50d07a60a9c4874baf8aee34ca152c72705492bde2918af6846b1d7c3e28cb718121b8c11a4bad854e32ba4adc0490089255e3348b2a895b12bc2948c89175e04e425649439286255c4a1805712b51c4638881908ddb195c5d686ed0dea330a4abc73312ad256e39b895a983b1a9c67a8bed8bfa1b5460e869708c239545f64d7f942230dc5024d69808a3994582482f905e016a6adc44504d5304e1f18873182518be1da86f5075e18ba28bc51711fd293649b8909149916b63cd879906ae16b252dc75b0bee296a6a3c6691b85350604584d49a570f5477c4d199f9e2402674c3cd09822b5a24fc727093d335e1648c50994f0f8c2704c978eca3a042a28d451a822a42639c3c71bea))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1403f451b807e28fc10f892889f3219c13d83cd0dda32945f78a9715ba17d437a86e1125a1b5460a84f918c205d4442810103222b5c078828509a200fc03f85490b0913e647284af18020db427c8191015a00fc54885b50b0913e60bc85b71e0201145778e81022a0bc43b344b590ce09ec1e686ed13ea32945f78be7152e1e8c56e898b134a17d4262832b182a0d9449684b515760db426481790b6e3c040228c3d011a0b3a264c423011201cc148895e896b1b1c0408a37143a05d43198423011213bc4ba89831e0a14145b08be90f150d9660a85f5143218dc0ba8191084601cc10f872d147e2da46d18afa8657219c2fa8ae70dea023404586370376257a13dc5f504f5000e39d80031e1d0c8636e88ce857727d450e85030a6628144da8f391de61b741ec8a18856f27d4486887b19c2217c54a88730c52137c2ca8093004d064e1b2870082e327d4502887b1c1a2264670412981c602aa02cc3d5079a011403381051c4900be2fb875b1bc2187a001c7331e8a000c017899b03261c9c60d402f80061ccc4cd802f065631ea017c733005e26547a286b90e66000c4cd85791e8a0adc74c89a702521c8439187550eb21dcc0b8805913261eb415d40599d3215e4530832107aa016430c84d50a1618fc70481ad0cb2082a15dc7330006266c74c85791e8a29f432083cd0a6d05c62c38597132e1acc2858afb023a34c2094c733000636c44cd405987aa010c020895d09ae3824080402f8e66000c4cd8f45005e1c8c35c8db0805f1ccc001899b0e762e04291857911da3d1415b887f15ee133c04689590112184c1ea8045134e05c4103805902521fe43c289a10eb210cc217851b14ae00ba094c7330006266c2bc8f450a46133c57b861307aa21fc4ac89a700b20234022860b0e762e0415b842d14c23a4c10d85370a723a9401740598f461eb43c38a61053d00be28d873315ee21fc4ac82bb134e15e429184cf07aa184c52888d5108a31ec17e8a611c820b6a001cf450e6610b42e5800309f2140c4ca8e9509ea1ccc1e98caf09a62ccc3068e37132e016404440039e8a1ccc39d842d02523a544cb8003005e0f4c2868d071dce134c59987770c1a0164044807308461f443338dc300560b546c5405987da316a017c0030e660adc017858b0f76269a011c7530bee0acc349869b096a2c34374802303061fe4599821919a60f3420284c700ee13ba017c733085a3d1409489950656000c3d1899700b226842fb87550d261b1c3dd87d1005e1b544d3899f0f16191c46840598e6604a41958003132e3a5402c87d10e66269c4ca87a31e8a00bc264899f0bea1934329861912ee2ef445a8abf1ee21d6400a464d9e8a329460a85f50cd22d4c30c818f031601140da83cd1666022c00b853701d61e12264c64711a230ba017c73313261cec14982b908fe282401789610152227c334851119123bec24989f680b31eec001cf450d720adc7a2873316c6268421788ed00061e1c3c0855d0b022ccc39087590ea6081c4c889a70f56162c26483750c9a1a9415d878b11ae236c02c8b01112a25dc39f85cf04b20a4c65042bb934e194c723405991ae235446d8b0110b2225439f8ce50a7a173c15d80e500b11a962e58b2f1b3e186a326c7330c7e193430d818f12ed13262c587ab0e66264447687310e5e3dc446a8859114a339429e83270fc200f40728d7111561a9434240038e6604a415b8f45132e3a542e584c907aa0f3453089930f6e000c3bf8753134e162c29b40038e66000c4c88f4507aa29841e683d305fa2d8c4d0855d16661dd411086c5169a18fc56b8733132623b415b898f14760cbc39f88b71602211463a853905b51b163058ef889930bf4399823714c23a4c4c989910f6e19042ae8b330eea089430686210c3e18fc2fc84c909a633042868961132a0d343f4832d066a161c3ce89a6899315742648423011213b46bc89608c831dfc26a87210c7315a430f4237808216043bf84d5099e1c8428886191c1219a4105414f96a624b471e801682531ccc7a282b70b12053c43b832b0c82269c2e5842d0eba04a45308a630fa22fdc390878713422f2c599899504ba3ac462f8ef882531ccc7a282b70b12053c43b8b01065619044d387ab085a136c1ec8c5b0d8a18e45998237133e382c4ca86671b8625dc0948f10846f1ccc60a8237031e19344bb46398e66264c3c287f90e421d644d08bcb1322265419a8eb1133e194c50c82370c721b1c39e864d033225dc5838a43131d1d761ea85810eb91b1639989a70f560adc2c48f45085a1b1429b83d50ebb11cc65284a71c62267a29bc2fd0e66264c4d388ed1e8a0adc2998e9313223dcc19a88d5108a216416d82d90a6e079419389a10bee1d5424846c585fa264c4d388ed0aba16043bd8e9316c626447b989a1066a235442288590d870c9c16c46418e6629743fe8b33044a30544cf8e0b132a16963338cb08a8b1d4c3df8aad0f0211ee2c08a60846f1cec788873f148611fa0a7cf450d7210b47a282b70b12235c0a7829f1126211c399823705fa0c64530899107aa16042398aad0936269c3d58da70f1614dc36382dd03ca1a0434b89a0846f0adc2c488d7029e0a7c44988830e6623b415b8a630fa2006c5fb87590f0e269c4d089910aba2ccc3d5878f08f610bc67282070685053e11b82b7029e) (ReplayFast.packedGroup 6 0x27343d189a3081200b42168a2f0b8e1e1430587270bea28ac3628a0f000e15647a18a3501be35b436483d5178a29844f046c5800611dc204860b0e4e00b451785c70f0a18fc36284d50c421f442b446c5800611dc204802d145e171c3c282fd07aa29844f087fd0f9e28d421c8a1a8c1700b40018477145e171c3c282fd081218fc30c83d504fe29840898ef7141e182c3e78a1a8c17000c23b89e1005a10e43dd8a3480b3079c0f580588873000c23b89cd12120cd411e858b0871171e0018477139a268c484802d0eae1d4c3b98a0f146a1f4463d89e114362d7419a82ff047a10e646a884510b210e42ee45498c321cb41e6826a82b7263c0ad89968a2b25b44fd89b301322762284cb33098e3eda250cd9b131d120604c8d6b172d11de02b802c88a3135c2698b330c1a0402204c02d0006015c7ae43ef8b021afc1e78d0a8673286c2c3858b16ba2e4c507402d9e2a0ce40168f2c8707040425781bb05490c4e1fc8c5a8623224c448887710b21374284853c84631524080402d867200b458c85a30e6e18fc4c98961173a266c3da8157008e13d4292850f132a265c6e48309131e2d543e582310b9e174c2ae85610812266426d887711ae234c7b886c706e623d472343098f6a38a41f789a70ac2001c4cc42319126223c43b8abf1c16234c4cf86c711e908be39b8dc9132e168c4b0899302ae1ed43b6830907de09642e7898f1332223c13184b1189e1d9455f8bd717d6234c2fa8e46808f168c39b896113262e744cd81570f6a23b40e3874f1d962fbc149898f01f21f2c7148997008e20f473780911522161c5a188db11ba22543f78383070208bc18883130eda055c49185cf08a211dc28287e50941011e3da885311ae0e0c1c0833f0f1a12041188311008e20ba12cc5a312c2055c4cb8dc90a2a173c4c7889317b221dc4ca8e7f09b635dc4cf414d8bea0b24570899710d21f2c2d188eb0072335c27a8b950b1a06dc47a8c4d0b8e0964674886b1b4a1b1c0a68998805b0ce439b863f0c1613d429285210a1e14a401686b39fb225dc4cd899712c2263c14b87f71b9202645cb899f10fa17d455d86a5908630c2016c60b0a420ce439b802d132618c63da899a805b182c19c802d0f96143c29287370c7e1f044bb89950c96267c2fa8abb0dba167450c83cd137d0a564b88a0d136e158428a402d8c160ce439b89930e6e13d429285210a1e14a44bb863f133626544cb89610056372432581571d0e267c31685f51576098c14a859d037626641e684cb098200b42b083d90b9e2ec461b460b952e182a068c0d1006d182e21683390c161cdc31f8bef0f961d243eb8631079a0f543a7829312ee266c4ca89930c96267c2fa864109f2286431b83450332146c02286a5020212c40dd89990c9a263a352c199052613442b88115133219344c781bb050919366f38ba315f919062fa87490fae264c4ca899b12ee2fbc3e583cd07aa1d3c14987a30656131460a83650d8e24b43208175031a05e455d80451e020db40468c3d12bd19060408089084625840ab85050066031c4058abf0f16161c2768dc88c6318fc3a48977132a09ec314c64b133d182e39b860b0dda267a305c7370c7e266c1e9874f0526188c5848bef134e14dc0b684af07d21bbc6a1898e8a6f1cdc5f789a71612264c4bb83d3096232bc11384d3121e3a0439087290bf217ec0388ae70ab60224658858712c223941128e8714990ce631f8003085a28cc29b8a2d1e2a0ce43a487a30c16262c32589f507a623e43ea8b0919ea28dc50e8f510c5212c4657822709a6157439085f90bf601c42ad80890b0e00dc4c18cc5085518a64fa83d319ea28c40018a331612278c3a487d5143a23e451b89a50f4628b44868a11086610c412788d7107a05b425783e9140a00dc5ad8f9e82db0f4c6578227121e17ec573858502da32c2305c63f1e2a168c765860a83af0f4c238846903ae32c2060c7490faa030219cc003146614dc5168f15121a13d429285210a1e14a44fa8a1d140a21ec4ba864b13162c644f189a5055615ac4de8e3918262c3c00387c110160cb419c832f14223da43168d9301062e1436b8a31086610c453a456b9632281450e82c516aa28dc4dc8f0514be0cb4766805d04c604045eb84e1146114de78a8003146618fc29b85a30b2a15ac305ccd7152e03065f780c08b2b168c29285210a1e05aa25fca0501320a642fa8a371e0a2e5c43e88771086235c13c878b0332228a0b5c0390bea2c641518e39172a05ac3818da0854717d423587c10dba0a8c50c8487097d15260d88cba8a6f26942fa863f0a6e13d429285210a1e14a455d859d07aa0f3426584c10a722b9438586dd1e0a00b40dd81750c6238e445c89290dea1be40ae8946805b1c2c2fa893514a603c40168c7915aa0a2c5738745035114e64c5852513ea14a44ba80330a1e28142908a1d09ea0f641fe80530a7206fc0788c7913c626fc3d187450f8228dc78284db10fa21dc40a88d70f92267229cc199140a28740dd89bd1676163c36989b48a6f26942fa863f10ce2b743d18a9717ce2fbc65286ed143a278c51b803b04f60f3425a84f9143218dc0cc83450a3614dc02281bb137a0b3c7018963107a2c0c5084537946e278c54b8a1d134a0404268819112723a0408a811b1cb20a144de82cf1b7202444b3428581e2)) (q (ReplayFast.packedGroup 6 0x3d74787814d141e0164515802d068e27cc21c8583166615e4576818f1436162c334825b125214242c88a2f0d92249c5d081991406076c0ee8efb019a00e221cc0031eba02f4787434780063d7478780bd054b19bc2c182a4860719bc6838c09054b2bb46e142778d6e1e120bfc19f0c9905ee2578d0282eb010c181414d9e1e000c7ae842d096215bc2ac800300b20d1c515817509aa0f540a689cd0d72394c3d189a301be15bc0038a351cae3c7408989e104fe2f142fb86c9145d05362b784b11a9205320bac4b10ade15647a18111029b05ec5768b6a80b3000c02c814d0ca63d720b5c78108f61dfa0a6c65b00b30a9402c814d11660ef20a6c2a51e2a17d402c842d0b9605340be84b102d618d42878b9b087209dc4e08b731d0239dc266817517aa2fe427c41759e2a17d4319851a82d70a9478a85f5029a05f4258872d00b205d40b586910bea16741e6840908ee05fa0bece55142105ae78a86910b96168c58c81b7054605ac3e581798e6e03620bac2a51e2a17d402c842d17aa1bb455d8cbb18c205f45618b7104da1bd4612414d854a0164216817510ee05340bc447787062b5a204c053009e3f820bcc5330b963c542fa86ed0076102455984af0a1e2b843cb8313173610e43e087d713822b5c167836b182e2a442e2804f027205fc06b8967099205e449444099e2a1bb429985cb0bea2aec2ce81d113ea28144da84f709b60f645728247045e33a4260817f0e5908be78a84b509f10746376803b0b961cdc2b08595132a264c6e4899709ee1ed426d84dd07b2024457286c70dba1f2c3c588db112a173c0a4815712c214a432080d6829b05d443b85cb054a3c5402c842d0b461bb458c81d1054605ac4dc87370ac205344b041d19e2a143c5dc81b9808e03020a6c99709f60e5412c898f029a264a0becf150b46172c2fa86ed16320a8c0b582310f961cdc5f580d882eb172c1528f150bea016421688cb08121a4423b843902ea168c1188549002a1a7c30e81d11bbe31443d184f5163205ac11785610edd05d62168059054a3c5421c86910bea167400a8101070613142608175037205f478a83cd04d617d45f384f917de24a45728b491eb2044c20182fa88ef0a9478a805908121a4446b88530b9617d431684770b3a14e439b8595132608f43e58bef0f822ba40978ce9087e24022cacb570fae2f9c55984f50d6514e615280590812214c23b88d7134a3c542fa859d079a18b429985cb0b2a2d5c63c87d717ce2acc27a8539136a22e436e8ae48b2b3c542fa89e3047a1f2c5f7846b0a5233a416744779e2a168c0db84770b2a2c6406044778b461cdc58c8e3288130a9402c840908ee14d6702898a88ef235c78a85f517aa1b1c2e58b1916a226e46f787ca887317d4257850f06262eda204c1c7054a3c5402c85f517aa1b1c46b86ed0dba2aec3e58ab30b160ea63d1878a854b015c02c41df9566321457087cd059d056e0ef8bd9007103660ad899280b3000c7878f5d0bea31740018f5d0bea3c3c1e983d5079a01ec02c84cd04fe047405ec6b90f0901ee1c18cd480b3000c7ae8f0f07a6016408084af054a05d45cc4059800603647ae85f51e1e1cb4268805902f22e6202cc003137610244f08f5d002a273419789a305fe17d43968a3907aa3c3c13f803f079a2424216807b0ab2283c05e85910c3628bc1d4869f085e016416c8847109220f44548bab15961a1205ec003137610244f089cd065e268c17f8a391eba0f542fa8f0f04fe00fc1e683d3121210b40c486170efe39843d18a2f075210bc02c82d9108e211441a883d10a209c47dc8bab070202f40cc89730a22318206cc0031eba0f4c4f983cd07aa0f0420489e10bea268c787802d0b062ccc2bc84c3098e2bb450d872d002a335430d8b4d0b6e27344dd818f0f4601dc197898905a2357401d80d907b225cc47d8ceb0fda3382204ca631e1d0c461fd8706805b00b420486b906210ea65178583075210cc5608a0e86331c9c2fc85fb0c1e3502188c409005a18fc18883190e4229943bf8db10b022ccc112822119623be218cc02d08120c4431f8b2f0c3618641ea8319166615e46cf431988ee000c016863f08120c4430c87090ea628d43ac89cd0e460f341ea8b2f13e6186c5b18a2f1ca6283c3c382fd044a2cd453084d113c213d421c833514362bdc69189731406165c5e189bb063228ac3648aa316510c6662c8c61036e0642188c00308ee10242e385f7145e0c444e6802d063215e450d856f141e1dc43bd85351345171e00184770622273401683190af2286c2b78a0f0ee21dec4d184090c7e10b430d8de1145e14d65318a5d13c228d417f8438862318fc204802d06322ccc2db8101000611dc3b8877b0b061e8c21686b1145e15242bc8a1b0c7e2ccc2db856f141e15742fc85f514560c44658862113e6131c5318a5d146a162c12788d710ee382c5018efb012202bc58a43118bea28ac2fc87290202286c308818f0432262417c864b00e227cc269850d0a4e298c27a8a031a7225cc4f08311174d0c663d1800308ee268c204802d0c7e10b42e387590f0a0bf4749831902f60f540aa89e1141e1864310849b0e4e17e42fd818909aa133c040808909ea179c4b98a1b0556055c1388837112a174c29a85d48b8f1024016863f085a171c2fb87551bc216422e3c00308ee) (ReplayFast.packedGroup 6 0x34c06680d100b200b44868975145a27d4502887b134a00cc26f8d4d10f221f44328815081e333c1d680c280df04043a7816d01e22b5c7228d8b00de127a0b6c3cd11150556287806d1d9605541e689d082ab03c40578d8a81a7011c06680d1004601642168525056226f45ec803701a6230c47483d30cd61e8c160842b084e094424d83ed095e36ec0aa87950aba178c4ed8a1d130605b42c386d31ea22c5a158c023008e034402c842d1e2a1cdc29288c311d20f4c335898f1d96350c2158251095e36ec48785e308d20ef429b858484a30f4c213842b090e10041f4822683c3343c69d41558bee1a9c4d78de10c35011e0aa80d10046011c58c8534808f09cc06680d10046016401680471e2a2e743328251077a06844ba8a2d0182281471c84f50a4a001c3e0887b13ea26d46aa8b0e83431cdc4c98961132e3724184404781a23c54011850f02aa09cc06680d10cca0304023853482ab0334068802300b205540d0873713260dbc0cd81db9c5a267a0cdc7d706de066a0d0c97513c628b41b787d713ea2d04502819b91822acc78a83d5079a107a0aac059004603440668273038e0dd40a641518f822a1471584890445053678a82cf005619944758ae10e6e0dda069c0d11e29033606880230a523c547038059004603440168f150a5238d406982c705962e740668535017610b43e58a550cca053439b89e3145a26f42a58a310bee354c3538c7d1bc105363e58293133e23c407c819f160e1b1c5e889ac819b12bc01180d3058e0344294802d00b23c5471a853501760ef40a680cd02aa1cdc4cf88f1132a265c6e4815082ab12bc25889f5136a28b450289bd02a313dc0cf838c829b0344011802d00b23c54069852915e612c426184af0e4e0b2c1638f150a5238d405d87a30e86186435387c10f96281c6f8892e826326a451640d38046034478a86651635034602b8022819b0f4c4758cf70cd60fa426b82a701a102f66af85c4810b1714678406d80da0f34663406d895e331c3ca8b888047000c7878f5d017a008c0f6402f8f7e0212011c003029a283c0178a2f085e10cc78780bd1eba160c576854513c22ccc103855d0046226c42289090f76299409682fd019a2732017c0031e1e02f40a88f5c804702f40018f5d1e1e0534507805914562424016842d00da273401780d30b062ccc57682070252008a069c003017a3d740f68f0e80db02f40018f5d1e1e1eec096402f817a3c3c3dd806c804728bc2fb802f091a1a4c26189f30d8e008c7b2406d8006273405e89a31eba3c3c0a68a0f00b228ac5b18a2f010a278403680d30a7a157455240d39e1e000c7ae80bd01a6038635c8e9881a7161c00189a3139a3c3c7ae80bd010a278417f80d300b228ac0168a1b1a7239d42578799065a1b1c2ee8625108a0f6442884eb189610e2042c54515da160c5b2406d910e206c44184310866000c484802d085a0bfc7b082dd065a0ccc197833103d6079c34089bb0156246c3128627010a01b41ec81990122316c078829081a702f400189a31eba3c3c0a68a0f00b228ac48487a3025a2d8c4e68a2f086610c406987810a8a1dfc17e89e10aba2ccc10380e1113604a4098853d110e206c16e82db03d607a41998379123602ac042810c8263038444d80bd1e1e034c74c80030f460164515802d0b0e34e473a8af5095e1e6445086c7153a13ca094c42f086600b40728a5701c602ac36681a081c33c3c3d180031eba034c3bf8b33040e157405e854513c21e0417e814d141e2d8c517842f086604b44e68909108a033606682d905ba0ccc1988128819b216442281eb064e295c6a88e74817b000c7ae8f0f017a1ae43d1877f02d615e47bb40bd800628d47ae8f0f029a283c02c8a2b005a10b406680bd13e6034c0aa8ba1140612bc070813114ee23643c58db1067104c6257800313123d7402c8a2b005a10b45d286250c4e26ec1ec819918b6227c3ca80f1015e362c148838705a903860018059145602f44f98a35005a0534507842d1eba03344c480d302aa2e8450184af13463c3c3c285791436162c531878b13c20ac446b817f173e26ec312862707b206643ca8c5b113e02bc0788ed281a7000c7ae86b91e1d02f600180cd131228d47ae8f0f029a283c02c8a2b085a0f4c0988a2f01a602f4364842f086210cc0018909005a10b42ae8b330af2081c3068a1b0b16093c49388d711aa066c5cf88590c4a14f41ec8c5b00ce009c3ef80e10fc1034e06680031eba3c3c35c8c1b0cce17ec6478cb0819b000c7ae8f0f085a076c35c80cd0cde050465883ef166903367878db1085a000c02c8a2b1eba28d40aa81db05fa3c3c0a68a0f1212286c2c5878b11aa211442c80cd0aba16043bd8a611d262d8c4f089cd145e0cd436140cd885a000c02c8a2b1eba28d40aa8a1b03b63c3c3bf8669005a000c02c8a2b029a283c2c5878b11ae2e7c313819913e62e8450184af1eba3c3c06689e114c20e6c1cf83d503c2133c26a80d30071055636386c90a6228ba066c003029a283c2c589f313463d747878059145600b42168ba10f16280c46b88db095e2e7c44a86250c4e0f640cc80cd08ee0f540aa84cf093613d428885d302ae25ca23bc4af1d2601144e6811d0a0e2bbc21cc51112e503361128221114e077401c80cd15b10d1e2c08b330ef63c4a0edc003146a))) (q (q (ReplayFast.packedGroup 6 0x9c2198607086200b4363810b145a0adc366801910b6292a085c7c112fa1c8434c8e3d068a088a06bc02300ca1f2c3a98f1512fa0ef43af862d000e011c2d180d316aa3efc0d08a05136a207c4f140d3859221a2068c7b502ae2c72032c05701a2019402380230e4a1c84016842d1f8237ac78a80d30caa3f7c29a8abb033216741e080d70d8e2b941ec8f5900a23f3c0988737132e13fc670885f10e6136c61b858f02fa042c1de41318f12008c016842d140a13fc670885f10e6136c6bf8f0502171d942b385211ebd035e01187250e423c5432a8fdf0a6a3f0401680d7134a2e7450284ff0f123c1463c82af00661e244c18a550f16235c407882516c209bc0e440d780461c943908f150caa3f7c29a8fc10e6e265c06b83bd11a6235c46e88770fde31e40e8899302fa333428040d7973a3c52069cf151bd603447e080650f12011c01680d301ae1e8c612853502161cdc3d48f2715f2264a085c789140a28b427f8dbd02e225144208f0481af034c6f580d11f821e24023802d085a035c5028a2d026236f40be85871e0a20142b38cdd0aa5035e0698f151bd6011c0168737132e267c6e88b9d0779034e78a8deb01a23f040328789008e008c21680d70e6e26b45ce87611e4e034c0be40d78d8e3c547a886a71aa60cbc49d40d38d8e3c543c48737132e26b427f8b9d0d4e354c63c8697077a096447240d180ca16f4066c057034d0196032809380ae3efa032c0570f12011c01187211e2a019432a80931f8203343d188671bbe13d42908293077a29543d38b19140a3c142408aba819b024c7e08f1500ca37ac3c48047019a269450284ff173a12fa066c0931f823c5403286551bd6011c39b899709fe2e741de81a116321aca049cf1500ca19543c4804700461c8421685291c6a2d5c58d891515760a4c3d181990b3a0f340668737132e03e44c98b0704ea1b1c41e8ae511ae3ae47ac8b451b1a3f3c1de809302f9033678a80650caa008c39085291c6a011c55d859d079a06645ab89150f462c6c1498789085a263450289e3160e09d4363883d15ca235c75c8f59168a3a147e78a1d01271d944a440659bd63c543c4804700462e7433283bd00ca14a471a8b57163614d452a829301261cdc4c68d7b1459024e3c480f90126264a032cf15173a0ef46f58047004600b47e0809700ce141429a876100ca05f471c8a5504b1025e0ed8737128628b202ccd631a75011e023850f004600b402b80591f7a00ec78a8535173a199470383bd1e3e2d5c3e58293012e26f44f189a5019a28b40bf854b02fa1d8451840cd80ae3c543328b57173a3ef428787230e42028c5a984b516da300406b811b0bbd025e02c8057008e3ef478a86651e3e0a4c2878e070f962acc0118b57173a27241de853500761c8c390842d0e6e263c4c980f901260c4c13d80a316a619045b6810b12c6177a049c99f033e05fc583817d0ec226b202cc057008e143c0cd80590ce606e478a405980ae3c5402380570336143c4af814c808f143c01187250c9e3b2c01d805712fa016463c86651c0e2954570853505520ef46f58fc10066141404983c1012e34ec04880cd133a011a066c0330a1e381c3e5866500461c8401688111016209c4328abf19c2104c1ec849b178e161c3c586c7019a1a9c41f8f50819b1c6430d824d0312073204bc66515c2024c1e683d50a1e3b2c39287230e42053c5a980b106da30f44e08afb07d618cc09f807f06560d92049c6651566143c765827b198d01662568c8b058e06aa023ce4b13c5009e5ee8a308047034478a804701a23efc011842d004e17ec02c86a71b8237846a940598046009c3ca84af01a603340688059005a0ccc0118b9d004e1e5425780d3019a034402c802d00ce008c3328b9d18f200b402c80d1019a034c0138795096212bc04b87371c0e1f045c684f5056205440be83bd132a265c4cf896101261b1c2c4893e812f25d451689f51462281443d8a1109fe20a43e5897d00de1b1c63c8b550cca1f0404b402781a60334068802300b200b4216810102aa0de40138b9d1c0e019a037c975145a27d450289b51b79019e1de87cb06621cdc4ba8a2d13ea28147a88f051b79009e01180cd00de0e1c2fc8067085a0164069810102aa0de406882c50a6a0b0401684f50a421d1c3a283bd05621f2c52a802707360f04198873712ea28b47a88170804f0164011852101a61f2c2fc80670e520404066802d00062b9c18c808b0ae2045403f8a07004e024439b81ad06110ac606880230a420ef429a80d3019a01640168007004e1cdc4ca8997133e25846e48dbd0d8e025e5c68150804f03440be80230a420ef427a80d3019a0164016890d12ea28b45188a0505620c9c2188433012e009a1cdc6210322010c6cf4387858a040456b83cd02da1d1c64043798bee1a9c56b869318b61254130406f80b2008c06680d302aa0344016806f0cda3b2c19985f70d4e33a430c43339d9614841de8b55065e1cdc198c9951b9206b2197cecb0a4213d451689f510f615aa12cc7370ac209644c94327945a27d450289b5071901be011806f0bf20f3416ec665190101be06680590046034c0aa80f11b1602440808ad70bee0b74037430989ea279c4aa800b13d10b76011852109ea034c06680d100b200b429a83bd0cca1d2c1588737132a37243e081ac8563) (ReplayFast.packedGroup 6 0x334469d89a50122141c10589cf1022202c63e8a77157e1e94518410b8cca3ef458c80ff058a2b8207fc50f0181031e06280c70a322c243358ac501fe385c4c18ba91a86287454487a3146e1bb425783d3003232bc13e8795193615747a889db09362d2a07fc0c70cd6146458480c1095e0f4c6e340c78dda1494063866b168e350c12840c7945a031451b89bd018e14bc6238fab1a02262c4f18293033e14ac50e864d1422258c573817c818f0dbc0628d751c7103160628525018e2fba069c23f12a1031e33880c581a603144c580ff0e4625f450e89f5040e281427b800701ae26d43e0874b0526042c608892512ea260c0198233145a3ce443d864b10ea21e443e885910ca20540018ce1018e194429d4233924a1c843e0897d0dba1a6471e8e2b07ee26fa085c7c10e9214a41038a05137a1f0407f874b05260314390897d143a27d427b800701ae25d44898395013208cc43e86dd0d4a18da07fc0ff018b031478a40ff81a6081c3e0810b046603fc574846b04960e3c6214233840e1f04516874b1fb20b2c0a8ce191379042e4c580d312fa28744fa8207140a13dc00389b5044e28b479c864b10f229dc08583771ea605443638b3e844f25f436e812f01560542105c0331339081e3e08ab301a7199478340c58cda081c151800701ae081c502897d136a28744fa866d028625d428280d31306278c79c8a2d10ea21f443b887b10b2205442187c1184a19144de8f69167a269440f80991b26020c1968233139e03145c286c7127e102c001880101d1081e3368ac883b71d7c70841d18bf20ec430c41cd9efe17d432a8c7083971cdc6d441c98ebe2fca0d0c76903420ef20dcc00311bd03fe75a812f0e420d5c1ac80170cb61a641f88c0d01fe0e3c59041ad93d616e450b40318eaa12c42b7803101ea35246ad845683570fd461141a99e8a3d720c4c08d0d6d040e2c08b330ade1d6474981031ab105f61e98bcb0e4e36d20b9cd1d14c505c63d187b111fa29920aac73b02a9056e39384d082ab1ccc47b414d8ec6010c12e81f716fa290202ccdbb00b230020a5c663058a0df42c6888d02b5050e1668b1a826b12bc2878dbb121e1612006c5f50cca1bb41c18ad7182a23940068767026a008c0dd8b9b029e10d461e4135982a23940c88225043e04d41ae8c54826b17d4332870b029e2da2098c8e51c7504a62fb86a70f79042e2948bee81cb0d7c5c284971ea622c40a1813f1b05035e71f899881930efc13540ab80a6013c2e0402f8ea600ba016c5f5183602aa011c5f5184e186a006c6531839000e0018023001a00b451787551e1d02fe391872100df01041ea820b1c121352032c85910e9011e5308dd4805b008c032802d104201ba016c003001a3d7401180bf0eae000c6ca842f086200343a98a350eb2273402389e10fa20194484802d0d7202ac51589a30d9203245308cb70f0e286c5ae855d1666081c12e8ef90cd2262406889bb01ae1e4c196834307420c1c67280e3057e0e8c44389730292166206bc003001a242446b88d5173e2164094853c81a33cfc2f040c98d72008c39183d5046d02fe0068f0e80cb00347878003001a011c4f0806500de27cc5018023005a1d5c3a98d95146a02ac515809709ea25a47988167196e15e469940ab8d721f44652865314c232dc6eb409787c620a2037c00d00063d72032c00d00063d7400680230e42306c78740478006003402389cd001a008c3ac8f0e808f000c0068023008e0cd4032404780060034011804700cb28d43a98f0e808f00340118f33008e1e2416b83750006003433d80230e46283c3b387cf00ca01bc4238845101e209441e886310ee23540558cf90f261b24515809710fe3d743298aea812f000c006867b00461e2416b8767012e26243648a2b0da21b1c2bc87cf141e10bc21885cb06ea1c840168973056a02fc50180c913e625a4019859b186e35c41ec886f143218f423c8a25033218240e440c99b6619742558705044502fe001800d12e628ac2bc87cf06ea008c3918721005a10b42858d230932133c04089f3078200cc05f809109da13bc2d583d91c9e347c20640bf856a319405f837b02961ffc0b940ab8af2161c2cb8a030a16348c57d85ed019204d47274097801a008c39080030d8e1b24515865f1b3218dc4dd81991c06268a037c003001a242416d82d901c603940f481e701550196006800300dd011e001800d1436011c507858b047a2354422885900ca01be17f89a280cb000c006890908a5011e0068f330045003602b8023001a3c5400cc5250e461c843358226801b008c02380650f9625f43a983bd1bd63c5406b800d1bfe3f042828019004f1cdc33286b28033008c03287cb0ea6035c29a8deb001a37fc7e0803312fa0ef428287c31e2a001c0be80470e4200b450289a5055e31e43328fbf012e0e5434c86dd157621e41ec81990395003606b802300ca1f2c3a98f151bd625f41de800702fa011c3908e070f82199427a85290e9606a47e082cf0d76006400687370ac2265c4c980d1133d003601180650f96035c3a98f150cca381c29487c10e960b3c390897d03521aec00c8007008e00b4006806e80331b74085400d804601943e58753134a3c5470385291f821d7c316800702fa011c50289e3001a199406b872112fa1f040d486bb0e960b3c27a85350eb6)) (q (ReplayFast.packedGroup 6 0x28d21b2c433085e38921acc6690c3108ae12d822a86af18146fd434b84c62fac53386010bfe28a40578ebf05210d162868cfa86871e1446281f7166509d636b87bb04ea1e6a19bc6d714e5040e2c18102866730b433c813f0226003a198c0f7187d07e633781f8865f1bdc37c87db0d7e1adc530857f15b50cae1248145092e005a193c7db1876011a18cc25f12ad05ce3ed817314c215f425486bf0bde0e7438d41738fb605cc18c86b70e1a1f8a18cc4a90fb6390c02387130bc905ce3ed81730f0e2a6435b430983fa07dc6cb8017086e34d44ad40d781ae2662183c34b0979035e06b8733141d0b7e5408af503250b5e6b982f0859b2d7c22542c98232051a15bccdd166a0be215ac6570bea2cbc35c86ed1e1d0ac61438e2083b31d8c07781d904d603f4093894103fa005a018c4a30ade00c413589b08307191c59f40778eb6383c3d0869505d212bc34a86931efa060c6d683cd00ee13ca157c50f13a10aa6475852516120b3a151c8590503000c29d40318ade00c43bc89e484fb099c26884cf0112023457583d50bf609fa0bec52702f905c63d187b11eee23f40b8827903da06a213cc279139a001c5078a7d143615746ed8b330442089413e8ae91cea28ac14b8281171a2a047398a030352000c29d888310ee382c2d289f285032784574828084fb2ccc11282211bb609e453e827d03260a5e4858af484fb376c4e689e1087e09f400b814517c20a060d485a5145626ec77c808f0c7e19a438d89890d8e1094012427d8dca289c38b808f0cce06a213cce891b6d09d61b18361002e1b8c1af86a915ea123c34b82df1b5509be36e865318fd06960d2833704e9096628983f30cba2e3c4eb84bb015e13ba129c737018d0936375886c8497064465842378bf61ca447281910e1e05d2040c4d5010225ba01bc66707a6147c25581970856063c01b422f95da023422841978cce0f4c28f84ab1cca2eb42f84035806a099425d4173832e2b1a0b3c1670af2148c5d78d651d4e05ca103cdfd0a520b1c5f241f9831e32c205ec28104d62cc44d5876319ce07e45ff840306da005c61f825503fa02f433b8e7d1ca2077438c84170842284c26940bd988a373c05e807509d907e625783ab09a2134c64b846d0b0a045453840c184c603bc3b284b119ce30fc1b989170ae2030474041f58ec607fc6168c4916f907265508c3682a314842b38be30eca12c40fc82671c2203f20a1cb5f16b104a63ea8d7c81cb1f04574407d8f821d7c07281c880f3098c3c7878b065a1b1c7238b370d4e3e742fb8bd70ec61a54523807d03fa01e46c140ff8fae2ac2063c0570039031632a8ae281831aac0fb80fd0d2e275422180168097124c14681451625007678a8b9d003a012c50280c713ea031451b8a1d1e0a26e427b80ff1c7203042588143145a21ec094826317ae28c47a884e1191a0b1446b898b0c96349a094c04b018a007407f897513723c144f18129146d050e060801d01fe03140258e3912ea26e478289e3146e17d43f381298c5a3b3467c88dd0fde16ca060c01d01fe260c0258a05018e27d450e84f7018a26e47828a3701ae04a458e85cf018228b2094c55d018a035c00e80ff1306012c71c8975140a031c4fa8a1d09ee19944f18a37134a0aac28389cf04c6050c09485f507063f7c55d898b0376167401984cb079a13a4006809115ce012403f4129818a035c51b804b140a00744f18a1d01fe25d44d28507139e38e406389f509ee26e47828a2d1e7221dc46b8c8d025228c20a1c0c501ae28dc0258a05003a278c50e80ff12ea269428389cf1c72031c4fa84f70cca3b2c4c58143145a04a432580971461050e1338ecb0bea0e0c55d800d09a206ec0458ae681ff199407f85bd1379042e2fa8fdf164e290c1be862f01e103fe33280ff0286262a07fc01d13c60a740e382730cca287402580c7018a28dc07f8a2d0bea245455d827b0332293c3268409142222142948963125103fe00e89e3053a071c0628a37067609cc50e804b018e188c0bf87eb1c36284436385f70d4e155c6a9401d8096031c00e8a2d0cca31e458c87d7137a262c3a582cb1285007632a8ae31632262c63c89bd0bea195400e80d7009628140638a1d16ae2aec14b897503322412060c893111e21dc55f8c371b0e220200ec0ff145a17d4060866516ae25d40258a05018e28740628f05146e31e458c8c0d137a269455d8293013206646c7827907b220f4572870b11ae1b1c00e8f2b0f2503fe3328b570096031c63c8b1902a103067318ae2809703fc025850f17cd012e07f804b095e17d4332810b0a1e0304481814e821703fc02584af0cca17d45a9810b018a143c06089c1029e0fe4058836d03ea2b5c00683eb05222b9c0458c02809703fc063810b0cca2b1450e80c5146e14740258f1f17ce26f414989e3003e035c3268199045e233a00fc04b08ea14745f386650bea2d4c01d8ac5096e007c4e08253182e12e207fc10b131619945628a1d018e27d40628a37145a192c07f851d1e3e319c4d28293058e278c4de854b02fe28c450885f70d4e28f44b1801f1262005a07fc665156a25d4516810b1316199456280c7018a28dc4f189b9130603fc15a820715c201b44d287610eca28c43168ecd05fe215a103c665158a287406389f50a0a042c4c58a2d0c96031451b80d7095e) (ReplayFast.packedGroup 6 0x10430183c7079a0ec41d788bf056613bc2758963011a3adc4c380a7092e1712033c76301dd01660658763095e339c010803100b2011403380bd019e03be135868d150d033e3b184af19ce032c02c804500ce008436389170c060f2421d8dbb019206ac3be82b31bea2ccc73283d907da0fe400b80a71522161c12687cb13e21e2c7de88d70e822e7c31288c6817b1d8c03889170c0610ec19e405981961d8c2578ce70a1e00c40fb8059099e300405e806d8e5209ac1d88d0c80b300c4257850f019603bc18d81f700861d8c02e80591a8a1ca41358d0d14b2287c1da858509de13ac23e80cf0bae1d3202cc031095e143c06580ef062a0c6c0fb80430ec6339c02e82e5122e2f5c02c806c81df07dc3b182f305e21ca41358d0d14b20ed46ec40cb8ec612bc287802100621a2c72882f10d5600fc02a8304804300c43b1805d166e040401081f701de1ca413581150a1e05340a88045121e0f1c1e683af117e0234065817a82a311c420c414d8d26291c21d890f0089045601080ef05de09ac3948031166e01340fe81f702021d8c02e81150d26291c21d8441008a002448785210a5225ec6df85bf028e046c08b84d4827b1d8c1a141358b7e051a093c83d112a2c4428a411580ae1a9c78a40ef80ae00c459b810117ae04d2065cb331e2901360fe81f70ec603bc4388e81002e123c4a0804d05de14b2010c031166e1d8c01080590e52389c13540598ec6245c07e8126804300c459b87630042016405ec91700e20bea02cc059004200c459b81010ec61ca4135869d0762133c2948df519ba260202cc02100621d8c02a80bd0d562cdc3b188c50d2a3a4c18b87290c0601c470040218042016405ec47108c61a5a02cc0310ec6008402a8059062e1aac462402180622cdc080876309a213542928a6f004101663b180450d5a00c43b18045166e040402e87290c0617dc61c805900db02f42c2405982b6135429280208063032c02e876300620bb4175891700da040407e8071009204f402c86ab0d2e0454223884d08c6135208ac403091e2a12065c76300620bac036891701fa04045eb804900e20bb417083070db20dbc58c86ab0042053434b8b8b09a901b63b1803105d6245c1768ce70c0a12c4403804114f21242018c763006201b467381ff157a29e45be8c0f060e015c624407983fe1fcc6f2406d80621d8c02e810100da01e448b860305d20544287836d00b21a741d883b5088236ec48784d3196613bc5e081150b8a175c065874c82a3015c3b18079122e0ba4301815114f21a6a0a8c01d0ec601e448b806d00620cb41d88441022a1f2c0a884110aba06043d48e4a830310b406b8737132e165c6e28d8c82a3017400e80930a42052e29481a0822b0d8c1b0800881831ee425140bd82021484094852b022a34945bf4079820226bc327406d82023a8c00e806d060e1d8c48b860308820ba436c869c80cf143c106405986ce3612018c7630962339c01884b10ec60c1c7a084430ada3a042ad831703ee0cac17c8729064900c63b184b119ce03bc003805d0806361403c8b7b0ab2111454381150bfa00c4290812880631d8c2588ce7006203bc003805d0b820164287806680f31d8c2588ce7006200747408ca900db26bc6fe4067817a0b3c477405d80f2030402b801d1bfa01e40038057003a0544131876509621cb42fa805d0302052c163806d00cd06060a58d43058e0b0403c805704c61d94258872d0a4a0f9c01f8c730c9e17ec2fa8cfb0cd603f41d5825106b608720a5c8ef00f2098c3b284b10e5a052c02e864f0bf617d42fc896517ca108c0c084c70309060603c82630eca12c439685fb0bf203f402e805709aa15b42b88a0115ce30147c18236829714845f18f670e9d04d66fe801c80bb01e402b801d000e1f2c077876504c62f6416289ef00ba0cb41a486730b7a1d3c570874b007213d429081cb0f4604d475687f1111e06042ae8e8112d6096c0f18735031e052c4f6418180ba2f6416280790ce62b84131876501de27bc2de8039026a12c43968b910302250407a837b01f9052e5108ca7144504d61438d9d1c92277a02ecb23058a01e402b801d04c61d94258872d01de01741458fa101fa0ee417382071b3901f67d881f480f301f403c80c6822b0404294885c82230e140a540799d3a01e207bc111022a3002072c8590ac20a0203ccdfd0ed2039407b813500f2393209ac66507a623ac2928d4304a2326c253813480f31f2c06b858b0cca1da4072854f01ee01e41628ae1037501e633285bd01ee0a0c1578d3b012201e446b820b901e1cdc4c9897712c22654282820a80f31f2c06b858b0ed203942a780f70e6e01e2141c0f70f96035c2c5876901ca153c0ddc7370cca16f44cf807915420f0a033c7690e6e019c29a86291bd503de072876901ae1f2c1318dfd056a19542fa85bd07063f7c5eb8c950a9e03dc0e58abb037616741e6800d0d3e1af4573808b00923934142807f0ac2345c04882b109ea0b5c17e876f1196233443b88951b2225aa07bc263056a19541c18bd70bea32941668beb1fbe0a0c0a78313187a00340dd86bd1ca203dc16b42838cb62b841ae835b05060c44004435f91ca3e0c17840e58a422a5c6fe407d8ebe0d7c072807c839307246c6437b802612cc56183b306f3133c5d984d486ef18b44e643738f96)))) (q (q (q (ReplayFast.packedGroup 6 0x267a008c01104a6265a008c00f0022094c4b04011800e035c0ab80c709ee1ed45ba400f80ae37aa005c057003a37e402b897d00b20ef43278057003a143c70387cb0cca2acc3d18ae105260024316897d066a003c2de809300161cdc29a89ad1a9d003e02b801d1c0a015c00e864f055e34ec048850f1c0e1f2c7e080090c5a333410588528017015c0058293034e2b82005c057003a1f2c39b800b1e2a25dc4c9899b0d4e3e740bf8d3b03c20f345f880d68017015c00e873704e600aa004c25300120174007809300162c643eb899f12ee0dbc40b8e2c8017264c129800b12fa015c318801c8017015c00e8735001e002402e873b00160dcc003897d002228844ff8a171c0e015c29482950039004639d800b06e625f400380d7001e015c47c801d039600444fe8a1513da039443a8e7e8023015c00e800f06ea1cec005837312fa0174049814b1c0d002e063805d01260cec1ba800b11ae20f439b8dfd00ba024c19d8375001e00244cf8b9d1336387406c85a312ed002e3c4800900ba003c005878d1ef2239c5ce81ca801f193c00780130bf20f3400885a305b90046287800f095e05b2007c4af0022384400c850f0012017400789d11a760784059400f802217ec018818d1bd207cc007800900ba168c0e182f1045231a2018c031095e00442fd850f008a0f540a88d36806312bc0088e110eca035c13585fb113a0074004805d03b60064287803f121e34ec0f080b3011a33bc4f880090f96002c39b89ad0062266a008c00f04d6143c2578009001601740088423015a0d1426984d1007200fc2b881210af60c04042805304060bc41b8866515660e4457040398022108c01c8e7900ba019c332850f15c2077c1678ae31d2d019e2878c850cda2b1474b4039802239e42578423068a00e428784d109a6003c1358009001601743b28a7b17ca325c10e8ac315662ffc1c8823b0c2207741674011801e09ac28784af0012002c02e8a9109de01fc249808b011205a446188eb07a619ac02b80191dae00441f382a90d7a07e2008ccaf02ea16140eb81510495003e28784af0012003c0388075068a2d3a007c0f7095e38443b28011001e04fc548405197360db47d740278bea008c55d8409037d008601d8d568013193c01080090eca12c40e640218042015c004864f056a00ec32a85f511660174013804d04f60f341358051095e143c3cb8b9b12be270460b80a31a32171409c813f12ce0d7c49440518c9e1954004805d004e013413d83cd00ae007401082b5007617d44598abb0812034c0df8885004624a437a8ae507fa014420180b900ce259c087811905e1019e02e80558342024a013c057003a193c32a82b5116600245ab87d717ce2acc27a8026809b2b7c6294021869e0082018c58b01ca318a004cb1900ae00c445986631566143c257891d0bea32945a98907036a244400483cd002a232402481b103163b847784049811603aa018c8b300ba024c1c2805703420072010c75f0cb61b7409787c11d422eec27e822308d61c7424981d30c75002e02e803100421b1c024800b0962035c0808c2d0cf2044c06f8055009a128c75180c10d6a1e8c3e58cfd1b8225fc2168ce311a9013602a80310016040433c84b1185a044c007805101be01e419980d700920084363801d039601344c287cb0d56370421680670a86382442c881711aa0ea2033c7cb03961b1c216884d0a86135c44188590a4a2e7c46a878b0f4e1b547ce81ac80ab00c400581010cf212c46168113001e04cc03c83330a42015c2f687d9009b19e4616811300f9002e010876319ce002c198800b00621d8c48b860305de019c34d83b1009a015466d404d80161d8c48b82ef0c06019c34d83b1087610b4673804d01be25f41bc80d700920084363855d0b0a128c06087a30f96281c29f88190f15019e3558021001603b461f400b8ec6339c010803100ba019c48b800b0d161a2417882290fe601b41e483cd008a270c0ca811d02b21b6c37a86f90de613440e2874b083607ea036c4d5099e04745d9400b8ec600c40108067122e339c00580b700da134c26a80a70a4202f2053c0a7094501b61e4806d008902f6292804d00921d8c48b8021098e161421d80c9092a1b5413040b78ec6339c018802100ce013400586031bea14a44be80b7017a07dc02283c90efa3c5205ec6030ec60bc434d8a930762133a026c04d14b102de2518a6b014f1dec59981f705e1016672580c680171d8c018802100ce180c673804900ba002c08e811f011a045c17881d912f607f434780a70996016405b80170dfa2b8c09440b7892e122c2f540a78ec600c40108067122e0124064890f092a14842928261002e1b9c09a400b80620084033876300160ec4347805509a9002e01086d700920174018802100ce180c3b1800b0a5225ec29084f519ce1a6c02680d7122e0b8c15986c70f9616fc50380a70f0a048c00e8149187e05745558a5511ae049c46d40a7898e046c0648147092a0022005c76319ce00c401080670c061a6c026803f0092243c26883c71666399408d800b00b31b5c2df8147187d002e06b80490042017404880b70dae00740e586c700161d3437d874e80171f2c1658aab1bd6295474d88d7001620f427b89d880930084018876300ba12bc67380cb00b2029c0248066814f12bc287890f007e) (ReplayFast.packedGroup 6 0x36650480b9018a06cc4c982b912c2036473d872501e203944d38b770f41039605c8a0913260ae44b08995052602a413284bb019e0ab406280d901b629dc73d8263036606643238b8301aa26846d6892a81b739ec078826313261edc46c8ed91912161c7b940d9941202e40d989930572258406a8c89028a124c5bc40d5913e02e2062c293017228244c982b912c202a43db80c5051e034c44f832d017203c413187250e5226541498a0913260ae44b080a904ca12ec06782ad0c8e0f641fa8dad03263d3c6e689a11c5e24aa069c0b913260ae44b0832b1911033e0db8ead051e1ca407883f91da20cac27940cd89b236a40aa8a09017206640db82ad019a2654323838c819b264c15c80c712c1032e2ad80d6818f282406380b4819305f44ca40c782fa0f4c29382a7121e2b9a062c0a905860a32057c7290c0206f42ff80af052100260048cb8818300240b840bd801209e205cc00908fd02de0048978816b00240d440b3801234e2058c009067102b6004894c814f00244b4402580120092051c0091231028600489c4812b00247bb409380121772042c009154d01f60048f3080f3002465a4077801223ea02fc00900bd01d60048b5c80e3002416a406d80122622034c0091435019e004890880cb00244f0405d801228ba02cc00905a1015e00482d280ab00244dd4051801228ca027c00913e501360048a02809300244d1403f801225ca018c009145500a60048a24804f26942b0899a803f002400f8cad0dae1d6c13a87bb0d52308452e8029063e009c53040298f763084354875b04ea1b5c00381210646088410d82971cd6180c5b38e82804f1e6c2318e5a803f1b5c3ad801f0f8a16b400f87c50eb617dc36b86a70d26009c0038217094a21340148f49002e0d8c7c54029803e1f1436b86a7004e085c252875b0bee1a4c00384a90776111c3cf8c070bb607c40a6401f803e1d6c01381fd0dae1a9c1ab85f70d2600a41b18017088204045434029803e009c36b86a70eb60d5c2fb8693061200a467a861f0cd23e02014c75b0dae1a9c2fb8693000e21342478ebc803f00c43ad86d7003e1f1c3cc401f8eb617dc36b86a70d26001c013804d02ee187c42680490cce3324334863f007e00c400f802902aa035c10b8af50f463e1c45a88730e5e0aea026c75b0bee1b5c3538693000e009c0248667199200fc0148669003e055412081071d8e0cdc397891280931a9c2fb8048807f1d6c2fb86d70d4e1a4c0138007007e199c024c61b153633d201fc75b0bee1b5c3538693004e33243b5875b0bee1b5c3538693199200c401480270cd200ec01f89cb0f8e362476389d31a5e3c5c38d817704020e4c30f80b901b6132c06a403f80121b5c2fb875b0d4e1a4c6648027042e1eec787403180521d6c2fb86d70d4e1a4c0138007091e02ac4268f7480531b5c2fb875b004e00a43d0803105d2383a018c75b0dae00a43d08f490d4e17dc01381770c362fd4333807680531a9c36b85f71b961d6c3498027000e21b42dd8239109a00a43338cf48053332438c866911e5007e00485f70dae1a9c014801f1b9500a63ad85f70dae1a9c34980070052117c2428cc9088e199c0e840298eb617dc36b86a70d2600fc5e5800913e6286c2168a031a7200a45158e0b00ca00c201fc0270d4e1b5c3dd8bf7042d00c6004800701ae34e45198b870a7500a650c86530285009e3538a5a803f1eec605401d80123cb200cc0091e1d003e004829f13c1002e0c580a08013193c00587d7001e101c004800b018a19545ab8ab310ce13d46ef8293156e024c54585f51576066412989971b5225847ca8b968013015c00e8df9003e00642e5873b00120dcc0058dff003a009c0498b19001e101c39b86fe804f002c4928b550169002600f8019001e0024316802701260d0402b801d0e6e1e9c4cb8a5f133d009e02b800b058203fc78a401f80162ed400580570335003e005836f001d000643b80290001004619a8c6e801b295c2a1400b801600343e0865b11f22acc0088b550061004602b801d12fa002c32d800d0f822acc56f8054801b002c32d8057003a0024316801912fa1f2c52a80111e2a000c39b8535056a264c19a800d01260254026829d0a5209ec1e68641004e12bc00f8acf02f6035c42c855d0b1614ea013c2b50bea2aec013819915ce19344b180d6801b015c00e897d001218b40088737132614d478a87cb0016196c00c800d0b7a072c7438fc0801b143c32d8ab3095e015c00485f504f6053c02883cd009e02c456b8a9107d61f74024800d0d561d9a008c00b0cb60044088810b1b410046005838512fa29543e5800900ae007402c80188017002402b801d003225f400887cb14aa002c661803f00b3024c3228059078a1cdc719405982f2006201fc97d14aa1f2c004801d0c5a00645988bd90a1e1cdc4c9899f132a01a44cb400b819a25f400887cb00ae007400c8f150e6e14d44cf803f0b0e162c0e58cfd1522035c287800b19ee2c2c1a283d30ae236d4698403f932625f452a87cb003200243168f731d0e235c4b0883d16360c3c478401180ae00744be80090c5a001c47c87c1007e13d428785290022368412984a08023004439b802a807f015c00e8e071bf9004600c805918ae004201cc00701ad00c632d8233044d006602b801d12fa3932008c01104a6)) (q (ReplayFast.packedGroup 6 0x3a4c30c8d8109860052000c2b50bea1a7c0008b330b02160c5cc865301de063410f86191df200ec08083cd099a131c3b88d5719aa0162000c06506ee012417f8335056a17d4060806900ce1a7c006878514fa2e643298b350c3209fc0bd83cd02320134059807d00f62c9402a80b911ae235446e8db9013a026c41e88450fde024464f82d9014608b40f581c700010036032837700920bfc19a82b5009e03043c4806900ce01d40938085010e013403e8d8d0392235446d83db108a216444a82d90abe19fc10481eb0019021e288817b113e3224054826701120fec1f588ff02b5021609380750e4a1c8c032837700920bfc19a82b50bea030403480550172170c32688d711aa236c46e819910ee211444a87ef05b2024c10881e503d6020c288817b04ce133c13e80890c2a061a041c04f00d2019c026807d1a12157c52b4073809201cc032806902ae02ec00e8051018201743c480270052019c34f82ab01060ddc3ac8085041e02c4625832d014202b4131819311aa237400488a501ca00f4043810d01be000c69e82fa81cb1d642278139192502c600e808306ee0174013806500d2055c060806703160652042c08306ee01740138029003a0144032806902ae02ec06080670d3e213c42a8abf112a02b454f80850062065415a80771be502b6060878900d2017419680a1032600c41278145015a05fa042c7590556055c08d8857009a00c425785f50ca61522041c05d004e00a400e805100ca0aac034815701821a7c676833505fe0044428884f10ae01344228abf006212bc16c85f5194a194c33e861916a61e441e68449016101ce032802700ba007402482ab08ba01a40ab8051018200a4033869f032a01cc01e8209041e0614428884f010621644528abf0006039434386d10d9e35c444485650b1608f4074878e80e7019402482ab0aba01a40ab80bb018201743c481050212158c09481270f0a039c74983d5194a13540188cdd1bea34c4704807310ae0cb405082fb1f4208fc76e808481cf01241bb8ced066a039c4284197953e30bc19d8078832b0c2c186803c83270ad40bb418b8d3e113c22d845d08aa1a8c02887591d261e140a2858b0ba2212c29d418584260854107883304e10606107803c826f052c09b417f9d2636020bbc5f50eb2194c1c18bea827f32345508e0a8273079474982f2807b00f42d7413782860112092c7d10221045609f8139002d044609387810efe050c53040e7908a024a064c739009102be2938b04815b0514094812700ba032406380af006202b461740c984c601a402e804d191a00c45f586010bfe03f4055cfa101560532057cbeb0696180405785ff027203f409b40ad8b0e02c40a6846119ba02b2052c2a311a9009e30380b480270324013899b02ee08d407380c90dba02942ff8013016a194c0e08a1881b7032405285ff0026009c4cd8177132601243d989a50dba08d43a98e23006a04541368eef0e5a0edc31e40a58192036c013899b0f8a032411a86dd02ee049405a86530642286408888bb07120fec0c9824506d2029401541258192009c4cd823502ee039e08a8018804f0324013899501b70ad405a4027804e00e600c86b90169009e06480270b0e2f8400c4027804e00e406d82a31121036e01380490a0605dc4c987b70b9a126c00c80c901b602d2013c5cb007215743fe80268193032405a40cd8f761d4c16f8b8d10d903264cf80c901ce0332090c6cb15710356334825b0b6e1c5c06a810f831e08aa06ac243040900de01b80d515ce05f201bc037032e1af42d240e781c20062066c991003e268401c817713260124476800713361edc00180190f761ae45df81ed001629f42ae81211666238c112810f0b4a26541a3808f0c8e19a438d873f12ee1b1c37288b7117a005c42c8a77024a15040ce86251a22039c1f040c9819a0062005c99b0092002c28180c882f30af412f8b6f06aa0e920bbc01b003105d61508055053a01b2025c7250e4602a4522804b190d05c60938523025203fa0b6c4af09c5045601a8114817f02fc05a412d8eb204b20aec5330b91056e29985c482b314cc22341558a66113206bc55901ad05462a880d6829b155406b40fd81fa035a079c0f301ad052e2ba80d6828f151c06b40f581ea035a07dc0fb01ad05162b780d6828715cc06b413f8b6a035a09cc5b101ad04d622280d6826710f406b412f896e035a094c4b101ad049e3ab80d682471d9406b411f8ec2035a011c0130045046e3d78c6e822b1f142374111937e0ffa087c7bb052d02fe05f801882170a740bf41078f6e0d32081c041102503fe3e787f481ef147c6b440ef8cd22322076c0f115a903ae4a7872a81cb1ebc19f40db8f7609ba06cc4af0461035629389c681a712cc17b40cf895e0d12066c75f1d15031e2c08d3e818b09a408140a58b56145a01ac7bb07c9002e71b8048800f1ccc4c982b912c2001c0638994800f00d44cb80cd1b5205544c982b912c2266c50480b91e8a006400589a7000e035c05282ad1c1621d442c82810aba07b2005c993057225843db8a0901720a4c06286c711ea0ab47238a5f0cd20cb467a8591051e0f3400540c592a61e2c4cf88d7148621dc5e7403593260ae44b0899b141202e414980a904ca12ec01a8995019e0ab432380c50332036436380d301b629dc31583d901a9) (ReplayFast.packedGroup 6 0x2fe027804d0b2e1e4c46b8877173e378c59f80a70c7e2bda05ec03506e601943e7882d06ee0cd43bf81270062161c3c988d710ee2e7c01b804f0162013459f8de30c7e13d413e80a68163169c056406389561c6c38a82210cea018a056c7cf0f0e142c6918af1023a02a420280f7095610547e440a99a46047428584ef179a34c200ec69f0002014400e80a58e4636ba011c0230031027632985f5006e32940068383182a03c41128b350e5a01146778c5918c2102407681b700c6005c49684a50e31008e000869f1b6200a401980510f9e1e1c04e8bc90e421c8c05180b50ca62e6401b80231491028e28584cf1a26005c4968043029e337c53e8d28813b014c25286df0e361c54110865f00c5010e2fa804280a300042bc801c8087194c0a74033800200cc2bc80188067000434f805100660e2c0544033800201440b081650fb6010c6d9804f0052017434f801d006a36c40238d650f0e05cc1b981110e4612a41ce892d08ce1c7c01884f50a1600ca028c04300021f6c34f85ef094a02a40008049013a15e4028409d8092029434f80010052010c04e80a3008e0142011c0231eb20894521819081470d4c3ed84a9065217bc0b980a302c224b2052c001062e15dc05240a386a61f6c0b98a610af236c437884a9064e1c9405183990511014639b8050813b3a6400e4043816a0004014869f003202b404e8167008502765578725006a1f6c63b835104ae02c402387870952027405184e705120e6469940b18bb21dd41d140ad955e1c843ed84ab0cce0f4438f8dd3008d010e3ed8111009a2abc3908043006a161c05380ad1c8602c430c861b06a605e40ae8f5902c210745c787108163129424b8714815b18fc3298667006231ac02740a98fb61e1c00e409d89521f6c1458291072e0e64051809d0bdd029634f8df70031028e12b82470e3502762548b2b0e36242c32986f0810b0a6401f404396720dcc36380090ca6390a014c05d0d3e000402a80b500520064020c0650f9e3a646d8857918f62f241b987210e46049c1bb808515e210a41ea8569023a03bc5cc8929009201b4018863f0a9500a605a80010d3e1f6c0518029013a010402184a90aee25742f4847304ce04a42478154813b02d40528000805302d4014804f00aa0004291803f0a1601343ed809d194a00c45a0831900d9029665b80188147000405a83d5013b32dc00e408589ea142c291804d123e00fa014c085019200a2042c0370001009e2b484d480030214013800106e600a40178018810f2f2c334825f1a561862042c00106e6009c014801900f71d4c3dd81ed017a2efa03cc51b0e32073c3304075825e01d4334803d00f2161c08a8c2f04aa2354452807b010a052c0a1877b008a063c0f7822a810b048c6c080d71d2610b40e8845f0d0e09ac38c81e504920bea03dc14701fa36042fc83cb1d2501e6334803d024601e407a80fd0bf2074430c80ef08da054203cc669029a032c0a5814303a211242d08045090a096c51f407380da1e2402a80a1033e01ca03ac12303aa1e040a18e9280e7015403280c102ea2c1a000c001003b0074028403d8bf62a0a006c5f9079a1862000c001004e00a4006803b8fa204b2006c001004e00a4006803a8067013431f8096801b0174364800d06ee1da40008027005201a4033869f007a01cc2c5803300ae21d446a87a30f2617843bf817d065a0154392804f197e382c026407380d204a408881270f461e1453083d5015e016c027806b809a02cc09f403d80ba00341bb87690002009c014806900ce1a7c01e812500af00cc46a824e807b1e8c3c3877f14c21c841ea8359017d00ce2c580030d922164452828119ca1a1c22e8209007900361bb8001004e00a402e806900ce1a7c2ae8b33028a012418f858b001a00fc0168031001201ac3d18a6501aa0974390872500da0e9c5e58057009e01dc15180058c9600cc406886111362354733862517061e4c1ee819901860cb4002406b80d205142c5855d014a30ba006c00d007700b401840158bea19647da400d94c62ccc18f81450ee2005400688d4802b1b24034858b0f261784196805504ba3272006c069028a162c2ae82a28003009c014805d00d20194060801d00a201cc01f8001006200240cb88d711aa20f443b8b9f108a2164006872300ea049c3ac8377002a15741404015802a332c027401580ce39fc026851104fa18fc0248625170604841ec83dd0256227c02a400d80d20194060819711ba1fbc46d889511aa229442c884511ae21dc41e803f00a200a434f800d04e601e400a837702fa013c01d8d811d260f5402d813f0099016e2578c828077013c0a280c51cfe0404026851117d602a477d401580a200542ae828102890056032833500a20304014806900ce1a7c3c282fd05b60b640be81e90412013c00a84f509ee01f413381af02f603c453f8088802b005422d849d007a0424457401590462a3c22e803c801b030403280290f1201a4033869f00aa02840068377061e012405c8bc5193e3ee435082ff034a084464c806b03460dfc16c867f02fa00f402d804f08b620ac1f087fb0b26200a006c7890142015402880c100ca00a403480670d3e012405c86a1042229a401e806d089e324c74981e51b02043c599400180e600fc00e8051004e00a402e869f0bea00043ac8ca50ca6))) (q (q (ReplayFast.packedGroup 6 0x19419a802500e620ec36388451a35005e2fb86af0eaa19a40778591007a03cc6f0814d19923acc08a401586e60ddc19a804f00d2297c0264011806a02d400585f70d5e000c1b9806900ca00540188011002e12bc6f68055021601b433485910c32063c1ea8b3319e5005e01a800300d20dcc00580110b1602d400a80310bee1abc3aa804f009a01f41f18e7f039221dc19680a111ae098c05f80851bba30e43638e93063a24e40c886691519004609480388017000c1b98065000201740058377066a02a4001800b06ee0dcc03280b5006a17d400885f5066a017400086b9194a2e643298b53011e06e43638079119d0046001837300ca002c1bb833500920bfc02e803500d202d402680b3164a004446b88d511b600fc43b8845112a024c16c80df03ce07ac0418127028a04a405e84d5011a167a005c00306e600d405a80150012000402e803100d2013c35c800b0052093a005c035016a000c0188009001612bc3ac805d009201940a280751b0201b4749831d0c960f542a584d500b60154698807112ca2faa005c05d00d601a2001c0030e66004a001c00f0e66000a003c759019e031c18188e5056d000e05a86b9002e00d400389a71336267c00580031322008411e88d711aa2c0442c873f003a191c324855d132a25dc5e585a502821c8458f4021800600d405a86b90016005c093814502521e1417e802107a6009c2d240218252269c4c88335133e266c00389950c8e1cfc08388b512c22afc7b985871b5205340a8851102f63c6409d8dad09e1000e01a80b50d72002c4cd89a711da005c00386070ed21d64010858b008a26545e5817d0bee258402189ad13421e2c46a88db11ba229444a87ef02a6116400181810d0501164d3858b133e191c39f88b5157e21cc6f3878b1cfe263c4d68e950bee2faa010c759006a02d435c800b002e267c4cd89a7000e051409480391b0226b44d082fd004226545e5817d00c61ca40218053065a215a010c9a70c8e1cfc45e88b514ee2afc0c186250f1a1e2c4cb83d901f2161c7628bea802f1ccc00b4015816a194c35c800d1732329415a875902ee3a4c13587851666031400a821f0432307c09880eb16d2100c6364017816a0ad432986b9001a292465285f5006a001c4d389951336002c0108991066a00ac2c58ad311ae235441e8b0110b22ef4001801d12ee150c2ae803d01de036406f808b002e3664076892c802f194c15a80d90d7200f400685f5194a03bc04584d11322269c1b5898f18ca384c048819900fe1c946308d61036a03743c2801709ca0b22015c6530d7200345248b99194a17d415a8127028a04a43c2827f044a0324089804517da1b540a68ef5194618ea010c0b5056a00d43ac81771d261e145998583098e133400a802b00b20082031c03900c502163c7878b065a1b1c09e40638a1a1d640a280631a0a026426840638eb2149c05784d11d26023413b4053807205143ac80531d260c741e780af09aa337470480aa80a705143ac827701ea0bd201cc1450eb21aa46c080391d25010e6558992807304cc06b808501f630fa01ac039006a00e42bc87cf00a612bc691850b1a26021c03180b51c9e1ae402180b10bd9021e69184af0af209640438d21031202b2031c50b095e03fc3908579099e348c5e48a45126e02341d781690d6e028c63d40538c8600e42bc809f02e2014c05a86b918f6029404e809a80a705c429187cf0af2277425585f302c6057c35b815d18f6014c24b8062813f190c01c8579010e02d435c8c7b014a36c404e8127013700dc7848733011326844ca8997133e165c75840878f9e15e428f80a680a3184c1174039807215e40f680b4807315e4043852300721f3c5e489dd095617cc0b1815f0d6e31ec02880a51b620c8c471821b044a0f1c43f890b0e36022470f8f348073021c29180bb007215e432187cf179205c449080c300ce019402a804f06e6012402e8377013601340bd808d0d6e010405a409b85fe172c6c6859711ae235446c88dd1b7220f442287ef01362bf47b082d9070208b4071809f03d6079c0a483650d9e0f7c68f84828187021c7848bc90f9e190c2918579016a1ae40698c7b014a2bc453e827d19fe194c39980b997b625dc4cf89a102de263a043c579010e147c3e780a7895627e42f98117023234b4268409999ba02f2043c5790f9e2f2405c80a70196019402a8373007e012402680c3013224f404340b98f9e15e42578d230a16040c07f80b90d721e1c08e8b3513f22f045cc84a5115902e6257850b0af2133c3e780b907ad032e0538733016a003c4d3898f12c2265c35c8bc30b2e049c3bf40878252021a064c129023a044c05e84d4818701541b9803f06ee247c02640bf91021e2c2c589fa817b035c648814c81730ebc0b640b78c721352054c009037101160228b3309a204743c24087824e1dfc3c1822902a20534232854c810b03d4042893301f9021608f81350c061a4a028c52715e100e600c80b70072014405c81670fa2298c3908087016901863e985790a462bc41ea804680a3014414d80850091014602a8733131d00a646a8023800629b200ec7330502162c4cd4001800200a434f803300a2008c05a801d003200de01a87cf0f0e0dcc3bf8009024e02f401a837300ca1f3c4168377066a00c401b80bf0a1602a4568826700c1) (ReplayFast.packedGroup 4 0x269c47689a113221eac2c5802d135a267c3c580570051001e2888006802b1ccc4cd401180021f4400687551552308465e8a60801f30d400040078e4a001a006c001016a003c59c800c801f000405a86b90cd2352c3e8825f001e2cb453082a50f0d002e09380010fa2002a007c0010fa21ae46208ef916e611a43908aa4801b00043e886690ea21ae46a385a90002097c3e8832f1852352c12484a914c21794023400b82221b0435b813716c9001e15f804b197d000e0008aaf0e460184291805115ed0006001801f0006000432180948007000400180db000e1ccc0604007816a0384001c001012a15e405a86b918f60294001805d0082015404e80368007003c00087ad1e11000601a80b5000601ec05a800b00021abc68a4001800602d400582b506e60194000805d0012001c1bb83350371001e00180b500160ad401883d306e600d4034804900ca1d6435c8c1b0cce05f42d287270e5200fc00382ab02ae0134059805f191a235c46d8835112a30cc040400b80060dcc01a80690092019405a800b0eaa1abc5b185f700220ddc17f8335002a08f446a884505b2079434d869517fa1bec006861907aa056200ac00300920194008837705fe00d405a800b0bee1abc3aa8373028a04a401587f9006229f405b83cd002a005c56b806d0062)) (q (ReplayFast.packedGroup 3 0x1c8c390800d00dd0016000801b00022fdc05a800706e601a4002805500ba003403680010012002c531802d06ee162c390803118360344325804e801300ec0004007800a003400087d1016a1ae4008800f005e00b439980b9134d00160068001016a002c008801300ba01b4002804d14c600bc016872106e600c460d807d009e192c04b4005800202d4009804900d20034036806700220174019800b019a0dcc2c58a63005a1c8439280310012306c0278007007e01dc0118004802702d400880010fa21ae400580150e66004c4d3816b005a1c8460d8088802b00043e880b50d72003c008800b0c0e1da406680150e66) (ReplayFast.packedGroup 0 0xc8001000a02d465b8005016a000c2bc8001155e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h106 h120 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1796,(R u121 Z2529 121)⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,Z1351,(R u7 Z1978 7),Z2716⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1483,Z2233,(R u120 Z2893 120)⟩,⟨⟨(R u65 Z834 65),Z4039,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1610,(R u106 Z2372 106),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1097 70),Z4147,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,(R Z2593 u122 122)⟩,⟨⟨Z503,Z3791,Z503,Z503⟩,Z1382,(R Z2034 u56 56),Z2758⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1523,(R u106 Z2261 106),(R u121 Z2939 121)⟩,⟨⟨Z911,(R Z4058 u90 90),Z911,Z911⟩,Z1635,Z2410,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3578,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z1890,Z2649⟩,⟨⟨Z550,Z3864,Z550,Z550⟩,Z1408,(R u106 Z2145 106),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z729 71),Z3980,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,(R (R Z2301 u41 41) u61 61),Z3095⟩,⟨⟨Z947,Z4077,Z947,Z947⟩,Z1693,Z2430,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3653,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,(R u70 Z1938 70),Z2681⟩,⟨⟨Z584,Z3897,Z584,Z584⟩,Z1457,(R Z2195 u59 59),(R u120 Z2839 120)⟩,⟨⟨Z775,(R Z4016 u90 90),Z775,Z775⟩,Z1575,Z2332,(R u121 Z3148 121)⟩,⟨⟨Z1002,Z4099,Z1002,Z1002⟩,Z1752,Z2472,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1067 6),Z4132,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1805,(R u58 Z2561 58)⟩,⟨⟨(R u106 Z451 106),Z3742,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1370 u123 123),(R u71 Z1993 71),Z2729⟩,⟨⟨(R u6 Z642 6),Z3933,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1488,Z2243,(R u120 Z2899 120)⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,Z1615,Z2383,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1850,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z510,Z3806,Z510,Z510⟩,Z1386,(R u120 Z2051 120),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z695 7),Z3960,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1532 u90 90),(R u106 Z2265 106),(R u121 Z2943 121)⟩,⟨⟨Z921,Z4063,Z921,Z921⟩,Z1640,Z2414,Z3268⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3594,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R Z1901 u69 69),Z2656⟩,⟨⟨Z554,Z3875,Z554,Z554⟩,Z1419,(R u106 Z2156 106),Z2817⟩,⟨⟨Z739,Z3991,Z739,Z739⟩,Z1561,Z2312,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z975,Z4083,Z975,Z975⟩,(R u106 Z1724 106),Z2434,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3683,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1260 121),(R u70 Z1946 70),(R u120 Z2686 120)⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1465,Z2214,Z2846⟩,⟨⟨Z786,Z4020,Z786,Z786⟩,Z1581,Z2358,Z3158⟩,⟨⟨Z1019,Z4104,Z1019,Z1019⟩,Z1763,Z2482,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1074 6),Z4138,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1824,Z2577⟩,⟨⟨Z474,Z3759,Z474,Z474⟩,(R Z1374 u123 123),(R u71 Z2000 71),Z2745⟩,⟨⟨(R u70 Z664 70),Z3938,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1496,(R u106 Z2253 106),(R u120 Z2903 120)⟩,⟨⟨(R Z892 u90 90),(R Z4049 u90 90),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1620,Z2389,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1866,Z2627⟩,⟨⟨Z519,Z3830,Z519,Z519⟩,Z1390,(R u121 (R u106 Z2096 106) 121),Z2785⟩,⟨⟨Z709,Z3966,Z709,Z709⟩,Z1536,Z2274,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z928,Z4068,Z928,Z928⟩,(R u65 Z1673 65),Z2419,Z3276⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3615,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1174,(R u6 Z1909 6),Z2667⟩,⟨⟨Z567,Z3880,Z567,Z567⟩,(R Z1423 u90 90),(R (R u106 Z2166 106) u122 122),Z2821⟩,⟨⟨Z751,Z4001,Z751,Z751⟩,Z1565,Z2323,(R Z3104 u122 122)⟩,⟨⟨Z979,Z4089,Z979,Z979⟩,Z1731,Z2459,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1290 u25 25),(R u70 Z1951 70),(R u120 Z2690 120)⟩,⟨⟨Z612,Z3910,Z612,Z612⟩,Z1475,(R Z2221 u123 123),Z2858⟩,⟨⟨Z792,Z4026,Z792,Z792⟩,Z1585,(R u106 Z2362 106),Z3187⟩,⟨⟨Z1034,Z4108,Z1034,Z1034⟩,Z1778,Z2486,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3458,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1089 70),Z4142,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1833,(R Z2588 u122 122)⟩,⟨⟨Z484,Z3784,Z484,Z484⟩,Z1378,Z2005,Z2750⟩,⟨⟨(R u70 Z673 70),Z3946,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1511,Z2257,(R u120 Z2908 120)⟩,⟨⟨Z898,(R Z4054 u90 90),Z898,Z898⟩,Z1625,Z2395,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z189,Z3572,Z189,Z189⟩,(R u71 Z1139 71),Z1883,(R Z2644 u123 123)⟩,⟨⟨Z526,Z3860,Z526,Z526⟩,Z1394,(R u121 Z2104 121),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z721 71),Z3974,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1540,Z2291,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z937,Z4072,Z937,Z937⟩,(R u65 Z1682 65),Z2424,Z3291⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3620,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1200,(R u6 Z1920 6),Z2677⟩,⟨⟨Z577,Z3884,Z577,Z577⟩,(R (R Z1450 u25 25) u61 61),Z2170,(R u120 Z2835 120)⟩,⟨⟨Z760,Z4010,Z760,Z760⟩,Z1570,Z2327,(R u121 Z3138 121)⟩,⟨⟨Z992,Z4094,Z992,Z992⟩,Z1746,Z2465,Z3309⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3721,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1346 u25 25) u59 59),(R u7 Z1965 7),Z2697⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,Z1479,Z2229,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z826 65),Z4033,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1597,(R u106 Z2367 106),Z3199⟩,⟨⟨Z1041,Z4123,Z1041,Z1041⟩,Z1786,(R u121 Z2522 121),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1053 u69 69),Z4129,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1797,(R u121 Z2531 121)⟩,⟨⟨Z424,Z3737,Z424,Z424⟩,Z1353,Z1979,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z631 u69 69),Z3926,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1484,Z2240,(R u120 Z2894 120)⟩,⟨⟨(R u65 Z835 65),Z4040,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1612,(R u106 Z2374 106),(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨(R u70 Z1099 70),Z4148,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,Z2594⟩,⟨⟨Z504,Z3792,Z504,Z504⟩,Z1383,(R Z2035 u56 56),Z2761⟩,⟨⟨Z682,Z3954,Z682,Z682⟩,(R Z1528 u90 90),(R u106 Z2262 106),(R u121 Z2940 121)⟩,⟨⟨Z913,(R Z4060 u90 90),Z913,Z913⟩,Z1637,Z2411,Z3264⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3579,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z1892,Z2650⟩,⟨⟨Z551,Z3866,Z551,Z551⟩,Z1409,(R u106 Z2148 106),Z2796⟩,⟨⟨(R u71 Z730 71),(R Z3983 u90 90),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,(R (R Z2302 u41 41) u61 61),Z3096⟩,⟨⟨Z949,Z4078,Z949,Z949⟩,Z1696,Z2431,Z3297⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3654,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1255 121),(R u70 Z1940 70),Z2682⟩,⟨⟨Z590,Z3898,Z590,Z590⟩,Z1459,(R (R Z2196 u41 41) u59 59),(R u120 Z2840 120)⟩,⟨⟨Z778,Z4017,Z778,Z778⟩,Z1576,Z2333,(R u121 Z3149 121)⟩,⟨⟨Z1003,Z4100,Z1003,Z1003⟩,Z1754,Z2475,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1069 6),Z4133,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1818,Z2570⟩,⟨⟨(R u106 Z454 106),Z3756,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1371 u123 123),(R u71 Z1994 71),Z2730⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1492,(R u106 Z2250 106),(R u120 Z2900 120)⟩,⟨⟨Z875,Z4046,Z875,Z875⟩,Z1616,Z2385,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3545,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,Z1851,(R Z2619 u59 59)⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,Z1387,(R u120 Z2054 120),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z697 7),Z3962,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1533 u90 90),Z2266,(R u121 Z2944 121)⟩,⟨⟨Z924,Z4064,Z924,Z924⟩,(R u1 Z1644 1),Z2415,Z3270⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3596,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,(R Z1902 u69 69),Z2657⟩,⟨⟨Z556,Z3876,Z556,Z556⟩,Z1420,(R u106 Z2158 106),Z2818⟩,⟨⟨Z745,Z3995,Z745,Z745⟩,Z1562,Z2313,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z976,Z4084,Z976,Z976⟩,Z1725,Z2435,Z3302⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3684,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1261 121),(R u70 Z1947 70),Z2687⟩,⟨⟨Z607,Z3906,Z607,Z607⟩,Z1466,(R Z2217 u123 123),Z2847⟩,⟨⟨Z787,Z4022,Z787,Z787⟩,Z1582,Z2359,(R u58 Z3176 58)⟩,⟨⟨Z1022,Z4105,Z1022,Z1022⟩,Z1772,Z2483,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3437,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1076 6),Z4139,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1825,Z2579⟩,⟨⟨Z478,Z3760,Z478,Z478⟩,Z1375,(R u71 Z2002 71),Z2747⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1497,Z2254,(R u120 Z2904 120)⟩,⟨⟨(R Z895 u90 90),(R Z4050 u90 90),(R Z895 u90 90),(R Z895 u90 90)⟩,Z1621,Z2390,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨(R u7 Z1127 7),Z4165,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2639⟩,⟨⟨Z521,Z3854,Z521,Z521⟩,Z1391,(R u121 (R u106 Z2098 106) 121),Z2786⟩,⟨⟨(R u71 Z714 71),Z3968,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,Z2276,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z929,Z4069,Z929,Z929⟩,(R u65 Z1676 65),Z2420,Z3277⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3616,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1186 u56 56),(R u6 Z1912 6),(R u120 Z2674 120)⟩,⟨⟨Z568,Z3881,Z568,Z568⟩,(R Z1425 u90 90),(R (R u106 Z2167 106) u122 122),(R Z2829 u56 56)⟩,⟨⟨Z752,Z4002,Z752,Z752⟩,Z1566,Z2324,(R u121 Z3132 121)⟩,⟨⟨Z982,Z4090,Z982,Z982⟩,(R u106 Z1733 106),Z2460,Z3306⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3716,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1322,Z1952,(R u120 Z2691 120)⟩,⟨⟨Z613,Z3912,Z613,Z613⟩,Z1476,(R Z2222 u123 123),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z795 1),Z4029,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1586,Z2363,Z3188⟩,⟨⟨Z1035,Z4110,Z1035,Z1035⟩,Z1780,Z2487,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3462,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1091 70),Z4144,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1834,(R Z2589 u122 122)⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,Z1379,Z2011,Z2751⟩,⟨⟨(R u70 Z674 70),(R Z3947 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2258,(R u120 Z2909 120)⟩,⟨⟨Z902,(R Z4055 u90 90),Z902,Z902⟩,Z1626,Z2401,(R Z3259 u123 123)⟩⟩,⟨⟨⟨Z190,Z3574,Z190,Z190⟩,(R u71 Z1144 71),Z1884,(R Z2645 u123 123)⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,Z1395,(R u121 Z2106 121),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z723 71),Z3975,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,(R (R Z2297 u41 41) u61 61),Z3052⟩,⟨⟨Z939,Z4074,Z939,Z939⟩,(R u65 Z1684 65),Z2425,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3633,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 Z1202 120),(R u6 Z1921 6),(R u120 Z2678 120)⟩,⟨⟨Z578,Z3885,Z578,Z578⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2191 u41 41) u59 59),(R u120 Z2836 120)⟩,⟨⟨Z761,Z4011,Z761,Z761⟩,Z1571,Z2328,(R u121 Z3142 121)⟩,⟨⟨Z999,Z4095,Z999,Z999⟩,Z1748,Z2466,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3722,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1347 u59 59),(R u7 Z1967 7),Z2700⟩,⟨⟨Z622,Z3920,Z622,Z622⟩,Z1480,Z2230,(R u120 Z2890 120)⟩,⟨⟨(R u65 Z828 65),Z4035,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1607,(R u106 Z2368 106),Z3200⟩,⟨⟨Z1043,Z4124,Z1043,Z1043⟩,Z1789,(R u121 Z2523 121),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1056 u69 69),Z4130,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1798,(R u121 Z2532 121)⟩,⟨⟨Z427,Z3739,Z427,Z427⟩,Z1356,(R u71 Z1988 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z633,Z3928,Z633,Z633⟩,Z1485,Z2241,(R u120 Z2896 120)⟩,⟨⟨(R u65 Z837 65),Z4041,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1613,Z2379,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3510,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1840,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z506,Z3803,Z506,Z506⟩,Z1384,(R u120 Z2045 120),(R Z2779 u56 56)⟩,⟨⟨Z686,Z3956,Z686,Z686⟩,(R Z1529 u90 90),(R u106 Z2263 106),(R u121 Z2941 121)⟩,⟨⟨Z916,(R Z4061 u90 90),Z916,Z916⟩,Z1638,Z2412,Z3265⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z1895,Z2651⟩,⟨⟨Z552,Z3868,Z552,Z552⟩,Z1410,(R u106 Z2152 106),Z2797⟩,⟨⟨(R u71 Z732 71),(R Z3984 u90 90),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2305,Z3097⟩,⟨⟨Z950,Z4080,Z950,Z950⟩,(R Z1718 u42 42),Z2432,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3656,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1257 121),(R u70 Z1941 70),(R u120 Z2684 120)⟩,⟨⟨Z596,Z3901,Z596,Z596⟩,Z1460,Z2201,(R u120 Z2841 120)⟩,⟨⟨Z781,Z4018,Z781,Z781⟩,Z1578,(R Z2354 u42 42),(R u121 Z3150 121)⟩,⟨⟨Z1004,Z4101,Z1004,Z1004⟩,Z1757,Z2476,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1071 6),Z4134,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1822,Z2571⟩,⟨⟨(R u106 Z460 106),Z3757,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1372 u123 123),(R u71 Z1997 71),Z2739⟩,⟨⟨Z656,Z3935,Z656,Z656⟩,Z1493,(R u106 Z2251 106),(R u120 Z2901 120)⟩,⟨⟨Z878,Z4047,Z878,Z878⟩,Z1617,Z2387,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3546,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1116 7),Z4156,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z513,Z3823,Z513,Z513⟩,Z1388,Z2059,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z700 7),Z3964,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,Z2268,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z925,Z4065,Z925,Z925⟩,(R u1 Z1647 1),Z2416,Z3271⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3613,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R Z1904 u69 69),Z2662⟩,⟨⟨Z561,Z3878,Z561,Z561⟩,Z1421,(R u106 Z2161 106),Z2819⟩,⟨⟨Z746,Z3998,Z746,Z746⟩,Z1563,Z2317,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z977,Z4087,Z977,Z977⟩,(R u106 Z1727 106),Z2456,Z3303⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3686,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1263 u90 90),(R u70 Z1949 70),Z2688⟩,⟨⟨Z609,(R Z3907 u90 90),Z609,Z609⟩,Z1468,(R Z2219 u123 123),Z2849⟩,⟨⟨Z789,Z4024,Z789,Z789⟩,Z1583,(R u106 Z2360 106),(R u58 Z3177 58)⟩,⟨⟨(R Z1025 u5 5),Z4106,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1774,Z2484,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3439,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1077 6),Z4140,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1828,Z2583⟩,⟨⟨Z480,Z3762,Z480,Z480⟩,Z1376,(R u71 Z2003 71),Z2748⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1509,Z2255,(R u120 Z2906 120)⟩,⟨⟨(R Z896 u90 90),(R Z4051 u90 90),(R Z896 u90 90),(R Z896 u90 90)⟩,Z1623,Z2392,Z3247⟩⟩,⟨⟨⟨Z187,Z3566,Z187,Z187⟩,⟨(R u7 Z1129 7),Z4166,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R Z2641 u123 123)⟩,⟨⟨Z522,Z3858,Z522,Z522⟩,Z1392,(R u121 (R u106 Z2100 106) 121),Z2787⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,Z2278,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z931,Z4070,Z931,Z931⟩,(R u65 Z1679 65),Z2421,Z3280⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3618,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u120 Z1196 120),(R u6 Z1915 6),Z2675⟩,⟨⟨Z574,Z3882,Z574,Z574⟩,(R Z1427 u90 90),(R (R u106 Z2168 106) u122 122),(R u120 Z2833 120)⟩,⟨⟨Z755,Z4003,Z755,Z755⟩,Z1567,Z2325,(R u121 Z3136 121)⟩,⟨⟨Z988,Z4092,Z988,Z988⟩,(R u106 Z1736 106),Z2461,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3718,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1344 u25 25) u59 59),Z1958,(R u120 Z2692 120)⟩,⟨⟨Z616,Z3914,Z616,Z616⟩,Z1477,Z2223,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2365,Z3194⟩,⟨⟨Z1037,Z4111,Z1037,Z1037⟩,Z1783,(R u121 Z2516 121),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3472,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1093 70),Z4145,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1836,(R Z2591 u122 122)⟩,⟨⟨Z493,Z3787,Z493,Z493⟩,Z1380,Z2016,Z2752⟩,⟨⟨(R u70 Z676 70),(R Z3948 u90 90),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2259,(R u120 Z2910 120)⟩,⟨⟨Z905,(R Z4056 u90 90),Z905,Z905⟩,Z1627,Z2404,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3575,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),Z1886,(R Z2646 u123 123)⟩,⟨⟨Z528,Z3862,Z528,Z528⟩,Z1406,(R u121 Z2107 121),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z726 71),Z3976,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,(R (R Z2299 u41 41) u61 61),(R u58 Z3067 58)⟩,⟨⟨Z942,Z4075,Z942,Z942⟩,(R u65 Z1685 65),Z2427,Z3293⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3651,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1204 120),(R u6 Z1925 6),(R u120 Z2679 120)⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2193 u41 41) u59 59),(R u120 Z2837 120)⟩,⟨⟨Z768,Z4012,Z768,Z768⟩,Z1572,Z2329,(R u121 Z3143 121)⟩,⟨⟨Z1000,Z4096,Z1000,Z1000⟩,Z1749,Z2467,Z3313⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3724,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1349,(R u7 Z1968 7),Z2704⟩,⟨⟨Z625,Z3922,Z625,Z625⟩,Z1481,Z2231,(R u120 Z2891 120)⟩,⟨⟨(R u65 Z830 65),Z4036,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1608,Z2369,Z3204⟩,⟨⟨Z1045,Z4125,Z1045,Z1045⟩,Z1794,(R u121 Z2525 121),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3405,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1799,Z2541⟩,⟨⟨Z433,Z3741,Z433,Z433⟩,Z1365,(R u71 Z1991 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u6 Z635 6),Z3930,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,Z2242,(R u120 Z2897 120)⟩,⟨⟨Z840,Z4042,Z840,Z840⟩,Z1614,Z2382,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1849,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z507,Z3805,Z507,Z507⟩,Z1385,(R u120 Z2049 120),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z688 7),Z3959,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1530 u90 90),(R u106 Z2264 106),(R u121 Z2942 121)⟩,⟨⟨Z919,(R Z4062 u90 90),Z919,Z919⟩,Z1639,Z2413,Z3267⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3593,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2655⟩,⟨⟨Z553,Z3874,Z553,Z553⟩,Z1411,(R u106 Z2154 106),Z2806⟩,⟨⟨Z735,Z3986,Z735,Z735⟩,Z1553,Z2306,Z3098⟩,⟨⟨Z951,Z4082,Z951,Z951⟩,(R u106 Z1721 106),Z2433,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z368,Z3658,Z368,Z368⟩,(R u121 Z1258 121),(R u70 Z1944 70),(R u120 Z2685 120)⟩,⟨⟨Z599,Z3902,Z599,Z599⟩,Z1462,Z2203,Z2843⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,Z1579,(R u106 Z2356 106),Z3155⟩,⟨⟨Z1013,Z4103,Z1013,Z1013⟩,Z1760,Z2478,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1073 6),Z4137,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1823,Z2573⟩,⟨⟨(R Z468 u90 90),Z3758,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1373 u123 123),(R u71 Z1999 71),Z2742⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1494,(R u106 Z2252 106),(R u120 Z2902 120)⟩,⟨⟨Z884,(R Z4048 u90 90),Z884,Z884⟩,Z1618,Z2388,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1118 7),Z4159,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1860,Z2626⟩,⟨⟨Z516,Z3824,Z516,Z516⟩,Z1389,(R u121 (R u106 Z2093 106) 121),Z2784⟩,⟨⟨(R u7 Z704 7),Z3965,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1535,Z2269,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z926,Z4067,Z926,Z926⟩,(R u65 Z1670 65),Z2418,Z3274⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3614,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1168,Z1905,Z2663⟩,⟨⟨Z563,Z3879,Z563,Z563⟩,(R Z1422 u90 90),(R (R u106 Z2164 106) u122 122),Z2820⟩,⟨⟨Z749,Z4000,Z749,Z749⟩,Z1564,Z2318,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z978,Z4088,Z978,Z978⟩,(R u106 Z1730 106),Z2458,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u58 Z1289 58),(R u70 Z1950 70),Z2689⟩,⟨⟨Z610,(R Z3908 u90 90),Z610,Z610⟩,Z1471,(R Z2220 u123 123),Z2850⟩,⟨⟨Z790,Z4025,Z790,Z790⟩,Z1584,(R u106 Z2361 106),(R Z3182 u61 61)⟩,⟨⟨Z1032,Z4107,Z1032,Z1032⟩,Z1777,Z2485,Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨(R u70 Z1086 70),Z4141,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1832,Z2586⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,Z1377,(R u71 Z2004 71),Z2749⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1510,Z2256,(R u120 Z2907 120)⟩,⟨⟨(R Z897 u90 90),(R Z4053 u90 90),(R Z897 u90 90),(R Z897 u90 90)⟩,Z1624,Z2394,Z3257⟩⟩,⟨⟨⟨Z188,Z3569,Z188,Z188⟩,⟨(R u7 Z1130 7),Z4167,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,(R Z2642 u123 123)⟩,⟨⟨Z524,Z3859,Z524,Z524⟩,Z1393,(R u121 Z2102 121),Z2788⟩,⟨⟨(R u71 Z720 71),Z3973,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1539,Z2285,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z933,Z4071,Z933,Z933⟩,(R u65 Z1681 65),Z2422,Z3283⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3619,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u120 Z1198 120),(R u6 Z1918 6),Z2676⟩,⟨⟨Z575,Z3883,Z575,Z575⟩,Z1428,(R (R u106 Z2169 106) u122 122),(R u120 Z2834 120)⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,Z1569,Z2326,(R u121 Z3137 121)⟩,⟨⟨Z991,Z4093,Z991,Z991⟩,Z1742,Z2464,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3719,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1962 7),Z2693⟩,⟨⟨Z618,Z3916,Z618,Z618⟩,Z1478,Z2228,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z824 65),(R Z4032 u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1595,(R u106 Z2366 106),Z3198⟩,⟨⟨Z1039,Z4112,Z1039,Z1039⟩,Z1784,(R u121 Z2519 121),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3500,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1095 70),Z4146,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,(R Z2592 u122 122)⟩,⟨⟨Z500,Z3789,Z500,Z500⟩,Z1381,Z2022,Z2753⟩,⟨⟨(R u70 Z677 70),Z3950,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1522,(R u106 Z2260 106),(R u120 Z2911 120)⟩,⟨⟨Z907,(R Z4057 u90 90),Z907,Z907⟩,Z1628,Z2408,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3577,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z1889,Z2647⟩,⟨⟨Z548,Z3863,Z548,Z548⟩,Z1407,(R u121 Z2109 121),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z727 71),Z3978,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1544,(R Z2300 u61 61),(R Z3077 u59 59)⟩,⟨⟨Z945,Z4076,Z945,Z945⟩,Z1687,Z2429,Z3294⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3652,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1207 120),(R u70 Z1935 70),(R u120 Z2680 120)⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,Z1456,(R (R Z2194 u41 41) u59 59),(R u120 Z2838 120)⟩,⟨⟨Z772,Z4015,Z772,Z772⟩,Z1573,Z2331,(R u121 Z3144 121)⟩,⟨⟨Z1001,Z4097,Z1001,Z1001⟩,Z1751,Z2469,Z3317⟩⟩,⟨⟨⟨Z417,Z3733,Z417,Z417⟩,Z1350,(R u7 Z1971 7),Z2710⟩,⟨⟨(R Z627 u69 69),Z3924,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1482,Z2232,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z832 65),Z4038,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1609,Z2371,(R Z3205 u122 122)⟩,⟨⟨Z1048,Z4126,Z1048,Z1048⟩,Z1795,(R u121 Z2528 121),Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
