import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735727) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 3178821) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117047) (lf 138551351017536) (lf 140200686117047) (lf 140200686117047)) (lf 119311441666201)) (node (node (lf 1695889) (lf 8121032793) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 3506545) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 8265136760400524181660)) (node (node (lf 31338296188951) (lf 70926889590849) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 1105937) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3358995) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399003) (lf 17046839422) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353737) (lf 1630363545496281130))) (node (node (node (lf 172037) (lf 62129856913457) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 3178833) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 128657088397396) (lf 1581121) (lf 1581121)) (lf 9150593986187708924056)) (node (node (lf 1712273) (lf 8658067517) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 3359103) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 52232909938719)) (node (node (lf 119309428007061) (lf 141304358904001) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366442385556) (lf 14362402902) (lf 103366442385556) (lf 103366442385556)) (lf 14832738507) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 3277083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 100066832859176) (lf 1548349) (lf 1548349)) (lf 118761551593620) (lf 68726792478797))) (node (node (node (lf 1122313) (lf 141303419347177) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 3342685) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691323553) (lf 131956025983066) (lf 106115691323553) (lf 106115691323553)) (lf 122060556427418)) (node (node (lf 10537312403) (lf 70927023726655) (lf 10537312403) (lf 10537312403)) (node (lf 7449468967) (lf 11274616837) (lf 7449468967) (lf 7449468967)) (lf 99135754527523827993837576) (lf 140202699612375)) (node (node (lf 102814874558611) (lf 9482770504547611443392) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 17046757502) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 62129454243881)) (node (node (lf 106113677893785) (lf 3522857) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (lf 14564384967) (lf 16175177933))) (node (node (node (lf 630813) (lf 1024085) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 3391851) (lf 58827831894059) (lf 58827831894059)) (node (lf 13356277955) (lf 136355146301546) (lf 13356277955) (lf 13356277955)) (lf 123709890978005)) (node (node (lf 47832446984211) (lf 17114587327) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416622121) (lf 15033171973) (lf 35737416622121) (lf 35737416622121)) (lf 58829979623499) (lf 106390194929469984315408416)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719529) (lf 14362484822) (lf 106115288719529) (lf 106115288719529)) (lf 53331750412361) (lf 16712081641)) (node (node (lf 1351717) (lf 3391803) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 123157785346106) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769429) (lf 69826438324327)))) (node (node (node (node (lf 1204357) (lf 140203773485263) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 3375433) (lf 56628540137507) (lf 56628540137507)) (node (lf 105015911309471) (lf 119860189937736) (lf 105015911309471) (lf 105015911309471)) (lf 136903762026697)) (node (node (lf 1433759) (lf 17249018089) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 3408249) (lf 3288703019) (lf 3288703019)) (lf 47834058006599) (lf 1826911)) (node (node (lf 48932092846103) (lf 70926621089889) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855234388183685070992) (lf 11274616839) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 15637979301)) (node (node (lf 6375596055) (lf 3227925) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455803985946) (lf 105563317338136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906933904) (lf 131407546245291))) (node (node (node (lf 1220741) (lf 111225898279995991999184976) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 3391829) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 70922862469153) (lf 139652204838996) (lf 70922862469153) (lf 70922862469153)) (lf 52232909840411)) (node (node (lf 1812127763) (lf 14020102025498287898684) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 3473791) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 69825364418591)) (node (node (lf 7969822186296669536392) (lf 141304224751809) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307581975) (lf 15033491552) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 13208364209916567142438)) (node (node (lf 53330676293663) (lf 3359011) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 116559507521576) (lf 68723839311901) (lf 68723839311901)) (lf 52232775721031) (lf 13429788191944845393964))) (node (node (node (lf 79791760605864921497911300) (lf 141303419314385) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 3408225) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695665) (lf 126458870415456) (lf 141300197695665) (lf 141300197695665)) (lf 1810525)) (node (node (lf 117108525703317) (lf 1720445434923434046) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 12482723845) (lf 11879702695) (lf 11879702695)) (lf 128107132035271) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 3195139) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 11275477032) (lf 66524816023607) (lf 66524816023607)) (lf 14027448523) (lf 66528037642313)) (node (node (lf 7084274890716363292816) (lf 3326251) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472861) (lf 123157516910646) (lf 139101174472861) (lf 139101174472861)) (lf 1777753) (lf 16980484301))) (node (node (node (lf 1679505) (lf 2039991) (lf 1679505) (lf 1679505)) (node (lf 96218878664867) (lf 3539307) (lf 96218878664867) (lf 96218878664867)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (lf 121510733455565)) (node (node (lf 87421443301523) (lf 70927023841401) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 15704342533) (lf 62125695672361) (lf 62125695672361)) (lf 12175256455500821782594) (lf 123710025179345)) (node (node (lf 14832345243) (lf 3178765) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 15033573472) (lf 12953526441) (lf 12953526441)) (lf 62127843418185) (lf 16712016041)) (node (node (lf 11342749859) (lf 3309885) (lf 11342749859) (lf 11342749859)) (node (lf 69823216705591) (lf 136351925076026) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769417) (lf 69826438324271)))) (node (node (node (node (lf 1335431) (lf 8855513644349823500462) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 3490121) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551833775) (lf 131954818023496) (lf 140200551833775) (lf 140200551833775)) (lf 123709622395033)) (node (node (lf 1187857) (lf 16712016057) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 3506553) (lf 3288703013) (lf 3288703013)) (lf 56630151012419) (lf 53332690034719)) (node (node (lf 84628054252200188107210760) (lf 141304359002361) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685090981) (lf 12483354682) (lf 12685090981) (lf 12685090981)) (lf 7315497035) (lf 129757942939812)) (node (node (lf 12819112095) (lf 3408153) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 119856968712216) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429617172) (lf 130857723322538))) (node (node (node (lf 73735) (lf 111225898279994892218925104) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 3424599) (lf 57727649128487) (lf 57727649128487)) (node (lf 96718788228421268019740704) (lf 128657222615126) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1558296054712582170)) (node (node (lf 10403111059) (lf 139104127525053) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 1105925) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 140202833862875)) (node (node (lf 50031738724379) (lf 141303956250849) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835849238) (lf 15704580202) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 15638257863)) (node (node (lf 53330676293657) (lf 3227941) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 126455112319016) (lf 106115557187757) (lf 106115557187757)) (lf 1540282755513507910) (lf 132507057873101))) (node (node (node (lf 7379454313395251101828) (lf 9445818464107210014928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 3514795) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933595480224) (lf 138553498501216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68725718605909)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 13422362629) (lf 12819226795) (lf 12819226795)) (lf 128107668971721) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953443865) (lf 12483436602) (lf 35737953443865) (lf 35737953443865)) (lf 13893198023) (lf 16175145191)) (node (node (lf 2617548835) (lf 3309873) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (lf 48934106603545) (lf 62129856929895))) (node (node (node (lf 918828892453732484) (lf 1892567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 3342701) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490495683) (lf 139654889193596) (lf 13490495683) (lf 13490495683)) (lf 139103053766813)) (node (node (lf 118209782161559) (lf 70927023808625) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494649641645491191824) (lf 16643981317) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410416455883) (lf 123710025113761)) (node (node (lf 12684861589) (lf 3293453) (lf 12684861589) (lf 12684861589)) (node (lf 16711622825) (lf 15704662122) (lf 16711622825) (lf 16711622825)) (lf 101553901283135817486237712) (lf 132506789159081)) (node (node (lf 11611218085) (lf 3375425) (lf 11611218085) (lf 11611218085)) (node (lf 69823216672799) (lf 116561118134336) (lf 69823216672799) (lf 69823216672799)) (lf 123709622509781) (lf 132507192090855)))) (node (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 3260747) (lf 127005875314855) (lf 127005875314855)) (node (lf 9371810785588751548574) (lf 117661971955796) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8265118743802991411352)) (node (node (lf 663569) (lf 141303956054201) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 3375485) (lf 7315365933) (lf 7315365933)) (lf 98531217821735768159698950) (lf 69825498701903)) (node (node (lf 119309428007063) (lf 141304358969585) (lf 119309428007063) (lf 119309428007063)) (node (lf 12617973924) (lf 13422878792) (lf 12617973924) (lf 12617973924)) (lf 7315497029) (lf 1892455)) (node (node (lf 14966579355) (lf 3522841) (lf 14966579355) (lf 14966579355)) (node (lf 104466222637210) (lf 131951596797976) (lf 104466222637210) (lf 104466222637210)) (lf 121510330671253) (lf 1941613))) (node (node (node (lf 1122439) (lf 141303419363561) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 3391835) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197744829) (lf 139652339056726) (lf 141300197744829) (lf 141300197744829)) (lf 121510733373595)) (node (node (lf 10182981046450943836164) (lf 1153060608667254972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449485359) (lf 1089553) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 123710025162911)) (node (node (lf 10404368998033204142098) (lf 9482770506747171700960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416639143) (lf 16644104312) (lf 12416639143) (lf 12416639143)) (lf 6376005711) (lf 1071984270166769830)) (node (node (lf 123705863954589) (lf 3375401) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107357) (lf 138549740404776) (lf 12685107357) (lf 12685107357)) (lf 1540282755446259734) (lf 15906726061))) (node (node (node (lf 237573) (lf 9445818464106941382832) (lf 237573) (lf 237573)) (node (lf 8560118009301034107016) (lf 3424615) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4765294659) (lf 136354877866086) (lf 4765294659) (lf 4765294659)) (lf 53332555767837)) (node (node (lf 30238650343447) (lf 141304358887615) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 14362001413) (lf 16040583343) (lf 16040583343)) (lf 8560262138234951729288) (lf 106390194929471084095537232)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (node (lf 12953526455) (lf 13422960712) (lf 12953526455) (lf 12953526455)) (lf 16040714439) (lf 136905372803303)) (node (node (lf 11208532131) (lf 3473719) (lf 11208532131) (lf 11208532131)) (node (lf 69823350956091) (lf 109963645616186) (lf 69823350956091) (lf 69823350956091)) (lf 66526426882121) (lf 62129856897103))) (node (node (node (lf 647215) (lf 2039929) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 3408241) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 139103322218701)) (node (node (lf 7896026205551422750854) (lf 70927023743041) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751783081) (lf 17046683653) (lf 106114751783081) (lf 106114751783081)) (lf 129207314784459) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 3244303) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 16644186232) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353743) (lf 61030211084331)) (node (node (lf 1368103) (lf 3506497) (lf 1368103) (lf 1368103)) (node (lf 106115691405471) (lf 126456722931776) (lf 106115691405471) (lf 106115691405471)) (lf 123709622509769) (lf 140203907735783))))) (node (node (node (node (node (lf 286725) (lf 140203773485287) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 3195205) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200686117039) (lf 139650862661696) (lf 140200686117039) (lf 140200686117039)) (lf 123709622493385)) (node (node (lf 1302663) (lf 8121032761) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 3539313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 48930482233367) (lf 70926889525345) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607917) (lf 1187975) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3391763) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 92369177608216) (lf 34638576050203) (lf 34638576050203)) (lf 8265082710607389065360) (lf 13355938164705535279146))) (node (node (node (lf 303109) (lf 62129856716849) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 3211601) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356228129) (lf 131955623329876) (lf 35738356228129) (lf 35738356228129)) (lf 1794139)) (node (node (lf 1204243) (lf 8389501021) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 3383707) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 69825364451407)) (node (node (lf 6789122479188201341064) (lf 141304358772929) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499191) (lf 14630469639) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 1612349146718330950)) (node (node (lf 1318945) (lf 3178785) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 102265856147496) (lf 35738222026797) (lf 35738222026797)) (lf 120960574849172) (lf 68726792478765))) (node (node (node (lf 40134926082057) (lf 132507057856721) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 3318163) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 136354072559706) (lf 141300197744817) (lf 141300197744817)) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 70927023595583) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 11275378728) (lf 7449600047) (lf 7449600047)) (lf 99135754527527676485877768) (lf 122610245099679)) (node (node (lf 120407060603027) (lf 9482761497348356702400) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 10200743953) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 66527500755017)) (node (node (lf 123705863938201) (lf 3195179) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953559197) (lf 116560447045686) (lf 12953559197) (lf 12953559197)) (lf 14564384919) (lf 16175177901))) (node (node (node (lf 9887797121271134814212) (lf 2089209) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 3441003) (lf 58827831861283) (lf 58827831861283)) (node (lf 13624713411) (lf 138554169589866) (lf 13624713411) (lf 13624713411)) (lf 123709890977997)) (node (node (lf 47832447049751) (lf 140203773386943) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688745) (lf 15033475168) (lf 62125695688745) (lf 62125695688745)) (lf 50033081278531) (lf 123710025212113)) (node (node (lf 10805813403) (lf 3178761) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719513) (lf 14630469649) (lf 106115288719513) (lf 106115288719513)) (lf 62127843434569) (lf 16175145161)) (node (node (lf 1315075282931302404) (lf 3440955) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 69823350956063) (lf 126456320278586) (lf 69823350956063) (lf 69823350956063)) (lf 53332287332377) (lf 61030076833871)))) (node (node (node (node (lf 1335429) (lf 140203773485231) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 3408201) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866551) (lf 123158724870216) (lf 140200551866551) (lf 140200551866551)) (lf 119311307448473)) (node (node (lf 1695903) (lf 17249018073) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 3424633) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 53332690034775)) (node (node (lf 84628054144109948558278664) (lf 70926621089857) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8855301943827497320592) (lf 11275395112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448843) (lf 15906414757)) (node (node (lf 6375858207) (lf 3211543) (lf 6375858207) (lf 6375858207)) (node (lf 1414163272302936090) (lf 109961363914776) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855446076609772716176) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 111225898279995991999184944) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 3424597) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 119861129461846) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1558297154291458122)) (node (node (lf 1234000593027235859) (lf 141304224653533) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218149) (lf 3506559) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576584) (lf 141304224686305) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396149973103861798) (lf 15435874311) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 35736342732825) (lf 3391779) (lf 35736342732825) (lf 35736342732825)) (node (lf 11658900734477227884572) (lf 117659019165736) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 52232775720983) (lf 13429788193594314162220))) (node (node (node (lf 110512261243017) (lf 141303419314353) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 3440993) (lf 128105521225897) (lf 128105521225897)) (node (lf 7121298999747529801888) (lf 128657893703776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 53332555817045)) (node (node (lf 14295441557) (lf 1720445434923302974) (lf 14295441557) (lf 14295441557)) (node (lf 12819243183) (lf 12483338298) (lf 12819243183) (lf 12819243183)) (lf 128107668906183) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772715033) (lf 12214255633) (lf 31339772715033) (lf 31339772715033)) (lf 14027448519) (lf 66528037642281)) (node (node (lf 8264866511433774596240) (lf 3440943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16980091053) (lf 126456051843126) (lf 16980091053) (lf 16980091053)) (lf 53332287348821) (lf 16980484269))) (node (node (node (lf 1417373) (lf 2089191) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 3178861) (lf 102816082665643) (lf 102816082665643)) (node (lf 11953868503918561476612) (lf 139654083887216) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 139103053766869)) (node (node (lf 100615582834835) (lf 70927023841393) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 15704563818) (lf 62126769446957) (lf 62126769446957)) (lf 12175328513094859710530) (lf 141302345490649)) (node (node (lf 10805813397) (lf 3195149) (lf 10805813397) (lf 10805813397)) (node (lf 12953526425) (lf 15435874321) (lf 12953526425) (lf 12953526425)) (lf 62128917192781) (lf 15638012073)) (node (node (lf 11611185315) (lf 3277119) (lf 11611185315) (lf 11611185315)) (node (lf 69823216705583) (lf 138550948364346) (lf 69823216705583) (lf 69823216705583)) (lf 53332287234073) (lf 69826438291535)))) (node (node (node (node (lf 1597575) (lf 9372026984762365821102) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 3539273) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200551833759) (lf 136352864600136) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930329)) (node (node (lf 139273) (lf 16711884985) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 3539321) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 84628054252200188107194376) (lf 141304359002353) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685090965) (lf 12885426183) (lf 12685090965) (lf 12685090965)) (lf 5436448837) (lf 15570862244)) (node (node (lf 14966595743) (lf 3424537) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 123155503644696) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 132507192107241) (lf 188423) (lf 188423)) (node (lf 57728185999399) (lf 3473751) (lf 57728185999399) (lf 57728185999399)) (node (lf 96718788228420168508112928) (lf 131955757547606) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1558297154224209946)) (node (node (lf 84672462880915) (lf 140754468831452) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719403) (lf 1089543) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 123710025195679)) (node (node (lf 50031738740763) (lf 141303956250817) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396149973036613654) (lf 16107044871) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1695823) (lf 15638257831)) (node (node (lf 87045020344130017658339344) (lf 3162407) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557187741) (lf 128654135607336) (lf 106115557187741) (lf 106115557187741)) (lf 1540282755513507862) (lf 132507057873069))) (node (node (node (lf 237585) (lf 9445818464107210014896) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 3539297) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933327044768) (lf 139653010145376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 51133398294557)) (node (node (lf 17044108140563) (lf 17249067247) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040452267) (lf 13422862408) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769540) (lf 53332690051105)) (node (node (lf 981886983952629915) (lf 3326211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023593) (lf 12885426193) (lf 66524816023593) (lf 66524816023593)) (lf 14966972619) (lf 16712016103)) (node (node (lf 2885984291) (lf 3359031) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244535) (lf 138550679928886) (lf 35738356244535) (lf 35738356244535)) (lf 53332287348809) (lf 69826572574827))) (node (node (node (lf 253969) (lf 1892535) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 3285391) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 123709890928845)) (node (node (lf 6715326495144419672198) (lf 70927023808609) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 16644087928) (lf 97318524526761) (lf 97318524526761)) (lf 129206509478091) (lf 141302345474265)) (node (node (lf 14832345237) (lf 3326221) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 16107044881) (lf 16711622809) (lf 16711622809)) (lf 101553901350691461298487312) (lf 136904835670185)) (node (node (lf 11611218085) (lf 3408193) (lf 11611218085) (lf 11611218085)) (node (lf 96111964126363120197550110) (lf 117660629778496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 119311441764553) (lf 140203907735787)))) (node (node (node (node (lf 873787397950718084) (lf 62129856946257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 3342667) (lf 100617059360931) (lf 100617059360931)) (node (lf 9371810785588751483038) (lf 119860995244116) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9150593986187843240088)) (node (node (lf 1187977) (lf 136904835801273) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 3391869) (lf 11879686315) (lf 11879686315)) (lf 113812943986883) (lf 69825498701855)) (node (node (lf 88520954912905) (lf 141304358969569) (lf 88520954912905) (lf 88520954912905)) (node (lf 12617973908) (lf 14227767303) (lf 12617973908) (lf 12617973908)) (lf 7315628109) (lf 61029942616135)) (node (node (lf 12819095703) (lf 3162395) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 136349643374616) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960776315076) (lf 68727060930667))) (node (node (node (lf 1237127) (lf 132507192074449) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 3440987) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691389105) (lf 123159932829786) (lf 106115691389105) (lf 106115691389105)) (lf 122610245001371)) (node (node (lf 86321931657363) (lf 139104060407996) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 1187973) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485877828) (lf 140202833862863)) (node (node (lf 87421711769747) (lf 9482770506747171700928) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639127) (lf 16912449543) (lf 12416639127) (lf 12416639127)) (lf 7449747535) (lf 1908841)) (node (node (lf 106113677910169) (lf 3408169) (lf 106113677910169) (lf 106113677910169)) (node (lf 16980091067) (lf 139649252048936) (lf 16980091067) (lf 16980091067)) (lf 122610110881991) (lf 139104127639757))) (node (node (node (lf 368645) (lf 9445818463007429755056) (lf 368645) (lf 368645)) (node (lf 1400875) (lf 3457383) (lf 1400875) (lf 1400875)) (node (lf 5033730115) (lf 138553901154406) (lf 5033730115) (lf 5033730115)) (lf 68725987057741)) (node (node (lf 47830836387863) (lf 141304358756543) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 14362386518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769480) (lf 106389051217826615441096736)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (node (lf 12416639145) (lf 14227767313) (lf 12416639145) (lf 12416639145)) (lf 16040845519) (lf 132506789404873)) (node (node (lf 11476967587) (lf 3506487) (lf 11476967587) (lf 11476967587)) (node (lf 35738356211759) (lf 116560715481146) (lf 35738356211759) (lf 35738356211759)) (lf 48934106505241) (lf 62129856897071))) (node (node (node (lf 9961593105864873607174) (lf 8658034793) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 3441009) (lf 129205167022243) (lf 129205167022243)) (lf 13758963909) (lf 139103322218653)) (node (node (lf 1253401) (lf 70927023611969) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 17046741118) (lf 132503030849705) (lf 132503030849705)) (lf 120410416439491) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 3260687) (lf 2214846491) (lf 2214846491)) (node (lf 136901614182553) (lf 16912449553) (lf 136901614182553) (lf 136901614182553)) (lf 123709085556937) (lf 59930564976683)) (node (node (lf 25841275035683) (lf 3522881) (lf 25841275035683) (lf 25841275035683)) (node (lf 140200686117051) (lf 128655746220096) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930391) (lf 132507192058063))))) (node (node (node (node (node (lf 548869) (lf 131407411994831) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 3227975) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200686117023) (lf 116561655005256) (lf 140200686117023) (lf 140200686117023)) (lf 136904298930389)) (node (node (lf 1433735) (lf 8120901689) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 3252619) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47833655337027) (lf 9298154428528259072156)) (node (node (lf 31337759301641) (lf 70926889525313) (lf 31337759301641) (lf 31337759301641)) (node (lf 132504104607913) (lf 10200743943) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 15906709701)) (node (node (lf 4228112411) (lf 3178773) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371881812010) (lf 100065759117336) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855378520966094717072) (lf 1630363545428901930))) (node (node (node (lf 565253) (lf 62129722695761) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 3342673) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356162593) (lf 136353669906516) (lf 35738356162593) (lf 35738356162593)) (lf 52233044189259)) (node (node (lf 1543675923) (lf 8389369917) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 3408255) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 69825364451359)) (node (node (lf 7969714099905612644488) (lf 141304224751857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638441930791) (lf 14630838362) (lf 34638441930791) (lf 34638441930791)) (lf 14027432133) (lf 1612349146718330918)) (node (node (lf 35736342749209) (lf 3211553) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026781) (lf 105564391079976) (lf 35738222026781) (lf 35738222026781)) (lf 990910679573102740) (lf 68727060930637))) (node (node (node (lf 79790579942186610048679940) (lf 141303419347153) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 3342687) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557105825) (lf 138553095848026) (lf 106115557105825) (lf 106115557105825)) (lf 120960977551514)) (node (node (lf 14295408787) (lf 69826438225983) (lf 14295408787) (lf 14295408787)) (node (lf 91277957943850287122169894) (lf 12214255621) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 99135754527527676485861384) (lf 140202699612367)) (node (node (lf 120409073885339) (lf 3162371) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 10201735192) (lf 35737953558569) (lf 35737953558569)) (lf 7449862223) (lf 66527500754985)) (node (node (lf 123708011454621) (lf 3260715) (lf 123708011454621) (lf 123708011454621)) (node (lf 16980123837) (lf 117659958689846) (lf 16980123837) (lf 16980123837)) (lf 14967038151) (lf 139104396091597))) (node (node (node (lf 1286289) (lf 2040039) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 3457387) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13624729795) (lf 139653681234026) (lf 13624729795) (lf 13624729795)) (lf 139103322218715)) (node (node (lf 84022336846697872777953286) (lf 1153061708313116862) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446959) (lf 15435874309) (lf 62126769446959) (lf 62126769446959)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 10537361557) (lf 3211529) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184567) (lf 14630920282) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783) (lf 16175145129)) (node (node (lf 95119098552483) (lf 3522875) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638576148527) (lf 128655343566906) (lf 34638576148527) (lf 34638576148527)) (lf 66526426865737) (lf 61030076833839)))) (node (node (node (node (lf 1597573) (lf 9372026984762366017742) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 3424585) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866543) (lf 126457259802696) (lf 140200551866543) (lf 140200551866543)) (lf 136903762026649)) (node (node (lf 1695919) (lf 17249018041) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 3449251) (lf 4094009387) (lf 4094009387)) (lf 56630687899719) (lf 53332690034767)) (node (node (lf 84628054252200188107210772) (lf 70926620958785) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827497287824) (lf 12214255623) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5167996997) (lf 15839592644)) (node (node (lf 10805829787) (lf 3277079) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814563866) (lf 116558433779736) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1744981) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 111225898279995991998988336) (lf 1613957) (lf 1613957)) (node (lf 31339370061863) (lf 3359063) (lf 31339370061863) (lf 31339370061863)) (node (lf 96718788228421268288241696) (lf 123159664394326) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1558297154291458074)) (node (node (lf 10134659219) (lf 141304224653501) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 3539327) (lf 15906349229) (lf 15906349229)) (lf 8486466154191170060422) (lf 123710025195735)) (node (node (lf 7969822190145161560200) (lf 141304224686273) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396149973103861782) (lf 15436144742) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480325) (lf 16040927463)) (node (node (lf 53328528777241) (lf 3178789) (lf 53328528777241) (lf 53328528777241)) (node (lf 11658900736126696652828) (lf 119858042454056) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 48934106488855) (lf 16175177963))) (node (node (node (lf 6198790635083801870468) (lf 132506789224625) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 3473761) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 131956428636256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68725987057755)) (node (node (lf 14295474325) (lf 14093889002892771967038) (lf 14295474325) (lf 14295474325)) (node (lf 16040468655) (lf 12885426181) (lf 16040468655) (lf 16040468655)) (lf 128107132035269) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 3227907) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 12215001142) (lf 66524279136297) (lf 66524279136297)) (lf 14966989007) (lf 62129453998121)) (node (node (lf 8265006124671624773776) (lf 3522863) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16980091037) (lf 128655075131446) (lf 16980091037) (lf 16980091037)) (lf 48934106603593) (lf 9298240007368015970476))) (node (node (node (lf 1679517) (lf 2089175) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 3244397) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713432342723) (lf 138555109113976) (lf 112713432342723) (lf 112713432342723)) (lf 121510733455517)) (node (node (lf 118207768879251) (lf 70927023841377) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 16107044869) (lf 62126769446953) (lf 62126769446953)) (lf 12175328519691929477186) (lf 123710025179297)) (node (node (lf 12684894365) (lf 3244301) (lf 12684894365) (lf 12684894365)) (node (lf 16711688377) (lf 15436226662) (lf 16711688377) (lf 16711688377)) (lf 62128917192777) (lf 136905372803273)) (node (node (lf 11611185315) (lf 3309887) (lf 11611185315) (lf 11611185315)) (node (lf 69823216705567) (lf 139650460008506) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769369) (lf 69826438291503)))) (node (node (node (node (lf 1335443) (lf 9372026984762097385646) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 3162443) (lf 127004935774371) (lf 127004935774371)) (node (lf 7084410014100092207262) (lf 138551887888456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903761928345)) (node (node (lf 270353) (lf 141303956185305) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 3187075) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 69825498701911)) (node (node (lf 88520954929301) (lf 141304359002337) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416491669) (lf 12886007872) (lf 12416491669) (lf 12416491669)) (lf 6241787981) (lf 15839297700)) (node (node (lf 10671579287) (lf 3473689) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 126454038577176) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237781) (lf 129758144315562))) (node (node (node (lf 319495) (lf 141303419363565) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 3490135) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421881) (lf 136353804124246) (lf 106115691421881) (lf 106115691421881)) (lf 122610379350219)) (node (node (lf 1220629) (lf 140754468831420) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 139269) (lf 3288719399) (lf 3288719399)) (lf 48933703852103) (lf 123710025162959)) (node (node (lf 50031738707987) (lf 141303956119745) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819308727) (lf 16107233392) (lf 12819308727) (lf 12819308727)) (lf 5436465227) (lf 128108608413863)) (node (node (lf 87046200935750735069642768) (lf 3211559) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139101174472891) (lf 131952670539816) (lf 139101174472891) (lf 139101174472891)) (lf 1540279456911376406) (lf 16980484331))) (node (node (node (lf 368657) (lf 8892402629997261095088) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 3359079) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602263833815416992) (lf 128658296356966) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 53332555767885)) (node (node (lf 30238247673875) (lf 17249067231) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 14227767301) (lf 12819226791) (lf 12819226791)) (lf 7969930299079227113608) (lf 53332689952801)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 66524816023577) (lf 12886089792) (lf 66524816023577) (lf 66524816023577)) (lf 16040714443) (lf 15638257865)) (node (node (lf 2886000675) (lf 3408183) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244527) (lf 139650191573046) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769431) (lf 62129856929839))) (node (node (node (lf 385041) (lf 1761463) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 3309935) (lf 102816082649251) (lf 102816082649251)) (lf 13758931139) (lf 139103322218709)) (node (node (lf 7895918115861830975622) (lf 70927023808577) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 16912449541) (lf 106114751783085) (lf 106114751783085)) (lf 120410282221763) (lf 141302345441489)) (node (node (lf 14832607389) (lf 3162383) (lf 14832607389) (lf 14832607389)) (node (lf 106115288604825) (lf 16107315312) (lf 106115288604825) (lf 106115288604825)) (lf 123709085573321) (lf 9150666052579047833768)) (node (node (lf 1384613) (lf 3440961) (lf 1384613) (lf 1384613)) (node (lf 106115691405495) (lf 119859653066816) (lf 106115691405495) (lf 106115691405495)) (lf 136903762043093) (lf 132507192090831)))) (node (node (node (node (lf 1089541) (lf 62129856946225) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 3359055) (lf 127005338427555) (lf 127005338427555)) (node (lf 9371810785588483047582) (lf 123159530176596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9150562459341049888920)) (node (node (lf 1319057) (lf 1153058409375531192) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 3416479) (lf 11611234469) (lf 11611234469)) (lf 118210990497987) (lf 52232909938767)) (node (node (lf 101715631349909) (lf 141304358969537) (lf 101715631349909) (lf 101715631349909)) (node (lf 12349374612) (lf 14228185172) (lf 12349374612) (lf 12349374612)) (lf 14027432139) (lf 61029942616103)) (node (node (lf 14966579351) (lf 3195163) (lf 14966579351) (lf 14966579351)) (node (lf 103366643761306) (lf 138548666662936) (lf 103366643761306) (lf 103366643761306)) (lf 990910679573102740) (lf 62129722712141))) (node (node (node (lf 1368199) (lf 132507192074417) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 3490139) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691389089) (lf 126458467762266) (lf 106115691389089) (lf 106115691389089)) (lf 122060556427466)) (node (node (lf 10268876947) (lf 1153060608667254972) (lf 10268876947) (lf 10268876947)) (node (lf 4228243499) (lf 10200743941) (lf 4228243499) (lf 4228243499)) (lf 99135164195684672269221896) (lf 140202833862815)) (node (node (lf 102815008792731) (lf 9482770506747171569856) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 16912539772) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 66528037642343)) (node (node (lf 123705863954585) (lf 3424553) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021037) (lf 102266795671606) (lf 139100906021037) (lf 139100906021037)) (lf 14967054551) (lf 139104127639725))) (node (node (node (lf 630789) (lf 1024121) (lf 630789) (lf 630789)) (node (lf 32438613270563) (lf 3506535) (lf 32438613270563) (lf 32438613270563)) (node (lf 5033746499) (lf 139653412798566) (lf 5033746499) (lf 5033746499)) (lf 68725987057693)) (node (node (lf 47832447000599) (lf 17114718431) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 14630469637) (lf 1450033) (lf 1450033)) (lf 8560262142083443753096) (lf 106390194929471084095537184)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (node (lf 12416639129) (lf 14228267092) (lf 12416639129) (lf 12416639129)) (lf 8781650092566125297862) (lf 132506789404841)) (node (node (lf 11476983971) (lf 3522871) (lf 11476983971) (lf 11476983971)) (node (lf 35738356211743) (lf 117660227125306) (lf 35738356211743) (lf 35738356211743)) (lf 66526426882073) (lf 69826572574799))) (node (node (node (lf 1302673) (lf 8658034777) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 3457393) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295834821) (lf 139103053717709)) (node (node (lf 18143619768341) (lf 70926889590897) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 139271) (lf 132504104607919) (lf 132504104607919)) (lf 129206509461699) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 3293455) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433495704) (lf 16912621692) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178579145) (lf 61030076604459)) (node (node (lf 30239321546787) (lf 3547567) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115691372719) (lf 131954281152576) (lf 106115691372719) (lf 106115691372719)) (lf 123709622509721) (lf 132507192058031))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131407411994799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 3342663) (lf 56628003266595) (lf 56628003266595)) (node (lf 105015911309487) (lf 117661166649416) (lf 105015911309487) (lf 105015911309487)) (lf 123709622493337)) (node (node (lf 1695879) (lf 13872528070709319761976) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 3375481) (lf 1417261) (lf 1417261)) (lf 56629748359235) (lf 9298167940976408625308)) (node (node (lf 48929945346057) (lf 70926889394241) (lf 48929945346057) (lf 48929945346057)) (node (lf 7084346957107568115856) (lf 10201653272) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173263995074) (lf 15906709669)) (node (node (lf 4228112407) (lf 3195157) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371881811994) (lf 102264782405656) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855446076609906966672) (lf 131407546245323))) (node (node (node (lf 1122437) (lf 62129722499121) (lf 1122437) (lf 1122437)) (node (lf 8486322024707362447494) (lf 3375445) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 35738221944865) (lf 138552693194836) (lf 35738221944865) (lf 35738221944865)) (lf 51133398212635)) (node (node (lf 1812111379) (lf 68726792364093) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 3441023) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 69825364418639)) (node (node (lf 7969822190145161576596) (lf 141304224751841) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772698647) (lf 15033171975) (lf 31339772698647) (lf 31339772698647)) (lf 14832771277) (lf 1612345848116068390)) (node (node (lf 53328528793625) (lf 3277089) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311931) (lf 109962437656616) (lf 68723839311931) (lf 68723839311931)) (lf 1761367) (lf 68727060930605))) (node (node (node (lf 79791760533807327459983364) (lf 141303419347121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 3375457) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197728417) (lf 139652607492186) (lf 141300197728417) (lf 141300197728417)) (lf 122060489179290)) (node (node (lf 10537345173) (lf 1720445434923434078) (lf 10537345173) (lf 10537345173)) (node (lf 11879702699) (lf 12214902838) (lf 11879702699) (lf 11879702699)) (lf 128106595147973) (lf 140202699612319)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558553) (lf 11274616849) (lf 35737953558553) (lf 35737953558553)) (lf 100949364644900102929465414) (lf 57731273269289)) (node (node (lf 123708011454617) (lf 3309867) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 119858981978166) (lf 139101174472877) (lf 139101174472877)) (lf 999917878962077846) (lf 139104396091565))) (node (node (node (lf 1417361) (lf 2040023) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 3506539) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 111063963566275) (lf 136355548954736) (lf 111063963566275) (lf 111063963566275)) (lf 123709890977949)) (node (node (lf 84023517546408279781031942) (lf 2105473) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416605737) (lf 15436128358) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 123710025212065)) (node (node (lf 12684861595) (lf 3227913) (lf 12684861595) (lf 12684861595)) (node (lf 101717107875993) (lf 15033171985) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 16712016073)) (node (node (lf 11342749859) (lf 3277117) (lf 11342749859) (lf 11342749859)) (node (lf 34638576148511) (lf 131953878499386) (lf 34638576148511) (lf 34638576148511)) (lf 66526426865689) (lf 69826438324303)))) (node (node (node (node (lf 1204359) (lf 9372026984762366017710) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 3457353) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866527) (lf 128656283091016) (lf 140200551866527) (lf 140200551866527)) (lf 136904298930377)) (node (node (lf 927837191354318982) (lf 16712016089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 3473785) (lf 7315234859) (lf 7315234859)) (lf 47834057990211) (lf 69825498701915)) (node (node (lf 84628054252196339615170568) (lf 70926084087873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827363070096) (lf 12214919222) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6241755211) (lf 15839592612)) (node (node (lf 10805829783) (lf 3375385) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 117657945423896) (lf 105016045559979) (lf 105016045559979)) (lf 6241820693) (lf 130857723322570))) (node (node (node (lf 1105927) (lf 111225898279995991730552880) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 3408215) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288176160) (lf 126458199326806) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 12765570287955624935450)) (node (node (lf 10403094675) (lf 141304224522429) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 57349) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489772093574) (lf 123710025195727)) (node (node (lf 1269787) (lf 141304224555201) (lf 1269787) (lf 1269787)) (node (lf 1396146674501730326) (lf 15704342535) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906611405) (lf 131407277777063)) (node (node (lf 53330676293661) (lf 3195173) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559227) (lf 123156577386536) (lf 12953559227) (lf 12953559227)) (lf 52232641372183) (lf 139104396091627))) (node (node (node (lf 7379382255801213173892) (lf 141303419117745) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 3490145) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545760) (lf 136354475212896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 53332555816989)) (node (node (lf 7822122132367603810436) (lf 14093889002892771967038) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 12885991488) (lf 11745452199) (lf 11745452199)) (lf 128107668906181) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136281) (lf 12482723857) (lf 66524279136281) (lf 66524279136281)) (lf 16040730831) (lf 66527500509225)) (node (node (lf 1335331) (lf 3178801) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 131953610063926) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426882133) (lf 1957999))) (node (node (node (lf 1679533) (lf 2089143) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 3309933) (lf 102815948431523) (lf 102815948431523)) (node (lf 117111478853827) (lf 139654620758136) (lf 117111478853827) (lf 117111478853827)) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 70927023841345) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 16107217008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113813212455107) (lf 141302345490641)) (node (node (lf 14832378013) (lf 3260685) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 15704342545) (lf 12416524441) (lf 12416524441)) (lf 101553310987325458780586000) (lf 136905372803241)) (node (node (lf 1351843) (lf 3350935) (lf 1351843) (lf 1351843)) (node (lf 69823216672815) (lf 109964048269376) (lf 69823216672815) (lf 69823216672815)) (lf 66526426767385) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1597587) (lf 9372022478413690945710) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 3195211) (lf 127005338443943) (lf 127005338443943)) (node (lf 9371810785588751548590) (lf 139651399532616) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9150593986187843240136)) (node (node (lf 401425) (lf 141303956185273) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 3219847) (lf 4094009381) (lf 4094009381)) (lf 98531217785703672605851654) (lf 53332690001951)) (node (node (lf 119307280507017) (lf 141304359002305) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684927125) (lf 13422362631) (lf 12684927125) (lf 12684927125)) (lf 7315529805) (lf 129757942939812)) (node (node (lf 12819095707) (lf 3490073) (lf 12819095707) (lf 12819095707)) (node (lf 104466222637226) (lf 128653061865496) (lf 104466222637226) (lf 104466222637226)) (lf 119311307415701) (lf 130857655943338))) (node (node (node (lf 581639) (lf 132507192107217) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 3539287) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691421857) (lf 138552827412566) (lf 106115691421857) (lf 106115691421857)) (lf 122610379350171)) (node (node (lf 46731190542357) (lf 140754468700348) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 1187845) (lf 4228259887) (lf 4228259887)) (lf 57729796874311) (lf 140202833862871)) (node (node (lf 10404224882845128286226) (lf 141303419248833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107859607) (lf 16643981319) (lf 101717107859607) (lf 101717107859607)) (lf 5436465223) (lf 16040911047)) (node (node (lf 87046201075363972919820304) (lf 3227943) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12685107373) (lf 136350717116456) (lf 12685107373) (lf 12685107373)) (lf 12617996333166656798742) (lf 15906726093))) (node (node (node (lf 630801) (lf 9445818464107209818288) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 3408231) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1597507) (lf 131956831289446) (lf 1597507) (lf 1597507)) (lf 68725987057749)) (node (node (lf 47830433718291) (lf 17249067199) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 14228168788) (lf 16040452263) (lf 16040452263)) (lf 8560226109437932765320) (lf 53332287299617)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (node (lf 66524279021593) (lf 13422362641) (lf 66524279021593) (lf 66524279021593)) (lf 14966972615) (lf 15638257833)) (node (node (lf 1306066984232058915) (lf 3424567) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 35738356244511) (lf 105565599039546) (lf 35738356244511) (lf 35738356244511)) (lf 53332287348761) (lf 69826572574823))) (node (node (node (lf 647185) (lf 1144050660230742198) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 3375473) (lf 129204361715875) (lf 129204361715875)) (lf 14295802051) (lf 123709890928797)) (node (node (lf 7896026205551489900678) (lf 70927023743073) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849709) (lf 16912523388) (lf 132503030849709) (lf 132503030849709)) (lf 129206375243971) (lf 123709622460577)) (node (node (lf 8117414157133615939732) (lf 3211535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184553) (lf 16643981329) (lf 136902151184553) (lf 136902151184553)) (lf 132505178595529) (lf 1925227)) (node (node (lf 1417381) (lf 3473729) (lf 1417381) (lf 1417381)) (node (lf 106115691405487) (lf 123158187999296) (lf 106115691405487) (lf 106115691405487)) (lf 119311441764505) (lf 132507192090799)))) (node (node (node (node (lf 73733) (lf 62129856913489) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 3490127) (lf 127005875298467) (lf 127005875298467)) (node (lf 9371806279240076607646) (lf 126458065109076) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9150593986187843141784)) (node (node (lf 1450129) (lf 2072701) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 3441021) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 69825364451415)) (node (node (lf 119307817394325) (lf 141304358904033) (lf 119307817394325) (lf 119307817394325)) (node (lf 12617810068) (lf 14362001415) (lf 12617810068) (lf 12617810068)) (lf 13758980293) (lf 57731273252903)) (node (node (lf 14966841503) (lf 3244315) (lf 14966841503) (lf 14966841503)) (node (lf 104466155389082) (lf 139648178307096) (lf 104466155389082) (lf 104466155389082)) (lf 120960776315028) (lf 62129722712109))) (node (node (node (lf 1630343) (lf 132507191877809) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 3539291) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197744825) (lf 128657491050586) (lf 141300197744825) (lf 141300197744825)) (lf 999920078253801626)) (node (node (lf 117108257235091) (lf 2089087) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 10201636888) (lf 4228243495) (lf 4228243495)) (lf 99135754491495030974873608) (lf 122610245099727)) (node (node (lf 120407194837147) (lf 9482770506746634698944) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292327) (lf 17046683655) (lf 12819292327) (lf 12819292327)) (lf 6375989323) (lf 62129454243913)) (node (node (lf 123708011454623) (lf 3457321) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021021) (lf 105565330604086) (lf 139100906021021) (lf 139100906021021)) (lf 122610110881943) (lf 16980517101))) (node (node (node (lf 368669) (lf 991317) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 3539303) (lf 58827831877675) (lf 58827831877675)) (node (lf 1450199766641705027) (lf 131957099724906) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 105181121517887267174711324)) (node (node (lf 30238650327059) (lf 17114718399) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695688749) (lf 14630821978) (lf 62125695688749) (lf 62125695688749)) (lf 1663051) (lf 106390194929471083827036192)) (node (node (lf 6241394717) (lf 3547567) (lf 6241394717) (lf 6241394717)) (node (lf 16711622839) (lf 14362001425) (lf 16711622839) (lf 16711622839)) (lf 1712209) (lf 128108608430249)) (node (node (lf 93469629776035) (lf 3359035) (lf 93469629776035) (lf 93469629776035)) (node (lf 69823350956087) (lf 119859250413626) (lf 69823350956087) (lf 69823350956087)) (lf 53332287332425) (lf 69826572574767))) (node (node (node (lf 1433745) (lf 8658034745) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 3482023) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14295867589) (lf 139103053717661)) (node (node (lf 18143619768329) (lf 70926889590881) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766697) (lf 1187847) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 3326223) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 17046683665) (lf 1531963) (lf 1531963)) (lf 132506252353741) (lf 1630363545496281162)) (node (node (lf 56627600613411) (lf 3391811) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691372703) (lf 136352327729216) (lf 106115691372703) (lf 106115691372703)) (lf 136903762043081) (lf 140203907735759))))))
set_option maxRecDepth 524288 in
private def p2474032 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2434f8add1a6b19843204d119a222adc00e835b03ea0c74437831915f205c46978aed0eca33ba67fcd3515b2001467f84269a970ddc182825699ff2b044388cff15c935263df885a99ff1cec0fc80fb0e862b446a18cff1599351e1e380709a8b2adc558801d0bf2160449b88590e021c0c42d86b50d721f043e1808f00e20b640ba84509a8706c46a0cd3915c134d656c8d0f15b200140818101065234d42134d3f953a28a269ecd07141134d656c80fb004a007c69a81b115c221c44368ae515f223d44438a87151e25844ad8aa1141e232439084c11a722b4269dc7d10f5134e62fc885f10ba2b5457a8d3788fa19d42cd4d3595b22b040fc8acd10e221b45728af91a5e34ce576876519fd34c61b481f504a134be47887d7110e2324689ca871a0f2a8c5504d0383ea0c6267fcab71562007442f8c8b15aa321c0274c8b83ea0da412a4a1d99f62a1a50cca8b151a29ea4e2c85f190e2b524dbc47d0e2525465478886929f283c214ca7f151d0016002842901ba2b146918ac50e8a344245ccab500062abc03d820f12f213b654289b68853001456c805b084f219c578405b8e8a3402002cd0301ba2b146918d0301ba2b1411581030202068c55b8023003e001412089bf12b62a3c44388e710be217456a8af51a522b341ac83c5089e0c6422a83fd03ee22d43df8308800b340c06e8ac5020604040d18183025e034455b8ab100b22ad40018001155e0ad402d8ac9026e266c4ce89471296341c4bb898b136a221c03d820f150e14cc4b08a2d14aa001468c8cff03622b745748ae1084e0e7c13c808f0d660682213cab715621024203808e80b70ad468180dd158a271408181010306016455a800300022abc02d807b12ea25dc4bc89471296253c4d18d07133a26dc4438139041e2a1c4b089df145a2a842148425084e0e12214c059156a06dc34585b10e42231c02ec86f15f1016e5628d1300b62b34002896110de2a1c57c888711e223a447988e710be2bb457a8ae115aa0f143df86751171016e21284270852221c543896113be0e12002c2b50306017402d8059156a00140008a1d145a295468c8139133626744d08947129625444d189cf131626d450c81b705e233fc3ec84ed191534b648b88b29a072b646818d0e9a5711f426e4d21898228464ae8a1099fb1ed445a49c583f20aec4e28cfd040a2b1469087451a4534865628183020604040688059156a008c00f8aaf048226e44df896112b628b452a8a8f10d22bc4443885f10ba2b5457a8d211a4a01ec4ba8947134634a456681b706b223cc1a0840115f134a647381b112162b8457686751a4f1efc4594d25892a16c42a287229a432b1443a8ad899fb2b9467e88731589345e4688d0594622a345534cfd95ca03744388ad8940b2a1450249c583060aec67e83830206040402d8059156a000c0008aaf0462271409c8d05158a343c56c8d131a2e25845168d1900f625dc4a589c304ce3484691c86915e1348655a8aaf00f625d44a38d1712c22a84683886f15f2347e3f088c89a3b1efc68dc92b1165346634e84950b61345e16e81a3150e21a4578888711ce10a442e8acd15ea34561ac8d089a272b14688c87315c9343e43a8ac49a1b19243154d0b8ff22162684c3c508a9271611882bb0206040402d8ab500062abc4cd899d1342251c4a5895112ee262c4da89c500f6099c6828ac519fe29544b08a8710d22bc44438d07939e268c02d8059156a10a40db890905e1341606e8d03840a2b64680c87115c933fe0018001155e039c10784950fc61c8a67ec05b00b2000c000813704ca268453989c499f72a8c52a4cf98b3e168418d817519ef14ac0384cf588fe165c18f83c319e70f040384ce38a42338a678c2b304c933be389870f0a5a1f0c0384ced8e261c3c296848099d723a44644ce98a460a840384ce78472339652a8aa31371338e29188b299c309ac1cd4cdf881e10340474cdd81c6038466a4cdb86561c9466cc9d919af29fc52d4cd58412082c650cca1000d334e0f0871499a3067c3204ccf829a1902666c0dd0659332e102832a944f289c5164cc991a622d2513c961144d331e3378070998b10341cf4cc3877e32b2660c7910f2e0ab4291807092d7018c0da896b152e269265fc977197b018c4a5896a99771f443924945928a001a65cc5010f2932de0038063128a2a544b44cb5950e32ce55189d299630a841cb4caf94aa1c8a656c7bd0f7601c2655c4ff19531b1431e4ca7875e0e62652c3e91191126e24d8ca389f6119a650c07b12922a5c4bb4c9f92ee01ea64ecaa3150d326e231878e9933217c60e4c9783ea012c12a4c9583ce0c72649c47d1923032c2d04c8d99262ff45df8c8d069a0d3c1a18ba51712217c6488bf09927324c5e78c570692221c39d874310be1c34608847d18fd324e646834306920d4c1aa8ba1170a217c5e18c9183ea323e065831c991b221c39d873d0e92217c3868c1f08fa3032645c4950d2615942a34c898e761cf43a1874518222ed4643c47d190b07d43894c7d98ee31f40fa8c83977e32061a98ba098ff307c39e8c2298fb31dc1a6834903ea2e9263dc5c918ea166c23e8c7998f230b42f48c0698f317542ec8c0a98ef0d0c18c4c7598ea31dc60c85d5183931de2f085cf185931d66128c350b96313a639c029015e05940a7807d00e1) (ReplayFast.packedGroup 6 0x2b4202ec8e70042007c089898f12c22a84250885d15f22bd4465892f15690006010801f06aa044c4c78993132e25844ac895d154227d45488001104201726c0c887121a3584570400191ce000402e4d5d80b6355606e8d4190d22b12690cd2114b934f624687269a6734f44644ab58d2a2b82557c40b07310006000843080b31a54465400180b22ad40008aaf11962324353869f05723602691c0dd158a1774691405b95b221d402d4821904235f268ec8c719bf341c5234c8b85aa023a48eca2b0dc210a64ac8a4a80b72b640978ac508522b3402d8d5507a20fa46538ac88943217442f84a115e914ee47986990dbe042629d88c680b7000c0c180fb0042007c084832719be044c4c7899712c225745508a9100b63552250cad5078a3572213c025003e1cec68e84c50ada2bb202dc1f9156e2ac400e886715e221c457282051582109c027805b11e234ca213c4271a81016e443873b00b6322c560442791e63692084c003084e2474068810910ce2bc42f385ed0bde2b545708ad11aaa17244338af110fa12826d0c7c700e1128655b8ab1003a21c45728d9d1196232434487cf0fae1f842e38aed15d2128424e85810df21c0433986770cc206fc2818071011e09b43cb4d9d954e25644eb832a9b2b32cc4dc491d8006060c010801f11ce36741938d950226263c4b08aa11b462b846d28af9122e24746d04da580b22ad40008aaf1196232434c868f058236026d1c92f126a368657a8d9f90ba2bc26cec0031b2a109a6cdc1131b332a446cbca51132d109e6a1834f084d350e010801f0226350c4c74d9590ce2bc42f68ae1125e35f26c9c73b0e8a321c5604d918fc21caa6c7c4790b3536364e98aa313e110a656c8cdf085136264ac8a8a9b0b337c56c499b952a266a6b2ca8b151a27d268ec7590ede2b941028ac099bf109c2e485e70bda17bc56a8ae115a234dc6be471d8e3a34024a5c47d0b3510a656283470006060c010801f0226263c4c9899712c225644ae8aa113ea2a446b2894b1b1a0f4456284291b0926760cf841c92970f444c9895913ea263c4b08aa10306347457a8d8907a22adc5588059156a0004557842d08620e9c15a8ac9026e26744a5897700f614cc66f8af91b17232c2a288c89acb263c4b089d31aca362a6c6caf510ba109a6c5c86d15f227161ef832a8853239c0818af907be232421882b91389040e473891112262bc457688870852040a6b2c1830652347457a8d651b1324042134d65932625644fa812f085a0e841d38d649a3b265c4ae8a91132625644fa898f12c22a8468e8d8590da2be441084269b0301ec09c8977152e2672410c8f50862232444382dd0f9e1cec4108aed0f7e214a68ec8e708620ad44e2824315f127164738059156a000455788cb1192151403d89771296267409c868f15c2249c4958af115da2084443424391ce24444898af115da221c17681038e761d2456089c515a1000e06881030006037468e8acd158a068c55b8ab11b022b8412183d108020ff41ff8af9011e36146914d878ede2bb26c2c695156e2ac400e88f311962a9c4ac8a3110be21742d88ad515ea120c1e2835906360c6406280cd03ee07bc00d807108ee13bc2334243958a348c5668ac51afa2adc1e283591aee112c18c8341125a0b241518243061136065668ac51a4636046be4d839a26232a6c0c92f10be2b5433a8d7f878a22da6bec85d15e935ee3ee88c69af3258455088ca9aef0f146bac359089d35ce18284529a3b06c4570800301ba2b140978d1d1a460f4442e8d6115ea2be41ec8ac91ae30eec1cc4d6f88fe35b62d18d6b862e1c526b4c57910ad353666b87249a3b000c06e8ac5020604040978d2303622b844378af910be217447a8ad515ea19d44398d4d15ca2a844b08a87110e34746444d6788fe01c2214c023003e0bb43a582370852221a6b2c3991591358e4ad89be9ac32adc00e885f10ba2b5457a8675122a001645b88b307960f340024d5f8d7e13fc32340e7876a0e62001cad9084e000c1e88ad9025e217c42e8ad515ea039c56683c51aba2be46538ac907d2343a6aecab7003a245c6adc8b7116a19f433f8d598f9601c2073cad901ce35524c5c86715b1039e0c1805900022abc1ec83df026e039c4ce8a971315355e33e88b295372a7454d4d5590da2be2001cad90006109a688c3fb194d000e56c8003020604046888d0e9a8b23cc34788ca9a23008c00f8d11158221c45728745047a26e46a1c96113a60caa214c429137d3446097887110da2b9457c81a30656274c4eb896112b22a1c5538d110e761cf43a18aed15a2350c56683051a8a2b8447988cb10be2174344868f15aa2bd456e866b0c81354647a8af89a530c1422a4d11910e217c42e8ad515ea07d46948acd19ff0f144dac369063100163e480708007060c068800519fe03746888ac5158207e402c800300022abc15f820d136a252c4ce813707a221bc1a08af906c20f645664d1199fe03745628d2301a20404081800519fe0374688873b158a2b040fc887310de2b9457c871d0e3e1cf43a18aed15a2354456683051a6135460d888f515c223242c08aa712b228c442f885d0b622b5457a86890c0619d449586f89a232b146918d511a21354e1dd8af49aa32b1456081f91a9f0f441ad83409a232b146888ac09a9b06c447a8ae11196)) (q (ReplayFast.packedGroup 6 0x10c26e0c37104b136fe6478b449b7b21b45b04dbb90ea2d32685c0a1013e244c6854db98d1219024b4c96900c536de34488d0928f095c10c8b4c928b251c4a24db5891a16c26d8cdb1169936ce22a8b549b6310042294da789ae2d626d2c25f04c618b43158131026a139c2708cb6919b23e41ec88cc942b2a5450a4d57925a36846a387c51aad368645b88b50cfe35f26cfc57f1b49351e1e48d469b0f14a4292870c9aab35546c0c6790f9222ca6aacd59116622d433d8d469aa7338c2814d418a56120269cc09d01422d845b485fb0e01348667287c90f963482699cb7511ee2e02691cce50f8e1f14690ccc700e233e61e488b699cb22cc45a83c7198f19c46634c978aaa152442c4aed878a0c6a568c6b50df12b160658607024d2b060b7852f1b412af6182844c95330b344284a0f94fe283a514c7990e19289e23e85a492bb0fa402c471d855201c2081c3df1191000e5788001157a000c1a1871d12ba227439d886315f22194572886715b2009400f81030ec21d9c5768ad10fae12344efcd210e4525764318af910ca2b944338ad9004a00842e4860d0c2a184c56a8ad115c2277c2468695159a16c46c38a2f1a7e16424adc961145a16c238ec00315e21c744348ac511160d0c0008abd12b62b544308af512522b341a28ac11a0607d4456870e8e3b2254473895d15aa218457a89251222249c49487670ea62bb457c8ae1159a2b44572871d0bbe34ca4f5cd071531000e0018af09317258452a872691731a54213c3df1195000e0008abd1316000c08188b90c2a184c2138ad115c22b344efc86910ca218c5628ae515f20f7c24688fb137f1a5402c89599a0a16c24abca8d146122e61b98023003e227443488650e762b1457287690ece2b045688205091a1c9c672823c82070dcc2e4889d12b62b542e681028007222c0008abd06e6000c570892715ea21844ab40039316000c4738001157a25644ae8ad510c22bd4492891112521d9c3a98aed15f222e4566495d800226fc55e495991ce0dcc434886510c6256c5628ae515f22b5434a886115ea24944948aed159a1f5c1ef88c71a662a845538ad112c225644dc89d712ba0cac56081f9192d000e0008abd0b92000c56a89bf86e6256a001c5cb10c2000c570442780022af41b989bf0c1a18543098ad515a22b842138da6937f227443288630c1a18543098ae515f22b545688ae1091a369c34a8a270b61265e5518a2c92af256c56a44279452255c2138d4092bb008c00f874106c1256e55b801d019633e418d82a9063922e65688ae51a661c761ef8d4086c30bb412041038ece2b42000cd5515e20d84000400580f60fcc4bd8a7313d500060008d231aaa040c06e80db000a2b345628af1156e00741ac885f10ba2b5457a83c506360c64250c0cd03ee01c43e4867d11750016562887315ca21bc57c8af110be217456a8af50942001469c8ac1150e0d6c0fa89610632277c1d083bb15920f641c3471b8abe1bfa29dc1f50eca1c3a002cab7003a14ec5708675000a24ac38e874b15d914ee47a8021003e06c434a8113131e264c4ca899712c225644ad895d145a2a8452589bf152216c402c88c70a76221c1f08d530e3622e26b0c7c7079622d26adc73d1aa312343914d0f8cd622ea081cad90206343a6a1c1f50eca1eb43874d39910e36046a8471d86aa008c010801f11ce221c5478a9112b625744df89970482044c17681b115da24ac57041098a720422081cd5515e2348c55b801d02061c74566885f10ba2b5457a83c51ab534a61b48d288e3b2b6455b886d15f2217c42e8ad515ea1c740d181b115c234e42f886750dfa1c0c2cd88b30d6a11fc3df85848e3b23d41a78021003e044c38e82439332221c4af8a9282073554578834f15b2348c4738103159a090c57a8917125a2be4576887115ca1f5c39e88871a5e2a1c194896114aa1c92680c3af0631090e6aa8d9e82073554578834f15b2348c6cf8af5020606c45708d61125634e457c8aed15a20f7c3a48d2f1a01040e4738d5515e20d3c6918021003e044c4c9899712b225744fa8a91110e1c7457c810304860ca4218471d803e0084089898f12c22a841ef8d430e3a2322522ca451b5f01ec4aa897e9aab35544c54dad919e10c441186de9b5715b436f4da994aa2a8c504491d923a1642699c025003e15b439f87d71a6613126d3c025004216446c3c6490cae35fc57a4427941626ec0128023003e1cec213823d098a2b042b68d869b0b1fac4634d239a4636126aec3bb117527061da88b6937b1f040384821952608f402ec95f1381016e54689bc8007249c57a40018006060c068805b01ba2b146918d5d15e2000402e836186ae0d545608acd0686208202ec3d10042007c089899512b626fc02e8acd06c22b04011801f06b20d0443981f915ca1d1411e405d803e0084089899712ba2a4402e8ac110e621bc5728af90e8a23d44434d538046007c11e873b0e9e1d2c5688aed10ba217c57a8ad50f7e2ad623e870c80bb0d6c4378af907b2340c564885d1aa500060008acd156a01726d2c7c110b501760008acd00ba008400f8113132e25745488361158221cc4378ae515f21d144438d2f11d22bb457a8da3878a1efc45a4d9387ea0e621b0c361104135f63e28da080bb017455ac34306ae2b04410cd03078a35f2250c7431b26) (ReplayFast.packedGroup 6 0x123403d8b6d12f622c4539892d131a2d5421380e4993b2a9c5508a8d154628c45458a470b62221c25bc4b70db122c63a880a1013e352240fcaa1193a221a3accb690b9219245a2881f16f218242fa8b5916c21a2c43188b110ca24945c085c90142027c5b6848d0b6228cc51a8a7f14a2296c5558db11c8a215c3d7875916e136c64928b810142027c04e807f01021f3c40b88c711a21ebc47d83d110b62d5444d845291631a2c5ba8d330ada1b645258a8d146237b240fcb69103e2e04458890d12122d545ba83c5142f1efc6fc49778142027c39d8d489163207c5c08b450b262da42e4809f013a192450b8b751c3222c42f98b610d1625dc5468a4b0dba06c45aa89171b620f1444384550e960da45a44e198b92386250bc81f142e2e0270ccdbd150e2a8c516868b1c31285e48980a1013e22c43b18d48916321e4436861e903f2d142c98b690b92192434788f3103e17cc5ac88b1151a2a2c7118a4f14a22aac50b4e23813e027472786dd16ea06c45aa892d078a11546948343169236ce3a78886942f23cc34788b1151a2a2c32488c711961f3c1e88a1714922a7451c862b09be36cc5ba8e031c522dc26d9ce450e76221c1ab87651691285e04f809d1c9e1b745ba81b116aa24b471148b191e6028404f809d0c92292c5538e4f0dba231c4658b7503621f3c1e88b55125a22c240fcb6911e61a3c43c8b450b922d8430f84b312ee2a345258aa7103d25de050809b14622a2c2d8848309ae1cec44383570ed62d2240fc8f300b21a3c46382c315fe024436e86d9034e042403d897712ea2a5c54a8a171442207c5448a87153a2a8c51c8a2d0c5616c4285845d0ae2380c275481f91e61b740d88b550db201641e888c7013e02747408b4d078a0d3c2288887125a207c5ba45c38b9201f4581864901a236cc5c0868f08462d142e18b6101ee21a42d98b79145a28d45518a51148e2aac74044238d1e172457f80910c9203ec2fb860b0c1a2d845ac8b7911e616cc5178a2d146a2a745518a511472291c5438aab0c5a393c36e86d900b2231c5ba815702f604243e782c31c8a01ec39d897b110e29cc21189a703653a0604f809d11e6016436e83d103622d541e28359089539fe479809f013a24b45ba87491c9e292c5278a8d14a22a2c555888711960d0c1e8844a916322c442b4e7d99be1b7273cc7bf10ad36ce3248e7916a2170c6d94e078362243436e84298852221a4a3c357128e2d22685c73b0e861d245b68d0b16e936ce4378b610d1603442e48aff013e0274048807d16062adc5a680f70c16183408c85b316b22de45178a2d146a2a745518a5113c228e452389db1c9e2dd44898e0716e2369473e8385065a0e841a48db29cfb027c04e83d107a639ee2298b549cf301f45818e7910de21b407c80b11ae139e606885c900fa2c0c1e883fb08162d545a685c316c203dc345860d0b662de451a834914a2276c1964e7794a2293a6fdc017029a37ea73ac4d516b139ce3358e2a9ce3246c7324e6f813a026c1b9860d1ca939b60d88e091cd7394c36e4e1b8f321c3a707c34906aa386c5a68b4501d6032c7074e6991ba1e3a729c997148d38367068b7d1cca218c7344e0d9ca63834040807d0cd619d43644e699ca63834040807d0d9a19843674e6790ce399642e8b789cc71f5c4634e619c5e1ca2729ce531c69397e4148e5d9542396e5518a769cb320543c74e5390da394c72bc85d16f93956065812c9ca73834040807d0cd619d43654e518fa21c8a727c9090ada17a436c4e4d87421e6445a4e4b818a0c7a078c09d01360d0c1a48355169a2d1407885f702553926065837c9c8f0f7c6dd4e458142027c42c88ab10a9390e3a988149c8321c45b64e3f83621b7271ecb491c7708143924e398bbe38de2b686d89c1b38347158e3590ce2de2719c8f907be36742134e31954e275e54689d69c5f2a9c716ca8d14b138ae42f8b5c9c531ed43c74e27813a026c0788363025538963e9878f16e1388e1e284509c43027c04e8343069234245aa4d15813e027468a4e1f946a29444ed4e1d824204640594e1b813a026c1a1835502562d1270cce0910de2d326d8c09f013a0d0c1a78db0916322c42284e0d96ba3864706442988522a2a70ccb5d010201f443186cd0d9e199470bc86116f938561028e1385da08fa708c86316f1383e04e809b00fa2c0c07a80f906ba04b2706c85f16f1382e4cb8a869c1303742d9496181ba258451685b29c0f028404f87f30f5e215a702c2ed1055380e3e988c6917323ec45c4e01874222ea6f9cd5116d9251e04f809b06860d3c4a347598e761d646f98b6c9bfb01a40328dfc9bff199445b4dfd8b2a1a026efcddf169937ee28286469bf3244c45a4df7922622ca6fac86716c127ee556842d12bf257c4fd4ded9bda16ca6f9c48d1be31f843914def8d2a231a6f6c0dd1ba137ae2b688289bd3243c2b688308433027c04d8219049d379e3f087249bcb0d5c4434de38f9e1c926f0c86f1701377e4398b6c9bbb03746edc3d30659376649588bc9baf1e6445d4dd5840a1c9a6e9c86516d9274e4e98aa3131d37464348b4c997f22b41cb4949952e25224e4ccbf00f525564e484e912aa286a6e7c0dd065d37364358b809b9712342b687251b9336a425d4caf954632ba6e3c7850f0214442744dc58fc2040a6e1c1a907ba))) (q (q (ReplayFast.packedGroup 6 0x3afe3918ebd8fae3a2275dc76709ba136c23884b09b4f028404d8aa715422a345518a31148e16c46de84831b4d3ae63048a589d6f2a345154eb596ea2e0469986951c713a865b08ea11c69264e54689929d573aac5544eb3951a2832758cb690cc22d72757c7e11c753ab629d8b4893bb27f44ee4eab99ae1c8a754c66b1cad3a9e0fa87149d4b07d4127494f929e12ea750ce571ce739cc2114e8d8fa22dc2742c599024939fe4368b809cf7123473cc5b10e4639c666b8a329ccf028404d8b030102136c26e846f0961391668988c69c6f38f44fb4e25891a37d26dec5d31c6d342e3e78e24993b38bc46346f3824a2d12211c6f316fa399c2114a2d8bde221a211ce0d0142108c04e806500d21bcc341870116fa28b4545ce71170128b65b28b611c1a0284211809d00ca01a437986830e022df4342869f10ba2de449a8e6f16aa2d145168b5914b31d9c6954a2d8bb63a12458c73b0e9234ac5ac46f388462d9470680a1013a1bcc4588b79193a239c52c8b751c8a3a343a887630eca244c496873b16d22db45ac8b4917022d542f4868f06a6221c5458a87151a2a8c5538a2d1196391c6da8b6094b322c45bc85c31a162d646de8b8111622de42118b6500ca01a43248b690d0234ac39d875514b22db26decc9d11ce22c45bc842316ca3834050809d013601940348dbd122e2da43408b5508fa34ac26a873b0ed6120c5a4835310da2d8434585d50b62388670588869a1722c45bc8c9d11ce108c5b28e0d0142027403280691c4236f448b8b690d022d542f4886d1a1538864588b79103232744578b650c9238842e18b689c432e045bc86d10bd21a3c73f8940993b22c45bc86f308462d9470680a1013a019403486490e022da43408e7916ea24247108d2b16b21d242b68e7b193a2d245c0868f1d423a8e0fa870e9d431e643da8b710fa6397c7014d2b8142026c6954e798142027c73c4e218e7638845b687550eae2d645a48e7b814202743808b690bd2242404f8c9d17021a3c7278a4b149e2a345288a8b1556221c465834306a60f4473d4e21814202743808b69121232745c08a598fae296264ec0a1013a1c045b4809b10da21bc5b08b4d0d1617547108887150e32745518b59145a11f426a84830b61296648480a101361a3c4638aa715422a345518a59148e393c5ac847d09aa120c3914e9d95523a6e4178e3d94fe29f2458c6f311622dc470c8b7508462d9470680a1013a026c032806910c62194434886717022db45a68b610fa61a7c74e870116d21a046998e03154e2a345068a591d3638f426e8b591d3f1cfc6a84e3d8e761da471e4e9b88d211f474d8b589d3b218c5c08b6510ce2d8434f886516da1bcc4588b711c322dd4032806911ce22ac44489271c061c345b48681154e11a423e8a8d16b2283474dc73f0ba63a662468e978ada12ea458c07f00ce020403487b50f221e3c281801908c609f438683bb111222d2379c07f01021bcc4588b7910c625fe432881491631bcc03f808111621ed4409886b102122c63798b750f9e2d944bf8b6d11622e0471588f10c9219d45b4868f118e2a845518a471c9e2d6474ac755156922c64bf88b09a17342c04e80a11b7a2da45b0868b193a383c443497f8de6108c70680a1013a01fc032808100d21c6440a897f0d0236f648a870092ff0204379807f0e3220545ba842316ca192433a8b6912fe36f45ac886d16c21a2c2468e939c9e3a4672985b09b7b11f438a85a1062e33224bfc5d51b791bce3e7842316ca3834050809d00ca01a432487bf0de61ddc3f987f117022db470c8b791d1a2da4340897f0bd22d64747c76315693a3649587009c331efc050809f124a37b63b0885a92ff1a3c57f809f0136024447988c7154e2a945508a8d153a2a8c52c8a8b1472291c36c86dd1bda221c1a187250e4618ac31681f90a6e1174285817b09d6286c4f7897f00f6080c5a4876504ad37b639d87430e1a34e623e8b588de71efc3e7842316ca028404f809d0136019403486490de61d443fc870d10b62e044738925125a24ac5bc8b5516d21a04347847d0b32231c5ac8aa7154217a45468aa31516291c36e81b1168a04b41a188870e9e0dbc5a446f388463834050809d00fe020440b89130e022da43df80a1013e244c42d876116f21d8c5ac85e90eca2d2439d8df9078a2d544868353110e2a3c53f8a5b1bda36f2211ce0d08461b443798e191a72170c5bc4e8b83ea1d5c3894e8787b2232270cce1916f201a403284230c0a1a143098b450de617245b28d0916aa3a1c744c86317013a1e34f8e859c523742741c7d7091a3a064ac88c69c5303741a38e0907be388e70f832c9a13027c04e836d1a1138662e184229bfb1d8c42d497792ee1cf45ba4df3865a3374195497992f201ea6f6c7cf0ff237ca6d8c48d0b6934563a8870c8eb30d541a78b551a2a2d322e1c85d10be2df433a8b5c884717245b2809d013601940348b690d021a0c6fe85c30eb2048c2fb860b0c1a0d0c5b08b5916f21a2c2118b811a163274443890d1a930dac5aa4c9d950e2a8c51685b1091a22c64358b6c884718345bc85f716c21a2c3058b5901f61724324842311e622c45ba87490852393a458c8f30c9217243458c9d00b2061c46382c30f9e2bfc0488e450e76221c5448a87153a2a8c51c8a2d0c5618b42d8853d0152) (ReplayFast.packedGroup 6 0x2a5c4c349b3952a26ca22fca9d08bd075e54e81d681572a7405549cb953a28e24d5ca9d13c125ee551897a92e72a8c4b942c593fa0b124d4c9fd13c926664fe89988a8f29442a3498394a228f24c0ca511469151e50f854688bf27fc22f42c5939a0b124bec9cb0589075e4d581d692f726a40eb40ab930602aa4b9c981015501ee4be807a92df25ec03d406392e6018a4b6c96d00c5254e4b78062800f254c003494d929a001a787c52f00e13c2e4768f0e99eb00b467a4cdd8066337266ac03519a9326664c8c4e958302745604ed3807e3b4a691c92d1a4531ee43c8c7a9d97240c7654e0f81e2383a6adc8f51b8912663e88d5a85e30dec78a42ef86f63c2a0f1c09705e106de04b82ee836702540d941b5812a06da05cc0950369008601080b88047008c0f1420d806a0832107c035041d125e01b849888d700dc24b4025804a11aa2b7c0990add011e00f8046808b007c0224573813215ca2b8c0990ae1012600f80489ebb0db46804f59813e3d62778c3691de13b160508ec49a8300b46a0458981421622258c03f096112a601f84a8895b00fc25644af807e12ba255c03f0955014601c80508b1702842c545838142160a2c3c0a10b0d16160508584819f00a40674309813e0c22183c09f060d0c3604f830c861f027c18741c9813a0722026c0390099013e01c804e99e30a2467841cb813a072a079c03b01e503d601d80f481ef00ec07b4227807a089a110c03d044103e601d80f8890300b4240430b813e0c2a0e6c09d0399089601e8224845300f41144223807a088a77ac09d1de928c628f8a309eb717747044f5985360c2a7abc7b70e1d3d5627f863c9ea7071c3814f518dfe1be40e3861c9e9f156c2a688588a9f214c2a7885a9e9b13fc402878e94ff13fc2ae4a6594fe29927a5c1450c813d265438d071c053d1e3c586449e8b21c460c4a61953a29827a1c163089d3d062f68b8c9e7f1edc3c7851f0e193cf60cc8398958322d456088b69e771ec43d980709e7332b445a4f3784e60e5a4bac97500f53cd6279878e9e670a8413f4f318fe61ec4797c4f90f1d3cb642e8c269e57130c262845908d53ca616182c106553c9e34d88ca9e4b076c1cb497180c6290c4b84f238d3e16c2790c7990e293c7e3268c1a9e3b23ac2b68e5f1bdd3c6e16e825894fb29f453f8a4c951b1f5c4328c1e941b2a3450684c29e33071422849499292001a78bc2b7056a0caa501ca9714053c563b9861511393c4e0ee83969e2309fc1cb4f0f9bde3c3672e882a9e17012c30a812a9e1303745c64f079a0a3822782c29d072d3c0e4388c1e9e0308243924eff88f61c4277ec7e1118d3bee13d83969df311c43864ef790ce306277ac18d02c6072a72dc82914ab396c52a4ef3926e160442c4ef183ea3402777c47b0e193bb61cf839702ce3302775c07b12ea258a774c799106126f63e189bc9dcf0fa41c34ee5994a2324771c3d9177d3b8633588b71c47190431e82ad02ce338c038441981ba388c76d44178832022420b4edf8d52232a76ece5f19493b6e06e85db0b693b6675588c89daf2a9c4644ed585da0f642154ed38952152c2ac88549da30b4c13f4ecf8cfe19f40384ecd8cf219ec0384ecb8ada1f4439f879b10513b2618e831902e2033a676cced1d8f00b43894ec58a52160a761c3451d770f4c1954eb5840a336a748c1e90e1d322e01e8c8a9b4f00a401685a08e2f1d8438b4d098bea167a550cb39011d293e431886d186925d654a89749463118c2824a2b805205c46be498d805200b42d140e580f603944bd8a7313191bce73885b081fb03f45278ea108461bcc3358b5d0cca2da42e5886516da169c050809b160602043248ebb16b212344318b811d6a1a5474840fd90c603f244accd9065503f63248ea110ca1bcc211866516d219ac5ae8a4f1d862dd42e5807f157602040348b811a66205434a8d09115622547628aa71542369c5468aa308d2326c2408a2b1462291c2c886150b661b7407e8b449d8b21945b68a4f16ea1f5c21186f30cca2da46f78ea09a1321945b68a4f16ea2e043eb84230de619945b48ea10d2a020403f88151a6619243358b5d1d86231c55287b51a122a7445a879116aa27841d083bb04b62d441ec83849d872dd42e58b6d16e21f444318b811a661a544638aa11546291c75a86dd16b218545a281b116aa29664948d08949f3864379c42316fa3b0c3308b690de623b474446f394b22dd42118ec30cc22da4750886516da192437985c90c1a18245a28b590ec212344318b810d2a3b144998b5503621b745278a511556109c6e84ec58142027c763885a8de73a2452c8b750c92108c75088651d8619845b4876116da169c7628b59091a174c050809f013a026c34a8ec710b6215449987cf16aa37bc5538aa10e1a2a3455185991462291c2db86dd01a206c43794ec78d2a1eb45b887e112b237ba762c76d1ccd29664328b6d1d7a296275fc2ed106129663248ea110ca2db45be8ec3084619845b48ebf14b139d65b6873b0e7e399c5ac4a5b8142026c241848d1ce929664818a591cde2d645a285d30ada123439f8a5b0e453afe4328b6d1d8618245ac873f1d421234211866116d215b43068b450b922df4481864914b61cfc2468ebe94b7295452d8aa314fe291c5048a33098616d407f86e09d872df4760c86116b9)) (q (ReplayFast.packedGroup 6 0xe1c83dc9ab13e53fa602184c31fd213127d0c03700623e8458b507990ea2fca83bc7b5117541d67fa8c9ea0e721d45af50718f6a1c52837c38504b61e427d5c7df1f5541b61f683eb193d41ae0c986cca0d30f6483150678ec61c3a832c51d0b05418e1d38f1f836210b257ec6571e3d13ae23e85a0800f13ac50d806315fa001a830c183015204e282fc73b0e2541760c3817f0221416e00889eea0b3004451e505793560e1a82ac86716bd3f6e43a8b1e8cb7196c7ed50538606216a828c7e118b1413e4d28c9f036641362b086dea09721a45a550498bea18345c74fa390d23e8a823c4f90b0541164398b6aa08721cc595504188fa1c4281fc94b16ad40f605485b2a07711dc2cd503990ce2c7a81bc6a712b236127cbc66b116622dc7cb8e22a06b22dc45a87cb198d40ce34a85b2a0631f84625502f8ec6214a816cc4d0fa6312a815c20520533674464502783ba09f2812c8671871408e60183d317a9408604980970481407e4388c58a03b21d461a501b8fae2fe27f6cfed0ec21f5c5fe501990ca2b9a80bc869161940561388790a027064c228403d8026003c01e4f9b840a3e6a808c7ad0ee9403e3d69008a01b1ee438a500b80861312804c7510e1d401e62d900190e230da7cdc87118b53e5e1e48d4719c614b432290010b4529064338c368cbf018c520865e9c4722dc71188b29dc33e5c33786711f35263633588b711660ab44c68ee10f6a1f24038816702e219142d190058aa628c2801cff9070d40060578f5e9fff08147194ffd8eaa1c4a7fdc7d319493fe64d48aac9fef31243eb8c4c9feb196432a8cbc9fe73f3c60f4ff18fae32927f7c6551fb53fb63a98bf89fd715b42f586d89fd3116424b4fe78ada1f4c4144fe596d62cac4e441fb83f625d27f1c87118793f8643a8bc69fbf080c0ff8ca09fbb21d45e84fdb8ace1b627eccd870b053f5e176842a841f090411f81d1041d2b4e1768ad29aa71ed46a98ecf11653f5662f856d181d354e3e588b505520a7c38a87910f2a11dc2aa8d529fa721a45e94fd192b62a1a7e7c87317853f3673b86d89f97278c51d8fc99b4a0e127e3c1750d013f167e28c1d0b9a302a7e2c5cb0ba630127e1cd05118d3f064af8aac9f7f1d4c3b38c0c9f7b0de444e4fbb87d20cb27dccaa5118d3ede7048bce9f6b1d843874fb390e62f427d8c47708cd3ebe4398c3c9f5b21cc62c4fab85c620ba7d4c3ed07d627227d3c86518b93e964328bf89f4721945e54cb7826a32da7d0c56d09853e7e04c80950dbd3e767cb867f0cfa3e6e6568d4711692d965b28013001e00444f04f9985da2b2a7cbc8b3116e0f246564f9592a6269a7c9c865185d353654782051a993e3e7c78f9118761a7c6164f918d1e1a546154f8f98a630e43458c469f1b313c3268c429f1715342ab84da9f130f4c1d3842a9f0f09ec7764f858ad615944e44f8387a60e1a7c0c85d14793dfe06683c306353df606e85b69ef73dec5d0835717093dee1a7834d17053de61ab804304813dde0c981ca9eeb26f4038847f0e293dce79d878e9ee302342a9879715be09f27b7c5570aa6119a7b6cb99172a3b2c5c54f6b833a03da7b4c54d0b113d9e2ab84b09e2b3b8c78a4f6587b20fa45df4ee3919635547714f639aaa2f3c7018bcc9ec31f443bf4f5f8332053a7acc08100fa1b3278acbd7084e2ef2763c02b1d8d35561f488ca9a5f156c40a8b4181121b3259ec02b00520c7259cc08701061b3259ac83910821e3a598ce1f065d2ca65948b2d965a17a42f78b92965b302c2f68b8a9653313c5cd85eb18252c2e23c84d496072c2c581405181360142592cb2517420d1c5c14b2586a20d145c24b21802a0b3c13e8067001d2c765c880dd178d2c2e5858c2d0bba2e4a58ccb150d06166a58ac5a102e6166a580ce0d0cd22c02588c309054e2c3e14d8790961717542f68b8e960f290c2ea8a969607313c61a85d717352c0631a866d15be01c257bc3d3068a10aa575c4770a02119a56fc78f05421e5a569c1b106a210ca565c3d3068a08141958d8d08552aee64d847f0a061e3a55cc345040a08fc02385d71c112ace53e8830956324bc6aa4aa38e7a34ba54ec8ed1bdd006e577801a952f2b6c5514a9595ae2a72542cacf152d29ce5638a9494a32bdc5424a4395c629ca51ecaf314a128e657d8a42946b2bac51e4a1f95a628e24ffcabf146927f65738a1e93df2b0c4ff49e5959627f24f0cadf13dd039e1fa80e6939b2aec4f2403995722782013c027007100be559802e803b00744e6408f858e3d62028c02700a10136013804c809f009c02740478126011a022c093008901260498048808f00c4023404580620112024c0310091004e009808e80230044047400f801e023a00dcb3500352a8e590801a953b2c7400d4a97962a006a54acb0f00352a1659e801a94e72ca400d4a519672006a521cb41003528f6598801a94732c6400d4a35960e006a50fcb2d003527fe585801a93fb2c4400d49ef964a006a4f2cb0300352786580801a810b021400d40838106006a01fc03f003500f601e801a807300e400d402f805e006a4e6cab10035021e043801a807700ec00d406393de018a003c9ef000d01ee521807a92df29cc4b7495394e6254a4a6ca85129926c654289b093132a144c44967950a259a4e1ca97138526be54b89ae930f) (ReplayFast.packedGroup 6 0x45da014c02d005200340058009110e172442f915a958f00340058009005a00ac563871495871c5c014802b157f0d6c18e42bf857e0ad42154717801a002c004919d147a2afc577871715864604563c7bf22ed1c5e0068009001646ac4fe8afb158e467451e87170b922cf4763915f110e2a1c8d6ccb3199546ae55f8aef005a00ac3a88712a2bf00340058009233a28f455f8aef22de2b3c016802b12022944571c7bf0e292afe38b85c9167a00340058009233a28f48b78acf12163b1c4438abf15c62b1c57d8a8719660cb4014802b063a0c7c1d08a9312be10ac1768ac306de27fc06e8a970be2457a55fc00d001600248ce8a3d22de2b3c4858afb0e2e172459e802900563b1c18e831f110e0e84549895f085610b417681b115860dbc55f4afb801a002c004919d147a45bc5678ac707a6279457d9176a33b1c5c014802b2033224c18e4da7954e03744eb833095f700a40158ad787760c7a38bd16f159e2b1c014800d00160024015871707a6279418f83bb14a2369c4308ad68e2f2cf438b800d0012002c80c8af322de2b3c8ce801b11f22bea8ced01923562bca868c5d11c11406659e871722de2b3c48690d0967b0d0c59e4717a2de2b3c014800d00160024015901913ae27d48ce8af3063a0c7c1b883a113de10ac176871715dd46ae016802b0ec21c4a38bc00d0012002c015802d1b4e2b5c4308a510f7e1c5a80cc00d0016002480c8a3d233b0034005800910be467280ccac720320caa868cae3001a002c004885d10be434280cc029001a002c004802b063a0dc480c51a985da469e2b6882ea32703448c951a5881a0e5a8d1c291085546862fb85a0a33f09e41cf496792ce01128cecda71529466e1678790a3330b6420e4cc584f233128cbcd650859465635384890b61464e0d18124a3231f4c464518f9196362c3554afb90c62bea8c6c10f13a60cba8c5c9330eda22723f3c7e712e946261f8832d0312232a8c3c3f1230b036419651838eca1c4a8c0c02d00561d94388517f8d1e232c31683d1025e0e628b9c95313cd2af64968abca2df0024005800d22de45cc528501993de081480c516f801a002c004916f1f0110d618e8435063d45f622d84e8a2f72774197517981c616ca8bbc85d14a13b1e39d8ec6a2eb1b1c31e516f805200ac8b750d1a1a229428b9c029005645c61e2831ea2df0db418e516d875e0e5a8b5c343049d45a61f68f26a2cf1a2c6de5165886205742155163922e22d2740c6a71d014586345913ca2bf217c56b515d87de3ca4464515b8b422a528acc2790f21455e33585a2a2ab21bc57d515385da2bda8a8c48d1ca1453e2e88e28a29b04b4094818f0399452e6da8e531c7145263d7878ea28f337c6de514583461b728a1c5530c89294e529842ca283064c0e6513f91f61a5478a4f0f86360c6445a88b7018e0aac787513d921e36f289dc5f10b3d44e63dc87b700e144de1b9913581960c6a899c5b5226339c4393512f9b52130a212c20501ba12343a380431db628cc51b8d631332277411f8111084a0cc2896c76d09b944ae2498495194144a61e583cd00e133de45a88b307960f3467b471d916a22cc38781750e39449e1e88398a24b051432251238b02136a890c4610961447e2c08702a23b05a41ce511b87320a7c1cf5119874e3e6288bc2bb03aa099288ac399073a0b44799511385da1d2c4175111875206ac219510f83260722886c1f50f721edc18c831d02e201c2885cb690022003c5215103806e440a884c86716ed440e65e9102a20f2954415510586d63402079c19501e5440e2a1818b193d440619682bf065d121624285b49acf167c2d081751acd33ce7bf8cf2a1ff1c1c3848530a1fb11e485550fb8022004c01d50f98e8e3eb2568c57915a143de2f785db186943d623f8d14a1e7026404984c516ad43c62bf8702a1df0c0c22850ed8606215a875c6750cc23112874c5cf0b653a063ee84891d01439e0888999146d407e80f8c34a1cb21cc3ba50e3838e1bf2522c6610b3d1aae52286aaa1c319ec45b50df9c5a354286ece3d1051436e04c8097105d436604e80a11d421bfa86bc3eb21ab1f7c4644d598f923562869c16b0e0543363da802b005a1c52706ce0d21994346014802d15ae19d42d24e0d813a02847068702a19f19d42cf50cd813a02843804adb95b62d846908c2a9a6f180c69b50cb8ade018c51243c999fa0f2455850c98742113a863c543098517e62fc8d36a18b180c861c661129541a61a890689fd317ac7f450c185d220c285fc2b9058208fa85ec23f047a0a440f14e9d9d3a232285dc351036210c285cc3e9154542de0ff8724a16b261c0104f1f87b23c7a859c48d0975259e4b3896c94a7257c52950b1a12e12ea857c4850b6142b623e90ab8be6166a854c5f70b3d429e15b823ea14b19ac2cf50a38cd6252a850c47d0e29420684080b8a13f147c322509d9536275284dc70f0e2a1d9c240509990e22c7a755c7eb09163aac6c24f8581323e1284bc997141142561ec88caa10f421c31e50938f5a1c32848c7510f7e1c3a845c64f21153e5636e86d902fa06cc2b58f94a11f15b46de815f0dbd42361f48ccc8ad315a43ce88289baf0e846eb508b826218b2844c0430981421e0cc8644a10b21d45a55083836642064b789a68a2b1b7c28a86dca0ff21d42ea8b5ea0fb)))) (q (q (q (ReplayFast.packedGroup 6 0x3a842ea85cf1d61487e2ec8e7aa42b1a24345921aa3df335c5548a9ca1b306c473e4ddf8e7e37aa6a4c14d0c8934e639f91ee928f2d8435b90d88d9f3c4c11045c38d9e2db42e185cf0bb22d745ac87551a55170e3678ddf0d9e2db469c875116ea1d5c5a4873b128e03447078b59242a2bfc04e809b01222adc06e80e301c20d345a2888702562a1c6838cb3132e35242e190af2186487c6504d49869a07f44e28d48a43f0fbc3ef88cea187265c8ca4d399c1e2d6490a86cf16da251c0688d39243e2a1c683885d10be2df45ae90c30e1a1c3c23b81ef139a03142cf90a50845430e42f8b5d10ba2df490a87b50f7e2dc45ba8ea92186380a90fc85d110e2df43a4874f16ea2d243df8ea29a73027404d8d38928f251c7154dbf825a04ac05680f8928f3aa46df90c30b66383c5ac92150142027c4ab8981154e2a444a3874916ea231c3e788550f7e395a4a3c6cf16da485404e809b110e0d0c4a38e55168936fe6df885f16ba3aa42cd4dbf9c561c243678b6d0eae2d2439d92151d52430c2d989811522221c1a183571b7d3aa67548422a187028404e86890d2a1bec5b44e0f8d9e2db43aa8d2b1c5534e61a1812b128e2d12367c5a7243e170c69c8a870d9e399c5ac8e0f1c55399e4cb8db49c1f1c642d38e670ec611f45ba8a5b0fae32ba367c8bf0b4e028404e807d01021b3a69cc8bf0b4e028404e807d010234e4367c5cf0baa17645ae8b6916b2430c36784230df534e62e185a7243e485404f809d110e217c42e834316ba2df47078b55078a11544968b750fae39e42468d3914b5487e38c80a10136020439d8743242e2d622e1c69516d2027434480a10b861bea90ec06700d222ec32083bb18e5486e31e8b64a433032c2cf521789b6448426e521591ce23cc7068b68a4271edc23a878f0ab2119a908c3f5241e0594653520f86b20c6a906c30510a5482e1dd8396a41323c44635207977a2fb47578be4a40b05cc6a08017019d480e1e98af720f741ec1c2520184f61e528fcc31d063205c48fc51ff863247f61db83b900e147ee18e83190e1e1c4c0b8852d23f30ab4038462f8c9a1a3c31751f784f20e5c16c8790856f0adc86a51f587320e7c0ba829f00e147ce1b88373009947c64c18aaaa3df176c73d51ed8bea166a8f5c52f02ea01c28f4d1e50cf63b346be91e7877a22d28f2c8b711660efc6be51e3995a0f3445b51e18f3a13843bf51df8b461c2c18f51dd84c21e128edc5810c061be28eccb4d0022003c0098a72a3af198489d51d5a3a6300447a8c70a3a723a44808c02a3a330045f58ebb17a5473e2c089370e05450e8a1864093ff2d140088013001e27fa2b5c56b0caa46ba32cc1af0cb21b728e6cccb185d472e2678d4099ef0bac4e44009801233da679c00919e544a60049128a1f7002487d4d598012356289cc00922713ce60048f389f3b00247ce510d8012443238ec0090e39359e0048d669c4700247115035801240d2770c0091dc133960048ce4807b002401e4f9780123e5a7bac0091ee9354e0048d529f0f00247c340858012021259cc00916713dce0048f729603002458040838012020a01dc0090075021e0048086807f002401f4ac180122b02767c0091d9d26f600489bc9d9b00247664eed80123bb279dc0091e753b260048ec89b4300246d04d7d801235f26abc0091aad34860048d20956300245584d478012351a691c0091a45331e0048cc699d300246744cef801233ba038c00900e133060048cc0995b00246564cc38012330a8e4c17502d20e6a8e3c69f118d47163058124a387147c28151c1854a0c2a8dfc2dd04a53f260b3814e9e6726ac4e58fc89e1f19d468d44a1801227341e28f0f125228f479983190636217c2508a94a36b0a7413e4f3380123c3c4978a43122e28e44948a3d11ce368c00d83c5010a0d0c1b4836b06b210fc4f789ff14e61d2c2f68887150e341c8da89e5237e0e5c45d87b51e6546fe0048d7111ce020c4e691bf02d205441cb8cc7053a0c7a8dac3e912ba2a8c8da8a96a37f00240418173019e19ac4f081510d1e35c46aa89e49e1f00246d183c5010a46fc787836906120a9c45a4f0fa37e0f146bf8009139a0c6418d82a302e63b3c78780cea37f00241e289cd237e00241e289cd00d6470422a836d147a35fc76791b8a3830f140b788b6a37f356445a51bd82d611428ddc16902a1368e4968da29d4b0da475251b990be2a528dbc173063546d643889fca36710fc6b843c980120f228d8c3df10e629ca8d7c6950db146ae48a88b2a33b072437f43c9925e0f228cdc86f14e5460606e810ca2df1dbc44e515f900e45628adc19501e9455634f8e02a19b20dc37f4f21891a3b1e34585b08ca7327c3298cbc9b0b1a9c6c24afb95f6088a59ec27d0f212bee16b919a95e7113c225884b12712bbe34f85b295cf15e44284ac7821215ca38bc1a9139100b634f88ca80571a2c2d940298c7a00362ad878e801705fc0c088ca801300340058009158e28f4014802b14a21c5c4749154805700340058009158e28f4014802d00562b9c5718aee95cf1c5c47891548e37044c26181a30e352b3e73885b4805300a45798ac790d21c5a561c35f063900a60148ae710e61c5a014c02d00563c84006800b00122b0c4f78ec7167a00a45478e3d22de2b3c563801b05da20ac3e88a35219a) (ReplayFast.packedGroup 6 0x215a71ac7990f7e496a6e6ce350e76373492ccd8904322da448485e924b22d5444383430b4e3a8442f8b5d0b3617dc5a28357169207d438a83190f320f1492dc5f516f9496644380f181e238aa6e6c21910f220642d38ea11b9a1e6492c886d128222cc72b52599b9a1e6455392591cad1a6634c87dd2411496610c8b691212169c7508065078a41da032c5a71d4234b45c0821916d201fc03e8065010201a45b88e030d1e1a245b286410c7a22ec28283b51ceb005c0a74dcd94f608645b489090ada169c750873b0bea20a44188b7d0f9e39d492b8b710fa21f4c6e68b6ca4af01fc03387b50f2241dc38a81db076a09f273acb5505da2d243ab8e7516d917d62fa8ec09fcf1d347f3525584322da4431886910ce2e045a688b916c1494e1a28dd0a4a30e9c8a9523188ee168a2fac85d16f217d46e0c769013e026c6e04ebd819639fe1b7831c9ceb1f5c73f4dc183ea37026e9c1f51369283642e92308beb39945a485f5141a374a52dc21916d21a546fa4a0d8e8a1d1c5bc8eb916b117d67328b4914b6374c2fa8b6104322da475c8b591cde2d142f58043091a39d45ba856d141a3af273ac7191ce947b68bd8a5e9ceb1d84050809f00fe0204431888b24a1296e10c8b691d722d645a48e6f168a17ac73a886516da296c5ba876110c6219c44e8b8116c2239c49988690d2a12345aa8b4d084e34147be4a5b84322da475c8b591cde2d142f5804301fa15b475e8eb32016130c2348a5b23da2d8275ec21916d215b44818a7b1d7a20a273ac89110c639bc73a8b7517023ae45ac821916d221944338b6d16c21f5c78e4e758142027c03f808110c639d45aa893310ca494642d88590f5a205a73acb8104322da41a18b491d722d645a2804303620d7c5a68d091cea263a684c21916d23ae45ac85eb01fa044c08880b501ba34245b0517392663ef21d5d1730755493e10c8b690c92195c5ae924d8196168a925c27b0f213ac610c8b690b921784758921916b949260588640a42b0d4c44344b1922e35fa232c48304322da403f807d01022d8425885b108ca4852923c9cb0c55491606c8110a4870f145be5241939a1902317c78f0f2218bc91e88cb1aaa0f446538b50a473053c320462f825e08645b4807f00fa020426f862f24722d9291fc36b226936561978d95047944b6896912109b548f610c8b6900fe01f404086890d1e2d9491c8640a477146c28b86e0a09b1a64826496592ca011a91cc501139940ce2e59032a46b2a9c4ab85b2a46321945bc50df911e166a73acd07117237d2706c63d10ce3d624e6c07d00ca273400a827b029d273603f8067139a053413e4dad91f61a3c21344ab88ca12aa458c7af1165108e1ef88fb146e255c4af8a4b154e36b210cc8b116ba08645ac86030846252a545d0df154d0866706821916fa39d4545522d8c0e395273ac09d084602844588b5d246a2de430286fb0d1238344988b75246248b491c8b61118e2a9c4328b6d1cea437a91cd2351c6948de7378b44a46348c47068931246d48ce34f8db4a46348c421092331702383448d923796f248d610c8e56a4672dd47068219117e1f5c6e9893aa46308645be8e0d16aa24d4732522f902a1e42706c8b116ba08647068b7ca45b22c45ae821916fa239c706ce0d0c0a3992211c8b116ba1984211522b8e962d22914c349066133de1728cf6a43b21a420e4e17911a0c6a65fc0db0d5216ca4bbc1ef063d251e3a6836180860d441b048b18432385a2fdc1e1047917e6067831e8a7314e42a288288433028404e88b10bf6239c493892b122a2de410c86890df617e49148b608bf317ec4938b7911ce24544958219170201fc03e80810d3e17e45b247598a0218f22fdce0d0bf62de44a38759168a181c71549478bf62de44a38b81197e028404e88b10dfe1a2470685c90f7e1ed45ba8b7111e2380c5538d892455251e4358cbf128e22c42fd8b790142027437f86891c1a2db44bb87bf0f6a2dd45b887d1243e2d643018e2a8bf7218c70685fb0c262d143078cbf0142027445886ff0d122e045ac8b611c321ed45ba8b710fa634e46e94cbf916222ca2fcc09d1162028410c86890df617244978b5517022dd442f8b5d0c0e19042f88b45025e48b45448a871356341c65985f90f6a41dc1d08cbf0f9e23143c8825b07260e245a84cbf968a0d545b08b8100fe02047438b5107261e4440a8873169a31ce1ef8ccc8bf318f4320807f00ce02040348b71146214143e985a30032232490e8c7304fe0f4465f4219925e2d545c088b116ea08641e883df07b22d345a885f91c06360c5b845f9916217e46c1c3bb20ed22c633284228bf32aa471e8b8116ea01fc03e806700ca2dc43e983bb241635c413f801503de054418c866506b622ec5a487990e96381210ccb81125e2d545ba809f013601fc033808111622d144658aa71c5a36242fc834306920d4c5a68b4903ea096410c8319049e1cec5b68815115a0eec0fc90271bce1e445b845f98bf22d842e185c90c22221c3a48b588bf3360c5ac85f91c55360e2fe8749110e17945ae80cb219d22c64978b5506aa360c5b0922911962a9c6c4885f16ba22c42fc8a2d16b1360e4978b550b8617746c1922d86aa48ae42f888716ba1d243018b58a45317c47155227852a10aa912c915116d488e3358422a44305341ce4eb18846)) (q (ReplayFast.packedGroup 6 0x21a45bc80f100ca2d6423e821916d22434437887517022d8442e8b7d119a38d46f18b751b9a2dc2466c87316da01945ac870d0ec623324a7c73b0e1923365ba842104322da44378875170237245b086950fae0eec4668b5089731e646f18e8d105503c643480919c562de203ec01503de3b22032c09116f2374403e8b7d1d8201945aa809116f237045a4834501e22a9c4c9821916d239bc5a281b100863422078c07d16fa02445bc80f11c6a36ec48c8b81013e02843b088550f9e08645b4806516aa241c54e88c91c8e2d82048ce5700fb03c471a8e1916f201f45c08e731bed01f610c8b6900ca2d540788e1916f2243471a8091096601fc03e8081129e12e45438d07141a22ec1dd8b51212a3a1c344868f0f9e2d9431e86411462118c4e68790941b2de410c8ea12446169c50c494f81e238645bc8e350e761d3c7518b48897308645b4806516aa24342f480f11c6a221c1a98eac81e3253c25c80f100ca08645069223116625044328b7509722e045b687d70e7e024410c806501e228344a79223116625045b4856d08d2296c6fa8c77891a12ec6578a0894b708645b485d31be928364a7821916d228342f485eb246e2de2506cb7516fa12e45c08a5b0fae28345b64a5b89722e045ba8b7d0bea019410c8b6916aa243c2b6885d16f2296c4638aab11463f3252dca5b1701253e048806909661204231821916d22d742ef84b9170203c40328b5516ea243c2b6807f00fa0204685894f16ca360c5b88c7716da384407e8e0c9c232dd46f68b7d097203c410c8b690ada0194048846916f2250424c8ea11165372610c88bb116a03f44a04d8380fe020404884b9170203c403484b30902326c40a8c77843221944388b7916c2286630b85c2929f1a3c3258d1d0db112e670880f110d62db45ba874904322da42f4806516aa243c2b6809108d221b45b0886f091a253c64644998e921262078cb751bc62dc463b8b7901e221b4048874904322da42f4856d08d22d844358b6d093312642468dc881e32dd463b8b790e92378c5b8879904322da42b6806516aa2e0425c87d316c203c450c4c7790c6378c5b8879904322da47128b7480cb08645b48c771b0601943cc8e351bc62dd45b88e258ada219c5b084b910ca1cfc5b6406598ee028404f80650ec224cc42d406598ee03f45ba806516e237b46998b7c9bdb1e6c2fa4065812231dc6c1806500d212cc240808100fe37b440a80fd04320204433879115763d649204ded90ca31da699c92911652ade66f91ae80cb01946c18c7701fa08645b487991c6a378c5ba8b710ada21945b6873f156d01960488d8318ee01fc0408065126624a45ba8b7d0bea1e6c6998b7080cb360c63b809100fe02046dd80651a6725fc64d406584322da463b8dbb16ea15b4048847716ba177c234886516da019439f8e25097501966c18b8116e208645b48d3316ea28247598d0714f601947658b7c9b77028404f8dec9b07218c63bcb791cae31dc5bc8e73096131de5bc809100ce01a45c08d830e1638d46f18b7516e21f343a487d3078a31dc50c4d8396f22e0410c8b6911e617a442e885f16fa2d741e29223117a24b45ba874915fe2a9c6c48d83110e2d241a18d028c5f18bc6dd4aff878a41dc032c21916d22dc40328dcd16c1286610c8b690bd21e6471a8b750ada242441485199432221a082ca310c7902460828b611c8202443868e3516ea14645bc874904322da4484856d1bc62dc43cc810516c21f44414925914f52ade5ba87d104322da403f807d01022e04699882914f229dc5308d070efe380c26f86890d1e486a28ccdf5020b04145b688650a3112e65ba821916d22e0469984b88a3308645b480910e1a38d45ba856d1bc62dc43cc810516da2de4484874910d62e0425cc7d31cbe3732082c09104322da438687991c6a378c5ba8b710ada1cfc3e891511c5a29ec41489091c2234ca048c73b09722d840828b790ec21da43a98b7516922db4744848d04322da42b685d315fe024455b88f70d2a1f5c6578a4714ee282484786df105e20a426184bb05c60bb41748519008608bc65e8729209e335c0bf8aa9119d041610c84b916c212cc43c810510d62e042e186170c3e3aa49264dcd8d2a380a6c1c88710be0d0c1a9835716ba2d545a283c52269041625c8b6110f21cec2598b6d1b062dd43ba8dcd020a33ec8a88b710e2a378e3cc87b524b5041610c8b69121215b45b0848d0ba6027c04d8a871412221c42f84c306862d7412781f9191e44cc0828b449b9b360c43c84b303ea1dd26c1c4b916c22db4246821916d2174c39d87651c6a2d246c18b4d069a37345c08de3110e23fc4868b7d16aa0f146fc4de3840a2a3c66b87269b071d9425c8b6116da1cec2598d831bc2373610c8b690ba623cc34a88871cce2a1a6c1cb4910f22d8410c834306a60d5c5aa8b4510de2e042e18617226a217492144b99b9a2dd43b0876516f22d2425c834d1b7512e66e68b751c6a1d845bc875116da08645b485e90eca2d242d38ea10e761c540f0925d10ea2d341028de310da2e044798887151e2a4466b8e771bce2dc438a81ef04322da403f80670e4a1c9c3e784b90f221e3c13e923d0db2493c6c18b7ca4bb38d438a81e104322da45bc85e9168a010c6f182051b75378e71a80a1013e08f44dc8d6319f62a3c44388e71bc6) (ReplayFast.packedGroup 6 0x3e72858c06522191c76032871c9acf01946b34e2380ca388a81ac06520692636032898c9dc301947704ce580ca33927cbc0651f2d3dd60328f749aa701946a94f8780ca3e1a7b9c0651ee500460328010801f0194007401380ca004a767c0651d9d26f603289bc9d9b01947664eed80ca3bb279dc0651e7528ae0328a2a9b4301946d04d7d80ca35f26abc0651aad34860328d20956301945584d4780ca351a691c0651a45331e0328cc699eb019467a4ce980ca33a2677c06519dd0136032804c809f0194027407180ca01c2660c065198132b60328cac99870194661508f873a0e5c0cb91baa1070194336866900e141a60b69134a0cb0d542ee88869b6317646d84f7981963de2831c2ab063d4166032801320b12a8603286c50d8e2a8282dc0651d9e1f32827c06503ea3a8c389852d23f1409e63583df17f93fbe5e4820518913f961ef832c9db31f5c39f8ed89fbf1bf438085270b093f367288cd906593e5603291fc9ef3019489a831d19e60aa47b8c175079d3d6615682ab06413d260328cad0f213cf60328071198e13d431e4835906a433279cc0650026416a78fc06522521efc7774ec19d8223f447f8c4c9d83313c4818c669d7323f44808bfc9d63217c5e84ead833e3cf2754c3df07d230047ae8bea8ac3122c2b084c29d4342c42da4e8d80ca19cc33b80709d13174c6da4e739c5e1c92737c3df119d39963ca878f05a609f272bc0650022003c00989e49c8f237c3c74e4187a60d246f94e3585a209f2715c0650cde19c48948f389c4f01948f188b29c4b47546364e1980ca1efc777871c9c23019423e894b0e1a1c4c58a852f055601c2707c7691139383652e89810ba61a546da4e07840a1d1c3934df586ee24cc8b74ded891a176c0798de39ce216da27ec01909fa09fa6f0c06509f201c4333813f0c81374600b80f496c306545b048458dfa211437d4dcd82d607226e4c19f1b83065c3204dbb828a0e726c1c2730f212d563b88b549a73337c02c4d2b838e1c02685c77110b5342617b8856995f066c0594249a25a0194124804c991715248324c7387d20cca5c0c0e901052df62418e7896f338f44154b7583523e125b8c25b0f012db62e5868b0db12da60cd841496c302c40a74b5d868e0f4c2fa4afd80ca003c87d465195fa30743288c3a96b301940088013001e29425aac04b04ad2d4616b803d80ca00f2212c5db08492d36210913e96930d1c63945518bda15425a2c8f71b99203e032816500e12036406808d101d2bfe7cf8f94884b0d142124a5b806e44aa52cc0351fbd12662ec849894331d0c90f4a0d8fa234e24e6c4ef2425233647d90688c5f23ec78f45f5920e418a2e1c095210517065728fe48aa30d5470344b9920a4942255c7c121e9119648591128847177c7f742438ab63dc210cc74f1ef103ce39f915081e30b3c81340a18aa212aa04fc1db2369027605880f281370194008800f002627f2048c0650022003c0098a84810302c48ad407f80ca322a01ec011007901a66138c71206630da033c4690e210196033806916f202045a4806506a62d52032c06916f2019c0408b49069a2d346f0806916f201945ac8081169201fc5b0806706ae2d142e1860b1c550206033834300ca2d6404f809b03ea1dac12c407f80d22de4033806516b20d341ab8b4d168a1804713406980ca2d643b3806916aa296423240699b822d24929806780ca2d6403380f116aa29645be87670be9019e5bc8e2b01e22d540338b790e76233410c8b6900ca2d643b18b751212221c54489cb150e341c0348e57244612c2034cb7900ca2d643aa8b6d04322da43b18b75121201fc0408b81102a1f5c034809104862d846e68a9d16e22df4911925680d301945ac87550ec62dd45c0808100fe205410c8b691212133c3828e0f16c23a8457f8b7d0c5e37b45b8406796f201945ac80671702283410c8b6908462d8434a88f3119a1c3425c8e351bc6221c5ba8f4916e1019e5bc842301e22d540328b590432028404f809d0136019c0348a5b09ba1c3471a8de30f9a12c41e29223122e186c1b5845488cb17d45be44239c56090e2d38ea100ca42b45ac40fd87d20caa078c5c116f2219c2e08b7910ca23344348b4d00ca2d6475c8b5d01fa03c45538d890486255c10c8b690142026c5b084650bea136c5be86151c322d145ba84231d11170646680f1154e3624121806516b208645b4890d110e283425cc70d0e2638d40fa922b16e9090e0328b5904322da439d876716f2243444340f1919a01945ac821916d203c45a6925516f224341218ea114322df42e0873b0ed61d8c3aa888716922dd45b68a8f15260bb471e895f097227322e0c24316c201945ac80a101362d4426e85c109ad2d4692a8b7914b701945068b58943349547324243a4aa2de472b925516f238ac50c821916d249545bc890d01e22d34466806516b211f469592230b461c34389860b016a38d40fa8b4516ea2d240d880dd0e96090c0864a1984322da492a8b79121a03c45a688cd00ca2d6439d876b0ec61d544438b4916ea2db454782ed040a38f46b182390972078438a8a0d88fa38aa4e6c8bb07420eec8a98b508beb17d43cc806516b21c34430847d16b9108e06e81b10d2a108c81948cd80ca2d6410c8b69119a2de475c8b5d0b9637d2466c21916d217b47588b4481e3))) (q (q (ReplayFast.packedGroup 6 0x133c2cf472f8e121cbc43588631a661dd224cc56d09313fbe0798a551d9534ce0ef886f11ae091c122845508291cbe3b2875106cb077c4378226843f0cfc046808b00321c2410f84f109fe154c84d84810eaa1dac1b2931108350d964378227002a077c140806b24710cf67f78bae843f1c2419f808d0116006400a8ca9083e106c10f872f21360d94036806f029e190c34486bf0d5e156c3c7828103be07e419e8d330ece1da402887610e760c6497192c1260e172496d921f10c2308464e8c1ea43f4b7461c472f867e022c0468ca9083e106c384872f0c7a156c3c7921f08f64c4696b930f9a8e22ea986d24f26170d6418c521f8032120490f930a843f1c2404680191e9a1d5410f84812617077c03782808e5f022c19f8019002a1d8c3978480a61323fc6295307886e04ac03e472f80da053c322433f811a1cbc8a183950e121d943a8833ea60b10fc21d8856a5eb4c0c97a8c6ca60723a44798c509c4b474c7125051a0a23182980c91f0df14bfe60a8c3724a6318a97ecc6f25f7217c61452f998de4bde42e8c70a5eb23b462752f3860e24f442b52f190be307a967c08d01160c6418f80cf220a0d7420e472f811a1cbc8a1839510ca1c243b492cea5c730549718c68a5df0dc418c52ed98e230dc34a8c50a5d7312434a8c2ea5d331ac619869518994b9e2468c30941b283461c52e598ba2fe46248c2f176231545ca8b451f8248aa971cc71186e318c6288c5b1c1a03ca970cc3318d6315c62f92d925bf1f8473c52dd98a6305c6148c5d0cae452a96dcc6b18ae327462f52d998ae12346084a0d982e31ac6328c5d141a2e7a967c869044e077a960d2c118d623b462652c191d64b02966cc531852172c61c433f83be0cfc11352c19206314a39acc6b11de2ff2397d2c101161c24397914308fa11fc1ca8391028a077c0388733243e065415782ff0ee91cbe38492c10e5e1afc2a992cd0e6a1912966c6450e660e540ef472f8e124b04966872f0eaa4b3a96bd2d125ab31b4969c85f184d4b4642e886118494b3e320873590ee0e5419f81de8e5f4b3438492c10032120439a851f2402190c40683950e5e077a966c709011a006443a863d0c8221c427883950902077c3b58226a59730d434a8c4ea59322ec45983b512814b1e18c831f06de033a960c86325814b1696292c7171a175c60e52c78b9617445c952c5985a30642f18b8ea587218460c52c18e124b048a1847d08fe0e541c8814510d61dd40ef8071048a0aba960c7090d8a102c046886b25821dac11381df072a1902960c0190902147c31e52bf97822f3c5e68bcb1d962f2239ac7090032120428f85250c8615741ca84ad0e6a077a95ecec118d231b44848c50a5770efc03852b990ba416295bccd506554ad60a288670c821b0c00790591f2a22ec959c85d16b14ac603884f91ee54abe3c887b11e7636ee7ca8dba832b0b5420e40b1832a02c407c4d2b926e34aa956c5e10b9e314c3568c38a5570f941f38c9ea55307d41b48320a1c3298452b4ab1925e438455852a784061f943925271802249c2878c93721e14a968a18a310c894a8e8a186451462168a950c8e7121623f46018d2118e14a7e42b8851058e0a6c3b28306a3a7474c5ff88ef18dd11b623684d70a3a119a94ec071249e494294dc52b249d4a663b2904ea52f1a2c2ea85b0a52b180c94252938bee4862948c5f72516032c2cf852b1d9e43d40f8832092cf06bc0d8896696eb2dd4218528f921617a428c8de8996f04c465b528d92160d4c7eb528b81964682944c2d504414a1e4899226a50b1d5470852838dd61b942cd52818a021e3a93fc5e70bca2e2a939c2e724e549f638186b50b0949ee6a388bca4f323f463552778596215a93ac16b039549ce0cf855b05b249c6007801314710b9e2ad819f05b2004214bc29705ce0902937cc03121631aa936c85910a20a9c18347f98ff224844724b7196e20e5a935c16d039149a6009800f00222a5a933c90d01212de63cd8b78a4cb1d2c5d84d658bda1d2c6b2922aa4c7373438086ff0be205cc067430b84ae0954151830aa4c301c423f859aa4bf0d5c02188871b32043a410c35700862084443525d85460c2292dc54b095149663038e8d0b3d495e0f7831ca4ab07dc89587149acb35944434de18d6637823f4c2c906111f9e3f487e6a4a71f8450c5251818e0c6a425c84b10820aba927c3c3078201c2921c6410c7a051427c80709e6f0ef479b524186b644aa91ed23d17120d245c2523d86aa0d3c5df510f8e06443c37c52279b42489c91bc8b5116619f487a522b921e48aa64ec7e1193a379a915c2ed2175489e3e290f484ef09dc00852238cea46aa90fc21f04261dd290dcd591175484e42486fca3ff0e740cb8150a3fb19348bf51fb87660ec403851f9877e0ef403851f5916e22cc1df8d58a3e71dac4db51eb89c227228f4d1e51b420ef476751e5922644328f1c3191c920c7a889c92b22254756246869f1811468e14c9226852f0a5c8d151bb868a07f44e251b5954a26ac773516f84de0e5a8adc343063945463fa87f7001d44fe627864b1885019603291eaa27301948f9512d80ca47d2895c06523f144a603291fea22701948f4510d80ca479287dc06523f50f2603283c8801301940044cf380ca33ca87ac065225135660328d58a19b019489c4f9d80ca) (ReplayFast.packedGroup 6 0x4d1e92792a89f9b48e495e88db07a2105404682d1059628c41578647074204bc18e834306de4d1c6308c35182631645e88c671736123406e8fcca68f3234544885d13560e1c5f54dc1843e4e5c43788db0b3219843848dc12672023421a84149b83420c9d98403268e37029d9c8db082a0b6416588d710ad12b643684aca72f1c2410f852b1a82426c3b1939725ae19949d78d211a8e10fc18c53b190be2f6a9d7c94100114eb69278318a75710f421f8700a75324ec38081911b9a106c16a82d1017a4e9e0ef8084a74b179c2e78b8ea73f05d418f53978a564e5c663886f27424e7a9d1cc211846307c5d48bc319ae4cc29d0c9171a414e7e46d841505a20b2c9ced0f5055d4e669cc885f2737313c633890f17fd4e666118c1d121e2fc26b2c3551ac94e5e295909b25ad4e4e9c993959d72319c4828bfea7273004636890b18d14e461ae831ca71f156c009538d853e1e525b4c8df202a391c9888639082a2da40598082a7172d6495cc00f25714e2620d893d24ef0b6493b5387a70e314447d8c00a70f23bc4768bf6a70b023420f4b618b8e2d843235383802e118c1c8535f98a2175461b534792421ffc8764e4390de10526e0c8db1462003c1c848db8116065c518864688731b340468869083d0e463238169032e053a10fc21f0872236c38493111c86370423b8dc908fa11fc71a839126e6021c9bc87610ea6161440a879104e601c444492b5111e1b34869859e872338d49888ccf24861904043827307221e44157883d0e5a205271ac8e11c69390e83b83bd077e0e3c038851f0f29370621c931111b6087c6e0819f26e6390c3b3847126ed390e6e0819f08724c449a3821f26c61e3c2ad80131c864de26e0c43926221c2446d821f0eb2333c31e8dc1152a021c27c909b10be41629a3c8e111b610e410f8759199e4d1a7aacf95063d38d6921827311be1e4246dc439043e1c24988935f1b9211fc71a88db26be11dc10f8dc908724c44384847f1c6a090c7aa841f10d24de60078f809eab4d7c6e48439043e1c2423f88e11c6b4c443208f55029e01ac71a879111be106c679841e9c871d84721535f88724c4410f935f033e090c009909f0ece4de246dc8b3261e236a9bcc19f26f14d7e21c9311043e1d6484f847b1b823d549a390f520ed3d567aa800ea68f2a549a2c86114a1427e9b1909f0901236e46d841aa59f341c6aa509f80de399221cc439259e22ec1c883bd077e427c03852cf843e10e41e8873b259e11dc9529315029a23847c087610ea61da4434937e9f033e0452852cf843e1c2421c9345268e1cec96787610ea61da43b3936326be21a49c0cf5d08394dfe5398a51147228d400d89ef13fa23ac9bed33126f738bc68f535f9a92102c1fd8ca9012247640098b5901363ce451a801b2662441e17689050fa21e6c88352cf843e1c2421c9345268e4d7c98a937326864ddc00986450722051496753798026003c9bbd1b914794d1604682d1059628c46a48645010a0e440a2847526894dce00785531a914dc623a833522514d7e9a3840d262a1b145508013001e46e298acccf268618f221cd31526be10e4459535fa6e211fc23b935f262a4d1c384821f26e6107c0429375a49e392a9b9d37108fe4c543848cf386b233cc18c49df98c2304c62c8bb7186a2e6c3f0848d0086277a9a8cc0f176631546189351172d1de63bc8384a6e34d7c98a93470e124d9c20f808d1462191419f8434a6df318c5e98c5b1d5e2ee29b6cc7110c230a29b5c8e918c630dc62d925318294da642e8c6e822f045c127520797c6481c5d1536790d24b5a9b2c5d90b9e30129abd357185149e693c8c7118da23c463453638a3e118c240535fa62a4d1c384935f26c311fc952833f26b54d7e43192d6a39b2f148e68baaa6bb31346248c4b17924cc45d7535ba49e0c7a9acc38717d14d161578070a62b4d1c9a2841b011a28c420b8709066a191419f831c8e6b1cd498a890518054d5e60b85cd18714d566328c1718d630e462e848d0fa239e2796c85f1e594d4e06080b2a6a31234844534f98de31846098c3518b2347c2468e2f1be14d36632879b18d54d164709344a6972f5c5ee8bbd17b22f8c5d18425170d4d265f98bef17f203cc5fe5347811628c496e534590de190431e81971462023420a53439462118c0435341867e4a9298ed31d21294cfe23084a8a67b318c3f08c5aa6770dbc18d5339899a14942c153378fc239ea99ac00f00354cce2ef8c2ca663081465d532f97e20d245e1532d91e63132995cc6b18a624246374439887222ea994c8750d9949e693c8c6f11d6319a19fc0af067d4b069608c7118d223dc628532790be3082992c06d00de0f3a991cc7118d223e4600532183d60aba10fc21f1b920044168807f0e12077a98fcc1518c6316c61b8c69173a37b45e9527991d249e26f6c0dd1bd916ee2dd84a8a63b3f04466531b85aa4c6613a81dea62f10342078010a62b23ac39a53139196232497487d725d54c4616c82d10f214c2649b8856a55b4ab46145307974248ac5c252dd833e065c31f472fa61a03340f58070867f05940a7421f81160cfc046872f083e106c10f870908fe4c3291ccc79182630d42e98c4ea43f4bd4637930918e134ce6388c63193a316a397c21f067e023404580151956450c0a7806b02ca059c0b182810e5e)) (q (ReplayFast.packedGroup 6 0x2c4113861f28363dd40a781cd002a048c142834310960e841f3888710ba2a245f58c0117a626ac7c143e797d2304c5db8c59186a2ffc5e8848d07a6381c1c389a914bd0f961c3838b07a60f941f38263159a2c4c650543197ba2f145f983d3239950be5e08db5179542ce5e090b3179550b6885942b91fe2d62a14cc1f183230747448c04a37b05c48de542781824d6aa12d403043d508e03581432843021413e4f9f9f3e2d9aa0fcbe9176e31646338bff22322f42734ce690c7950769b1909f28220042a0dca31011a01ac0a1828103be4d0aa0cca3127f21b14472541797860f4c5f854158cae3122321c14f04ee156c3215413868221da9f6d41109f24fc43c8826d27d950463c782d30f29503ea0787d7179e35545f3540f97c635545e5540d84da0214108c21103bd502e40593f1010950260f281dea80f2fac7728c70a80b022440a93eaa807202c1368790a803087c0a48082a7ff190c37d818d029d4ff60f88318a7f724ec37f818d03914fe62aa8a30a7ef2f5c1ef8bbca7eb0a743c853f3837e473a7fccff907094fc613b8790a7d704fc0a493eb00e14fbe36188769bdf300c5f98def17ed4fb6038827d018602129efc63d27be19129f5d01501054fa619f831ea7cf30dc62d8db518294f961e98bd2a7c70fa45e153e1a54a42949efc199067d4f765c785d917154f6e6278b9b0bc630929ecc3e917a14f5e5f583e917a54f4e5f58c5b18c62f4c3f08ca4a71f2d3461b538197d60f6460053718fc23a1a21ccbe507b22fea121c2fd10ad087e007814e823b087c2958243023a10e41ca88db0e1221a44319371271e4e029e6d3cd0fae1f4c62a53cd98ae1f8462f538f9f2a4f4a9b8d38f00e123661b6831a8873087c295811d04861c2484d85991ea90476121821f0a5604742318461072a236c384847108ee4f5c6638665077a40d49e9801326e2162c21c93cd11b215729b8c11d04860e5446d8709043e4f5c66383bd27a6348c6fc937108394f5e08e93d588ee4b5a9e9c2d105960aba9c7c1731ea90e5623187952622326c1ca8647033e4e3a9e8c0130e5a15729e7cc69121630029e6c40d0d8a004a9e5c2730f294f262ae8012a78f107446dc19f11b5027604e85c6823b087c08e8599048614ac3848f54a7774ca46288c6d121a300253fc6c5101229fa9dbc7f30f214ca69948bff120e313a994c8ff12022fda08ec21f048635043848763023a4ca421c53a9a62209cc9bec7910f2a13fc40a53298cca4b5a7e6d2b3147938ae6378c61176e3164633937d17a110e6295939f22521a1c004843f1281105e66383bd2069047610f8d410ed6133438491cb048614ac20b86b107f6102c7ca9129063e0df446b811d0e0110d61378a3c882f14ac9cf868711ae0022121c21f0a561c2420b93110872090c21a909b0b3221a49db424380320e44121819f002510d610f8439082e4c4421a86612776067c580841f0ab64ca221ac21f239610e420b93110e1214ac6a084c7099a1d543b193c3086a1994715930d27523f329e1c6350f1e156c40a51cb8b26472a9ddc439082e4c44384821f086a16647e693b6a7572a745ee532390ea2f7221ac7090a5635048e584c70eaa1d8c21a8e2b883e066c2e3887696d3239c90f8d21270510d6986939f128210d221cc417043e2da4431843896d318d4471878e8873105c384821f0a560e4421c86611a82472c266931110de2da420a924f27560c625b4c19111ae1c0221cc21f082e0e4421c90830b3211f4295886f10d638ac3ba934716d138ae20b87090fe61e4414f831e8873105c384821f0a5610e26e0d2b320b110e646b939f086b38ac3434391802e14041c844178e12087c2958dc1033e10d49e1932310ce10e43578667002601c416882cb055e21a492784168873067c21c53b9925234829c1d383272e313447c8bf6a72f23dc47d8bfca707314c635890f18054c8e9e1843508ee11c400c8dc1033e087c384852b27064c8c9cb8cc70cca1b34046841b050a34846a38443055d4e5e1e8873b272e49e49dc539787a21cec9dd819f082e4e1420f86cd05b20b2c3719308a6474f0c6e0819f043e1c242959397198e21d499153c591ea23c45fe4cdf99be38e29cbc21f086a11dc2958dc10d5a1a1c384939ea7074f0c10f8dc10e1214ac4389382a71334849cc5383833e21cc20b9385083e493c36682d105960abc561c66700e110d66e0819f043e1c249c186610b324f0c21a88670d9a2b0c9c24435a786087c9c186611b82067c384852b086a1b34046938519e6106a21ad3c3278a087c9c186610cd6166423e8dc10e1214ac35f9339086a1dd443a9396886b067c21a9388a78b4f0c10f93830cc237040cf88710d9a21cc9c253c391c237029c1cdc1033e087c384852b1a82426c3b188e125ae331c3329382a647105c20f8d211a8e110c9915383a1ea00244a0930d0886107c991c2d1055d370610f93831b811cd639a9322a78330146118c191852307c9dfc48d1db14ed661093b518514ef618f831906ba033a9ddd30d1c4a4ee6796934ea76b347c60f539f82e64e7a9cbd347082d4e1604593849b83370410f93970b321c249da93b7886a105a9dac5991f9b0cd418e4dc1a72e21bc6e0886d10c621ac10f90830cd6166423e86610e1214ac39d8775268e3f329d9cc63182a30dc62d80f318d1) (ReplayFast.packedGroup 6 0x31845db8c6d18de319c5ff8bd10fa63a1c7e084b8a5ef49e497b885d17d631a46008c371772305463187d31d0e0d4c2ec881e9c572fa49ec8e2aa847475c35685f11b9b373437e50e58e1232348a890e5254a0cfc55f50e5a5ce4392a10ca111501408e8118beca81f2fa49a783d917fd50365f183d917f145466469150a7df0f7c5eb53aba59631ba9d2c85d110e2ee41a68bd2a6f32fa49ec934ea6eb503c4635151811628c48434f779c062f9a646c709191a3ddc23f8029274a4de49ba87f722a23f360088fcca6f34e947bb8029011e32343849379267250329d2d3ab1eee00a423f808f191a1d443b28709023a4e9499c942328424fac9f754218112089c843883d10721e34a1086410326493c22854238eca1d440448227274a421c49e94070f1a50849f7d3ef0c8150860a481df01054eae7bb802908fe023c64687092756508499c930d281b503449e9406a8434c349bc53ed8de211429bcc029281a1e449f894210c82508c2cf93ed26f1508e37586e9280d5086a118f7504da087aa06c7f722a237029d5cf77005211fc0478c8d0e1221d49d29339261a4e943a887630e7624f49d59407a53e1e429d5ce252472421c3e7878d2756190434492f91bde2a9c4ab8e2d27ce21746098c591aa230d29d5ce250292020c0ef81f925f237bc5538e2d0e4a31649d3c85d18b537be6f78e8717d64eac5f053a58d6619049f5818d107220ec37f4f77991a1d8c9b1909f0f1e1e543fa908704ed32363848c8d285a3ddc3aa87571e9a4e9c23f93a51e9a478c3969375a7e24dd47c053a58e12023c646942d1eee1d5c7a6811d0eaa4e9c23f91e3274a24e4396808927d650e29d2c6b30c821cb49f54f77811e50b46468709023a4b9c3ba864308fe00a49d29425280e24e4a068877284219042de859f02d601c47bb82ff06ea1132a10c33f21523bd2a06caf304961142a03d425280e50343205407867e475c43b53a5a84a501ca1086cd274a16f4007859f2822030c9f680710f1a0b341575421a84a19049d2800f028650829d2d3a52869501ea058585281a501aa1ec0c924b1501e49d94070c0e1be2a12d42510ed00a627f8028a8770bd41575439962211440c98640a1730d3485c53a584ee4e92006c4ff001950de34a8bdca037406c5fe5405a80a0cfaa16c87325ce3234384938f0ee95086038826d05e60aba72bc0911cae425493854079276190437f816327f54e3e1ad8318991b32349c787551e9a48bc9d3d363210e50729c7cc8d011e4b9c321922f88fe493a321d3630902427c3c78795282201b400a864301162052646c08f245e0e8493c87090e764c9464687550eae12049d388710e5a48e43c8825b053e01c4066831d06864e3c5f48bb718ce2ffc5e882ed24054e3e4438a871a0e21746288c01271e31c29d3c72d0f220a7c03880cd063a450e92c837c991b4c94917808f0e124b9c3ba848128424c941d0927910ee50948a180c51cfe167c59485bd0c8204bc0b383cf053e1e443e78c8d17d231bc5e891b51dc932366468a871a0e2174a0351439f92450c9d35421a64a502ca10942ca86b02146e0542da74e21dc06291d6a84b022ca0286c30c8150363568876a45f21cc917870925ce50343ba5421a8161acca028640a81b493c55f851f27bd502e27f86af0c794e9e9d28277053e50829d2c79116a24e9c40a522f90e64c94047870925ce12043ba8abf27be05c406284ff079e0a7ca06922ea5cf11f496b408f811e22cc45d88d50c7a45d628f90f49fab31546078fd525ce12ea734c6410c8a1b145184dcb985e38245ca4b21986238245cb4295905e0a544144245820a30d461285d1173504169d28c190bba2e32047c11d011e1b1c590810510d60224045870908d21cec8ba86410a3e06340a493eb01061f3c3c6886f10da234c0ef836503f2091c122876b08a6161437f9239257a372c646885d151e31a46288c5b186e30545078e989b9748e46098c4f18b230d46e58c66820b1b1c045810496431b1c04591750c82147c51887f327d5023e384811d25ae11fc23e808f0d62190419f8a4523ae181c5908cab281638760078143280601c2590c6b10c7a0cfca0c886b10de248c18e834316422fac62d8c37182a30045e983e717392c8642e8be91826316461a8bff17a22e6c1f3c48d07a61062126c6b1123e506408bc7f311c9023e96b847d08fe1c2408e83e719565094435886d1cd21dd4047824d001e202ca0193ed05f21e44038859f1642050c08b424d823a1c2496b847d07ce5094437886d1cd221ac3ba808f195603e4126864111ba4fc47c0424d867e053c2cf816702c6093430f408f9956250ca05800f1016500c9f6879111ca03c42cf808f0c76045e30f8e1d022e02caa05d40b1b8142ce5e08bc9178a15b48595425a5ae0f9c65593390e121fcc9f88791284a190446a8857253e0c0c17e827ca84b1fcc3c893f1284650947ba43e7a5ae11f438492a5067e167c1f3886b10da1dd47c1ce7f0c3d3d0e0b38f42849b0dd4091824d08950f9e08e83e711ce4eeca0c863d0d8a4ce446e885705fa50b455043e7a5ae4a9419f8709023a0f9c362933911aa237442b8acd1f0550ce2468a8f2837335c7034f839eea0bdc10f4acd82ce0c7a1f3c47d0eca01443a892a5067e167c2e4812f0e121cec31e8a31283221bc436808d1242))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c8e58fb30cd619946a084c70eaa1dac3b18d3f16d202b46338c6f18b21f5c5db8be90cca14ac0048941261a2f441028e73194902b63328671198e19ac29580090796250498690b926b60c641a1836b019e02b42e386bf0d8618d40079411265e1a249568f63154e38b442f8f4126b94cbe4438a8f10be4e8a85cd30d18ea4ec442f8c29183e308c5d490b9178534fe0478fb30cd635043b1876b0eaa12cc332870908d21cec9d0886d18ea4e6469f8b3716ee2fa462c8c67176e313c5ff8c35265e4f3e4378bd0a65f0bb4102834507a63b0c4ec89db13ae358c66b898113ea08fc6e190bb008e349439289630fb625d269fd3a1198e19ac324909f27624b9c1e5886f063e02d469f52e7a42a190a69fca89150e34fc6598591183e44f65d48ec317853ece047852b0e123ecc3a887551a82166433092e7227a4d6c6098c67189e15b46378be9257a19245ff83d910e234e66279239186a34e48d7513da5ce3ecc04787551a821664295870926b619843aa87510c9221c495e92f910ba30dc6348c51182a30049c086951a7244f2973c86b1f67023c7d992e7243e49e433087631a814b9e7d9808f0a561c2439d92e70ec61d946a08599210619849978be918b231bc5db935b17fe0f649d2831f053e21d45e882051d86276466b87250f9e1e446f38c60a74b313c6098c6f247230d49d580591a0a36d2997c66121064be442e935b17d6316c5dc8c51182a30049c0831f0bd20d4c14f8887150e341c7438d1f0f9e1e4463152e79f66023c2958709265e2fa46368c5918de319c3eb92e71a821dd42cc8661189e4d1c55f8bff1dca0c7473f83a7155a0d0c5cd895f0c5d4cbe7d9808f0a561c249738d410eea1664330934725f2217455f8c5b18d230046288c1527022f4c2f48349154546d63eb8e86a13f217c5f84fb3811e14ac3848fb325ae166484f935b2775427e0478fb325ae11f443692390b3214ac324870908d2427c5f48c1318b230d424691b50eca2edc4378bd123ae4d6c5ff51d79d86506c4ec4ec3840a3b0a8dacc5918261234627873b0eea319c2b684bb141e2934370934717fe06c473f8b9aa13f3ecc96b847d10da48e439d909f0eca439642e886f18b630dc5dc8bd3182a50cc9d2509f811e3ecc96b847d10da166429584690e761dd49a3923910ba21bc6008bd31d320d24801ca0f12a13a6662d8c3718d2314474c8c149f67023c75cc66125ad3236437941e98ef3ae49e7464390be2ea2047c08f191a22cc45d8c770ea24cbc63b808f0c86323445988bb11ce24bc9ff87570ea20e848018be918c231bc6338bb717fe1f4c7438aad12be454c7d95003a7624bec42f8c2117e2308c5d483d90fa64a347e08e8698ef023c3218c8d116622ec87283a111ce1cec84f8be918c2316463787e123ae313c63b847f254a351c097900317fd31de6378c6118b21f846098be908d21cec9b18c250bbe31dc3b28d23176e2ffca078e87154e38b47578fdc98ef31643f08c1317d20e8439d8c670ada31dc61a86450c7a04bc34488751c0646d45e851d798de239c497940f284a28c49b1808b23ad427e0478643191a22cc45d909f27fe510a801c3d920063a1a991cbe517b22f8c54787e119ae35449915443a1ca239c39d932f0eca348c97d885f17b630145d48c1d17e20f641a985e9103e4ed2929cbf317f2494c5f7532f878a250284fc08f191a22cc45d90e511ce24ac497877527fe1c249b19425213e217c5ed94172781427e9ef8abe8c87023c64688bb0c861d443ab909f176e319c1e28c6f17d222ec1d088b311ce2ffc1768873265e2f42a0ec25b2405427e32187570ea2023c64688b31176439439d909f12824c3c28f872d0f1d427e45d83a11166239c497909f27ff11fc87a532fa2a6480c4f8825b1a0e1e443e78ee4a2a30f64946509f9e9a4d8c240909f10e650743c7806d0a4a005435987cf27fe172497d915110be4cbc4435151950e2a4c683895f1dca2e8c5f38bd7177a0f7c9464643811e323445d90e522a21d9432193ef88fe45d687a88baa037425480d88c6a2a322cc45d90e50eea45d459a50e588f643d2646c08f0e7632348a890e50ea21d949f792d710ee475c90f92f9287e21dc8eb921f25f22174a20d36f1c5e4f4aa1fcbe918c22edc62c8bd10fc250d67578e2f19494fbe43a93eea6e331245f0937117ed23365f28c6318962fec5d988cd172d4fbe04790e50ea21d8c64687090e764b5c23f93ef261a487ca1a9439a81e31baa1ad2f910ba314462d8c37182a318c929c69524a54fbe39d87090ec61d4423f93eea847213422953efa61a389497c940f26c221746008c5b186e30546318b9d20ca1f8450eca1d1aa14f769ee90f70bba301a9b0c60724314bde46592f708714d0601e8afd06814bde3f0940ca1cb4544646808f21ca4b9c97b92d726c211fc38489b527dd475e9a091d6a6c349e439d893b27de1d5c97c93cd28464d84a168be918c2304c6368c6717a2313c2b6879b1db950b6949923d1652221a9b0d3cd26c1508e8eb80cb28455096356863ca7df21c43ba53d98f3620aa9b0ca8f150e38f468393d31dca23249f792bea5ef4bdc96b49b5a49e26d297bd2f70e124d827bbc34306413d8e7b18f7717c94bde97392790e764bdc3ab92f926f24efe42e8c6918b630dc60a93d7277d4bde97b927917d2) (ReplayFast.packedGroup 6 0x514c34486490e7611c43a88d23213e2bc459b8b77189e30946378c5918262ffc97b85df1d562aac73b84230cb21c5c36e509f8ea251ec691876526ba11c45b4811d1ebe18dc663906b2922338433294530d121cec84f92f7154e217c6c48ba9180a30745f885e92429427e684945325f533861de8ce0a0d734247af947b0cca331ca298b6926ba18dc295811d213e239ca398d4706061144a33906a9a133d7ca3d8665198e4d7436286c712264ce400988011a11427e63a86890e7611c43b287511a46446c9ab8a8728724b9c84f547ba8a64b5aa3cc12506f94bf631b811d223532662f48c1496d34d7400c8f5f0c6a1a242958649023a326c65c800d28221f3ca44949100261b1c0c9945328f23994035829f05361a1ca3d8c750e7611c467e8b691282112c1a192fd118e2a9c5558d891cee221c64c86d918ce15b4609547b966a22d2a3cc27300e205d4756545388ee4d767af86370a560474896808e9f8b09bc1cf4f5f899e118ca298fc51ebe18f27dfc60d24313d7ea29886326ba51e4267846328c6514c08e948f011a02247df948f08c6006400b847108ea02342c287690ea651ec40686451ebe01ac141830f05b621a4112547ba8f61912a49c36d063151ee49a8f5f28f6058c44d8702a91f1a24a448477291e524635f86c30025523e3b48fb3a5823ecaa46c55b1025522635786b300254d76a3c945329124d7443192c0a6bb514c431935ca6934d245fd535da912133c231908728f2518ca29935d08c6421c34480130d7e11dc3b48fb2a6bb02347dfc8670d993c461d78f109f6721a4432936d28b22a9c5558e770e7638b49ae846908e23d047d98c571f7e307c69f8e38a9170ebc1b69482a913133c2319463023a514ca3c876908c6421c357801310c619140a2948780321d4c23a8869101a0894038826b05b652161528396a9070e5c163844ca9031bb4227547f8e1211d4a1dd1fb287601c2a3ec2fd08a151ee7a18f5ea70f4e1c6388c53120e300aa3cc76128a54fa69278fc9063e0c6409f836b019d3f267e493e8a427484c37d5453899e118c00b945327aa19148438fc911754dae9b58c6118b2304c6128c350fc251c2a3bcc050bd230729abcd07132e4bdc60b8c3918ba4d5c6da4dcf9786373c5c652f7a5ee231aa3ad26f18de4f1663388f917fd49be9e2926ea8e751cc6378bff11f6313aa39d47311ea23cc5fb547398a624346015471891a173473c5453899e118c322814527aa11d4a295465919651947019026a87709aca1d546f97a20f7c5ff546d8bca302a9ead3d5099d320e641946b86920d345d2546984d60e5aa33c54d0ab6215aa32cbfb084e2f32a31d087005250440095355a6ae4d52a30cc5518ca303c6188c4b279a517e7068d50a8bb49e435892bca8b71b1c0a68cc526e551669e688c6848720044908242a8af18f4320851f028a01c2a2acbcd07be2feaa29d45100e13c3670187d31e194416882821d002151461de88baa89f09bc0ef52e598ba315ca2292e4a89b31745dd8c1718722f546018425173d512e62b88eb18b9512674c8da92765511e63487d318e1409e8138bce9ea324dc7a8544597f20f7c5e5544394c21e0298cd42f178945be03883b122dd3aa613d839e899f023c08e84cf1d5214ac2cc90831e0b3e547828f549d53133c754808f0e1211fc4489128a57f0ebc91f4ea9899e3aa404785970e1211fc7aa4f81a2de01c2754c11d011e133c6ae859f018a033423f8f9500e20e5c1378f80899f023c08e84cf0a5635047ca87090ece0e5c1cc831f029a203c1379376899f023c08e92bf1d52133ca0a9319111e185aa0ac5bd0c794c667548709011e047495f8d492632226c3098ec8a80b0c7c0908318a5e7205c97953ff82961acc31f4ea9811e047495f8d490e124c643b087530ed21d9c84d8f5d00a201b475488690c7a421c4338891228236fc7644ea99eba35246ae8863284a4e6439a886926da4eb49d183df1d5221845f853ada6da4f349e088c910c22a9c71693b2a7472f0c4308bd2a633023c6ae92d6a20b4c6400845f9875e44142fc53018d624c029ccd201010e4cbe3c7941110294afe28f8f950e120e5c1cc8f55029a203c139826f268542e65538e2d240d2d060468b40a1674f7c2cf4fd5a10622449cc82a9063537be9978c70811f023c6f78fd5111226327eacdef011e1d9c6a08fc5911222ca7d9ceb31c5a4d747ea8df11bce3ecc96c8c329f6738b475990b31f6608142468baa9edb2fb462e8c6b1776300c7cc8bd49bdf023c38490b91f8a16649cc4d9d87d2367465248cda5824b8c99793cd1bde2a9c5548aad13ae38b471e895f28624d7490392bf119a3d947b6539991220c72999c5d31d054ab62ed918ca3974f7c9528a3101160cfa7e2d0b908fe023c3848fc506da4eb27e2d0b9011e1d4c3b08fc52396396484392ac9cb350440148e58a397023c7e287090ec21d4c3b390b908fe472c518808b25593db66668f6ca65f2fb462e8c6b1776300c88c8bd4a55b4a9419f888f0b3d472e27f8585111e219c44488910b3e486418c80cd280a0f3c8878641053e34bc3c850b9811e1c2484d876726c6350438490b90ece4d8c384836d27be0c7285cd32527be0c7a7e2c863011d3ece6079331174d3d067e28c072666306269fd41518b502b618f831906e6033a047c73b0e12)) (q (ReplayFast.packedGroup 6 0x4e9c97fc85d25fd4ce6330859a8c4303d434487630eca023c39d86ad243e4b5c9458b290c424a2c3448b97150e341c46393390fc24e9a99cc85d18c54cb62de859a972f221c42e8bb906ae2e72310cc59176e318464e82051fb903d697c80f525ae1d8c0478621172e334e2cd85a30196187a310d2d7011e4bf45cb8cd30c8218f42d18621158d4bf600a814d199e0314267866925e707dc7aa4cd3972e190431e85a30e2a07dc0f7880f09ea27f25cbd08315e707dc38a462181ea487c3b192d7011e4a2c594873b10ea1d947bd88870c42303c5d98bcd172e081466988208c432a1c68380f5243e347c1e88621002a0534667911b099d188696b808f251603d43b2871503ee420c320863d0b46051477a8621062a0c5c579471ba236420a0f1c975139e078a189c2a9210503d696b808f0cc234d4667863d0b36168c0a584df0b92181c2f880f5158e4be405a87630eca1cec18988e711d2316c6318bb9182a30dc5ce87e1091a0d5c0218d5114ba365c508871a958f1c540fb81ef101e13d451e43138da21d8c3b288190e7621dc42e8c5b177230545ce831306ae28b2189ca911b2e2a1c6838a8f19ae283c05a831316de2cbc6078c3117664d445cb8d85091a010c4ad84c30a262b1c5108357021e06244ba87ed0e450c4e5438d07151e335c5448a610fc2379c68f878503f20f4412d834106260e5a973c4fb010d43be27d80129ebf51dc2f0946c99934e7c9de489b9da24a7a310c1f703de01c427884f50a3a021497944cf8c8e14847ca84c787320e74168827e88c323a49b7444998b237c4630408f823a219408e886b011d0bd6009814b0c8d023e7af93d50cd6199408e8449011e0bd42318647002e14ac384875100124fa44a044499ebe4f5466383bd0cd61994338811d05ea14ac3a88755206a162c9b184811282191c230947f02964f42186c8e711690a1640088e4823b18844318f5f023a131c04782f50c4219c423186470a561d842248769002e053c044830d0032022c6638709265e0a149ce411d8c42218c7af852b05ea133c38484c7011e118c23886210ec2219c3b48019002e047439d864702d2053c0388687011602240c6932f050a332449a8fdf1136113c152845299931cd418682af074221a47b69441275a21847b28bda96c3223c4448fde8c4318847af93d5198e131c0478b61193632e414f8cc896c31884263808f08e204747af82f5099e4f5433884630c8e005c0a78b610eea022404587091022239445792c696c3244c0044621899e3d7c9ea84c7011e18842958709002e19c443b90f5277918867af852b0e12131c047846308e24f5433882f50cca11842678b6119ca18827e2cf65204534be5f28bed17c62f5c6ad8bbc99cb43d4a024839a1de01c2266cbab185e38ec5e244c799ca218c7af811d27aa331c79b811d1ebe4f54663911b0c72339441c93d5099e13342638f5f198e0ef417a852b023a33241cb855d04d63f1241cd3d51ebe331c67286651072133c17a852b023a4d8c240858b08c2191c0a583bd199234bc1cb52db983a15b46024ce58e12133c17a8f5f0a5633943b3909b26c6005c32381691d4b3e540564ce590721c2426782f51ebe14ac08e93d5198e19c433283bd206a2504a1d92db098e1334752880d19ca3f162388dfb1f894b6e9b184810b164f2c230880d0c8e15740a5801299cb33942ae4fc5a5b6052c7e28082a5b7416400891b890731d8438484cf05ea3d7c295876326c61204230864702d2052c03893d5077a40d442488391a5e212a84fcba9040a2f0a835d3e517d53ece3f98c9a9d4b33949e54c4b981e17a46254de39802316c6318d5b17a534be13593c89a1300fc01d85c6899f11dc2674ce58c72446a211c30323f60aba17ac11b0ea6046c431811b08463d7c29594530ec2339408e87090ed20bd484d4ce5a58211249c142f58032239c31a86650cce1abc37394890e6a01c4997880d05e9108e08d88670845338662e8bbb18ca300c5ea8bed266233647614717976a315c5e7820525b50e6e8fd839a8847046c4318422889735442468de2889324a467244239ebe11243328cc7089600645a08423023614ac38487530ed24f0c38b828527720c349ce47179ebe112497e8cc688973d7c31b811d08951126211811b1ebe18d4344852b0ea61da43b384491a5e1e3ca298fb30901112e88d808e8893046c3b387690ea6108c7af86350d1214ac08e873b0cc2199c35786b30dca1b9c2408071265e004c00c9355101a51645538e2d2766112417a8869275a2184a0b920685eb0bd44348451044a0a7c16d44498ed2521a211c76102350bce5ec8ba7181a2f047618bee82371124360811d1ebe51ec663935d2922108c332867128a614ac00b847110e21c243ba93af05e6351c15782cf25520da475280cf0236112a224c42328f6514c38b844896d323c4996471791ce3d7c3329388893324245fe444988463d7ca3d866528a62da49ae86890c9211a4238844910d631d424c8c4f184a30d462c8c672296304a24cc85f184630846028c1d1832126460f44499ebe51ec3328423275e2da47af947b0cca2d0408e852b26ba006438b82850e12331c6a38d21055e112418c47178c6e44b2211cf5f28f6199468484231a4651ca211cb691a1204747af863728f6331c9ae906b2922338415882870cca) (ReplayFast.packedGroup 6 0x230e10190a688c317e48e4921f1c4a118497c418183020442289c4c10986144c2b9446191ce1d8c3b2811d0e76277c62d8c6d17d6318c60a87e108c20d6443a8c370bb2354452b8a5d1356260479693e70cc21a2446186410b4604bc19f8387032e063486444619772316c2308bd327ae297c1a6820513ba0caa4efc6d10ec61d9440c811d0e76188c4748c5918c2304c5f487e1158a21d461a8d5119ae2aa48be8ac727ca234496b86a926ee277a563cc1318b231843f08c351aa2335c554835911ce1a9c468936b07a23dfc33089bd0b46166c9ef80c5158e1c543208317290145f661a90f70b9a2e6c9bb8c2493bf304c62c8c610fc230d46a88a5d1422295c530848d176e2ddc59b8b9b13be010c26185130ae6288450a897522fa47729f2c8e91826316463087e1186a354452e898114ae29845f48b77166e230c836936b1406163433085a326c2166c9ef85c909be277c857877f0f420092562cbe9176e318462c8bd11d5e08141f48a5f13ba0cac1998343069603445cd81c7158a4b5a8e4d1c925f14dfe2ec80db24bd4bfe0d589c8a39317e43b187650e76472462d8c6d18c63054a2087e110ea30dc6a885d919ae4bfc5478f2d25da2e5c9bbc66126c14b9e6898a2ca39317e43b18765023a1cec8e4885d18b2318460987e110ea503c61a83591aa2335c55488c70d124b2c96b86611efe34d42d1863d137a031456351c990ba50fa08ec705023917e607a87070bf21edc86681451f2a4e7c8e450dd8ada43728e4c6450f160e72813c8cb118e409c3eb94448bf3472407a87070e0a1e6439d85f910ea4ddc3b5937f00da148c297852927ca31845db92e706b23402973cc6f18ce49e45ff82ed1e1a1a2497392caa7cb4b5c93c90c50b46032c31e8b03172e1a245438d0728b24be2973d2e70c7d4dfe3e68f9522520a8419a8396a6ef21d493c877525f24904291852f26fe4ddc31e537f8c7a1a24a2c8aa71c5a498e42e93b28bf3472407a87070e0a1cec931876b27d24dfc3e6806d0a4614bc6a493e50bf14dfe1d782a1271248841e883f907ee089ca27937f0936004a9f4d3e9076e478c96b5263a39203d438387050e761dd493193e98f9a148c29792d727cb166ca0a8876a4c73bc449d927900de01ac92a83b705423d541a1836f24420e5c1ce80cf07a2052c20e808d10ee1614996926327ca313c62c8c6718de31b46308c131a3e3974765532d8c6e4cb29f2c93b24f2498c5948887150e341c97c939da79a23229c4c3b119614dde344927918ce31bc6308e03154e2aa47168e3d27c94dce530877ea5cf24ec37c861127f5472607a87070f8226f47aa80cd25ad3706a378c6e9517420c320489b951603d4047871503de226c206840f1b824dcc6674dc19952370244dc08f0e2a07bc0fb8a8b0ec603d48e48f95075e226c424853125ce235432052e79f2a13c40f7814d02960e4c973489b81ea4ddc1cf889b0a3a19129bbc14d02960e4c65492e790de1d941128dc11002021416d84f5109a43fa8e4c4c7072e05340a2827f195201c404284f508ce21b42574ca9a5ce32a285bcc15091a30da678c7ff10ad2a2e047871503ee4e7220bc417116503d607a808f08921c52267ca8b118d11266ae81f7198d03d604780f50892133c85b8cf1001a4cbc27c863b23924ad67ca8398a3934c440cf9058899f480413d84cf09f213fc3c881ed00e220540a293111d5133c64aa8cf1147942de22480f5011e1c540fa81f703de1dd457d8955216e003499784f90c6a3e5403891f71d5a4ad49b98b39218a4dda85bc85d12aa33c49cc8a5109f213fc13d81df03da1e449218071102a4c448e44cf1829a4ebc667864727524c4427c84ff00e24e2400749558a02119c3c78559265d133e900827b03be13fc3c882d71029112697c80f5279a49e41bf808f0e76188c38a81f5099e1a24a2c8aa7154a2aa47168d8914c238f49f48c59176e319c6368c61089242dc3cd8f0d0efe1e044148cf10a6a142c22e8954a7d303d4047871503ea1dd40fb92790e763cb486290830b4642ac0658c7b172d133e047871503de07dc07a93e9099e28f49ce93d4a7d307d43ba81ef03ee4f3493c873b280a0f444648aa71b12133c9f48b971e5a032ca09d0830b45133e0a684cf199d4fa62e493e90c8218f40a2807109ea147401f802709a94fa62e484cf0c72420c56193e8a80b07bc0fb93af1e5a217484185a314a2190431e84f5101d4fa663a8d09093a119a9f2cc591826319c6368c6101e63b2c61a86ad189d4f56320863d028a13d403853d198c6394463453af829a333c88d83990c8e420c56181750a421a1a24dc49b010d4eb604787148df70ec4789944e888f1be422386fa81eb03d48ac86210eca023c9d693af20b2052c0cf819d0d863aa4111839927a21c529d7d3ad01ea45643b2808f0e2a07bc11193af033e06743618ead27a30c44a0953c986d64a729c4c19b271141660079058a75b03d4047871503ee4eb29d7d1590c424aca9d6d243273b420c96b538982e602ca9aec0110026003c93485d9143d4d465619242a2b31fdc8ac4ac38cc62b0a310c4ff0fea1e3a07ad2f901ea1a243b1808f0e7618849a88c591826318461a87e11aa2335c55488c711a2239c90f8e2526d60f4433086af0d660ebc653859b029a1bb4a3e9058a6af0fdca3e53518d12))) (q (q (ReplayFast.packedGroup 6 0x3d44d94439841a31bc230811d087207d450e8714958f03142d14439841a31bc230811d143a083421c877518de118465a90f50cde22cc4a090c525f528766ac87cb158d10e61068c6f087211824aac9551d4d10e63df811d087222ec38a83170b464bea21cc7bf023a312a106c461041a239c69094730a8649bc9e2420d823a118421c87b50e2a083450e8e2b078a3a9e0fb8cc720ed38ae3da8cb512ab0aa43da81ef21ea13e4732443988c225546dc8439143a2fa41068955279a1cec5ff83d91d0e2aa45568e3d12be38ac3b58875269d38ae5ff8c6708c2047439d8775176e0bb4415882f0f32157c65a83a121ea10ac217866f0a620d0c1a881a3116613d438a8b9b128207bc18b8611024e03ac51e443992aa118408e8db9087207d49c783cd1ab21c526dcc359078a0c643838d6d83ee331c45d443992aa118408e873b08722a9c5568d8912be35b46ac87c90e0e1f2c43a851322560d0c1ae8245110d35b61068775143a118465a83a121ea19bc4598941218a217c5d48c2317b645445f8443992aa08349e68a1d08c2047439d92f7273a1a2421c8d6d0f3235643e487070f9621d433883cd0a2644ac18f834306ba0594122863f110e137c9b98a889adb28741068775279a118465a90f50cde22cc4a090c510be2f6c7438bf092ab08349e68a1d08c2047439d895518ce2fa47158c6117a20fa43b58ca518264d3c5528a611d4e1e646ac8edd0efe19c42b684df14d750946274955841a2874230811d0e7625543b581f51d4e1e646ac87c90f96144c5358369225529ae9e68a6b154e38b442f8c1f18462f6c6028bc317e2505c3918edd069212d45514d2f8b92221a65ac8bb206a19944a04955841a4f3450e8461023a1cec3ba89551ab21f2c289885f17b62f0c5d48c1f196a33ce7178e3a996b4f346528eb1178525569e68c4b116622ec1d083c51282255453590c51eca2a9c55689d712be33cca35832b10be427c65a4cf3979e2e849468bbe98972bcc6634ac597ce32945e74a6b9dca34ba50ec20d08c2047407a87990f6a35643e487070f964f340a28671077e40d428991291ae244541ce83d1087e4c6c12d894114d60044357863f09be287462c8c611a3e277c3c14a6b8d66190250ed3cd143a2a945308783264d28766dc945893bf2994554420d88c204743df80f5041a26ce38a81f703de331c732907709f243d2106c4610a861efc07a8d230ec61d9408e873b158a217c65a8c4b143a08343f08c210cd621d4669420d8e761d943b18d2319e60c8c2a187bf1032227c08e89df110e21d438a81f7198e22cc45d884921ea142487f84df041a2ecc1a98bfa841b35b45538aa51c5a2984392877f0f0a0a3c13082630f5629ac4d9820d06a6494c5fb4d6da5ee3a1c9b8869517e533ce5d18bd726464852625cc4b12a932d660f866b1ada22ea625ccf30fc22ecc5e68bfb189651ac7618cb5110d33ce7728aa713ae38b46c482f31aa21c94266909f0cd650b2562c4610f7e03d469187630eca1cec62c8be9176e2ffc630940f07b2347c55389d71d863f7250ec8752471277e5438d071d0e4bdc5fb869520f125569038e2f1a5d150e3df86651a35118697c811d0a862b14230835b277d17e628089550eb2191c0b490cc88c3150c2fc8a1d17d231b42308c6724f22edc4ef8aad12be33cc1a1835917fe0e9c76a4cf393be2ab44af8543143a118493c85f917d22edc5628c67023a47244aa871503ee07bc7328a3d09f201c40608143063602cc1d083c301d62ffc5cd82ed07b20d4421549df8a862b1450e846124f217e45f4887518b2319c3eb811d11923a1c46383d117fe1a249d583592392255438a89df03ee07bc1a08ac3249228f2562c543143a31642308c670fae31b42fc927918c21e6c562876b182607d41ad8abf06320e846798a5715362984454877f0c92137c9ef4cf381e64072562c461143a319c6368c610f3631642a187d716ee2bc493c811d0e761dd45db92d7218a4fec6278b9b10ea30d49d5929d153a3c2c64e8e79154e0b8c0ff8957197e16cc06b8a5a8a8728742308c670bf249e408e873b0a861dac0fa8cf3201a1c5456290cc9d730da49df4cf398262fa462c87d717a232945548e3d154a29846368c6126f23b2c3cd8c4f0efe137c75c94248a8728745e88c5908c2319c3eb873b0bf22fa493c8ca5154e275c1f48c6d1c562edca0f820506560d0c1a58b9b023a150a50ec5f908c249e408e873b23ba3cb442e93e50ed607d455f8c1501962e7450e8a2d06aa3004679866927be148c38a4a1d90ea28729f2c85d18b6118463487d71e5a477493c811d0e761dd48628c5127f64fa45438d0727ca231a9fdc60b19214fa65ce85ed172d4f9643a92eca77f07d48588714a6fb03ac01d536b90be308a94ec5c918ea324458151dd88c249e42fc811d0e763cb442e8c5b17d631a45e987d7194a2a9c7168d890e4a08145dc876b277e30549458b9d069e28b22a1c54323931c1c3db912a8a871c542a181f703de13fc7324afb818e0c822a1c715265e07dc27c929c8a7314e42a18a7b1c5a37c24efcafb13be086c9be4a1d98b630546348c370fae2872864c1690c8d429e40785a2958f144c97d4461823a11843d6871503ee17e40f78e6509f201c4562d2d70a270334a0941899b5e28942894181831206024efc1dd15f5) (ReplayFast.packedGroup 6 0x217462d8c51177230dc2ea93fb10de2e5c6a68bd29f074b5c2568833299e3e0c40882cd05ae02243b5811d0e76528484181f3295631e442e8c6918b6314460a8c37276615b42468a5d19ae284454784c3110e01048b54f83a5ae12b407a855510da022c3b5811d2942191c841833f03e63e0c2d054d386fa0c6aa67d4cf0ed612b407a87cf0e7621b442e8c3718b631445dc85d510de2f4c1a68d4d110d533e08e88330eea532e96b90a7a14e4fc60f9900c895b047441980f50e7621bc42e8bd318d2316c62884ad18c64fc43b592d517724cc466b8a8f27f64fa29f8c85d25a620cc42e8c51182a17a43ba84ad18b603d44378bd3023a1ceca558c372766123452e8cd713022a3c6698edb110e19a45ce834901964d1c6004e1d89be3d82256c11d106612b43ba8a7fa5ae4fd4a6794a0895b217407a8833023a1dac2568589295612bc96993f50c82532ca50458ba7e2387404244ad811a13fca6187970f1e09f43db80190b1612b453f54cfa7ea252c32084d10996532a9fac66d210643349fa900ca99704fc8668aeb1a5e4faaa61c4ff15bd226e660829f079d2256201840516b120ce07a88330f8e226c07a88330f8e533a419c763112a304c62c80f510661b0461a848d0d6248e43448765176e21bc5e88e0714ba26046da4833912a2fa43b18c130eca2edc62c80f510664e84a61483390664b5aa5ad4b518b1531e43780f49457244c5154833912a316407a811d17d21d8c6098765176e532c4378bd129a621b461a848d23ae2ffca6b9059293220cc41d94c6a9af200420188e4a9ab12348eb54cb81ea04743b1808b10da5284330866d2995534e07a889518b22fa43b18c130eca2edc49094c397fe21b461a848d10de475c5e8489581ea22543e394d311374b5c07a86b10d821f1c3b1811d2986226c3e189bd21062c542d180c90c3d534e44a94cfa99e4b5aa68c40f275e020aa67c0f5280e533c4898416a99f03d4a0390e51135501e3e189bd028a2a2a872c7f3208f1eb4823489581ea2254798c7bf1bee37e41e58cc6912b03d444a87630eca1cec8724e478fe61eb47988e470f224fc4a0390ed048609f2872c6b10d8231e4872495199ae2542a66c513299753044de8714a9871ac436087f316032c046694895823a03d444a87bf1bee37e466382a90e2922563b1811d01ea225443694c311ca20cc41d94c725ad532632086ff043f06340b1821ea98f1c54a6094c58cc234d42d186ff031a0cfaa61d2d7023a03d44208715123e21b43b194c183ee420c66954bfa13e0cac5e154bb8fe61eb4a5d489581ea21b41e887630eca217462d8bb9182a30dc246886f17a608141a688951c0d52f632085a3032e0cfaa5dd311296f1e44a2dc09f0e29048608f812108a549fe5508801081a49fc38d945aa19313fca5b90c9195551de27f947690970edc425549f8f5e527aa5cc661294152de79d8620a96b3b0c5e854b3984e173c61b51e596d64de45ab47c7a3ca331c3e383bd1bf11c6e31b871aa95b30046288bd3186e52b45ce441590de1052a58cbe317ba36d45ec4415811602343ff841511c952be8778504a95b06c48c054ab90da03d2a54c043036d529e4378bd2a94b071437f54a3881a3e1c04254a18c820cfc2d150479b064922723ce470d8a160a723c7f311ca391c3109046a93f527ca5054638a02518aa50ccc71bed527e03587f31e920a7c6fc451380d6144aa4eccb30661526e895831f018e0df2a4cc4050d8e2392076c86f178500ee076803a9f2f27047cb5497a7be168aa4acaa713ae2d224fdc9fb1a3d330e6568671198622da2f3c5ed0bce3072167c2732441077616781dd0451524633788b2a91f0aa4152824ea90f250445b548181922912a1bccad11753d1e0a28f471b754dc6a1b9370a8ff1e2c0ef547d87a2482aa3dc58709a951de56f9248a8df31442f68b9ca8db4ff4038546ba106166aa29d28b28724a6c91f544184f6077a8dacc69180246d45f5543f82d605b418d543b925a22f422a81c11af950e63059218a4031ec4900542d916e210445d484b84de07ac4255013833e404aa09c2d107314a8e26f863e9b4327741984a2b8cd6368445888b31afa28ac0b392a2a217004c885540f802a033aa02cd4915294f9604c80950dc14f16335859aa4ff3e1c93f8a3d0f663cec280908322494de604c809316be1234261537386de2e6a99cc3b727f9429e8418a8b0c7a13e485341e583ca09c4157532586ea071c22a5323817a39fa900c4f9240132be9d78caf001d4c86280862122b20bd297bd1b700e14aee6dd84f90f2936ee6dd8070a5434164940c14b22362a2a93fcf87250228f292ac7eb092a1c8a929c409080e4162924d0832485481e1389320a3bb144c0385151a3f63d92851c095012e10c279cc00f1e7141e67b28f3725753f767ca8f6587320e5c0a28ea69dab3cdc6dc4eb1a49e0fd490883971d4f09cc0384e2b806e00d43934db9998e490a697c4f90a6132d630193388b5321d42d48b5e989706345bcc1630391287674382ed16f22aa2230d27f171a17bc602443980de4952106d241264a4e3a07ac461041a31bc07a88e725423484635854328e503d6230811d01ea118421c83c51ba6083423084391b722f5462e8c651a4631ac3e88c6f0e761dd45dd8e3b069a217c66b8c29151e34bc85140f58f6a)) (q (ReplayFast.packedGroup 6 0x316c6138c51186e30042e58863270e31c49769381212a26fc5538c1513ae255c2d88493092a21a45e9914f1d86211c5ce8bb9127e0bc2423cb7b16762bd48a78ec31be62e745dc834303ea0bc40258259108e14eaa93c2052a4b27646b18238a99b53348e4552386e2413aa90d3871e82307460c8bf1185230141ec89beaa3f1eb4a8dc70d2a361c3a541c05d150554760fa8e7eaa374d8ca8cd4112a2f027c3ca54cd90c60a0c430938717b6307460c8bf118520f6402c8aa713ae53341b98869227b413c89e54cda70e30745ed85f5299a0d7c82755159f0a1b822fad41717862fc45c68347183a30645f88bc3171a17d4a89cd8d1bb93ef649a86131f7937761a38ddcaa23218c61c42499262160438086f902de2b0c0e4808b01120924a87c85b10b21ecc40b550d90c63172a85c863185154261548070aa0f24cc141836d10ce2274320863d2a12540c92784f90a461474a8355098c32541418d924f09f2148c2be950789e2214442d82cd102d54160578165019d540e18d811f067e065c22754cd984e30a45d48c19171a53345f851b7878646daa80d2ed27cd17e6624890f17f10a0e2fc937105055186741848d0d2a3b641ec8bf6a6e32224a4848cda79a4e0ca3088cd154e51947729370a9ff30a460e88fb17e134be6979174a9fb0d1471954e3924a35846638d26a99f218462d546b98b647264308c1e9fbf24d430981c706f23f7c0458dbe9a9b31a43eb8c708bf30a0c43185f8919b38b46a684cc8bf30a0c8e4811d29f21da43b394e3299e1cec43385f928d60d0c1b68373119951ae08e91c90506223c21c946a9eb307dc7ac8714a8f700fc043947aa9f74f343e88c64a9f31984302859aa3930a0c43191c89fdf30847f78c04a23344645ed533580224cd27f7cc1d1fde30628e4c28310ce4722a5bd24f287e113a897d12f0e454726a5b82830ece0474a6791c929ee4b8a8e4c2830ece0474a678869239253de3b388911112223c21c8ac30c7a53d637c85490a3a16128e4d36d25824722a5bc283299e219c2fc53c19ce21ca28e4c86127c64f022fcc28310d21da43b38051023a224444785f90872472438a81ef1cca13fc27c94b700e20224042943f0182050c6df80f7016552de40a94b6a9e738b46a88c18a9cf0a8c152831ea9c721a414154dd89f2198c31e54d5983a240c611511998462ea45e1911917e1533e3b08282a2f703748bd54cd8d2a4c727eac0cb0c1a3f5490c4da19db603741a58da1146d508e498876d0ede01441bc81c70c2604ac3808dbf0336508a4dfc48d137d532e34a8f7ca7c74f8c5ed54bd981e1f8460b549f98421f846144d4d93ae38b46a64ee197d630545dc8c0129aa2f4a6a6cd5105e526ce5f88c05178653545d4428381ea0a0c4d98d4d29b6527ca5e8c67189e243c7708bfea97b527ca558ee1093135364d98283297a353495e54c58806101444a8011001e004c47e801aa97b26cc14188e701ea1fcc47290c929324b5c08e94bca933239c47293bb29ae526444a8011001e004c52188ff20b126ce14188e7292226caa5cc66b1c4552ae485890d1899126624c8bf6a92340d487a94018f9252424d9c9b30ec64b5c07a82831366239c436811d299a45ac41d94c4a2d752f44724c8da99e52624d9c283257a4b5c14188e701ea0474a5e94b9299e2392141c0f50e7620cc14189b318ce3184646916b0ed6304c4368c6d0f3631643e88c351aa2295c7168a6114f61dfc76584df189e4b5c9acc6610c7945ae1418bb710661dd44d98c8d023a03d439d886d18c231646338c3525ae21bc5e882052662297c4ee93fb173641d606e834b065d259e2ef856d18b21f445bb8b3715e230d46a8848d14ba38b473c8a111cee29ec34b8693098620bc2b4829512ce0b9483a86e0991b0a0c07a88331366536c6278c67191a1dac609856d04564e845ff8c5918c21f445f48b7715e21cec8b594ab186a48e46a8848d14ae297471689ab142239dc53d84c3105215a414a89670f321b843248641117604bc1d09358991b0a0c5db883301ea4e845ff89b317d23184633873b10de29fe62c8bd1296a336499849b3823a29fc3da89b294ff0a0c08e80f529961d6465586410c7a13e453f880b20b2052409f940094ff20cc6468775023a29faa65c11d25ae420ca63c1f72019323608e8eb91919500651e8071279f07b48064c8d823a532c1418c6d1066323407a516b97fe0f4c9e744ad8806101482c4283895a03d414194e322d53cf62aa8504850712b407a883329ba4e8408e94e31c46190431e94e7298e235ca7288ad02ce0f2c87a8715061e3cf427881ef044a0a0c16d9400a9cb22ec6ac870729c953c62d185131ab253be6b588baa9db315ca75cbfd179e3b0c5da54e998aa2fec5e68ec31765539ea7184ad0c82388c08e81f50e2a356445694e582ca0c7a55fc1f5157d538e256811d29c3331ca6fc7cb15e5537625687b5023a26caa6dc665122a388a8b5c8d31c453b8648b8ee0895b12b4419916b0eea431496b54d98ab215542338086a99f022c0448810a2d71dac8b584ad106603d442e8c5b182a21bc4368bd3276630dc52e848d13023cb476d9377173952f633094bca2d712b44198d4d9a9a4b5a853cac30c813e0e5618de10c79353608e90c5214e1dd2256d2d7095a20cc7c187750f9e047407a873b10da) (ReplayFast.packedGroup 6 0x382470f8ddc95731d041768ec3068a27644ed89d71ac6335c4c089f51a4a2ae46e18eea9dc7070c43194e310d24e1c34494ff2a420bbc4308c7118022f4c5dc8ee31c623b0aa90cfc5270e218461b8c5118e226fc60a54ffa58a218461b8c7118022f4c7148b9ca27b3b8461b502f83861a245f8886329fe30a484a8aa7205e4dc443489d7227a550a817c1c310d2309c5f88c290d1253fc84a8aa713ae17d45e18ec317520bbca904e479016248417e87ad205e391aaabc3770ee62272a66c76f2999447e307911eaaab30e44758c32aaa7013490b54db85f6536aaa8c7b52a36553e04f87909d8b21647628852aa9b21845f5554b86f218548c55549973e38245ea5545801e004caa242ef8c2a012c3b98f8b0d9a06740c982eeaa8f003c0098011143d55160088a94aa831f44610553d8f5a4c42a78c5290b0d536e3b78852a7c3348c63349058fa62412989c8bf26254cc6a7094f0a56f19ac9f04d659212359292fc5ef24bd20863a788209c331d8c70c4f1f8ec63c7a2b5c8f70ad54a463a09330a4230dbc9484d819032536a6b0c3b92421354e4c68d529a4f24ac6b08ecd1a4d2ac64978ab11b02351a7a3c32d01c6038495b4ab99d122ae2723caf91c8d28767a38070920b241450e5465917e5192657c14d195d540e1b59502937f174c4df547b804e51ea98ec8ed2639452e2ef914aa06f125481b5423a8463ef20f1c09703c54dfe3a7937ea9070fdca4153e1a7c24f1292fc74f24bd20862f78820a51f1d249474fe791ee3f9a2b5c5cb0ad5432636290c8882b244c20a54c5a98a31daa45c3f72915108e03784229e0b01bc782542780da509a8e5c59923952db63258b6c969b0dfc5a654818c0e5202a7dc5cd1b69528e40594a2a9b71c64a7d439187221d6282dc52f20b53c862e98f209f8b0dfc7e254d79242535aa55c6b129b51266a558498a7bb0d64576527390f24f722ddc5570b7513f604684fca40b166490248e391c649ca8e1c463238501961568064840f32f44b48c9f040e2512a9bc095012e10caa8dc7b50e1d518634b81a90db9081e3ed82070e4950363ec8c9e8fcb1f94975c20b0e492f9634a8efc95f31eb4310471d8f6a546a0e1c71d03860a0c466c7b512aa1c3a38ec86710d2218c57c954103861c74493892911ce54dc1419461279a23345f18ae516562dac60f8c4917f230bc62b940d25d631545e58ee50b962a9c5528aab12ae26ac73b90330b6215ac32c80e301c219040978387071a0e8c1308263158b25b42e0848f12992336a9b82830386218c38e88e71252249c57c9461279a0dccaa08ac5119a413caa28be117ba2ef45f28ba30d2a0814a9e55459dca2a9c55289d714c25512466c2830386218ca9b871d1252249c57c94612a82551c0fa90b91199551e31e93630e2555161b9863d209e137ca748f612a671e647779174a27b275c1b9913d17e12b161b98be7158a2a9c4eb904f29d55186635953319c33174670874117752be6433886903861c74493953710c62be4aa38bec95f3218c0e1871d124e24a447395371f8a2be49898aa7155a255c4af8fb728c22fcc6168b8f2a8a48ac1d08bab25df07d4977546190c654dc0e1871d124e239c4948fc515f24c4c55389571f6e275caa18aad12be4b141419461124e24a45df8bc9170a48ac34a8ba12a9250baa30c95713ae249c49488e72a9a2e54a30954aaa9b377406e903317ed552e4948b8917163b0c5c1954983ea0dc418c92e9915a3bfc87a4fb7a58a30cc5cc92e91f6d2be69628c3918522be459f8b9f1806314c6358bd5016f06c46ee834713b6275c6cb89811cee27d48c08e09085a10c42c780b70d2e0e8c1729514aa8f4b145f08bdd17ce2e1c5de8be50d2a3c1c5a24dcb9b962f2aaa2cbf3185a2f145c783470c5d550e60c8bf1171a37745e155418e3a070c4558cc7050654fe0fb870eaa7b1d0464e471d8386388c0e182830cde19c46ac871caa77216c2a78582aa6f070c49282832a6d54e634a914eaa6f50043df871c9337266c09c4f099e1230620e1c867038542e685c87470e7e2ed285ccc110e822e9a853d0fb03ea096412a82f904511a1e5f28bed17c6548c5de8ba307be1d1c85c8d1e83870a0c0e1836d0d0e24d47de889d0c1e429c92786630c7a4d8c291870ca14f0c6418d81f72a0a429aa96cc1f183230a45c68bc327c630145d4909f091a3682343c28303860db44318687258254dc62d8c7125da35344638aa71c5a3f4c634904f2a5a2ee2a9bc28303861a1c430934b86da218c9608c1f183a30646148c230d2a1f5c4638aa71c5a4d2ca83c869274553ce0fa938ea697413ca968ba8a1f707bc87d48478fae1cfca7946878506070c1b688632a0e46dc4de86870a561c320e1c283108e4d2c5f58c5b186e30044318c710386353439a8e87154e275c7e995359bba3b0c5ce8bb92a670dcc82741c3980230dc62d8931038621a4a948c1517a62e74a918425177154c630994cca69721a49a5552f974654b63a08e3aa6970a0c423886326961cd44308c1f2a4644629a5c863050624c40e188692a52548c9a589b390d2548c4308c1f13663062a95c7990a7554a6309837311392de637f8b790c7d53361bd889c9be719043238ac326c61f0c38641c39262183c2c0889d0e021be412481c3158633bc4de82a310b5211e14194cd17d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d046c6c2ed1e1934fe6018c7118d631945ea8bbb269a360452ac74125222954702433d927e2ce469f8bf717920f7c592833c9a7f1a54a328aa712ae24fc34a92c5274634fc70493c7171124fe49f83731dd64b8c4308c1f1fde308a6bcd3e110f201a422488691af21d8457c93070f5a456438781ef03ee36347ee8f9500e20e5420e8ead010603046574d8d88f613e423a852b1a922a145218a731472287c4fe83df137d35e643c80691672112443493e127464cbc7ee83d12786370c1a1833d1b1a2fc46118c2917522e3434a922b1af227c219ecc53067a2e4c6d393129b1b172c69f8d8d17f231745ca86951cd936366c68861180136369e38c6b173e2eec06e8205245636341984dc39f2a3f74894831b03ee54146dd807104f205cc060841d1b8619129e1c37326e14cbe3db84f928224cbc72c93c3139a191c0a69398a78f172c34a8e6d10c22e729b8cf9522520c6c0fb80c700e134fe2e5893f1a7e195c6008d4d25da4dc4553895721a25404aac8b9ca3831edc6dd4449a9220eec8e094a310d23344455866f0ce2331c22480ad2252053491088971ae209ac9e3871099a30eec6ae8d590f921f2c0a28dbb1ae2445413a8cd10839528e3da844928d71c54047870ea34f1cfc8d35401a23609fa9f0d38729c64e0a9d2c3db05ca10c2737c6951cdd4dc663892ed1cdd4d2e2498722a60f1d848494fb790d23eda968c82b1c6e10ca8e0c911206b40d48a7d40123f145060d686dca23306a436f4e5b8fa215b4079873f1cb5429e172882aa05f00dc01980352265406e5ac82f5881e0bd2662d01b029a331217ac14b1d52022436394d10a020bd280dc80b04f2528c28087969c3b232c46383d10f9e3e1a6e1c50104f6020a697c60f1b852b160e186b30d5e21a41b689350d621d84697889d2a3e1bb43748ac505fa114c16c8858958b205c5624bd78b9a30424d9c6131b7d1a1e0e186b113662f8c5ed8bd717da2b945f5868710d21a245ee8bd711de2f9c3eb88c7154e255ca7d8bd90ece2ef48688b8706e6387278fc34513893876716904f2a5d1a1e0e186b117da2b945f588ef0d5e1d84697886917b2547c3434d2f8eda35b24d9cae5136651aa572c927292126ce43489b303861a2469786b10e6a406c55389d715ca38745644ee38ed23a8a70ec73520362a9c4ab89d729f621849d18c01182a1d9ca9a4ae5984e550c88c837315c926ce0e186af0ec221a46b689b32a4644f26b6c9310c1e160444e9139242d34be0e186b126d92ce61b88ae58ed2413a05bc387025e1912034c06915ca31bc61a8c59184a2fa463a80b7167240dc9d580f5189e4b5c69183c5119a319c63094591d062a9c5528c1313ae255c7168a61206634bc1ac93dd063207dc66388bb27be1e6470e4d2f98b216c42498b7715e22f441f48e09252233741958b9b176e0d0c02590a6967331bc627921f11ee4f82572c0b700d2259a55cc369209d29fe3b5904e92cf4e8496b40b780d22fa405b8bff18de03d462c8c2528e60f649d2886118da52444a088478f7e1c3c78f8d6c85df0f646128c5916ee2bc45e894b5229e3d1c5db8b9b0686012c164c1f521f60b220c9c7b512aa233408e8714816f01a45ff8c75184a064c6368f3110de313c633890f186a2fa462c8b3716ee2f4405b873b050604743448aa105622ae45db876b18263da4a70896718c21ed469740b797d22f441e9890f186a2cdc57888cd18c2211c5db82ef016e2e6a423cc590e8229fa177c90f18b208ac0fa836f21f60b240258c130e7e259a164c25904aa0b24114425183620d1c6ee89d32301064e968806984a201a460f93b9299d01a69dc8ae510d24ee443181932582070c3448847186e309c6288af516f631c46348d4d17a64f5c2e588c7137e40dc5538c1512ae38b40348e090b62038c0708b9d0926335417787250e822ee2423d2c310c6064c43093b9258230746148c2317864d2c4ae8767154e211c6024ae5aa9a2f6a0c9c86903252b264308c368327070c43181930d9a15342ad8b41158b107c3b0893306da21443e094b71379064e499836d0386067c0c9844f0786493c3b089bd0e1a11ec9b1852b210d17e68308ee684a3070c3448ac91656312460f8ae516d630bc5f18bf90b962ce462b85f910c6317443083d9212a316c5538aab155a275c4ab8e7712be40cc2d8856b0cb221a45e580e301c209445d883452376454c19583a304022b1259ccc1f29c6533a564cb3910d22f745ed8be10b962f5c5a78ac903861a245de8ee317ce243c4318bed0fae0f7c4678aa712ae38b48198e09296216c45c3849509260bbc66e8ba30e821c92771cbdb29c6553259cc869205e3b8c431938303861a24a7f8b3918722fcc5e29027154e275c761825117552ce681788631dc6070c34491c11672314c5fb8bc9189a2ebc19e94fc967347040e1902f1dc6218ca7f8fc527061a242e59371119a53ac6709027137e40dc5538aab155a275c4ab8e2d1cee257c17994e9206616c47cf80d10006124ca90930706e6185487d9141017a031caad8b38a2830c6c09383cd2281556e6ac8ef8aa432e949488bbea60f2c947a39306a9d731aca758e31204d47068178ee310c653fc128c37103862d049b881f521f608a412891c1063153fe771886303861a2449f94ff2a4255661b98eeb8c2a370e3b3889c9a4b) (ReplayFast.packedGroup 6 0x2efc8688b88873719941cd42cd840a1f5c81441c381d2070c1668ac50d0d0b3607481c3059a0ebc1b6831b12620db421283f507f20ebc7ae8c5503de07dca828ac3098e19149b19306884b0ebc653844f038e541220fc5790d5e2164181844115861bfa19ec0650c790bfe13c8eec85f744b432042cd81d2070c498876110d20b3435786b305f60bfc20f833d23320b2c1688d9f10a61f0c6dd433d867a0514a8289bd1e0a01c42bf8a991b3d0cf61cc839f1f2a0b1c6cf42ff81d20cf40e142fb838603a443489310ec254c40279200859b21a40e1876101d224c416682fb011a15e420e833d05fe199c56189bd0a9e0a6ca4242ff8dfe312c32042fb81d2070c16682ff10d2444c17d833d083e10943318667158637ec75244259262333c212944503de07dc3094815999e09d41358613a7aa0212212cf95077215fc8ce441f812249a4aa3809b23b227fc2128f38867b1d84498952885f703a43b089312a62013c95782fb1b3e0cf43338f4a867b0bec3b089bd00e2536c0f98b5104a50bfe49893070f5a4d8c9908d41090215fc37c861316f10b363b080e9029637ca0e1c2ff10d203a4343836d126a070c35986af0d124ee462a804f00fa4804166931f10c254b2166c33d083e0b34165931108aa071486642cd889e11340e282cd058e43343c8441f883e2054588844c867b493c1e084f90f6e399217fc0e9067a24d417f86b310d2303c62a948b0d661abc3449489001e00449349547013647644ff801b1bda28d262acfbd06f2071c3098dbf0ed201424d9c379038e26ca607c0e9067a24d499791fb1eba0db4778948b03ee497418d807102d6115219ec0e9067a0bfc33186370d661abca7f8f952826003a38bc273219a1e5219ec2ff0d1203a41cd873510d20cf46618fdf279a409c5538aa91672255c7168e3d1cb21c5c9a484cd181e1e6c7028bb1175253ec5d34c0f98423154a7d8c0e9fbf317460b8a3998d61cfc9aa433d90d203a417f86b3265e0cf431d8fdd083a105e7ca94128737249c8a788b685ff0e6c0748417126a21a4870866315860bfc0288fdf14710bfe1bb876905fe07cc7de804f04b14386320863d028a4d8c7f7888f29e93fbea68870d19db148c0384a3986da01f47f74449a1c21dfa1cdc0e9082e24d4997839b0eb2120422484ff0b0a1bfc37c81c5111e534403844498eb2333c9cc84490c7d0e6e99786671586433413993a9279618e41cd441790d253a4074841729da28e400b814d275e333c323841d0cc602342824a3981d253fc31e9363147200640f794f719d928e6074841710d253a4a7694ff0e6a53f451c54ff81d2198c3338ac31d4b07dc75254fda62a4f54a7b94d099871cd461b8c5b18e231a460a8c0118c6330c5e954ed81d253ac20e93110f724d42a75d32f1fb92a1639f8ac8947328d450f801b13fa2a5c5428a3914e6330e246873f198553a6074808b029619043238663158644b49b1819116c2534638982ab0e19040e9e68102a99f30dc62d8c15173a2ee42128bd29bff07dc18f4417924e19946ff841713820efc8fc852919c61bfc37c93ff0c2607229a0c04b09064dea574cae9165e2dbc4e440e990ce03a220dc41b268152de5f08bf717923b0c5d7545597d630045dc8ec317a5511605681452827504c1ce540590b6214416683068ce319c46be53e1937a1c329bdc4db09b214942c3534da9da2f9a97bcbf1171a0d1c5e152018ed20dc4164430b807a0c2a72cd0b918ae2ec43a68c0c99870f7c5644b718f3222b45b84ac9a6f637c2467c8bb0a6247e223ac8cf288a233c77e9454872b330c20b433d9cb2112432240e981d20cf49dc92c3186d03a619e887900d24ee47ae83af06da07bc0fb8ac90ec221a44998863291603a42638dc3029a1f046c3870d10a211d4043881681d307dc0f78af9260e1eb41ca920110c22a540749544a40329440748b589593218c19e836d10f201a41d7831b1eba07dc77893b925824bdc5649201183d2b2619e93b910f201a47788f5d03de07dc1b683af06364bdc263814d10c24b0462d8c2718a22bd463892ed16f631a46318bb914a2172c81b8ac90e82115c7e98cdd19394bde1d7932f1eca01c440783f907ee05cc91a92af96b22184aa2523589fe1912900cc1d184630845d48c290e821a5464e8869213d2b2691a8efc88930514866433d867a30645648879089201a21cac475072a3f7269fcd3f18b9233e9e688ce871f09ec97b92af0fea00440a5839d24023e52074c14d011603a49a6831724423ab41c7534d829a02cc7b58cae81d302f407480b2a5ef1fdc13c92aea43b0dc43b9830a859f0eec9a682cf1e6e0214041921c871f053492193af0c8e0e3c27c92f6a78f223418c534d998e35743dd8a1c867b218c19e53458f823bba52ac7d114a94b9696e8c5a9b4f01b46d352dd98d2305472d8c629b4f01ac3e64d7983de510219ec87900d211246bc833d0ec221a49718da7003207bc677806d273e0ee40a28dbb073209d420e808b0a0a4b726d3d2e31b4e370a971c06b03ee33ba6e1cf9500e205142634da78f821c346d38dc29fdf3e54894831b03ee54142634da78f82369a6e1c51f08ea14aca024da78e1a147c23a852b1a924d1249fc57d09ad0cf66bc93e110f201a42248869127e2ce49728d3f067a30745f88c2318422ea461386950f36)) (q (ReplayFast.packedGroup 6 0x19ac91c8c35091a03cc52e8a11097611a4669406790da019a058c30103e20962033c86310d60bdc841866b0162047414192e32472217462d8c6918a230dc96e873d0f3251240fb80668163218c17b866b0cd2420c08e886b01620fec1d881cd16223c141cb8599053a26d43ba8710839b0fec4198921060623943ff85832712216a058c2f70cd2420c33688631286164c2cc8f951e0a44f47aa831b081e102c05881f1039a0144a3c494390c6047443589431066501ca6087109287218c17b90830cd619a44358943192e102c7ca8c7d2472534439d8887151e335c9314c97823a21ac47293af1f2a0e5c135826f29b2204217bc86d10d6218c17b8833023a190431e8ce91c8624844378a1f8162287c8e58a312832325c2cf843b060a110430f80510245390e674886b10c60bdc4198e6f023a190431e8a1f1bf7472c9fc8a310a3e022c2a4859f0c3e4b8c5218071060e050c42a870b1f9133a6435886305ee27f6419811d0c82051450f931528ae26f446dc1ed0e1d0bde4368e6f023a190431e886b10c6236c17b89fd143e472c28f859f0c3e3396927923e93fb0fec6678145029643bc4fe801109e245ba46dce6f023a18f44318ce5128633a450f941911b6390a674c86b19ca218c737811d0c7a19046678145029643bc4fe801109e201c466992af03da1c3c3cc885d1fbd3396431811d0c8218f44358ce9050637ec8e590a50c3e147c7bb8143268607bc6724f779ab201c445d82a90e1d33a608e94b90c8218f40a2839311ae482a1c9c39319d222ea737c86d023a18f40468a31143f218c66942f7922e52e208ec8630d8a1b1c3588a1f1456047433686690b060bdc9dd8121159b26f412142f78d621b1408e86690b06420c3368a1f10c621ac3638833159a0bdc82c4acd943e21ac43188330d621b1408e86690b06420c3368a2b159a0bde40082f7137a2152566c6c70d8a4aca08eca1f14561ac436386c510c62b340908a1f14561ac44318acd2776239c08e86c510024c5c17e84031cde4abc4de91bd0b452b3608e8a1f0d621b1c36286c110d6218c4198f7720b24cbc8e592a508fe160c9cc89bd0e162b329ced31725654e6e43791d89eef287c43588631066047451586c10d6248e436386c50d1237ec8e592a508fe160c42e93e718b630545ac89810e864e6454889bd0e16221c0b38f76a733200446a88509bf7168c2cd93df0c3e03247f7411d943e28ac35886c70d8a218c6fd811d02434d54550411d943e28ac35888631bf64eec47386c50d8221ac98b811d02414d56a15910a82430fec43182fd0b46166c090861e9bf7218c50f886b106637ea997c5a30b36187c06493e0a62f200449082fd1d8937ee46e88d5143e1ac43628fd910a21f044de81451bf61b140a281710c8a504c8ce85049d27004413a9317072d287e43186c10d6248e44358689143e1924335945d26222a5e42e8c5b186e30542468e92943f218c36086b110d6287c990945d265e11a48e5811d0b3e2a5c30f5349a49e540a54bd3112472290c72c885d2891290e1b7904e943f1ac436286c110d6218c990945d265e0474802847708fe4a946a4814500e227f40f6931716221c3a4feca350036290c54b8a1f13fa29443cd8e5aa62331846338c6d0f364c42997c8630d821ac4669532191aa263224cc49927354c466098c3518c2313c6338e5b18b14b966348bb91c0a3002957c705011d490e31e808d011228c4a505221922a52e271bce3722a53a4e6348c51186e3a4c60a51c9818a44f25bccb79002544f67aa83b7053a0e72870cc6921c22ff26dfd13d1b7d4486890937aa33b1b143638012a29f1b144049476a27b07340b5816f0b3d44b605f85a0a1c32e645e78c4d18662f9c816d51316b93f7e62892e5186d3a961b893389cdf3b1442b808f0b06168c28e93de9cd344f462d4dfb9cd2168a6f9c0b5021d37b62468205069603748f68e069b9f2f745ed8bbd21a22e1a212c42517e134fe4038796996302246584cc398020f7c5e94cb1a8020e7a651c865073525664ac8c2298bf373c60c4c5584e61ecc3c84c0f84de0e725fdc77f13be23225d9cc19183a2fc445c8bc296f3129c6514a99811a022c877863c92b31f4c610480da05a314a343c3df2051134e34a89591cdd0e6e43181c2861f52f460642db92621dbca9841c390ce040e07481c302061a1c49a82da820703a4081893503860b6e1b68d2e849324d430795571f7a554a081c0e90386183c08189310eda22746b695290d5e0922081c86905b620340e180e907360c3c6d381031f2a1f3475282a12441040e07481c3167221a416d880d07362d4408187350ece0f44307857b08f6134c2418a98861f1d9c1874b518e6a34fa54cd3cd273a2a9c7168861183e427c395480d81d24cbc54c87b9158636ec13c878b27fe107216dc869167203a40e1860f0ece0e6c39a94eb101a040c1878b110af611ec26e804d05b634fa588cf9519621f32187c70f0e1a07bc0fb847b1b850b6e9e6876701d2183c9e1837300da01bc331857b08f643ec1878fef0e1a134c112863d0f323d9c3449489118e0b6c5528aa904b6298471e8b51162247225a8c78118bd2c463c08bfb17662b163a08e0482071cd462d8c7118d230045dc8bd318c6040c717929095334c449d4841d15861acc9214613977e23e45e7442597e6) (ReplayFast.packedGroup 6 0x38b494841cb90c61b041518c35189e2a84033847d0d8e1a24206929d27f6144c1d88b9b0396168c05a886f17a20c9c21e8bff075e0a941cb443d83620d1c8c0432792c2263a151c06708fa1b0434488630546420c335929d27f621bc19394d0876318dc334908300ce44f48e483b7282616541d8441f9ed602ca1d8c6c70d8a4674008947a8723132c7d842a380ce11f436086891296168c63d860b0a26087c15193df10de3fbc193c73b0ed62e5c543899705eb217461b8b9d1eb62f4a151c21f0d8e019c4a5860b08fa144c0e586c505460fec1d7839725660a9616388d508a10a8e43586c118f6087c033894b0c1611f42d180b510de217491e8c3718b62e7460094ad19123664832421f80ce11f499841cd834e3e120a4c49f08cd04763878855058e027a033c863039a087c435811d0506019c15181490cda420c866953e82931d6431e864109f204fc0a48071219a236c51e42a380ce0a8c65588092986420a151c06710c60734435905910da12bc57582a30cda420c8669402854721ac08e821f0506019c43181cd20b2202c79f86410762528210fc1cd023a019c4319249198a453c09082f520b1073608e806710d6218c0e688e72972087c3f988e52192411ca4c828329ba0e443308d351b920a8a10fc11d039a239ca5c806710c64af49c986611a6a32ac31e94c509f223942c2880b0dfe454410f42a38f5a162c19341cd80ce04740e686610eb234d443582a505060a8c33082a500ce047431e84f90eb232ac69a94a1083e202c1d8441f80ce1984655811d0eb24884431800f1f990ec62c590cd0e16050c7e442a580ce047431e84f924923f743dc8e3485473e0c0a487b911b6020a126cc151a7a30da0e6c11d00ce21ac43181cd0fe620cc12682a30f5a2be484992e31e7e1c3c3c88fb31516162c04f42a381160ec433690830cd23cec80a858310aa0a6c15282a31972392c04143b18eb218f432084f9027e3cec9f54327aa9e1c3a126c067023a43920e6c86d10d6047442e824d0506019c4319239119a21bc5e981cd182a31a4628856d18b630dc24689b51d323a845048a0f19f62a3c3938327110d093608e8067249233148a781212035073623494c10e25048633587bd28a1047603388630d8a1b1c35881cd076204740908067023a218c0e683b128ba1ac43638cc51c8d04760e686b10d8a21ac431811d154209346338833262d0936431811d182621ac62c86c1186a12340338aa110161ac462792390d12093208ec067039a0ec443186b110d61b1c362811d10664e721d8c9171f390a16066935a839b1ac40338863039a239c9dd866b116212620e6c8630d821ac491c868900ce21ac1428833039a304c93f8c59186a2ffc5f48db50f5a3a8c51b886f176e2774a5a41cd80ce0a144358863106628ac36081cd10ba1eb475182f798b630dc4378ee0839b1b1c36281cc850b218c36086b1247221ac3448067023a304c5508c4f18b230d4633880b091a093639f856d049a12ec2348b00849b399c504411d90c61b0435892390d1221ac990811d0c922a5a08ec86b10c61b04358923926424e9c08e87430d12334c234885d27ce425c74c41cd998a4aca08ec85d1829019e436811d00ce239c435824d039a0a14330863d1a6a535c17b8283083d0bdea6b86610c7a34d41fd814b11ca43bc3ff8f3d002201bc7884285823a0934330806711ce10f40e6c11d049a198431e806711ce52e44358863272607341428579050628c48b588370e190936431886b023a019c47394b9257a4eec12683b105ed093608e806711ce52e443193bb257a21ac12682f785060bdc33690830cd20c0c4de953a85ef21ac08e828300ce239ca5c8863277621bc95e863d143e1902126c8e72972218c9dd92bd29ae0fec47287ff25024d52033c86d00ce0bdc491811d0cc218f469a886b10c6204441994d7049a107e20f87ff27f2087ca6494a10afe20fc09f840500e20f04228441f9246198431e916b11ca107c51849e38c0e438a126c3fb028a09347f7481180ce047417b89230cc210f631e8d3510d63234408833f2942147ca0c8a31249e152418d843d0dfd26d639e87431821204649186610c7a0fec4728555102220548b642f7823a019c330863d09be34d4097922110d6218c17b8c1318c231646368c3517fe1124633891f039a0a14437857917d22f4451883a707a645ac1c3880113c6087c4eb86fd1bba181c5cd44498fa21e6c22480f285ef047403386610c7a488443589b505064ddc17b81cd0afe15e4518851325c601c2588c7431aa126d608e8067244221ac142937705ef217417b4943891a3b6a17bcc5b182a300461b93b3173a1d0c66b8a8f20c90a1669a814b0cc218f448f81cd0afe15e428290ef081a0a120e6c91f1a6a198498086ff0c0e312a033c86d039a218c033886b18b2304c08e8c35262220cc17b892110de2f441d88943210619a418183c12a7648fc1558b9b136a37b45db49438c7a190466991cb0a3e167c9a4861e8763218c49094d707f623943ff92a085ef21ac4318067039a4c4441982f70762250a4fecbd1296a37749b98bb692870474431863d0c82334c9218dfa85ef019c431886b039a4c4441982f707634b8c84142f780ce218c43581cd13fa4c420e6c067023a21ac43194b9122621b46098c5918ce1cfc6308c4f0ada))) (q (q (ReplayFast.packedGroup 6 0x454a5bac36f14fd2c3e5cd8b77166e2c045db82ed22ca20bc29b807896031d5c5214af997fe2f441a18345176e190e3ab904e82432a8434480672922250437286ad0d5e1acc57c8f63154e2aa44eb8d891c7a4c9c42f8bf117863064aa28bdb0692550c44385d9180a1d54a9987550fa63c3470282dd0c8607d40904af980ce4bea575c067206a25043728cd09543019c4c6866b12821bac94192b7152f11fc95292af028a3dda033c86300cd28d61a38b9a8f671ecc58788529457004c99a4a1f8eae3a8a4fec17b02ae42024dac1f319dd20ce3d087a312d919be009800f002228d203cc2ed04024204218406780ce4b5ca5588630cde218c9d080791e6212623e3c7630b051d66241873b0e711c7e82c9267221501e64318078815b4e7c056407990da01e2362cbf9181a46a45d845e78bce2e342f08b92872b07e48df8430854706c416e8430850752dc624407980ce01e496b41179242045a03cc079072a0a0c401819285070e5403c86c510d60a0c1519550872b19bc3628079072a36e446b8f368d8f31a4360c73d0e491a4e0ec82288cdf019c96b443d86b6413a03cc06725ae4e84437807887b745945ba42fb853a09fa03cc86b00ce01e403482fb0f8e319a17dc86b00ce01e40348bd117fe0a8c36282fb07b60d0c1a3834517362edc1dd933b017a0c640f881e7198e32a21edc6c5054621ac03c806700d20bec61a8c5917a22ffc6308c4f18ea0f6c4c88a5725222edc1dd843c8b6b1f4417587e51f0a327c414879d19790f6e299806700d231645ff8c35189e31d453083bb07b628cc51b8cd713324a445db843d83ea2b5c18c80b506de10f45cd43db8776019c62c8bff189e12541ed8741176e07d456b8319016a0dbc5cd950501ba10f46b885b5131e0f4438f949c87b71f441bf8bff16ee2cdc31183db13b238f466b82eb19761f949a58daf00f6286c4e391171b8d0f6e1dd87d117fe40d41ed8ccd06562e6c1028bb7086b07d41b7831887b72ddc59b862307a20f6c9058d7116e236bc12d814d1aba286c6e38cc708ae10d217dc2fb20b101e603c885f00ce3cc4611407980ce4c9c435806718ea19bc3ac885f10322b545ad8b1b183a307c5ed8bf1178631fc3e8832700f21a4c419466f80ce19bc3ac42eb85d61e7c415466f903221ac03386c7077621ac0338c7518fa221c5478a9119ae365c42f83bb183a307c5f88bc31976427c0fa86c085f7052c20782fb0cde19024b0c037006616d458f4811905e20b439d874d0f321c34609870f08f607dc40848378f3e0ba441546c195ae0c6405a836f087a2e32151c86305461b045274811998e45d2360c86d0546019c3ac42a380ce0a8c96b469798921cf4626467199de07cc03844958d2e45e2158c34919010a8e15885a710d6019c15188368563019c15893a117e10ac643586c505460a0c1588801122626d416588530ce2388a158c067054621ac3628283183a0ac434988cd00ce308c6128c7f17b6307c58d8b5b15aa169c63a8c210fa203b4193c349110e2a3c5438cd719664d2c72042a38d8a0eec1518327198d0ac603386c1092a21ac0338c1f184a169c63a82b108423cc44378960892b019c24a86c190222fc224ac86b00ce307c2d38c75184a1b1420689b518fe308c6628c210fa239e4249849508421b041dd888710de31f24dac801122623924b3c3a31979039601980e492c3306463f883317b523563da93ad2a3520de42f806890672fc45ad8ad51786505c1a48887150e32cc4cb832b065a082407080e314b616c2408c06712cd1ef65c18d2517411b1643186c48eb3217c60c46c790be31fa362c06725ae2354a4846c196b62b5463a8a8f150e335c4cb8cbb0b66337407646b1a5b6308a25dc9b5181a1d2462b421f9892307460594fb185907b65f489fd17fd072e02591c48243085c025825280cf019c23e85130242019c0a7c9bd1d1d048609090c500cd0486033847d0396087c09090830cd621ac0a780c503da12ea2c5c06520c507b6662914f195d053e10f812110d6420c0f684ba8243087c0e58cab0eb218f432084f90a262b1c038814f024252849e780828243072c431814b02424e2a0a7c089198a053a10fc1cb043e162c31a90830cda4fd4866900d1016545a2c5c21f0396144c2d193df09f2531c038421f843e1b1c36281cb10c633149598aa0843f072c3359157043e4f7c27c8513195a45d210fc8d50729072e03388630396239c4c6945d257a1984301863d0df215d45188cb48397019c862806708fa087c0e5851310d60a0c7f794d1210618f225dc28329a10ec63aa94d0854b0b74157421f8396019c431847d25fa21ac289836510de07b431e83b109be31846338c5918da2f443cd82a51fdd07b6033847d210619a40fb83b7043e0c9c0f68f551d26004c2ca947a8763072c033847d0a260d9443592fd0c7a19042d1814b076201bc1db832703da52ba1d8c80f0a460ec424dc1ef0e290ec69ea917686cb19ac6ac8d5c864f1034a3442a3902a46920f6c08d00ce11f424d94d103da09bc3b58364843f103c0a5911a8397019c43186c108fa0a8c6308c6703964fec5cd821f210630d443794d117a21dac3aa80dd176e31649488205069647b210fc06708fa144c4318c6118ce168c10f93df18da21ac26f886f1fde1e6c62c8bd1054b1dac7b08bb714c6) (ReplayFast.packedGroup 6 0x34f650489971e4134c60fb80709a5334945ea4ce98f7e3a3a245c48709163282673c64f22812cb691c92931659334689f8c24998b31346248e6318a519463288c4518a2192c61343bd916a22cc1de8ecc996b44d490c8065246d32be89b80cb115e43d4655c4790b4932a6215842d05c24bfa64cc19d0d91325e24f847109ad1b360388d591ddd1b2636480670d99323629786809913319c62c8cbb18c1320603380f496d31dac5b44c7b924234a2114c2d704512da61ba904e961f0b841ea90ba95f31d543864aeb88fa2c523c1cb39141a1e0c550c36d1efd28363b388258c1238423c1c8690eb201443b9c0cd06e61834834812c8eb32194433944c8c03249400445ad868a08146738e3a8a1f1b4461c8f8f2295134e1e28929116911d649388b5116619e487a43658ee6548a190cbd518062e7c1a381b101ba1b44a718c6b27060d9423a8bed1bba09444eb80b513ea48ac2168bbb07420dc40fa832088eb538c6358b9f03620eec651866b131a22ec23a848906e222645dd90a5245602d44fa89930219122618d9129019a0aac038447599460eec33588bb29c6169c291852d0f7618f42cd86890c122194506436587a2408c6b88ca3028a0d9217cc6d10b4e311c7c7864d1cd90bbe866871503ee07bc732852100e10b7e34f868f17ba17c45f0425582e235620afc15f154e4bec9e68ca52761057e9788e2d10be4a445d4407980ce01e493c815f18de319c47b88f9189e085e5588bfe82bf019c03c927911ce3484937412196d24caa03cc68900ce01e40908c6118de2f446368c670fa6380c5588aa7189e38b40af8c25042e1cec12a8c750bc6177c36186bf1736304c82c887118b24a445db82f905dd095610b8c2500ce31bc633868918c2380c5538e2d12ae2ac45e8825505bd0bbe300804b06ea4dec12b848303f21caa16fc73b18ce304c3a68ab9176d085e612806718de319c3448c611c062a9c7168ab1189e2f4410b85c918ea178c2ef86bf1736304c43880f518b24a446f89341176d085e0338c6f18ce1a246308e03155639dc5548e3d154e38b44ab8ab10fa62f4410b8c1304ab0f1412a8c592522374c5db425597a21a24033875510e22d0461a948d0b6243442418b9b0e720dac5ba90fb0441085e6278c670ada38e4414864903671e641e288ba82bf019c6378c670d1231847018aa712ae31b45588c4f0842163433582550b92085c177873b0b92019c6378c670d1231847018aab1cee2aa471e8aa514c22a9c4eb8c4f0fa62ddc578862318261cfc2b68c590db21b7c0af8475105a21c45a08c350c3e523407d84d3091206cc16f82b3134a32f4287878289a705e41f880e30d9a0ccc2ab81f90e7112266098b370d12019c61a861f01f6170c29984890d9a151c26f9086842f17242c6806718de380c5558e77155238f455389570fa62ddc5788623042e15b460982ef8be6182c1778c3484ab19ac03393c5214a4adc95292c902ca356210bc7590db10486090936b024201e42698c68824301e434482550d5a048455892d68243019c0908c7118c6380c5538957042d095612a807910be16b439d874b15722ea22d6c25500ce01e442f8c290d1230847018aab1cee2aa471e8aa71b1225645ad8ad5183a188c4128c050b5a221c63a86c30d7e21c4aa280f5183e32740fc909f05f234c22d6cbc306860d3453f8ba884ab1a2403385ad18e2318c5e98c511c062a9c5548aab1b1238f473b82550e7a1d2c3a48c5b1772305450cc47d1d1509560338c710fa62bd45bd858d0c46209460a847d27f62e742f68254904b17a42b68e4f0eb320a436f815f08e9197e438861e8b5b01e4269c66b078a4cc445d9005254a3564385831f028a4f7a23ac79d0f3e197a177ce09173509561a78886824324bc3328f9680f31a24033807901ea04846308c6f17a231b46338c5908ea2a9c4ab8e2d25222edc12a873f18261b9435686af218a30d461290d11736184402592170dde524212ac0670d1231bc23a8aa71c5a275c6308c5917fe370407a8ac90dca1ab4332934f186a431492a849319a20bbc5f441218242019c03c80f504aa31c46318bd31802316c6f183df06921cf45538ac91546275c2e492d71fca16b461b86ad18a2384464c425584aa1cf43a48c0d09a6431497844d380ce25044c692f084ab1a2437286ad10be09549e68475154e2aa44eb8e2d1c7a436c5508ad517e22f0c60f8c1907be0d249a592551e8d09560338c5d187230a46c08a19218a305a03cc07918ce04866348aa126d501e6344806700f231c46368bd31802519455389571b120484356885f184e085e9bb82f482430d240338c7107be318c3e9902903f221c4628834918e22d0461b935f291a134c3ac888680f31a240338aa115d6048410b8b3716ee30946308c6f17a237045ff87d31ec62a9c5528aa9155a275c4ab8a611c7a257ca4889410da21ab461a90d117362be4814832d01c62c045db82ed22ca204403c88250a6a1dfa10bc1210e76019c55086890e961d2437286ad0d5e1acc42f888118522fc45e18c191c522e34aa28ba9180a085c02581f506de0952372c06712825242090c0670d1204846308c6f17a237045ff8be90fa63d8c5538aa9155a275c4ab8e3d12be52444a086e50da21ab461a8b4917362be44e2832d01c62c3c2d8917d18262dd45db8e051bae)) (q (ReplayFast.packedGroup 6 0x352c3b095231baa21845ac4dd58ec224943df870d0902149403794049a97218c01e80130022003c0138d4b1e7221a48ec88651baa1db4aa3913f01361cec10292710d96004c008800f091a1c9c52e8981246627840e18fd51bda27fa6eace331baa551a719c0130022003c1b68933113a12845ac860910c22a526eac03d0026004400780271a96219c934836d12662274432809b24e23ce443491d90d961d1c2468dd514ba260491989e10386183430289ff2996442a6a5c76f1a9528f63078a3c9617218c93846e788fa1362365c6cb0dce38cc58548b18cea22c2373ce3313fe1b9c2e480130022003c0138afd0253032c0944e339c6628ac007801100261724365886724d200fc01385db0bae551c51e910a9c6738ccaa386cb00260044007802710d22194431886723b2026c9389269091a174c2ed910b13fe26cc04888f907be3b62719c6cb141a1b9a684c9d713ea10c2373c6cb0b920044009800f007e009c57e803d152a1b9c93485cb0b9a1744885954713fe28f400d8d090256068c0e38869243a219404891d90736218c79c82ed16ca49c41a2869f11f20f7c2138fc108613426008800f00261b2c54a86e724d21744585c37313fd2c1e34f8e32947b1db489146e790ce1b2a371c57b16151b2e82c8011001e004c365801b147a17243718d0910e221d4344809b10da476493887d710ba217c9048a51152a2a9c2c38e2d2a8e38ec2f789ef242227fa371d0590022003c009926926ba2c1c2e785dd152a27fc74294388d9741640088013001e46e482c85c90d9621c487146cb8dc641642e480130022003c64086e7160e342443686ca8dcf1b9c4ff85ef0ec6551a373c6e71d0b19d495946e78b924862371d0590b920044009800f004e2bf4872954726ba17942f485ef1a1221c454a910b13fe1adc43a86e324321b9c74246e38b36168494186e71d1a1b8c095950f06020c0c72450e5a0b217240088013001e00fc01390e4947b17240088013001e00fc013873b147a026c89690590e861cf488b512d947a026c0088013001e009c896801b0e8227bc8a0c869240144fe4339268a25b44b4aa385c90022004c007803f0e76009c26d85812216136451e8afd08fa218c1cd8a950d96172c2e39268a25b28f404d80130022003c3a389ef10ce49a42e985db22160b6c4ff4a3d8022004c007912d10ca28f2896c00f0022004c01f85c90e7621c4934802726ba173c26c847d1529445e515954721cb136426d847d0b022a542f0910aa1c70044009800f007e009c9ae8b070b021d6c26d50d1926a233e1b6889c8b0f34dc67480870106021423e90e324d2006c88590e50b0e01b403787c90d9a3a5439d876b0ece026c6408f3920b22d942508d5d12122c1c345809113ca0d4c8688887154e2a1c72b8cb31d86466a2c3d0e5010e020c042847d21c649a400d910b007e00e4013801d0b0e51ec26b85c90c12182c39d87550ed641644ff809b19023ce4484835716ca140c4438a8f150e335c4cb92970056346424980d701b6296465d866f0f6a1c544679518a1cb11f4a6f8ecea1c742ac2f9867d28f543466c4885f152a255c0418087010a1754790888710ba551c39e8a5119d228aa864c013001e00445398b6515fa00f401688c707a21f3c1a0887301361f5c51587ad0f1e470c281871500da05441888398a18301ac1398f489b071ee46c150bb801e004c00888f111e623a4515910b1a4e294273ed11313c92d5643a805924d1213e43a8a728d274164048834900ce49c41ef910b11f6263433589410f7e22ec1d0842d03624a4c4ff46358b3618d423342f1a70e31443288e7c8097183402582f106f636fc0458089242e213c5aa82598d26096274ccc37270e3a62342c1750d09425e292852b0dfd420642f8c7f0f7e3cb2834c79f2181418e94d85a09fff07d4385804d09b93ef606691de9f1714ac18f939f0b321a025b0c86710d23ef40e394231366022c5b047bda0c61ef47c585d11752307c7ff8c229f172e547c58b82a0c72eac6178fff18651ef671487bd172a3e2e7ff8b989adb2f5461c8c29173e300c5f685d11a49072690b808b1f161be4380816f0391156643388650c1e1d9c2c089311ada34bc046836d227249b42ac84da8fc713943f1877ea08f24d43079556a06b01940ba87150a56118c811d38d00e1406e4378bc6a02b2d8c0338b7e9fdb1a543458bd500ce2f1a7efc2b11f9b17a44434fc98fae1cfc7c14fc58a5a351a7d9d2af29f13e5e0ce812a9f0747bc6a84f778a561a0a522c60514893d1e130838492cf0e944b34f3198e21a3c6224e999d322e72777cbf717922e4c6ee8be09d33300474c8bd29dcb30b461b864d18553b86a4a88b89d3331c49769495084d3a4e5ce8bb918a230045e98c45182a30dc0d88dc9008603748734e7d973a30045e98c2718e231140d885e30d1e39f46d64e6f9a4a2f0c0d88d2517aa2f1c47d8b4d0c9639f2733d0970981398e1ce8397032e4662723d0231f8a4fda721cb1d185539065c78c2d1c7e2fca71ac08d060d388e1d388a89bf704ec9a94de398e235344634dd790da30da54fc6af0aea1be2514ca9f14760c8c78a88c70c9a18b4097885d10c22ffc5f88fed1bae0e847ca88a908fe28a26ebc3231e2a449c4654dd39dca4fdc4644dc981ba175c0154dc78c1a44b26ccc9571285) (q (ReplayFast.packedGroup 6 0x213c934802d13c203d44ff848d15f927fe38c841b003a003c008801320b20c2c79c84a101220d4c3a286cb24e223d44438a871a0e2a8c6a58a7316aa213c934802d13c203d48858a2b007e009c4ff8afdaa8e2bf48dc49ff883649c400e905906163ce4250809106a61d1436588f5110e2a1c68388c90fda362c0098011001e00bc01c88cb1546352c5398b55109e49a4354802d13c2442c5478a0f1a9e27fc42f93771529353e0218188909f004c0078011109e352e00e905906163ce4250809106a61d14365841b24e223d44438a87196608144e24b658f5a1e42585c34d040a03f257ec60322451d763e88ac48837007482c80130022003c8dc801d20b2106c959471f840a2a3c66b87450e49106e20d830b1e72007482c87450d96004c008800f094202441a98887151e2a1c66b8cb327363b0c4f2871f1aa619bc94891e914551c7e009800f0022106c1858f39003a41643a286cb094202441a98887150e265c2c3954700ce2d9448a8b0a86cf1284048430b8e3e0044009800f06ce2a541859271003a416436581f50eba476420d886b10da3af404d926913fe037446791f32a8d233e3a18e211b61106e250841a8ebb0c2c43792708e3f0c2c93884a10122007482c80130022003c1a4919a8837024400e90590026004400789010e3e242c3ae8a5086cf007442f90588617007482c92b315fa004c008803d001e0d9c5398d4f0022003c009841b00360d9c539830b150e341c00e90590942024447a887301361f5c464481387b239f220dc2a31a4e442a1b3c2a3221612841b3809b08361d766938a2a883702441ef801d20b20d243658aa286cf128445f8323083a02441ef830b150e341c151910b06ce1d5c20d45158f763cba20dc01d20b2024447a88bf0022004c007803f007a1ce43e7881310e23a1c6a5926913ca1a2434f8f3726a227821b3c30b150e341c00e90590942024447a80110026003c01f803d0eba1ce43e788c88617007482c84a1012223d445f86cb00260044007885d14a20c2c1a4888706ce1cec0fa951b102e4244409430b8022004c007801d20b2128404888f50d96217452882a3221622fc0138a7306b6106c43988750136444c934801b061632043b58b650dce551a1b3c0110026003c00e90590d962174528803f007a1452151c01d20b2128404888f50d960044009800f007e00f415187cf06ce21745288dab0692145642f8887152a1cec39c858701361d0caa34367950e341c00e9059117e128404888f51b7e395c15188cf152239dc4cb86d10d96004c008800f007200bc57e803d084e232c53983d107c60f841a0887510e60d9c93486c9013627fc5f28d850fae06c433789750a2a1b7c79b8a210ae236e47908b649b7f128415188cf150e341c3e7801d20b2024447a88bf002600440078027007a1a5434788c524d227845aa887101ea476420e809b1ab61f5c3378a2b0f5e1e3c3c884f920f209f404f829b04a50a8e00e905925661284349801d20b2024447a86cb002600440078027007a352c5538aad1b12257c6d5834907be217c4438a950e7607d475e8253054627fa6d5c4a1117e004c008800f14e60d6c20d83bb29e5352e00e9059012223d44634693803a416404888f5117e004c008800f0d121a54347926913c221d443891d9083a026c16d8a510d263a1c6ad89e51daa19ba349c01d20b21b440098011001e2ab44af885f0d262a525acc9091b552c2e8858f2110da49a251ececd117927be435809a8ee30c143b88ef2919f0b6c5ac44a18026004400782db0942294216dd2b9003b0044007801305b6006c00e886324e223ac52888f909420242166c9810b6500764319271003a024443491d907be0044007801305b6006c4678f39068a0b32467c01d05b6004c008800f004e0dc43b4830a859b2194166809a8de71bcc394401d90c628f400e910b126a27bc4674ab795de1a7c7e149ef90ca27bc3b3954693df026c938801d2216219c9348011001e004c16d801b0d9627bc3738fb313c127be04d886724d20044007801305b6006c36589ee947b218c938886510ce49a40088013001e007488586050c1e551c16d801b0d96026c4f7c39b16ca1b9e34f8e82803b218c008800f00260b6c00d927110ca026c3eb88670da249c4007801100260b6c373954710ca026c93486950d9600fc013801d118e1cec553937b12ae185443489ff1c12476200ec86724d249c434a88c7154e38b4433926926961a54008800f00261b2c01c801d118e40dc55389570b661c9466e886914e51b9e43392690022003c00982db0036219404d873f10c649c43eb945e85b7219c0098011001e27bc16d95470eda009c01f86090dcd27be43491d924d20044009800f007e009c16d9547147a352c048910b152a2adc30a89ef13fd2ade0088013001e2a5401f802705b6551c51e910b0eda352c048886923b21b2c26d88650abe0e6c4318b6524e2192c47d8ab71b5927bea9c8b0a85b7352c43480130022003c0138dd510ce3a144ff860d1f8227bc16d8dbe9f83375474289ff0c1a003c008801310ce49a4432809b091a21a48ec8d4b0122475c4f28c9108fe4f0a742c8650136219c934886923b23a146f68f389d0b1dbc43192711baa352c048886923b23b848858e33926218141b8889c9b7f0dec6df4dd58022004c0078a950966) (ReplayFast.packedGroup 6 0xbb456a8b5b1786427ca0b8ec3068a3e644ec89d707460e946b189f5197a08fc9158964a11f1edc847847b0ece1c32847c7b71dc641e64328ff2a0b31af40074ff380a230145d4839b1836307c431886710d230a460c8bc3213e123434f8ded1c0e2e3452e8a5f06e626044ee92330b7250a42e480d10256071c78f8bf09fab1a3c31591f1118d241e6a88e2f238d0be648385d705f102960888113014a00827e0c7f50fee003a51cca391562314a7d3c7670d9928e61e293b9188e1a2c2d3858d125233f46328fa7182e33f443288b518ba1efc51c4fa7a772311c34585cb12520d944348bbb10ca2f5470c8c5d18d64a4452e89812a920de4775402f811600ba7c9c7910f2e148c2814f398a56168279bc407233d35b606481750b3d04a6306837302510c8661c801d0da235b41908f8e8a1f143c3258c469e5f249c4888c1d0d1e30a276ac39d072e065c20e4e858fae471a206c40f081a003a73eca7d0db1395e487856d0035392e4688cfd27993916336839a9c430e649c48e1782d201c26f1c605199e167c81d8dd58186020a6dfcde318b536ae13d839c9ae748fc065924f08f216826a5cbc91aaa2f826a4c9372949128620284030941338621b926a99b349cc61a8b9b0bb6304a5aacb5517362a542e49285182621c487b4ccf9d1a49825aaca950b924a14438927295ff1c3c38681f715fb11fc0384ac7819a19dc2cf4a9590e209122f3c5e727b529ae60985cd0bbe29ac61a4a7387f20e5a403c805100e003a528c3f9001d28ae1e180c72551281603c863c93ff31bc61a8ab7188527be3ab8ab8810b1f4c6334083810602124f2c0870a5a3a2a043c3691efe493ca364085810e021400749e198de2e6c6218bd117d230d434f8f071aa9147628e878e92ff04fc32248c5819a168a3fec08904fa09668fd83f908a1095e3b7860d10d2013c12c82568ff71ff43fd800e91331bfc37e85810c39225e34f8c44909f2f8c5fc8bcb1bba2e5214dc29b0611189e8aa8aab1cee1a7c55289cb211629844d587d307d20e3442786270f09213e57f879f0f01204e718802c8d97180c4a546b7923e1adc47246939a2636ca337d0d3221d196606e8ccd1c3e2bba2d2c7bf0a7508860ec82208b0f032c30390ce8a2b00b46828aee88d73abc66c8b0a8837420ca4b4413806600d41978b0c8587231c16188ca86eb0dd46b943678baa1b72185c76b15690b6e34f9470859f0ef46ac867b077e22da09bc69f25bd026e209800e80fb5504611403999c231aa017c08d0839007603e8719005e00e400b8015004e24944888929124e00741dd92ef01360134433813728260e6406790770f6a21a4444888b083a1c3404591211a8104de01383bb007202bc70b40cf87760e74263806b019d01f6433807c819f01bc15086811ab901f67c980271252026c03e8fa4813700e401383bb018a392c18d81f711323b3c2cf407d877600740138927122200e40178f8f1f4e028c49288e706fe01f418d950507320f4404d402f8072005c00a8027122224a4651802f199e352456382cf2009026e43492c5013630ec5c98bc91e0e00b204dc09b1722306ca9c8bc6815b175c736409b805a2a9c5528aab12ae272c73b85b10b66026c7848ff2813719643258b6d28c218b431586dd0a6e04dc22e81b1133e2e64502916108d501f64468026807302b401c8d5d0f961ed41dd809b004e0074a8284c7111a01f2056c3bb1c2e009a04dc0391aba009c1dd8d590f9203342448ad711321c2c2d240918a5a166a01fc88b278900f62cd859f0a5a203a01cc027003a0eec455802f211e00e4767829d278d00e6056829d007205cc70b4039819e01c418d852b112e1c32017c66b194500761dd8373226a0c6418d8ca3018e02f4017829d00e2007445a852f116d00761dd83730636031c89a8ca3017a00bc18c81db053a24a448888690072022413f8cad003a01c4045892509ee25fc3c7403982a2504c20e8398803b021c0428083003900be1dd91ff2415009e1dd88b5116e33f46ac87cb02d24e7c0f784c6803706c42f586e080271a3c84a400f801e49c400d89ee801f007482c90bb003a41649598367117e006c04d830b1e72007482c80110026003c2108353005e2a1c68391b100721ed401387cf10e621c43c8841d24d200b44f088d50a2a41e404f40278036026c00e905906163ce41a9802f150e341c0098011001e009a01cc00f007a0044009801b0136007482c830b1e720d4c0178a871a0e00fc33780270f9e1f4c39c8751145500be1858f39003a416436580130022003c6d9954710be161c54a4027a362232200dc30b1e72007482c86cb002600440078039005e1d1420d9271094202441a988f5110e2a3c71e8cd71a9629cc01383e307c221d4934884f118a1a4c353910b1b5e289416d8a511026006c2328ac50a2e35442b748c5909e007482c830b1e72128404883530e8a1b2c20d927111ea3914443484f8026003c0088d4b14e6009c2508091083649c41ec89e510ea49a400e905906163ce41a987450d9623d44438a871a0e1f84462866f2192004c0078011004e0f442508091083649c41ec89e50fc219bc3e787d714563154958806d1fb9009e009800f0022352c539801d20b20c2c79c84a101220d4c3a286cb083649c447a8887150e341c38c803f004e2a8c5aa8a2b2216))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a43eb88e718fe22ec5588c1d18be3a8c3868cc7175214ac60d93c90d1e2e342f3920906ae207a24fc2a91e5a2ac41548f2d10f21f2c3e493c9171a1ed40608c1f0f7e01f46118c21210235643cc8c1d0bce24240af81f50e162ea41ab8887151e2a1c67d804d1ca2120c71e88290abe135c358415f9846242461083c5261a4d6c18c939f178605941b484b102be46cc4e040c1855221e4796885d0c2a308c5838c1d12121b5c5f883c51bca1e643da89ef0f9235643e58c2117521d2c54a8a8f150e38f468393c9009a389c67e849f0182020c0f790fb261a4d6c9cf8165116e12c421f8c291ae24f8c8c840c19846307448487990f6a30844f78ba90e961f246ac87cb152a2a3c71e887919fa01345438997284e030438593dd09b2129460d94e1028601e4320449f88e2127c26cc4d910e2186a67ecc1d180a3f9c67e4e2793de2ea43da8c211ab21e643aa8707180a4e7c7f384b118512a565d493c91529379671382a91bca2be46028f2d0dae2fc41e2861518462c1c60e8a911cee22d445d89170c9253846148e4f0d1e306a77bc68f1c05389e154861518462c1c60e8909143e2ea43a58de515f23d7c443834d1f9d379630a8c2305523cb436b8bf1160e389a54ac879152a37945c64e27943e2ea43a583c5183a242443c88b51176245c2958c291c4e1d5462f8071198e05cc0b48c1b27ba1a3c5e193c915da0d3454a843f110e35c454392cf17b5389e324874b183a242496d8f5f10e62f0c1a68887152239dc8d78f448daf1b5c67ec86b18512566060831e8daf108430a8c2305522c1c60e890910f23cb445f8941004e52445ed8c1b07b2004c5538aa9155a362471e895f12b21b5c5d487571ded1b5e484874b06a60bb423288870dae10c2177c0270f6a389c67e800902ea0bba4acd4910f9e25643da878f1c4e33f42908fc6960f185461182a91e5a2c1c3ab8ba91e3e0e841dd83c507960f345ed8bf11d9a356448591ab18520f6494689f313e226ac68383851d0e096c3e78f4912b13c7e1548b070eae2ea43aa873b0c2a308c7968ab117e20d4c4858f03122a30a45d988bb0cca3b3433d8c1b03ee1c546a08017277a21c45e18c1907be4d94784c81f00593c0e45a88b70f963b32583c2a91e5a317c7668b071752287c3e490f5244a3bde1548f2d143e27bc5f887c903ea49045e183490c2a308c48587b5184230a41ef9191154e275c7f28a4310e23c226c3c0c101052c1e1548f2d18be3b345838ab117e1317e3e5953e960f18541548f2d160e1f2487a8bb3244a30a25d9c2a91e5a1ed461087991846242c3a589591c0a29e453b8a611a0e1e0474388c904b651f45ed4b078c2a0aa4796870d23563574614881397b622ec1ec8c230552242c79683a121ea4a3428f89f313e226ac68383851d0e096c3e7879312b118561548f2d0ea21efc2d292e30c2a24ac76688bd078a43d435dcd872809185615488790ea23cb43df870f03de16945d4870d25c6307430a8bf106a621ac43888731852306463a8bb317861a5455389d712ae36247f289c50b621aec06881f90906301439c84710d9a1fec6fd8082894b120c252929718311aee486874f1fbd18561548da31e59156635d9058855330944328c25055230841cd8c1f167215646118615102630745d4874110c6219c4348c291f1e427c47b8c9c9027307c59c8ba90ab2308c3a082a900fa0e6c60d886318522ac449a8c2706da219c4758d2f1832241c6024615984a15646118b391752307c1548c2117e218545e1929114be27742ff950a8c2b21a4612455996720e6c60d8c1f055230842ac88e7123224cc4988c2917e230743478efd154e275c43485ff97522f0c84f8f1e8ab32ce460f82a90ab221a45e1909f0bfe309c3b0889d10c60d0c1b68c29293e2fc41ef88ef205117fe2ac8869167217fc1b6918b1fe517fe5f88b3917522f0c1a28c1f213e219c60c839b18360aa400e8bdb282e3aec4eb8aa710c630a4a4f869f11a1156643382a918420e6c60d85c918322ce45d48c1f0ab230143a3848d026e542a2accb390736306c60f860f0c2a17fc60e8869171a317c5d4435f9cba380a154c2a9211e0d7c9278bf11f2a2f6c6138b391752218c433886510d230a47238c190736307c5e188ef1836204c761435fa5de0d7c7818ef70ece183c4318c2910d22f0c86892f717e2328c60d886710ca156460c8c1f1846427c5834f03a11e0dcc4928d3106313bde977907898bf427c5e1834b18bd0d7e1af81f5211e07dc0388925171a2ea460e8ca31836219460f8869213e2f0c1a5886718bf2f0c5c68c1918be387c6e4492586e649421afc35f0beb1eb47da435f98460d7c2fa8bda86bf30748478f5d278644a47aa8bf1171a54141a1835f06e20e645e18ba907a248ac4fa89d7065a332c7818f088beb0aa418c835f06da17d2184c44f08aa0b2c18445f5984e2fc41d38bc329aa308c1b88373175217d47cc8f028553249484782a8951b1a2c69242a98f6a33f4459817500e20aa481a909a924b24444928c2918462a343da8ef6838721940e14ef792522fc44888c2911ce00745ed8e87154a272c84791750c92007477b87672a362334a8c8c1b09be3cbc3154ef790ca3bda85dce5d1d0d3bde4928c051846244461488e70736307c60d87d70e7e241c77b4a5394a6395a4b2cbf11752) (ReplayFast.packedGroup 6 0x3cb41bf8295128210840608c1f0e7630a461187d7183a23cc6408c1b0d1e231c5538e2d0e4a1c8c5558e77154a29844e589ab10ba2b545ad8b1b2116118461090770c9218b43158e4f026604d429e845d180a29643b58ba888c31f5c8f0840b08c2081e65e906d12e227a41d683870266081a230c4e509221e1431981d5196d102e3cf825f0f01081e4b489711f5225d44f48261075a0e120afd1e10e4618b43158da5026604d429e84e7040d03b6154810506fe21e43b18f5f180a1d945d48c1d00fa30a447980c11902306c7968da3285a2fc432483531b662a2454389cb1a0e004c8bf8bda80fb0dfc1548f2d01da0a5448980ed020a307406082a910f20dfc6408c1b0e76307c7968ad516b62c6c611890902be2fc403e81f5271e1dac18c8bc318fa30147af836f110e2e345478a91036238f466b8e7716b2395c34686910c92193c2da9077184101f61548f2d10f203041bf8105183a03b40af8bf11846320460f8ba90eea21bc5e1909f05da102c45d84610d0211ec290871518460bb439d81e10b5a1f3c3c7807c88c30aa41a6837f0e76030460f8f2d273e05a40f08239137232cc7618ccb17b60f446b8440b8f923564383949a852b22d445b8d590e0e4e7a0afc91705de22d43e48d590e0e057a076c2a91e5a041460e837f0182307c1d083bb078a0f3487a8bdb17e2356448682950f9e102c611807d0f1e147c83881f517523e64076440b97e21d946fb89131752149c42b82dd159603b214ac2a9020a307479683c517e224341bf873b0182307c2058c051ebe0a543b28ba906a636cc5478cd70e4a21bc84f4295855204142058f5f180a307479683c517e2243487a850907762f6c1d080c110f20dfc6408c1b0e76307c56a8b5b1636308c358886f1786505c1a4888715122a3c4d58e3d19ae0e1c14a87231e02121c65b440b8552041460e8f2d078a2fc448690f50a120eec5ed837f0e76030460f84b30ed61d8c611886f12c904161548f2d020a090625283cb079a356463f410581820aa443c837f1902306c39d8c1f1e5a2b545ad8b1b1852118408283a107760f145ed8bf107b223d44648aa7154a2ab471689ab12be1c943918387070a04d409982bb03aa122c602876b0ec62ea49468c22820b30a41bf82a91e5a102c24f8bf104824e3c5d481050f7e2eca082c2a91e5a22d4154837f1e5a102c24f8bf104820c7c18c835d2a0a030460f8c291256308c1ae8343066a21d41cc810517b60f64551424198520aa447a8f2d0182307c230873b10f207840fa870703ee1c245d48ecd06a6357445e907717b624ac61083d91d0e308c3ba8ac9154e2aa455182ed0906016c71e85c9105e09042af804109a9127e497835906321c1c0fb8a3c88170aa479680c1183e11846148ab10815118661487d71a4e308a205cbc317e20f7c15488f518fa0dfc39d80c1183e40a4464909f154e07d43b58d890632221c1b7846086ff030460f82a91e5a2b545ad849f17e20dfc3cc87b50f7e1f248408c2100fa308c87a890b081612946148bb3175207d4920912b178631f41b78b8d1ab60f7c8148aa715922fec4eb845d0a7a0cb48c380d519a9129648a8f0288170aa4796837f0f7e030460f87b500fa420424f8bf1094a1b5c5ed861507a2102c2ff8bc30562427c66d461585523cb436b8bdb004e127c5f8837f0f7e308c48587c921ea030460f87b500fa30843e5879916e20e64530880f14f22b5c56286148daf129424f86d710de505a36bcc1d093e2fc41548f2d06fe1efc611890b0f9243d43da8c211ab21e640608c1f0bfe2ea41a9875d1aca29ec5c689d7018e1b5ca5f45ff894a019c60d8c1d093e2fc415488791e5a0dfc3df8c23121635640aa87c921ea1ed461080c121021e6460f8ad516b62c6c0fa924122562f0c63e836f171a179c4438a89151e2a1c5308e3d19ae32cc3f191850b6912961548f2d10f20dfc3e490f50f7e308c24f8bf10182307c61489411766009c5d48bdb03ea49041ec912b18fa2a8c1b785e686ff127c5f880c1183e0aa47968c5f1d461c345d48745102633f46148de5183a0dfc5ed83bb1aba1924663852b183601c4347817302d2154418d8d71171a0f441ae8d451c6217fa1bfc2a91e5a030460f8bf11d462ea462f8cfd1bca30a41a987450e1e07bc386837f07b21294466871d2a324d1423885030aaa023459e44a597e20aa461488f501823cb425293b522ea2a9c23d8d891ebe221a6f2c92b1d9a501445e857f21e9204e1548ea317521c347968c5f093e37946148bf105523cb443c800912823b346ae88129bcb127c5f882a91d462ea461182ed06a6030460f87450e1e07846f2886f1786427ca928cca9bcb0aa47968c5f1d462ea438781e1093e21bc1e88bf118460bb415480c1183e1d147968bc3282e16b45ed87cf00fa0eec6ae83991e7e385a67ecdf91bee244c87a852b0a4e1c440fa940498ff3b348d54b0785da16b254ac0bd0daf0d7418d461b9f1622ea30ac1f5175113660988cb700c6139c53887ab17f5129660e80c1183e30843f08bf1055223d445f8f2d10ba21e456a8b5b163619246638c1b0d1e231c55289ab13962984315862d09c204bc0678bdb07b2422c6d283850f020e841d188b500c6250453888190f55081e3c0879f040d127e15488791e5a030460f849f1b46308c1e288b5122e)) (q (ReplayFast.packedGroup 6 0x172c34a80ed1d063e92212c039117e007472381c901da20649c1807d10ca0e6c9898f8f154e2aac4eb89571cee10943b387691e824c6410f94b105e638e43258bad1d8630f2212c1c9007222fc0768819270600747239313155238f45538e2d12ae275c1cd8f8f000610941bf871d043e4f3459c80ed1032396417986c51cf61332212cf4106ff317c7d383cd1249000e432803908ea03b400e81c9258a000c2838695117e20649c18e4700b22a9c4ab8dcf084a0e6c7378b8516720dfa283c8bf1c8e20649c18eef13ae2a9c4329312800711d40e492c5007222fc00e80ed103224a49dc82ef1f1e000c4068b9317922f841f48d171c11000e45f8f8f08424b14076881900fa218442f88f71ec62a9c5528aab12ae26ac4e58a611cee25848198dcf0ad63e7c0018b1d0c96422c5b6856510ca4f342838bcd0816081a283c8f71c122c846d2862688eb00e445f81c9003a03b403e8861163e2d7c56c8c2d17ba2f1447b8475084224a49dc82ef15b63e3c618864b1c061f4c26ccaa51356272c530908b0c56102c8f084e5040d11d600e8bdd00720fa407681c9185a23dc96288bf103201f4432839b26263e3c6158aab0c9639dc7204039aa22219401c446383ea287c6ac88ad15f50c864878e6c80730724076881900fa21a419082ef10c6007451c8b3900710c861cd801d1032239c494891118a64b3462e850f0642305c3b383651eda317c1d089251f4d11862468ace86ff2c943de42bb91f23a1a0e4c92708ea3c0c1e68d5881db01f4430885f01da319c634801d17ce07246268ae5124e090462082ef18d6219c619869f057654a44348b99179e17446928ab117f90aee619873b0ea61d9c5eb92e0839301f4076885f18ce07246518c410d1e0a564318c6a839301f4076885f18ce2194076807d10be319c4308c6903922e642f1886318d600745f3839b1882192c15d829512ae0f144948aa710d2392c1f48bce85771b444338fb6852b4e5c5fe90d921290726076807d10c231a442f8c67003a2f9c0e488e7125224445fe8c6b212a2a9c4eb886910ca2ce49a641c980fa03b442f8c6706e61b444308c6905de219c7758f4110c6219459c92e12172315a076c07d10c2217c0768c6d10ca1d8414a82bb1262219c69785810c1e54a41b6913903910aee14a807d10c2217c63688650736311462d8c5126ce4e8c15d88672a962ce461b8b9d17720bc606e8dc90696081459842bb80fa218442f8c6d10c60aea162c0dd1662372215dc07d10c230049b393a318a20a5442f8c6d10ca0e6c6228c5b0ec24db41788dad154e2ce44eb93452786515214ac07d10c2217c636886518b6305414a88e7126224cc48c8c5110d24db403e88611802217c63693a307be219c4df8c36852b01f44308c1510be31b44328c5b07361d8443493a303f62e740279201177237b452041fb90ce54a461b886316723e3ca7d848d1772506c519419384060b841624183996e25a40fd81d681db1efc07681058ec2180438640ed8f7e01f442f818301da345462c40ed8e3201f442f80ed03de07d45db8183020a31846d18bff1a4e313c59b8af116ee07843df870d0e7632043b18c4319a2304c0c989131bf2009c1d08be910de52d45e889d507a603044d58135070d064e03e885f17fe31bca398460820b368c03e885f1a4e313c177909311ce244c3a88c810ec62cd46378c591886334460984df020a1a3c2ef862b1476255c919901c830703b40fb81f500fa217c38482bb18b2060c3f88294830701f442f87bf1b4607dc3848cfd18de07d45db8bff1a4e31841bf887317a237040c18cc722ea149443890870c7a1fec5a0819283070d1403e885f189e2cdc5788b77188633443478dad154e2a944eb89cb23762714196862b0c5a08040c180a909ce139465042bb80fa217c3df8da301da07dc3848cfd18de002447381f5176e2ffc6938c4f03de078438c81050576118466388751aba01a2230c07d10be31843f08c4f166e2bc45bb8861188633443478efd154a26ac4e5862b0c5a138427384e5025e033c5f483d91b4a04d4099838514b20e8c0eb84d886ff147c9b18463108e141a15dc70903ee07d43df82950fea0aec46691c32a310aee1dd8d5d24a60e642958e16852b368c3df8f3f19361e3c8ba8d41198e470c046857703270c1c42a41058e3231bc5ff8bd11b8208141a289c52052275c3f08aa718c236b462194a3032503b607687bf20cd03b63df8ae326c61c3c03e885f0f7e2b8c3008009122631bc473900918b2368c5ff8d27189e2cdc5788b7719022cd46218cd10c36318434783a107763bf45f48aa507b23cca060c3d31d86475c4ea89d913ae26ac66b8fcb070a1f943488263091501f606082a910f23cb41bf873b1902306c0828c1d00fa30a434788f301da0eec1e28bdb17e242545538d89052a308c3b2876317523d7c90a429581820aa443c837f1902306c79680ed07762f6c03e8c29078a2fc41ec83a1020a307434788f3212a2a944d58387026a04cc1c28aad12be2a9c716873b183e2b545ad8b1b0fae4a34391872517520aec0ea876b09163012076c105183a0aa403e8c2911e6030443c837f1902306c347873b183e3cb40768c230fae231c5538aa51c5a272c3928295128211845ed8ef1213e039c09794e5094b19243164461855221e4076807d020a) (ReplayFast.packedGroup 6 0x4b5c1208c6f1ab2034c07a83d107b20fa45ff8bd1125e07146bb40f580fa217c00181f5176e4b5c6ac81550f9243d43cc818301da01f442f800325ae090463780eb18c21f4c3688af116ee46445fd8aa5155226ac5308e3d081603d470282ed0e9a109441640f5800601f442f80eb18c24b5c1208c6f166e2bc45bb886117fe24bc6908c4309ca138410340d380064b5c3cc80df01da01f442f824118de03ac63087d30e261cec23a80d31d162edc07a9191155238f4702821681eb000c96b87c921ea060a069c07d10be000c96b84750f9243d41208c5901ea310c069818391ce3c0a069c00325ae35643cc80ed00fa217c1208c6f01d631843e98d1f17f6034c55240df80fa217c00192d701be090463783d9042d037e06f800300fa217c1b08c4325ae11a410b80ed00fa217c00192d7048231bc0758c610fa62cdc5788b7711f20aec5fd8aa50f3e1e744e58a610f0a09840c186330c621a9435186528307000c03e885f01d6318407692d7048231bc3e98a610f0a09841318b3715e22ddc0998131196e25a422f8975091e124480f40df800601f442f8361188603b496b824118de03ac63087d3166e2bc45bb84e709ca138406f81e103ea2edc5588bff07b20aec55289ab14c2102c0fd8385071a0564099818283f703b403e885f00064b5c1208c6f01d631843e982bb154a29842058aa91c7a26ac17683d911f2138427284e70da22cdc5788b7704c61dec65b882b105a0e1c3a683a52195037e001807d10be0d8462180df01d6318427084e725ae07ec76680ed048231bc3e98b3715e22ddc3878475093e2a944d58a6108160dfc1318cb71c020e1a24fc7d3057646445ff88e7078a22f223ac24118de0f641f48bff17a20f1424f437f80064b5c700838481bf000c03e885f01d6318407692d7048231bc3e987991ab21c2c0698aa50576085a069c155000601f442f80eb18c2138427284e701da4b5c1208c6f0fa62cdc5788b7713962984205878112d2098c1308945196e25d4352862d0b1e02ac06980df17362f44063939086c3000c96b81fb1d9a03b403e885f048231bc0758c610fa61b445788b7729222ac44738bff05762a945548a611c7a102c1b087991ab222b4385877f02aa137c1bf8bb705da3814408874d084b142c29a90ca86ff01f400180eb01da2064430938f14090d86076807d10be000c96b824118de03ac63087d315622ffc15d8aad12be2a944d58aa700b60f64a4888e7255e07ec76686d1166e2ddc8ba88bb1d461c3c23d851f07422edc0f08c1314d650941c3838505da1d341b08c3504c210bc74089fc83f701f442f800325ae1f2c62f81fb011e310a0fdc00325ae0f2c3e581fb117509763b5836f240907ee324807d10be000c96b8c5f079607dc035806f08d203b41208c6f01d631843e98ab117fe0aec5538aa51d6e275c4e58a6123c210945db81fb0eaa52d4664831f152a21d405a82450b2107ee03e885f00062edc32492d7079607dc0378287166e2bc45bb80ed103212043ba801708ae33244388bd1186a46ec34f8cb70c5903ae03e885f00064b5c1208c6f01da1ddc3da82ef0792239c5ff80eb20ee199433d8ecd0cf2310c14381f718be403439d81fb06fe2fa412e8bb7084b1dac2408017258d0dfe9e590c10aaa470a12ec0ed05da01f442f800315e22ddc43083d905762a9455489ab1c7a381441785170f5229bc4b883a502620e1a0fdc7cf0fae2b7c62c875526c503ae001807d10be4b5c1e48bff05de239c1208c6f01da0e841dd83cd17d20f640758b9b03f62edc1768351085627cc4f889ab1a0e0e14743825b0f9e33020fdc07d10be000c96b83bb17d20f641d087b501da07d450f8ea320e231643b5837e81d7000c03e885f25ae0f245ff824118de0eec5f483d905de22bc1e683a111ce1ed407680eb03f62f4412e8bb703ea0dbc231907118b20dfe9b187d70f2a0aec12d8ff884bb0e841769153240627c412d8d0719821f3c74341fb800601f442f8fad00fa217c00192d7077603b41208c6f05de239c1e48bff115e03ac6098be907b23b64246901c81d70eec5f483d921ea0f341e583a10f6a1844366847b0af62dd43aa90710a622edc62c81ef06220c5c27b82ed1f321f5c0418bd1057603ac556812712be068c21741c3916e323445a4139870e0e1481e8139133e26844a6825d12a5057e06e834b1c12387c7dd400381da206403e88610006057c59c8bb903860dcc775886710ca3f4c43188e7186e316c1cd936d1a9a1d046228cf3238d070e433800300fa21845ce8c3703f601f4430800318021744434886327464db4714869f038631120fdc00300fa21845ce815f06da07ec49a8d2e83f7000c431936d00fa218461b85d101da2064960886510d2316c1cd93a31a9a311406e8ab682bf219403e88610006219c61b815f182a316c1cd837f10d24e8c0fd8b9d009e37b49008bb886ff01f4430839b188a316c2e680ed11ce1b9c9b6891b18a21944345914a82bf01f443080030ea61da45dc8c5b182a219c61b85cd091a057c5198cd71c0e541a0afc07d10c20e6c6228f2310c64db2001c867000500e636e8a4b149238b44e58a612116057a001c86900060dfc212803886ff0dcc1e2831b018e3564269403980060dfc01c88bf039203b440c938317e62fdc23a8bee86ff1d9c1bf447580fa))) (q (q (ReplayFast.packedGroup 6 0x1c3c3cc87c91ab21f2c9868bd119fe2edc3a6831926b64e7c9e488b7087e541425888e71ae231bc5f487d31db9002605b800300fa217c06992d701da20643728cd100720f34004403980fa217c00180e701a603b440c92d70dca33445ff8499016e313c59b8af1271e0c7c18c8bb7016a0d0c1ae82ed1736179ca8281b1040e2fa401c922b08662c3c1eb83a3074a3e1448e86e108d229340c18e3d0f32417c418403980fa217c00180ed10324b5c06980e7016e0c7c18c835d2a0a081c5f485e7173602d43728cd117fe313c4fa89f91d6e39dc2c88e5708d2304c01c8ffd18b1081e0138aaf128100e600180b700fa217c96b81831ab21c4c39d81550f3241c46308bff01a6313c073831906ba2e6c0d885e701da4e3c5db82ed068620643728cd11886126459b8af10fa21d7401c92d114f62a0434883a31c5a39dc9539514807303b43e8800300fa217c5ff80d3189e2e6c0d885e710324b5c3728cd11886126459b8af116ee00e20fdc61b0e2900266ac8008839b06c41a38a5281cf000c96b80e71ab2060e001807d10be03b440c92d701a61b9405b8cd1001320643728c430932313c38a861b001243d44a0847b149e21ac609868b22963162073c00300fa217c5e880d301da206496b86e519a2310c5ff80b7189e0f3407381571736179c0c18c3510da4e7ca4341838d160c820abc36f15f5039e00180b725ae0f344ac80e706fa3b22073c3cd018e0c7a05bc0b710d602dc437807d10be000c0fa8bb701da31643a0815701a602dc0338cd118864b5c0738be9189e2cdc5788b7717a238ec52b8a5f139629844ee94b517fe0f1448b82ef116a31843cc8d59081647843f1878102aa32f41308da50d22327a0abc003016e01f442f80ed0f9e055c63087d110d631620abc00325ae02dc033807d10be039c5f481f5176e07bc0fb81e101da1ed417795190f22245c13e8bff011a0bb48e1870d0e7621bc5e8834510d63164a9394b4816f039c001807d10be07bc0fb80d3189e4b5c0768c6f11ee02dc3e787d70fa6316463087b512aa54643c88c4319a2137c13e868f0c5602344e591c314922be471c8c12816f03b4001807d10be034c6278c6f11ee039c96b80b718c21ed44aa95191886334426f8fd4816f000c03e885f18de039c5f480b700fa217c0018c6f01a6313c59b8af116ee4b5c076881917fe25041ec82bb29222a946218cd11356272c530868f1b4a1e047268384816f03b4001807d10be034c62788f701ce2fa40fa8bb703ee4b5c21083c501d6310c66388bb0f924f245cd80b7259621d44388bd118b20fa41a5902a816f000c069807d10be07dc96b83c501ce10840758c43198e22ec3e493c90bce2e6c6ac81550f3203b462788f717d207d45db8b3715e22ddc4308e03154e2a945548aab12ae26ac5308e3d1cee102c3bf87811fce137c1308c1302ae19547fa895313ce0eb40c1906d016d060e26f800301a6179c383807d10be07dc96b8cc701da2064299853d29e216c47ff817ba82a30d20abc6dd039a1b62075c0ed000601f442f80d3189e23dc5f48b3715e22ddc430864b0d1e136446340e7800601f442f81ef03ee034c62792d701da206401383bb01ce1ed43e4911518c2370c407812f1886334418d80eb128231bc21f868f0fa62dc4316898314cd03ae001807d10be4b5c07387b518c2009c0fa8bb703c203b448b8bff05da21ac4378c5917a21f443a085ac81cf000c03e885f03c207d40fb92d7004e03b406980e717fe20644a08bb705da03ac6ae816900e21484295870d0e76055c630886b10de31645e887d10b59055e469878e81d7000c076881925ae009c06980e71282235c6b840e780fa217c076800325ae034c01381f71aba331c621864911ce0eec0fa8bb703de313c48b8c6f0d1e03ac6b884c707a210fc465831b154e2aac0b98e2d1cee01c471c852b0a42304c386878f0eaa1cec3e78c591c76039c5e840eb800601f442f80d3189e4b5c6ae8cc718861a3c324802711ce03b409781690c5a01c44e58521154a231c70180df8f9e1e3c63040d3800601f442f92d701a62fa4013892f17fe239c1dd80ed048231bc0758c610fa62bc45bb886101be35743328ecd18860a1c0fb8c5f0e2a0c7c18c834304ba2edc1768157154a2ab4530895f23c205ec2159165075505ee1dd831f07a237046b880af1991055e03e885f00064b5c0698be901be35743328c43004e24bc47380eb18c2090463780ed2322455480e8dc081bf000c96b807d10be034c5f4802711ce0eec076824118de03ac63087d30f321f243e580df0e160c7c4078d71073a0f4412d919113be1e0206fc00325ae01f442f80d317d2009c6ac892f11ce03ac630824118de03b406f8a65155246441e88dc11ae2051462191552039037e00192d71ab2055403e885f01a62fa401388ab0f961f243cc892f17fe239c1dd80ed048231bc0758c610fa62bc45bb886116e21e041e8825b232236ec1ce8aad18865394407895f23c21c4c18d81f506862edc176842b051a0eaa069c0df01da01f442f800325ae090463780eb18c21f4c36880d30e1a1c5439d847503ea07dc5db8ecd093e2a945548aad1356298471e895f081603d45ff88f91c0a1e7470080ed05da01f442f800315e22ddc1c3842b085e0d440ab817b12d503d61e2892f1179034e001807d10be) (ReplayFast.packedGroup 6 0x1ed45e9871d005e1eb43da87890f32433403492bd18a221bc6348c6d18b61cf46a686b11552000c71e80c9157e4b923c4c7b5005e31b438e935f0f5a4af461b8069188a316c63490cd03820d8c96980c910de31c46a68ab70186034430581268e3b1ed40178c6d0f721c74866477390de31c23aeca2b17711d660648677144d1c76a1e92d28dcb1a8407190e88daf310462288eb188d1b166228c510d1630da358cf311b7d1a466208c47187a30247e48c2a8d1b31a46388c5b188a30545ce8c370d0f176c37345ff8bfe2e62166c69f05991a068e3848d1cc119ee6618c708cf3314460081b117391996a678c008cab372ca1785b31b6a03745c546538cee378a327cb2517122e941a58bbe805f218c01740b383de077a017c8690f6e02cc7ca90cd005e19541cc402f8166193c3db8f950ca6219c866802f0cca09e43c5841d033637ec04186791eaa033400146798e161c1c23384af104a000a332c7b701663e54866839d0cab05a47de80028ca709ec0f78efb26363b52327d0cd06732a8400140b3a19a02cc0328173273e0c6c385889305972c5400140b3a19a1edc059912b0e162314001414398e22fac5e98c371772057c5ce40e988aa0b2c22740b3967221a443390cd06860dcc1b68893112202cc563800281671ed43d687351bde391c74c90e126262a9c4eb91cd0506213c7e4886105e62094a5f4069a19a02cc034814301d2391428980cd0e1640642cf414390ca01a60a188730166050c43a87b500ce43343d6806918d231c462d80c30ca6000a034c0b3028621d43d6800d219a2174034414380ce1ed43d680b325820034866879902860ce442e864e8ca711f4289464f80ce31646338c6f17d2313c5e887d7194a2aa471e8861184a144c23e8ddf1825107e033887680d3019c62c806918ce31bc6278c350a2611f47e48c128673050c03387b50f5a02cc960800d0c4643340aa87b710e20ce442e8c67166e31bc5788b7717d2313c5e892cb186a0fa46aa8aa7154a2aac4ab89ab1cee21846128513019a11f43858c1326b615b4857865b17fe1b7c1d381a902710ce663a923908fa4a720a1c7b517a6000c3da800d17d631b40598c5100ce31c43d68c6925821ee486687992106144c066870b08fa167c60a8b2d19ea1d242b68c011dba0d246a6888718b62a1c683895d2001030e3eb8c51186e30547068e9e81671ee400680030c9e107c32580c319022b0c03390cd0f6e144c066870b0166020c87d831f10ee059c19c947f0c8902ce0668067028644ac059833b10ed19460a180828c6343ec6c3831a883f1ee456187b70d5a1904407841e842307a4108441fa276000a061c00301861ee456190cd2816107c4bf80118c62004220fc7b91586502c86680c31bc21e2c008821d0a261c2c0ef40c38f722b0c00690cd0006520432780830286030c69a913b10e6107a327c50108ee106a325d0cd10ca0e6c0668a448c6309dc69f400da19a05143dc86310f16191c3dc86310f1243340a287b71f2a504c0338ead001e357c00692350aae3bc475891b7273e08841b687070e7221da318d1c125750036033800d0f6e43347ca8fdd143a05cc18d8335005d189e2cc8dff2105186e3058e108c2b0f146bf88b502e63562300c86f24f10b2e165925c8bff063c00145e390c61cd22efc0c90cda167a269c86706f2071c4d98f9716c1063e30680cb0b4216d44348129031e032c1b9860d1d7a44d426981f1010611cc6b68070831f07d4991412981960dcc0288773025211fc89a9509063904a609483730c1a39540c78dc7251603e22e5c0cb272116d650680028b5b2a9446545918c1a00fc33590a5019250da2c7c3fb089d15ae841859b0b3e4a9423c880e8acb019c1cd8b3900a21d643b9860d26ee032c8a64533989240c4629450f8ede0ddc6fa8933060a182412b808d1d890c4e1b8860d0196486499d83130639133663284cd18d5141e3fd873889b32f247f68bc4807f00fc65144d386e23252266cc171cb6317201fc4cd131a00fc8e5888b214900fe01f898c899b19ac2668a970b351336445898d1945127e36f8e531c11123e8fa8ecf0f96479a23ac927059d0b5616a822688bf1f5c343442fa896316a212c8091016003a205d27d0df90eb63478efc875713948f5437f891a44c46da4361975a1a7c5dd43218b1a000a177cbed173e34a4601425d8116022440b421797ea0f645ef42078166020a0c1c40508a1041633a800281db30bc34f8c3c81d71efc08240d38d3e349205bc763268901f623b8714807314bc0328e20801319d46ec400380064b5c05b8009078a4c2c00192d7016e01f43e4871500064b5c03e87c9007200241e280b701a64abc30d407d80064b5c00483c5016e034c9ad831906d65414073818300f9039e3da907111aa186a03ec00900fa217c00180b726b64b5c1e2831906d6541463080eb0f3235649cf80e681d7000c96b8009078a458c01c8009084201f442f800325ae03b463787d301d6310c987808f29c100e605b870f00fa217c076800325ae034c62780b7001200e4a8d83c50f321f246ac87cb261a25643898471010643ec9ad939f279254140738183a366009a073c0ed000601f442f8c6125ae00242588c6f0fa6034c62788f717a2108440c886117d203ac1f48c4317f601e49514039aa3631841e28c130ada)) (q (ReplayFast.packedGroup 6 0x3e3c17c82ef003a31c25ddc52709a92ea65d493869767032c5734ba981d64e0a5a8cbbb0b6a305c001886518ba1d1c4348129173e219c5a84ba58e2a11dc0414ba3817e167a5c6c8690b6a305c001886518ba219c5dd874d16a204a45cf4b878c0a360c3298cce96a330e42ed8c3917aa03742468205226509660df825895032ad400147838f221e542aa8502899b2a044174407931a0e6a1b2c3970812101c00741c986ca07241908c290f060d94302886510d22ce46678b51078207dca49436586420d949608c7118a630a45068c6510ca31ac3cd84cd20490d966298c2918d60a5401f886518ba2e1c5dd836510ce305c61c8f8f16e31cfc5b84b8798ba00fc6298c6b052a1d044338c391f1e283460b8b71891a174c73c4b6d81b6035c6504b61811a4cfa177cb9f0bae0bba5acc5570e7107361e981cc815b1a2c0564b3d81a204bc1034b2da1ce2bba14ac86505292c962ed8514852b0a5459293cd2a192c964318d80852b4f3414a4b2198b631a43e88c62963b353462d4b0f979e2f347288bca95f7361c10345e38bc64e4a573c31d03ee359c18d4ae590ba22ac60045e3913e178a571c69d0d4225e256dc48d0bb63df21c7cfdd071e13e43d886690c8a518c0a648ab9156123e76783cb091d22ae4558ad79ab203341e691de915722ac9f794ee91574fbc2d1448f9d9e07dc18f8ecf03ee19fc6ac85990e2907ee2478ad71d9e19ac45581f703f52b5e6ae8fbd1ab11a5e438869695ab07cc1294acf840a117a562d10701e52b0e3ed940c955f06fc0074a9786a23f5a54ace05150339748e34a6f9262181444e4a6b8d42036c2d94a6787c63c9a160c72705821c8a532c35d2269296604794f892a721a44a9876f0251290649b83051481294e3d18efd1a3e440c6f84a418b02342a515c57914551fe635e87f8947b0fe40a58398947336246d94a2b924233c2514c6c30d7e003a513c8530a9e205a50ed08d140b38c44ae49f99a0a2a724f3c9370ff62b9c4f347f9880a1fe24f4c9370d6a1ae44f3c7fb001e0bf442949df8c22473a4d9c3fd07fe003a4cfc937249e113c22681c5060601c24c1c55911c924ae0df8182916324ac45849718eae32024b5c6a507c6232a1bac1c7126e0dd24b2c70f15fe07dc0f7865287bb0f740d284309233219448c469b8d364462353c6a71af524660018869123125663b38ab492332ce45d18bbd17c628345ec8129170e37b448c49538c1a45ca4a4c64d123924967298f20923b1a2c7358f209237249c33a86050b3622dc7e288b28bbf1cfc48345918c1a177c01f8591278a42946568317011e546a2c2c313073515362c2808b0a9a3732229c1c706c6114a2a2c545057225d248cc86717b9055e67783c302ad24461f18ede91ab1f7c1f088c8919f1a6c00586dc915b433457f48479d1a166a412c5f31c2120864f28ea2902725344a4897925563d1a408d0cf0cea032481d8d59199e236c05f480d8c0e167c81d80be86bf1e6c3e9868f06be37aa405cc510ada31a2060c747018120261a88ca890071a5451443db921e0f6a3f2c64f1d25012eaa5804a8187030c63847e3917e409a32ac5a70ca9127e2eb849e88bf23e422f41cd921e07323ded395283d0be677082f88f531764467446b8e8a11aa009c8fb00251e262f48b5884a3051c65841518bae0942081c06702050486401878e818b21e40904083818a020a0a0c141010504ee09d8082828f051c04140bb8176020a05fc0bf010502f605e8082829b053404140af815e020a051c0a30105005e00b8150802b00540a840f9802a03e23aecbb910423052249cb9d1772497c60a440b8006049e3da849318021eb40178c6d18ee049c6348c5b0e7a01a420585c90bee17c45ce8c5106aa1d74443440b824e124c0178069219a1edc3da87ad0f322c5423e886d182a31b463b8c6918b61cf46a6893b0816314435887739cba37aa205c677227605ac2054493824e43343b984930be22b1a249c1270ee61eb43da802f039631a462d90cd0f6e1e643c48c5118da1cf43d48b1508d211f460a856d1bd617a453d8eb31b121314443849300820d0c0e08e548f533144636873d0b9217dc2f98493182a437454747898f5a1ed44368d4c8ee71ed401792d48ebb2a1c683871d90da1ac20e5c86d24f1049e3da802f18da1c7409380030f5a1ed463b90cd0f6e19dc9278fbc824f1c743da8c37005e31b40938b9d0bba316c86681cb17a60d3c06e88cf182a1d7400141cb8f6a1eb46348c5b00d231140178c370f6e433409381cb150e341c74287728ebb19dc36541cb986e31b45ce85dd0e7a41949698b970396300238ec7b5186e00bc6368127173a01a43d68c6918b61cf495e8c510d8a1d74600871d20c91d763da80690d8a31443d6802f257a30dc6368127173a17746348c5b219a1edc249871d950e341c4cb86b11eb6529a249cc6d0e7a4b4c5cb81cb819a4d1a093c7b50f5a31a40178c6d18b61cf40348c45219a1c7495e8c510d8a4d7c3c487a903824b4c0938887069a1d72093cc3718b62dec57a8a87132e3b1c68c802b27ce124c0688cdd152239dc5478d630e7a0324305847d03964714093859d177201041a186490e3e08fc41186d88f531e243da802f18da1c749af80690d8a1eb495e8c6918b61cf48668c010692221c543899727ce000c3058aea8f13) (ReplayFast.packedGroup 6 0x1f5c2664237846e2d4c11588691696183c5ab8051047617245a8886709a62d7c2ed8b42847701cc03a805500ee014c02b80c50b8208dc5a988691696183c5ab820500e601d402a807700a6015c06285c10e8e025c049809910c6219c5bf8b5f26f230845098b6f00ba17d40f0823a8c1f025404c876d0c1e552c433886316ce2d0c5af8b7f0d2a23b424f48e39316282211bc237068a412a11bcc5f046e428c4348b4b07be301211bcc5f00e601d402a807700a6015c06285c1012e024c4fa89f100b6341c4318b7f11c621a40f08b4b040a08da471c07300ea015403b805300ae03142e085f515d221a46e28b4a8ad7245c4968b7f16e61f4c8c88e5d21b511be237859a87972d2c4378b7e818b2f5c0628c6b16e6217c5ad84ab11c631ac5b988e711ea23cc4748b5316ce2dec33a87bf24f5031647180c516ae1d3c1e581e100aa01dc02b807500a601cc2b58ae90d9a2dcc3e990db14f6016c5ea90208d9b000c42e84ab16f61efc2479174818b03144328b7710d621cc4388b7f16962d7c63e834d0d9a2d9c94a8bbc8d9b025404c85d50d2a1b7c5258d890d9a2fb2062cbd716e6015403b805700ea014c039856b15d21d2c4388b5f018a000a635c8fd121624246358b7a818b3a543cc8b73012e21ac94a8b7f16ce031434a8f0c98fb239c4748e1916f531ae5a98ab116cd317e4778c0487970f2c5eb495591f230121e5cbed079625544738c650c2a2d4a4aacc6b0796317c4aa4c7787420f14a9b8b5298d70d0c1a98319078a2d4a4aac0b5012602543668a8f1522283c6cb81131686031c6ac87150e1e11a439d875521e51b364438db30e96000c5ab8ce916e50f2e62f8c6b16860d5c4aa885d16f645c418f8b5307420f2c1e6953713ea36244438db30e761b345ab495598ca2d4c4aa917116f531ae62f8c6b16a60d4c632885d16f60c7c1d0953713ea362400188871b661cec5ab92e9057d31964808c6516f531ae1b5831c8ca717942f7865298cb24344858b671a4e2dca62fc5c910e22d7c2e785d916b64a145ab4c53a49e19cc6554b9f8bc217a42f685d516b62d5c5cf8b42980711a48794bed90ba2dea5f3c0dd022115ae2b58b7b10ca2f8642e8b7696f30e5c13c8efb1eca05340a58b79001e14b47a6495591d2238a2b5c56b0f6a21945bb89551aba123c5dec85f16b52556a8d895518be1ed43869519177a147c9b18ecf22e92556a51895497af21945bb4bd5869a21cc5a54b9fa8a62d7a5a8cb67136b174c82a48e390d62dfa3a9c5dd0b9e194e5ad80cb168515ae39d87530ea21d545bb8b5710e621c45a58b5f069a17645b98b77012e024c04c856b151e38f46b18a0f204213140f0846910d641c438a92791dd115ae6d988e711fa000c6a98b7a8acb012c97c437186d23402189c06917c107260388e8d1b1d012e001804b16a2072418988890e1a1c3c23f81e903e6194c0384313809618145a88be71c1d07261898bd703910c4e5a8876900962f9c537404b90ca012c0e48b51005e3b8a025c00316a23194075804b05df0dec065913524320c4c058c5a11ada3dda025c04b16a231946fa8c0301d631c46298b9f10ca0dc44338869016230e45ea8565205a15ac99c8bec80972d446328df5180603ac6388c5300960bbc5cf886917aa0be481242ef80960bbc0758b5118ca0dec2cf85a10a561a0c6b6831a85df032c058cb5118ca37d443382ee80972d4463289b50b3e238c85984f9019a01c4432837110d2012c05848e3936a31942cf8b51019a3a941c7924911c64ac2632c86500061824306804f22822d42177c86905dd31764de87c3287930863a38c20989b1eb4a354b658fe22d92229c93708a520d6a6b87ff155e20d2342c8010ab21ffc342800e98632cdc5788ca08943247c47284a1145615e418184411d1a1bfa3fcc7f913cd1a1638a870f123e06fc84b8067107a20ec49586ff0e02164c3424c298eca4832612cc4311fe30ea611c8eb1809308624687e1225d305e5b388ed180b218c5bf4bf180ce2c8a025c06701d62d443048df51806314c638876f17aa219c61c804b173e40b47528bec81631dbc189804f01612f9e1b88b50936b019c5f88c05136a2f9c6384c0580ce320460b8b50936b26d40338bf1180a30841cd81c9210601a40f9946a9843019c9b44c0580ce227c60249b5913e019c5f892f900ce2d444da839a97e321945f38bf0936b420c33689b4983b457c0074c178ed23202602cb5125f12ff62cc859315cd2fc603392f897cf19ac0014be38ea232025ddc5f3251642ac2d08b15009a020c038849d17752f864be8ab497bb421c364863c92ff1c34a6887cc92fb1d54640480980d251aa1f5c48f24990b960668d58857f11f424781818b4603346ac8d6b11790586549895f1b120b9415f83d50faa09844be415d82ea05c44bf8501040d01863a788871526257c5438d07151e358c0218d9702ba018402f83eb1192232c0c08809217e2a3c6b180430e9e017c0f18161193d0fae3a78887151e358c02183ed07b20fac83681e302c326bc10c823f03a2008a0aec15d02c2044a529c7a114a52f6e1ef802c8c1f183c8684bd99ce24a425ebc865005d2e665cc8bfd179e37746194bcb862a361c866870e977f027c04691c2977b546c3da95190e1a470c23d8471011a027c3c142ef973e30e45ea8c0318a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2c167851907be2d4c00185f516ae17bc95f8b428beb0b3c2e480c506ea2d1a28cc0c5168e2dfc4368b5f0baa17742e78b6705470a8c5a143758ed63842167c3cb169614644c78d97132e0dd45a185f516fe40544368b5f1b922d9c42e8b7b122a0b3a2fac3cb16960f7c2fa8b52931723cc47488f112932d9c3e2cb7b0f77444c5b9451987962d2c0628b470a320dd45a186db16be21b45bf83df1de22d4a1baca910a4e0dd454880c5168e149c635853b16e5183e0a080708a4f06ec0628b47110e1cec521451980ee01d4039805700a60154508860f16fe21b44358b5f0b821b6c5a185190a4d1db65b3868b1f3d149e0628b4703ea149a3a9cce323f114663cc81bb012e02641ba86e116e61cf428c88308dc31efc5f64375818a2d1c6358b730f7e2dec47f890116ce0dd45a946db87962d2c0dd8093012a2f9a30ac7bb17d9183e73b83cb169621e404a809907be2d4c3078b6711e61b7c9f28689080e1a3c3248b5f16c621c46408641028a18f430a938919d9185631e8641028a03145a3946b1fde07cca2b460f87962d2c1ef85a996a60ef61de8bec8a4f03145a3870f0e2a1cec3b58c02899b181c92c80c9199d0ef649783b5077a00e445b4463812a026437086db11e61a2c80a43cb879603145a3800303ea172a203c68b0d2a40521e5c875018a2d1c1ad8a7f07950ffe1ad8a7e87972d0c4398b57079606ec0628b47012601dc03a807300ae025402980550b821d0c8f28a131332044c05a8abe87970f2c5a185dd20e50f2e0628b4710ea2d7c2ea85cf16ce0a8e0f88b5a8377101c5b381bb16a60d245a5907f05462dcc1a180c525322d1a151c1bb16a60d245a59073079606ec5a983491696101c5b3890d068603145a3809501321a5436f8a4d05461d2453f8b56879706ec5a98349079506ee1a180c5168e06ec5b9885d16f60ffc48b8b7f099a2d2c1a78b430b521f5c2318b6a899b03145a381f509610ffe1a1861515d90a8e71e84cd21b506ee0628b4703762fb449083c5158231ea0ddc0c5168e0d0c20381bb16860d3c5a58bed060a4f741e2892d157a11541ff9274837706ec5a5885d16f64f74065800283772dfc2038b670bea03145a38b6906860c8c293924f17da0c144968abd08aa4e140e081bb0b060a8c6be92768a4f2dfc2038b670bea0c8c0628b47060a0d0c42e8b7b078a24b43e2844d08aa50ec9c281bb0a4e49dc15145f5818a3bc45a343c987922dba2d4c8f1018a2d1c5b48b570e92025c04c882f14ee341c6528003257e2d3a203c0c5168e101c5a1835516a6000c42e80870ce62dec3e480f4899b1f5c8224407818a2d1c11bc00303e3032c75e81f124b1031611b8b77099a0d341a9835716962d4c5a185a916be03142e485cf0bb217543a98b5b16ae2d9c6298a64818b16a45af823716ee13341a98b53080e025404c85f516ce23cc34a86df149a38f442f80c516b621745b98d5716f517d611b8b77099a0d5c5a1885f16b621742c38b7a87930f245f640c5880e01cc03a805500ee014c02b80c50b8208dc5bb8745012e02643eb882e8b5308dc5bb84cd069a4212266c23716ee16a42668bec8b53101c039807500aa01dc0298057018a170411b8b770e8a025c0498b7311e21f5c86d8a7b14ee016c7168d891a0e08fc4438205169648242d48722899b13346938b66899b101c039807500aa01dc0298057018a170411b8b770e8a23cc2668d63151e221c00185c90bd2123c81f44cd880e08dc5bb88f300e601d402a807700a6015c06285c10e8a025c049823f204208140f08b4b09622d4c2668c77077627c45a78d0707b2004c68f8b63189a2dba266c07300ea015403b805300ae03142e08097012608dc5bb8745047e08145a5902103c2101c479809506320c7c1ae80b5168617b46cd888689630f14985440796fe101c5b984b116f6244c25fd2270005101e2038b7b096308dc5f0440796fe09045bf8b67080e2d4c48b823716ee2424039807500aa01dc0298057018a17043a28097013212c41e28b9f0c9222d49f287991565101e11b8b7716ce2424039807500aa01dc0298057018a17043a2809701260d4c25f823f080e183a25fc23716ee0d4c039807500aa01dc0298057018a17043a280991ac6016c4fb8a7b18ee3afc0018799091e22ea203c23716ee0d4c5b38909113e01cc03a805500ee014c02b80c50b821d1404b8093013208fc81081ff03c2008c4d88a6d080e31dc4fb8e3d105e34ec75f440796ce08dc5bb8353121201cc03a805500ee014c02b80c50b821d1404c80e706322ba41ae87d1168611942f68518846f000c11b8b7b097e2d9c48d823716f612fc5b38927018a101c5b1807300ea015403b805300ae17040758b7310c62dfc3eb8741012e02645a98955099a415225fc23716f603ac5b985f5097e40522fac5b516ae26d42da8b5700e601d402a807700a6015c06285c1046e2dec0758b730e82219c5af8d3d23c912fe47b807300ea015403b805300ae03142e0823716f603ac5b987d70e82436c53d8e2d1c76412a11bc5b510ce2d7c11b8b73184601cc03a805500ee014c02b80c50b821d0404a8b57097e2d9c2fa8fc91292405225fc07300ea015403b805300ae17042468097012602644318b7f0fae436c2668a7b16c63acc1cd94f908d212fa307c205169517d65a88b568477) (ReplayFast.packedGroup 6 0x6ec5bb82e5012e2d8c1cd80c500a643145ab4053812e2d8c0dd8b7705ca0e6c06294f908d2291405a823b07962d7c039807500aa01dc02980570b82024c04a8099091a176c25e8a131332042c06e904a818b06ec5bb82e5012e2d8c1cd856b16f6405411d83cb16be0b6c039807500aa01dc02980570b8203145a38b67080e175c7cf8a471a0e2a743e787d716e6143c2d48b52812f08ec1e58b5f05b606ec5bb80950132127c0dd8b77012e1814001409783762ddc4318b7f012e03145a382ef16b60dec7198b7286f706ec2938b76812f06ec5bb80c5168e1cec3b7809685df06ec5bb904b04760f2c5af85d103762ddc4318b7f05b6037428a83df21a22d4a11dcb43000606ec5bb8c050b0a06ec5bb860d018a2d1c2b5837b04762dcc49882ee847701cc03a805500ee014c02b82e50b8206ec11d8b7686f716140dd8b770c1a03145a3837b113a533439d8097812e2dca2c2c2e503762ddc0628b470b0a2d8a2b5c1bb16ee000c2b58b630b5616445a145ab87962d7c0dd8b770ad62d8c001898d124e2d9c9dc8b53202a16a6770904a8ad7000c0dd8b7701d62dcc293c07300ea015403b805300ae0b942e0852716fe08ee04b873f141a2d5a04bc3cb16be0b6c039807500aa01dc029805705ca170404b80990475127e5b38407093e412a1e5c1bb22110b6e0dd8b7720aa01cc03a805500ee014c02b82e50b8206ec5bb83cb16f603ac5b9895516a6149c5bf88f716ce03145a3904716ae1cfc3eb93b916c60b6c48d8b5a8a4f06ec4318b76879706ec5bb8c1703762ddc0628b4718be2d4c6118b730ede0ddc537800285cb2f5c0ddc0c5168e0b940dd82a38ed62a020ddc0c5168e2d5c0fa852716e601cc03a805500ee014c02b856b0b821cf41728c6b054606ec7518715048e11a41e5900321e515ae0628b4705ca287a1e5c0c5168e07d4329831c85cb03145a383cb16a60da40fa800310ba0c741728b7a8797149c5b98c6b054607e41e58b4b0376025c04a856b169e0f4c6848eba8ad7000c2b587c917d915ae0628b4703ea3d540668d5917d9149e37080c50a762d1a004c7bf1a8e002228cc5f315d5118e33990f08793181c40843bd891e168c23f90f5063d0b3e3b58c8685470a8c5a782cf0792118c5ab83bd16fe14645a9800310ba2dec48b82be8a330f2c5a583d30db614621dec2a3169e0b3c1e4846316ae0f2c43c88bf077a21da231c07300ea015403b805300ae17041e58b4b018a2d1c2938b5f10da2dfc1f4846316e621742d28b7a8abb1d9455c452780e601d402a807700a6015c2e0874307962d2c43c80c5168e024c04c85a7091a176443b84c3117e282480a89971e423b6c5b3823716850f261e48c6516a50f26635861516e50b3e4358b7f059e23c42fa42cf90e22d7c1518b4f059e2d5c2ec83c9150e263c3e243c990d62dfc1e58b4b10e22d7c2ec8915154e0fa404a8097037627d42188b53119603145a38093013232cc7dd908d0b5e2d0c2938a8f141e130c39d8ab8859f0f2c5a582a3169e21ac5bf83e910e22d7c0dd82cf16a6428c28c89f513e2275c6838fbb0b564252167c2a3169e21c45af856b018a2d1c1e58b4b10d62dfc1f4887116be24545538ca512ba1f3c5b3877116e646441e442a3818a2d1c15183d1059e16a45a983f707f20fec0078b7f131615745ab86cd16e6118c5b588710ebe128c5af8739122a1f3c76b46cd85460b3c1e885a916a6185642e8da316f515761e885a916a60fec5bf898b07ee0fe400783cb10f215745af8877122a29ec553802d16c618545b98d2317d9185604b80990e9220c48c887991e9a2dba2aec98b0b522d4c0dd80c5168e024c03b807500e6015c029809900aa21c42e0874308c6221c5b98a8f150e2a441828a0f1a0e39dc2618d1f09062dbc7e08c550d9a1ad42bc93090aba185479d878b23f644746a446cd93162d9c7cf885d1a8a1a243b68b7a8b5306ec2d490a30a3227d43dd8b568b532434480890b129114660dd90a313ea24545af83bd800617cc2d442cf800617241678b670bd216a45ab42cf8b9203145a385a916ae17bc28c42a3859e1b341de82a30db717242d4c0c5168e0dd40014463812e026439e87d71d390ef615183bd11ce118c5b988fd12162dec2d48b5288c7262c5bf886d16be239c36d8a4b106a2dec889910d16ce1924231483593162dfc0628b47120223fc5a98b670ee2290446e803910691b6e0628b4713261b6c5ba8b42877b0a8c0628b47077a2d7c00189b58be60dd23b6cdb916c50ef61e581bb10f2025c04a85a7122a21dc4fa8a4b117e10c480a8b53077a1db2366c2cf054606ec04b809510d621c45bf8b5f0d9a2dcc478856b122a27d45538431005a46445a98b6316de454427c861528221e3c7a6800f0f9e28f467583b516f524564c98d890f8b1b6c2938b428ad703145a385c90b9e0dd45ad42a383762d5c1518b670bd215ac5a9890d214627d43ddcd89110e1d0c3a48b6b0beb1b345b9456b85462d9c5ab85e910ba2dec0dd83b5073216a4473892d122e2dcc5bf85f50e922dac2b5888716de2a1c5bc8d071a8a2d8a2fac1bb012e02643a18887151e1f5c74d45a9876a270401c88b485472d5c15185a90bea240448587c48beb06ec85189f51b1221744438b7b0e921eea151c0c5168e17942f782a28a3307c45a142cf8796)) (q (ReplayFast.packedGroup 6 0x11d603483b583ee51aa1bbcbef1dc22e2a01fc86710d2219425e8bd306ee0ed4081803f131a222446643b590c6012c43484bd17a603ac5e783b50c2623dc5588bc8876b21a44338bc510c6012c5e3869f06ee3e8c25e8bd301d62f3c4329375154e255c71683b51792249c2da8bc1091a1cfca7d8b0f1aa62f0a1dac869178e219c5e284bd17a603ac431804b0d3e21941bb9375154e255c7d18f210b6a2f021bbc869097a2f4c431804b01d62f3c1bb88e70c2623dc1da8f0317910dde43484bd17a603ac5e78867178a3e8c431804b0006283423a8bc11792136499942578a1e37d41bb83050fee182412b44bd90d2219c2c284d9179212f45e7800310c6012c5e28fa310ca28345e085d30b1e2f3401785910c421fd45e3878f2466193426f9247145d164643288690b1e2f3401784bd179e4c1c0018a0d17821d842c28bc910ce2f147d1886300963f642c88b390a8654fc066866d15425014445859e8b23174c5e38abb24661f3c4fc458f90d216145e48867178a000c5068bc11f46218c02587e11f061d1c59c8ba08b0b21a425e8bcf000615ae3028ac70a871d84293c9bd15fd12f6001886910ce2f147d18863009621944758a0d17823f245e4860516722b1c0948ccf170a07dc3438bc7080e2914a7c8fb328d640ec45690d1055a0a8424fc0832396218c4348ed526360e5a209c7471aa1101e330810287970ebc539439b840a2ee21c7c86f1c490dee746913a85df1a7c0af42e5877644740e142bf8e8a315a14dc3af29050926163829a84770ebc2c74237803239920acc385071a0564830413b88aa0a9c184410b8d6a1ae40074097806e000a04ac1c713bd00de3058d72806b404c3804031812e2cdc018810a8067375409d8176806300c45898003012a2cac01980351d2a00dc599892d09561d446a3953b117a0c0c767403780662c9c04b8b37012a2cac00180351d2a2c5c2f48031162624243a48fa114120f142478d0720ee343c6968b2f16463bdc59f403580662c9c0188b130006025459587990f7e1ed45998b2f006a245c59f87d3046e4a1401b85c9047634145a24237812e2cdc4848b170bd21d246f594211f4102663a48dea806f000c58f809516561d54412403580622c4c3e48d4700061f2c76788b6806700c45588b128063025c59b810b012e2cdc1248b0d0692104c0018037012e2cdc1248b0d069202545958035006200cc4ec8d6301322ccc8488ce903c22c5c3a78d94813300dc04b8b3704922c341a4803500621d2c70940378006026459d8b09006e2c1404b8b3704922c341a48095165600d40188033065e276c5aa81f51b2e043c05a83bc806f00dc59d8099812e026201bc237167e019c5918097166e09245868349000600d401980370b0e48445938b1f16624a5a11bc237164e025c59b8249161a00d401983df2452275c5538095165622e484c415783ea055a124c095208508ee01980370b6e00ac34a8bf1167d060652486d8812f02544328b2a812b025458f8867012e025458f8031006e2cdc001885d1676123c15f9293162e2c143a185ef1c56297450884c108d2060204bc097166e08ec124892f021509265938249012e2cdc04a8b1f10be2c6c2f9894b091e042a124c2e50492025c59b8b170bd23e845048cfb1c550b9604b8b3704762ccc496810a85b71d940fa83c319dd092611d8097166e1cec39e87430e8a2ccc58b8b0903ea0da4681924f0f823bfa11dc097166e092459d823b0e7a1d1459985a5161108ee5898097166e08ec5868349006a00cc01b91ed0e4d092604b8098847702547ed4097a072025604b8b3f10c62cdc08580950e862c5c39e8b33012e2cfc4898e18818b41040f98ece812f025404b8b23006a00cc01b869f0b7228cc66b8d91165e031459b873d0e862ccc58b81bb8f5a3a3c00140c5812e2c8c01980370d3e16e45198cd7006a364459780950e3200bc0018959162e3b8c3a38b08812b025459b8097164600d401980370e4e29744c085b910c61a7c59f4097812e2cdc0628b270baa40bc04b8b37018a2c9c2ea8067167e00dc01986950b6e00d45198cd71b222cbc3a18b170626000a085c85d1675031604b8b37018a2cec08581bb162e176481741bb812e2cdc42f90c5163504f64c085b082171cf42a18b32818b025c04cc85d166d025e0338b3f012e1c6401a8031006e0e6c04c860529f2198423480c516661f5c9b08b0502161ca452e8a1112962c5c2ed84c082171cfc4a58b16818b0e6c3309361073621a45868a6f0686291405a85a7006a00c40198b05018a4ab458b40c592620e6c3308a450c0a160488f8a9f02d6092488740998e320e6c0338b3f006a00dc5938099146628dc4ab8cd713ba2a9c6c88b2f018a2ccc0758b3b11da01641e8901700ce2cfc01a803318e60e3c48c40c5806a00dc3eb872a8133019c59f8b270d2a00cc01b85b8812f025c59b873b006a00dc3b087671666026459388e30189026604b8b370ece2c5c3b08b330ed21cec01a8033006e218c5c687d70e5229744c0809916363ecc591869f0b71031658b85d31f4102662d385cd12c1025e39d8095806a00cc01b91330b9e2c6c2ee8b050bb22c5c049c5c9192501de328820680eb4d9460385e5183101ce13d8273028e04f427b807080af24b47ce800280ab225c61b401f80a6007c01889c880a7) (ReplayFast.packedGroup 6 0xa02cc93306da218c081801d10ce00bc7c7804b10d2219402c812911da316c60a8e8912ae2a9c10f88d107a24f5c3b083af0732227446c844f023e3bd210fc86310ce040c0178f8f10ca0074025812911da316c60a8e891466335c01f933d043e1a543a382050499087e432802f04ae000a094c01d10c6219c081802f1f1e00fc0258865181604a45198cd7167231242468e070d2904a6605821f18910166431810310ce00bc7c7803f0096219402c8c49181604a44638aa712ae087e56d821f12a62e4a094c93306da218c0818867005e3e3c01f804b10d221943e785330252255c5538d4b11960ebc62a8e1d07a223641cc844f02d6203c05784f71ee504a66058c4915b6087c5c982570251016602c8865003a316c4308c1f01d72a842a1405990c6040c433802f1f1e00fc0258059118e2a9c4ab8e891b922e2c4a9800280b324cc1b6886302060074433802f1f1e00fc02588650f9e03ac60a830f0c9a0a6c5178a49154a37244ae8059171624641e892bf075e113c7a0914485371934431810310ce00bc7c789cb0c56137c19c8f7281d724cc1b688630206219c0178f8f007e012c74489bf145e0f441f489cb1232329c14d8d01075e04bc7a183970c66076c14e827f09be3dca00ec00310d203ac1b0886310ce040c0178f8f009621945d487e3154e275c00e837309a610bc7778c2c89a7213c617442f954e255c21780eb13ae007448c886910ce0dcc5cc8aad12be2aa471e8e2d10c600bc5d4803f009628343eb84d30e7e37ac2478d510f322e3c45d8347074218ba269c377180d0dce30683731f7e44dc4578cb4885f040c01f886710ca2fcc5fa8bf91e4237245f78b890c1232bc1b98cb486c324a40018d7f0cfa3b3c6a387cb116900be017800284ab0a440f140ed8b22077a017c56b0c0a00bc86789270cea3c0c12a88b2805f2ce401788630e6a00fc025886710ca03b46178c3317e62eac3eb83df068a40aa076c361085d015650688651cb2218c081803f0096219c02a80ed0d9910be01788630e6a040c5068605007e012c4348ac702522b9c667864f00de10e40fb847709b244a418c80831c8e0a7c059878303f20a548144361941a219472c802f10c61cd40818605007e012c433888d11222b1ca9488ad00aa0a5421786b501db081436d402f86da00ba02acbab0d562eb45d88bb517061a1c5d3402f805e0a543028935113a1cec4318103123600fc025886710d22194506876900a2134c02a80ed085e0d845d38bb517562eb43438b82885f30346178c3d172a03742ed8ab686c321944338863007e040c48d8605126a227439d8a0d0ed221a4025802f00a2134c02a80ed0dc2369c3828439199d03b602586d7085e03b4355405580aa4c7a017c605126a227439d891b020600fc431804b10ce21a44328361045600bc36b842f040a283402884d301da30dc02a8b1d182a42dc5ce85db0de503b6102804b2aaa23ac34f85ff18224b642ed8da111821bca017c3610456218c08189350c0a00fc025886710d22194506802f00a2134c3708c0d185e30f40768b9501ba176c577815f156e255c48c87cf154e38745c346e1941a227439d8103007e218c0258867040a1b3436d8c33180e2e3c3eb834b00861c9401f88630096297c66b805d13ba2aa411e823f01fa23240f082dd12320f4438a844d08fe47ea36dc69f23aa30246208b911db61f5c9e046cd941a00fc431804b10ce219435a87d7186617fc60892d901ba0d2c02185db12b62b9c4c78df28d6b081473988c686c3246c3028103007e218c025886710d2219435a8bb517561aac5d68bb106c23a145538a0d12ae01445d38adb09a62e0a35ac605126a383a355cbb511d62ee234acbb911da2eba198c0dd06960cc2030ca0d1815014e0298c30806300c402980608ca700c40298ae28c9700c40298b6c8c43014c52946158062014c8c746138062014c56145f58062014c40943ab80a600c41d5454580a600c42a240058062014c00245e580a6259a09cc03100a604e2245c03100a6122a060c03100a603022eac03100a6353a2e9c03100a627f21edc03107b50c9e0188053064d1746029883281cb014c07245cf8062014c67b41e38062078a2e1c05300621aaa0c4c053006206221f2c05307c917060188053196d16e601880530fcd16de0298a5a8b5f00c42e145ab80623e122d4c05300623f2a2d2c0311299164601889448b1f00c40298c9e8b0b00c402989788a1f014c0188974897b00c40298dae893f00c4029896e80f700c4029807a80c7014c031447580a625b2203c0531979077e0298968832b014c66a410390ce2194081886310d211d42038a4529f2181424f92a52396052c25e803d055a0aac15083971f6640ec86880af032a077a25ec86710ca040c23a94f9080e127c9528605148a29640b2903b199e236c057449f88ea219c43281030c963ecc4b2447590ce21940818475097a143c15682a105560c6418f889106da534423b849e8a1f0ed425ec47510ce21940819083097a143c32292a50a464772287c86710ca040c841803d111e224c87d84d90a26168c7f780af17ba3dbc31e44d988fe1c2c89544bd90ce2194081946b03de12f495792a508ee194457f44bda1be1c3223ac86710ca040c034946b08ea420ca31802917ba13e403880cd03de01dc3288c991515))) (q (q (ReplayFast.packedGroup 6 0x1244de800327024f5c045808f00de106a047c7cd05564c32045c52d0e164c32024c00300da0334289870b1eaa0122022c87900ce4be442e80030d120114036866d019a144c7a5870b00934d6c9c040458d120f4443c806725f2000c42e89bd0c7a191c33080650c4e420c49c92ed25160a9c1508ef5072e11449c0400590ba380c29f919107a2062c0018005057a12f42c78a1b09d24554042808b1ab205540478406800b1e6442e8e030a7e1f4c45f800310321e045308a79000a0adc46a882b105a2b943a4856f14422854274862322aa021455886971f1d00163e987990f02298453c8a6313262174701853f0b9246440c580030b1a143c25e858f000a258c4c289a3140228845038a1b004a13a48aa8629010a022c24b8d5902aa101c02287490e96220c2b78049105a173c57281b5014a2ac45c980971815011603d89ed0a1e28844b1878114c229e453489a914c636247598887105620a441b82eb052615bc1c584c107e60d3c02240058b92000c8c883d11c06062c3cc885d0e7a01fc3eb84bd0b1e286c27491550c5202146ac81550116101c047878114c629a45308e2d1b1226a453c8de7110e20ac175832505260e2c002408f84b6097c90582de81172b842f88ad8810b30dc2f88c50804b1434012407f8fae14e44638aa7154a38b453087230a7a3d8202ac7d700fe2aa48c882b7057a01549ec407f8fae38f466b882b056a379a03cc295010900fe3e08710807b040c01e847f1f2900f601f808b020604a4952814d028a00f41cb826f15f900f619a803c807f022c0818129254a05340f78318807b022c0818129254a053401f819d00ce0514344800d00fe067c0d4808f220a0c7c18c808d0d5e156c2ab8597243e00f439c81f90d9e0f4421d843f1e9e4be403c88cb154e275c42e8b9b186a2edc1988bd0807b046c399944f0079023e0ec81eb03b601c41cb852d05ce0fdc0478b59001d06a60f38370833f00fc20f407f8116040c09492a5029a00fc0338145035209d41cb8e63011a003403f806710ee4c6c0f5807108f214b4254819e83530034033800f083a3b542ad85571e2609bc038852d10ee067e0478738833b019c95f80cb26ee299418f8b4103b63b5201fca290116040c09492a5029a09d41cb86bf001a00fa094d0830cd218dc1db819e8207022c08186af0d7e154c0ce8129210619a431b819fa27a303c04141298116334c094815d83de05720cec1030d5e1afc1db90830b46334c18b815d92fa1c4a081c00d001e040c99685bd2826166c1db908282070034007808b00ce2d0433085a3010609d4059821b043a21da045c067001a022c34484770a263dbc00781031c4a06a45a0819f218a31bc6308bff182606bc233819d02ba12bc038870d1d1612ac3cc8bb718ce1d346c641af8c7613d420b41a98b7a171431a419f801a11dc7b7819f001e040c2898067168243140d48873190212bc7f78466835311dc289806710ee3a2c1be843900e212ac42e8078833f4ddc94586c882070ebc03383f728261c6c1cb814504d60b1c0388473265a166c5a086eb0dda1142045c00d0116040c0cf90830c7206720cfd3d515320edc007881506c9040e081863d2106067623b94d11f6205763988c808207022c0a2800d21de13ec31c84f5146220549ea8f950b460e5c1fb84391fde25c4724408b801a2a2c32383b7282643ba042c08518c100360a5808b0206067c006911b073e420c5459087033a057428282510a46076ca35415d82960e6488d84f91d520574038400d8352003465c946304e6420a0d4c0190206067c0a58cb0833f052c20483f9033e19045458669227a07dc8948e490b3225c4389418f8fb6429a094c14d0c8903ae490840111c902c63d187a103bd01866278c3527561a2c0338c4280ab510c53c403f801e01fc16880b2805f06bc0d4899b03bd0076001818f000621a4017886300aa219c00e8e99016200bc4318055003a01849c3803f009621945c48b9517260f7c4df8a0d06ed02c6030802f10c6007402a9387020600fc02580dd0162283407582f90bae00ac4ab8aa7100503ae06e8bf718160f7c59240b198760be45fa4061805e218c00e8055270e040c4338f8f007e012c6168ee517e6109c5558e7700c22e3c72092c50bd628346034061803a040c01780fb0006412489b80cb01623efa02ac003003a015403080fb06f24124094406180aa01844338b8f003a30dc431804b005e30b447681031dca21946178f8f1866047c2da8c0680c3219c02a801d186e01840758609258503ae0308867005e03ac30c406192660db4030411f8fae34747f540618ec2227202cc27100e1015602a805901d6040c02a8c1b003a21846224059803a040c6228865005e30ec43188670b6a1a4202ac01d005e00fc431804b10ca01640308b1d0006047c7fb8dc90bfe01543eb860d1729047e017801d10c64b0408188671f1e012c4348865145e255c4e58aa726ea33141d791fc80c3218c081801d009600bc02c92c110ce3e3c4638aa712ae00fc08f85c9000601546e485db00c10156017801d10c64b041b6886502522e5459c80548253486495f80cb1e723de208fc86302060074025802f00b24b044338f8f118e2a9c4ab811f000644dc065860d20c63efa08fc86310ce040c0178f8f10d221942da865480b30db402c918b0c12) (ReplayFast.packedGroup 6 0x17bc1ab8db3151e38f4972930d00de333a053c85d033e003426f800308fa09343cc8251014e180c149873b0e0e1d8c3aa876b192231a462d812716422ee45ce804d18c61394270829b0bba2e5c547871f1c7a335c5e992e51ca24c3424186e285372174001860305261dac5dc870708fa32445ce83570ec61d540938da718c62c8462d8c690e761b443cc84b3186e168466781af00de0a84041912b016607e43638a5714be38b453089dd14f61e04972882b10520acc1ac856f17a62884665832f030e143a053c251049a21740cf800308fa00343118c51014e0a4c39d87070ec61d543b5812718c60a6c9f480cb063e01942ce429b9772316c6348a8f150e335c6839291294e1ac2149ce110005029e0cf885d18a20944126800308fa003431185c90be6182c61b86c5014e0a4c1ff8bb9053619e414e874b18d2168c06689bc853b01343cc847d172e2a3c5438a911c7a265c73b92970dbe120c2af84d70ec61d54972812716410a6e42e8bb910f2000c1ac8f7f219a26f46318c690e962e5c5438d07168a0a5643792f8852721745ce8c3700062f4c17a834f01ba28dc4c0899913ba2a4419788870e76168c05a810f0e2608d40c2c1f51771029e0068623033e217400185f30d8a30dc30585c918a2094412684df0c9214bc2ca80650d0605540b481852552483c7bd80a6830b217462880030cf20d9c5258957063e4a5c01581ef043d029e42e819f173a30dc00680030b1a4aa45dc920f17a60bd406e8a2f146e255c4c089cb133227745258a910c5a0cb4880832f0db2221c0c282350a6a043c2c780a721690946126885d033e000c23e8879001a188c43d887f04a2168c2d086490a5e01942f986030c164af490f93bb0d8a1a0c3d692a902d2318c5dc8d1109ce13945f5920f10ba2e7461b8af517a60bd406e8a2f146e26ac4e589dd0c5a0cb41978133026a0e040fe85f484a3000c06689bd24f24e4c95e80030c0603344de90cd01962e7494a8e110d96316c59087070ed619cc9868bb917a6081471d886d14be45ec61b424d833e000c23e8879049a094412b8275819a2bcc0384257800611f42d086031d1e4af2128c06f000611f474792bd0c06211a126c85d033e000c74a8c5b06162ee43a2847d001a137c126806d00de09440f78bbb186e095c0658083173a2ad47d885dd0906132c5cb8ccf150e31444cb929684af21740378003061611f4311825103de2eec61b8e9518b62ee43a285a30b42192433985c90c1631443628b9715122a1c4e589970c5a4a5c015812f043d09468508002849b067c001847d001a137c38a885d00063a5462d830b17721d1423e81f703de01c45dd80cd162a30dc2d185c90c06182c0b48c51172e2a1c4cb92970056087e24180d1043b3ec4103421b87ae04cc83e928c83d701bc0368cce83cf07e481441b78b92000c247859b0b3e11fc06690f5243506be24e8fb0835318a41c3419f89be0126001848f008a01220cec7632081057600189171a5a22d433e8d468253150429e8e788237120c7d8409988fe14c2047c9091c9e17a4214408b83620d548cb8a2c8093000c8ba847f011d0036024800d09be022c047c003091e166c2d180cd15fe1c540fb81ef062e01c404188bd0a623ec442484c90dea152c2c4408b801a0124001848f27dd012600680458006123c56b40298e16168a006c85d10f2137c0018c4500ce00a4024800d24f238944de8513158e1c2c67a400d90ba000c43c804926ee2e7426f800d005201143658c150bde013c0348c630f32019c97c808b11922a9c5528aa9155a255c6c48a611c7a257c3c0808f18d21d245cb8a2d105607d44b883431e35023e12d885d000621e49bb8b9d008a1b2c60a85ef0da201a4631806725f220644de87c30f8203342898ac71b761c2c0428beb063a465465f826104be0c7c9ad83430a1e0e846008db3139e06dc215408b80d2318c03384df0116000a024c4df001a00a4022885d00d2318c43c806725f2000c98180490117511c3be89bd0f820334289870b1eaa0c7c5f583a102ce0e1431f89ab0d1216b2024c87900ce4be4981885d18a201140348c630f32000c4648aa7154a2aa455689571b12298471e895f0f02096c02489bd0f861f0406685131b76167c23e870b17d6172460a831d063e4d6c1a183a1180236cc3178bb91cfe2e72024c87900ce4be4981885d18a2000c6348099182a252c23e9439215625f42e485a3186e4bb417a85b107fe05744bf8483009a11b4041404590ba01a4631879910f2019c97c80030cc214bc3368c51260626f4634944723222aa471e8099182a11f44be897e8053011431e800d10ba21e40018689008a0124a3581f51772022c04780cd0051023e43c806725f2000c42e859f0b46172423e847f182a01c47bf8e251802232c1a98692811707bc00183150622167c2d1847d08fe11dc038865100ee05dc2df81190dda187a024c04510f201ac01440458092000a006c87900ce4be442e800307a20114045800d27024f5c1ac8f7f005219a484181f7261900a6001946b15fe07dc9578be312fa01c42cd85310dd23da2006c03d001a1c6ca088029001d022e001863d00930ed48414045808a019c42e806918c621e497c8049137a511c634879907a2000c9048aa514c21e0412d808b072e00f419e408b90f2019c97c885d00d2)) (q (ReplayFast.packedGroup 6 0x168a002c4df00060014018816103461f0c12641a38006168c5798e8c81db1f0433980ec82c3000c06689bd0e2a07dc746807101db15fc2984031800a21740cf8bb9014e305443c84df000611a423f847701da00c405a80cb0b3203342cb8083173a2e5c4de807115fe07bc0218357151e2a1c5489009141e341c6cb8c5b2016422408990b70abe068c43688750e064be459a884b27a500c600280ed10f2067c42e800308fe11a440c80a700a22ee43688c1515ea00340b08b9d172e010c1ab8a8f150e2a445498d63141e265c4af900b2112142c29a85731442288c512898703a23d549ad8beb1802083c14387c3080e40240188c5b25f221b485b420f95ea000c1bd8071186e055453580630a1e0f5414b41d190ba000c23b847f177230542c681e103ee07bc3ae821906f601c405182b5186e0554010937f0a1d0586001860702c207dc92c416190ba2ee400185cb1eaa0c7c9ad8bd322b62fac1d08c011b660f4c5438a931966257c6ed9193085903b60cf885d000611fc5dc86d1014e30542e488850bde2e7490c8bb3019631741ae836b1d1a2f4c60081f720123d5418f8c5b17d60e84a2a91d707a62b2c4ea89d70a7a0b844d589f5070e174c216400590ba067c5dc80a7182a137c0018c69000a1f3c07681d108fe05842e485ef173a48645d980cb0b960dac7468f55063e2f4c60082ad17d60e8414f82ed0f26480c3be8c6282c321e40cf885d0006074423b847f08d2137c0538c15177231a400280ed0a822bd4006820f016a032c066808309262e745cb81cf00860d5c54781611ac6283c57f90bf21121dd422e88710c9630da107c85d00060c747aa935b063e0d0c5f58c01074236cc10d82ed151e2a4c6b18a0f12be454c9468bd307aa172c2c28b9d09da010c844820f0e42384a0e8c4df033e21740538c15177231a400280ed00060a6c0e88db3172e0d0c64741d190ba067c05384df182a2ee4634800501da1c54001829b001a2a3c5438a911ac6283c65989971b2e058418e81d104a3181c2d041d1833e1b440be8343000621740538c15053615046348bb9001a2e7402190bf004a086411f81d114d6163c4d78023050e093674685a282fb217400180850b4100960cf885d014e305402183430a82000c2c6882305da13142618ae508b200941ac8a0117a6143c82e918482c32a446cb8a8f141e358c2a08c691772305457a858d016a032c0668493173a4334021835718c642fc08984e1288e1f440be886d0b1e161461b8a0309da03747958823041d03b642e800303c207dc0f78e8d26c22e742f7804306ae28b45478d63141e08644118160800b067c42e8c691772029c60a84df0006001407681e103ee07bc7469361173a17bc0218357145a2a3c6b18a0f0432209c0b0c4c5098611a424185a302433ec404140ed8f32000c38a847f10f2067c42e8003014e1e64076924f261a4d6c91f8bd3016a03345ce849315fe0374800877481db067c42e8c69177230041768353000621e405387990e2a11dc60a84df0e1e1dd40768db316aa032c2e58f55063e2f4c5f583a124062bdc3bd89f118c6341c0908dd325f103b63cc819f001a217443c84df150e341c0768c6302424be48e3900081db2a446cb8a8f1ac60d4c288819f10ba029c60a8af510f2000c3cf877b01da02d40658083173a2d540e78043128e044c01181ab136211d2076ca8913560d4c42e819f15ea00347aa831f17d60e8410d8161071604c41d5400799ae2a3c516400590ba067c05384df00060014631800701da1c5480690cd1d1a2312076c85d182a21e4001847f01da1ee4a9f93cb0eea2fac09092f9049a4c345e982a51a263292126cc0121764b92076c85d000611fc5dc8071019a0c741bd935b068630dc97285d9147229ea003c19f10ba00146318c691772029c60a8af509be000c0f081f703de3a349b08b9d0bde1d745cb8a8f1c7a283c972882b10520ba42af850b0a6a03b4234847f08ee422492780710106028c22e8155241e001c0fe8bd281db000c2d180cd219a14c40384005833e21746348bb90da2029c60a8af5001a000c27384e509c200140f081f703de3a349b08b9d0bde1d745cb8a89151e298471e8781105620dc15981d501da166c2d18085016a192c24940ed88fe11dc03880a302aa03b2002c19f10ba000c002824d0b92181c5cb8a8f1c7a4b9467a8714849b00140cf885d014e3054001824d162a0942126c85d000611fc12682a517a6172c5ce85ef172d09360018a8f049a38f4038828525c90a9642e8bb9069a000c23f8c69145a2e74065831f26b63d541d08c0125ca38dc5f5424d98d22a245478a611c7a1e04972882b04b6493c1524005801a139c3bb80a710ba067c57a80031b4e001423f847700e20a1c15682a1063e02d406585970106124c5ce824d039e02cc5e981f901aa1d742c889ad004500163bb819f1b4e003427084e710ba31a436880a7182a21e4001829b04a217c43038b97151e2a1c66b8d072766001414ec86b25f10946001885d033e029c60a829b18d209341288bd2853717642f78c3725162e72128c85d033e2ee41a6800d014e30540018db315122a3c5308e3d19ae1e04415883725220acc62d8c9120022ee460a8b9d00860d346d98a911b2e2a1c4cb8af514d603741d5849302b60442126c85d1772305400185cb173a) (q (ReplayFast.packedGroup 6 0x188c4368f30824b067c42e800d000a31440728b9d00262f4c0538c150bd202ac1a78887150e265c6e48c37063a07840fa875d1f362ee2072c85d033e004c5e98003019603941a1834d030a0c72072c005001a188c0cf885d014e04943628c370006032c0558c1518a217a426f888715122a1c4e5899700564a5c07280d109062b947d8836b1efe495c07682070b4604bc25240e5833e21740538c15000a31442f480ab110e2a1c4cb8d07001a188c092801317a621e46d692f901ca21ac9f341258006032c8d085f7252611fc23b8ae70d060dbc9cf816f00a207bc01d812481cb2174311886d0d89004e055819f10ba029c60a800518a217a4006862300060394600801318d20744065817f157e1b145dc8353110e2a1c4cb887327cd07466008c510bd22e7433c8355110e2a4473b8e570c4a1e22009c86f002505fe065835d0bee2b9a009c19f10ba029c60a800518a217a4055800d01ca3004001887902862ee41a98887152239dc6cb8a87132e341c311858d25f23cc44b582c30026231c5f585410a1e26140bf835d000621d49b884ab27cd05fe6288b9d0cf2010c67380a482871d9421e40e590f2217460a8c510bd2188c001842106b23dfc0be847f0286483c1d78beb15ce168c32480e5095621bc97c8f3102fe072e43a861e82ff305462d8eab000603ec9458c3727ce241c48e89bf145e1fb40bf89cb211616ba072c87910ba000c1ac8f7f02fa050c23f85a30c92483c1d78beb157e2ee41918c1518a217a43118c69101621bc97c8f31011e393c1ab8a4b149229345238b9d12ae272c71e8d07251618b47d5869922d230dc09a80e5005505f6698930c828721746288c150c46050c437885d0006032c311887310ea1a320a1c85d0006032c1ac8f7f137a12ac29d8c5b27d22a1c4378875132e3cc47448c36815700140cf8879243e21bc0028879033e21740538c1518a217a4006862301562f4c9dd921f257a3054001886d186e1b140a180ed0b461a0c2558c5b0aba0e6c1bf40ed81da000a0a1cc3717a64eec90f8c1500da01ac9a38bb927922e744358ded18b5049e035806d000616849e4861e81db11fc9278dff00e102ae42e819f17a6001443c921f257a029c60a8003019603345ce89bd0a7621ac5dc8c5b1bda375a002c19f10ba029c60a8879001a000c002887d10fe049c5dc80ed17a605f423f8477028602d406580cd01062e7403881cf008602ac61b886d1c4a493c0e540ab90ba067c5ce8bd301ba02ac08741cb90f221740f792f924f20c0c4de9207055e4024631826f18b611ac5f541438396000c23b847f17a62ee460a913b186e07449ad924f03ee07bc91f8071173a07140bb8ded0282316c43592f90d3e050a0e8c1cb000644ec712936110d619920e5c00308fe1664746858b03ee3d549ad8e25272640244368e6882fb049c43f887d0da221740cf887909be07441098c3702fa05840e54213833e21740018bd31772029c60a8229016a032c1098b9c81572644055898e845321e40018e8d03ee19cc2d08f590c0e086e9ad837c83a321740cf8127177221fc43e819f0da2074442e8bd3014e305400193610b462e7405a821380860374087918d1322263c0fe80ab9966265c05540ed800a067c43c860110f2067c42e8005024e2ee443e80a709be000c109821b06b23dfc038847f01d9086e43c819f071e001210cc00302c2168a109c8e7182a000c037806b03ee1f0c2e5930d20122e747128c5b00861c5423482130432215ca7385990b2e443a10ccc150abe15e42628a09132e026c35b88e50d124f9a04dc4110135084e5ce87cf10da305461b90b7082636a48444127833e21e4093835b209e1d94300412790f2067c42e81f510fa1b440538c15001a000c5e981211d1a07c45ce8213034611fc0388087019a300418f913b1eaa0e8461b8beb024e34941e989d50c52415a109c85d10f2000c6349393010e0da423f93bf1d1607446318c5b01ba03cc7388db0824301ac03781f511ce000c04381f12726013c3b289bd0602402446d82530452214a002c6d1033e21740538c1510f20034001800503ea048423f8477010e30040f88b9d009e17bc1aa888715122a3c54389ab19ae341c65989970432021461b8ac7199e084c55f831f1eaa539c5e983a117d647441e981f9070e094c314886d0eae1d949ba92f884270a1c0cf885d0006021c60081f515ea003404181cf04262f4c10d82850166513c12d827117d6318c1e984e709c217041c64285800607e410a824718b64b8c4568b210e49086e89493fd23a207e4a474219833e2174001808718022e741aa80a7009e07d409380b5019a020c03881cf0156084e9c7835b041f084ca4740ab8b4e067c42e80a7182a2e742f78af5001a2f4c17a80dd0c52440424280ab0b4a194a093c1f5157e3d545e98ddd17d5048600281f50e2a067c42e84df000a068c6348e8b18b6000c0538c15053607d4368800d0c46049c63184e5024207440798a5d19ae260454788870686323c42e8c1518b612342d38b9d0d1a3b6ca5341d190ba000c042859a824321740d18e8b0006049c5908c6318d2316c14d81f50da214bc746806524820a845e981d101962e741a78a2d151e335c65d93d103f2120c059812083a321747458c5b03ea2bd4954817d1eaa30041938bea834707d48c1403180ca) (ReplayFast.packedGroup 6 0x9487c8c12804b001400e8bb700ee1cec0018025019a2ad44de8c670e823eb2012c005003a000c012873b0526182c5cd86030be6018461a85c908fa01dc2d1812703ee07bc84181390e1906a65258a4912ae272c2d98b3d0c5904e63248005189e137c00180650a5e483c3418bff265205a40d886dd1496255c2d8821f0b65049e001847d0b464104045c065063d01de39d800300ee046430d808a8233032ca8e408b800a0074609800300ee032c39d8bb70e9a1d1c6338c5909564b8c92c808b2792038c435893c81c75014a9d8e350b05022e00180770e76001400e8c13176e1d3463380250e8e316497180cb02324964255807100a22f4438587ad0116144c9458c610b92310c61a806109ce13940718be9257e4dc4435932906864be46e080e11c62232a071c0032516018461a80cb0b4605bc2898f8d1886313c6098bd101c60f4c0938bfe81c7000c0658af101c6276c4eb89811cee16a42d888a1096d038e07083430466048c068833281c30cac19681fd0402038407180528233304c5db874718b2000c3a68c6709561cec971807102aa032c5e88af10e2640247aa831d08ee1e645f4834306d62ffc8f1939f07a60e9c0b381a9189e4ca490c85c90bee046461a8061040e04e419581f9046250740594139874e0f4c4ea89db153626ac4c08e771c461254857865b0c9a04e20d4d259000501de002801d17a2009439d8003173606a45db81ad18261d343a38c6718b212ac9718071019a00cc10d831c8067000c25592e300e203345aa800509be07bc10984770e1608a42cf865f0be221ac97c8077210e06e401983c31f2a474c4f0407797a22e6c61a80dd13ce03dc6e091d300ee14546214229800607bc109847709564b8c03880cd16aa19dc8418169040e21ac90f887101ee27840cd92b48427000c25592e300e2033404585a30cee197a0d6c34b000a2bc439d84df0006163423e82930be6180c2e48c35189e018406e8e09146e26644ee8ccd065e440410281fd046a316482e8111021e0ec43898149035a02d40f785a30146420c0108c43130a143c271859083531cec00181f5136e00740fa800517362f4439d84df0006013c1098e8b16aa208423f847717fe21c461a822903a24b8c6778f55063e3dc40b38be907420f4c6928ddd0d12275431f89ab0352310a114c01d004a1cec055c5e3000a30d45e88b9b17fe0d1c5aa84df000621ac97c8dc11dc238a40558c4f0d124d644f04213800a0074609802503ea2f4439d800318b20b2439f834306d2319c5ff803f03a23d545f483d303ce30d40f1932902420dea0f1c00517a2304c62c82c906860da45ff800303ea319c01f81d11eaa2fa41e981e7186a061462781e30c9244ea0f3c48d0831078e00282c906d22ffc00181f518ce00fc0e88f5517d22f441e9834303ce3e2416e825303f20cac0f189d483cf2fa41b48bff13e62a6ca958e22830b00145ff800318ce00fc0e88f5517d22f4436881b1030a2d744f981e39536386c71141d180060334677403f88fe00fa0c2cbff1f1a22940338c4d25f237044fd8c6081cb193405640ab80063d540668083115a01c403c81e7289d029e6d68e311389022e0018b150a4d00960028013803a31b2006c2a715a90016001885d001a067c0538c15000a1cec43d888311021d3c3a48743177231a462d81f5028612ac80487c30f5a3a2c5e989bd13ca318c23b80cd1802139c27284e11cfe3d5418f8b9d009e2fac1d083d3002610ac21682dd0cf2094c1bd81f9042a30dc8e880a31a4a275431489ab07c9004e5e98c0117d60f4c57a89f513e6275c4d591d1070a0e1c12f81d50b8100160cf885d014e30540068003000a02ac0728025019a022c5dc8013143e26f44f281d118d1004e42e819f01162ee401280b5001a001462880e5173a004c5e980a7182a17a4055834f110e2a1c4cb8dc9186e2a446cb8d070c46316c0f180d90309078e5ce8c51021a19e42ae871c830b21740cf801317a603945ce834f014e30540028c510bd202ac4438a8f19ae2a1c6598195004a2bd426f800301aa061409285410e45065679492ea830b21740cf801317a603945ce80d5004a029c60a800518a217a4055834f110e2a1c6838a8f19ae283c57a800d09be000c03d8a75024a1c9c3918329032a3514273845b1d2e1fba092c4830249022e01280b5033e21740538c15000a31442f480ab00262f4c0728b9d069e221c5488d97150e32cc5478cd7141e358c57a800d09be000c021925f030e044c06c80d50362022c62d8e071996120c46181259f62122c0e780828117036442e8c51182a17a41a78887150e265c6e48d0710f21c640458dd70652351497c408b90ba3054021822b0bd20d3c4438a8719662a3c5078d630eba08fc78b8291097a078c503856d1fd10096006819f10ba001462880e5173a004c5e980a7182a17a4055834f110e2a1c4cb8dc9024a06140458bb9004a401a0c3c53d0a6a130a045c85d000607d41b48c010aa219242d1847f1eaa2fac18f83d30742022a012c19f10ba029c60a800518a217a4055801317a603945ce834f110e2a446cb8a8719662a3c66b8a0f1ac621e41158043040a332c71d837d0ac21d74197823f030e230c012842104a906160cf885d001a001462880e5173a004c5e980a7182a17a4055834f110e2a1c4cb8dc9186e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31645788c61023607840b2d39f024f1a0c29787148237010c102834b004a365411e80d901aa26ec4dc8cfb1966381c71d81950efa075c24541038206000a070c1f506d21c54297912a818300140198003186a4a2c5cd84b317a2192426f804918da006462c8bff068e030403686730a5e313c0708c61023607d4388876518ce3b2c53e8e56823700145e88b9b17fe0d1c26f80490062310c00c8c59176e08140538a4f25f1038600280311886006462c84df000622b43c7871503ea2edc3ba82050fe6029c63740c1800a2ffc019800325162e6c5e8864909be012463680c118c2531c7468071189e033407081f50e263d543b28be918ce0e9c0e640e1806600140608c61298e01c40ba8003019a4a2ca6940c1800a2ffc019800325162e6c2598bd10032137c0708bb706fa0304081c5f11d1a16840b0877529a103060218005003231641028777068e192426f804918da00c46218af1004a000c627868300d603340b48175063a495c26381e117d236541d380d50181038626f8049006207d4070939f0d0503860fa800517a200cc001928b17362ffc1a3804f0c92137c0248c6d034617c4746812118ce16843cd94d10e2a019415082a701c212241278be903f20f4c711909d0655038600180050032316401284df048e21b4a048c6f1b82020c08d8ac880670014001847d08fe11dc2cc8bfd18260d0c019939f1eaa4d6c18f807117d20e84032829f050e02ae26f8049000a00c4621801918b200943c18c6109ce13840348bd110de21d46378e25186a1f84483406997fe2bc41e9803d149e31bc7128d1f0fc22a9481489ab041202aa01ec48d00060f4c0f391d7173604645db403380062ff41a18477000a11f4609859908fe00c4621801918b200940f081f703ea07bc7468071176e313c0b4820701a20cec5e88205065e36544ed804313022e6c790803b186900c600c80031902067c018866d210619a40fb8809006626f4032862712fd00ce57f80028063067c002806718de0064640800318b2009426f863d0d1200c485993df0b92168c23e8c13006631843f08e7b02f500ce034951928d500c631e9125115a00f200cc01d10e2001461a80331736040c00c87550eae304c5db887317a200c41a580dd00861724012800509be000c05a8595021e46344ca898f03fa283c4cb81871c121214344812702c900c6019810300321d5430f8005186a00640c588730ea21d5c0198103000621ac0708cf50e2a00c418f418b800607dc384824c81c300145cd800306fa06e418e81f71d1900ce08180030c1a17dc303860b033e001400c8757176e1d4463392bd10e62f442e48c6d01c22ffc0c580cb0b464abc7c6803283171724324803380660a72070c005189e304c2b68061186a2bc400180cb004a137c95f836b17d20c740fb87070e125464669841b18c21924621879b1b7a03845258a49149a1f544ab89cb1c7a12548459069075500ce1ef80328207137c024810282bf020c2cf4127800a0d2c06e810f231a263c10089971c1229ac314897300a5040e002801d00321d546098757176e040c5cd804316aa009426f800310e621c45e88c350696037409380b5021e46344ca898f040207f45078cb3132e061c6668e09090a062c344806100a625cc31493591885049e0018ae70b3e16841be852b0e124d6a081c005003a00643a88c670eae2edc636802509be000c0658bb306d62ffc90c85a10e5a21ac29587090e0a31bc7aa878f17d2241463040ed9702081a070c56d1cfa37aa055c5c1070d00660028003003a21ac438887318de30d45e8819f18da00640558ab9176e038403080ed247e0dac0328bfd0e1903b60018b9b16aa0d2c0af8e0917d228dc4ee8ccd07a2329c01c816915fd03860018e8d0cee53442cc80ec8157001400e887317a221c461a886b18de000c5ff91d31b8202ac5cd8b5501ba3b8428a8c4f0cc2310a055c649003a001400181190c362edc0559239006502ae00180cb24b219dc2c58afe80670d140028c13186a313c0308d39117214d455389d712ae02aa00cc01d033e0014636887317a221c461a886b18de137c001801917fe474c6e081ad154e275c4ab8b491736046430d9361176e304c91c8061068a038200cc01d033e0014636801910e621c4435800304262d5410d8103043e11f423b80830b3e0c7c076861f0066071493c8177024e19444f0421f80061c34a688fbd00e1040e00e800510e230d44398bd1173603740cf8b5510d631bc26f800300da11fc25588ad0b4649e403c89ff27be040c31e421b8006493c23f8713062e168a109c003019648fc91785a2837300145e88c6f09be2ffc6e08b4913ae2a9ca3a81ad884e00b434481658c7a310a070d195015742bc070401989be012400c801d000a21c461a886b18de21cc26f800318da07bc87d87130e1e11f423f8799182602ac065836b063e3d545ff91d3055a3dc41e7816717d249643228c4f1f1a2d344f58e2281570d0c0f7801d176e21cc5e88871186a000c5cd8b5506fa0374021935b016a03348c6807103f20a840594019803221cc438801d000a000c10a816518da3a2c50f8ab903de0464059847d08fe0a8402780ab04a607443d682c71eaa0a020b2c1e9008a1c3a093c00302ca48c40a04025833e009203bc1490105009639d8077087a007403b8005176e) (ReplayFast.packedGroup 6 0x1c423b8083010e02cc137829f03da0c62045c003019a001426f82190e2a43340798c6680ab1b2c0014029800a00cc5e8802b00323164001805503ea07bc5db82050052304c23e90ab0206168a014c00500662f4402a81f5176e006462c802b000608140458b9b06960784578802509be046c0218c611b2a08f406c80d5137233ec6598e071c7606543e7812500521e3a045c025000a000ca1c9219182617242fb8c3500c20dfa02ac00500662f44015801918b2000c02a847d08fe304c04580cb063a4d6c7aa834317fe2fa401e90a91869022e0018055000a11f4609847f08d2313c0198bd109be012400c8c59004a2e6c594808b186a03742468ded1d422edc2b68c670eca0302045c00300aa001423e8c1308fe00c426f804918da3e34627803317a2310c00c8c59004a022c0608c671d82035c06688ad10da31841af8c6e81af0c7c9ad8f5507422ffc0e68be8818300146278c6d1032074418e935b06864eec0c2408b8006015423b800508fa304c23f803109be01246368f8d189e00cc5e88c4300323164012870510da31bc90f868f023e319c3b28bb7040a0d2c64e80a718c22ffc3c7935b249e20f40668083240e01c202ac031000a137c0248c6d189e00cc5e8802b1886006462c80250006168c06580cd17361c5438989bd219a319c7608c6100aa304c669835f10da4be202ac00321561dac61a8bb717b23722019c005003200c426f80490056022c01980c10006172c5cd8c6d1886316457880250b46166c06685c910ea1c544378c3519a601843cc89bd219a31bc90f83ff18ce31849e68ab7026e01545db8c9d01b6035c0ff85b68183000c2e58b9b18da3e346278c4318b211f423f8c1316524c345ff93bb0362247480e4033811600140188c4300323164012800303ee07d40f780df08fa11fc23b803301820144038937d06ba29940b6812281bf037c00181ef03ee022c01584df0b46166c060808307221c3206fc00303de022c01580050032316401284df0e0e1c2c2d1859b10ea21bc06680830b9230d40308c6f115a26f47d893cd16f9022e01580050062310c00c8c59004a137c001808b03ea1b2c9b080330b3603842f880df186900ce0fa8bb71736304c021803281c3000c36582190eea1c3206fc0050056000c045936117361b2c60984df009200c4621801918b21c2c10c886f18ce31bc93c8686811700ac00186cb0006172c26f8049000a022c55f835b271e033443a80df18c24efc858847f2045037e0028c130062310c00c8c59004a30d466c848d026e0a52045c005182600ac00c8c59004a137c0018bb7011605d438a871318c21dd40b089bd108621042ce831f227605b437f886f0b9230d4344933718dd022e0028c130006172c5cd80430062310c00c8c59004a00ce2348c1310de21d46378c3519b248cc2468e668057137c02480310032000c019808b00564e7c0b2867301be1c5438989bd24821dd206fc005011600ac9cf8003003200c426f804900660594339817d17fe3a348068c4318b200940708603176e0a4c3b1871510de319c9c9879910ea31bc6c08a95186900ae045803309be012400280311886006462c8025000607dc0f78e8d189e00ac60980c10b4217240e585f714ca30d403080651e4239ec4ab87cf154e21bc3c78c6f243e3bf463040c1800600140188c430032316401284df019603340418b2900e221bc7d8887518de120c2578c35026e2734630402b800607bc0fb8e8d03ea022c01980050032316401284df177630d4030802b019603340418b0300e221bc05b8fb118de319c24187d71cf100ae00181f71d1a00140fa81ef00662eec0308c350966313c5db808b0c92137c0248c6d0062310c00c8c5915e200942d085c90c1604a45cd804d0272095c06081ff0406037c0158a2f12ae2a6c5258ce70db21b7428581b1034e2ffc287920f1442077c1d085710f4e22a206fc0050032316401281290062310c57884df01b6035c32585b709ce037c73c40c1800a000c2d0860b173617240f080311886006462c802509be030406881271d8e120c7d881a9040e1b74097810101fe18b411e805d147d049e001802509be28bc51989cb19ae18b4393812f09060872060c0050062310c00c8c59004a137c01591331466255c2418cd714961c9436c87cf0abe135c3b1878f1911022e01980050062310c00c8c5900062f440608c1301c22edc102808b03ee07bc7468bbb189e30d408185a10c162e6c1a582c48207001461a802509be000c065808317362c0c7d880dd090644ca045c00518b203845db82051886009426f80030116032c0668b9b0e2a0d2c3cc90cd137a31846448c6709ce13943e88a5714be29844ee8781065e332c15e80d901ba03540298c35039e06bc041408b81161c52070c76b190903060028bd10066137c02480311886006462c8003096603042d3848d01c22edc08c81f517363b6c5198cd70206187c16581268207001400181a31d1a319c9f880f381e63182070c48d000637b47038b9b14ba032c4c08f2104a2313a060c4b3000a2f4401984df003231645788025000630d49458b9b018203845db834b040a010c081817503c2365411e80d901aa26e467d8cb31c0e38ec0ca87cf09161e5c12d897a82eb1c5480887128207137c00c80330966040c002800325162e6c5db80490062)) (q (ReplayFast.packedGroup 6 0x3624704885f110e2e4460d834d048d00c60188c4683a3069c61d801d188624246d18c40804f0524622801d1886069c0e6809318561ddc61d8027019e3bc4473891718822eb46238b45069a207a0e6c16f1b4607320abc73b003a310c04b8c090e9e055c5d640cf925a27046ab80ce839b31040e68147035907360b781a7187600746218c4112123f841e281d703a207345478a8719ae341c7fd8bdf1de221c45d692911879073600e8c4310be221c60d834f091e4a4c5c841ad987a007462181ad0e7a31020d6c01d188630f43a28212834b069c61d801d188617b40a48887188a0d5c12684b0821b23cc5f240d9834a036408641a7803a310c42f8c1b035a069c0e68c46836f302400e8c430e9206da0fecd6f1f2906b610c81fd17e9069e0d38bc710e606b410c8bf5003a310c47a8241187a1f5c1158a8f150e341c4638cd7042e2322115cc09003a310c3a488f5036f217444381b71889085e0d68c3d0fae085c00e8c430482302410c8bf507c60f843688e3d08ca158c20985c2842f0904604801d188606b43a48c1b034e2f1c10c8bf511ea2eb421e8235157e0d6c3ab8b91019a30f42f78a2d15462a3c10b8cd704564ce461582518be2333a115c7d71aa106b662081a7178e06b40a18bac835b31040d38bc704322fd400e8c4311ea09046048c1b04561d3c11a8b91145a2a1c68380e904322fd400e8c4311ea444c0d688b1042e30f468f8c3e846b181c1ae8bb2834f0074621885d0482302400e8c43046a1d2410c8bf507be0d2447a8c1b0da231148758587172228b45438d07232230fc3da8d5d034d08d611a8c40849f0c7c18d81f5228509360fa8bac848f04645d64241803a310c42e8240839711bc0e5415f88de057a120c00321d61b2a11fc8530dde215211acd2702dd08ce620801d18861cf47f142318b021d8c4284227844e1e3a114c0730f1d089e1cc807384f209cc039800f09e613f430742258a521472111c3f714a1087e49b85790afe003c92794d708060bf49f6421d803a310c3a787451812019461e421b860a0da42264147803a310c3a58749175a30241b4814684330074621885d15623112109c55d1759069e6598d07003a310c8ae81a68403071c303846319c907f600e8c4306a60d545c881f1175907b6971940483c721ac62341d990d630f20ebc01d188617842f681d3983648fc5c841d190da311a0e6c24102df31140a4c01d10ba310a03bc00300cb28643aa847d0e2607bc4398755156a01dc3d689bd0f7e384430586090b924a54412847d019a144c2d1806502d20c6c1a1886b243e44544f0885d17a630dc5ce80dd17a630dc6288c7102422faa03bc755156a01dc6ac847d07623b3c46240778eaa3844305804d0292182494a882508fa0ec43898ab503de01dc43588ad0f6e24e406685a300ca05bc0b4831b040e07440e6887304920df43fe80f683a30cdc94487e908a20df20a4d29508fa1d5455a8c9702921524a7840778eaa11f438981ef07622ad482d8da70b463fbc03b41cd8eaa3844304929508fa2ad418981cd0e72128c7c941cd900a53c439b84d68397166c2cf84791baa01c20e1c821023248f20dec47f07d506e647393bb097e12620d7cdf90ea64522067c3bb03860b949cf816903b6033a0d6c7bf21221d440fb8de48353101408b41a797222f7c1a7908d07d2461c30a41a38ace1b542f2842c833f007462c4195800a1dfa0c5c15b0369061e3b1847d0c0616040c284dd03e601320c2c60302f73a344a54175952239dc5438d07119d05b61ac857f0af226cc4cf4165860a4c920b0cd051e4503be0de80ef02550576112822705aa0b5c7c341479a063a2c23d924e827319bc292854c82530cb44e9810e824b051c1cc40b9824a02e2093c7df040240a2092c49f134d04865028fba823715bc0318a248187030c634410383b2088a080c00517f503fe3b1861a81e7128c2bb84da812721e463a8b03012631e2074c85d1889038642f8c1a81bf21bc62340dba61215e42bf8259001d035e1f790d4818b4a9c31040c1811a022436440ab976e2f445cd8a4f1bda304a053c6f50dee03a2043ceb908fe021a045c9cb145d01a6246813680ab1d8c149404988c2354201ecdd10105001600e8004806724948b3402383a6008a018c917000600ae0ae8d590cfe33e2014c76b215a14646ac80c4804b1f5c54a4019840a029a002c0050032316401284df000600ac0198bd1005201546099361173600c45db82051bda0d2c61a913b0be2033481d8ccf010607dc4368c6f007a012452f89dd199603f41e886fb17d1012671d8eaf0f9e2b7c630403d8052000c0158005003231640198bd126c22e6c02a8c1300622edc6f68c35227603342f88ccf03ee0a1c2cd847f20760d2c1be91e3225644a41d0829f01562fa2018c005003200ac0198bd1005201546098c59000607d401885a3063a44ec23f834306d230d47aa8bff007a2fa2018c1f5003200ac002803317a200a402a800326c2013c5cd8c1309be0124636803118863164066808b186a17c481d859b199e020c23f812110da021c6378bff068e01a40fc845f18ce1d940f14069800a2ffc1438c6d289e02cc5f48271074e318427384e100d1022e00180cd03ea00149b08b9b17a201546098c59004a123406e85db1db644cc5198a3703f2335c4ee808b08fe) (ReplayFast.packedGroup 6 0x2d52140c01d0bcd09f600e8c8884bf00749294259803a52d212bc01d0959095600e8dc0849b00749c94247803a334a122c01d1ea1090600e92788467007490f422b803a0912114c01d0f79089e00e91e2844b007497a421d803a4af210cc01d2471085e00e8e248427007487b4209803a2ca20fdc01d1605078e00e837c83b7007449d41d9803a2eda0ebc01d189d074e00e8af083a300745ff41bd803a25020ddc01d18c106a600e8bd0828f0074633412b803a24e2091c01d1279048600e8c12823b007430f4117803a30d207cc01d0c39037e00e8b9a819f007443b4073803a1dd2033c01d247a2f4451a8bfe80af1fcc3d68057123e019c039811713061af410f824280e71fcc02b891f00ce03e43d6878f046252ec47084a126c5019e02b891f0fe61eb43c781bd00ce4a7c2bc91c300e654f4007840f297501ce02b891f0fe61eb40de929f0af21e3c033857f0a0623944c186e904da051c001405780ae03e40de82790fe61eb43c78073081e003c2a488d7253d01ce00e805701f2037c0de87f30f5a492c3c7807310da033c84987150ec61d94028839906223e541dc83170a4245340228616819f015c0de87f30f5a492c3c78073019d03e60de87f30f5a492c3c780731a21037e001801d037a1fcc3d6805724961e3c03980df10da019c74780290c3e235c09080cf8732147c7ca405783761fcc3d6878f037a019c08e87631916033c04f87150a3e4d8c02b8117124243b49828f7f00e1015e3f987ad0f1e019c0de80cf013e1c548e1811d0ec6322c3b287510e7603e40dd805710da024c013929f082a239c5cb8a871966265c437923d05e60a0c2698f212861033e3f987ad0f1e019c0de811d0ec6322c07c886d0eca015c04982d110de0b1c12180cf10ba1f9208ec7ad023903e63f987ad0f1e06f403380f90ec604763878bbf212503e63f987ad0f1e06f4645811d0fe61eb43c78c8b037621b40de876500a2074408b892110de090c0d490ed260a215c04f827d08821c5407c812b26c6165c09141d18eca1fcc3d6878f10da21ac6458057037a4a7c489885d05ed06ee43687f30f5a1e3c0de80670aa603048e1945a80af06ec3f987ad0f1e322c02b886d003a304c62784df186a01844358c591d12022c0e64057837a1eb43f9891300ae4a7a0e6c01d00ce009c0308c6d1f1a18aa0dec7ad276d06de1148790817702ec10341af923e1bfa0d6c3bb03f5069e00e893b0271069600e8c3521ee382208fc8f7023d068e2e0863282eb243c569416f80ce009a0b0c9f5154e45942188d8b12d602e20abc043217905460ed82fa82931a3c0898fb8812314bc04841478f1e326c27b8b1500e104862cd8b190a5e14843c7411393961934086c0050c5503a60b0802c81cf3cd403840e192322fa2025c04b18dd03668fb87950f223b542aa836481ab168c1de847f0e1645d2022cf871dda1eb40fe822680531eb43c88e8f0f1e322c94f4027804e2f7c0d3816f077607ec0014027803a310c0138bf500520d4c1aa8bad172200c60fa8ebd000500a60a48c45003a310c0d38c3b005217842f485ed183630245c8848f287100a60018031029231140138bf5003a310c0d38c3b121a00a41ec88bf15ba0114443848f150e2a4454981751a0e39dc4af8e87212a362c7c790ad252630245c881b1003610c40d182b90b1d00c60a48c45004e2fd400e8c43034e30ec486802907b222fc324800310be00c40228887150e2a445498d071b2e257c5338e87212a3e3c3699293085a10c45c883a107460e9415c8545130a273c06a80a4808b0114001873b043a3a8c5d640d5803a310c0d38c3b004e2fd44869077215a30fc6049191295100a6014816e808317cc275402f8c1613aa014c10d17be00a487a87c90a120f341d08c47003a310c0d38c3b004e2fd44868add00822e442f6835501aa00bc80d40d5803a310c0d38c3b004e2fd4486885f110e306c39d8afe808304345ef802921ea007462181bd01c100be1e98a89150e2a4c4d58cb312be376c1c28387085a10ac14480a9005d00a66238a171882007462181a71876009c5fa890d00522e4421a8bad06a61d2c020885f110e306c24780308083311c0148b91086a2eb40138bf5150e32cc0208bc71d860762020c01d188629940704029942e310400e8c43034e30ec0138bf5121a2b742f68355036203a45d681f5063e4e3c07380b5178e30fc0a883d3185600a45478a8715222a4c66b8cb31b2e257c75d8ddb022603649d2843103f2035402082dd0466094c3ab876b187a3024104848b1ca100a600e8c43034e30ec0138bf5121a217c0db8029183503a60138bf5034e30ec00e8c4301d23592086c01d1886069c1dd81fb01c103a61e9901a81bf1fcc48987af035d033e3f9891311ca215ca3382250b0500ae48b802a8063069c61d801d188617a404990ad1811009e00e8c4301d2009c61f83c520ee123c0014027834e00740188027035a051c620801d1886069c0e68c2b0eee30ec0b780cf17be037c5e381571722390c1a7812103c5037e43981ac804f069c00e8027006330940e88c44804f009c5e380df003a310c07481cd034e30ec0138bc71856007462183c500622a1c683810d1f5d00c600e8c4310be06940e94027803a310c0d381cd012630ac61d8149188a009c5ef81d100623e444ae8aa712ae))) (q (q (ReplayFast.packedGroup 6 0x214a0b2c93706060bf474680710ab2071437e40db926e28ac1528257001e0b8422888e50de2090a06ac47f01aa067c49b8121035206ec45f801d034605940ec8747040a3abc52f8cd713ba2aa438781cd04a601c415780db0b324d6a06dc937044206fc0e380df069603f4070826b01b6003c41d94670df1094e0e286770443114437e83d11b6d073649b8303109a3a347ba81c50e05059649b81650eca0c14614804f144e0b5c12941a3917e11fc49b870903460c1461482c3144e0b6478c41a38e12078445f819f08fe11dc49b81a9037607643a382051d5e297c02e81a310a6289c16c8451038a2bfa0d1c2dd060608e403883430c61035623b87512012035433b8afe81ab279c0df8089126e1bf4381901313d220fc182925b04421ce2062c7510ff102960158187033a34dc009402b83761e64052804b01aa067c062819d028e004c3e88003005607440d1812110de06a423e8147033e0c2c38a894f03b2078458341a381aa029402580c50376067c0a387d110da075c08b806116e1022e0b781d7022e07340458f20818b03540cf80a5009605bc0eb879900064a1c009864d0346045c03081d7021a28ec4ab8f21018900ee94584770bee4a2c90c852b06624e7c0b481ef007506ce18d831f03ea078a0d1c0a510da012a06ac0a510d6012a052c00303ae06ec3cc80a501aa004c112819d03660384137819f003a3a3c14c81210e761d9414781d9022e50d40d14299833e3a3c090855d03b21d1c57f8f7f06860a641ac81a885330fa475a428f833e3e0c3a382818aba0762137d00903de1d440d684ab01c208940eb8871022e2bfc9718083249e3dfc9e4920f0686037c50e81a883670354009819d014a1e640d988711de206f603284ab0ea206b443991fb201206f41fc83f70ff60884283925b1da6110c42841bd8ea2402479281ad0732050457f41b381aa004c0ce8225014a075c0dd8799033e00740de81b3022e2f9455389d7257e3bc413780df03b2098c1b781a884c7081483a41b3833e1e642ae81d9018a1d1c0d98a5719ae29845548d1f07a200143c2825b22d906f60cf82250026075c347864d068e0eb20d9ce3b034506b623b870c834721d40d440d581aa06cc052406380c62a941d640638d1e00143f089cb14c20434319908b0f0a146c0998261051e098c1c18063080e16ac0d188d10b1e2aac248854681ab02940dd81d706461a3c76783c70c921e646ab814705560d1c70140a5835a037c0528013019603520d6c0a5002606e445f81d703761e6407d81ad091e48dc0708281037a0a640cf84ab22e90a661bc81d107b206c44fd8d1f074a2aac14c8e7724750a6640c81d306c20a64031436183a20f640e9881906f2018c317828f20f50296451819d0f32029406f8e8f024222fc44f812303a2075c08c836503b2067c00e87471f06045c0bf81a904aa0ac475a40a5917e227c09181bb033a06e40e8858d03ae074c3cc81b106d20d940cf837906c20ea406280a506ed03167478120814b1e8c3d084751312010c3a380a5132a263c66b8d0701890de607d81d100ce0d440a181d886c322fc44f812306ca067c0e881d7036206e41b089fa86cb019450f837886c307440eb81b1117e06e412a83650dba291c6838efd06c10d9645f836504a90da607d836886f34024255875103ee038a1bbc53b03b10dce3cf879d03bd018e0318a710f550dc6437804a84df0c9c192807103ee108c1378ba51ea90c4639d875106210dbe1ac8f7f02fa11fc2cd8e8f06dd0a062e48281129608221b7c87502390db612d878509be0a521b4ce8f04110d9e1ce941302a10c46757819e85e70c44179800e86cb21d4030436190e6067a1afc875022d0d1e55283459396043219ec871022d01d60498285046a01d2165c91f13050a861658b9c833b06ec3cd8146830f061c150814e830f061c0c287c303390ce6301837481d71ffc07542b1856206a41a281d8866f20ac28b882e866b09e41b240258e8200920a4c8ed0291070e3ab81c2836f492c0db433380d61c5a198c6230d0500563118014802f188c00b41538c46054a013c645004d0cb63208026829b053401343298ca2009a193c669004d0c963368026827f04fc0134145828a009a0a5c14b004d0c8e3358026862713d401343118d86009a187c6b3004d0c36357802686031ab401342fb8cce009a17cc663004d0bde330802685eb13fc01342f38d7e009a175c4f1004d0ba6280802685cf13e401342e58e7e1e6c48187d10ada20a453c8a61000a3d82093c3ef024d04e69028138804b23e401242e195621a1216fc24d25c9070e21e81c280330d1400c42d5a7d2004a168c74715890b2e3ae80128593124c00942c5849a46d20e4c60303910b0e3b2867081ab123c06a408f8e92023a15ec345159d0006000864a85730d1c1ee42b791f2235215ac8fb0d350ace969801281e71d6c07942ab861a0872152c92312550a863058758853f180c371428ba8de004a011c28b00450a763dc953e85374d7c0094297a966004a0c8c19119c10a5631e8026852718fc01342918c8e009a07fc0ff000509f60a381d7033e469c09040bb828e067c0ec874104f900ee01d80ba803b007482841b9803a06e2127c01d049d018600e8060815700740554053803a014a144c01d28e90a1e00e8898850b007466c4283803a) (ReplayFast.packedGroup 6 0x4fa04dc0b103761e64015803d0132346c00987a3033e074404d88e7123e012c00e952b03b203e400180e1022e061c090848d0e8e2b240a9813707a21724142859b0b3e40ec23f80c91f0202fa07cc117033e3a1c5538e2d0826036c090409b816206ec3cc802b001200f404c8d1b00261e8c04d80f901c20dc408b819f03a200744778e87154e38b4a7981d9082604a409040f98136045c68d81bb033e21bc0258217003a036c090848d01f2059434f91c7154e255c71694fb1aa204f4154416583760a540b286070b361be42bc8a3082cb0cb40a282950242123415493630b9a04dc39d87470e2207640f981e900e20c4c0aa40f9822e04842468285026e04f414380f918961be42bc825f073104de3918ac9026e295c1e88a6106da0e5a04dc1171a36067c04d886f0096085c00e8165091a04842c082310dfe1be412e861124d505960708117002607440dd8153000604f639d8117030e06b4090874703b23a440aa869f238e2aac09e85c917460a120aac14d0659054e07087231592295c66b83e107c629845548d85238e21842c78295065a0aa44e184df02ce1e1413281cf029a0c4ca84807c8137045c68d81bb033e074440c86d1027e0aa40c3814326c204840ec80df050a12343a383790086054c0b7809b11ca1f3c2098e7914ba297c350869d142201740c482611186064a04dc09b032215e40d7415383a2012c10b83d9159104fe68d8861002504a629d85810ec607b2082c117238e38bc20940b190e6002204cc02b020a0024439802b001200f404c819f0096007405840eb90c20aa206dc187000503561ae93708163085c025800305ee061c43a8121022e471c34f8aa712ae36d411a8284813321bc004403d86420aa4015803d001219dc339817c807b0c8415480db005600243cc80b1027e00f41fe89b3086e11042bc93090aaa026409440a380d2045a01ec00910ea028c015813f037e24dc004803d001e0bf41ac844c807b028c3cc802b027e06fc06a83210552036c49b89e3001202341ac930b0436483c08181ef007a0d02051c1bb0f3200ac09f81bf01aa067c19082a901b624dc8ed8121001211140a986f910b64c242e485f10e76045c05180eb0aaa012c034829482a700ac004857910ea028a09fc3210552036c0158937016200243cc86ff0dfa15e42f880a3126e1bfc2bc89b30afe114417e812881df0be417d80708147028c08b80db005624dc00481bb055221bc02580b102da080492783c1030a0a1433982db095611fc09086ff03b2067c0df87470b4601a419f832c81470024437858d022e036c004802b0f32012c1e2816d249e004c051813f01de1724695822a827f24dc37f8245088a37f2077c04b126e0be4295869f1a2a04fc6cf885105fa205a06dc02b1562002443780090026054c39d87630ea2067c3b2805101de076443a804b01460484015800907fa0bf422980df008606ec34489370f32045c1428c210896157c06880db06b20d02077c1bb02421a24015893700121e642ac810b0096045c0519471055203bc0078579061a156c87680691d1a17247a9828481df0c3c03485c9050a0d8c0774153805624dc00481bb0f3221cc0cf81551366054c3e787e1047e012c17e82ca82a700243cc802b126e05544398153001e0bf40b6885a82ab15e42ad885082a706ec0cf8689126e022435e830f0d720974513804b022e30a4118830303b204843a3806928e20a1426682a8827f1cec3a88763033e39ec09041298252054c4d94129825204fc00781538af235240be413f926e06fc227833b034104a6094813f001e054c2bc8d48827f24dc0df8d74825324dc09481bf027e20e2094c937001e15e46a480711cea43b479e829481b70bf416b885681ab1d444f340c585fa0b4c42b40b1805600241fa893706b20ebc680844d03ee07bc17e8f108157052c187832c814b003c0a583988147067401589370376074c3cc87cf003a1d444f3885310a205e4181857f0b7201c40aa80b08013002400140218d120cb2004c1a9005606ec0e987990b1a0294090800903a203147878013015612ac3a89009143e06b457f92e303de0764158808302aa028c1bd824f24b2174408b82851f2a037c4c480dd01c2010c01083d3025102ae0dd8799005600240628f0f002607440528121015603841d3853b03520f4c0cf81d9056209643a3820513aa336c4d587788157067c0e88121035214ec0ec82b10e8e081406a80ab26c2032c266867325e503560cf81a90096095400e8cda818b00240e881a9005606ec3cc819d028e004c9118675009609541449191154e275c06293ef0b35031633a85f10c0e045c06f8ddd1aba0382004c02b001206745588012801300ac06281eb018a1e6400482750b4103163cc80091a2a029409081a9005617c4303811701be067c6f682808013029401581bb0f3211fc00480130f461e8406a924f0b2e11fc090935b0c0e037c2f881170b26165c2e4847f0352074c38480db060a0c0c0ec80710696010c0aa81c502ee101c4d28165009603146f6819e82cb055438481a901ba108436881a313ce05e409f81b51659036e06e85c9126e153c429885b14621ba437b845108aa095c11182d90686012c070800f211a065c4ed82cd0525035623f802b126e02943cc922f01aa012c0b28a2b054a036c00787091002)) (q (ReplayFast.packedGroup 6 0x3a3c134836f070b08cc7e6826e87070d647bf824302f90dbe05180ce831306241b782be848711fc03787b7039207ce57f871503ea01ca0dfc47f064e168c2cd8ab5093613440f9808282db24dc1ac816d1efe26f40be847f0ce6126c2d18531010613bc38a89b3062e113c22681bf0485053e1ac8f7f029d0ba61178527137a0ba4184c47f08ee1c241c142e985ee1c542d18275010615fc18990fe845f0bdc0e283c3019a05dc2d18977045d06260b683591efe0bdc4de817d08fe126c29881890b4507760ee817c857f0d647bf89bd02fa11fc1938e8f048d0abe15f8bb4846f0ba4194406b86b201ac1e1943f29e60c220eec06f219a0b9c732410ba6c608dc24040a38be22b1c667806f02fa0f040fb8937137a0c0c03e82af03ba4d6c0518275021633bc2cc8ad1155e484a1b7c2f906b23dfc4de817d064e0dba1c1c08326b50be61b585f71765057e301815e829b0c9c87e40bf864e02fa07cc2f90f6e0b9c07c814c8017002c9224381815609cc07741cb9d1a180c0e541098212431a055c0ab01ea003a1bec2f70d9602721bdc6a907da232a1bccdc906ef21b4132437386ea09a2198c87505ad05ce3b185f3008211f4856817309ba15f4198437190d60a021b4c8e906d10db6158802d04c90da613582c311d209941478659053107b643a825882d7217c1444115850209a413282d3162102860f682f7030e21d42f8913b060202741b4829502d6032405088db022a171a0f6c1ed019d027617b88750be20c0404e416b937a05ac422436985ee17c4180880d01390d963f8824486c70c94038436184660a0416b8efd0549039e62a80e683db0bdc055813f01ea07b217fc2f7015603d4403800f04460bfa108c5b90a1e0fbc464408b8422022a09bc211026d00ee108803a85430844150433184220cc21aec21120d50a2e108828a86a30844a5341a78422069a061c21101850216108808485ab084416a433f842242da19dc211288d0cde1088b1c8667084459042c984220b22191c2110cf10c3e1088e98860f084433d429b84220a6a182c2111a650b7e10882de85f7084473442eb84225152170c2111b4d0a5e108829685bb084444a42c584220b1216dc21111350ace10882b2849b0844126420d8422083216cc211172d0b5e10892ec85a7084499e424184220902119c21104650b3610893e6859708449b742c784224eca161c21127ad0ac61089380855b08442b242258422089210ec2110439085e1088216855708448e842a784222bd20edc21103b50a961088c628257084409541238422048a14cc21117a5004e108801285270844600428f84222e72144c211184d0a1e1088c688503084462d426f84223142135c21118e109a61088c1484cb084461b426184220f3a12fc211177109761088bea812b24dc04a41b5864e1ec40da4231827e0e64a09822305e60bd414840958be20bdc18089e323b621d404e40358c061d6c2c0809504623a3415682a710b21fec0df803484af084480042538d3e3d6a058c0b1183909163c887b310a60b1c1834115822a484a118c9370eb602542c090531d1903ce0e28230812b1d6c301809527e601343fd80f31de6090e17e800e827f051479d813e82ab0a54174815484630ecc118423f8e8e01a2118c22308a107061b581c1018e04b2117c477065108ae438811c839f0bcc094c129039d027614a832d01420272110ca55033d086e1ad8642842b095446442119156000a0f9c3130a61046e19b811a83db3cdc00741eb861e003a0f4c3290659046e08d882e839f003c0a5832c824b09ec09241cda81e541488a41b793aa1f3c4d5906e836b0b9c09f8026835f085439c41ab83760024080417182e2059c0d185a281a706a402580df01c2034c08b41a3804e401419641a1881e005a0ccc68b0d1e30e20cbc01d0201064e1ec8514832304742cf41898626020a0c0c2b119060742010c12f004100360668a1f0eae3a2c23f847700e2020c10a800c82cb0b9c3ca4135836e329a052c3af0162457c11180a482670ba43c7401181620b9c7328027052a066400840338c9a00ca098c73f026604c409a840708ea184c78085a5090e1c8a0a9c1e9042a51020a6d411001e0c3c14a40f985ea0ccc07c40b1900a02c209fc14b1f8206da09ec5630fba397c3534137802604840a381d7043a018410c856d0c9a044c0c0412985ea0a5207cc0ef01eb0bd418682948193333c064837a817f0bcc173829481630bd43c740998e821cf40ec403d85ee1b2a000c22f132638b4087934b000100ae530819480131e640158009007a06740098321055219d4911804b156222ec1448873013221d40cf8ab103a201e40dd8675028e045c69b81210e7e35442468cd7150a2aa41ec9459238e038434491f9077e0a5419682eb0626052c1c9814d0422003a04cc7990056002401e819d00260c8415481bb10e619d445d83a124462ac414481d1009601e443a8117028e0764176819f0e821e64911804b0cea074c69b812100e6354424683c914be335c54280df12be2aa41f083e3013210cc353850f03560dca051c083158e02cc1348cce813717242f880a281330d4407a81d0807b002443a87990056002401e80990162026c05f82a906e2045c0cf818702421a2468d80130376074400e88ef1dfa2a9c716841306ed02fe3cc802b0132) (ReplayFast.packedGroup 6 0x430c86b837b232203f47dd849f00f626844e3815903aa099c146805f0bf1064e42e826b001e09b41348277010a0a64161822b02d62174149825d001e21c4132836d0bb2064c06e8aa7051e362408c8db304bd08ae13481e904be01443a7816b0ea24b8c255822b00e22a1c0e0888684ef09b4001800f013e1d4497184ab00e2033419285a308ee027604e817112ed09c6078800284db01dc007422b9a0e00b412b40e382461aec07140a789361c3438a94c71d1a168c2cd808304ea0c5418b84f7014d080e1b586071765029e05390fe80232bfc008820100e20c241388733016506467de90cc80b30044927819104020c244bb8733019a01640594201a98e09d41b185a283231c3c0d68aff053a07bc041832510e24f240c841e98ea22ae20e0c5c903820a0a078c4ab249e1d449718071019a25dc17483250636167c1b5822a813f1d4497187f116ca403c84980f1013e21c45b08738834f0bdc9b041a38be24a4c89d81a70b3504b64358240802301bc1938010813b0ca40d14035806a2794520408590e6003a02ac871001f000c02a885d05020274134812d051e0994007808503d209343d480dd06a107a6140833f04d2099443782991bda3b6c12f8a3319ae021c163409d90ba04b402a8265001e021412e809d051e07a4149828705021cf42ee824d110e2a1c6598ddd06a107a60018923051e177414382810e7a180c437829901ba0dd423e825f009a098c10289d913b644cc66b898109061b042d984d50f9e1a242ba82dd11c904b6042885d050e0a0439e809d025a093402a826501fe09a42ec8887150e32cc0018119046a0baa096c097025a000a0e4c06f039104b630380cb06d6071c09681f100a1027642e800f010a0274147828b05020a1c39e821d110e2a1c4cb826f02de21bc1bc8298821753cc985920f00e607bc0d68082813b021410e800f02de2174140828704de1cf407f82690bd2027444340ff805e000a06dce650e1a147c085402f819600ba042c00f10ba021407f81e901b621bc43682fa83d303fc42e808505260a040078031051e050c14c835d01b609a443681e704c903fe42e8085001e0a040dc826f03d2097c3a280ff05aa2a1c659886f05d503fe42e81e904be09bc04281b90502003c0b780ff04d217a46d98a871966265c1758f21029d07a642e826f010a06e41498281001e018c1478323051607d43b281e904d2013c3a18a2d150e2a4c659895f10de0d741ca82aa83d31d94147829304ba05bc21e8299000620945468264810b2174140800f010a21bc14c811b051e157412f80db04d237b400181738146099208dc2010005021642e8281001e09bc04282690aba097c08d828f10de0a646f68376823709a42f4874302de21bc14c820500060be4132868b06fd027654389971e420dda042c26f050205bc04b828f0aba097c026886f0532000c0b982f104c9018e3b28a4280ab21b4007c09d042e2174140825d04d60ac40078337050e0b1439e8aa3154e2aa455680030b9238b46c48e3d12be1b04391805502320dd41c34055850e1cf414982a704be0b7c232928d05da080c8d18537096a0e941ed811a801f2174135809d05620a4c12e8281042e003c001806304d21d0c02a829903d2097c17582fb040a11ac00c89dd0b4e40a4152826f010a2a4c3e78ac7199e28b40fb828f01960b6c18f41e9813a2174140800f0006085c12e826b0562018c13480550e86350c08c82d3051e4b9c6e940558286015412f406380060a041538763030e11f4137909305a60a94031810080ab1d14135821700aa28b41c28235051d01565438d0710ea0db2007c85d050202740018055001e1cec3a1874504d2097c0c3882516ea0c3a007c85d00aa0a64001826b013a0ac412e8281042e003c16982a51ba611ac0808aa704be1e646c4811906160e1a007c05500062174135809d05620a0410b840b1a863a3c175826905f6275c4ee8aa71526003c1c2405580062174135809d05620a4c12e8281042e050c12f874503d20b4c1528e8715922a9c6c488870b92015443a833e83d30a040a1825f0e8a206420588751d1e0994134833f00ea26fc6d9903704de2a3c5438235141e335c683828f05820dec2ea4179846a07d41ff8abf0e2a165c0d3413398961bfa007c3010b4e1b446e98f151b161f3c3f681330f221e3c2e182e705ea05e4007827704da03bc0f48070813b0274001414f90ea099204ec85d0502053c143873d066e090404e826b04ba084c1b7829905863fc48148aa7040a362412f833902320e1e1348a2d051d0dbe42e826b013a053c120833705020a1c39e8213046a0a3c43a82651d0a177440f421384de1a3c4638aa71b120e1c443414f800621742ae825f0502053c0518187040205b41328269051e37b414c414f90ba157412f809d04d60974140823304de1a3c0a78299161638c46aa414f90ba09ac04e826f0d1e08cc140855d04be1d1443a829b029e221c70582cc813b000c42e828106de0a1c39e824104d60e2c01e82f704d24d84147809d145a084c5478aa319ae0b0c1c18114871721741b7828704d60a0419882c315460e1e14d82f905150cc60958281050e1cf419b824104d601ac0be847f064e166c2e48887150e341c19888c686df217412e80030502157412f874504d6062414c8b0b08d627741528a930816)))) (q (q (q (ReplayFast.packedGroup 6 0x2e4169830504261a7c0b940b98502003c778825f053208141d78031081605747478d7901720a82092c11b10ba00c40078ef1028609ac1fa8d6102da26f410987cf026a0b4a08dc85d0062003c778814304d60624061808f01460b2c1458950820700c40078751007e12ac97181e31f2a01c4066831a81f71d446a187ad016e048c1b240f5875e3584907930b02fa364c0f780af064e0c4c14a40ed9f2a0e641cb81451d4d025e07c82f71f2a025a06cc7ad22b2350c09f80b701b2073c17982910a423e52071c5f1158e0942037c06f03ee44a201fc1f50eca14ec01f89bd019a3d5206ac13f016e06d40918029256a10247e040cb8be22b1c5738ba503ee0942061c189019d02f603185a28103003c77880cf001e00d41d7803126160d641fa8d93020602041a040b983c22e9418f40b7816e0edc0b240ab83b604ca04bc0f5066a02aa048c129004e267417392b4811f06d409f8f9528260e740e7827306c5011e1d783cb07f2049201ac3f704f245b2018c03510ba0a1c01880910e962c0412f4031806a21740618293049a023c14c80b90196099406a8a871a0e2f6c1358371019603545438997151e358c71e885d04ca02e404b808f0532030c0c98035050e0a4c12680fb031e00c412f82df286638543ec804704d102e642e80b90062097a04bc85d0196025c06a80bd06e1035642e82650186023c0c98035049a035205ec85d0196099405e825f0172023c14c80c3032600d4143829301f62a3c54394330e3e358c4cb82690fb61f6470a8047805e011c14489630dca143a04bc85d0196099405e825f0172030c0478193006a093404b80d582d6221c01785d904d1032e42e80bd04be02e400780030193032401d40b9818621741498035050e0bb40478193049a03ec0b780cb050221c413280b90566221c0d3829a81730c1c1358a871526341c4af8d8b0171032e42e80c304d60a6401a8287057a0a4a05ec85d023205aa05cc299052609ac18382b7122222e48b280b90861025e5438d071b12217414c80c3032600d41438293049a03ec1358307056e36b4464881d02c1023e0478003006a217414380c30526046411a802f0236097c137826905da4a3a047c799000600d442e82870186003c08c823502fe299405e802f023609bc0fe886f04d20664324808e8127032c049806f25e5024e1278e8d03f9024601a84bb16ea02441574063864e0c946988f54806b003c01a8063018e000a031c85d006a0dc401a816f10ba025c132826f0d16024c031825f10de0a643a2820506fe03fc13440c7923e032c9b092590b163c14a73840d11be35a204bc86d006b030c007885d006a025c076816a812f025c01a885d04d6030c10b828101fe09a40638265067e176400180e9046a0c1a063c035001e03240014097806a069c001403590ba09ac00780630186046c12f821704de00d4347809705021d4497180c704d2038c3a783850f822a1c06a8d07060e232a063c85d005e05aa04bc26f0e8a000c017803b04d209941c28e0b1e4100d60078063018600d406380970ea24b8c0714097801e018c061885d0236097c01a82690e9e0e145438d07151e335c0638097017a000a04bc12304d6085c18382cb11921f3c04b40d9824604fc8ac809701b20bcc3c6829081db21cc3a892e3019612ac7ca824e819317f4065928b019211fc97940c78f5a26f41dc8145018e25dc88a40bd81aa299419381fc816f03bc0af403582462dd405b87ad02b204fc01a8097017a03b47e040b78ec602dc9718f9500e205140638977098d059609f941307020e720afc13f004e02ac173841682b304fc13d8dab1f2a1ec40b24037806e033a061c00f257e000a01bc3af0461003e0618037001e217443782448187000c061800f023207aa061c86f006f003c01b81590006003c01b803100ce0d0c0fa8abf07fe53cc106807d019a013c041820f04c1024639e9264806f000c048800f006e21740a140858ce6180c03290ad0af60a7c0af903b1ece07bc223930a806f0244042800f068600dc02881c305f2217406141c3838e48b2061c245018621cc1404091800602440e1800e8123000c04881d5001e07c40f54091800653cc92783c303aa021419c838308fe02440f985f10f320ab49e6885d022a0a94015c02b14ad07564f7800f006207540f5c85d04550756018808502560ffca79806b249e21d408e8003012311fc04881f2810b07ac0ea808503d6003c42e8244810b07a40424247864a167a122c25f069a0a62115c299069e0a3a0f5c8730109050e12f8357051d0216042814303ab003c42e819385260d2414c4143810a003c0a1815990ba046e149835304bd025e3c78791048a0b9c17a87c7253d0216007885d010a0a3c1ab834f04be050c14c408590ba003c0428299069a157412f40858236217404b800304d209bc2f4887514ca0b5c9278005059a0afc23f8a2f048e272c686405f85ee180c0af859b0b3e11e43974055861a07aa01ac7631df1003e007886b00be21740078241042e09ac119805504ca00d413485d9010a09c408d8368806b017c12082170466239c00780350005017e007886b00bd03f613282970bba2994147405f90ba0974007826b03260a1c13682690e920214161805f10e209942ec8f0880bf0a643a4826b10e209942ec888715122a1c4d58d071966) (ReplayFast.packedGroup 6 0x1c3d68e8f0012012c0cf80130043045c01080070f5a3a3c0908d4303b2080c0b680df1bda06a2010c007001a045c34f812103ae19347448345145d004e00380e110ea028c17c81a903ae08cc00980de8013000c00380210046045c0cf803f03b200c402681bb0012013c090802b0825013e3b1847d002e02f2026c0210046030c06a80ce8063001c01080230186012c3e7801d014200a2010c003000e012c070803103a20f6410b8023022e067c0108e87154e38b40d58037800e1eb46a18e8f03b2104c0904021801a001c02580e1006207441ec83a70046045c0cf87cf003a1eb46a187910f1e3a3c0ec825b05ce04841008747091a11a401481a705ee037c1429089141628244d5895b00420e22014c123005100c600180c30047000c003804b006200dc06c801d0376085c0cf803f03b221d410a81a9154e38b40118eae806f001c018821703a2012c07083d9006e06ec0048196806f0034003804b0062074407083d9074e085c0cf87ad1a8621d40ec81a90302096410281b7205100c600180070aba0764025819f0312025417c81a903ae08cc06f8205000a004c07080370376002400e877f14c638b4392802386221d1c41281208027001c2ae81d90696067c1028421009620641f4832b205227644eb801d0fd61fb46b18aa70f5a45a4747807b024227443a38156801f001c0e9400d8026001e0078031000e1cec011885d009a0a1c3a5874904be09a475181f51d160034296804f1ea901360118057009a040c001405780460174001404f9f2a11c402782e10399013e00781f50046287c745852d1eaa190c003873b02a62f2a006c00f03ea008c50f8e8b0a5a3d540188065009e0032026c8730047001c007885d05021cf43a2828704be00fc0b54017819a149a005c19b15f5001e003886b00062174003837710ba008c00b833300160934003886f053200c4147829306aa0a0483280dd0e3e1ea412f82cf04d1005e42e800706ee003c0058023007e005c7ca847f10ba0a04003886f0532097c1028031009a0a3c2ee80dd1bda44cc13484830ec624fa011c03110ba0a3c00582930502001c0b7840b00ae21b4126826520ca2a1c4cb886f0532250c6e4826904de11f424d94c70395002e42e8281001e001c1fd8ef1001645b412f825b0492008c152886f06660a6471d8a5714c200143c24017801e001c437803103c601bc0b781b3044e03340f7801706ce0684057401782de0e5c1cc827f015e022400b40399f2a0ee4121402387f634441d78015026a1094469818d030500561d790cd00723ef2005c00f000e0fec8b68d11075e00c402b886d1242002ca828977063e3c14768815111ca023417e935701821bc40798acc8017001c4908057001e0fec8b68d1102de00c40058163031a3bd44de8015002e087c062827f01063c12005c3af08a24d5c1818151063e03347ba4007800621741358031051e001c1418023053208ac0058293042e221c5438cb310e22d24132400b90ba00c4011822b0532001c0328269050609ac14782a7001e3bc412f804300ba0a1c1208887151e2a1c5488e3d141e341c4cb8d9701ae002c02f82a50676380c41b85690212143c0ef806901ba095a034c269051e097c021811102b60b2202fc00f1de20194018828f10e2099412980dd05fe0294164811d219a02d4123405d801e3bc41d7806500621d4425592e300e221c406681bd063e1c2c2d085a30cee0472011c873000f21741358031051e0a04011829306aa0174143800705320c1c55182bd0b9217bc1b9825e800f008c02e885d050e00c41478293042e0a04135800710ea09948328d131d09001e02f805d00622174147802305260d5410b8069007a0df41348007058d01a642e805f00620a3c011829306aa085c135828b110e2a1c683887506c1017e42e805d066e008c10b829304d600c4147800f10ea09948328a871a0e471c463809705ad0176011821710ba0a4c140826b0062003c01f805d0532078c0408281001e00fc12f8299040a00c4205815d1d1e35e415081e1174a0c7202ec05d00622174147802305260d5410b828104d6017c1528075030e09a42f78069029d01d642e826b00620a2c13788871a260eb202fc05d10ba008c10b8293050209ac018828f081621d47478265067e01d4832869f1fa10176007803f10ba008c149828104d6017414c805f01030a941658e2f1ab5017e018800f011e02dc187405d801e008c10b885d052609ac018828f01aa21d41329065151e2a1c66b8d07022a061c1b0402390ba0a041358031051e003c778825f00460894120816d030e028c14c82691bda0992011c85d0062003c778814304be0a04135828f01720cdc02f8213010a0a641028081054a0b2c1828a5714be335c35286a314c201744ee8a8f1552084400282d9135a0cbc3c28023020e08f2040c00f1de2102c040815d014e038c6bc83090539021642e826b01720cdc018800f1de2050c02f8213009a0ebc1408d61070621d40be82a504ca03f4042806904d1017e05c885d0062003c778814304d60a3c02f80bf0596335c54782d9145a0a2c01e8268817f003c20580350102073c05f806380c61664100405f8062003c7788143075e0cc41ac8d6100be03d40378ccf02161bb4375813a81732174018800f1de2050c12f828104d6046c0928299040a)) (q (ReplayFast.packedGroup 6 0x531c0bd40198006004c006800703ae067c02587d7000207441ff81d901320bb400b8f0b06bd005e00480070026003401780df03b211f40eb81d1049a1e640ce849b298e2eec08b8a9d15562ab473b895f0042229c0ba400590da04da000c007033e000400c81bb002e00740038013001a04844368005022d007600680090026001c0d481bb0fa2067401181d9013200ac71d40198012001c000816f033e005c0d4801903b200a408b801d024201cc6f6829d01be0dac87d802d1246080c0e3823b27921edc06d402d800e0024006801303ae0874019401d800e06a40b78003000e003408b801d005e075c03080df03f638240898a2e805321b4000401790de00060048007002600340cf804b04821f5c00081210e7e00b40d48017033a06ec01a8ef10052076201ac007002606a43eb80318062038200bc0090026001c01681a9002e067c00081210e7e012c3eb82410032076410280350d02045a01ac009000e00040cf8121002e0064039829d0096000c003800d00260be407180df03ae1a3c326811e805b00240038013002e0004090819f00961f5c12088750bbe045a00bc00700120034009819f0002048439f804b0fae005c0ce81bb006a07640168029035100b60038017000204840cf8875005a045a01ac009000e004c006819f0002048400b81bb0096067412087d71de20384016811710ea06a4018c3e9020100b6003800d002606ec002c0050891005e01680cf0026001c004819f0032076401681a9040a0004039804b0fae0904001800703520be445680df064a0d2c00b8035039d00b60068009000e004c000801900e60a7409082410096067c1ac887521f6045c7e481d701de0e0c15485cd1d061a240aa832d052a08dc0ee4019810e000a000c009000e004c006819f00961f5c00c81a9000206740dd802303b20264014c02b1d5d008e167800280030004001801d80120ce423e8603014e531c8668e8d019a167200cc00100060d647bf81c902f90006009800d000e067c02587d703ae05240008002802f001c0d48d9d01c10006009800d000e00040d481d7033e012c3eb802f01be005c08b806103f63c1c54e401780260024003847d033e012c3eb89b5029a17cc02081d904ea2c541028799219a02ec01581ba80030024095806b02fa000c00680070012004c23d81d7033e012c3eb8241005e0ffc0df814d064e037c0fd81d901321e643db811700c2168c78581bb28b202d4171807f193a2a9c0ff822d0001004e0048007028d0026001800910d6001c004875125c6008c0718117003a00640e880650242005c02582170d3e004c0d48bdb154e255c0d2925901bd0076004875125c6008c7468019095601c400b816f002600740b8824e804700244358007001a00640eb81d10096004c0d480231b5a1a3c0898aa480470024255875125c601c400b83250b4611dc04e801d8032002403280fb013d0066003800909561d449718071002e01940f480f1249e07640288977241e070443581a90096006410180e31d1a071406f81170b4605dc17784770282038200cc007001201943a880170956493c435804b241e06a4971807103d201440e081d901e208cc9e480df0032045c08e80dd05de167c28a80e102d2449a00cc8710011004e43980098006001c0098117004600740e8819f030e048400c81a90012037c0338ded03ce07641e980288013001c00c81a9033e004c08b8023030e0484246801d03a20024063811901c2475c0ec4029807e0382011c007001a00740e8800902de067c0eb81b90c9a004c08b8061022628bc5248f21024203fc010c00700c2075c06f81fb1c7d0076003819f0aba076400e800910de06a400981170006001c101818701be37b4090401d8006001c00480130aba07640cf886f035200340038061022e05bc0eb864d000a04340458a3b0242275c017826301bd00664378008802721b4004c003001a001c00980090096067c01f81d90042085c00c801d0292075c0c38121020a0034003804b0012006400e814903ae0084009803f01c60edc0fb8875044d00660038021042e004c01f81d90012012c0cf87ad1d1e04843a38019022e1a7c246802300521f3c2674029800e045c3d68e8f18aa492c746880d008a0a141e880e88047001c025869f0f5a3a3c090821703ae00a479087cf1f850066003819f002600fc0ec87ad00420744004804b019221d40d4815d03c635e4065801903ad00860068007002600fc0ec80090096067c95f8021037600740a481d7030e028c0908031022d008600380090096067c3d68e8f0042001c009803f03b24afc06f87ad1d1e0484021819f0e8e002402580a310ea075c11981a90d1e08141a580230f9e3f044638047154e01f402d85fa80471e3c09a8c8b04464c147bf80e68027000c00380e10096067c016801303a2085c7438aa713ae38b401d80370046045a01dc00700960f640d54023800e07446a181ed03b1004e0068007005a0024025819f0aba004c01181d9022e06ec0a481d7030e080c0908031850a08fa016c00701c20024025819f003a1eb46a18e8f03b2048401181d1042e0f640188117091a00b40748aa704320a144eb823504b100c6003804b003a008c0e88d4303b21f3c0708009006217c40718ac703ee21d416d82268063003400381d700761a3c98e80de8047) (ReplayFast.packedGroup 5 0x2400380130376067400c81a9000207441268220800b00340048007002600640d4800103a2067c007800503b208a404c818105da081400b812100e622b414e806d019a0ee47aa824f03c2075c11c8a831bd1005e004800d000e00640008005045205746bc81a903a20934017847d01be531c5dd8117019e05bc00b818503ad005e072800c800b001c004800f003200040fa811901be019c1678121000a005c43681170036038401c81b3063203344568243219a01c412581e51749006e003819f0002074400c83e70351005e0098009001a001c007811901be0b3c002812103ea00640d4800103a209340cf804b03b609543eb88c9154e2a946cc8a9b022e068c07185f10c9219cca6381391c463d5407040058012001c09081d7002e00140b740178012001c009819f0e7e0064000824d009609543eb87731191003e003800d001200640008799001e08a400b801d012600e403981e3115a06b43184017801200340038019035200040e8824d033e075c00b816f149e1934056802d01be00bc090401780260024003800103a2076417680190302067c0d4824d009609543eb8017235a29dc13e400f8012001c009800d0f4a1e9c3cc8019035200040e8824d033e07d408c82a31d461c5406f806702421cec234801b001e21b408b828501ba12346cc8edb1d4227d451988271036158c5078cd70572444426087290416007a007c00d0012001c007801308fe048406f87a50f4e00640d48001049a067c02582550fae23245538aa51c5a36644d5811703460bdc2cc81b31eaa0e8407081311dcd006e003879903ea1c542348ea30e760a8c09080010032046403380df033e075c104801b02de21b40168116803700240038013001a00040e881b10ada1e943d38019035209340cf804b04aa1f5c4648aa715562ab47598e7712be131400d82b5209a4e9432e801e803321bc001800d0026001c0cf804b0032048400081d10042038401181bb004a0764168835e804b003400980070012067c00c812100960084070802303760b940eb82350fae1cfc000824d06b607d455f94f3267244a406680e31d1a333c08b81fd0136133c29485230d1202ac148402380120034003801300320484000824d033e21d408b8fc903ae08d404b82850dcd0086004800d0026001c0cf804b0fae00040e8824d074e0f6415d803b155a257c010823501be00940ec835b2162008a012c009000e004c0e8824d152d008e004835b02f22ff49df40218026001c006804b033e006409081d71f920d7a00cc86f0006004c0038019033e012c00081d1067200f40ec801d004a0d7a00ec0070012003423e8603033a))) (q (q (ReplayFast.packedGroup 4 0x5409a401d8002001c0068005003200441d780a50f6e43343dc80ed028a4f241fc82231b5603dc17a8afb094e3ec40754011800221ac00480010026003400380e1001e0764096804b000a06a41f4801103a206041d382ed0972049c90189f513e627c412d89d71356341c8dd8ddb138a3b9c6c5918901a207e409780a910c202cc02982a908ae020c1034011800e012c0708005035200740088003000e000400781d90406037c14182ef06790046003801d003e000411790cd0021007e19082a8803b0024000800d000e00140d4804b01c204b40eb801d0c9a1a3c1a38d54803b0024000800d000e004c0eb80050352012c070812d003a048400f82a90cae006408b8061228e257200fc00100b21edc866924f064a064200ec0770001006e0778154803321c4000400f800221ac0008007001a1d5c50f81f51eae43340078f55019a03aa007c00d000e03ac0038001001e27bc0e8821b02320a0c43880d2801f000c0008a1f219a27bc745821b0eae019408c8477019a0c940d9859f10e2059c19680271ed616ec3c381af15f5001643980018006001c00980190352067c00281bb0fa2003c0ec82cf0232048406f873f0002045c14280dd009100064368013001a001c004819f000a06ec3e8819d00320004126804b002f0954080400f801a) (ReplayFast.packedGroup 3 0x10ac1d08aab1cee2a9c4ab869f00ca089c09081f7034a037c26681d70c9a4582005c0070002012c00a801110e6002c3db90cd1f2a03b40a29413073a26743c58290801700240008007003a0aa4008887303520064025801503a204b4058915f0296002c090801f01f201547ca8ed51b5609cc00d401f800e0034009811703ae018445c865719bd002e00080110162052c3aa8af9053a1c3c23d847100e207bc00580ec803b004400e87b7219a3e541928fbc803b001c000801110e6012c00a80b122be052c048832700c500560018009000e000400e80050352006408b8011025a4afc06f828301ba145455b83d10f9e)) (q (ReplayFast.packedGroup 2 0x4f478e804301ba0d2c0808195024e0fc4531849f1326269c088818b021d0056004800b000e003c00880050352012c03c82410061004600580070375003e005800d0012001c0ce400b800221ac00180090002001c0068013009600540e8812d000a0954007818103b20bb400c8117001606a45ed8aad12be) (q (ReplayFast.packedGroup 1 0x1c002804b00f2090400b80030012002c0038001001a003c0088013002a21c408b8ef103b2108400281a9009601e41208065257e048406f82830e9a) (ReplayFast.packedGroup 0 0xc435800080070024005800f0022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474032 : (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) p2474032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3632,Z903,Z903⟩,⟨Z1567,Z4100,Z1567,Z1567⟩,Z2258⟩,⟨⟨(R u71 Z303 71),(R u58 Z3066 58),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3831,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,Z2377⟩,⟨⟨Z533,Z3277,Z533,Z533⟩,⟨Z1202,Z3941,Z1202,Z1202⟩,Z1895,Z2486⟩,⟨⟨(R u7 Z695 7),Z3401,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1431,Z4014,Z1431,Z1431⟩,Z2054,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z3689,Z945,Z945⟩,⟨Z1587,Z4118,Z1587,Z1587⟩,Z2275⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 Z3171 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z3880,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2395⟩,⟨⟨Z569,Z3299,Z569,Z569⟩,⟨(R (R u90 Z1321 90) u122 122),Z3960,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u70 Z1940 70),Z2613⟩,⟨⟨Z735,Z3446,Z735,Z735⟩,⟨Z1481,Z4033,Z1481,Z1481⟩,(R (R Z2167 u105 105) u122 122),Z2761⟩⟩,⟨⟨⟨Z141,Z2896,Z141,Z141⟩,⟨Z977,Z3749,Z977,Z977⟩,⟨Z1621,Z4136,Z1621,Z1621⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u90 Z453 90),Z3220,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u7 Z1129 7),Z3905,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1823,Z2420⟩,⟨⟨Z612,Z3315,Z612,Z612⟩,⟨(R Z1369 u89 89),Z3978,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1974 7),Z2654⟩,⟨⟨Z777,Z3515,Z777,Z777⟩,⟨(R u90 Z1518 90),Z4065,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R u123 Z2204 123),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u58 (R u57 Z2952 57) 58),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z3803,Z1019,Z1019⟩,⟨(R u65 Z1670 65),Z4159,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2356⟩,⟨⟨Z490,(R u123 Z3256 123),Z490,Z490⟩,⟨Z1168,Z3923,Z1168,Z1168⟩,Z1860,Z2461⟩,⟨⟨(R u6 Z650 6),Z3341,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1406,Z3996,Z1406,Z1406⟩,Z2016,(R u114 Z2684 114)⟩,⟨⟨Z845,Z3591,Z845,Z845⟩,⟨Z1543,Z4082,Z1543,Z1543⟩,Z2235,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2846,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3652,Z913,Z913⟩,⟨Z1572,Z4104,Z1572,Z1572⟩,Z2263⟩,⟨⟨(R u71 Z311 71),(R u123 Z3083 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3859,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1751,Z2382⟩,⟨⟨Z537,Z3281,Z537,Z537⟩,⟨Z1212,Z3945,Z1212,Z1212⟩,Z1905,(R u114 Z2583 114)⟩,⟨⟨(R u7 Z704 7),Z3415,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1452 u61 61),Z4019,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2062,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2880,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z950,Z3708,Z950,Z950⟩,⟨Z1607,Z4122,Z1607,Z1607⟩,Z2291⟩,⟨⟨(R u1 Z379 1),(R Z3182 u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3884,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,Z2401⟩,⟨⟨Z577,Z3303,Z577,Z577⟩,⟨Z1339,Z3964,Z1339,Z1339⟩,(R u70 Z1947 70),(R Z2619 u59 59)⟩,⟨⟨Z749,Z3477,Z749,Z749⟩,⟨Z1497,Z4037,Z1497,Z1497⟩,Z2175,(R Z2778 u50 50)⟩⟩,⟨⟨⟨Z164,Z2902,Z164,Z164⟩,⟨Z994,Z3759,Z994,Z994⟩,⟨Z1631,Z4141,Z1631,Z1631⟩,Z2329⟩,⟨⟨Z460,(R (R Z3233 u59 59) u61 61),Z460,Z460⟩,⟨(R u71 Z1142 71),Z3911,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1831,Z2430⟩,⟨⟨Z619,Z3319,Z619,Z619⟩,⟨Z1382,Z3982,Z1382,Z1382⟩,(R u71 Z1988 71),Z2664⟩,⟨⟨Z786,Z3525,Z786,Z786⟩,⟨Z1523,Z4069,Z1523,Z1523⟩,Z2223,(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 (R u121 Z3029 121) 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1031,Z3809,Z1031,Z1031⟩,⟨Z1693,Z4163,Z1693,Z1693⟩,Z2360⟩,⟨⟨Z501,Z3265,Z501,Z501⟩,⟨Z1176,Z3929,Z1176,Z1176⟩,(R Z1874 u5 5),Z2466⟩,⟨⟨(R u70 Z668 70),Z3372,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u90 Z1412 90),Z4000,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2023,(R u114 Z2688 114)⟩,⟨⟨(R u114 Z875 114),Z3603,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨Z1547,Z4087,Z1547,Z1547⟩,Z2240,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2855,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3658,Z925,Z925⟩,⟨Z1578,Z4109,Z1578,Z1578⟩,Z2267⟩,⟨⟨Z315,(R u123 Z3087 123),Z315,Z315⟩,⟨(R u6 Z1069 6),Z3863,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1758,Z2386⟩,⟨⟨Z552,Z3291,Z552,Z552⟩,⟨(R u90 Z1306 90),Z3952,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u6 Z1915 6),(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨(R u71 Z720 71),Z3433,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1457,Z4023,Z1457,Z1457⟩,(R Z2139 u41 41),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z3719,Z958,Z958⟩,⟨Z1612,Z4127,Z1612,Z1612⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3204,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z3896,Z1110,Z1110⟩,Z1798,Z2411⟩,⟨⟨Z590,Z3307,Z590,Z590⟩,⟨(R Z1347 u59 59),Z3970,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1952,(R u123 Z2628 123)⟩,⟨⟨Z758,Z3491,Z758,Z758⟩,⟨Z1509,Z4042,Z1509,Z1509⟩,(R (R Z2191 u41 41) u59 59),Z2782⟩⟩,⟨⟨⟨Z190,Z2906,Z190,Z190⟩,⟨Z999,Z3763,Z999,Z999⟩,⟨Z1637,Z4145,Z1637,Z1637⟩,Z2335⟩,⟨⟨Z474,(R (R Z3237 u59 59) u61 61),Z474,Z474⟩,⟨(R u71 Z1150 71),Z3915,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1842,Z2435⟩,⟨⟨(R Z628 u69 69),Z3324,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1392,Z3988,Z1392,Z1392⟩,(R u71 Z1997 71),(R u114 Z2674 114)⟩,⟨⟨(R u1 Z795 1),Z3550,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1534,Z4074,Z1534,Z1534⟩,Z2227,Z2807⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 (R u121 Z3039 121) 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z3817,Z1037,Z1037⟩,⟨(R u114 Z1722 114),Z4167,(R u114 Z1722 114),(R u114 Z1722 114)⟩,Z2365⟩,⟨⟨Z510,Z3269,Z510,Z510⟩,⟨Z1187,Z3933,Z1187,Z1187⟩,Z1880,Z2470⟩,⟨⟨(R u70 Z676 70),Z3378,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u90 Z1416 90),Z4006,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2034,Z2692⟩,⟨⟨(R u90 Z882 90),Z3614,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1553,Z4091,Z1553,Z1553⟩,Z2250,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z3666,Z933,Z933⟩,⟨Z1583,Z4113,Z1583,Z1583⟩,Z2271⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3097,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z3873,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1772,Z2390⟩,⟨⟨Z563,Z3295,Z563,Z563⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z3956,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u6 Z1924 6),Z2594⟩,⟨⟨(R u71 Z727 71),Z3439,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4028,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2161,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2890,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z3735,Z973,Z973⟩,⟨Z1617,Z4131,Z1617,Z1617⟩,Z2311⟩,⟨⟨(R Z446 u26 26),(R Z3208 u125 125),(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u7 Z1120 7),Z3901,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,Z2415⟩,⟨⟨(R Z602 u5 5),Z3311,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u123 Z1357 123),Z3974,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u7 Z1967 7),(R Z2643 u113 113)⟩,⟨⟨Z769,Z3508,Z769,Z769⟩,⟨(R u90 Z1513 90),Z4046,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R (R Z2196 u41 41) u59 59),(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2910,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1003,Z3787,Z1003,Z1003⟩,⟨(R u1 Z1644 1),Z4155,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2342⟩,⟨⟨Z480,Z3246,Z480,Z480⟩,⟨(R u71 Z1156 71),Z3919,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1849,Z2456⟩,⟨⟨(R u6 Z641 6),Z3333,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u90 Z1402 90),Z3992,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z2003 71),Z2678⟩,⟨⟨(R u65 Z821 65),Z3577,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1538,Z4078,Z1538,Z1538⟩,Z2231,Z2812⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3052,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z3827,Z1045,Z1045⟩,Z1730,Z2369⟩,⟨⟨Z526,Z3273,Z526,Z526⟩,⟨Z1194,Z3937,Z1194,Z1194⟩,Z1886,Z2482⟩,⟨⟨Z686,Z3385,Z686,Z686⟩,⟨Z1420,Z4010,Z1420,Z1420⟩,Z2045,Z2704⟩,⟨⟨Z898,Z3618,Z898,Z898⟩,⟨Z1563,Z4096,Z1563,Z1563⟩,Z2254,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2843,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z3633,Z905,Z905⟩,⟨Z1569,Z4101,Z1569,Z1569⟩,Z2260⟩,⟨⟨(R u71 Z308 71),(R u58 Z3067 58),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z3832,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,Z2379⟩,⟨⟨Z534,Z3278,Z534,Z534⟩,⟨Z1204,Z3942,Z1204,Z1204⟩,(R Z1900 u69 69),Z2487⟩,⟨⟨(R u7 Z697 7),Z3403,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1442,Z4015,Z1442,Z1442⟩,Z2059,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2869,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z3690,Z947,Z947⟩,⟨Z1593,Z4119,Z1593,Z1593⟩,Z2276⟩,⟨⟨Z368,(R u58 Z3175 58),Z368,Z368⟩,⟨(R u70 Z1095 70),Z3881,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2396⟩,⟨⟨Z574,Z3300,Z574,Z574⟩,⟨Z1322,Z3961,Z1322,Z1322⟩,(R u70 Z1941 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z739,Z3469,Z739,Z739⟩,⟨Z1483,Z4034,Z1483,Z1483⟩,(R (R Z2168 u105 105) u122 122),Z2762⟩⟩,⟨⟨⟨Z161,Z2897,Z161,Z161⟩,⟨Z978,Z3756,Z978,Z978⟩,⟨Z1622,Z4137,Z1622,Z1622⟩,(R Z2326 u125 125)⟩,⟨⟨Z454,Z3221,Z454,Z454⟩,⟨(R u7 Z1130 7),Z3906,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1824,Z2421⟩,⟨⟨Z613,Z3316,Z613,Z613⟩,⟨Z1375,Z3979,Z1375,Z1375⟩,(R u7 Z1976 7),Z2655⟩,⟨⟨Z778,Z3519,Z778,Z778⟩,⟨(R u90 Z1519 90),Z4066,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R u123 Z2206 123),(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 (R u121 Z3026 121) 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z3805,Z1022,Z1022⟩,⟨(R u65 Z1673 65),Z4160,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2357⟩,⟨⟨Z493,Z3257,Z493,Z493⟩,⟨Z1170,Z3924,Z1170,Z1170⟩,Z1863,Z2463⟩,⟨⟨(R u70 Z661 70),Z3351,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1407,Z3997,Z1407,Z1407⟩,Z2017,(R u114 Z2685 114)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3593,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,⟨Z1544,Z4084,Z1544,Z1544⟩,Z2236,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3653,Z916,Z916⟩,⟨Z1573,Z4105,Z1573,Z1573⟩,Z2264⟩,⟨⟨(R u71 Z312 71),(R u123 Z3084 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3860,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,Z2383⟩,⟨⟨Z549,Z3282,Z549,Z549⟩,⟨Z1213,Z3946,Z1213,Z1213⟩,(R u6 Z1909 6),(R u114 Z2586 114)⟩,⟨⟨(R u7 Z706 7),Z3424,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4020,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2063,Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2881,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3710,Z951,Z951⟩,⟨Z1609,Z4123,Z1609,Z1609⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3198,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1102 70),Z3885,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2404⟩,⟨⟨Z578,Z3304,Z578,Z578⟩,⟨(R (R Z1344 u25 25) u59 59),Z3967,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1949 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z751,Z3479,Z751,Z751⟩,⟨(R Z1506 u26 26),Z4038,(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2177,(R Z2779 u50 50)⟩⟩,⟨⟨⟨Z187,Z2903,Z187,Z187⟩,⟨Z995,Z3760,Z995,Z995⟩,⟨Z1634,Z4142,Z1634,Z1634⟩,Z2330⟩,⟨⟨(R u90 Z463 90),(R (R Z3234 u59 59) u61 61),(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u71 Z1144 71),Z3912,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1833,Z2432⟩,⟨⟨Z622,Z3320,Z622,Z622⟩,⟨Z1383,Z3985,Z1383,Z1383⟩,(R u71 Z1991 71),Z2665⟩,⟨⟨Z787,Z3539,Z787,Z787⟩,⟨(R u90 Z1525 90),Z4071,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2224,(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 (R u121 Z3036 121) 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3810,Z1032,Z1032⟩,⟨(R Z1718 u50 50),Z4164,(R Z1718 u50 50),(R Z1718 u50 50)⟩,Z2361⟩,⟨⟨Z503,Z3266,Z503,Z503⟩,⟨Z1178,Z3930,Z1178,Z1178⟩,(R Z1875 u5 5),Z2467⟩,⟨⟨(R u70 Z670 70),Z3373,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u90 Z1413 90),Z4003,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2025,(R u114 Z2689 114)⟩,⟨⟨(R u90 Z876 90),Z3610,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1549,Z4088,Z1549,Z1549⟩,Z2241,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2856,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3660,Z926,Z926⟩,⟨Z1579,Z4110,Z1579,Z1579⟩,Z2268⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u123 Z3088 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z3864,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2387⟩,⟨⟨Z553,Z3292,Z553,Z553⟩,⟨(R u90 Z1307 90),Z3953,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u6 Z1918 6),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3434,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1462,Z4024,Z1462,Z1462⟩,Z2154,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z960,Z3721,Z960,Z960⟩,⟨Z1613,Z4128,Z1613,Z1613⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3205 u122 122) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1113 7),Z3897,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2412⟩,⟨⟨Z596,Z3308,Z596,Z596⟩,⟨(R (R Z1348 u25 25) u59 59),Z3971,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1958,(R u123 Z2629 123)⟩,⟨⟨Z760,Z3498,Z760,Z760⟩,⟨Z1510,Z4043,Z1510,Z1510⟩,(R (R Z2193 u41 41) u59 59),Z2783⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2907,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z3764,Z1000,Z1000⟩,⟨Z1638,Z4146,Z1638,Z1638⟩,Z2336⟩,⟨⟨Z475,(R u123 Z3242 123),Z475,Z475⟩,⟨(R u71 Z1152 71),Z3916,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1846,Z2439⟩,⟨⟨(R Z630 u69 69),Z3327,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1393,Z3989,Z1393,Z1393⟩,(R u71 Z1999 71),(R u114 Z2675 114)⟩,⟨⟨(R u1 Z798 1),Z3572,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1535,Z4075,Z1535,Z1535⟩,Z2228,Z2808⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u123 (R u121 Z3040 121) 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3823,Z1039,Z1039⟩,Z1724,Z2366⟩,⟨⟨Z521,Z3270,Z521,Z521⟩,⟨Z1190,Z3934,Z1190,Z1190⟩,Z1881,Z2473⟩,⟨⟨(R u70 Z677 70),Z3380,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u90 Z1417 90),Z4007,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2035,Z2693⟩,⟨⟨(R u114 Z884 114),Z3615,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨Z1555,Z4092,Z1555,Z1555⟩,Z2251,Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z3670,Z935,Z935⟩,⟨Z1584,Z4114,Z1584,Z1584⟩,Z2272⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3098,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z3874,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1773,Z2392⟩,⟨⟨Z564,Z3296,Z564,Z564⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z3957,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u6 Z1925 6),Z2600⟩,⟨⟨(R u71 Z729 71),Z3441,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1478 u125 125),Z4029,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2164 u105 105) u122 122),Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2891,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z3737,Z974,Z974⟩,⟨Z1618,Z4132,Z1618,Z1618⟩,Z2317⟩,⟨⟨Z448,(R (R Z3209 u122 122) u125 125),Z448,Z448⟩,⟨(R u7 Z1122 7),Z3902,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1820,Z2416⟩,⟨⟨Z607,Z3312,Z607,Z607⟩,⟨(R u123 Z1358 123),Z3975,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u7 Z1968 7),Z2647⟩,⟨⟨Z771,Z3509,Z771,Z771⟩,⟨(R u90 Z1514 90),Z4047,(R u90 Z1514 90),(R u90 Z1514 90)⟩,Z2201,Z2787⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2911,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1004,Z3789,Z1004,Z1004⟩,⟨(R u1 Z1647 1),Z4156,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2343⟩,⟨⟨Z481,Z3247,Z481,Z481⟩,⟨Z1158,Z3920,Z1158,Z1158⟩,Z1850,Z2457⟩,⟨⟨(R u6 Z644 6),Z3335,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u90 Z1403 90),Z3993,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z2004 71),Z2679⟩,⟨⟨(R u65 Z824 65),Z3578,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1539,Z4079,Z1539,Z1539⟩,Z2232,Z2813⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u58 Z3063 58),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z3828,Z1048,Z1048⟩,(R u114 Z1731 114),Z2371⟩,⟨⟨Z527,Z3274,Z527,Z527⟩,⟨Z1196,Z3938,Z1196,Z1196⟩,Z1889,Z2483⟩,⟨⟨(R u7 Z688 7),Z3386,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1421,Z4011,Z1421,Z1421⟩,Z2048,Z2710⟩,⟨⟨Z899,Z3619,Z899,Z899⟩,⟨Z1564,Z4097,Z1564,Z1564⟩,Z2255,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2844,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z3645,Z907,Z907⟩,⟨Z1570,Z4102,Z1570,Z1570⟩,Z2261⟩,⟨⟨(R u71 Z309 71),(R u58 Z3068 58),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z3854,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1748,Z2380⟩,⟨⟨Z535,Z3279,Z535,Z535⟩,⟨Z1207,Z3943,Z1207,Z1207⟩,(R Z1901 u69 69),(R u114 Z2579 114)⟩,⟨⟨(R u7 Z700 7),Z3412,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4017,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2060,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2871,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z948,Z3696,Z948,Z948⟩,⟨Z1595,Z4120,Z1595,Z1595⟩,Z2278⟩,⟨⟨(R u1 Z370 1),(R u58 Z3177 58),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z3882,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2398⟩,⟨⟨Z575,Z3301,Z575,Z575⟩,⟨Z1327,Z3962,Z1327,Z1327⟩,(R u70 Z1944 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z745,Z3470,Z745,Z745⟩,⟨Z1484,Z4035,Z1484,Z1484⟩,(R Z2169 u122 122),Z2767⟩⟩,⟨⟨⟨Z162,Z2899,Z162,Z162⟩,⟨Z984,Z3757,Z984,Z984⟩,⟨Z1627,Z4138,Z1627,Z1627⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u90 Z457 90),Z3231,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1132,Z3909,Z1132,Z1132⟩,Z1825,Z2422⟩,⟨⟨Z616,Z3317,Z616,Z616⟩,⟨Z1380,Z3980,Z1380,Z1380⟩,(R u7 Z1978 7),Z2656⟩,⟨⟨Z781,Z3522,Z781,Z781⟩,⟨(R u90 Z1520 90),Z4067,(R u90 Z1520 90),(R u90 Z1520 90)⟩,(R u123 Z2213 123),Z2793⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 (R u121 Z3027 121) 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z3806,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u65 Z1679 65),Z4161,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2358⟩,⟨⟨Z495,(R Z3261 u125 125),Z495,Z495⟩,⟨Z1172,Z3927,Z1172,Z1172⟩,Z1866,Z2464⟩,⟨⟨(R u70 Z664 70),Z3352,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1408,Z3998,Z1408,Z1408⟩,Z2019,(R u114 Z2686 114)⟩,⟨⟨Z872,Z3596,Z872,Z872⟩,⟨Z1545,Z4085,Z1545,Z1545⟩,Z2237,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2853,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3654,Z919,Z919⟩,⟨Z1575,Z4107,Z1575,Z1575⟩,Z2265⟩,⟨⟨(R u71 Z313 71),(R u123 Z3085 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z3861,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1754,Z2384⟩,⟨⟨Z550,Z3283,Z550,Z550⟩,⟨Z1214,Z3949,Z1214,Z1214⟩,(R u6 Z1912 6),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3427,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4021,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2117,Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z956,Z3716,Z956,Z956⟩,⟨Z1610,Z4124,Z1610,Z1610⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u65 Z396 65),Z3199,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3886,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1796,Z2409⟩,⟨⟨Z579,Z3305,Z579,Z579⟩,⟨(R (R Z1345 u25 25) u59 59),Z3968,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1950 70),(R u123 Z2625 123)⟩,⟨⟨Z752,Z3488,Z752,Z752⟩,⟨(R Z1507 u26 26),Z4039,(R Z1507 u26 26),(R Z1507 u26 26)⟩,Z2179,(R u114 Z2780 114)⟩⟩,⟨⟨⟨Z188,Z2904,Z188,Z188⟩,⟨Z996,Z3761,Z996,Z996⟩,⟨Z1635,Z4143,Z1635,Z1635⟩,Z2332⟩,⟨⟨(R u90 Z466 90),(R Z3235 u61 61),(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u71 Z1146 71),Z3913,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1837,Z2433⟩,⟨⟨Z625,Z3321,Z625,Z625⟩,⟨Z1384,Z3986,Z1384,Z1384⟩,(R u71 Z1993 71),Z2666⟩,⟨⟨Z789,Z3543,Z789,Z789⟩,⟨(R u90 Z1526 90),Z4072,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2225,Z2803⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 (R u121 Z3037 121) 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3813,Z1034,Z1034⟩,⟨Z1720,Z4165,Z1720,Z1720⟩,Z2362⟩,⟨⟨Z504,Z3267,Z504,Z504⟩,⟨Z1181,Z3931,Z1181,Z1181⟩,(R Z1877 u5 5),Z2468⟩,⟨⟨(R u70 Z673 70),Z3375,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u90 Z1414 90),Z4004,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2028,Z2690⟩,⟨⟨(R u114 Z878 114),Z3611,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1550,Z4089,Z1550,Z1550⟩,Z2242,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3661,Z928,Z928⟩,⟨Z1581,Z4111,Z1581,Z1581⟩,Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3095,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z3866,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2388⟩,⟨⟨Z554,Z3293,Z554,Z554⟩,⟨(R u90 Z1309 90),Z3954,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u6 Z1920 6),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3436,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,Z4026,Z1468,Z1468⟩,Z2156,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2887,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z3722,Z961,Z961⟩,⟨Z1614,Z4129,Z1614,Z1614⟩,Z2304⟩,⟨⟨Z421,(R (R Z3206 u122 122) u125 125),Z421,Z421⟩,⟨(R u7 Z1116 7),Z3899,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1804,Z2413⟩,⟨⟨Z599,Z3309,Z599,Z599⟩,⟨(R u123 Z1355 123),Z3972,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1962 7),Z2630⟩,⟨⟨Z761,Z3500,Z761,Z761⟩,⟨Z1511,Z4044,Z1511,Z1511⟩,(R (R Z2194 u41 41) u59 59),(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2908,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z3784,Z1001,Z1001⟩,⟨Z1639,Z4153,Z1639,Z1639⟩,Z2340⟩,⟨⟨Z477,(R u123 Z3243 123),Z477,Z477⟩,⟨(R u71 Z1153 71),Z3917,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1847,Z2444⟩,⟨⟨Z633,Z3328,Z633,Z633⟩,⟨Z1394,Z3990,Z1394,Z1394⟩,(R u71 Z2000 71),(R u114 Z2676 114)⟩,⟨⟨(R u1 Z804 1),Z3574,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1536,Z4076,Z1536,Z1536⟩,Z2229,Z2810⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 (R u121 Z3041 121) 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z3824,Z1041,Z1041⟩,(R u114 Z1725 114),Z2367⟩,⟨⟨Z522,Z3271,Z522,Z522⟩,⟨Z1191,Z3935,Z1191,Z1191⟩,Z1883,Z2478⟩,⟨⟨(R u70 Z679 70),Z3382,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1418,Z4008,Z1418,Z1418⟩,Z2042,Z2698⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3616,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,⟨Z1561,Z4093,Z1561,Z1561⟩,Z2252,Z2835⟩⟩⟩,⟨⟨⟨⟨Z35,Z2863,Z35,Z35⟩,⟨Z937,Z3680,Z937,Z937⟩,⟨Z1585,Z4115,Z1585,Z1585⟩,Z2273⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3104 u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3875,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1774,Z2393⟩,⟨⟨Z565,Z3297,Z565,Z565⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z3958,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u70 Z1935 70),Z2601⟩,⟨⟨(R u71 Z730 71),Z3443,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4030,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2165 u105 105),Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2892,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z3739,Z975,Z975⟩,⟨Z1619,Z4134,Z1619,Z1619⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u90 Z450 90),(R Z3210 u122 122),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1124 7),Z3903,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1821,Z2418⟩,⟨⟨Z609,Z3313,Z609,Z609⟩,⟨Z1365,Z3976,Z1365,Z1365⟩,(R u7 Z1971 7),Z2652⟩,⟨⟨Z772,Z3510,Z772,Z772⟩,⟨Z1516,Z4063,Z1516,Z1516⟩,(R u123 Z2202 123),Z2788⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u58 (R u57 Z2947 57) 58),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1009,Z3791,Z1009,Z1009⟩,⟨(R u1 Z1653 1),Z4157,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2345⟩,⟨⟨Z484,(R u123 Z3254 123),Z484,Z484⟩,⟨Z1163,Z3921,Z1163,Z1163⟩,Z1851,Z2458⟩,⟨⟨(R u6 Z647 6),Z3337,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u90 Z1404 90),Z3994,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2005,Z2680⟩,⟨⟨(R u65 Z830 65),Z3579,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1540,Z4080,Z1540,Z1540⟩,Z2233,Z2814⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u58 Z3064 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3829,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u114 Z1733 114),Z2372⟩,⟨⟨Z528,Z3275,Z528,Z528⟩,⟨Z1198,Z3939,Z1198,Z1198⟩,Z1890,Z2484⟩,⟨⟨(R u7 Z691 7),Z3388,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1426,Z4012,Z1426,Z1426⟩,Z2049,Z2716⟩,⟨⟨Z900,Z3620,Z900,Z900⟩,⟨Z1565,Z4098,Z1565,Z1565⟩,Z2256,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2845,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z3651,Z911,Z911⟩,⟨Z1571,Z4103,Z1571,Z1571⟩,Z2262⟩,⟨⟨(R u71 Z310 71),(R Z3077 u59 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3858,Z1057,Z1057⟩,Z1749,Z2381⟩,⟨⟨Z536,Z3280,Z536,Z536⟩,⟨Z1210,Z3944,Z1210,Z1210⟩,(R Z1903 u69 69),(R u114 Z2580 114)⟩,⟨⟨(R u7 Z703 7),Z3413,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4018,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2061,Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z949,Z3707,Z949,Z949⟩,⟨Z1601,Z4121,Z1601,Z1601⟩,Z2285⟩,⟨⟨(R u1 Z373 1),Z3178,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z3883,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,Z2399⟩,⟨⟨Z576,Z3302,Z576,Z576⟩,⟨Z1330,Z3963,Z1330,Z1330⟩,(R u70 Z1946 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z746,Z3472,Z746,Z746⟩,⟨Z1485,Z4036,Z1485,Z1485⟩,Z2170,Z2768⟩⟩,⟨⟨⟨Z163,Z2900,Z163,Z163⟩,⟨Z986,Z3758,Z986,Z986⟩,⟨Z1629,Z4139,Z1629,Z1629⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u90 Z459 90),(R (R Z3232 u59 59) u61 61),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1139 71),Z3910,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1828,Z2424⟩,⟨⟨Z618,Z3318,Z618,Z618⟩,⟨Z1381,Z3981,Z1381,Z1381⟩,Z1979,Z2657⟩,⟨⟨Z784,Z3524,Z784,Z784⟩,⟨Z1522,Z4068,Z1522,Z1522⟩,(R Z2218 u105 105),Z2794⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 (R u121 Z3028 121) 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z3808,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4162,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2359⟩,⟨⟨Z500,Z3264,Z500,Z500⟩,⟨Z1174,Z3928,Z1174,Z1174⟩,Z1869,Z2465⟩,⟨⟨(R u70 Z667 70),Z3353,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1409,Z3999,Z1409,Z1409⟩,Z2022,(R u114 Z2687 114)⟩,⟨⟨(R u90 Z873 90),Z3602,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1546,Z4086,Z1546,Z1546⟩,Z2239,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3656,Z924,Z924⟩,⟨Z1576,Z4108,Z1576,Z1576⟩,Z2266⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3086 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z3862,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1757,Z2385⟩,⟨⟨Z551,Z3284,Z551,Z551⟩,⟨Z1215,Z3950,Z1215,Z1215⟩,(R u6 Z1914 6),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3432,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1456,Z4022,Z1456,Z1456⟩,(R u58 Z2136 58),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,Z2884,Z88,Z88⟩,⟨Z957,Z3718,Z957,Z957⟩,⟨Z1611,Z4126,Z1611,Z1611⟩,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3200,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3895,Z1105,Z1105⟩,Z1797,Z2410⟩,⟨⟨Z580,Z3306,Z580,Z580⟩,⟨(R (R Z1346 u25 25) u59 59),Z3969,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1951 70),Z2627⟩,⟨⟨Z755,Z3489,Z755,Z755⟩,⟨(R u90 Z1508 90),Z4040,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2188,Z2781⟩⟩,⟨⟨⟨Z189,Z2905,Z189,Z189⟩,⟨Z998,Z3762,Z998,Z998⟩,⟨Z1636,Z4144,Z1636,Z1636⟩,Z2333⟩,⟨⟨Z469,(R Z3236 u59 59),Z469,Z469⟩,⟨(R u71 Z1148 71),Z3914,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1839,Z2434⟩,⟨⟨(R Z627 u69 69),Z3322,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1385,Z3987,Z1385,Z1385⟩,(R u71 Z1994 71),Z2667⟩,⟨⟨Z792,Z3545,Z792,Z792⟩,⟨Z1531,Z4073,Z1531,Z1531⟩,Z2226,Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 (R u121 Z3038 121) 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3816,Z1035,Z1035⟩,⟨Z1721,Z4166,Z1721,Z1721⟩,Z2363⟩,⟨⟨Z506,Z3268,Z506,Z506⟩,⟨Z1186,Z3932,Z1186,Z1186⟩,Z1879,Z2469⟩,⟨⟨(R u70 Z674 70),Z3376,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u90 Z1415 90),Z4005,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2033,Z2691⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3613,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,⟨Z1552,Z4090,Z1552,Z1552⟩,Z2243,Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z3663,Z931,Z931⟩,⟨Z1582,Z4112,Z1582,Z1582⟩,Z2270⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3096,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z3868,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1769,Z2389⟩,⟨⟨Z562,Z3294,Z562,Z562⟩,⟨(R u90 Z1312 90),Z3955,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u6 Z1921 6),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3437,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4027,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2158,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2888,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z3724,Z972,Z972⟩,⟨Z1616,Z4130,Z1616,Z1616⟩,Z2306⟩,⟨⟨Z434,(R (R Z3207 u122 122) u125 125),Z434,Z434⟩,⟨(R u7 Z1118 7),Z3900,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1805,Z2414⟩,⟨⟨(R Z601 u5 5),Z3310,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1356,Z3973,Z1356,Z1356⟩,(R u7 Z1965 7),(R u123 Z2637 123)⟩,⟨⟨Z763,Z3501,Z763,Z763⟩,⟨(R u90 Z1512 90),Z4045,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R Z2195 u59 59),(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2909,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z3786,Z1002,Z1002⟩,⟨Z1640,Z4154,Z1640,Z1640⟩,Z2341⟩,⟨⟨Z478,(R u123 Z3244 123),Z478,Z478⟩,⟨(R u71 Z1155 71),Z3918,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1848,Z2453⟩,⟨⟨(R u6 Z635 6),Z3331,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1395,Z3991,Z1395,Z1395⟩,(R u71 Z2002 71),(R u114 Z2677 114)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3575,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1537,Z4077,Z1537,Z1537⟩,Z2230,Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3050 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z3826,Z1043,Z1043⟩,(R u114 Z1727 114),Z2368⟩,⟨⟨Z525,Z3272,Z525,Z525⟩,⟨Z1193,Z3936,Z1193,Z1193⟩,Z1884,Z2479⟩,⟨⟨Z682,Z3384,Z682,Z682⟩,⟨Z1419,Z4009,Z1419,Z1419⟩,Z2043,Z2700⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3617,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,⟨Z1562,Z4094,Z1562,Z1562⟩,Z2253,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2865,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z3686,Z939,Z939⟩,⟨Z1586,Z4117,Z1586,Z1586⟩,Z2274⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3158,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z3876,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,Z2394⟩,⟨⟨Z566,Z3298,Z566,Z566⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z3959,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u70 Z1938 70),Z2604⟩,⟨⟨(R u71 Z732 71),Z3445,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4031,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2166 u105 105) u122 122),Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z3741,Z976,Z976⟩,⟨Z1620,Z4135,Z1620,Z1620⟩,(R Z2324 u105 105)⟩,⟨⟨Z451,Z3211,Z451,Z451⟩,⟨(R u7 Z1127 7),Z3904,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1822,Z2419⟩,⟨⟨Z610,Z3314,Z610,Z610⟩,⟨(R u123 Z1366 123),Z3977,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1973 7),Z2653⟩,⟨⟨Z775,Z3512,Z775,Z775⟩,⟨Z1517,Z4064,Z1517,Z1517⟩,Z2203,(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u58 (R u57 Z2949 57) 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z3792,Z1013,Z1013⟩,⟨(R (R Z1661 u41 41) u49 49),Z4158,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2354⟩,⟨⟨Z486,(R u123 Z3255 123),Z486,Z486⟩,⟨Z1167,Z3922,Z1167,Z1167⟩,Z1852,Z2460⟩,⟨⟨(R u6 Z648 6),Z3339,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u90 Z1405 90),Z3995,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2011,Z2683⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3589,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1541,Z4081,Z1541,Z1541⟩,Z2234,Z2815⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u58 Z3065 58),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3830,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u114 Z1736 114),Z2374⟩,⟨⟨Z532,Z3276,Z532,Z532⟩,⟨Z1200,Z3940,Z1200,Z1200⟩,Z1892,Z2485⟩,⟨⟨(R u7 Z694 7),Z3390,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4013,Z1428,Z1428⟩,Z2051,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z902,Z3623,Z902,Z902⟩,⟨Z1566,Z4099,Z1566,Z1566⟩,Z2257,Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474032 ok2474032)
