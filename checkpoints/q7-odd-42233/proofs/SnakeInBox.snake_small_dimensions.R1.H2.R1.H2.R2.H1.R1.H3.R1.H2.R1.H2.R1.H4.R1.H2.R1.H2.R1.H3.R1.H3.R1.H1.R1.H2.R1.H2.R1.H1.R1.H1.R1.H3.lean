import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 548883) (lf 7449731147) (lf 1007667) (lf 136352864600136)) (node (lf 4228112411) (lf 1558312547454107674) (lf 70926889525345) (lf 4228112411)) (node (lf 12819226791) (lf 13208364209916567371814) (lf 3391803) (lf 12819226791)) (node (lf 8523341883) (lf 110016382146554406048989228) (lf 3539315) (lf 8523341883))) (node (node (lf 13825851550) (lf 53331750412361) (lf 140754200363224) (lf 131956831289446)) (node (lf 123705863954589) (lf 16980353181) (lf 3187075) (lf 123705863954589)) (node (lf 93091568007182266614972436) (lf 8121032807) (lf 3457359) (lf 93091568007182266614972436)) (node (lf 55530505183301) (lf 139104127590573) (lf 3359103) (lf 55530505183301))) (node (node (lf 204823) (lf 1613973) (lf 68726792364093) (lf 204823)) (node (lf 10920940896786848202788) (lf 1843297) (lf 3326221) (lf 10920940896786848202788)) (node (lf 991289) (lf 136904835915977) (lf 3440993) (lf 991289)) (node (lf 99135754527527676485877828) (lf 69826438291503) (lf 138548666662936) (lf 99135754527527676485877828))) (node (node (lf 4093878299) (lf 8120901657) (lf 14093889002893577273406) (lf 4093878299)) (node (lf 11879686315) (lf 6913024067) (lf 3522857) (lf 11879686315)) (node (lf 104466155389082) (lf 1071986469458493610) (lf 3539303) (lf 104466155389082)) (node (lf 7315497035) (lf 9372026984762097385646) (lf 138550948364346) (lf 7315497035)))) (node (node (node (lf 1245321) (lf 100949364644900102929465414) (lf 8121131109) (lf 128657893703776)) (node (lf 6375858207) (lf 8389402717) (lf 141304359002337) (lf 6375858207)) (node (lf 7583703085) (lf 130857454854310) (lf 3309885) (lf 7583703085)) (node (lf 8523341855) (lf 132507057873069) (lf 3424633) (lf 8523341855))) (node (node (lf 3422740499) (lf 62128917192781) (lf 8523849851) (lf 136355146301546)) (node (lf 123156108132508) (lf 8523620447) (lf 3326211) (lf 123156108132508)) (node (lf 12349513876) (lf 66527500738633) (lf 3408215) (lf 12349513876)) (node (lf 125358017413317) (lf 62129856929895) (lf 3473791) (lf 125358017413317))) (node (node (lf 1253401) (lf 5973270551) (lf 114852675792889672121417788) (lf 1253401)) (node (lf 58827831894059) (lf 106390194929471084095471648) (lf 3260687) (lf 58827831894059)) (node (lf 136901614280857) (lf 136905372803273) (lf 3228003) (lf 136901614280857)) (node (lf 119311039013063) (lf 140203907735787) (lf 109963242962996) (lf 119311039013063))) (node (node (lf 4093878293) (lf 15101272265) (lf 140754602934462) (lf 4093878293)) (node (lf 7449485359) (lf 107598678076773038304280644) (lf 3375413) (lf 7449485359)) (node (lf 104466155389082) (lf 62129722712165) (lf 3309935) (lf 104466155389082)) (node (lf 6241755205) (lf 111225898279995991999184944) (lf 1867876) (lf 6241755205)))) (node (node (node (lf 1679517) (lf 16040730831) (lf 7852564533) (lf 139653010145376)) (node (lf 12819095707) (lf 68725987057741) (lf 141304224751857) (lf 12819095707)) (node (lf 3959857203) (lf 1908841) (lf 3227973) (lf 3959857203)) (node (lf 139650795946142) (lf 139104127639757) (lf 3187075) (lf 139650795946142))) (node (node (lf 1243008891927830546) (lf 132506252353743) (lf 8523833451) (lf 138554572243056)) (node (lf 6778429477) (lf 778271) (lf 3547567) (lf 6778429477)) (node (lf 1396149973103820822) (lf 8121098345) (lf 3539287) (lf 1396149973103820822)) (node (lf 6912811079) (lf 69826572574823) (lf 1245208) (lf 6912811079))) (node (node (lf 7969822190145161576584) (lf 1540282755513368598) (lf 17181941980) (lf 7969822190145161576584)) (node (lf 15772115115) (lf 9445746397716005191840) (lf 3277077) (lf 15772115115)) (node (lf 1531963) (lf 59930565173323) (lf 3424613) (lf 1531963)) (node (lf 8560262142083443753096) (lf 140203907735727) (lf 128654940913716) (lf 8560262142083443753096))) (node (node (lf 10537361557) (lf 14564270233) (lf 70927023841401) (lf 10537361557)) (node (lf 4228243495) (lf 107598678076773038304034852) (lf 3522869) (lf 4228243495)) (node (lf 68723570860077) (lf 68726792478797) (lf 3441009) (lf 68723570860077)) (node (lf 14832771277) (lf 132507192074449) (lf 2031736) (lf 14832771277)))) (node (node (node (lf 148439304618014) (lf 14966972615) (lf 13872496542763149099064) (lf 136354743648356)) (node (lf 14966841503) (lf 15101304989) (lf 1157564759124410592) (lf 14966841503)) (node (lf 1482805) (lf 66528037642343) (lf 3424585) (lf 1482805)) (node (lf 6644359235) (lf 132507057823917) (lf 3416479) (lf 6644359235))) (node (node (lf 98966516727957) (lf 1080978823360118984) (lf 8255266875) (lf 139654889193596)) (node (lf 843815) (lf 8523603999) (lf 3195149) (lf 843815)) (node (lf 466997) (lf 136904835916005) (lf 3490139) (lf 466997)) (node (lf 13826064583) (lf 69826438324327) (lf 126454038577176) (lf 13826064583))) (node (node (lf 10404224882845128286226) (lf 8120967257) (lf 2089087) (lf 10404224882845128286226)) (node (lf 4094042157) (lf 6913040483) (lf 3277089) (lf 4094042157)) (node (lf 94905178124558541550665754) (lf 109412288176133265261609002) (lf 3408231) (lf 94905178124558541550665754)) (node (lf 7181295691) (lf 140203773452495) (lf 1523770) (lf 7181295691))) (node (node (lf 1302559) (lf 136903761928345) (lf 70927023808609) (lf 1302559)) (node (lf 11879702695) (lf 15839568068) (lf 3473719) (lf 11879702695)) (node (lf 11658900734477227884572) (lf 68727060930637) (lf 3391859) (lf 11658900734477227884572)) (node (lf 5436465223) (lf 9445818464106941382832) (lf 125357748158536) (lf 5436465223))))) (node (node (node (node (lf 17314627602) (lf 6375989319) (lf 811059) (lf 138551887888456)) (node (lf 6375596059) (lf 1558312547588325402) (lf 70926621089889) (lf 6375596059)) (node (lf 16040452263) (lf 13208337187768711561254) (lf 3522875) (lf 16040452263)) (node (lf 69823216705583) (lf 132507057873125) (lf 3252619) (lf 69823216705583))) (node (node (lf 1543675923) (lf 62128917192783) (lf 140754200363192) (lf 136354877866086)) (node (lf 123705863954585) (lf 1826911) (lf 3195139) (lf 123705863954585)) (node (lf 93091568025196665124454420) (lf 7047274569) (lf 3178833) (lf 93091568025196665124454420)) (node (lf 1459208065542299714) (lf 9298240007368015970476) (lf 3383707) (lf 1459208065542299714))) (node (node (lf 188435) (lf 14832836805) (lf 114852675792889672658419804) (lf 188435)) (node (lf 10920940896786848202760) (lf 53332690051153) (lf 3162383) (lf 10920940896786848202760)) (node (lf 3825639449) (lf 136905372803301) (lf 3473761) (lf 3825639449)) (node (lf 99135754527523827993837576) (lf 110620845065368920025317422) (lf 139648178307096) (lf 99135754527523827993837576))) (node (node (lf 6241361947) (lf 66526963769417) (lf 140203773386943) (lf 6241361947)) (node (lf 15906218155) (lf 7181459523) (lf 3195179) (lf 15906218155)) (node (lf 12752216234) (lf 129758144315562) (lf 3391851) (lf 12752216234)) (node (lf 5436448837) (lf 1974385) (lf 139650460008506) (lf 5436448837)))) (node (node (node (lf 1638537) (lf 14027448523) (lf 8121131061) (lf 131956428636256)) (node (lf 12819112095) (lf 6510321693) (lf 141304358969585) (lf 12819112095)) (node (lf 1369155862660497452) (lf 1071984270166769830) (lf 3350935) (lf 1369155862660497452)) (node (lf 140200551866543) (lf 139104127639781) (lf 3449251) (lf 140200551866543))) (node (node (lf 1220629) (lf 62128917192777) (lf 8389615723) (lf 138554169589866)) (node (lf 1400999) (lf 69825498701903) (lf 3416479) (lf 1400999)) (node (lf 1482900) (lf 8121032805) (lf 3424599) (lf 1482900)) (node (lf 1630279) (lf 69826572574827) (lf 3506559) (lf 1630279))) (node (node (lf 101715094446217) (lf 188022797303878) (lf 114852565098911132447113276) (lf 101715094446217)) (node (lf 1342130966160048171) (lf 106390194929471083827036192) (lf 3293455) (lf 1342130966160048171)) (node (lf 12416614552) (lf 1080992019110461640) (lf 3342691) (lf 12416614552)) (node (lf 7969930299079227113608) (lf 140203907735783) (lf 123157382692916) (lf 7969930299079227113608))) (node (node (lf 6241361941) (lf 16711950553) (lf 1153061708313116862) (lf 6241361941)) (node (lf 3154468903) (lf 107598678076773038304280612) (lf 3391797) (lf 3154468903)) (node (lf 33539064504365) (lf 68727060930667) (lf 3342703) (lf 33539064504365)) (node (lf 7315628109) (lf 111225898279995991730552880) (lf 1884262) (lf 7315628109)))) (node (node (node (lf 13691617436) (lf 13893198023) (lf 13872528070710125199448) (lf 126459138850916)) (node (lf 14966579355) (lf 68725987057693) (lf 141304224751841) (lf 14966579355)) (node (lf 3557187603) (lf 62129454243941) (lf 3162439) (lf 3557187603)) (node (lf 4765294659) (lf 139104127639725) (lf 3219847) (lf 4765294659))) (node (node (lf 10537345173) (lf 132506252353741) (lf 1040507) (lf 139654083887216)) (node (lf 1368103) (lf 8523604047) (lf 3383707) (lf 1368103)) (node (lf 1396146674166186006) (lf 7584161865) (lf 3359067) (lf 1396146674166186006)) (node (lf 6912794691) (lf 62129856897103) (lf 109961363914776) (lf 6912794691))) (node (node (lf 1269787) (lf 188022797156374) (lf 140754468831452) (lf 1269787)) (node (lf 1417261) (lf 9445746397716005126304) (lf 3162395) (lf 1417261)) (node (lf 34638710399003) (lf 59930565173291) (lf 3457381) (lf 34638710399003)) (node (lf 1663051) (lf 140203773485287) (lf 131953475846196) (lf 1663051))) (node (node (lf 14832345243) (lf 16711884953) (lf 70927023841393) (lf 14832345243)) (node (lf 7449468967) (lf 129757943210180) (lf 3359031) (lf 7449468967)) (node (lf 68723570810925) (lf 68726792478765) (lf 3457393) (lf 68723570810925)) (node (lf 15906513101) (lf 141303419347153) (lf 2064508) (lf 15906513101)))) (node (node (node (lf 1433759) (lf 16040714439) (lf 13872528070709319761976) (lf 138553766936676)) (node (lf 1318945) (lf 139103322218701) (lf 1157564759124345056) (lf 1318945)) (node (lf 33538661834789) (lf 62129454243913) (lf 3457353) (lf 33538661834789)) (node (lf 6644392003) (lf 139104396091597) (lf 3441021) (lf 6644392003))) (node (node (lf 1237015) (lf 1080987069898670284) (lf 1007675) (lf 1237015)) (node (lf 15503581351) (lf 140202833862863) (lf 3244301) (lf 15503581351)) (node (lf 3825639449) (lf 128108608659657) (lf 3318163) (lf 3825639449)) (node (lf 15436726471) (lf 69826438324303) (lf 128653061865496) (lf 15436726471))) (node (node (lf 10604478619) (lf 6510288921) (lf 70927023726655) (lf 10604478619)) (node (lf 4094009381) (lf 7181475939) (lf 3408169) (lf 4094009381)) (node (lf 94905178115550791936065562) (lf 131407546245291) (lf 3424615) (lf 94905178115550791936065562)) (node (lf 12175328513094859710530) (lf 140203773452463) (lf 109963645616186) (lf 12175328513094859710530))) (node (node (lf 2214846487) (lf 6376103963) (lf 70927023743073) (lf 2214846487)) (node (lf 12819243183) (lf 1892455) (lf 3506487) (lf 12819243183)) (node (lf 1564735) (lf 68727060930605) (lf 3424627) (lf 1564735)) (node (lf 6376005711) (lf 1007733) (lf 126457259802696) (lf 6376005711))))) (node (node (node (node (lf 4899151881) (lf 7449731143) (lf 1666398940121808946) (lf 125359358771296)) (node (lf 4228112407) (lf 1810525) (lf 141304359002361) (lf 4228112407)) (node (lf 16040583343) (lf 13208364209916567142438) (lf 3178813) (lf 16040583343)) (node (lf 69823216705567) (lf 139104396091627) (lf 3375481) (lf 69823216705567))) (node (node (lf 1812111379) (lf 53331750395977) (lf 140754200232120) (lf 138553901154406)) (node (lf 123705863938201) (lf 794719) (lf 3219847) (lf 123705863938201)) (node (lf 1507509) (lf 66528037642341) (lf 3211601) (lf 1507509)) (node (lf 15369576645) (lf 9298240007367613317292) (lf 3408255) (lf 15369576645))) (node (node (lf 253975) (lf 14832672917) (lf 114852675792889672658419772) (lf 253975)) (node (lf 1400875) (lf 106390194929471084095537232) (lf 3211535) (lf 1400875)) (node (lf 8120639541) (lf 132506789388489) (lf 3490145) (lf 8120639541)) (node (lf 99135754527527676485877768) (lf 110621361574202983892762670) (lf 102266661453876) (lf 99135754527527676485877768))) (node (node (lf 4093911069) (lf 53332287234073) (lf 140754603065566) (lf 4093911069)) (node (lf 15906250925) (lf 13060772241828668530754) (lf 3309867) (lf 15906250925)) (node (lf 12752216218) (lf 130857655943338) (lf 3342701) (lf 12752216218)) (node (lf 6241787981) (lf 62129856946257) (lf 1638472) (lf 6241787981)))) (node (node (node (lf 147339658756124) (lf 14027448519) (lf 8389566565) (lf 136354475212896)) (node (lf 14966595743) (lf 8389369933) (lf 141304358969569) (lf 14966595743)) (node (lf 11879694508) (lf 127558852591782) (lf 3547567) (lf 11879694508)) (node (lf 140200551866527) (lf 130307900350669) (lf 3473785) (lf 140200551866527))) (node (node (lf 29138736029715) (lf 12396644407632502292552) (lf 1024123) (lf 139653681234026)) (node (lf 1392806) (lf 69825498701855) (lf 3449251) (lf 1392806)) (node (lf 4228177943) (lf 7047258185) (lf 3473751) (lf 4228177943)) (node (lf 4899528771) (lf 62129856929871) (lf 3539327) (lf 4899528771))) (node (node (lf 101715631349897) (lf 188022797303830) (lf 140754468831452) (lf 101715631349897)) (node (lf 129205167038635) (lf 9445746397716005191888) (lf 3178773) (lf 129205167038635)) (node (lf 16644513972) (lf 1117024664621449416) (lf 3375461) (lf 16644513972)) (node (lf 8560262138234951729288) (lf 132507192058031) (lf 125356405981236) (lf 8560262138234951729288))) (node (node (lf 6241624093) (lf 15101272217) (lf 140203706269886) (lf 6241624093)) (node (lf 4228243499) (lf 107598382910851810972958756) (lf 3424565) (lf 4228243499)) (node (lf 33539064504349) (lf 62129722712109) (lf 3375473) (lf 33539064504349)) (node (lf 14027432139) (lf 141303419363565) (lf 1917034) (lf 14027432139)))) (node (node (node (lf 647199) (lf 14966972619) (lf 13872528070710125199416) (lf 128658162139236)) (node (lf 12819095703) (lf 15101305037) (lf 141304224686305) (lf 12819095703)) (node (lf 483379) (lf 66527500755045) (lf 3227975) (lf 483379)) (node (lf 6644342851) (lf 139104396091621) (lf 3375485) (lf 6644342851))) (node (node (lf 12147957909) (lf 132506252353737) (lf 8523833403) (lf 138555109113976)) (node (lf 385063) (lf 8523603999) (lf 3178761) (lf 385063)) (node (lf 1396149973103722518) (lf 8121032777) (lf 3391835) (lf 1396149973103722518)) (node (lf 6912860231) (lf 69826572574799) (lf 123155503644696) (lf 6912860231))) (node (node (lf 3959660571) (lf 1777753) (lf 16980476124) (lf 3959660571)) (node (lf 3020251173) (lf 9445746397715736690848) (lf 3195163) (lf 3020251173)) (node (lf 33539064487963) (lf 61030076801099) (lf 3539301) (lf 33539064487963)) (node (lf 7181279307) (lf 140203773485263) (lf 138550545711156) (lf 7181279307))) (node (node (lf 14832378013) (lf 136904298930377) (lf 70927023841377) (lf 14832378013)) (node (lf 7449600047) (lf 15839592677) (lf 3408183) (lf 7449600047)) (node (lf 68723570810909) (lf 68727060930661) (lf 3482023) (lf 68723570810909)) (node (lf 15906480325) (lf 9445818464107210014928) (lf 2080894) (lf 15906480325)))) (node (node (node (lf 1695903) (lf 16040845519) (lf 141303956185305) (lf 139653278580836)) (node (lf 53328528793625) (lf 139103322218653) (lf 1157564758855909600) (lf 53328528793625)) (node (lf 93091568025198314593337380) (lf 7584161895) (lf 3162443) (lf 93091568025198314593337380)) (node (lf 1613893) (lf 139104396091565) (lf 3473789) (lf 1613893))) (node (node (lf 2080579607) (lf 1777861) (lf 2072701) (lf 2080579607)) (node (lf 15436464295) (lf 140202833862815) (lf 3260685) (lf 15436464295)) (node (lf 8120639541) (lf 136905372803303) (lf 3375457) (lf 8120639541)) (node (lf 1646665) (lf 69826438324271) (lf 131951596797976) (lf 1646665))) (node (node (lf 1286173) (lf 8120901705) (lf 14093889002893577404510) (lf 1286173)) (node (lf 7315234853) (lf 6778806339) (lf 3424553) (lf 7315234853)) (node (lf 94905178124557991190806554) (lf 130857723322570) (lf 3457383) (lf 94905178124557991190806554)) (node (lf 13826097355) (lf 8855513644349823500462) (lf 128655343566906) (lf 13826097355))) (node (node (lf 4228128799) (lf 1558312547588472906) (lf 70926889590897) (lf 4228128799)) (node (lf 12819226795) (lf 61029808365639) (lf 3522871) (lf 12819226795)) (node (lf 4228341807) (lf 68726792429645) (lf 3473779) (lf 4228341807)) (node (lf 7449747535) (lf 958563) (lf 128656283091016) (lf 7449747535))))) (node (node (node (node (lf 145140366901257) (lf 7449862223) (lf 8389599349) (lf 126458870415456)) (node (lf 6375596055) (lf 6510321741) (lf 141304359002353) (lf 6375596055)) (node (lf 7583703087) (lf 130857454854342) (lf 3277117) (lf 7583703087)) (node (lf 8523341871) (lf 132507057873101) (lf 3408249) (lf 8523341871))) (node (node (lf 1812127763) (lf 62127843418185) (lf 136904768684216) (lf 131957099724906)) (node (lf 88521290514584) (lf 8523620447) (lf 3227907) (lf 88521290514584)) (node (lf 12349513876) (lf 7584161893) (lf 3359063) (lf 12349513876)) (node (lf 15369609413) (lf 1957999) (lf 3441023) (lf 15369609413))) (node (node (lf 1294487) (lf 120960776175764) (lf 114852675792889672658288700) (lf 1294487)) (node (lf 58827831877675) (lf 106390194929471084095537184) (lf 3244303) (lf 58827831877675)) (node (lf 66524279119897) (lf 136904835899593) (lf 3514795) (lf 66524279119897)) (node (lf 99135754527527676485861384) (lf 132507192090855) (lf 1474612) (lf 99135754527527676485861384))) (node (node (lf 6241394717) (lf 66526426767385) (lf 140754603065534) (lf 6241394717)) (node (lf 4228259887) (lf 1876069) (lf 3178801) (lf 4228259887)) (node (lf 12550750362) (lf 1941613) (lf 3285391) (lf 12550750362)) (node (lf 7315529805) (lf 111225898279995991999184976) (lf 1835104) (lf 7315529805)))) (node (node (node (lf 1417373) (lf 14966989007) (lf 8389566517) (lf 138553498501216)) (node (lf 10671579287) (lf 8389369885) (lf 141304358904033) (lf 10671579287)) (node (lf 434227) (lf 130857387475110) (lf 3178821) (lf 434227)) (node (lf 105015844126878) (lf 130307900350637) (lf 3506553) (lf 105015844126878))) (node (node (lf 29139004497941) (lf 123709085573321) (lf 8389615675) (lf 136355548954736)) (node (lf 3557138469) (lf 1040479) (lf 3482023) (lf 3557138469)) (node (lf 1396149973103820838) (lf 66528037642313) (lf 3490135) (lf 1396149973103820838)) (node (lf 5302198343) (lf 62129856929839) (lf 102264782405656) (lf 5302198343))) (node (node (lf 7969714099905612644488) (lf 188022394503190) (lf 17181941996) (lf 7969714099905612644488)) (node (lf 129205167055019) (lf 8302034753247350751392) (lf 3227925) (lf 129205167055019)) (node (lf 16644513944) (lf 1925227) (lf 3391845) (lf 16644513944)) (node (lf 8560262142083443769480) (lf 140203907735759) (lf 126455917625396) (lf 8560262142083443769480))) (node (node (lf 10805813403) (lf 16711885001) (lf 2105473) (lf 10805813403)) (node (lf 7449468971) (lf 107598678058756990325784612) (lf 3473717) (lf 7449468971)) (node (lf 68723570860085) (lf 68726792478821) (lf 3408241) (lf 68723570860085)) (node (lf 15906480331) (lf 132507192107217) (lf 1966192) (lf 15906480331)))) (node (node (node (lf 647215) (lf 16040714443) (lf 13872528070710125068344) (lf 131956697071716)) (node (lf 14966579351) (lf 16980386013) (lf 141303956250849) (lf 14966579351)) (node (lf 417811) (lf 7047274597) (lf 3342663) (lf 417811)) (node (lf 5033746499) (lf 132507057823949) (lf 3391869) (lf 5033746499))) (node (node (lf 12147990677) (lf 1008921229322191048) (lf 1007723) (lf 139654620758136)) (node (lf 6912598055) (lf 8523604047) (lf 3178765) (lf 6912598055)) (node (lf 1515577) (lf 132506789404901) (lf 3440987) (lf 1515577)) (node (lf 12027736546106405347394) (lf 69826572574767) (lf 125354526933016) (lf 12027736546106405347394))) (node (node (lf 3959644179) (lf 6510288969) (lf 140754468831452) (lf 3959644179)) (node (lf 7315234859) (lf 9445746396616225063072) (lf 3178785) (lf 7315234859)) (node (lf 94905178124558541550665770) (lf 109412288176133265261609034) (lf 3359079) (lf 94905178124558541550665770)) (node (lf 5302214723) (lf 140203773485231) (lf 139650057355316) (lf 5302214723))) (node (node (lf 990879889489084564) (lf 136904298930329) (lf 70927023808625) (lf 990879889489084564)) (node (lf 11879702699) (lf 15571132612) (lf 3424567) (lf 11879702699)) (node (lf 11658617006051033448476) (lf 62129722662989) (lf 3359091) (lf 11658617006051033448476)) (node (lf 1695823) (lf 9445818464107209818288) (lf 123158724870216) (lf 1695823)))) (node (node (node (lf 1695919) (lf 1712209) (lf 141303956185273) (lf 128658296356966)) (node (lf 1297054836638056472) (lf 16980353229) (lf 3162371) (lf 1297054836638056472)) (node (lf 93091568025198314593337364) (lf 66527500755017) (lf 3244363) (lf 93091568025198314593337364)) (node (lf 55530236715075) (lf 139104127590605) (lf 3506557) (lf 55530236715075))) (node (node (lf 2080579607) (lf 1777813) (lf 70926889492541) (lf 2080579607)) (node (lf 3288653861) (lf 123160269275294) (lf 3293453) (lf 3288653861)) (node (lf 466969) (lf 132506789404873) (lf 3408225) (lf 466969)) (node (lf 44535120453701) (lf 69826438291535) (lf 136349643374616) (lf 44535120453701))) (node (node (lf 2214830107) (lf 5973286937) (lf 14093889002893577404478) (lf 2214830107)) (node (lf 7315365933) (lf 7181492323) (lf 3457321) (lf 7315365933)) (node (lf 105015911211163) (lf 130857723322538) (lf 3506535) (lf 105015911211163)) (node (lf 5167996997) (lf 9372026984762365821102) (lf 131953878499386) (lf 5167996997))) (node (node (lf 6375612447) (lf 1558312547588472858) (lf 70926889590881) (lf 6375612447)) (node (lf 16040452267) (lf 13208364209916567371846) (lf 3359035) (lf 16040452267)) (node (lf 4228341791) (lf 68726792429613) (lf 3506547) (lf 4228341791)) (node (lf 5302214727) (lf 958515) (lf 131954818023496) (lf 5302214727))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x104128438781a20e1c1af465b85be196a354c2890c11191e2f185d88c8b1b641b782e88b27164c313836f0c2d178e0c084608b4710bc21485e28b071b6c09945818b0616022ccc327066218622c9c36b06ea18522c5c2890c09160e12c82610b691606306825b0b7d15fe0b7842f06ea15e432284448afb0b6429a457b866210522bcc0b10c9915de13785758682109a2b3c26f068e109a2a5c4730d51151e18b86e88a1710ac323400d8a160032001c50b000500662b380188953159c25444bd8b0612f2253c583094d133e2c184ce89c7164c27145218b16148229ac5990af114ce2cc85348a03166428044c98b461322286c5a30a65140e28685028a73151c29c452f8a8e14ba104c575041110162c084048a9315fc20245218af61012264c577080913062be840485cb152c17244bd8a920b92104c521041100662648018801b130400644bb89760032254c4bd0019000e2548002894f129c00146a986261aa2374c4110dd11ace16c86b2894311f42504647881a191a360c4350d811a0618987228ceb103c378464d881e1a022b1c4350c9913b62148674898b06fc1f344b98b1613b21c4c5990ac50a4e214829307760064262859309721cc41b9837100190e1e1c383890025130e261801885270a4c399c175088d1cc6222844302ea05cc148800c8e5f03d4079812e8a7701ac08f44bf801a14ec25f472d855e092a2b9c42b06d611122a1c5730aea150a395c10f008204ec09986db04a11ca621484448947128c00145118b0614420e7c21f0356073a393c0ab02c51bae2168289088516461dc845c8aaf1bac2ab44e18b2e15ba1ccc39909c1144e2c885128e4b0bac17682dd03451c8e16c83b106011c862cd85410526111c03282c68e3f010412f824e8e3b19ac32746618542198214dc29b053a004a0fcc1f904951c6e24584208af315e4202471987a2062c23346e981621c6437446d985b20b6c30f443988721b6429344c38b22130a38cc69102391ace17f86b305d11c5e20286d904951c56088811c8e271c0c1254711890a1192387c10f0ccd1c36215836f08851c2e21484428e130d9c17c470781a2059a376c3d308c915462c585508d5310a41ba86a90dda110a28cc58b0a3113f628684fc8e0b10c422f47038aba14b2347c68f08b91b8e12b86e28e031b7422e46ff8356092a37ec5750ae51bee19c82f48df30e5436846f786d21bda342c3b103621a1422e46f785b60baa096c12d0609131e26380188deb0cdc17945458a8e1512379c655058d1bc6217816f088d195635b853c89af000c32a84d68943101c321837509411bbe36e83048ddb19fc2ca46eb8b4615b235ec6bd08b904a60a78128806b053401a814e8dd31044058867c8dab10c436a46e7817e0fa2372c0b906011b8e11582c4895702e42028301095615e2370c12f0dbf169c27bc58b09ed1b762d3855b8b16156a36dc52f0a8e13ea36cc5290b3215e236bc6b70b09149e020824c89670104259852704991b561d5845c8da719b417546d1890e113a367c22b07cd196e1dc83008c8f0dbc222443988720454202458988120b6c1b4832505d1128e2c984a28ad3196c00c402f805e047a25bc4b7001912863238588893f128424f44cb8362092a1e1c0190786132c29d85688a3b164428e43cd88a2113c150839a81770f3405d83088d971b2c19983270bf11b361e683f88d97185c19685fe8d930c5c19685fa8d8f069417b46c580660a64123451b8aea146a361c03502551b060c086948d7f052421246bd8b42165235dc3c90ce11ae615486950d0b1a14125452b8b1614aa35bc5a30a4d1ad613984268d6719fc2a646b1852e11420fec1fb03f91abe11582ca8d5b0efc22e44e1872e004a258c4b109c113762c584dc8d570e541cec1a505e50e6e1cd839c8c8b191427646a987620b6417f42f185b20c0a176c2ed07fa0bc2353c3d908c91a9608080208d470cf421041fd83fa1172350c50502f113ae2cc84ea8a9f16642a7439d873a004a256c4ad0b11134e2c884d28d3f101c20b44d58b26135226fc24b040a1172257c4af09bd122614b848908a10a7e228844f053e0a8434ec3a100251a6e1e584668d33111c2c385978b32165a255c4ab0ab11a5e23c8695854e1182349c40b0d2513c625884f08d27161c2cc84eb02411a462a984ee8d1f16142d0c5a30b411a362c4858b0ae11a2e144844689ff12cc27f468986721082343c26f08411a16295858b0b4d14562c185148cd719ac2754683892e1082340c11102de047233fc5a30aad19f616c82ea824f00d40a481268cf7123413b84248cf30bdc17a81f50732004a339c21b0ce519de06883648ceb11c422f4673820a0082338c48b08c919be0c6818b004119b62a7866b8b32161a334c4f90abb15d42ae464b8c96000a2a9c4af0aa5199e02081308ccb02e4097466385421942330c29f0025197e05980ac8cbb0f5c1ea80208cb71314252c00d094a12e232cc3a90601127e24f80028caf000c006849f0b2212da32ac591093d13ce2d184f28ca71154328c3930722004a327c40b023919360c0845e8c97006425185930989192626280188c8f110c322c4ad0b350c6618c84148c87102419284148c83096412e85f68c7f04f42e3463d8c7a186431183130c5d18f631e86130632185a31ec315064a188231dc2590c09) (q (ReplayFast.packedGroup 6 0x60423085a7095a17c40a2857b0bdd07160b8816d86f61112084c68106ea1b9c33e40bf8b8e00642fa409d835a092a04dc0e70185006600c85e680e319241d584e280331d3400c403d82120dec1f4402f84f215d2011c199036d00662f981d7003200bc36084910b4e12e42f785ab0a8a16a437e84f7086a04442d882a704e6060409c8131025e115c05780b30bd600f400585e504560ccc01180b1017e054c03883ea804700ec08881210e2a00ac011816d009e00c404d84d105920a1c2544071874e0c2201ec2a70b4a14cc2d3852b086a0d04290819b00e21bfc186402f8032075c24881110092050c36085a7097213dc2f78009005e0ed41db83b10bd606040a581310aee00f42f281c70c9100be15385ef0286169c25c80af005e16ac2a285a90dfa14640ff85e504ca001411583330596178c0e283eb013a129408381af0c9107fe2d28435022209bc0ff8341068e08ec2f541ff8bde16a437e85a70aa208a4104836703fd08ee2be85e884130f9c10f81d1033a069410441ff854e10d41ce85e901621154142825b03fe14e2114c5ef064e17a40d281f383a20bcc0e681f3041a08ea0e3c333000a09941d885eb074e0a9c0a1802f015e129411485e30a8214640e381c5034206ac29e830684130bb42f441d78032075c21e849883af1d4c2d384ad03ae183c3068145082a0c4419583310c0a144c30541d7897a17c20cdc28b0ea101c62d585450b4a14cc2d384f70b5210d40c0812f026202d41248043008a08a40eb828704fa01c40cd84d683af129425b8649093e0ed40eb8208897b1d4c2d384ad0979019e12b822b0dc6019c16547538d82179a3a8c05504fd1d1600281c280e308a43a2403980e200e229dc1110a751d3e1c584548a7705b429d44e389c6032a121c38b05f100be088816d005d035e0b8844501ae055a11bc1150485006600c85c6830b11840c18185088e110c16282ab02e2079c2b441ed83da08da00cc5f50bce00643a6c289054e19d42ca85a10e710a460128030844b0a441124657815e195a26fc2b709bd1d26102824a85570aac3a4474b850a1142079c4c90a9a0baa074c0e901e603020cac1950a691d260fe82c48a7b17a40a983430a7905ae2f683ab0bdd02be0b580af0e291d1e1a18422838f00140e34745813e0b223a1c1450be10bb605882ec8e830f1c183473f88ae054e0a985e88e7b17b4331c44f0cc61142355c32b066a17e234ac33705e91a3e19b851285c70b8c29a46858d1e10522f1c287044b08941624513872a0bd2287c5130a1d170605c865a82a70ce42f540278caa1b8a00cc0190c2210ec01381530c1e175431c85c104aa095c30184d508ae18922e0c6850bc6169c2958527084209cc2e044578bc6060409c80b908ad1a161a18339068e18c431286850c05054e0a985f4899b0e2c17a415382a6171a22bc6df0e61054e2f3861102a6095412b81110e72169c27b85e50302135409c812f017217aa0a9c6110876054a121c181026107de16f83b90a6a07062d2845c82a71a540e082df05c6090c0a981f687bf086c0dc41f7869e07dc125852f0b56178a0fbc3390356145c18683a7020611741ef85a70b5607dc25c852b0a8a093402184cd0bdd090e34a82df0bd5070639e85ef072a0d0c17981c10d46090c22b41c186860e54179819d0bd61aac0d88323049614b4297851b0b56070422e821f074e0fd239ec5e30b4e16a42d5852b0dfa1514125824d03561aac199822b035e06c437182cb0bd60a2c143807b0a2e0e9c1f58107021215a2355c5e50bda06941a3838b05e51a5608887170a6a06ac2d2845d074e145c0a9863b8bd614f61d885ee8a2f0ce41834153872a0d0c17a402780320b9c308843b02a6183c2ea86350c7204440a28259082e161c2c285330a6a168401341538b8e054c2fa44cd8006127c28b84cd036e1b8c14582870e7a02bc25b41538c221ce42d384ad0a7a18340a28415082e15ec0a9453d8b4e12b42f884bd828a096420b4027828a11840c1818508ba096420b85850d6e092c126819905fa081426380270979054e32083110d56182a00cc0190bd1009e2538355004d00660a980190b8d14e608885350b4a11842a485390a5e1324274853d0d2a1c5a00cc5e70c2210ec2fa80b10be2051412c863b0b0e16142c784eb0a661adc2d085450496093400c84608d2b006412641538c22054a28fc33d0845054e0a982550d2a172c12b85c909aa173c16c85d70876147c39c469584aa179c12b85f5022210ec39c85a70a420b642f584d50bc9054e2f381530b8d147e2d381150a41136602b865682a7044421d80b10e76054c26c86390d2a169c0ff852089b3044426c80b105b6114415081ff08c218b4328844e83ff0b6c16e82d90b4e16942a8852b0a66092c13f827d00ae147c0ff44d98a6a169423085f482a70a1422885f2803302140c1845d040a006426184d109b21cf413f82c700aa054a39ec11105160a1c25b816b02461c54011814300611cee0c085f482a7054c04f81430e29009e01382828e73054439a44d586821082196c4d500b107fe0ff873703b60cb40d081e105d91cde0ff81b70006145a28fc4a70a3d135626a86488e6b10cc3234611855e0a943084731822a04ba391c2890c191bc619385ee8dd303440b1463b882e1054195863a845308a4111856884a3) (ReplayFast.packedGroup 6 0x3dc07045538aa617c2381c2a504b2092a26cc3d308d9015602a84d880b3134c02c410d88fa18ca072c3f907ea039408643bb877a0eea380c26f06921c6a32dc3b90e02196a37fc38d0672145c18483f30def02ac1b243df86120f7c18646f587b6119a0eac1d50ad11b9e24383cc806b049401a812a8dc7103420785cc8d1710b434546a186560c84309465181be05da039c16702c6024403942e985b20c541744555854a132a175c2db05d513fe207802d023d13c633f84f30d66100c09944e18172181a0f8c2d105aa07c411c44b18ca20d7a181c4e107cd081623e85ee81b304e405c831705b2104405882ef0a9a155433f84f3096213c42ba8303025e04cc27f80c1023a0484102808501b201a426186a0852b0a5414c80128da7095c26545578aae18d2359c0b906460c0a1f9c21303b90b3e16883f3059d1a7619b8308873f007400f819081070a0413e8083073d082e15d83cf08c907b610581ec8d1b08e4166468188521af438540e181c20432286c2b908c2021412942018b421434230845d04fa03d410083c28b8b04542e24227844e110a067c0cf02c519f61ea84648c8b04141ee410382060082165c31d0595005e22c80168033046400c4525869e14922f1c47b0bc50e5e09d870e86270c4c1cb4229882208a200bc119002d035e21780d68033116400c41f7886207da145c14505151496206864486af0b6c1ab416d881e05b228cc40b0a310e5e206852481870e5c061419b8876066a336c1970e6d0b8e21b82e28b5710bc2d5431b881a1c32106c31b041919ae1e9830e8cb3045425c464b83021cc22f1c2a90da916b623a870a8b57103c0b784448b3b0cec2b0458981a20d7a0d0c54f09d606822bfc10f026515ee1e084ed01e215d616c830081ab102406a4571855e132a127c1b1049d15be2308565810a0932211c3390845081e103874889bf1adc2d084de83f707ec10383e6869b0d3418342eb86de0baa028c04700a10d5e1b48356865b1adc125422582920022040c40d090215fa031c28304fa0204031832c8443089416282c7044201942b445578be6154e23885f4870300342b2838086f7190c3368588839b043c208837a836b07440da81cc8a9704bc09880b9008216e20fac1f503510a1e143858c8a7b10cc29cc2af08b9113624a844c8a4b0dd433e45238a6a161c20c407380e6016a28cc13d021e1c7420a4513806e04aa283c2a90589140e1278203049913fe05b80e9060109d61a482750841138e1e9846689bb0abc36a419f833e0b7417744c584d6123421244c188660abc23044bd854a093203fc07d00fe118225cc42b041112d624b86a288af09cc02742ff84060bfa15bc105032106be15b81af049510161d5870487d702e40d8872a87770eec261418984020a0a043c1890262021c230439f804a01620b6c17302d90e3e0bc84a90a0d0dee16c8716867713f409941778952141c0bb41bf864e06fa165c3a905be12aa161c2a50dc50b060c3872f08bd0a2e205832b01621b4c20a427b85ba127a116c52f0e3d08360d882df0419089e2648594841b0ea417f41fd871e0e3400941e581720b840998043094d06ee1278703060506d610681ba836706cc0da864a838f13f420241c587ce1a3420a41bf88220b6c14582ca83430bac201811c821310340b9837f0889036e239842906ea103416c83130762042422f845d0112071c0d082ff0d66152c2ac855b03d2153c2cb85710cfa11141f3806d01b612dc0fe84c2834311cc1d884290212117c0e3845d06260b641ba840d034215c42b785510b2e19f41748443088a07a403680db0389068621484730762042422e82030342117c0e3808906260b641ba840d07ce130c29181bf05d2154c2ce844303ca0b0c11641bf8406078c154822c82130ec41898473081a169c2d485510ab61bf408441a187620c4c16c847308520dd420681a108ba169c2d485510dfa131417441a1837e0ec418982d908e610a41ba840d0ae215bc2b685510b2e168433e82e90886111422f80db034201b40e381c5894a07120dfc3b106260b64239842906ea10341f383e9044e06fc174854d0aa616842ce845f088611140e381c500da036425241c787620c4c239837501e2039c340855707d1071610180890c9106b609880f10265060e0d6824e81d70b7c32c40d586561052061c1a70de902be24a845080e319ac08f405781aa032a00bc1c7017e005c2f78181027201c200bc16f086a04442f7818108c2169c2d285a90b2e140437e8675088a07140ab815906ce0de41ba836b027212e4088816f023e018c26e82c1095212fc25284d109ca14940658017076e041c0758057015e0c441f580c3000a08b2057c2f50bd101c60b7843502220acc15a827b0b36165425c84ff0b4202bc0ab818300e2117a13dc2b5056605bc21a81110cea071413d828d051e056425285030c9216b40c142f38b2a143413e405780ae015401841c7855e071a114c3270595071e0e380bf0be609ac11442e5842606e214ec29d08a108a62f782e50bd20c9c24982290b4e1544165873c8453124c11442e589260b9c21a873f08410b2e05886f68517154c26042878dfa0f9a0c1c435030609e61db845e84770e7c34e42298daa1cf2003c4b5000d082616f85348007000c17241ff834a0cec17b41d78b42191a0e3c2af086a))) (q (ReplayFast.packedGroup 6 0x73e24883cc839302e409c80410f3e1b6c2bf40f98066029402740c3859a0b5403a80a681771a6420a40378f8a179c01b80bb05461e9c2fa40bb806e04940a48453067a02ec2e1848b0e360f2c12a80c30b36167c295854504960b140d5821f0616039407c83f8818704940a480370b860f2c19e871b0916004c2db845306361bac2dd83670d761d041fa81c90f0102ee01b8453067a096c2fa848b0796010405d84bd058a14a410f859707ea0d9c37540bb8a8214ac12d8526806f004c3e582a90bd2116409287cb017609bc2148225029204dc229833d039e0c6c0eb85a709ee17b41e38309016600dc09a80c2806f04ac01b83870bd9075e23086470f0a17b20e7c59b0b3e14ac2a285b104b6141c0e7825081770cf40eb80bb08b20f7c0558595003a06e43c583068b2b064439341d7824a0cf409b84530f8a004c2f382a708521d640eb85948eb310a422c8759078e0c2432380b30b4e13dc3e185d8819303240ab4387878e0e1a3e5c7c50bcd114e3e2828508a61f262f982890bcd114e24884530a260e6a3e3c2db0bd91f1619e849704d610823dcc7b90bd91e2e0b3816301220ada2d7c17b02c604d639d85d881871cc42d7813480270cf43c580c30a26004a3e1c73b0e610e4e020825b09790a6e228839305351e76135879c8f83025c15f47bf828e044c016812085d7153c175859705b6142c08d85348423084410e82d48f7b05ac2fa4107820e130a1f3c1fb03f20f9a3ddc3db08c91ee616d85e88f6f17b433382db038d1ed619b83068f670b6c19287b18a6a161c20946598cb217b23d7c6f10bd1172e30486050452172a231c6a10829074600481d083d30dd42f941218816048207fc0ff08c6058a0f1c1e903c60b123d6c4070be51de63bc85f08bab186c14585d48f57050420b46318c620c9430d47a9865617a2143c40906d20a1c20947a7879619c23d2c2290bd11e8e2a8831281ef165c07b47a18bda0ea61d485ea8b3b17ac2d8859d0bc91a1e1a386868f3f06c438f459d836202e409f80410b3a1aca081c1b902051e762498420805f0524017479b8176008210cc219043a0c1a2e6c3750bd10e5e2e683970b6d1e662eb83970b8519ce08186a50ce60c22186c10f0b99040e1868103060d1e5e10b8213060d19ee0a4867a8f2b022c16a46c98d9217e41918612874b01042d840db81b617aa007c011001e0e923bfc6df0c8d17ee3bf8621066617ea218c5eb086217b22e0c5c10ba51e4e2f58791859217b23c7c5eb0bda02e421846e18dc2117a3c6c011001e0e8a3c5c00f0cf11e260c684688f0f11843c2c17b0dd11e0e21784350c71036e06d85e88a93156435943bd822a1524293418588ea0612149c3bd052504b618f812c8e1b1164386465b89261ac2174c47105d110c6218865a81d70c7407543f387a6123423282bb08ce0264352830f004203f41b2864103de0fca100c43304010a4e23a82928d73095c35c42e988120ba2278c0b909e115ee18a857a816f0c5c05b469788661a5a27fc11309fd1d86088876087ef0c541fb455584ae15523c0c2190371187e01287668ac718cc310861f0ac51dfe191831d0bfd174618b82ea8b8317341b485d08ac7189c2e0856286070c0c22145498a5e152235cc1b10d711de63bc85e687430e8417c470b87520d5a1eec01d00360f722c8c5e908860dd42f74575885e1dfa276c1450af10f061cd8452829f053c09242c988621642078c109096d03a603f82c881cf03a427680e701e2030205bc0b7078215d2174c5970a9e0df417481e90e15177e05882ea8ac7158c2ef424f8b2e1c242d5412d84ba06c4096824e8eff05bc0888156813702dc04d477d81320082273c173088d042e26184e702151dee318840d0c2d1de624185ee8e7f1cfc2fa44798be217d423c85e68eef17b436a85ee8eeb122c38c47738c3e11721d5c631075618e23b8c0d102d11d8e2f4836f0bd90f861ae876307c11dbe20685e887d717fc2e985bd04be0faa3b6c62f0be51dae2f6836b0bdd1d76130875c8ed302fc2ec45b98a4e16e23b3c15b02b203b40654761885e1d823a4c7490bb11d9620385f080e3102c03884148ec70d7407f836281b7036c2f7476182de056a3afc6250996180a2e2c10f0b891d7612e85b28eb702c42ea47598bd20c6c2f6461f8eb20ec41d5861e8eb318841dc86268eaf04f42e647538ea617ca3aac3c906bd1d4e2f8847f0bcd11ee2fa85e708f617ba2d7c0410b5d1d4608284648e9b17cc102c2050be10b2e08a82ca8e9305bc2e3473f8be61c7623a85e68e0b1c7430c840d0c6911de38285e0821b043431c863508ee18c2382c0170ba908362f685e50bd608342f746e38dc6186c20885d48c5f1c142f740eb817203aa086c10d0c6e11cc317470f8be61cdc2fa43eb8c4217fc1f585bc821b11c408645938b261c3c30d42eb881a0baa39ec18d00411cde23985ee8e1f18ac1b486308dbb050420a45c18dba1702386c46108be1c341d8870e8c83041407e835e8a4b190430082570c19063e00f801d031d0bbe177852501621742395c4130e3b101c204861a8aaf154c2ab47178c7e106a06cc61b0c4a175408780d88e1f0aa4303470d8c660aa430546d98db2185416f86128e0b12042f3408f811e011a0bfc345073905f60be817f0c910fde204841881ef14a429340e187ee) (q (ReplayFast.packedGroup 6 0x135421282cb03160e9c2f481e902a20b54337818d0db208bc108821b0186013413b81cb033a036410f854d0cfe0f7637285ea83d312341358425026e135413a81e90bd10b2e246846883d3071c2f9418b859607a4246826b0cf6062c2ec85e907ba17ac1f987c508920a8c2f285b10bda097c16d8439081a116632d85f287bb176408a82fb05b21672165c48d04d6109409b8595031617a413a8341038e0b2c14385f2859717a4246818b04d616542128275068204dc0e382cb0a0e03f405e80ac85971c442f941c7885a10342ec81c702f617ac2f783d7059617b20e3c42d081a17ac05c82d9038d07a61ee85eb03d2171a224c46b031e01d20f4c5e903d212341358425026e165422483dd03160b641a581cf0be610b420885d9099213a42bc41e9891a1ac4135859506921234212813708920f742f485ef0b8e12340c585d903d217cc0b785470bd5112624685c50317119c232818b0a0d0fae09c85c687bb171c24686b107e60a742f4826b0b2a12d418885930f8e03ca1eac48d0d610d5624683018dea141c2344227802e171a0aac28907f20d54113403f856200fc1264065821e02c429a809a80b30a9414484070b0e16142c785970d6e151422380df0a6609641268065060214d413f807b005212dc0aa8058877f0a3c39943b184ba148a1cec317021e02c408e84ef09d2157427986e508b619921c6c2730d450e1e0a5851e841f122c170820f08b10d6e24787190a0e119215cc2b90add0cb6283846a85ff1ab41df82fe862704f4087808685df09b4123411b85b2153c2cb85350626046c22242eb8caa0e4a13bc2770d7d0b261a3839c858f0d0c34142ad85120a4e15286f30aa905f6174857b0ad101fe156807f058d032608a84a70946131c0be80c8850f121423341858852061211cc41105d50896207829281e71044079421f881a0bba0f2c40303c908760e783dc83fb10243d940bb880e02ea0d9c325050d05a608a866681ef103c0d9409584c60892049c3d306b9023e0198299034a091a046c2c300ef0a242f9403b807617d41c5803b070601dc2fd85ef0e1e17ac1d885e5017214f40d886ee80ef0e0c01d838b0a9207f40d285670d0e09bc0a586c50935013e2f9842d054a0bca01dc2cd071607f42a48239009e11bc046803300160d9c04984570076023c04a80f700ee166c14285f3085a1d242244095811e011c04a877081ef14ac2f285e704ae12f2049c38b03fa152411c804f08de0d9c03787070b8e13142f9408d8bca17ac2e381c90b61013e11c854903fa0e2c1c183670d0e002c2fd838d08d2119c15183a707aa0d6c10e87c1012602342dc845707d605a4005804f0b9217dc2d985db081e05bc240825b01ee0e1a027c04f043e173c303840f0591087e0d8832d043e15b427084810d9d115e0198456809f095412b825f0b6a00cc02745b98c4a183c30181b10172095c10f45a38b72093426580410b650e3634382390a920e2c1c183670eda17cc1c685c7098b1d2420783870b46166a1c6c66f07aa1c4c23242398a9207f41c68383091a131414c826b0d0e052c05282388bc304fc2d842d5891a0f5c0c6818b05a9168e29585e70bca15542f543d7891a11a423383d70a0d152628981fc89e31e0c2d185e089b71b5c20c4451828216342c280070aba13cc35b84f10d66011420181e5040e01b639784c680cb0194036830085a306c416f80850a9108e616882d7057608e2085c70908950306144845081370c5c05c84db09ea15642d280c1010e02dc04d810a8e531b1c1ef40f3821e02c4079472787a60fcc37686af0d1a0afc389c2150ced1b6e13986888ce7026433946d584de1352170c4690d4e1eec39e429d886e17b20f8c493053902f608080bc82870d0c38d40db81b617ca03ac0750117022c0f840a78b62050c2e3407583e201d405342c9885a0b820ecc2a7059107560ec81d48d5f138c376869981320aa415f45bf8db216fc29a46678302199a346c4670132119233ec021057e0f44338464f8132119a2dfc4370876177203ac1f1002201d434645bd852e11322c1c0b90dc1149e020813f0a4e1b6c11b436d854e179a1acc0410b060e4a063c3fd07f60db406383588a0f0aec28343dd890a11a423383dd043b087415f4595891a10822a1c6db0725141e15e802085e70bcc22141c7822a071c39844918b3612b420a41ef86be0d940f781dc88b3119423387190ef9009e01385548323059c0b180910321114e2a182c488a311d4153868087f30a2417986ea8417123c10543f584c216f21e3c75d0b7e097c300438f87a61bdc3354387885a11121a8c17b0f310c2e12e85e4860f098c209430586a209f2181c45d01ea1182180c259058d0b86115848105120c0a16ac021057619f214ec44f053a08ea0ebc2af09ba075a166c3470d8d0aa60c78467043a11a2071c513047501ce154844f08a201cc07186608553049c24985e7090a17d42d882a708660aa424285f5092217bc23786d50f0e17b2154c5a70a560e4a14dc481081a0dd437542098bf20da42fe42038656177a0d9c37302e61ca2096c1210c9e01a406f838e81371ab41df82030609021621b8208800f161427980b9028216342ae83210602100c099812f010a0b8418286b7095e04b402080430366127c003809a84a30a6c227422589061aba10fc7130609) (ReplayFast.packedGroup 6 0x5c2fa4005813217bc2078597085e05bc04c843d00061d3422384eb000a02840c1853b022216ac0f5864d01ba12fc27284a909a2047c015850103d20dd40188057018a099c0644057885e05bc08881590ec203b402b40c5885e165c04c843d00061d342d584eb0142060c32680dd081e05bc223811103d614d402a816f09d6165c0028099087a000c3a680a1030610bc2d5864d01ba103c223853b0a0204440f584a909a212fc272811f03d200c427f80c506621a7c2c6851b06ea00ac0ca8745019317a408585e4818b165c04c843d00061d342d584eb0142060c207842f02de111c29d81eb0332195a050c0030be10266207842f0222026429a80a10bd60b7c16c85ed070617a2050c099018a001427580a105760324002848f0d350326339833709da17a2050c00502a2044420780990b2e05bc2178367089602842478464818b0544088840f000600142cb816f085e0d9c22580a1091e032406282bd08c9032631180c90c5214d41c182d90c310316002848f018a0aec35340c58f36000c27583370c321d0c2bc40a1850a123c1e483cb079e0f441f7850700420b4c05083990b7d026604c83cb045a031204cc0c5000a123c217840f0222054425c85350bd60b6c34d85e908ca0aa404c86a50d390316002816f022217b424783c9085e14041af80c502ae05ec2334005800610f43a98004819312e431140058006165c207842f02de111c39180c90b16046431f816f081e165c345842f088e0a3c2d581eb06ce140427581110c9a047c06e84bf097613942678535049e0bd40ce81a5062217dc20a858d0a3604ec018876704ce00140c68054827714041718353027506360cc81c28307046431f40c9800610f43a980c8827701540ad40c9800613ac2cb842f02de103c22384ed0e45000e0c1818d085e07242cb813b000605bc207844b0ec60d9c0c1846f009a14041e480c88393060c0c68219027601340e486a9079608b62078111097217aa10cc13b009a060c23781510ce21a6423341c9830611bc09d804d0a02063435d83c908ce05ec04c8575018a0afc10a8364830704ec00185010b2e16ac1b38763030617342f740c9819211920c1c04d09161aec1e4846702f602642ba80c506c2085433e413b845a17d2064c46702f602642ba82bf018a08541b0403f843219ca001c22d059617d402682d5051209bc13985b50bee000c0e486068007103c21781110a6a13ac09d816f09fe0104165826f04aa0b9c28082fb06720f7c059857f09f614bc281803f0306032400142d58b2e19d4165811904e611bc0c682d182961d1a165c5970596108423785ab06ce0bd2165c22d0b2e10bc0b7840f087a0d0c0c685f5088e01343e442c7897e12a427284d1006108b6116818d081e005a116c22d058e0a1c2f442c789d604e42bc428784d60b1a122c119014d08b62f3840f08ea0062085c1a504d2091c142810a83870cd40e142238922110a0d1c1b70a1e068a0d9c223075a06ca07fc5eb0c7603fa10bc29b0f46166a106c73f039e11ea02dc09100b507ce1af8363042e0772080c1630f160644080830882d7125c13a40758dbe1992017c16b00ea00ba08bc16b005e01340f9879d0c7100be122876b0bce17bc122822d041a0a742f68481087a06f417d83a7051207fc01785e90b62103412d8116848b07cc11685f30f7a09bc10d422d874e07cc2f7820d0f7a08b43b68244822f0a94375815507f2166c08b852b0cda092a122c5ed0bce17942f98077054a095c16185410a7e14ac2cb824b063606ac28b85e8845f16c4175808c845b1c44143809904320afa10dc485084107ce0b581f30419084611485ec83e70d0419c81f3074e17d4242868d0e220134188829d057e0844104821b0bdd08262ff85fd0bf2082410f85c88437086c09383390bd20c4414e85ed05b60da407985c6843f0b6c079421b83e617d41d384850d1a1c441518339009a0afc108821b0b9616d42a6825f0965086e1d3828702f6086c2db8543072d086e1d3828702f60a7405385c7082216c408787b68423121403982a883e707cc02687bc83e717bc106833903e6179c3b685f3051217a42f2829b0b3e1514161420d8f4217ba0f9c5ef0bda0d041d441e988fa15ca0e5c18d0e99071e2038409081617cc2f480e30b8d063621e870f009a18ba018c61f0061062e0d2834704de07ca082c433076a0acc342404f82d216c2017c5e90be617bc14d859b0aa20d04206804f03a60c2401785e90de217cc2e385df0dee17b207fc1150b05038e07f80e308a903fe09582a10476091417c40d98512139a061c5070f120082045c6690cc901d62fa804d81160134246807504ee09ac2ca834705ce07c40a985e50be6171c207810f05a1022e2f6804d091a09ac2ca83470d120b1c16a83d700760aa4320808a80eb01341358595068e123434482c701860b541eb803b031e1904283807481871234135804d0d1217ac026826b0b2a0d1c2468689058e179410685b1036208b42af404d809a062c135848d01860f2c1ed83d906aa022e2838021003a022a061c18b04d612342ca80c308d2041406c83cf07e21e5401040d984d61654026834a818709ac2ca804d0316141c1e8834a809b030c246826b084a04dc0c5804d0a0e0f6c1e885e9038e1162061c18b009a03fc283404d87aa09ac2ca8311091a)))) (q (q (ReplayFast.packedGroup 6 0x2a40bf828506ce16b203ec43d0e7e103c08c80be80c301840508065019209cc2f2809b0bce0464245842d00fa0b442f440a18bca026c2f580650bce01840a185e9085a02c405b80a10a9a1adc2aa40b7828617a435d82a300fb17ac0d88257039901862f2809b07c617ac03285e7081e10f42fa873f085201dc1538173069e095c2aa82ad0d7214a4296852b00fa165c299855d0a8203642238061016e08820b9c0650bce0a9c2f583230f1d026e03285e7013617a40588198813710f403285e700ee17bc0e585eb0192009c16685e480cb01342fa85eb0852103c09c81b507c60a1c0b585e90d920b6404d817300ca10fc07941b5827217ac05c810f009a17d4214840f0e6e18ec00b86e10bb205ec37485ed0e6e17ac15781f6835b1e5c0dc40318062176205ec0bd0dd1059e02d81668337122c154864f0cf906662f785e9042e17aa083c02f0d7a041a0cac1350bda17bc2f581150115063616c84aa816b0edc05a86e0815309bc054418b89161a6a01bc33907a61bfc17a401380261dbc01b416f85c218420a9c1b10cbe0bc20a7c24105f2098411d80330b61051612c85e681ab0514058869301a904fe23783cd0ea50476099824905e1015e19f83cb00ae0392067c0cf0659026e16c80b1081a043c09c811d0a8e0e74275837f013504ae1da864882531944223411f830e09e203cc6ed007e138a025c5330a5101061b580c4804304ac2d182570b65002603c802102b2012c00485f3081a17a42f085eb050e02e40b785e6801300842f9800900f2056402583ff07fa10342f4803b05921672004c159023e01e42d8802f01720ff400486e50ac213f41ff813f008204ca08fc04b0bd501e60ac8021024e007a010c159004201e4093815a804305640108129023e01cc33185d9090a1cea094c1590042047c0258128828f0e4c2d8412b84b6168a094c663090a17d423780730bb2073c1fd85e101fd022e04580ea8043012c0ac8129004201e432d821d02b601cc0c7412982b2073c32d811f08f601cc02580090ac611ec2fa802f07f604a42ae85a906da1172094c5eb024703ac2f6411f80f2056a054c1a50ace0d1c0da811f048d01e61fd815900f217d414f846f039e012c0e981f10c2202a43b985a70ab6012c0ac802f00120ff41ee40a9853e11bc0f885f501c6073c1fd838b021a1d3c1f08363099a0a84330801d019a107420f80a90bb2002c0c085c700a2091407f40c78552008203cc159090a0a7a010c04d043a12140e780210c8a1a32025c1c70be201e402582fb028e054a03cc12300960ce436180c7067a10741a0807900e6040a03cc1030bc201e2091c6c3018e08fc09440c78d86053c02583390206031c212846f07fe0fec03984850926049c2fa85e1026a184432385a709ee0e9409840c780960cf41a08137083e0524095807300f3198c2278367005e176432d8123041a0aa401080790b6217bc2f685e707fe03241c980410a5214c4299838909fa066c06381ad03a9048e01785b10bde1794004825f0082179c3678123097904ae02583390205013e387804d0ed9012e027804b02071dbc2f9404b809604aa00fc5c7081e17ca00dc01f0036040a095c12b0307103c2e3412b809e17ca062c22b08a61b3a027c12b02b60314027416f87fe0d642d8404f825605643ce821b0842109c2fa861108de04dc0ad80730292176439a85a709ee013a0adc5e9028f10442e3412b82b2073c1ff83fb05ee069411e83df0156086c2108427016613342fa846f026e00bc2d786e082471bf429640c5847e04aa025c2f7048204aa004c1c7001217c2010c2bf00421d442344009818a0c443ce81cf028e012c004818b0275012e06283110f3a073c0a385ef0d6a048c13981cf034a062c0258247074219820a3c0c5028e05660e385f082af0c9c18b8620828f073c3d740c58be61dbc06287650be5047e0258008818b047c062813b8bde048e19985e4818b17cc20785c70a26031208fc3110d8d044619785c8821b0694121410b84c216da083c763088502b606880ac81f70dcc1b884b681e30a94306406d880616142798141000e079403640ed821e171a06ec32301b9037e30b81cf0c3503760d880b90082097c09f871f037614c4201833a81af1e4c064c2a50bcd03161a18678818709740d8814108a21062050c5eb0bd217442f6409986ca08540f74061885a11d414486eb088e09f413f80df03c201841c04057867e1b3407d869a805b123c1ad8719079e030a002c3e907ce041a001c0050bea0284001859708e216ac06e840f085e05bc22381eb00ae13ac27681450a7603241c04003800a000c2a984eb022205bc20781230e2a015c2808597085e16ac22381eb00d600b4173809909520e0426880c5028e14d41a9829102b5031602b8597081e10bc0b784470b5607ac2758111024600b4173806b01320e0400280030a02031431b40c98b2e16ac280842f081e0444062c53503020d4c2ba409989d605bc2078715023218fc088840f0a02165c06b80050006060431b402d89d604440b7840f0246165c217844700d616ac0f58715000614d404c8147005a186413d80f08133103c08885970b561d8c1a784eb02de048c38a8003023202643ab86188133165c207842f02de111c03585ab03d614040888109058d015e2078003000a10f41f1810d0063) (q (ReplayFast.packedGroup 6 0x7406480130bd6179401385ee80c304d407f405f8be600740648013001e17642178127009b17d400781350bc2013201ec6df007901363bf803c8027049c023804d0026017c19c81ff099a013c2f7822f0bc9004e00e833d002611bc03c820c80bf013400e800f00be11bc357820c80bf01340078127008e176402f8663090a17d4360805b0b4d017e00785d90876049c02385f305121dbc2c8859b00b714ac0a3404d824e011c026825b0b6101361d28047097a14ac2a0853109fa14a41c482a5001e17642f08115046e04c42fa85ed0b6205ec0c585ef005e01342f480e303fe013c04685e4809b10ec16d835700120ef2023c01d0bcd004e0e780130be500c62428663006d007600785d908b210f400e846f009e1f14143816b04d601942f585e9084a171c16c8149022a167200ec00f0bb201342fa826b00621f1424b8425026e00740a48135007a13dc2d382af0e7100f600785d9022a152a00ec03108b21f1400e40318062116402685f50bca011c20785c7024e16c4007803d0bb1011e01885e5009a17d400785d9044e049c2d8803d84be0abc293403188b210f402685f5059a00c409b857701b500c601881250062003c2ec8459085e01342fa81490bde16c40b484f70b4e075a018c2cd08b210f4026800f0dc600c42e34037801e1214063401b809a003c35d83c90335003e01e8037021e006c00785ed0bd601842f385f30272073c2f780eb011615740bd85a9043a178c2fa403d806e006c0328458806f171c09385b1006e006c2f5803d009a17d400780b9055e037421885e5062e0b342f4403d806e01342fa845908e611bc00d85ef0bd6171c13a8277008d00de00d8037007a17ac2e3820d0e02049c023c5e501ba16c201ec5e7003617ac00785ed006e073c2f980c9053a054403b803d0bca155412b82930a52165c29981b504fe09f41b8805f001204a201ec1cf0be6179c00d85eb001e17b414e8701069217d41dc80ed0d8e1d8a01bc01b001e0a7401e85ef019217b42f585c70bce01cc2f9836b006e03aa01ec5c700e6013a01bc1b50ab1007603285c68037006c1b386fb00360d9c01b800f053a1d8c2f98459039e113c01785c108de12142f385f5054e11742d38551007a17ba00dc099067207fc1ef82f7047a108405582f50036003c08084850f1a058a00dc099067200dc06281cf0be6016c0ff800b00360f7c05980ab05ea19e41f68517037200741cf8047014e115c0378160814f17d438e8183014e059a04cc01b0132016c10680c0818b0e341c340c18182003c14e80370132073c37185f3018a110c2cd801b006e1b8c007829d0b8e17a408780e50bcd0306007829d006e02640e786e30be60cf400d82730e3617d42f685e70b8e0a9c060810f02a9031600d8099039e1f2204cc01b006e003c14e802f0232052c08384850daa02642f386cb0412095c09d874b0189041e0078119005e006c01b829d0bea1844083845c808301042f7414b803617cc01b86e30232003c14e81670b36171c08787b90a41046623786d50d96003c01b829d023104ee09d85d28233171c08c813b8296189a08cc10f0bda06fc2f4401b809a04640ff833907be02ac00d819082330464188813a8297087c30b413b809a17d400787c5005e196c22c8037053a013c29c85c70bda17a411c85a4823301342fa800f0f8a00bc1358037053a10842378539020f17bc2d385510083171c01ec7a50bd900de00780730be600dc1b386fb0ec500de020804d0bea049c2f080730f8a013c007802f0be6046414e815102761ddc2d385a509ee165c299810702960a34147803d06720bd41ef80b305ee00dc0d383ff074611140698176807b003c03980410f8a013c02685f5053a04ec3bb85a90dfa17cc01785a50a66052c147828d0b2e04640a885ed0bd200f4285414b83621a02083c00f00e601043e2804f009a17d414e813b0eee16a437e85a50b2e00bc2f9811902a20b343b78107088a0a34147803d8bde1ebc01e81768277010402682af0be903b615381b5038101062f3807301da17cc39f801309361b54093804081db049c03985f300b6013c2f380ed00830a24007802f019204ec2f285ed0bde16c4132804081db179c039805b009e003c2f98127053a07fc3b180c9036a14a40a340e58a560392053c59b09ee029c076803681cb0e4c29082db0b750266151816e81231b6c0a5842280b70cf41e5848b0eea083c072403b86ce074c179400f801e1ba201bc3a50265003e383815f00b600440f98091037607bc04c839f0d76071c00780370075071e2428662838b17cc0e1c0610b8d06ee32e82b681bf17cc0e7815701be0c7430941b58b2e14cc14486eb0363002413e41678dd6179a0b1c16702c506a6205841683330e0c1af817f06ba07b407040cd88aa058c0668660830b161c2c285970b42089422e4173802209b401981a9048d015e11a848f00ad050e08782c0827f161435b858d0dfa081c0fd81f9038902de10383af0c9101662c385330b2e10dc14486eb060a0162054c4290a82166c2d38721058a110c223818503ce1942050c13f0ef1026e1a281a504d208d40e8407f8b1e15142c285a100fd01f616b80a507810186032806101361c042f585f50bce0a9403e85d9087a10a439f840f021e02843c3879081431c042fa84290bd616942cb857d0bd2) (ReplayFast.packedGroup 6 0x12407585e502a617aa024c3d300990106017801302b618fc00086e70d9610542c3854f0081010e1bd808d011d00e62e5860a806b17bc20a85870a9e0842019c10f0a6900a603d804b0092010c26b809e80030004009815b004e1da2000c5f5004e18440a88033037a004c0ad802f086618fc0a284170b0e161429985a10d6e137c181846108ba0ae4396824d0c92131c00084a30a2a00a40db82fd0a690006000819700c500ce00980270066056c3b440338bea00bc219802700aa1844009815b0c7e105c2c285a10f0e171c2f485e50652043c3dc83b0804f122414b803504da00cc0138495046a01f2013c02f0bea00cc01a801307d6022c0ad80af004e04d401c84c0804f004c0ad83eb08660abc06887870b4e12b420a83110202009a045c1a5011608ec17c40af8026056c1f580e50073169c25687af082900ce01c803500660e542de403384da0a5c019824703ea1132019c03301c500e6017829700721d3c01c8035052e05cc32940398bea004c1f580e50b4e12b418580f0806b0a5c057802f01f200e408685f50026056c01a85850b4203f401cc0f904d2004c14b80ff034a091c01c86c70622053c38b85850b4213cc07680e506a2059207fc15b006a16142d080e50bae18742e186330c5a0c9416d8437021e09843d840358f561b7401a832507e903e614b80af005e004c1f5807301e216142d080f90bea03f626081350f0a130207cc01307d601cc07885850b4203942fa40f18352106c08885d281db04d42d085f50bde10142f6404b8096003c2f384170dae051a075c5f90aaa184a072c5ed09ba17ba071c39b0b790226044856481c310cc153868481bf043c090408f83c6023a06ec3b70255036e055866a81b302ac1af8365072208540ee40cf886e07f204dc09b01160e640bf40b7816e0012036c04500d9016623f858700b20dc40484099881e0262063c43d00361282062c42b0471030609e8142816b061c05a40bf803e11da053c411034102862038222813310b406c40378baa00da048c42d0369023e0c981a2811b120c0d9408b84e2023a040c26d01f101e61e5869c806b042c01a40778c6200da03ac31f060d002600480a080e700241e3406f80121662032c0090e990186004847880bf0024102405b80121d4a02ac0090a49013e0048556809b00241a6404b80121602023c009093900f6004814c8077002424c4037801218d201ac0090c31009e004863c803b0024013801d0be1009e1c286d0803b002401b8077003a1d4c2f98027006a1c1400d83c9019219dc01d8588806f00742f34035806a009c3d440358012009c00e80350bd6179c2ec87530be61c1401e85870b2e00dc345403d801200743a98027028a1caa01bc0090be605c400e85e700ee1d4c01385e90e0a006c2c385970dd60d9c1be809303a6045429982810a6a0b7402a40358012006c3a985e9062a179c03b85f3028202ec0098748806305143d8401d8012009c1e4848f006a006c3828031003a1a6c2f585f10bb217a408a82d9062a14d427a85590b0e05041fb80b9023900d62478250806300b4018848f0792063c2f586ed0a0e03f40f74031801217c4105866f0bb2009c247817b04a20024382801b022a17a416c853509ea0504332402f801217c2013c027091e0f241c1802f01c208c41ae823303b9009e013838305ea0c441e4838306ba00c40f6803503a600bc070846f090e03243d6801b028a104c2c385850a661adc13e875f0512181c26585f6806b0f241c1835d006a05fc0f6403587920e0c1ae803702fe0024300860d03a603c401886230da6012c01a4037805e0e0c1e4848701c100d600480f1003618d4391827c80631ed419b81ac805f0e0c3aa4027870605fa010c76302cd007624780ce803710b42f94013801200d2007c1590013008400d800f0bb200842fa8435026a007410680130012011c2e386c10272169c07f84f70672192c05987288043004c0048047003a003c2ec85ef0876008401381ff0672024423784850be6032414482f506ce06d429f82c30bc9009e010800f0bb210ec00980090bde171402385c70bd204e404081bf0be617b42428726804317ac00482fb038a0bec018401b801e176400e820d0012056c05f40138026006c24580090189006e0e785f3001e1764004801d041a060c05f4013839e17cc0e18009824e004c2f5801d008e004c00d8027005e17cc00785d90512032414e805b004214dc294827d00121962017c01b002600dc00785d90bc2006c00981cf0329009e16680130bd6004c01e802f039e1c04013402f8012004c00d86d9005e013402786e5063a1dea026c01b053a15641c485ed0bde1c2c2f4403d801e176408a801b053a004c02681350bd21c040ab802f007901362f0800f0bb2045400d80130cca13e42ae804d009f1b6421e81cf022e037c372403d831a17a200dc0130036049c166804d024e1784009801d001e17640e7866308de12142fa8135086a00f4386404d808e007400785d90be610bc064804d0e020a24027805b0a6e166c13e80090b21016e02d8046809b0074064800f0bb210bc106804c804f003c09a84f1003a08342fa85d9022a178402382a70bd601d4323401b801e176400d8663090a17d421a846f039e049c00985e100c1006e00e8027041a006c027402780be006c2f980470512))) (q (ReplayFast.packedGroup 6 0x1541f1801f028a105c0078029004a0b7c00b400f803e00240a284170b0e0b9c013810f0042003a013c1450c120a2423f82a5082e161c25685970a6602440198099005607841c04021854a0162005c055005a0cdc17d802707c607fc01e800b0042017433c4021804217d2005c1ff001600e2010c02f008e01cc00f87ab0b0e16142cb85c70082179401880f7006a008201cc049014600e2024c33704da01440528678807307fc005826d066e19e401c8097010100e619b869500920b3a016c02f003e00b42fa85eb00721792024c2990cf100e618f825d09b615c2016c02701360152013c02f0bce17d4020802705f601841f1801f028a00b420b402181f612dc1468020805b0a242c785450b0a168425682a7005a012402780390786014c0544027805e17d400f806100aa051420b85850bce168403080d7004e01840cc83a7054e00b202ac003005d006600c811e80a700640c2404f803201fa026c0190625012e00c83b08093006418140018002019200fc001003d011e000804e807700640b6403980320aaa01bc0190a6900ce00c8720805b006422e402b803209f2014c0010c55009e000803a804b000431240218032110a001c5e90002000c08185c70bd60c540108065008200942f74021800600842e385eb05b20c540208019003a1d8c0794025803210542c3837502350086000804f0bea01042e380010206000c23185870d42161435b85a10b1a15742f5801905b20bfc00c82d90a6a044c01340038bd200040108003009e000400e806480430004001805b0006010401085c700be00b42f685d90af21a4410140218002013c001c5e9000200642e3810300060c9432185870b2e01041ba80c7008605b414d83bf050a179c25b86430b0e13ac2a7832501620a2c176840304f6067406a87bf00560bbc2d8401780320092001c32b0002000c0208017020610542c385970bde0004081801d0041000e00b80030f5e015c35540038002010400b85c7020610542c38003018a17bc00e802d0bb900960198586802f17d401285c7002e00e40008019020601bc20a81050086161c2cb83bf02da011c1ba8029006d011e0008019020610542c785450b0a16842c380430c0a129414482a701c2024406e83e501d100e60008017004a0f8c081861b00ee183c32180e10b0a0eac2d0862b0002006430782a707c61e1c05f40178002010401283e3002e1b2c2e381030072000400c802507c6005c36580410086171c08184150b0e165c0b683bf0b0a13cc2d08105096e0c3405a80870985010e00c8379051a028201cc019082a161c2cb816d077e04141ba80c7006e0a34014c0c5096e006428e84150b0e153c2c285a10b1a12bc29980b10516039c0cf840304f600a42614037864a00da00bc001037a00942e3810300de005c2f48037803210542c3859702da0efc2a78375018e0a3425d85110071005e00080190c36040c012806f082a161c2a785c704521d6c2c285a10a66140427583e3002e09a4023803705da029c20182dd033a03540158069048e0a1414a80d302f2010c28281df09a6020a023c377021e04b201cc0b10e4900c601885e4804b00942f440358d6e168412e803501121302012c5f50b8e00e4020832b0002040c00c80a1051e10542c3828d0b2e042425b84a50b0a13cc2d0858d095e14cc27580b10516039c13d831301be192401282b303121a12021c01900d212fc25b84e50a12127c0bc80250302057422f80ef019500e600085c70206010419582fb003210542c284f30b42030401c4041800217ca01cc01906fe10542c38597077e0df4252836f0b0a13cc2d080b10a320c4c22086490566080201ac5a100620eec29e403180321adc2d0825d098214f415c81af01ea0f0a014c0d503b6009415a8282804f00642bd84710b2e042417480030a660abc1df84c1096e05f4031849f032e143200dc01902ea02ec03580708033000400d400f8c0e02143044001801e0024000400f800211bc3584001805e000400c810d002618fc000800f00321be42f785c7081607fc2f583190b1a157409140198bca003c37385ef0026171c013863f0bce098c0d4858f0a8a161435b80c9013a12f40338029012900461e9835f01260b9406d400f8026009c00785c70bea004400c85d88023009c000829f008e0e54008817f0bc900460138001053e011c00885eb072a179c2fa800f00ea16142d0869703b205ec06685ec80231a3c000c02f0bd2000400980270072056c2e285d90bd610ec18a82d90061000601a801300720004013863f02b6051420b85850d6e179c1e9870303560e3c33580ab01b212c426c8011031e077201ac013008200d42f440418dce000201ac5c70c7e056c2f78325006900e601780130072009c000814502b618fc20b85870a6616142798041017a02b2020c0130c7e0f4c374867702f619bc0e982130e0e0c3c02980b30bce0a941418401025d00e601780010dce1ebc01381450026056c31f841700021b9c01c85870082171c02185ef0092184c30a830d0109012608780cf0bd9010e2f4815b0b8e051402482fb0c7e105c2c286b70e060a942c78545037a010c2f640498c2e189c21b82db021e1ec201cc14502b618fc20b85870a9e00e2020c02f0082034401380010dce1b2c009815b0c7e10542c685850aba1adc2f387030356) (q (ReplayFast.packedGroup 3 0x129428a856b001e17d4185804b001600142f6836b016d0016001800703fe007c0048001082a161435b84f30b1a1bf417d834f00220d9c002813f0e5e0f12003c02f0b8e002400085ef07d6007c2f58319021e001a007c10f082a006c2c385850b2e1684279803b0032013408280430ad1001e05c85870b0a001c01b84f3076601b4099400b802a0ac4022824d04a60974011400987d600bc004800f0016123c1e58055066e0c0401f8464801f002402a809b003e17ac2f283210185002600585c700aa003c1e580790f6a02cc0d5801f0012051420b85850d6e13cc087812f02f611b4151824a801f002400585c7003a) (ReplayFast.packedGroup 1 0x9802f0b8e010400485ef066218fc00f8009000210542c385ef0b2e00ec2c286b70b1a1bf4087801b0006001c17d81ff0bca010c25d800d096e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 5 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h32 h82 h84 h89 h91 h94 h96 h105 h106 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u45 := (R (R (R Z4093 u32 32) u96 96) u109 109)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1974 7),(R u57 Z2925 57),Z4110⟩,⟨(R u7 Z700 7),(R u45 (R Z2301 u41 41) 45),Z3278,(R u7 Z700 7)⟩,⟨(R u71 Z1153 71),(R Z2616 u59 59),Z3591,(R u71 Z1153 71)⟩,⟨(R u27 Z1547 27),Z2776,Z3841,(R u27 Z1547 27)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2016,(R (R Z3099 u122 122) u123 123),Z4154⟩,⟨Z769,(R u106 Z2374 106),Z3318,Z769⟩,⟨Z1293,(R u20 Z2656 20),Z3684,Z1293⟩,⟨Z1705,Z2797,Z3880,Z1705⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R u106 (R u105 Z2152 105) 106),Z3178,(R u43 (R u27 Z484 27) 43)⟩,⟨(R u20 Z973 20),Z2435,Z3380,(R u20 Z973 20)⟩,⟨(R u27 (R u20 Z1384 20) 27),Z2681,Z3760,(R u27 (R u20 Z1384 20) 27)⟩,⟨Z1820,Z2824,Z4030,Z1820⟩⟩,⟨⟨(R u6 Z641 6),(R u43 Z2233 43),(R Z3234 u59 59),(R u6 Z641 6)⟩,⟨(R u70 Z1086 70),(R u57 Z2502 57),Z3515,(R u70 Z1086 70)⟩,⟨(R (R Z1475 u89 89) u94 94),(R Z2750 u125 125),Z3792,(R (R Z1475 u89 89) u94 94)⟩,⟨(R u6 Z1915 6),Z2857,Z4088,(R u6 Z1915 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1979,(R u57 Z2948 57),Z4142⟩,⟨(R u7 Z706 7),(R u45 Z2332 45),Z3293,(R u7 Z706 7)⟩,⟨(R u20 Z1176 20),(R (R Z2642 u113 113) u123 123),Z3603,(R u20 Z1176 20)⟩,⟨(R u27 Z1553 27),Z2783,Z3860,(R u27 Z1553 27)⟩⟩,⟨⟨(R u1 Z382 1),Z2025,(R u57 Z3106 57),Z4159⟩,⟨(R (R Z789 u72 72) u96 96),(R u43 Z2388 43),Z3327,(R (R Z789 u72 72) u96 96)⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2661,Z3718,(R (R (R Z1319 u82 82) u89 89) u122 122)⟩,⟨(R (R Z1742 u66 66) u97 97),Z2807,Z3884,(R (R Z1742 u66 66) u97 97)⟩⟩,⟨⟨Z527,(R u43 Z2179 43),Z3182,Z527⟩,⟨Z1019,Z2459,Z3386,Z1019⟩,⟨Z1417,Z2690,Z3769,Z1417⟩,⟨Z1830,Z2834,Z4051,Z1830⟩⟩,⟨⟨(R u6 Z650 6),(R u106 Z2260 106),(R (R Z3260 u123 123) u125 125),(R u6 Z650 6)⟩,⟨(R u7 Z1120 7),Z2562,Z3563,(R u7 Z1120 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2754,Z3824,(R (R Z1480 u89 89) u125 125)⟩,⟨(R u6 Z1923 6),Z2881,(R (R Z4095 u32 32) u96 96),(R u6 Z1923 6)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u71 Z1994 71),(R u57 Z2955 57),Z4146⟩,⟨(R u71 Z726 71),Z2343,Z3301,(R u71 Z726 71)⟩,⟨(R u57 Z1223 57),Z2647,Z3635,(R u57 Z1223 57)⟩,⟨(R (R Z1585 u91 91) u96 96),Z2787,Z3866,(R (R Z1585 u91 91) u96 96)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z2045,(R u57 Z3116 57),Z4163⟩,⟨(R u20 Z860 20),(R u45 (R u43 Z2395 43) 45),Z3339,(R u20 Z860 20)⟩,⟨(R (R u27 Z1345 27) u59 59),(R u20 Z2665 20),Z3724,(R (R u27 Z1345 27) u59 59)⟩,⟨(R u43 Z1754 43),Z2811,(R (R Z4019 u32 32) u96 96),(R u43 Z1754 43)⟩⟩,⟨⟨Z578,(R (R u43 Z2195 43) u59 59),(R (R (R Z3207 u94 94) u122 122) u125 125),Z578⟩,⟨(R u81 Z1048 81),Z2484,Z3417,(R u81 Z1048 81)⟩,⟨Z1428,Z2706,Z3778,Z1428⟩,⟨Z1851,Z2841,Z4058,Z1851⟩⟩,⟨⟨(R u70 Z664 70),(R u106 Z2264 106),Z3265,(R u70 Z664 70)⟩,⟨(R u7 Z1127 7),Z2567,Z3570,(R u7 Z1127 7)⟩,⟨Z1490,Z2761,Z3828,Z1490⟩,⟨(R u70 Z1946 70),Z2891,(R (R Z4099 u32 32) u96 96),(R u70 Z1946 70)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z2002 71),(R Z3076 u59 59),Z4150⟩,⟨(R u71 Z732 71),(R u106 Z2368 106),(R Z3313 u96 96),(R u71 Z732 71)⟩,⟨Z1269,Z2652,Z3654,Z1269⟩,⟨(R u1 Z1656 1),Z2792,Z3875,(R u1 Z1656 1)⟩⟩,⟨⟨(R (R Z468 u66 66) u73 73),(R Z2060 u72 72),(R u57 Z3123 57),Z4167⟩,⟨(R u27 (R u20 Z907 20) 27),(R u43 Z2401 43),Z3373,(R u27 (R u20 Z907 20) 27)⟩,⟨(R u27 (R u20 Z1377 20) 27),Z2675,Z3739,(R u27 (R u20 Z1377 20) 27)⟩,⟨(R (R (R Z1794 u67 67) u97 97) u107 107),Z2817,Z4026,(R (R (R Z1794 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R Z601 u5 5),(R u43 Z2229 43),Z3211,(R Z601 u5 5)⟩,⟨(R u6 Z1071 6),(R u57 Z2490 57),Z3472,(R u6 Z1071 6)⟩,⟨Z1451,Z2722,Z3786,Z1451⟩,⟨(R u45 Z1866 45),Z2849,(R (R Z4077 u32 32) u96 96),(R u45 Z1866 45)⟩⟩,⟨⟨Z686,Z2269,Z3270,Z686⟩,⟨(R u71 Z1142 71),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3577,(R u71 Z1142 71)⟩,⟨(R Z1505 u32 32),Z2767,Z3835,(R Z1505 u32 32)⟩,⟨(R u7 Z1965 7),Z2910,Z4106,(R u7 Z1965 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R u7 Z1976 7),(R u57 Z2927 57),Z4111⟩,⟨(R u7 Z701 7),(R u45 (R Z2302 u41 41) 45),Z3281,(R u7 Z701 7)⟩,⟨(R u71 Z1155 71),(R Z2618 u59 59),Z3596,(R u71 Z1155 71)⟩,⟨Z1549,Z2780,Z3854,Z1549⟩⟩,⟨⟨(R u1 Z370 1),Z2019,(R (R Z3100 u122 122) u123 123),Z4155⟩,⟨Z772,Z2382,Z3319,Z772⟩,⟨Z1294,(R u20 Z2657 20),Z3689,Z1294⟩,⟨(R (R Z1715 u2 2) u42 42),Z2803,Z3881,(R (R Z1715 u2 2) u42 42)⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R u106 Z2154 106),Z3179,(R u43 (R u27 Z490 27) 43)⟩,⟨(R u20 Z976 20),Z2437,Z3382,(R u20 Z976 20)⟩,⟨(R u20 Z1389 20),Z2684,Z3761,(R u20 Z1389 20)⟩,⟨Z1823,Z2829,Z4031,Z1823⟩⟩,⟨⟨(R u6 Z642 6),Z2240,Z3257,(R u6 Z642 6)⟩,⟨(R u70 Z1093 70),(R u57 Z2505 57),Z3519,(R u70 Z1093 70)⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R Z2751 u113 113) u125 125),Z3803,(R (R (R Z1476 u89 89) u94 94) u125 125)⟩,⟨(R u6 Z1918 6),Z2859,Z4089,(R u6 Z1918 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u71 Z1988 71),(R u57 Z2950 57),Z4143⟩,⟨(R u71 Z720 71),(R u45 Z2333 45),Z3295,(R u71 Z720 71)⟩,⟨(R (R Z1187 u8 8) u32 32),(R Z2643 u113 113),Z3613,(R (R Z1187 u8 8) u32 32)⟩,⟨Z1575,Z2784,Z3861,Z1575⟩⟩,⟨⟨Z421,Z2028,(R u57 Z3110 57),Z4160⟩,⟨(R u81 (R u65 Z830 65) 81),Z2390,Z3331,(R u81 (R u65 Z830 65) 81)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u20 Z2662 20),Z3719,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩,⟨Z1746,Z2808,Z3885,Z1746⟩⟩,⟨⟨Z567,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3183,Z567⟩,⟨(R (R Z1027 u5 5) u17 17),Z2460,Z3388,(R (R Z1027 u5 5) u17 17)⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),(R Z2696 u84 84),Z3774,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩,⟨Z1847,Z2837,Z4055,Z1847⟩⟩,⟨⟨(R u6 Z651 6),(R u106 Z2261 106),(R Z3261 u125 125),(R u6 Z651 6)⟩,⟨(R u7 Z1122 7),Z2563,Z3564,(R u7 Z1122 7)⟩,⟨Z1486,Z2755,Z3825,Z1486⟩,⟨(R u6 Z1925 6),Z2884,(R (R Z4096 u32 32) u96 96),(R u6 Z1925 6)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1997 71),(R Z3073 u59 59),Z4147⟩,⟨(R u71 Z727 71),Z2345,Z3302,(R u71 Z727 71)⟩,⟨(R u57 Z1226 57),Z2648,Z3642,(R u57 Z1226 57)⟩,⟨(R u1 Z1644 1),Z2788,Z3868,(R u1 Z1644 1)⟩⟩,⟨⟨(R u106 Z460 106),Z2051,(R u57 (R u45 Z3117 45) 57),Z4164⟩,⟨Z898,(R u45 Z2396 45),Z3341,Z898⟩,⟨(R (R u27 Z1346 27) u59 59),(R u20 Z2666 20),Z3733,(R (R u27 Z1346 27) u59 59)⟩,⟨(R u43 Z1760 43),Z2812,Z4020,(R u43 Z1760 43)⟩⟩,⟨⟨Z580,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R (R Z3208 u94 94) u125 125),Z580⟩,⟨Z1057,Z2485,Z3441,Z1057⟩,⟨Z1431,Z2707,Z3780,Z1431⟩,⟨Z1852,Z2843,Z4059,Z1852⟩⟩,⟨⟨(R u70 Z668 70),(R u106 Z2265 106),Z3266,(R u70 Z668 70)⟩,⟨(R u7 Z1129 7),(R (R Z2588 u113 113) u122 122),Z3572,(R u7 Z1129 7)⟩,⟨Z1499,Z2762,Z3829,Z1499⟩,⟨(R u70 Z1947 70),Z2899,(R (R Z4100 u32 32) u96 96),(R u70 Z1947 70)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u71 Z2003 71),(R Z3077 u59 59),Z4151⟩,⟨Z739,Z2369,(R Z3314 u96 96),Z739⟩,⟨Z1274,Z2653,Z3656,Z1274⟩,⟨(R u1 Z1659 1),Z2793,Z3876,(R u1 Z1659 1)⟩⟩,⟨⟨Z474,(R Z2061 u72 72),(R u57 (R u45 Z3124 45) 57),Z474⟩,⟨(R u81 Z937 81),Z2416,Z3375,(R u81 Z937 81)⟩,⟨(R u27 Z1378 27),Z2676,Z3756,(R u27 Z1378 27)⟩,⟨(R (R (R Z1798 u67 67) u97 97) u107 107),Z2820,Z4027,(R (R (R Z1798 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R u43 Z2230 43),Z3220,(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R u6 Z1074 6),(R u57 Z2493 57),Z3509,(R u6 Z1074 6)⟩,⟨Z1453,Z2730,Z3787,Z1453⟩,⟨(R Z1875 u5 5),Z2850,Z4078,(R Z1875 u5 5)⟩⟩,⟨⟨(R u7 Z691 7),(R u45 Z2280 45),Z3272,(R u7 Z691 7)⟩,⟨(R u71 Z1144 71),Z2594,Z3578,(R u71 Z1144 71)⟩,⟨Z1534,Z2768,Z3837,Z1534⟩,⟨(R u7 Z1967 7),(R u57 Z2915 57),Z4107,(R u7 Z1967 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),(R u7 Z1977 7),(R (R u57 (R Z2929 u41 41) 57) u59 59),Z4140⟩,⟨(R u7 Z703 7),Z2329,Z3291,(R u7 Z703 7)⟩,⟨(R u71 Z1156 71),(R Z2619 u59 59),Z3598,(R u71 Z1156 71)⟩,⟨Z1550,Z2781,Z3858,Z1550⟩⟩,⟨⟨(R u1 Z373 1),Z2022,(R (R Z3101 u122 122) u123 123),Z4156⟩,⟨Z778,(R u45 (R u43 Z2383 43) 45),Z3320,Z778⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2658,Z3690,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩,⟨(R u106 Z1733 106),Z2805,Z3882,(R u106 Z1733 106)⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R u106 Z2161 106),Z3180,(R u43 (R u27 Z493 27) 43)⟩,⟨Z1004,Z2456,Z3384,Z1004⟩,⟨(R u20 Z1390 20),Z2685,Z3762,(R u20 Z1390 20)⟩,⟨Z1824,Z2832,Z4049,Z1824⟩⟩,⟨⟨(R u6 Z647 6),Z2241,(R (R Z3258 u123 123) u125 125),(R u6 Z647 6)⟩,⟨(R u70 Z1099 70),(R Z2511 u17 17),Z3524,(R u70 Z1099 70)⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R Z2752 u113 113) u125 125),Z3817,(R (R (R Z1477 u89 89) u94 94) u125 125)⟩,⟨(R u6 Z1920 6),Z2862,(R (R Z4090 u32 32) u96 96),(R u6 Z1920 6)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1991 71),(R u57 Z2951 57),Z4144⟩,⟨(R u71 Z721 71),(R u45 Z2337 45),Z3296,(R u71 Z721 71)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),(R (R Z2644 u113 113) u123 123),Z3620,(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1576,Z2785,Z3862,Z1576⟩⟩,⟨⟨Z424,(R Z2033 u8 8),(R u57 (R u45 Z3111 45) 57),Z4161⟩,⟨(R (R (R (R u81 Z840 81) u82 82) u89 89) u113 113),Z2392,Z3333,(R (R (R (R u81 Z840 81) u82 82) u89 89) u113 113)⟩,⟨(R u27 Z1339 27),(R u20 Z2663 20),Z3721,(R u27 Z1339 27)⟩,⟨(R u43 Z1748 43),Z2809,Z3886,(R u43 Z1748 43)⟩⟩,⟨⟨Z570,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R (R Z3205 u122 122) u125 125),Z570⟩,⟨Z1039,Z2482,Z3412,Z1039⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R Z2699 u84 84),Z3775,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩,⟨Z1849,Z2839,Z4056,Z1849⟩⟩,⟨⟨(R u6 Z653 6),(R u106 Z2262 106),(R (R Z3263 u123 123) u125 125),(R u6 Z653 6)⟩,⟨(R u7 Z1124 7),Z2564,Z3566,(R u7 Z1124 7)⟩,⟨Z1487,Z2757,Z3826,Z1487⟩,⟨(R u70 Z1935 70),Z2887,(R (R Z4097 u32 32) u96 96),(R u70 Z1935 70)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u71 Z1999 71),(R Z3074 u59 59),Z4148⟩,⟨(R u71 Z729 71),(R u106 Z2366 106),Z3304,(R u71 Z729 71)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2649,Z3645,(R u57 (R u27 Z1229 27) 57)⟩,⟨(R u1 Z1650 1),Z2790,Z3873,(R u1 Z1650 1)⟩⟩,⟨⟨(R u106 Z463 106),Z2054,(R u57 Z3118 57),Z4165⟩,⟨(R u27 (R u20 Z903 20) 27),(R u45 Z2398 45),Z3351,(R u27 (R u20 Z903 20) 27)⟩,⟨(R (R u27 Z1347 27) u59 59),(R u20 Z2667 20),Z3735,(R (R u27 Z1347 27) u59 59)⟩,⟨(R u43 Z1763 43),Z2814,Z4024,(R u43 Z1763 43)⟩⟩,⟨⟨(R u45 Z590 45),Z2223,(R (R (R Z3209 u94 94) u122 122) u125 125),(R u45 Z590 45)⟩,⟨(R u6 Z1063 6),Z2486,Z3443,(R u6 Z1063 6)⟩,⟨Z1434,Z2712,Z3783,Z1434⟩,⟨(R u45 Z1860 45),Z2846,Z4061,(R u45 Z1860 45)⟩⟩,⟨⟨(R u70 Z674 70),Z2266,Z3267,(R u70 Z674 70)⟩,⟨(R u7 Z1130 7),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3574,(R u7 Z1130 7)⟩,⟨Z1500,Z2764,Z3830,Z1500⟩,⟨(R u70 Z1950 70),Z2906,(R (R Z4101 u32 32) u96 96),(R u70 Z1950 70)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u71 Z2004 71),Z3095,Z4152⟩,⟨Z746,Z2371,(R Z3315 u96 96),Z746⟩,⟨Z1291,(R u20 Z2654 20),Z3661,Z1291⟩,⟨Z1693,Z2794,Z3877,Z1693⟩⟩,⟨⟨(R u27 Z480 27),(R u106 (R u105 Z2145 105) 106),Z3158,(R u27 Z480 27)⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z2418,Z3376,(R (R (R Z949 u67 67) u84 84) u91 91)⟩,⟨(R u27 Z1379 27),Z2678,Z3758,(R u27 Z1379 27)⟩,⟨Z1799,Z2821,Z4028,Z1799⟩⟩,⟨⟨Z633,(R u43 Z2231 43),(R Z3232 u59 59),Z633⟩,⟨(R u6 Z1076 6),(R u57 Z2496 57),Z3510,(R u6 Z1076 6)⟩,⟨Z1454,(R (R Z2747 u113 113) u125 125),Z3789,Z1454⟩,⟨(R (R (R Z1900 u69 69) u97 97) u109 109),Z2855,Z4085,(R (R (R Z1900 u69 69) u97 97) u109 109)⟩⟩,⟨⟨(R u7 Z694 7),(R u45 (R Z2297 u41 41) 45),Z3275,(R u7 Z694 7)⟩,⟨(R u71 Z1150 71),Z2606,Z3579,(R u71 Z1150 71)⟩,⟨(R u27 Z1545 27),Z2770,Z3839,(R u27 Z1545 27)⟩,⟨(R u7 Z1968 7),(R u57 Z2916 57),Z4108,(R u7 Z1968 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u7 Z1978 7),(R u57 Z2947 57),Z4141⟩,⟨(R u7 Z704 7),(R u45 Z2331 45),Z3292,(R u7 Z704 7)⟩,⟨(R u20 Z1170 20),(R (R Z2641 u113 113) u123 123),Z3602,(R u20 Z1170 20)⟩,⟨(R u27 Z1552 27),Z2782,Z3859,(R u27 Z1552 27)⟩⟩,⟨⟨(R u1 Z379 1),Z2023,(R (R Z3102 u122 122) u123 123),Z4158⟩,⟨(R (R Z786 u72 72) u96 96),(R u45 Z2385 45),Z3321,(R (R Z786 u72 72) u96 96)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),(R u20 Z2660 20),Z3716,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩,⟨(R u106 Z1736 106),Z2806,Z3883,(R u106 Z1736 106)⟩⟩,⟨⟨(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107),(R (R u106 Z2169 106) u122 122),Z3181,(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107)⟩,⟨Z1013,Z2458,Z3385,Z1013⟩,⟨Z1391,Z2687,Z3763,Z1391⟩,⟨Z1825,Z2833,(R (R Z4050 u32 32) u96 96),Z1825⟩⟩,⟨⟨(R u6 Z648 6),Z2243,(R (R Z3259 u123 123) u125 125),(R u6 Z648 6)⟩,⟨(R u7 Z1118 7),Z2541,Z3545,(R u7 Z1118 7)⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),Z2753,Z3823,(R (R (R Z1479 u89 89) u94 94) u125 125)⟩,⟨(R u6 Z1921 6),Z2880,(R (R Z4094 u32 32) u96 96),(R u6 Z1921 6)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u71 Z1993 71),(R u57 Z2953 57),Z4145⟩,⟨(R u71 Z723 71),(R u45 Z2339 45),Z3298,(R u71 Z723 71)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R Z2646 u113 113) u123 123),Z3632,(R u57 (R u27 Z1220 27) 57)⟩,⟨(R (R Z1581 u91 91) u96 96),Z2786,Z3863,(R (R Z1581 u91 91) u96 96)⟩⟩,⟨⟨Z433,Z2042,(R u57 Z3112 57),Z4162⟩,⟨(R u20 Z856 20),(R u45 (R u43 Z2394 43) 45),Z3335,(R u20 Z856 20)⟩,⟨(R (R u27 Z1344 27) u59 59),Z2664,Z3722,(R (R u27 Z1344 27) u59 59)⟩,⟨(R u43 Z1751 43),Z2810,Z4018,(R u43 Z1751 43)⟩⟩,⟨⟨Z575,(R (R u43 (R Z2194 u41 41) 43) u59 59),(R (R (R Z3206 u94 94) u122 122) u125 125),Z575⟩,⟨Z1045,Z2483,Z3415,Z1045⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),Z2700,Z3776,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩,⟨Z1850,Z2840,Z4057,Z1850⟩⟩,⟨⟨(R u70 Z661 70),(R u106 Z2263 106),Z3264,(R u70 Z661 70)⟩,⟨(R u7 Z1126 7),Z2565,Z3568,(R u7 Z1126 7)⟩,⟨Z1488,Z2758,Z3827,Z1488⟩,⟨(R u70 Z1941 70),Z2888,(R (R Z4098 u32 32) u96 96),(R u70 Z1941 70)⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u71 Z2000 71),(R Z3075 u59 59),Z4149⟩,⟨(R u71 Z730 71),(R u106 Z2367 106),Z3307,(R u71 Z730 71)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u20 Z2651 20),Z3651,(R u57 (R u27 Z1232 27) 57)⟩,⟨(R u1 Z1653 1),Z2791,Z3874,(R u1 Z1653 1)⟩⟩,⟨⟨(R u106 Z466 106),(R Z2059 u72 72),(R u57 (R u45 Z3122 45) 57),Z4166⟩,⟨(R u20 Z905 20),(R u43 Z2399 43),Z3372,(R u20 Z905 20)⟩,⟨Z1375,Z2674,Z3737,Z1375⟩,⟨(R Z1769 u3 3),Z2815,Z4025,(R Z1769 u3 3)⟩⟩,⟨⟨(R u45 Z599 45),(R u43 Z2228 43),(R (R Z3210 u94 94) u122 122),(R u45 Z599 45)⟩,⟨(R u6 Z1067 6),Z2487,Z3469,(R u6 Z1067 6)⟩,⟨Z1450,Z2721,Z3784,Z1450⟩,⟨(R u45 Z1863 45),Z2847,Z4062,(R u45 Z1863 45)⟩⟩,⟨⟨(R Z682 u94 94),Z2268,Z3269,(R Z682 u94 94)⟩,⟨(R u71 Z1139 71),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3575,(R u71 Z1139 71)⟩,⟨(R Z1502 u32 32),Z2765,Z3833,(R Z1502 u32 32)⟩,⟨Z1958,Z2909,Z4105,Z1958⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2011,Z3096,Z4153⟩,⟨(R (R Z760 u8 8) u32 32),(R u106 Z2372 106),Z3317,(R (R Z760 u8 8) u32 32)⟩,⟨Z1292,Z2655,Z3665,Z1292⟩,⟨Z1696,Z2796,Z3878,Z1696⟩⟩,⟨⟨(R u43 Z481 43),(R u106 (R u105 Z2147 105) 106),Z3173,(R u43 Z481 43)⟩,⟨(R u20 Z952 20),(R (R Z2430 u107 107) u109 109),Z3378,(R u20 Z952 20)⟩,⟨(R u27 (R u20 Z1383 20) 27),Z2679,Z3759,(R u27 (R u20 Z1383 20) 27)⟩,⟨Z1800,Z2823,Z4029,Z1800⟩⟩,⟨⟨(R u6 Z635 6),(R u43 Z2232 43),(R Z3233 u59 59),(R u6 Z635 6)⟩,⟨(R u6 Z1077 6),(R u57 Z2499 57),Z3512,(R u6 Z1077 6)⟩,⟨Z1468,(R (R Z2748 u113 113) u125 125),Z3791,Z1468⟩,⟨(R u6 Z1912 6),Z2856,Z4086,(R u6 Z1912 6)⟩⟩,⟨⟨(R u7 Z695 7),(R u45 (R Z2299 u41 41) 45),Z3276,(R u7 Z695 7)⟩,⟨(R u71 Z1152 71),(R Z2615 u59 59),Z3589,(R u71 Z1152 71)⟩,⟨(R u27 Z1546 27),Z2771,Z3840,(R u27 Z1546 27)⟩,⟨(R u7 Z1971 7),(R u57 Z2918 57),Z4109,(R u7 Z1971 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2398605 ok2398605)
