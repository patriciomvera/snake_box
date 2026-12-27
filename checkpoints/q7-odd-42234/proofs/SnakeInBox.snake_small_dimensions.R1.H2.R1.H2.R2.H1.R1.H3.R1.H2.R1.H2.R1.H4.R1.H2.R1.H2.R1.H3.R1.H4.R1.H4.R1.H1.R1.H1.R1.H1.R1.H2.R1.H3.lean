import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2474016 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 843863) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 12483354682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 270353) (lf 1157563659344281792) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 100065759117336) (lf 15906349229) (lf 15906349229)) (lf 110514274869385) (lf 9445746397716005191888)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558569) (lf 119859250413626) (lf 35737953558569) (lf 35737953558569)) (lf 7449862223) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (lf 53332287348809) (lf 69826572574823))) (node (node (node (lf 565253) (lf 1153058409375531192) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 15436144742) (lf 101716168319113) (lf 101716168319113)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 100066832859176) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 15638241477)) (node (node (lf 120407194837147) (lf 3490115) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719541) (lf 128655746220096) (lf 106115288719541) (lf 106115288719541)) (lf 53331750395977) (lf 130307900137643)) (node (node (lf 106113677893785) (lf 3375485) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971869) (lf 15704506474) (lf 139100905971869) (lf 139100905971869)) (lf 136903762043093) (lf 1080995317913600174))) (node (node (node (lf 7379382255801213173892) (lf 69826438225983) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 12080783412) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7822338331541218279556) (lf 69825364451407)) (node (node (lf 117108525703317) (lf 3162391) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 102266661453876) (lf 132504104607919) (lf 132504104607919)) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 4093911069) (lf 3391829) (lf 4093911069) (lf 4093911069)) (node (lf 136901614182553) (lf 117661971955796) (lf 136901614182553) (lf 136901614182553)) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 55528088969251) (lf 12080685108) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 9150562459341049888920) (lf 132507192074417))) (node (node (node (lf 385041) (lf 70926889525345) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 106390194929471084095537232)) (node (node (lf 118209782210711) (lf 3211559) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 109963377180726) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 128108608659657)) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 103366643761306) (lf 136353804124246) (lf 103366643761306) (lf 103366643761306)) (lf 1761367) (lf 139104127639757)) (node (node (lf 8412526040113556504708) (lf 16107217008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96718788228421268288241696) (lf 120960977551514) (lf 2040021)))) (node (node (node (node (lf 1335429) (lf 8658034793) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 13422878792) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 1319057) (lf 3162371) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576584) (lf 3359035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279136281) (lf 128655343566906) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 53330676293663) (lf 3457393) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 131956697071716) (lf 106115557187741) (lf 106115557187741)) (lf 53332287332425) (lf 69826438324303))) (node (node (node (lf 1613957) (lf 1711438235534458972) (lf 1613957) (lf 1613957)) (node (lf 128104984289417) (lf 16107233392) (lf 128104984289417) (lf 128104984289417)) (lf 55531042086981) (lf 8265136760400524181660)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 102815008776339) (lf 3227975) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719529) (lf 12885934144) (lf 106115288719529) (lf 106115288719529)) (lf 101553310987325458780586000) (lf 129758144315562)) (node (node (lf 7084274890716363292816) (lf 3473789) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9298023808193998979228) (lf 138555109113976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 123709622509721) (lf 62129856946257))) (node (node (node (lf 630801) (lf 70927023841393) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 12885426193) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172896167501956) (lf 123710025195679)) (node (node (lf 7822230220957683957892) (lf 3473689) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 117659824472116) (lf 132504104607913) (lf 132504104607913)) (lf 1053962173263995074) (lf 66528037642341)) (node (node (lf 6241624093) (lf 3539285) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 126458065109076) (lf 1531963) (lf 1531963)) (lf 51132995510293) (lf 68727060930605)) (node (node (lf 55528894308389) (lf 13422862408) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 52233044189211) (lf 132507057660081))) (node (node (node (lf 9961593105864873607174) (lf 70926621089857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 106390194929469984315408416)) (node (node (lf 1253401) (lf 3457321) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 132506789404841)) (node (node (lf 2080595991) (lf 3391845) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026781) (lf 125358956118106) (lf 35738222026781) (lf 35738222026781)) (lf 119311441649815) (lf 132507057823917)) (node (node (lf 88859811120685952352403462) (lf 1032197) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421857) (lf 53332555817037) (lf 2072757)))) (node (node (node (node (lf 1597575) (lf 17249018089) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 14362402902) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3227907) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 128106595131529) (lf 57731139018789)) (node (node (lf 50029725442067) (lf 3522875) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339638497305) (lf 12483280954) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 3408249) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 128658296356966) (lf 139100906021045) (lf 139100906021045)) (lf 48933972287513) (lf 132507192090831))) (node (node (node (lf 581639) (lf 1711436585126035516) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 16912539772) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 1826911)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 125355600674856) (lf 62126769446953) (lf 62126769446953)) (lf 120410416455883) (lf 130857454854342)) (node (node (lf 837756402579759250) (lf 3490121) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297257) (lf 123158724870216) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 68727060930667)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 123709622493385) (lf 111225344864161882050265136))) (node (node (node (lf 1286277) (lf 70927023808609) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 14227767313) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 12684861595) (lf 3391835) (lf 12684861595) (lf 12684861595)) (node (lf 1414163272302936090) (lf 138552693194836) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1531274456545656852) (lf 110016824868412175078228012)) (node (node (lf 99517145063587) (lf 14630821978) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 1558297154224209946) (lf 9445818464107210014928))) (node (node (node (lf 1302663) (lf 141304224686305) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 16643981329) (lf 11611234469) (lf 11611234469)) (lf 99135754527527676485877828) (lf 123710025179345)) (node (node (lf 84628054252200188107210760) (lf 3260715) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101167352037526) (lf 131953610063926) (lf 101167352037526) (lf 101167352037526)) (lf 15906611405) (lf 136905372803301)) (node (node (lf 12819112095) (lf 3539301) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860085) (lf 136354072559706) (lf 68723570860085) (lf 68723570860085)) (lf 118761685827734) (lf 9298240007368016167084)) (node (node (lf 100617059377319) (lf 10201653272) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 68725718605909) (lf 1135043460841767092)))) (node (node (node (node (lf 873787397950718084) (lf 16712016057) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824393) (lf 15033491552) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 123709890928845)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 136349643374616) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 1603338648727093284)) (node (node (lf 10404224882845128286226) (lf 3440961) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524816023593) (lf 119859653066816) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 1630362445917274154)) (node (node (lf 123705863954589) (lf 3506553) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 15436071014) (lf 106115557138589) (lf 106115557138589)) (lf 66526963769369) (lf 131407411994831))) (node (node (node (lf 1630343) (lf 8658083951) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 10201735192) (lf 58827831877675) (lf 58827831877675)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 99516071190675) (lf 3391763) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 1946378261) (lf 3539279) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280873) (lf 131954818023496) (lf 136901614280873) (lf 136901614280873)) (lf 132505178579145) (lf 59930565189709)) (node (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 123709622395033) (lf 141303419363565))) (node (node (node (lf 1679517) (lf 70927023611969) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 14630469649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 1843297)) (node (node (lf 118209782161559) (lf 3277089) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387141674136010772) (lf 138550545711156) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 14832378013) (lf 3342685) (lf 14832378013) (lf 14832378013)) (node (lf 105015911211163) (lf 125358687682646) (lf 105015911211163) (lf 105015911211163)) (lf 14564368533) (lf 132507057873101)) (node (node (lf 125905692598437) (lf 15435874309) (lf 125905692598437) (lf 125905692598437)) (lf 70922862567457) (lf 122610245001371) (lf 9445818464106941382832))) (node (node (node (lf 1695903) (lf 141303956250817) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 1032209) (lf 12685025453) (lf 12685025453)) (lf 99135754527527676485861384) (lf 141302345474265)) (node (node (lf 119309428007061) (lf 3375413) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3457387) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977629) (lf 126458870415456) (lf 35738221977629) (lf 35738221977629)) (lf 53332287348821) (lf 62129856929895)) (node (node (lf 127005338427555) (lf 12080701492) (lf 127005338427555) (lf 127005338427555)) (lf 106115288670369) (lf 53332555767837) (lf 991287))))) (node (node (node (node (node (lf 548899) (lf 843831) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 12885426183) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 401425) (lf 1157563659344150720) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013063) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558553) (lf 123157785346106) (lf 35737953558553) (lf 35737953558553)) (lf 100949364644900102929465414) (lf 9150666052579048063176)) (node (node (lf 1318945) (lf 3375473) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 15033417824) (lf 68723570810909) (lf 68723570810909)) (lf 66526963769431) (lf 69826572574799))) (node (node (node (lf 1122437) (lf 2072701) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 15704342535) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 102265856147496) (lf 16040583343) (lf 16040583343)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974313) (lf 131954281152576) (lf 101717107974313) (lf 101717107974313)) (lf 62127843418185) (lf 130857723322570)) (node (node (lf 123705863938201) (lf 3391869) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697964) (lf 136355548954736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 119311441764505) (lf 1080995317645164718))) (node (node (node (lf 7379454313395251101828) (lf 14093889002892771967038) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 12214255633) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 69825364451359)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (lf 981897982156300482) (lf 62129454243913)) (node (node (lf 6241394717) (lf 3424597) (lf 6241394717) (lf 6241394717)) (node (lf 7084382990303170461848) (lf 119860995244116) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 55528894275619) (lf 12214902838) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 9150593986187708924056) (lf 141303419363505))) (node (node (node (lf 647185) (lf 70926889525313) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 106390194929471084095537184)) (node (node (lf 6715326495144419672198) (lf 3309863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 128108608659625)) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (node (lf 104466155389082) (lf 138552827412566) (lf 104466155389082) (lf 104466155389082)) (lf 12617996333166656798742) (lf 139104127639725)) (node (node (lf 8412526040113757855876) (lf 16643981317) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96718788228421268019740704) (lf 122060489179290) (lf 2039989)))) (node (node (node (node (lf 1597573) (lf 8658034777) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 14227767303) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 117657945423896) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 9445746396616225063072)) (node (node (lf 7969822190145161560200) (lf 3391803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953542185) (lf 131953878499386) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 35736342732825) (lf 3482023) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 136354743648356) (lf 139101174472891) (lf 139101174472891)) (lf 66526963769429) (lf 69826438324271))) (node (node (node (lf 73735) (lf 1711438235534458940) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 16643981319) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 117659019165736) (lf 62126769446959) (lf 62126769446959)) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 120407194820755) (lf 3408201) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288719513) (lf 116561655005256) (lf 106115288719513) (lf 106115288719513)) (lf 101553901283135817486237712) (lf 130857655943338)) (node (node (lf 8264866511433774596240) (lf 3506557) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1564735) (lf 16644030584) (lf 1564735) (lf 1564735)) (lf 136903762043081) (lf 62129856913489))) (node (node (node (lf 9887797121271134814212) (lf 70927023841377) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 12886089792) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 123710025162959)) (node (node (lf 7822230220957885309060) (lf 3490073) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7084346957107568115856) (lf 119858847760436) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1679437) (lf 62129454227529)) (node (node (lf 85837127663781805736280084) (lf 3424599) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638710399019) (lf 128657088397396) (lf 34638710399019) (lf 34638710399019)) (lf 1531274456747122756) (lf 68726792429645)) (node (node (lf 55528894341157) (lf 14228168788) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 52232909840411) (lf 141303419314385))) (node (node (node (lf 1302673) (lf 70926620958785) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 123710025212113)) (node (node (lf 18143619768341) (lf 3522857) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (lf 15906513101) (lf 136904835915977)) (node (node (lf 6375858207) (lf 3424613) (lf 6375858207) (lf 6375858207)) (node (lf 68723839311931) (lf 126458467762266) (lf 68723839311931) (lf 68723839311931)) (lf 122609976533143) (lf 139104396091597)) (node (node (lf 96218610196643) (lf 1089662) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 68725987057755) (lf 1876181)))) (node (node (node (node (lf 1335443) (lf 17249018073) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 14630469639) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (lf 128107132035209) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119913) (lf 109964048269376) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 59930564976683)) (node (node (lf 87045020344130017658339344) (lf 3424633) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 139100906021037) (lf 131956831289446) (lf 139100906021037) (lf 139100906021037)) (lf 66526426865689) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 17249050813) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 1032199) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 53332690034775)) (node (node (lf 83418980732527781374738436) (lf 3260687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91880723694654925561987088) (lf 126455112319016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509478091) (lf 130857454854310)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297241) (lf 125357748158536) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 62129722712141)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 69823350956087) (lf 136904298930389) (lf 111225898279995991998988336))) (node (node (node (lf 1417349) (lf 70927023808577) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 14228267092) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 1008928926708908190)) (node (node (lf 118207768879251) (lf 3490077) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387141674337476644) (lf 128654940913716) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 14832345243) (lf 3440987) (lf 14832345243) (lf 14832345243)) (node (lf 1414164371814563866) (lf 14228111444) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12544200349672429617172) (lf 110016824881924623227781164)) (node (node (lf 125905424130211) (lf 15033475168) (lf 125905424130211) (lf 125905424130211)) (lf 864796144030826654) (lf 122610379350219) (lf 9445818464107210014896))) (node (node (node (lf 1433735) (lf 141304224686273) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 16644186232) (lf 12684992683) (lf 12684992683)) (lf 99135754491495030974873608) (lf 141302345490641)) (node (node (lf 84628054252200188107194376) (lf 3309867) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 14966595743) (lf 3359083) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (lf 999917878962077846) (lf 9298226494919463764140)) (node (node (lf 127005338443943) (lf 11274616839) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171361) (lf 51133398294557) (lf 1040505)))) (node (node (node (node (lf 1089541) (lf 16711884985) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 15301640199) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 138548666662936) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 10404368998033204142098) (lf 3473729) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524816023577) (lf 123158187999296) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 1630363545428901930)) (node (node (lf 106113677910169) (lf 3539321) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 131957099724906) (lf 139101174472877) (lf 139101174472877)) (lf 66526426767385) (lf 131407411994799))) (node (node (node (lf 40134926082057) (lf 8523735135) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 11274616849) (lf 58827831894059) (lf 58827831894059)) (lf 117111747322053) (lf 69825498701903)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 138549740404776) (lf 132503030849709) (lf 132503030849709)) (lf 120410416439491) (lf 1908841)) (node (node (lf 4093878299) (lf 3211601) (lf 4093878299) (lf 4093878299)) (node (lf 106115288604825) (lf 136352864600136) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353741) (lf 59930565189677)) (node (node (lf 93469629776035) (lf 10201636888) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 136904298930329) (lf 132507192107217))) (node (node (node (lf 1679533) (lf 70926889590897) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608667668) (lf 12080627764) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (node (lf 104466222637226) (lf 126458199326806) (lf 104466222637226) (lf 104466222637226)) (lf 14832804037) (lf 132507057873069)) (node (node (lf 6641602578041397330052) (lf 15436128358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 70922862469153) (lf 122060556427466) (lf 9445818463007429755056))) (node (node (node (lf 1695919) (lf 141303956119745) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 1187966) (lf 15906250925) (lf 15906250925)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 101715631349897) (lf 3391797) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772813353) (lf 109963645616186) (lf 31339772813353) (lf 31339772813353)) (lf 6376005711) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311925) (lf 128657893703776) (lf 68723839311925) (lf 68723839311925)) (lf 48934106603593) (lf 69826572574827)) (node (node (lf 127005875298467) (lf 12214255623) (lf 127005875298467) (lf 127005875298467)) (lf 7121298999747529801888) (lf 68725987057741) (lf 1040487))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 712759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 12886007872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602263833815416992) (lf 105181121531399715726917660)) (node (node (lf 663569) (lf 1157563658807279808) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576596) (lf 3211577) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023607) (lf 125356808634426) (lf 66524816023607) (lf 66524816023607)) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 35736342749209) (lf 3408241) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 126459138850916) (lf 106115557187765) (lf 106115557187765)) (lf 53332287348761) (lf 69826572574767))) (node (node (node (lf 1220741) (lf 70926889492573) (lf 1220741) (lf 1220741)) (node (lf 101716705222793) (lf 15704580202) (lf 101716705222793) (lf 101716705222793)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 105564391079976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 120407060603027) (lf 3227973) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107974297) (lf 136352327729216) (lf 101717107974297) (lf 101717107974297)) (lf 62128917192781) (lf 130857723322538)) (node (node (lf 123708011454621) (lf 3416479) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697948) (lf 138554572243056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 123709622509769) (lf 1076488969238724782))) (node (node (node (lf 237585) (lf 2105473) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 12215001142) (lf 129204361732267) (lf 129204361732267)) (lf 8412670170696942895236) (lf 123710025195735)) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 109963242962996) (lf 132503030833321) (lf 132503030833321)) (lf 1053955576194228418) (lf 62129454243881)) (node (node (lf 4093878293) (lf 3473749) (lf 4093878293) (lf 4093878293)) (node (lf 9150418326558640242840) (lf 123159530176596) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855446076609906933904) (lf 62129722662957)) (node (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 1794139) (lf 132507057856689))) (node (node (node (lf 385055) (lf 70926889394241) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 15435874321) (lf 4094042157) (lf 4094042157)) (lf 7896134315035445444742) (lf 106390194929471084095471648)) (node (node (lf 7895918115861830975622) (lf 3408169) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 117659958689846) (lf 105015777091751) (lf 105015777091751)) (lf 15906480331) (lf 136905372803303)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 1548349) (lf 14362329174) (lf 1548349) (lf 1548349)) (lf 122610110881991) (lf 139104396091621)) (node (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 96718788228420168508112928) (lf 1810525) (lf 2072805)))) (node (node (node (node (lf 1204359) (lf 8658034745) (lf 1204359) (lf 1204359)) (node (lf 89464347790445215167578120) (lf 14228185172) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 1712273) (lf 3195139) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (lf 128107132035269) (lf 1876069)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 136351925076026) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 1925227)) (node (node (lf 53328528777241) (lf 3252619) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 138553766936676) (lf 103916399665325) (lf 103916399665325)) (lf 53332287332377) (lf 110620845065368920025317422))) (node (node (node (lf 188423) (lf 1711438235534327868) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 16644104312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681115943859833552900) (lf 9298154428528259072156)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 119858042454056) (lf 35737416605737) (lf 35737416605737)) (lf 12175328519691929477186) (lf 128108608413863)) (node (node (lf 120409073901723) (lf 3424585) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 117661166649416) (lf 136902151184567) (lf 136902151184567)) (lf 101553901350691461298487312) (lf 1941613)) (node (node (lf 8265006124671624773776) (lf 3539325) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244535) (lf 16912466044) (lf 35738356244535) (lf 35738356244535)) (lf 119311441666201) (lf 111225898279995991999184976))) (node (node (node (lf 1286289) (lf 70927023841345) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 13422362641) (lf 102816082649251) (lf 102816082649251)) (lf 98531217821732469624815622) (lf 123710025162911)) (node (node (lf 1237015) (lf 3522841) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 123157382692916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448843) (lf 62129454227497)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 1414164371881812010) (lf 131955623329876) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1531274456747122708) (lf 68726792429613)) (node (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144299327662) (lf 1558297154291458122) (lf 141303419314353))) (node (node (node (lf 1433745) (lf 70926084087873) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 141302345490653)) (node (node (lf 84628054252200188107210772) (lf 3162411) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104465954168998) (lf 126456051843126) (lf 104465954168998) (lf 104465954168998)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 10805829787) (lf 3457381) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504365) (lf 128657491050586) (lf 33539064504365) (lf 33539064504365)) (lf 122060287959238) (lf 139104396091565)) (node (node (lf 100616656707747) (lf 1105937) (lf 100616656707747) (lf 100616656707747)) (lf 106115691323553) (lf 53332555816989) (lf 1876149)))) (node (node (node (node (lf 1597587) (lf 17249018041) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 14630838362) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 1603340847951945796)) (node (node (lf 50031738740763) (lf 3375425) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279119897) (lf 116561118134336) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 1630363545496281162)) (node (node (lf 87046200935750735069642768) (lf 3449251) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100906021021) (lf 136354877866086) (lf 139100906021021) (lf 139100906021021)) (lf 66526963769417) (lf 132507192058063))) (node (node (node (lf 1237127) (lf 16980353213) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 1106046) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 83418980840616371454885892) (lf 3293455) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91882494582086001678942224) (lf 128654135607336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410282221763) (lf 127558852591782)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288703129) (lf 126457259802696) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353743) (lf 62129722712109)) (node (node (lf 11208532131) (lf 3441023) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 123709622493337) (lf 111225898279995991730552880))) (node (node (node (lf 1679493) (lf 70927023743073) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 1008928926440472734)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387141674337476628) (lf 131953475846196) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 10805813397) (lf 3490139) (lf 10805813397) (lf 10805813397)) (node (lf 105016045559963) (lf 119861129461846) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237829) (lf 132507057873125)) (node (node (lf 125905692565667) (lf 15301640197) (lf 125905692565667) (lf 125905692565667)) (lf 860289795624386718) (lf 122610379350171) (lf 8892402629997261095088))) (node (node (node (lf 1695879) (lf 141304224555201) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 16912449553) (lf 15906218155) (lf 15906218155)) (lf 99135754527523827993837576) (lf 123710025113761)) (node (node (lf 119307817394327) (lf 3211569) (lf 119307817394327) (lf 119307817394327)) (node (lf 104465886920854) (lf 138550679928886) (lf 104465886920854) (lf 104465886920854)) (lf 1695823) (lf 132506789388457)) (node (node (lf 10671579287) (lf 3391851) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860061) (lf 14630764634) (lf 68723570860061) (lf 68723570860061)) (lf 122060220711062) (lf 9298240007367613317292)) (node (node (lf 127005875314855) (lf 11275395112) (lf 127005875314855) (lf 127005875314855)) (lf 106115557105825) (lf 53332555767885) (lf 991335)))) (node (node (node (node (lf 172037) (lf 141303956185273) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 15301927012) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 10201579544) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 13134568226422339960868)) (node (node (lf 87421711769747) (lf 3522881) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279021593) (lf 125357211287616) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 123705863954585) (lf 3187075) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472861) (lf 136355146301546) (lf 139101174472861) (lf 139101174472861)) (lf 123709622509781) (lf 1080995317913796814))) (node (node (node (lf 110512261243017) (lf 8523735103) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 11275477032) (lf 58827831861283) (lf 58827831861283)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 117110136283283) (lf 3227925) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 11275321384) (lf 106114751783081) (lf 106114751783081)) (lf 129206509461699) (lf 62129454243941)) (node (node (lf 6241361947) (lf 3342673) (lf 6241361947) (lf 6241361947)) (node (lf 136902151184553) (lf 138551887888456) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353737) (lf 68726792478797)) (node (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 136903761928345) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 70926889590881) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 15033171985) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622757) (lf 102266795671606) (lf 12416622757) (lf 12416622757)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 14832345237) (lf 3375457) (lf 14832345237) (lf 14832345237)) (node (lf 104466222637210) (lf 128657222615126) (lf 104466222637210) (lf 104466222637210)) (lf 14295802005) (lf 130307900350669)) (node (node (lf 8412490009117514285188) (lf 15704342533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96716463925156082222497824) (lf 999920078253801626) (lf 2072825))) (node (node (node (lf 927837191354318982) (lf 141303419248833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 119310502125765) (lf 141302345474209)) (node (node (lf 119307817394313) (lf 3424565) (lf 119307817394313) (lf 119307817394313)) (node (lf 31339772813337) (lf 116560715481146) (lf 31339772813337) (lf 31339772813337)) (lf 7449731147) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311917) (lf 131956428636256) (lf 68723839311917) (lf 68723839311917)) (lf 66526426882133) (lf 62129856929871)) (node (node (lf 127005875364007) (lf 12214919222) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545776) (lf 68725987057693) (lf 1040471))))) (node (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 123709890978005)) (node (node (lf 1187977) (lf 1157561459784024256) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 128107668906183) (lf 9445746397716005126304)) (node (node (lf 7969822186296669536392) (lf 3277113) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136297) (lf 126456320278586) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 53328528793625) (lf 3441009) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 128658162139236) (lf 106115557187757) (lf 106115557187757)) (lf 66526426882073) (lf 69826438324327))) (node (node (node (lf 1351813) (lf 70926889492541) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 16107044871) (lf 128105521225897) (lf 128105521225897)) (lf 55531042054213) (lf 9298167940976811344076)) (node (node (lf 46731190509587) (lf 3244301) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 58829979607107) (lf 1892455)) (node (node (lf 120409073885339) (lf 3211591) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 138551351017536) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 123708011454617) (lf 3441021) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 16107159664) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136904298930391) (lf 1974385))) (node (node (node (lf 368657) (lf 70927023841401) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172895966150788) (lf 123710025195727)) (node (node (lf 7822230218758660702340) (lf 3424537) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 116560312827956) (lf 132504104607917) (lf 132504104607917)) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 6241361941) (lf 3490133) (lf 6241361941) (lf 6241361941)) (node (lf 9150449853405299277976) (lf 125358553464916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1744981) (lf 68727060930637)) (node (node (lf 55528357437477) (lf 12885991488) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 52233044189259) (lf 141303419347153))) (node (node (node (lf 647199) (lf 70926621089889) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 15436226662) (lf 7315267629) (lf 7315267629)) (lf 8486430125394151096454) (lf 106390194929471083827036192)) (node (node (lf 7896026205551422750854) (lf 3424553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 119858981978166) (lf 105015777091735) (lf 105015777091735)) (lf 14027432133) (lf 132506789404873)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (node (lf 35738222026805) (lf 123159932829786) (lf 35738222026805) (lf 35738222026805)) (lf 122610110881943) (lf 132507057823949)) (node (node (lf 56628540153895) (lf 16912523388) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421873) (lf 53332555817045) (lf 2072789)))) (node (node (node (node (lf 1335431) (lf 13872528070709319761976) (lf 1335431) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 14362001415) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1450199766641705027) (lf 121510733455565)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 59930430971973)) (node (node (lf 32437539397651) (lf 3506491) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524816023605) (lf 138550948364346) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 61030211084363)) (node (node (lf 53330676293661) (lf 3375481) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 15301853284) (lf 103916399665309) (lf 103916399665309)) (lf 66526426865737) (lf 132507192090855))) (node (node (node (lf 319495) (lf 14020102025498287898684) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 16912449543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 123156577386536) (lf 62126769446957) (lf 62126769446957)) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 120409073868947) (lf 3457353) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107875993) (lf 119860189937736) (lf 101717107875993) (lf 101717107875993)) (lf 114912858317001) (lf 62129722712165)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 136903762043033) (lf 111225898279995991999184944))) (node (node (node (lf 1679505) (lf 70927023808625) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 13422960712) (lf 129204361715875) (lf 129204361715875)) (lf 98531217821735768159698950) (lf 122610245099727)) (node (node (lf 84023517546408279781031942) (lf 3162395) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 125356405981236) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755211) (lf 66527500738633)) (node (node (lf 10537361557) (lf 3359067) (lf 10537361557) (lf 10537361557)) (node (lf 1414164371881811994) (lf 136353669906516) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1531272257522401300) (lf 110016382146554406048989228)) (node (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299327646) (lf 1558297154291458074) (lf 132506789224625))) (node (node (node (lf 1695889) (lf 141304224751841) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 16107315312) (lf 11879686315) (lf 11879686315)) (lf 57729796874249) (lf 123710025212065)) (node (node (lf 84628054252196339615170568) (lf 3195179) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 104465954168982) (lf 128655075131446) (lf 104465954168982) (lf 104465954168982)) (lf 15906480325) (lf 128108608430249)) (node (node (lf 10805829783) (lf 3506533) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504349) (lf 131956025983066) (lf 33539064504349) (lf 33539064504349)) (lf 122060287959190) (lf 9298240007368016167116)) (node (node (lf 127004935774371) (lf 10200743943) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 51133398294605) (lf 1745077)))) (node (node (node (node (lf 1597603) (lf 16712016089) (lf 1597603) (lf 1597603)) (node (lf 101716705222823) (lf 15033171975) (lf 101716705222823) (lf 101716705222823)) (lf 111063963566275) (lf 139103053766813)) (node (node (lf 1234000593027235859) (lf 3416479) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 1603340847951945764)) (node (node (lf 50031738707987) (lf 3408193) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953443865) (lf 117660629778496) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 1630363545496281130)) (node (node (lf 87046201075363972919820304) (lf 3473785) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557138605) (lf 138553901154406) (lf 106115557138605) (lf 106115557138605)) (lf 53332287234073) (lf 132507192058031))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 69825498701911)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645491191824) (lf 131952670539816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 128656283091016) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937) (lf 68726792478821)) (node (node (lf 11476967587) (lf 1105925) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 136904298930377) (lf 111225898279994892218925104))) (node (node (node (lf 1417373) (lf 70927023743041) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 14362484822) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 1004422578034032798)) (node (node (lf 118208171548823) (lf 3211553) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387139475112755220) (lf 136351522422836) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 12684894365) (lf 3277149) (lf 12684894365) (lf 12684894365)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (lf 14564368581) (lf 139104396091627)) (node (node (lf 125906229436579) (lf 15301910628) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 121510733373595) (lf 9445818464107209818288))) (node (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 16912621692) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485877768) (lf 123709890961617)) (node (node (lf 119309428007063) (lf 3309873) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515577) (lf 12214845494) (lf 1515577) (lf 1515577)) (lf 5436465227) (lf 136904835899593)) (node (node (lf 12819095707) (lf 3441003) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977645) (lf 125359358771296) (lf 35738221977645) (lf 35738221977645)) (lf 1777753) (lf 1957999)) (node (node (lf 100617059360931) (lf 12080021511) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728433) (lf 68725987057749) (lf 991319)))) (node (node (node (node (lf 303109) (lf 136904835801273) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 15435874311) (lf 101716705222821) (lf 101716705222821)) (lf 55530505150531) (lf 139103322218701)) (node (node (lf 84672462880915) (lf 3547567) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 98967321215016) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 15906709733)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 94300641436780481776779288) (lf 126456722931776) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 62128917192783) (lf 131407546245291)) (node (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971885) (lf 138554169589866) (lf 139100905971885) (lf 139100905971885)) (lf 119311441764553) (lf 1080995317913796782))) (node (node (node (lf 6198790635083801870468) (lf 8523604031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 12080021521) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377247941) (lf 69825364451415)) (node (node (lf 99516339658901) (lf 3277077) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 100067638165556) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 57731273498697)) (node (node (lf 2214830101) (lf 3375445) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184537) (lf 13422805064) (lf 136902151184537) (lf 136902151184537)) (lf 8265082710607389065360) (lf 68726792478765)) (node (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 8265118743802991411352) (lf 132507192074449))) (node (node (node (lf 253969) (lf 70926889590849) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 15033573472) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 53332555735073)) (node (node (lf 118209782145171) (lf 3162407) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058213) (lf 105565330604086) (lf 12685058213) (lf 12685058213)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 14832607389) (lf 3408225) (lf 14832607389) (lf 14832607389)) (node (lf 855787295844155546) (lf 131955757547606) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573102740) (lf 130307900350637)) (node (node (lf 8412526037914533249156) (lf 15704563818) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96718788228421268288241712) (lf 122060556427418) (lf 2040037))) (node (node (node (lf 139273) (lf 1157563659344281824) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 123709622460577)) (node (node (lf 119309428072601) (lf 3473717) (lf 119309428072601) (lf 119309428072601)) (node (lf 66524279136309) (lf 117660227125306) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311901) (lf 136354475212896) (lf 68723839311901) (lf 68723839311901)) (lf 48934106603545) (lf 62129856929839)) (node (node (lf 6715398561535624495238) (lf 12482723847) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595545760) (lf 68725718556749) (lf 1040439))))))
set_option maxRecDepth 524288 in
private def p2474016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdec057830d1132352a026ccbd14e6013402787e10c5d355e3608d1e925b26544964d558b3e2f3a48ec015013a24726a9c01508c2038c2ba4d498e82330a665c4270aa5308619d83fa934726944d146299a1e0234044804d009e308466586290c5a352465f4d51996a1c5a535c08d01161cb439b87d50f1e29aa6a7c1ef0d6535362cd880e9347268c4144d4b86f620b24c4c98b1311352643786889a8f149c238494b9296152a681c8710d1130866878d030cb219e46718c95197d251e4a38c2105a9340e026804f0c52340c53d4993832221ac3318993101d258e4b289629a8b1cc44144d43802a04bc48e4d418e5e1a5a69fcbf50e2d34f619684029a770d944164d3986e220b269bc1b904ad34d641681c91a6726b448182d2935f26bc4d889829a631e8c3914d0f94f6343c697c7f30fc229ca696c8eb042534ae61b895e9a53022404380d91a4f0ccc0844d2590ce149c2ca86609a4703646414d2183921a5a68fc1c90d31347636f87a29a370234043845b0dd616ac24e4d198b1a06443314d17815e0b5a68ac5890a4e1982687cd0f197a1f745394d1383920b4c60d8c049a23036419581089a1f3394027804d0c5e191431640f781f203dc04f4c5992be198a4c9cc59132534363ee87df14ee298c1bd81c905b5342e15887ae9a13109c2a54d0786620bc2682c1870ccd340e6718a570b4233e2680c1fb0d7133fe0fd86b499fb1ff452b4cfb898a176a67cc7f314e5247626285e2913f227c48e4cf78ff629ea5decbbd12d533d629387ac99e721b429387b699e3022c0438331046933be212869499db17e42a64ceb8e6e20aa674c73908521a52673c4270a9d339652b8ce38ffa29ea670c84b14f5337e52287ff14f5337639786c90d29336e0c580ab01d9336600288e1111b267c4464cd7831e22c6458806899ab09a413183e499a702bc2a74cd186ce0f82667c30f06ce0b4a666c1f505e9228e451804a99971f8465f4cc9905a22664d3889911fa0b52663c7df197d3316057854c9987109c34a4cc18d9602bc445cc270d2922264458888997f29cc65ec7f314f532ee05782d49973109c34a8cb7984a152a65ac239047a173c2e68113022e129c2518bd6996707246568cb198361a5a657c8570762210a656c0af03920c4416b4933933a24ca1d2c41309c2111a1d1c3a500ae0e8a655c365080931a629d8c6899530ca4653c1f5046530ae1ce8c2a994b1e5c651c1f90d65328619482ec98eb118c63a4c9f89da110264ec461193a1ac42ba87970f2a038403e4c9d802e118435886b50f2e07fa64dcb770b4e2d6264cc4ed088d323e6478c99154e1b345994c998db21b2c5584c978f2e1f6264ac089011a295c52f85a70d11324e59f86d3171d323e6478b8899230c4401d80f2991f2ce43698ab6991b323459a86d31565323635f86c1154d322e2b784830ae92f8e30b8be29913144428287d8990f16e43444c8588b21ac2641c5a30ae13206325868098ff1ba43ed4c7d85920ff263dc7db052e1f4263cc1ed05e124be4c5892e98ef192c22b857298eb1e543584c7383ca1ae24b6c1fb05e1252e60e8990913725b444d88ff05ad22de4ca894a912b01a444a88b698e30dc41a74941928226944af4c6f825e0d8a3b3c76700b931b64cd820f11d7227c47548e7932a239a635cc67105931a63b387da98a31dac6284c67977a23f2632cbbd1285318e1df82ee98c307d43594c5f8d3225a44724c5d88b61ac262dc29f00f9316644c896098af245c47dc9a511f53156322856e98a724ac4b4c9a512d131463b6805c989f2664465c9651195313644c8992919f26744674c4b87160d72624c7410d7a1a5a623c2c90805311629a87d698870c9c1774c4186d620b261fc8ff041e23a644d88e8987b193c25f85e298770ca41794c3988c215d261bc9a5134530d619082ee986719442ba4c318b3a15ba617c4c10bc5240e44f8902985b0cf4164823298570e6c02e4c29934a23ec16b489d913a251a613c54f184b25b44c5894498470b5c4a38c2192ca240260fc92b183b26944a04c1b97ce23fa60cc9b1135d305e2f5882c921314d434348a19142242260ac01f003a0b5a609c45b181930464cc8475126322744984c0f88b61ad2494c98d125130362cf857098170c9c1784c0988b61bac35a48f191a226044784c0786e20b4a602c4270d31300e143823e97e714545f94c0184a61caa5ffc72f0e2d2ff60f786ed0d692fee3c7872a97f31cdc38a4bf78e6e2fc438a8bf5934225ce4d8897297e70a8c03e4bf186f621344154bef89ca17825f6c24306bd2f165e2800497d704bc2ef4be987860d725f3c89b12d92f962bb856d175d225e44b89410a991d8e00281cb0ec52f8e30a805c97c30e543b04bdf8e4a1cac14084e500b92f7614f81ba97b706f40dd48b191622296025888f911e2292444c88900092f66260872897af00143b1c04b1112267445147618ec61d8402e4bd5870a0d725e9c74117a30dec4154bcf88b615b25e6c42716612f2e424884f17021f745bf4bc988a22f1e25d8416978b01a4446899f11612f0e458806897830434050809e977f20a45dec899134d2eee2098722977303642b84bb783ea1ad25dac30f15bd2ece56f8bb186322a8217fc2ff060a2b0a5d7cbaf17622d042c18b449763162c2be8b56975f2d3c5b0857916fd) (ReplayFast.packedGroup 6 0x28b65bf8a990b2e2cea514c431092d021e36686d71715010e0438042944b1cc43a08b869443037c1774a1d811609ec50cc26f0e49160e4ce85831371285669c8a1190521d0456744878d661ae4243870a941b0dc43a089f918ce20aa504c0590261281601c80370d71280639189ed0ee9277e0db89de93fb29fc1998abe93f3072460349f58616072416949f18982105a4f6c72304ea1caa4f3c191062e0f924efc27103b527463608d64938b218c5e9401993c200624dcc9cd13d926de4e589b69363271c4d849a5938626924cfc9e7133d26764e9899c931b27944c6498193d626024b2c9df12c9256e4e4895a92ab27044aa4951937625424a7c9db129d25364eb894c927326f449c4935938a24d2490c9d11241247e1df8c4a922726e448f4033804600ca00dc01b122501f60138d6a8087008c021403f804600fa020c02300810046008807c801f003c03e400d801a01f200cca29003127b65088018936f283400c49b1940a00624d2c9fd0031267e5188018933b286400c498d945a00624c0ca3500312596512801892b7282400c495593f200624a8c9f10031253e5108018929b287400c493993ea006249aca010031248650a8018923f27b400c407380e60062038c071003100e601c8018806f00dc00c403380660062489c9b7003101d603a8018806b00d400c404b9226012a002c913000901a64ad80689153260445448939302224a448c98d1121236e4c688da917b263445e4911933e24d2477c99f11dd22ee4cf88ba91db267447648df933a237a460c99d1181025e4d28096921726944a848d3934a242a466c9b1129d22e648f8910916b247c466440f92ca103a0a5c965029522ce4b28954915b25944a645039272140a207c921081d052e469814a812f22e404b4069916a01a2454c8b300d1012e456804a914f229c02548939152012a002c8930009224644880049a271b4c6894c958e82325265cc6bf197132760088c9c9a9300e46bc46c38d8635226a9c0111aa535ce4308d7299b70c3466d4625807218926b7c32b1add369e3608d20856f020c15b42b581060ad20c9c0810325065e0408196832b02040ca40b3803a02ca05ac01d0169073600f81cc819f00b406741e9805e07a2227c031089d1136018844c885700842154529810a14a2296c0850a5914ae042852a9ad709c46d34d29811a35aa64fc5af1a5132660148c9e8a8b00a464c4543811a1512234c03908d1119601c846488cf00e4233444580521112021c033008514fe046853e8a8302342a142cd811a1502061c0250185031e01280c6818b009406240c9804a0322045c08b05990b2e04582ca979721545e541a9811206a201fc033007d010601980409807097460141ab811206aa5f9c03917e5038e01a80e281cb00d40724203806e080a0ffc03703fd039e01a80e6888300a422040cb804a032a167c08b059d078e01381e2835b02240d64205806e0812100c0370401111e0148446888700a42214449805211220f0c02703c1077601381dc83bf009c0ef41db804e076a6ccc0891b3136a60128da89abf13846af43a580520e926edc191061a0f826ecc15f0c5e375e02d83a89b4312fc2ed4d959b2a0efc6d04dd588c61ae26e9c6870d02069c2e04dd18a2e14243ec4dcf8fa6142c3ed498b897e1e643914979931625e26e6c45b0b4a12526e5c03d0215265616988fd932a23f24bac9a512e937260a683fe9b8f05e41ae4dc58a761a1a6e1c7590eb601726e0c24b06b536fe2318518915f22bc0344dbd830619a2216c47708f210242164dbb8bfa0e0c4164db981560e0c16a48ab8096256c4554db78e6220aa6dac5eb168519fe33f87da9b671f4c27587d89b6305cc2014d899b121eb26d7c1a508012236446800485670acc447c04b111e23d2492c98d124936b6128835a9b57028416a4da98136053c0644da7836e07826d2c1b906b5368e2f588289b2b36546d0cae30ffe2d4a6cfc7010b5620826cec25306b5366e1b283fc9b3305b40a681aa9b2f1fec5a44d9586520bb40fa8d8f9b1e2d226c9c87b1b231c044104d8f8ff62d4a6c6c87d0a7a1f626c5c7af1b1320ac6c3cc3713091dc61b1835b02a22f7a3b3c7690ecd1dbe3b7805b0ee136160fa82ec9b0707d46504d818d9a342a6bfcd7f0ffe20145b24d7f95ca1ff457b4d7d97321ff45ad43cf83f60bd21e6c3cf00ee0f326bdc9a712c217f441681410cc535e623285070a2a1f52312c3cb17e5188e312862300b935de30f862100b908861118221093d35d60bf83d09ae7149c3bc86c30e621eb26b8c5790a9535be1e380d505dd35b6584836b164135ae275853e9ad321946a54c1f8076152c60f847498b700dc62d4d678b1234226b2c1c91ac234826b1c17b0ae922be4ce88ae9ac3306c1694d5f882613124bfc99d12fd35762a58c250d31356e39b88289ab30ac43db4bbf8d2a25ae5df896a9a1b1af434a4cf18e82109c670c82919bf31942a54943932a250a4d1c7ad1346261264ac8610d9620a4629cbbd0d2d292e4ca896a809b32f453987dd009928f623888c798a61a52314c995118d013665e8a731a1e29dc026884519c23252026ccdf14ee295c65e8a730c52343c2f2804d0cb2181c2d38c9514a634a443d8a39149620443f18a4106f602bc1868d4b134e265447e82db1a1a06f46788a3c809f)) (q (ReplayFast.packedGroup 6 0x35847364f85804a008c7574f8386f6344a756cead05ad3e063758f7f9ef627aa7b5c6f11ed6275a7bec6eb13b53dee3fd894e9dbf109c44540558052008c02a849b1dbe127a7bcc191198a3dde4a086629eeb109c7b9c1c91ab93dc63fd89ea9edf109c6ae4f6d8e8200627b5c00b0012001c37e86fb1272344c4e44f69885210845eb49c393861ffc4f54f678ffa27327b2c7fd13d53d8e28785e09ec304047afc17303593d760e586969eb71d7c3ae805c9eb3016402b87729eaf1bec24f43a1873e0e8402e4f558bce39627a9c57f19a53d462bf80af1e9f251c2a74f4d8a7a1272234c41108d13d2e29e868a9e9315fc6624f4786ba09cc1b14f4585621b5c3da4f4383923c127a0c6cd0ef61a5479fcd811e7b25a44c249af90ae32bc4d78d809e7705cc0d44f3994be003c006899c9e6f177c2f1815f09c601723b1c1c30ec505ae1c0874d105500c601888a502d53cd61b885f11d2913fe0ba80e282d713fc0b58bc29e6707d419882309e63028c16a499586f60c344ca4f2f883a2f5a796c00f002200d2795c1a702153ca622086a49e4f1e3c3594c818a6a3202792c53b0d153c8e0d3832b02153c8620884409e3f0b1c3eb4f1d8366097c1204f1b8d922ac278cc7e10fbe2d1a78bc7410f59396e0d38e5a9e2b268446685cc917322e44d64e5b8656396a65dc30d19753c4e23f841108853c4636681c91a813c3e1888d169e1b19343258e709e1700ac0178a1b0392083a784c165032d3c1652586969a1f3c14044808d1a1e1a2a688c1a70b523442783c9850f593c16044808d0d113c0e109820f05120ada780c529009624f2754c36f1d513bfe39786949dfb0c4c1858b249c870d9c7214efb9c262da272ac5a5179d35ee2cb8e548a4325846bd852111453be61b9874910553bde18b819107c53bd620984e108853ace7598d389de7063c0a386629de3229c492842c9ddf319c69c4eed862232ea775cd391a561982292c0850a493ba61868e7e9dcf1bac62e4d2781b216bc6934ee58b562f3a771c8cd12b93b861d88e3586ce38d276fc5070a813b7628684c49da73b4c2ed4ed78bda3b5a76dc3b11db30d9c6ed47338a461ccc3d64ed78226173a76ac03b08e93b4e0bc85e09da3064c45488d889ab199c26a86629d9f07f435c4ecd83ee0bb2765c8d3122d395601d84771caa11e252dc0310056296c5034ec98dc23172763c1bf05ad3b161b9882b04c20d32714c7851c513b0e1d88eba9d831f443918ebf89be14fa75ec41b0a953aee1b5819107c12906520800d0022003c4aa4db58bee36d275cc32b1c81255e5488aeb16b22ccc7498b848c07180c44989569d6f003c49c4eb5801e2632759c9ab12c6198a290c5fb0a413ac616387da9d5f03640834ead9202232c0774eab837e2f5a754c0b105b13a9e2d78e4c9d4b02a42a64ea395a61dec56a4ea1815a03ca74fc6e718b93a765be877b16f5025604a80ce8cbf2404465889d11fe24bc057858d0076109c6848c910cbe11e274dc1b904a93a6619f85af104235bc06c856f0ae20bbc178864f0d5a0f1400782009cff0d9c73f4e9796520eb457b4e95928e1532749c0d91d1d3a4674681fb0aea193c7384e8f8b5a116c2b84e8d83f6118c7384e8b821a177a2a9c8af1786228c73384290aa5327e5228a39193e295a744c4270d393a1e5af877b16b923c608d88f104813a165c4877b170d3a0e590877b16453a062d5849e9cff02bc6ed8e7d98ae0b5273dc2490e4939e61b3818907c139de1b78e7581620b52739c173080139c6008800d006d134638b84d10e3539be01d84789cdb072434e4e6b8a1e357a734c78f0d61399e2fc85f5114939960578c231cb1398e2fa85209cc31b4c6024e5f9a2a2a5a72ec5270b2e198272dc0d9020939662c68cc49caf02bc53e4e558812113a729c5270ef61eb2532ca65143e22c2728c5131ade194a727c5a31c9b03642b74e4b81420d9c16a4e498a361f5a723c187115e248a722c1bd199d17a62f485218a421982721c2b107bd390606c82ee86db0db471fc1c505a538f61098211036207a271dc2b113cd38e64a0854a9c6f24344a98cb5069916062c08b450af62cc22c0c5790b022caa71ac2b106160f7a719c6df0dee2cd2718c51508c938be36f86b09c5b10e420b4e2b8a0e14fa714c2a90f69389e1de83bb1161389606682ee9c47045c5eb4a5b8a4e11da490ca5b0022003400789209aa323344b98d509c431ff45644e1f96a638763fe8b409c372e3c70cc7fd16b1385e0c9889311b138564a189529c270d9c4fa4e119c22384c5b3863f16ad384e31a863716a938465c18b650c662dd2707cb7f0bd62dc2706c5090a261272705caa50d9a2c8a704c2530ee11496292851f1161381e577873715d538163fc8af69c070c7401d82129c032e0c2f58b749bff2e3c3688abc9bfb0a7415081ba9bf707e435c4df984a6370c3924df79b861c8a6fac07b0a1e1cac4f682549be71b9c3584df18a26143c20b4def807200d42b84ded8ffe2a026f5c0e30ae137a63ff8de78ff62bb26f2c3b107722b7a6efcddf1bc72e8439b8b8e9bc305e40984ddf8d2a2e3a6eec7370d2935e63ff8adc9ad71a544a64a25944a2e6c39b8b889acb2e64625c80315ed2f4e03b8654946b01d40388654946305f40724a2d945a28c42ca859b151d28c65988599150d) (q (ReplayFast.packedGroup 6 0x2c00480071dde274c4eb90089ddf270c0058009000e16342bc89bb13720ccc80349d79aae01442bb800b0012001c77787dd133e275c4108f811ed715dc4e1800b0012001c2c8857b1f2226ea4ebcff713ae002c004800710f621dc4e389eb00321b347c34eef9aae01444e1800b0012001c199832d12a2271c2c8857f015e256c4dc90171ed6253a6abc0070012002c80a45838b06270c0058009000e1f844c6858713760cac6ab45839386002c004800713a61f844c685830b3226ec7bf80d906563f5a4f0ceef180d01464e1800b0012001c02889e113760ccc7cc4f9b8f363e6a4f0c051138627844e0800b0012001c1938f98a03b24ec27cc03b1cde13e423a501b8e9a0df4415501982ea03924f0c007001600244f09015a01a26da3ddc7bb0d0d40463668f42a00b1b244074f718dd231824f0cff713ae014480289c30016002400389e113620cb4194898d12721b44611c80f132223ec65649e1815e3fdc4eb9005202a072461180af13c2153a614c427184e3f0a4f0d01507ae014416880e9040e0d1c40d80af1fee275c802901503923dc44ed83d700a20b440748207068e002c0038009084e256c3758c29130a23940148023093e146c80c89e10a7a274c6629010a0333fdc4eb81c91ee2276c80282b10d9a1ed4105877703ca1aca80bc6eb0052008c22d85ab093540564de800b0012001c4e1805106623e627e9c6510add3e3e23385749efb26544d34f7b855a071c1054f6b9fee275c0e486c10052008c0058009000e1f7440d899f06f60b6c47f8be71b4e30143a0895b13c214f47ab4f67839230a268fc997131236024e8c36713a1015607082f480a70e0c05582da80a327ac0058009000e01447c7800b0012001c7bd40519fa63fdc4eb8d1f1ed640144e18053001600240038939202a00643fd89db0fe627943f18f7d12aa283449a83bf18c60bb40fe808b00a221ec7b380549f673ecc10050159a3e3dac0058009000e3e3c7e28f678b563d9a7e9c00b0012001c4cf89eb0fba3e3a7d9c2a11fa53e5e1ff83fb0f9a21fa7bfd0151385355e2da8f2a93931f844db40279fee275c004800700161f8c4aa89c91f6625443f089cb084e02bc613800b000e00243f189550fc2272c7fb89d7084e355c00c8fc3137a009c4a786c32021347e4e48f6b1fee275c0058009000e3e5c4f287e312aa3dfc49c86d30fc2272c213901713a63ecc4a880af1a3e153a80bcff713ae1f844e58427000e002400587dd133e1f8c4aa8f7f1272072436985f71ab9347e4a28be71a3d3fbe2fb8cf080a301440038821080605bc7f74f7f801600240038f7ea02b168c7c24d1f9fee347c4eb5013883a1a62807c7f713193ec629a87d09f1306440764f6b801600240038f99001600240039011201e274c004800700161f8c4aa89c71fee275c4f58f6b10ee3e2400c8f8b1f0e1b3449c4f6ba00a271c80689cb201e274c4f58009000e002c3f1895506f63fdc4eb8fb10012001c00587e312aa0dec41086bb1f0e3dac4f04f879fee275c0058009000e1fec3a089c513b6269c0138f86a01f27ac00480070016403c808c7dd133d403e004800700161f8c4aa900d1396271c80287fd1372401c6628950a01b1f84004800700163e62805c7f51319401e80389c2a01326f47bfc0271efd40160058009000e3e5c4f287e312aa27ac804895106224012804c9eb1f2e279417b89c30016002400387fd1372401e2d78f84a00b26f47bdc0271ef5400e2fb854a804f270c01180271e671bb479950018bb6145c3914fff85d615d27fec0af1fb93fee19580d918c53fe606c85a918a93fde0058009000e1f7c7cc4ff5933e21244f54ff380ee03927f8c29f04013fbe07a80e50b4e06aa7f6c6df1ef53fae158837b1b153fa61ef8fe790563f9661b89169fc70cac0d383fa9f7315dc0058009000e27342c185871f7226ea27cc4f90a593f864cf884d13d53f7e2f8882c9fbb17c42a64e3f8562149c3da437786ee38fa7edc26307bd3f6643285f71a713f5e02880250046168c0818f5f0add3f561288362918722944614fd385321c927e8c2a307a53f3e1bd884d07bd3f3612b83609d5707147554e7586f239d2668c2f9075a33427c9c02900461bfc7c94fcb938e214c4f541b183622f5a7e4c3a906b933161bd80af0bee163474a4947815e15fc4a38cc49f6f1bec7db4ccb8b22332a7e3c1c919620b5a32fc0af0cbd3ece2dd8fb29efb1fec7be4fc590f21bec4104fc38392398244cc89910553f063bd8bfe9f7f07fc35c4fbd8f1222ba7ddc35b0532095a7dcc33b1e553ede01480230a7a169424f4c7d90e631f27dac007001600243f389b69f670cfc7954fb18016002400385a70b7616dc4e689511392109c7a84faf8bfe20a2795c02500463caa7d6c5bb1e553eae0578f349f530e141ad4fa7852e022a73cc3af1cf105061f1814107bd3e962d6856e9f470af41524fa1854e146c3db4f9f83e20f141794f9d909e27aa7cdc2510e493e664c68f978fe627aa7cac78f1d3d3e4e29e849e9f233e144dc4f8f8fe626327c6c6b10d6a1e5c0ff465f8392197c16b4f8b80a6008c0138231046a0a4c1674d578016002400386e50dfa253c6ab89389f033e044ad4f89908a1aec0058009000e21ec43b89c713d600643fd874117a2276c4d386ed1f0f3d0c49c4d618392) (ReplayFast.packedGroup 6 0x20a26f7c3711131358605782fd05a934ce1bd8d329a5f0dc44154a7b8142232c079404d809a29ea68dc2fb1ac133f60db81dc99f3094c3924cf786f63d0c671c9a7105529de0f682ec856b004c064428b87c20f9414582b494cf1c0424f4a5f884e295e2fb8bbe94a7224c45f80b4949f16644339004809b33e40268a5291370bec44d404d809a297c3fd8a670fba29dc4258a570bee20a44d3894319c6293c68d8cfc99c701346b38a5e998b17dc4144cbf8dca1ac265ec4dd09ae19a2529c7e114a5327e0fd8a7383c606ea537c30d198929ae19980e494af1d0453786e514d528e620a8466911f223c15a404d94f601346978a529243004c09842ab8c0220b2046c5ff0846152a026ca7b19f229ec02680e90ffe338c64f4089855637ba037c72d0e4501b645a80ee809b338c026406b815e0b6a026ca39197e29dc046808900da01ac0378a57009a32f453985a70d06191449085f119ee1f7c5314fd798ca3f7267bccbf14ee3f5c43b8a6f108a33dc5338d1b149e16446784ce586d620aa280c37d07bd13ee27d85010f5932fe672886f197d343e26085da99cb339465f4bb78dc62eda672cd0f0b4e339210ec6b90d6208743854187830e198a80fc26707bd405e0978360a02b1cdc34b493b81f2032a295c93b0a552efe3a08bbea01f1cc4670500d8be220a2805c7371fc140267f283e0a00f17dc6a24f818d963e027fbc12f0bc13fd66b985f7130a30dc6a24ff18a4e109c3d68f3d0d293f862fb858919713f5e2d38d0e9f9736940ff40998216042404c80e688d31274234849e97ab0efc7e5814f17a93f2e3f68057077e0c8417082ed06b60d740dc814d03ba08541fd4fb985921f4a658c6d3039232c4709439187220d6a7dbc72f0e293ed63fd8b109f3b0bc47f882ee9f3300540624f9384a61ca27c8c38d071e01725eec71d04fe2f743b84f87905220b43a3837511453e1615183d500f21e826c5c8631b153e063978cc29eff13c40af805c9ed721845064dcd829a04c2522c53d0dce291422d85a51b9a3dfc7c08f6b1f0a111c1d284ef1f0e3e2c4d2864d0d0605bc2b94f8b8f2a192c28c4f878f2e1adc14987d49f0b304c6aa817d0c9626943cb8e9e9f033dfc52286e708b6169429e8dcd1ed613b42a2861d1826355402e817d0cda192c4d282bb192d3dfe52286e708b6169429e8f6b093a3b2463a86b50f2e2694326857301ae037401f81ef00653dae00b86b10ada1ad43cb8dc29ecb292c34c4f6384761c6a7adc6e91e6f07cc3594cef8e9633ba4d2ca45001e003400889a49e5b21cc16487da9e57217c59388531759217e423885f16513c3629e887d0d153bbe010801f0d393a363598e8d0d613abe22a80389d231b9c3c78e690d663a3622a81fb007139c6025897d0e9d31ce3bb8c729c133d8c2ef4941928215326fcca39001e00440068950831f063c2fc866296b7056c0614803900a200c5ad4df7891e32626f7c2af1161001e0038f368743001c1d04dc3800e3c326c9c0071e5935de0038f5a9aaf001c7464c51800e39c2615c0071d212f8e0038df897c3001c7044073800e01ca51ac00714692f7e0038df680e3001c0384035800e00d203ac00700e900de003803697af001c6f74039800e00e2502c0071409188e00386228ecf001c3b349eb800e35da3b8c0070ee127960038dc293b7001c62849d7800e30aa4e9c00717c50176003805c939b001c5ef4761800e1d824e5c00717c1248e491842a9393057c0a9835e938f253c3fd89809387403c4dc49c182a204c24dec15903551d8e3b189bb931a1fcc4c04763800e260401a803718161ffc4d245838c6e1982028c42908421d8a014c53d0dce1262013c1c703822f5a012c329077e3612011c1c305ad001e7b28006801702bc61440098b6e3f12003c0230016002400389b9004a274c013899f109627aa013c007001600244dc802513a6008c3ee898d10a227aa012c023001600240038027003200a401289e480533e7401140278016001c0048f990016001c00489c300a226c40148023108a169c7db832d004e2082028c0230016002400380511fc1125e37e882080a3008c4f588530fba2792014c0231386002c00480070aee00a44dd8051131a125c4dc8f8506563f2a24bc00b0012001c028898d004615f44db8fb5133e217c2c189b080a300a44dd8577004621144e1800b0012001c19987e1200e20843ee89cb139a267c2bc8f6b13a6256c79586fb138e218c00c40298046002c0048007201a272c2bf85910b2616344dc895b13ca274c7db8019004b1f747fa40239386002c004800700a200a44e08023064e0c944c689510b261fbc4db402380522704028857713860094011800b0012001c3f187ef131a272c2c9857d13763abc4dc402980a215dc0058009000e00a417b849713ca27244dd87e113963dac777895b13a63cac4e3830b137a3e4c3808f8a9393275c4e6849713ca002c00480070afe27224ebc49713ca0bdc2bb800b0012001c3f09007139625447b58eef06220c344ad89d3137a364c4d8449785ee15dc4e180250046002c0048007061e0c4c18a89b1137a26ec7578fb8805301442bb89c300520094011800b0012001c6ab89d7131a163c2c9858b0afa256c4dd89d3137203640818f7f13b6116c2b98675092d3dfe0058009000e402c4ebcd5700a2)))) (q (q (ReplayFast.packedGroup 6 0x9bc165508d8ffe2afa845c8190805307e0268675034a27943eb4a3d83e232824fec1890a4919763f18adb147a26fc3f187dd15b21f8456387df159e1fec3fe87ff15a22b2455f8ee7158a109c6018ad50dca42243588c610cba112c2b58a9f159a0bbc3698589183e27f2601c8490d962efa51ec9bf0fc61f7456c87e1158e1f7c5678adb0ff61ff45688ac9210a3b9c35d86e5158a2b54213891190922efa0a5c5ab147103ae3f18adb1c4203ac0a585ab0fc62b6c5e78c0282971f8c56d8c030fbe1f8c56787e1158e2b14213891101d62b6c0a58ad50fba2b6439b86e521162b3443b908d109a41cc5618ac918ea169c520856f0ada20840cf80d708960cf43448a7f153e146c2c886d3147942363f18adb1c421f8c0a58ad510ee1b943ef8acf0fc22b1c213891101d61f7456c8c750b4e29042b7816f01ae1a1453f85e50b22337c6ad508b8fc61f7c56787e1158e2b142138adb0fba2b6439b85f7200a162466f507d81ba04ac04f49118fc62b6c0a58ad520fa2442841c5a70ad924463f1814b15aa422456d40eb8fc62b6c0a58ad5210642243f189110f0e2b44841814b15aa1b9435889bf0fba2b643ef8acf0e6e1f84563865d159a212c80289a71356250c4b180eb1d3e359c5624911a1061f8c0a58ad50fba2b64845865d159a212c4888a410ff6144c65f8ad08cbb1f8c839865d1592192c520508ba1061f8c0a58ad521131f8c3fd87ff15a22afc372908783fa1aca841c7e302962b543ee8ad90eee145c8438acd1096244484150878a2e1f8c0a58ad50cba420e520907d8f2e300e3fd8ad0937f1f8c3ee8ad90fc22b1c2fb9086922318c43f187dd15b21f7c5678737147e26fc3f08ac713ee05fc0bc865d159a17dc6ad89a9134225e438b87fd046e2b241b1865115823544565465d8fc641cc3268ac882971c343f187dd15b21e9c83e814b0a2e2b6c31587a11092422c15090890d6a2b1422d908284bf0a8c3f187dd15b21f8456385e50be2420456585110bbe05dc520414ba0fa1ddc3ef87e3159e1f7456c87e1158e2b6c424814b158a109c7c086cb12ce2efc4b9908109422fe20a5c7e315b61c3483e87a70c56052c2db8bcf1c41052e83e87a70fbe1f8c56787dd15b21c343f08ac7159a297c5628adb0c561ff47728ac8814f21842fb8d5b135225e45ff8bf9134223344c489a7149626ac39b8bbf19d21a5c3d687af084206cc12f851f050e14945e188ef1222223460184a9022e029c76b83750cba052a83ec7e320fa41fe56887fb15b541f63f18adb20fe1f8c3ee8ad9109241f4844c7df0fc62b3c3ee8ad90fc22b1c2138a5f0d964222845c7df0fc62b3c3ee8ad90fc22b1c35d86eb158a109c52f9089977e421e56685f120e62b2c3228ac8a10b05fc35986b10a26316a83fc7e315b61f8c3ee8ad90fc22b1c3ef8acf0ef6212483f8bf9094242046ad89a917ce3e045628ee7210741cc56450818fc61f7456c87e1158e17942f885db159541fe3f187df159e1f84563897714963e0483ecac51dce38827d1c1b51f46078a83dc04d025e049c09684bf09721304520805d12aa093c83b8725054637f483cc27d06b541de02684c10972049c097805d17ba01ca83ac84915b541ce3f187fd15b541c64b48c1d0d2a20942a5506d809a1bec29e85b71f8a1a0419f833d007e3d5c24e84110a8935c62bd8cb8915b1bec2db849481d71f8c3ef8acf0fc22b1c3ee8ad90bee2b2444e8d71084e2b142bc854d115a112c075863715b503ae331856320da03ac2de8a7ea0df138c262506d8142198c2b1818301d620140668a7f13fa0412319c5790c661982835cb0503922a8a834c2f906162a82833c0570c5d419658587411609418e0578deea0c30274098505f95862afc53f8ac106060eb475d4d478d96109c2c48d46a0bb01340068d92a0b72d2482ccad116f22c7c5378a929b6b36d45a285f116cd1206240848509e5415e126835aa0ab414c2f185db02a613a431750538a0a137c2a05051874a178c2ed815309da18ba827c0d70add3de62c68f78a09b07c41764f89815e0c347c4504b809a09443b8504982b60ea2823c33f07fd411622b856ca08701340078011001a267a820c49b093a139c223503f8e5a1c8c512503d82f62fca7aec2a118a13b46070856e98a301346284a5f90c2297a32fc3110cbd264e3978ed08f3f16644c9479d8e763d72315c79d00f61e7a313c62700b218aa7f8c6cb1fe13fae3a08d8a94bf1b2c52f465f8da6197a013c01f004d3d064318fea80a3007c0284ed190ae3d02761c8651d853aee4328eba94cb020476849d993b229924c9c31b1325274618589d086ef0c2c1bb4f4590d23d1276dc8591db5398e2c48e629beb145c6fa4e038db6380a7adc7971eb53e7e4268d4a82d30ca47cf409582d2025274dc2991d3528e62868a3889ff027427f494f809a003c0068011129d40ee6788ae093630134007800d002226c2642cc852071406604e9018a07301340068011001e281281bc17d05e940d657a87dd15e540ce55c81f51729316e0268c5a98a3003c62850319296203a817cbad205b1ff45b1502b916a2522814c5f71cc9409e2fb8d70a04b0dec811c2f905a5335e0c48cd6a04318d42f58660998f00ec18b8212987f036419282f094c700ec61f8d16809b01346638a629ca71b6472950059096) (ReplayFast.packedGroup 6 0xc8c876510383fa355c2ba5101895e146427384169d1731041a785e51d1543fe43486d5063635344cd889f132e23a401d82b1189e084c1ef80a1037a0d9417050fd846608c413b82ce989f0c7401d880f189e03ba87dc8b5135931b618e803b18da203a87cc6b303fa321287bc6ef0d6d43d628384649a930b2c6a44f619ec20c943fa87f30fee2d945cc8b111c8230fc06c81fd03ea07ec818803701723a4c04f804302ee040461583d10343068409a50318fe61fd45cc81f5157a07f43fb8b6501b228cc53c840708c2320c74985710aea2d4c59f85770b5218c40bf86db1706316c61585171be22dd435884190bce152c49f8945183a23345f3895f0b9e3b5c6928117174e1b745c784490d32132c0134f61864a1fd43f987f716ca2e647208c3f01b207f40fa81fb077e0f2c62d8c2b1aae43d455e8b2916ea320c5a98f6113023a4c2b88575167e15dc2d48df10db62e0c20c886b0bce40c27b0cc3f064a39041e581fd1aae0efc0fa80d901723a4c2b88575013e010c2d481231ec143d617b8b65157a390418c83bf165143ce5c2880116b143c6149808a9f7b1e2c7de50ef8656318a796c6e91e5943b60fa82f0872f0e641cb805ca1d7177c2ed812709720172874c3df21cf315c16950e586660cc401f50e387263702184c309150a0c14540430986360c2456f4f3b8d163cec34050e19e22437e60d89f89def21b41588ef69c631acc71886b4a1bb093c00747cb8f961a1286dc389070e017286cc6e11909435e1ca839300b9435625188b09a7f33ac39b8d3ea1a70efc176501f84da407a7edc2691fb54346123835a97bb14f42d28571093a034c01f404d809a2f727bfc04d1efd001e0268006874301341d04dc3809a370a6c9c04d1b2535de0268d769d33013474c4d57809a355a615c04d18552f8e0268be297c301345f04bdf809a2f7a007c04d001d0036026800c802301340084623809a188a3b3c04d0ecd1896026862493d701344f54771809a1dc24f2c04d13c932760268c9c93b701344ed49d7809a275a4e9c04d13a500fe026803e808301340204bf3809a2fca02ec04d00b9273602689cc8ec301343b049cb809a272a867d0cd171a1f745c550cd8fca1f7c5d450cb81d62b5c3f68b8aa19301341ad835d0496049c02e414585a60b5c34c814509b6229a863c6e70f2a116435b50c5809a31440068011001e00e435b50c3809a184c307805ca1831fd43fc81e8a17f09f40f050bd809a08ac6078040a1770cbc7204eb5809a004475a50b98e6e32e285bc6850d1213a41664f91809a3e4285ac5f71ab5125602686eb093212542de803e8f7701343b087248f731ee43dd4cc59096331275bc04d00223ada81ec04d05e21ad481e86b2a167054c8304e479c8e216c42e8b7c9c8f2dfc4308ba29b8f05fc6e3442d885a391c33350b1854207fa857c04d0c32187402e50ad8c1e1782855c7290e460a7412a4935809a003c0068011126942a614d8254a14f3cac5d450a595f2214c5864497867a21e424b50a38a1a105426150a1802e12f412b509f8dda1aca607c6ef181d424606f82f4a11b074c6fe508980ee01ec232801501c941860ba90608f8f1a143e38682a103118c7c5c5351f1541ee36e86b2a0eb049c1b0447184961c92157c37d055e0f7a212c523084a11c2839c1a70d11197632e8ada9d831bfc3ed4ce18cde100232ec0eb0fe62b5a12fc04d0fa61f44163853b13d6275c41b40eb8fc61f7456c80eb15a6197412f8ad515b642443c786e50d663384422884b20e62b3456485a70ade2084174908c81bb03740384ebf82f6027a670c7e304be2b5484886e501d62b4c3c79073159231d474f90750b4e204c76087e30fba2b6412f8ad501d62b4c848878f20e62b2475f90750b4e2b343f08ac70bee1f7c5678e9f158a109c3968ce0a0eb41d43f190731592197456d856f01c2423283ad0910fc6097c56a86e520e62b2463a80eb15a61e3c56d908914813afe3f1825f15aa03ac56990910f1e3a7c56286e51cd2118463a86b30cba1f8456385770b2215bc53f80d301ae2f5c0fc8a40844b0134112803e9b9b0d046e54a118fa226fe2828ebe84bf1f8c83f89bf0fc641cc56487dd15b2197456d88491b9a2f3c12f8a11158937363f187dd15b22b6c424907315921f8456385a70b562b3456285f7142126fe3f187dd15b2424483a87e320e62b243d3865d01d62b4c3ee8ad90fc22b1c7738ac5142217942f89081137e2b2c83d85de94231f7c3f18acf0d961f8456384270fba2efc56c49bf8cba1f8c0758ad30fba2b643f08ac70bca17dc2f89081159a2b2c25f84b90982373212fc7e315b6197484087e1158e1f7456c85f1159603ac56984bf1422097c52089bf211942762bd8cf09b9b177c166909b0d6211942d38c550d0605d404e8dcca137205c4088680a1330b343404c03884e300a848c7e320fd26fe32e87e301d62b4c3ee8ad90fc22b1c2f285f121022b2c2ef84c102ea04ac1e780708cbb1f8c0758ad30cba145c5088a41137e424484bc32d212926fe3f189bf21232afc3ff8ada94231e6c83f49bf8fc62b0c32e85170eee26fc3ee8ad90fbe2b3c8488ad50e82218c50889a91312360454f8331212a3d7452082a305d942560be817f05dd28465618ad510c62842849c7411051424632e87e301d62b4c3c7907ea11f)) (q (ReplayFast.packedGroup 6 0x1fd45cc8f61153a0b748868abd063a00fc5c18599051200440fe86b50dc21fa468f42898b321fcc3fa8b990fee2d94284864f0a2e37c45148b751d3e3b2420c8b53174e2e3c2f3894b149d098e3f987f517321fdc5b2809505ba443455e80690c623d8454e82d105ea15c461a81e503fa15dc5948dc3170621ac0c882630d62145c008865116ea02446098b530bce1e7c3318dff12be10cc485841709421732048ca9d170606444358577063a2cfc36d803b1a9a31b44cc899b1196227c07980f119aa0242131ca9d17060644435857703ca0c7431886bb0d561e7c4078997133223a4465831b167e00ec636821101e603c4131809181220a2218dcc13091e2d4c6f885e7207219445ba42dd8fe63d843fb8b6500d205fc16e8c5b05d61fd45cc81fd18562dd40fa8095042615c435887f3153a1fdc5b2864b1706166455e831d09ea079431887f51732201c35d831b174e219c4078991132e266460e890b11d224bc4b1842d1826123c5a98df10bce26042a68bc10b9d10b65d386bb17062af45198a7913d22a7459f870b0b8600ec29385e90d1a151c10882a908590c6e37387ef0b850b763f98069012a084c3fa86b917310a2659f8a9d1a9a26644b188cb0aee29e44f488071706170c0c8879f0a8e03cc26a814714a5084e0bf85170546075e00680111301025603487f30fea2e643fb8b6503f60254882910d0ad604ee05a86b8812b1fcc3fa8b9903f601a43fb8b65100e2af404a813b08c615ac17a82f102fe0b7209dc1fb19fe1ae428b80b5079e05f482e91151bfa075c38540958fe61fdc5b287f5173202540fd806908b633fc35c86e10dce1ddc28b8b8f174e02d41e782ed02fa417488b83211bfa2e8459481bd0e5e21a479f8696816b145c0bf82a3001d025635d86db19fe116c59f40698fe61fd45cc87f716ca3d842578fff08c6116c59f852d198e2af436d87f30fea2e643fb8b651ffe116c59f8f61153a12bc231852d198e2af401d81fb035e4474594831b0b36112c83883ab14f227a43fc880f1322265c4cd88d311d224bc44f80b508ea11dc46080cd09a60bc4750816107962c4403481bb046e0d4c1a680950276230a034c59b101e265c474803b035e1fcc5198a790fee2d940de81d718da084c5c782892182109c4718b5300d230c428e8b829d431fcc3fa8b990fee2d9423182dd801e0a6c16e81ba998f07ec191910503a205ec82e8295217902d618d859b101e266c44f89991196265c49788e9146629e44f482d10076313c23a847701e2134c0c588c11146224c45f80b5014a1fbc5a940b59112106c05a48c19fb60ab4109452d8fe63d8454e84af0fee2d943fa8b991ffe118c88e8b290636116c59f859b08c2112c838898101be441455e86db0076203c4cb892f08ea1fbc5a984270fda2e3a0d8c18b1d41033e01d80cf07be084466382690361033e15882ad1146012c460893d019e019c2964fffa0e212bc1d587f30fea2e643fb8b651ec22a748908fff16520c6c88f89810aea15b4066817b05ce0bac60885770d721ad45d382a3222e1aec87f905d1742203c5c791238a22264420b89690832337288fc7f30fee2d942ba87f30fea2e640fd86b90eee33fc35d8f61153a3ffc594831b20e212bc1d587f716ca03340bd82e71822445c5d38ba121fe2e3c5ed872f130a26446c08d4d157a303c59f50ff8dc61b8455e8b3f0b3643fa7ffc7f70fe62d9425787f517320c847ff87ed223d3ffe7ff903ca23f1fcc5c787f716ca1fd45cc84af06420f1c7c58ba7223e1b5c7b08a9d063a081c88e912120e2201c3858d5516a6164c407899117b601d42ba856d05d6121c2478511082d448606f857497b725d44b481fb05e21ae43bb911717421cbc5ff8697046e2f6a88fc7f30fee2d943fa8b99095e0c841e38f8b174e0efc588911d078a41c41d58f61157a07d488280df181e40f435c86bb0dc61ddc88b85111742447c03a81d1217a06ec1618258a23f1fcc5c7872f167e0f5c53c89e9082e10643f48cdd175a259c5f3896912e622844d4898517fe3b1441587330f5e08ec1ba82b2a0e312bc3f987f517321fdc5b287e920e144761e38c5b06420f1488dd05d05e141c65d68f2b10b60f1c1e28ba71f16118c81fc00f22153e2e60885749d2307ec4c04c1185d6445435c44af8fe61fd45cc87f716ca3d8454e910d157a0c746088575019a038406f87ed0ada2e3c6ff87ef0fd215dc5a98bad1a3e079417481fd03f641744c08e91108a3cac42e885b17062e9c2d28f8b167e12bc01d8427072e41c41ff88c5030603c2748c4070aee1fcc5c78f61153a0c745198a790fea2e643fb8b65101e264461b8cef167e16945c190b50bee2e844148e910f3212f481f4cef863a203c4c88969189e31b467780ad014a009a68fcbad221a37fc5c78abd05da1ae41908777222a445c5948f2b174e289468f880e9823443455e831d0896116c59f859b0db600ec88d8c350fde1fb45a98b8f0fd2304288dd10d157a116c59f803b0db6166c231844b063a038482e81fd0fda0bb45c787ef0fd20c845a98c119e56109c6088d4ca233149c5c151178f361e6482e51158f2a1e5c82e5113965221a45d351118fb21f4413d82caa21f23a4497821108ee0a9c28d87d8a21b0c8c6c2510b88c2118c0068038a213055c0d451078022003400789b8a20b) (q (ReplayFast.packedGroup 6 0x116c6098d5501c2037c325905d16b6030c0fe83c5181e1ad435c805702aa10043738fa680db1fcc3fa8b990fee2d940368abd03ea074c1ec87e7175a217442d8b83174e167437482c91952396c607804087b740f46c143d98fce3caa0e9c7f30fea2e640368abd03ea1fdc5b28b53027603b44c080df013e4244876817706522ca44348ba70dd23d6c63a800c81db1fcc5a987f517321fdc5b280ed171e1b8c0e98cff18c2118c6fe87e5001e3cac1e38d8281db1fcc3fa8b990fee2d940fa8c0f167e2034405884500d22b6c21383db019a03640708a9d015e153c4a488b5120603b416a818306ca0f6459483291b0610141e282c920ba2e9c231852d81221ae21edc7f30fea2e64406880b00d22b6c87683cf065e0ca454e8b29015e21a42a78ba712921ba44818cff18c20b543128367162104ee3f987f5173207d4405806915b61fdc5b2801708c2303c35c86b5167e1b8c3748b8f174e21a459480910aea084c61d4091884e03640709117153a2e840578c271f0101b6406880b101201a43f98adb0fea2e643fb8b65040e024406680d901c2037c54e803f0276079417582e903fa07ec6288d5713020f6c5c787eb16a602bc03684170a221f943588bad0dba12be42d8ba680db1064219854f167e252401d806c87b707241ed896911f61a5c65682d3095e2d4a28ec7e717590f6e42288c511ca083c105803b054e2cfc20e8b53015e03b40c183db08062ca220ecd550b3e1424514413b8fe61fdc5b2809101b22a7406f87f517320384066880d10162024519806915b627a409d8ba7222a1ae43598e9f0896118c23086dd167e41744c08b8f00760a140d781c900162d4c75680a309aa2394495820f08ea430420e8cd889ab25a447d869705a612be3f38827175904ee3f987f716ca024406c8a9d0fea2e64070880b101201a456d885b175a1f9c5a980af0fca2e3c61480cf167e2e8422d91170d71033e3978cb28123081c3f987f517321fdc5b28069100e0244067813b16520d1c43582f1170607f40fd8dc31872260209dc7f30fea2e643fb8b65095e07ec1e783c7078a003c231813b0ae912be3f982070122033c54e880d00d22b6c3fa8b990fee2d944c084610aea15c425782f503fa370c5c1886710ba2e9c5d684d518261b9c5a98c75002219445ba85e71cca072416e44d58fe62e0c42e8bad100e1f9c2e1440b883210e420544af8fee1fcc5b287f51732118454e880d101201a456d8807078e0f1410980110d621ae46f8864b0a1e079420c848f0b862cfc716803b08172e3c0e48c5f041d033e3f987f517321fdc5b28e930086033c877832b16220bbc1788135a0623a42067c84516523cac434886b174e2e0c2d4856f0ae2040c325864d08c2068c33a898113b60f3c00780b5012b0a543eb4091840e1fcc3fa8b990fee2d94009809f01223a4c0218095165221ac5c185a91ff215bc2b8810302f2442c0d181fd026a0f2484840958656033c17840918026081c3f987f517321fdc5b28069012202548488177078a442c890826384261ae204ac7f300d21fdc5b287f51732081c0098091153a20344058adb019e0b9404a85750ade440c22d86af0d5a04a4095811d167e2c445ba826318622d4c0578fab18520c6e5d682dd8fca2e3a131c845100e2e0c2e1886710ba2e9c5d689db0fa60b1c1f88623106d02560fe8013108a201c0bc8dc3001a355c5c18d990a12145c2b8886710ba2e9c5d6809513b61f443f386e70b8502560a98151106e025420040cf83fa21141778c6302ee316c61591031aae145c09a8dc300ae054c0a8814d1706101442e90f1175a20dc04ac7c50d6102464038b29068e21ac17782f1170605dc0fe8dc3220501a63fa87f30fee3d8454e8b65173201a431880950122112c23185650ad6118422d8bd7220a2cfc55e86db00760c7413183ab02fe44748858b2907920b745c18645019e1fa479540cf8fe62dd4588831d00761b6c2cd808f146629e44f487f90fee35344c889971332266c469890b11d224bc465889f08ea11dc46084d30636027c05080bd189e03cc5a9818b0836033a18dc4d3021a04d41a985d1026e102c27b88a31266222411e84aa85bb166c43581910f3e35342f28997133224bc465847501e6106405085490abe2d4a131c56b220a2af418e845b167e00ec36d859b08c215945eb82f5186a07f46e18b291aae2e0c435819102f2353404f8a7b133102463f987f716ca025403486310fea2e647b08a9d05a20b748868abd04c6260406f90910ae230d40f281fd1b8615dc5948b8310d606440488c1316a60c6c00681790ca2027c5ba80a10bce3ddc2a6431b8c62193c28b8b751d92179c6ff879e84c71fcc3fa8b990fee2d9416e910d157a01a45198a791ec22a743fc840704c603340be831b167e166c36d84af20ba192c28b8b830d7207943f68b8f0fde1fa45a98bad10ba33ba257cb99221a2af401d86db0b36033418e8a7913d20a140fe82ed0d720c843bb9115222e2ca45d38ba1056221a46a689971332262447488cb0e661ebc71e80f10e6a237c0c588a2863701a4131817d0fe61fd45cc87f716ca0b748868abd0636192c00881fd05da1ae435a83210eee445488b86e116522e9c5d08b8f10d21cbc6c08987130a292c4ba8cdd1f6e10b620c84a1082d0c6e03487f70fe62d94131856702fa) (ReplayFast.packedGroup 6 0x63426c81a118da079484882130fd6121a063c0690fe62b6c3fb8b650fea2e6404b80c7153a0c542a38ba700da28cc53c89e9026a065c60985710aea147459f85770b3a18c455e86d51a9a00ec5c18991132e266429388fb11d224bc4b18e6f08ee199c3308409031a13640d08c6d05a60b5c70181e504ca028c17a88a304c606bc44441a1838a07247784197826a01a43f98adb0fee2d943fa8b99012e031c54e8315174e01b45198a7913d2033407081a11302101c0cb81e503fa07d46288abd007e13d420e86d7167e166c6278d4d007631b405580a3132e06fc0e28889111a24bc45189270a46113c23b419781c2031c54e8ba70d6a1ae488b825b007e065c6aa859f08621074514841720a6137c32284c684b7038435c911717421ad435d8d83181e1b8c1e28b3f171e364c8918d4c83431fcc3fa8b990fee2d94070813500d22b6c04b80c7153a0c545d3806d03f633fc35d81a10652303c3718b3f171e35345ed899083431fcc3fa8b990d72445c5d087770d76033456d8315174e29e44f487f716ca2af40d08dfd0376364c11b84f50a2e15b46aa85770b3a2cfc4078b83189e26444cb8527015625d44c4892f0f6a1c5c2688d7b04ce24a445341a18fe62af435d8adb062a2e9c53c87f5173227a40de819708d61b845c781e31e221cbc12d896712e22f9c4b489731206265c4c28fb705ae293c3d684f7015613347804197900e1fac385413580d21fcc56d87f716ca1fd45cc8097018e2a7418a8ba700da112c231846108b6260459f81fb0b361b544078991132e30dc497813519420bd455e80cd0ad200ec6278475014210642af87eb0fce17945c79093175904d61e383c517e640e2063c0d919060cac1b640978fe62e9c0368b53012e031c1eb80690fe62b6c3fa8b990fee2d9409a80d901c22a742c98197157a07d41948d83181e0f1481e8b3f1b261b8c231852d171d065e36b8164826b0f5c3f987f517321fdc5b2851d157a1b5c0b28a9d065643bc1788e41026a2c420b2c0690fe62b6c1898a790fea2e644f487f716ca02bc2c9880f1322266460e88fb119615342a78eed195a345c26c814904d22e3c45388a5124a235c0d08b3f189e32440b281970bee1f945d641a1971e11ac22d86e1085633fc2038980818f01b43f98a3314f201a456d87f5173227a43fb8b65011e037c28e8abd06261b5c0638a9d007e02bc2c9880f1322307447d854d0a9e030c7768cad1a2e3b1c26c814908322e0c1348b8f1146222420d8b3f08b61694370849a818f037c28e8623013e00540098e93065643bc6b780430a92040461581a0818728cc53c80c6812f1fcc5a98ba700da28cc53c806915b61fd45cc87f716ca02840618b830b16025c04780df0a3a2af418986d7101e264460e88fb018f15342a782d705aa17dc0a480510635025e05087f316a601b43fa8b990fee2d9403480c701920364749832b026e2cfc36a8527012e15d41b6c46112da260204bc7f30fee2d9406c90ef162203a42c583d7146629e40348adb0fea2e644f4863107b22af4189880f1322266460e88fb12c615342a78ec706da398c3338e670836228c46b8889032605940b1809687b30cac09dc0d921d903b623086b881871fcc5d3806d0fea2e643fb8b6500d20f6443a8bad0186135406340c39b5202845a98adb01be04ec28e8a9d01962af418a859302ba1b5c4078991183a3f745ba86450bbd01b63f987f517321fdc5b28069108a01b406180ed174e219c4348b8316520f661ec801301be04ec28e80cb00ae05540ad8623011610041e3800d2216192c890462383fa0f1484843d9818e032406c8e930b52069c02c815d0ade1a2c32582cc81db030c036880d101621143f987f517321fdc5b2806901da2eb4795885d17060f6406380c91d260cac0d38d1102b61014164804287b336a40508013002a037c09d80cb00b2015c0ad815d0a3a0f6422d86e717b9147619490ec87b3110459f8b5315b62af40ed8c29171e1b7463a86a50eaa13142f08b751e6a2c440e9c3bf06b904ee06f81d281db1fcc0618b5300da0284406880b00d22b6c3fa8b990fee2d9407685e502ba153406480cb1292037c48182d70fca2e3c0e48abd065e43b2076c7f301862d4c03680a1101a2024422806915b61fd45cc87f716ca03b455e8623106e0d940ad82d5019623fc7498be7167e3f0c16e40ed8fe6030c5a9806d108a1fd45cc87f716ca01a40fa86e9027603b44c0854921220cbc19480cb165205540ad886b106e2e0c35982130f71030e1ec87f301862e0c42e851c8c471cb43b28fc7171d174617882ed01c20f14608846320b90f6e0fa83290dd20f6a061c7f30fea2e643fb8b650186135606c81d39d260cac68890ed0085030e3fb87f316ca167403688450fea2e6403481d309aa07d419485d10a92360c178801302f60f14061800f02aa057432586848ba3005423080c30ada1ad402c815502ba192c37482cd0d15152617880df130113563f98a9d00d21fdc5b287f51732211403681d3167e2af401d859d01422034405880915b615242e886dd171e072416b8ead09aa23fc06688e512562f9c2b88e030d2e112c35482a70e5a392423b45d1957a16740508adb18ea174435987e70f1e2eb43f58b8f1bc63f1a2f4cf0901dd17460fe81fb18a2370c76845498fe62e9c42d851c83a7))))) (q (q (q (ReplayFast.packedGroup 6 0x23c07080df0d7244545d380910ada145c82e911717421ddc35a80d9012e01a440382ed068e2edc1118b8f1bfa33747db842d1301030e06f80e1061e0b9c81e86bb101e264447d80c3042615b2061c46308c203dc4c0408f812201a43f98adb012e2ca4187806d14661fd45cc89e90fee2d942b8856f08c6118422d8b3f011e0bc417a83ab02fe068406188ff11f223ec5f388a1122e26440cb880f1a9a163c2ca8a9d16a62e0c1978ff9157a2dd412e80bb130206bc00786b307920a6c58881bb06ce390c0de834f07c22e9c0898163022e1b740ca8b8f11aa404c444425d82ca1f9c0c18bad04b70dec1f041978d761aca061c7f70fe62d94048856f0fea2e642b88461011e0bd40bf83ab05e2116c59f846300d22b6c04b8b29061e01b440380f7221626041e4829501862c4448688d306ce333c626891705aa06f41f080a10306059454e8041068e353435d822e82cb0cbc021810281ef003c1e4829b162239140dd40c3875600341e48b1106ce0b545e0834e811f1fcc3fa8b990fee2d94048857108b62cfc230856f00d22b6c04b8b29061e01b440381fd03ea07ec6ab8dc3157a26040bf817917061b6c04782ef013e165440783470142264405d8c1d11f6030c5a9409180d21fcc56d809716520c3c03687f517321fdc5b288070aee0244230845b0ad22cfc0b28abd0db6203c4c88c3711f6096c0fe81fb1aae260412e82ef068e168c2d480f716a62e0c09481971621097606381771622392c04f425b8aee2b6c594830f08b62cfc55e86db101e264447d8c370ad2201c17882f5068e031c2d185a916222d4c5c181979c263f6418d41658fe61fd45cc87f716ca024422d8b3f08c215a42bb806915b6025c594830f00da29e44f4820703ea43b417a832f07562a740638b1106ce05941ef8ed907c22e0c0c5859d16a602bc16a88f9120223ec450889d13220d342a7880f04ba0a1c21186d5111d05961b3830f0fe6246448b88fd11a6333c16a834f069a06f4050810d046e027c0dd8980818f118c31283c9079640e2048c57700d21fcc56d809716520c3c03687f517321fdc5b280c7019a03640708567153a059455e81f5181e2edc35a86b9167e2e3c35d86e90eee445c4078ba71742265c048872f13122d4c3d6859d223105962bb830f0fee1fcc5b28165167e1b6c01d880f189e266405788cb16a603c42ce8191170505962bb87f30fea2e643fb8b651aaa16945a98b8314de3e245d688c511f632b416e40c78aee01a43f98adb012e2ca4187806d0fea2e643fb8b650aea031c5c78165167e16b46098a9d16a6065c55e8dff1845065e377819682cb1fcc3fa8b990aee031c5c78165157a1fdc5b2857503ea0bd4109c6b9034302d4109419783ea33fc35b821305e9059603487f315b6025c594830f00da1b3c407899112d21fdc5b28807040e07240d08c0503ca2d4c641834705e1031e3fb87f316ca15d4318857700d22b6c04b8b29061e01b45198a790fea2e644f4868d176e2af40638e93190616a459f8b5317061b6c4078991132e263c4cc8c1d186e23ec485898912c60ddc73a8e63114622ac4bd8165174e1b7463a8e690d622e843bb819704233d7435a419793d229e4455897b1146233c3188a3302c219445ba85e71a963a942e787531aa204620b2ce630db60ac42938d2519e63d1433385f70ea21df43bf8189115d031e3f987f517322edc55e87f716ca15d42bb806915b6025c594830f00da201c0638ba7068e1b5c407899711d2059459f86e118ba1ad428b90951eb9059654e8b29157a0d1c158803b0422079417840c78dba31d435a86b103ea3d741a39094812f05943f987f51732065c0fa8abd03ca01b404b80c70fee2d9435d86e70dba2cfc5c781a10aee166c2b880d91539068603487f315b6072418987f716ca203c6368991153a25a406c8c83180a2d4a0b2c0690fe62b6c3fa8b99032e07d455e831303f607f40f2806d012e031c1eb87f716ca201c63a8e6918a235bc07083c7153a00fc2b8857505de15dc6e181790ca22e0c5ba81a1013e260412d8b8f1bfe07240b28c6d16a6304c59f425b8fd6170c2198417093214e426341a18aee2b6c2ac893b16a6056c2f3835d1cca2c440e48fab0635065e0368097018e1fcc3fa8b990fee2d940a281970342075c3cb86b883431fcc3fa8b99018e1e5435c41978d721e543cb800e828b03841e382f4818f1fcc5198a7900d22b6c3fa8b9913d21fdc5b2846308c2116c59f81351b062af418986db018e174417a9091065603340708d9313022a7488a82c1035e32942cd8d4d054a1b746278991049e2e3c051896911f62e840e490130f3a1a5c4488144826b118c1e383c5207d031e3f987f517321fdc5b2845b167e1b6c0348adb062611842258a3314f227a40f281fd03f6355c35686af130235bc0478a9d0b36353401d8c6d1322265c88781bf038a072461b892f10e621f45c7847508ee2eb45c184d31b76228c3f5888908362d4a04bc06d00d21fcc56d87f517321fdc5b28ba7012e031c00980df0c46304c28e8b3f157a1b5409a910b1ade0f1c54e82f50b36079463681c90fd62e3a09ac0690fe62b6c55e8313174e1fdc5b287f51732037c6098b3f0daa004c2a3806d14f227a44039121190615c43188a9d0aee16746a6803b1706265c4cc8527125e258c23c86670cc2) (ReplayFast.packedGroup 6 0x3c1e48dfb131d2bb642487f8910f2e7c3978ba486ab19142f0888706aa20da572c3550bc129ee5d18b8b15722e74529c993164928a65c98b9113262c7a42dcbad171e2d4c6f1888a887b086c42d847f091e28a435186e10dee10f46af8a4f001e05fc527800f02f615cc4474a4f85460a6c392443d887a294c0bf8a4e8feb2e643fa8baa94a717740908a4f801e316c14d81ba9453005c22383a513fb016421e49e9957a2eb45c78b9916222e845948ba705621de41b58fea931f37a46b2496d90fa1f5a46ac645104d216e00b844100b2138421ec43d092305fc0bb85dc887b004c248421b843623544c7848f08fe10f442d84bf0e4602d42ed485b80f201ec1ea80131c1204c402b82590fde216c3778c9e90b7216c4b6499b96221fec5834999829e04c24c7c6a1131d265e378899090bb21a45d5885d1759264603487518ea22e524c7c0790436005c009844300b204c470448df86e2346a46ac01711aa237c258850d0a1e110424786e112db15b4413494b8d020fbc341493b820e04240aa80c892532de45838b1f15a23b64549492596162c8c56a8b7d1dd22a5a46fc21b11aa01e403d83d511be216c46f8079104e005c00985dd0262016422088e3891e11fc2b648df8d4601ec00b898b0dc207ec22081bb00b6096242ec85d17051d963b28b4691ab086c03c83a50026005c2238059092304c42f0421b8d42086c00b84910df61b9422184e11187216c2ed48c18ff62e12448c6991bba2b4c0e48ab48923086c460864f07b21244374880a89232244460821b0c9e191c28485170f3e1f9c03d80170922016c22186e7111d21a646188691751230e42388511701230610d8891002e176c25884430dce230229cc53916c1230600b84430186223a45ac31b214d224610d801711221bec378844491231a8400b821b074a111437385db0c9e223e40583d890d3212c5bf44918596220c3eb421b84361f84248485f8b0a20344058b83167e2e845cc8ddf1e7a35ca248c6a10921216e32788279016203e2918b64901b2d7c4008b928b0b2d8c4008b968a4720045cc44918436005c20c8447074a111402c805b09ce123c248847f0dd61c042c2852290171fec6be45858c8e193c7c985e106b216143f181e28b0b01ec2c2480390062e9c4258b7c8e6b2e0c5a9857916c916160dd8203077e0bac1728f5f0fba04242c287f70e6a20263fc8803979621845c147f9974e213459147338e662d9210dc6a10435168e2d18ba28fef2eb43e2c7fb172d1cd629c85d08e672e0c8138b528b472e745a785a316fd14e64008d7c8a5b1fec5c945239f2618ac28c421b802e382410d84b10bb21414221848f0a5a1a0434183ef0a4514b639a8e0906b20d5410d850d0bb2005c2588443024e0174247856d0a2212fc3f386bb0e661c1429c81cf05060a9c161852c8c6f2d8431b8b7e84371cd47048355024e0d642ed864f0a26145c3e2843b00ba1ccc38281cf0506086c0dd452d80d214b23e2c7030e1607bc35c4735802e0e94222847f0e691e7e1df8d7e8e6b176c2f0864f0c8e145c1ac83550e661cd441b8887077e156239ac7050e6a07443f847658bee2dda3a8c7fb17551cd60dd81ed1afd1cce39981b50d711cce0dd86db83f635fa36bcb530fe62d3a2c2c6d70db62a242c28b448db715e42bf8a8e8daf2d5c5a0858d151517465ab8b4116be2d742d1c5f7201d167e4018ae510022bb22cace47174a2ea44338b808b1f01a45d4456997a220a458a85f7163515660348af30a9320145b045398fde4142296cad7172a2e745c58ba317522c941bd87791fd5148e25880170a46204444045238fce1a84223451d89ce1102132c0691d6905263d787ad105620a4291814904ca180a26ac4f10e45134602e84b917bd131e392875913ca3e4483a4487853e0f4a23cc175013a039a227cb970be22daa216c05900b60e9a215c1c90616083a212c87d20e5108e326864b03af003c0eb441d90fa3c92205c4e709da1a2a204c3c508050f8e7048d5f0bc10f660348baa86ef1e443c9905c86db1f5c3e8829104de1bd4165431b90be2c944268baa862b14f4643430f93fa0f8a173c6e30d650b760898e228513116c87b40698fe61fe40348af684d30a7c0ff42678e623d02131cf110e5e3cfa12ec17906c6371c1398256849f00340fe9090842726a45e841a186e234bc0cbc8b9069d03de19582f28187167c82240978ad60bd2048c0d505e5023e230803880db164c2c78a8680d301a43f98adb0fea2e643fb8b65012e2ca41878091011e036407080df153a01b40f281fd03ea07ec6ab8c51157a00fc4c0856d0a2e193c32586b11be218c45ba8b830d761e7c14485e7167e2d4c01d840a80db023c3f987f517321fdc5b280d90122025c034880700da2cfc22d8c0f0ada1ae41a381a105d901b604787f30fea2e643fb8b6501be036454e80e1019a02440348adb012e2ca4187806d100e166c06180f708c6118482e898105da0d1c7ad8ba70daa203c4c88997133225a447d892f1196336c0cb86b3222e37f48468ba1037a35045c741978daa06bc225859b061e28cc53c89e90d52089c37182a5171e0934127842516222e841b3879d19ba3cc479740f78fe61fdc5b287f5173201a456d806d012e2ca4048808f01860c3c35a86bb101e26444b489750fe61fd45cc87f716ca)) (q (ReplayFast.packedGroup 6 0x2ed436f894e931b293c2ef85db1b4204c425f805721521c944c087f3131a1bc468e4a0986aa155c52780b5184e05fc6fa801114121bdc0bf8bb4984f0d542ab8a4f016a343c50486f7184e26ec6d0cda1001928267978fff0881155e81880b506aa282461887e10aae3b1c7218df500193b1e1ea8ec71ae5390e81880b506aa2824618903f091e10c476580751c86260281fcef50bc204c402b90aaa063293c1aa4a09874a12447ed8a091bea176a504c3a5141217827ffc05b21553f6e151872286ab1a841aa494b97d6252c2ed4fc7801a143c7fb4fbf8dba26427c5cd2517422eb45a98b3f174e2e647fa8b829eef15d42b685af09fd3d865888bad15b63bfc6974f4583ae253e3fd894e9e7b1e8481c4f359e122d4a257c4af175a2ea44278ba49d473a8c56d4f2f89c2104c2204ead8ade3ab42b64f2ba0c217720d0c1a1173a1cc45d14f25869e2c323fcc7f915da218c5944f09967e15ec5b24f0196121cc45854eff97421cc45d34ef1962e200458f4ae586ce0d3a2d1c0690b451f163fd8b1e86ab02d461887c507c604bc4a585db06aa0f041df8d7f0c9e26960eb87ff13490d561aa87c5016a0f8c097894b0bb61f9c6188ae507a63f44243807b052a01cc20884311afe191435c85590fc2220c3eb870295cb0f245724ea183ae390e3fe910695cb1f846b9864f04c9252e6af841300e91f161aa87e706aa02d45728e430fc21f145ed485f8dda217a3e2c7c51862252c7504ec9a0d62b02724cb33170e2ac45bb8e531711252e1e28ef11d951f163e2894b091e39224a5c5db1abe14144a547c5878a30c43e288271d8e123c2d087028f8b34943e28d730dd6392677a85da8f8b0f1461883ab1d8e35542d08ef50bba04343f78069161a2ea43e28ad69c8730c47648e4907aa38147214ec995ca30c472483d500f60a8c14a85590fae21e45ed4e4995ca0d5461880b5078a39247648ef11bbe35ca778c3c50c9e16845da4ec99d92209c765c64f002200345eb4ec98dca35cc327910b20ba15c2724c7e1186235cc1e28e4913213b1e2b7856d20ba3ab606f8ea588ba00e2724d10b1f152b961aa8c31016a0eac1e883cd05460a7c7218e4915ca1914750c7e11ae53a4635c882695cb01ec32a8ae51d221f843814e9188fe10c460680df00e52b963f083e30d7211fc5724e75961a37bc56b4e4986aa30c41e88e43052a0a8c03d8e490c8a377c1aa8c3107a20a8c14a8e4300f63924725c6451ae539262ac87d70fc2220a721c07b1abe176a716c41108c92b9608687030e161ae42088039013a44142c78d25144a06860348b0d03422b5a494c6e91321230e5cf8787172d1f1651281a08ab31234273853e86ab0e943e288c315ca20443e283a51186176c5728929092202d47168355077e21d42f0812f1c86004432785589c87111451a848f17ad0d562ed83551ae538b63e283a51186176c5728929092202d44388e2d1c7b35ec0084e2d874a111424785e1025e364e5eb8a3495cb2b9441b48c392521f141d28491016a38b44618e3d1c86364c008864f1afd391e3768fbe9b27364c2224e439c5a38f41d2849108321aec1df8e430022193c32387e31a4a40bc4fe88271c3e1ff42e886eb165a39162c48b569c870e9422286eb0e0217840978819006a3e7271ec3a50bb5230e4948e2d074a124437d86e5088a230c0084e2d874a12442ed8d7b176b003413249298f8a0a8c14f83c912510bfe17f8af305f22c9217fc2ff176938163228d7e8f8b1f147024bcb97962e8c4288b7c90cf2e9c5c18867175538161d284911c0a331c50485db1c47193c6bd8e098dd6209a702c3a50bc1380e2b68d72941300440068a09088d17463fe85d09bff2e3c5a98b3f175a2e9c6f8ca5f1705377e37288269af7193c6b94cd590e61f5a3e2c7c50fba0a7c1518cd49ae701a46b98baa9a831b9c4c847c5874a17846a08d7b0f89364e375898e9af70f1414f82a31253086c49444af895e2eac4248ba29333026c4cc49298d72263a3e2c3a50bc2176c03b8cc7091e043414f82a304361aec66a86eb0e0227a446a83cd00ee01ec1d586551a4a1f8c2b880eb01b21f143fd89289ae71ff45b04cd5843633526a6cba5164e21b45c045a38b462ea26a0c077198e1b9c37d8990901b34943228585101a21244074d2590062eb45d288551701347e5c68b9f1dfe2e9268dca25105533be66d8cdd8ff62d245598b85166a2b445bc865f1525336e5c78b53167e2eb45cc8de31fc22e0a66cc29f0546335635c8990999f377c5d64cc7888a112400a8a08993f12342738448990f139c3eb421b88fe104422240b5816a1f8410d4c83975a2e9442b8b2698db2c741bd8ace93fb2e3c56d8ba71652377c5de89c4843727f410d8c31001e0f245ed49fd843630c4007829b18b627f435181ba98bf20045b14929960e24a47658c70989f2bc44028b5e895f211c25747f597821fd2626c56508c930c60bf8c2782ee177a4feca4f016a1f844fe4c2385622c724f4c9e9078a263a4fec991054627f423f8dfa93fb086c6af801713fa110a443ca25110e2e32608c7ff15d52f767028baa97b70f645e0c069087b1ffc57940b58436005c21e80b50d462f04007812d02fe17746af84b904a6110439286e10de61e8a5e0c29f16b709340dd40b5887a086c00b83a5088a11fc2ed817f016a) (q (ReplayFast.packedGroup 6 0x1dec5784b5b96b6003a8b3c723049e1e8a8b0c6a1074904c609887dd22c144e689c80e4a2cb03644c74bd380f62f4a8b0c1310fc245828accd7f22b2458e0fe82ec93a32af456d89d116514586350813108321aec22286fb0dd645846928a570fee1fec5c98b85169230ac5df516182621a8422286eb2286209a52bcd25171e2eb45d38b5314ae2e0a8afcaf1154238d456f458590921612698c24f200234c28aec3711dd9456e36f8826a2b320741998f3a9e573cac2b748df8e82237a8abcb8515662c7c7098ad09c8b2ef434a45798af235724e8c74113a135364c287ae901320246a645818b022cb47228b40a2ab30ac5a45153974a17dc5be4c2b98562e5a8a8c82d184e2c0c5608d6915f1453e61391351581453606a905c9adb20b44148d6d0e622c2c6208b2282631a84098514b8c8a176a8a4cafb07622c4a8a3cc5120ba0bca8a2c7310f5d450e32288e2a283069483085dea27f027401a4e979d2e2c4289ecb0f160617dc57e513b960e0ec458f513982fa44e231bc637175544e60ba85dc844f3e5c1138400a00312fc800513785720a0a2c3d0dd037515f601a803718750d461a88b61169e15fc54c43518afa2d042c38a8884830d441a7828d048144d61bd8af89b9305446e4513383ee0bd2898d13115c5308e6118ab09bf740e46fd8a04a2630eb458a4c2b8bee2de2127c723053a1ca2098c24f185604c44c8512d839e06ea856cb0b1a722b52855c12b00e1414e3a08d2e82631bbc4c590531dea110c4dc8723215a01643cd8179026130ae1278c2b0e161c14247847f20a635cc4c5856d1826194482e91170e4a1ae41228e9aa0a7262c2a28447074a016c3948ed321ba42aa127cc2b016a44bc829912d225e0f8c835817908861c0c02c8de11ae6193c1278bdaa25b44b44dc512f8ab61512829cc2b0e1611fc2478705225e0f8c89881791ae61fbc609905320c2027402b803503c637f46fd5131a25a1c2a701c48f1c0544be22383a500b2178483085711ae5294e5c58a53157144b64718d72a25715c406f8bdaa25307ec5ed512795f20ecc56e5125833e3c32891c37106a139ee090812b1cf60172887c5db221e1782384cef50e121e3c3914e7b9cf601c288fc7fd16b9446617782ed006a07dc82e510f82f2266287fc797058225b282fc1fd05e930ae82f80b51a823bd4221844500b242b4830817912522f6c38482f503fa30ac6b950f796fe2a642c68b4e999f2e3c5d08bad199e2ef46ad448d891e123434050c18ffe2bd2839cb0507622c7282fc9b90dce11fc247856d111d26e677a844309da176a3c3cb0f07622c9a309c2c10fad04c600681308b2b181c2a245558c2620b46ad8d6c8873417c56640b58d4202d21aac3550f021dec5c8435597261e1c5cd40b5816a156c1aa8555087226e42088413002e165405a84ed0892327c37d86eb0c5641cc02b87dd0c5e43041e4898ea1830044854c6470a3141ce02e812702be347c4c7503f87960f247a245558d4202d427685950aaa0d5478984430dd6263c1e4903f104d3f3637886fb0885165635085949d8f0a6c14a82829a3f0f247e64595816a179420c86bb20e6347c30386110b2a155a21cc4130e52293c5dd83590bc605fc21c4d1f816a13b4224848f1d8e10444c88d731a3e15b2839c0b50ab641ca853c24b0e5141ce05a84ed20e33504224506b8dde2642829cd551826193c82e49b982fe26e2763c0b50ab63b1a81fc3cb0ada193c818c00f1d953b1e05a8ec70a893ffe3928729097e1e8a7edc17b20b90d5635083549bef174c39185170f4515562aa8df69e031ff457f4ec784ca3262721cb0d1a722b5a711ce231c862df442b8b1a9c87215442c8b229c472e0c5d3886d165137d655e8adb1dda2a72427c853109e2c8a6d0c60d00b9347e0bf864f18b6004415186b89a3b3474780882899071fe46414d1d9a722b546a28ad299b3316c35c43d580f20f524cbc6dd132d15f62c9857d151530365a68b4510da2c524f4cab917462b5c1338b248873145c0084355887202d41aa85d31fb605fc4f48607181a19544c5882693d3151400b8df500210d5660680b513d20d52618c17b02ee027c0384c2786e20dac5614613960a310458e435589da112477a84430c26178c00a8354981b10e405a84ed1e26309c0bf85d30c9e3f6c008905d088e30342214c27816a13b47898c27091e15b2613c4ed089215542b64439816a156c21c455780d2155a04ac2a3012928a65148b8110b22c9a514c84d10962c6a504c5551c0527a67048d7287ab01ec1ea4491910e12424dcc07902ee357c2f1455797162ea45df8ba2887302d41d2821b0a8a005421c85570bc61f740bf8cd91c7926361638cd48aaf02d427684490a8a086c20c855702fe26347118010931b1aec66c86fb0e021bac4f4898f0ff60f145598a291709155e05a84ed04361124247856d1c12380a248c969186e20a468f443982a60d560bb8130816b1a8405a42658dc2264205ac265186210e42ab90311f8e0d5405a898d091e10c42488fc717ad263677a85e106b21ca22abc43906aa02d46878beb0bb600d401c8ef5091e15cc248c9b90ffa2602132c43906aa02d41d284911fee176c2ab87230a2e0044222807504ca253e37d86eb0f45155e1518bbb00e510e62ab8a09087202d46188355149e26346fa800d1302) (ReplayFast.packedGroup 6 0x5242098ed30bc2049c05a84431bbe193c00888110fc612341d4835a888715640d086e50df61bc40a484130436168c7698c9f016a21e432e864f00220b0440c87d71eba110a32ec80b19b5168e3f081a08ab3252c0d045398af615fc543443d96662d1c2c88a908343052420981a10bb510c6164832907f5084e3e586828343052420982130342086c3f386a10fd23b4c2f08cc71a821aec36b89910dde01a45ce8b8b15722e8c56b8d7317b6033c7498a98834310c40d0422780d2168c59d8b4f0b122dfa0d0c14908261784109821b021a3b4c05a84190cba10f411381a120d60f640348a7a834310642c786bb0e061c2c29c806917b62c34592910d034114e64e18bdc844f00546f0814d00ae270420882270e0a1c2c6b991430a71089e725887f044d10f620c80b50292084c2098ed30436178400a89c11bc2053432e843d00ae10444c886e91c96220c4cf807b0f2e15644dc443d90a23e5c17b86bb13221ba41ec8069161a2ea45ce8b8b157210f439b83210d2a437c56b485190fa191c20082c10021197600a84130bc2378476989c1021a10447df89910dc619741ec87ed00d2163c5868b2503430ec40d0465d8bc2053402b8d73229614e643f84011f4e43c435c4213829210442098ed304261a843f38c9f0cba211441b8393071614e4427c84f17562e8c42b8b24909f213c88945398f7a14e437489808a7314e43dec7bd17562c9442c8b7e8f7b1ef4429885116351ef65c1886b165114e63228539101e214c778465d8292104c10987e70d42086c32e842f0f7a1b5c7258069173a2eac5c58b3b17462dfc643c72f17671dec7f849fd84ae20ce14c829d0d711ef60a4865d00b6104c10986a10fce327c10d8ed30822005c05a89910f7a38f43cb86b9052620cc3eb49bb958e0724554498190e226ea3dec8370f7a3eec35c465d8292104c2f0812704263b4c05a805d072626041ad443595a62d2c5908b7b1f122a52109c2130863392c42e42138292104c10d85e1024e3b4c05a843513221a841098431085e1c2c3f8910d17b510c63508d7b002202d402e82430fe23e441ad421388321a842c78887016a1aec218870b00d22f6c5c58025221a1a5432e8b2517ce084a4e1d10d13f91f361c38613848644da21ac1490826086c76985e10c2626443e68435070a270a21ac6dd086a436c4e1ce4b11051f364c886e90dce1b743e687bd024e104400b80b513860d6c5d9805b04ae0a6435c43b395e60ecc5924bb38fde11224e1c435002e077c02e82831303090c71e46138292104c10d85e1024e3b4c20880b513221ba430989811f220e341c284e7137726ec4cf430797660c141838aa4933f0044165880c93030d6c4c0848d852212324c0c0171302095a309c9910dd2052420985e11da63efc09380b5133e35ec00887971386016c27386130751270e4c8814908263b4c2f081271f7e1ba405a899f1af600443cb835700ba09e415281fd17b5267e00b81df133e017421ac4350fe126ee3cb89b98fae0a4c35c499f93020aec246828293030044406826f06b5203628485170fad1c263ff8aee891b090c14e8c8700b9086e7699001049e00420a4c21b029221143ee87090bb613847e68d25091a1a8477a4709843605243ee89b9101a1c2410d49658ff62de24a5c6e511a9052610d87dd0291110e176898e87c723045c741498436052422183651372106435d86a104470f8c3fb87fb172237745c241498886086c09880b50fba05244a590d1044505267358ed30e1205246d2835b049a003c28985170c9e3a420a4ce6b1fee106435d85c512ca006c489899f003226043bd87311376271c6b586eb0dda45cc5f3896912b624e42a389a9130a394c0a449bb9fee3fb44c047098de21bec3f0844488871c2409884430d42086c3f083a48e1304c405a87091b8243aa384c0b50262367410d87091fee271c4dcc7e122e51c262ec835c8abb3e4c2ec9160888717841ab872887c72e3c5d08ddd1759086e10d89908447176c2ef84e1024e017210dc131016a086c4c58f9b0d420f8c1118253001e10ee096836287c71b9c374870884471a8409882230dde3bd47fb89ba8447086c35081311f361c2c247847f044626ec0978ff71f8e0e940be855d013d088e5f5856d1385086e350813104461b9c4dc8ef51da6086c3748ff71376110c02d81e322f5088e3508131016a45f41f1812d025e26ec21d86ef137207bc8948b5b044636145ed51298a26145c35c443b87c6049c385843b00ba091c1ad827d225245e28bec6a10262086c2238445074a016c3778ff71da6176c0f189bb22f735ec5adcb5b03f2003a8bcc247037545de4248ba0a2eb2e4c4248b98a2e71b7c3758444a2e301cc03a80711e7945be5d2877b1759374e43e8dd2a2a7454c5a6516d86f636da8b0c25306c5086e3f7821a90132c7439b8b208437086c35085448437086c24786a10889086e3f1821a85bf221c40482df0d2a2f9c4b489a9130a346c55d8b97174a2e7c59387791b0135362fb8b4a85bf20244438b85171a2e245588b1d170e1d943bc82b10922353210dc6a10436111409880b522c23fdc4c886e713763e4c8b68d730ada193c16f516d80f201dc09687a106c606e435c42df801e07e41268b5b05be0d6a6eecddd177a33aa8b5c00f03ee2d6a615cb9316922e44615900ea2d3)))) (q (q (ReplayFast.packedGroup 6 0x436c864479d8f3a2ef40b54dad8bf61d2c41443738e9a0dcc4154da1905234bc89e4245848a1c926cdc33b034e10126bdcb0718822c7a6b5c4b91f25353642f8ebf0019350609385e299fb04bc42f8c3d06c61944128800c998f0f2c1e48850993f003475b4c1f8f260b041e08c1f08013166125805c8a03274c87542ad855a1402155c383055530ae1388cfc885310a43a5869497db0e2c41b4bdd82da2f2e0a681a89793072480a459b81be114c01c406d80da2a242cd8b2a976744741774a7b8a760172531cff9155d295e30085ff11450346068803494a73ecc52981f71ffd294e0dc8fb294530dc41a64a0986260c7453f49c3a1b6074a4e0c2f505da0cac89c49b9870e09d41ad43b387662eaa4cfc94b167926062ec841700e5252e59585f71661238e1e583c9001d235626084170e4614548b3486b9f26094c0dd84bf0e4a0a843d148678bbe176c09384b500b9217e0978beb1e8e0d742f190c30cde057c271862e800f3d1c003485b979201d2429c3871b4a45e2003c00706b921460068eb48d43293c6d6466f8c123682308ca4f0ba71e4c8254585802241747c7455b897e1e4439140f7877e03da2acc3c10ab1155e25d801084cb016c83341e785f6079c531414984fa0ea2098c5e3025e091c121803908ba123a05ac14909da099405a855b026112464d389a91496262434a8e48891f004409685e2816b052427686a11e2602d450486a1029213b478980b51c061122132c0b504ca052427686a10922112223fcb2506f62b5a1c9cde51d2d0ae65a2852716550a0e33d8400844f2e845698f9f1641088e01c80350ae504c636f86eb089102d60a484ed026221441138223108a02d4141860b0c1a19bc641805d0d42111c16f82b921150a0e3ee8d24844f1bc437d8448844704c40a485d50ba613b405a84190d76089c14186450c9e19444288557091e11fc37b86eb0ae241748b383930fba088a1c9c5850726274a2c2c62f02be0d722abc8510506193c3228131044e05242e984ed0832112436f91670fba217a209d0db06bd0a0e098814909da155c30882830825155e1138131029213b4141855717a6214422486eb1bee1612428c7e102612076200881d07f5155e1418131029213b430384139c121122141d15b0261089e098814909da1bc437d87e1089105a60e48f64826305a46b98149044e274c09886a308260994208801709da1064350844913221bbc4198069173a2e8c5d58a5313ae0ae414187e903bd10ce5e5886687270e4c5f6422784ca05a409881490bca106435d8e4b082612bc2ab84190866089a209c14909da09947df907084cb156c0a441a19e86269a0b4c1310292174c12786a31ae504c60a480b5026213b40b4844704ca11020b4c5d51e8e430a0a4c149082606843ee81690bb51246471882688870ccc89c421b89222b620b4c16908860524209821b0342106435d88510fc2214c692886b10b61bac111ca5704461f8c3fb87fb160e0dc45684705910e1c145d2486b883210cc42fc6df1f1634943fb87fb1c662de45a485891855214e3f088510826214c42d86eb11a9216e03b8cc70bc1214e322915a90a30b7c3f086a30b0b456c7048419205e34942c246a38c9e194400845d18a2e1e8216fc6470c9200420b4c44302d2349416f4491967a2d4455d8b8d1702197c54d42df892205a40a484130bc2049c76984430436068405a85d10fc21a8416f86ed131e0cc482642df80f619547af8411002a106435d86a3085e1bac02e82df04860d941ad46a38892010c02d881710321f8c2b880c90752042c1ad80e305320bb22e8c4131da6106435d80110c9e1a842e8870110bd17462098ed30022193c2f081270fc23d7c00b80151afe205c40c87e305de0bb406491390402042c2d1c6eb008512460b48149082617840938ed3088618c410d81a1016a106435d85a30ba201ec351865509221bb419e82bd04460d94309c81107f912463518411002e005420c86bb102e204440c87e30ae21b5c06481df06ca436c309842f1bfe458c021888709fe042c0c184910e0a30447228d1a8f972ba42fb8ae28e0b2e7c59e8b51171a2ecc5c0465d9a9a2dea248cb39169a454c5be8589092231622e8c4190d76004432785d10e021be442f45d1802e10646bf832d05da1a84100902f0dd616166ff85810ba105a60a484130bc2049c76984430436068400a80b50c8e19140088705108a320c32e86ed067a0af44078403034e28c40b48585189d19764228c830f961f843518c9f002e106435d81df0cba10bc4288b531e6a2b6c42d8817015e1a2c0d38a9c90a3320c35188450fc2327c4038015102e206434581a71462318c627884916c6201481a47cb870a0cdc36b47058292104c76986470022086c05a81a10c8a178409384430e0a1f842098ed30c8e004432285e1024e456c64f881722b2209a382c4190d7621ec35187050dda0cf415e8d9b04451c163f086a3193e21ec00b8015102e1f8c34581df034e184c381ca3120be35fa36bc35b05220ff229ccb37156a2d745698b4b152a14e400546138d46106435d8707044610bc1b286128d471a8c21b865da1b6184e309805c8ab30b0420044438292104c22181a10df61bc400a85a3089201646f085e0888706843ee8442891b28a45d68b8310ca2ca2221c1a10de21bec2d1844900b6) (q (ReplayFast.packedGroup 6 0xc9a248cc8f092119fe43e867e9a9b04bc6a64fa380fa3e8a36bc3c10dad097603b825c819f1b3406747218e4241da836c87920d90136129804c9deb004477a400b8b22002a0b2c16502090abe43182ae9f1316347c4502190964082319c5e70c65097e43e825e9feb21847fa4e49864a3922835c6a720d526363b6898c9f8f3f1c5f54e5b8b52396a456c53d1159355e0fe8d5687270d241c9431587ae0c5217fc2d105fd31362898c4ca14301ec8504f7f85023dfa89cc08101060f9289bc7550ab509060498240818b1f74062511da2922cc45898ac51dd22a1a889cb7917262e447f88b34829715bc0a585748b3716ac2b7859b0ad941c658d8b211fe22c4a492c3b11249400e54e8adb1dd22ca24a3c94715b53fc63978ff09f4f1f6c6e7853e9cff2b8c55f8ae91cfe2a02062c7df01893e3e4258b109de32d144258b5299cb33945a947879b1e33947788787161d3bc66728dcd8ff6416a672cb2915b6444c5d64bcb9eba08ca2bcc5bd1b99115e57b859f15390f8e2dd83278682208218aca15060629fa111c9a722a107de0ac8180818b1fdc0628579104e169c0fb887b029e20820fbc99b07c6209c0628f8f104e0c540fb8b9316922c7c3a0886306d633944d388fd131e3a9c5498cbb01d507de41380c52106114c22b85a70ade0c542bc898f1d4e0c9c06f80e104463d1488c87e303ee0a5414d89d1046644b4242866f0d062f2c2ef4c6590f616ec19f88208b3f0dc417e8f508b2b3914672432786620c9c4e84315818a21dc6328315065a41b47c7859e862b319406288770af2209c2d3856f1f1e14f418a86890d0205640b781a8862b21dc29e83150d0203ec7ab849d0822165233fc2c9046608d40da90bf03c2101413f867e98cb03142bc88771f4e208250ac2f905fa2a12506cb47158e2d345068aa8818b1dcc0628d25142a2e5c5a491551de2269c4a187e315a2209c4c78e59200528560628d25104e1fdc4c787fb0fc63ed47538b53174e2b6c54e85f71cb2319450a4cdd8b7a00f48289055093d0316062877396f21fec5c140c5818a1f8c4138773172e2d2458f8ad114de41c23b9c8270fc603143fb898f0ff63a9c5a98b291f2e2b6a062c0c5029f0cb44c740c599ba209c2bc8879104216ac2ef85db18be28e42ba80e120c2016402b8dc9078a417425f85110a0a1dcc3e8409b8136053c0624cdd8bca33744228879104e1fdc4c78ea70fc645444d3894320b61fec5a98b83153a396456d4cdd8fc603ac66e88270fee263c753905b0ff62d4c594911397063e5e5378a9c99bb03ac3f18579104e263c753832d104243c42d582c919ba2d4c5c18f97171d35ee2468b07172e2e645bc8b1f22762a4c6bd8fe51d7543c686f90f10c5d437e27890dea1e3057c0ac8404a1bf13a43ed50d19b520402845c6c7156115e64c887dd0af124964928b4ca003037c7ce4f97967e2af432f8a9c9edb2c745828acf171e2d1c5bb8a9107623ba26becadb167e3dd455e4cc39706267e3ff8ae88af326443f0899f169240045688f6d0af2267c5cb91751322330c5c286f71f1e35f2661c99f172e2c1c2bc8b9313221aec3a08d2f134e292c7cb870119862cd27cbcb930e8234bc4d38a4b1f2d3db64cf8b07172e400456883710af245d45a48b931322455469c89a71496250c47e8f6d170a1be455988271dda41c64c790039d4e2a4a7b6cb790d761d047b68ad11f2f34845594f6d8e022cd42138589200537c682e800d1275267e4c887df13221f844c890710e023e5c4c890710e0215e44cf88171ed9317e2ef85db14723dda4cfd08b18be267c8a987fb0eca37c45a949d18ff61fdc5d38b1113a22e3a861cba50f022eb2859cb0f16a22eb43c3cb8115362c9c56c87871dd1424e2788774a117317c69287fb174e2d4c5c79075967e42745b2494796a62d944a38a9ca0e3263c800857913221aec3fb87fb104e2e9c5a98b8f157a2b6c753874119662a72835c3550ef22e82833c4df05993e2e3fd8f8a9fff109c59f4eb590c63392378c00d1d6915e64c886fb1ffe15e44c886f117321bf437d9001104e3e3c7b685af19b915e64c886fb0af23ffe7ff88268af3264437d8f9713221bc43fd8b8f0df62cfc5a98427175a2c4437e8abd0d762e0c2fb900115b60dc40e4865f1a2615e454e82fb16ca3a9c57b50018fc626427ffc5a11ed93fde1858d129edb3db42b74fed9c8a42d27e6c1bd20293eee4268b1c9123109c4484fa78b4e209a7cbc8271f1f169c62a8f6d8ada28e47af4f6584ee09f42004f5f8bb642cc2f143ad875a3ba2028c0b100a1065e1b58ce5075a065a478c51109890a1e1ef83e1050e058c478491d8a2a144420b8074813b027448e85e309c6177a79cc4bf13d93c4e0b8817b02113bd6006800f1eda2532778cb93170a455484944d58972135275fc4e30bc53ade4f2855a9d6b003c008894c9d2319745cf45558aaa44f43b2865d0e6e339458a90b5163539ce0d28686984f309c4154e6b81a600d2028c0a900a116661b288368b2716642c98b449ca7092c80b4e4b825e01d2724ce4d187e3904327865118b525665108a77138d181602589590c0938f630485370d0135ae3ac8d6a9c670a443eb4e0982fe39ca701d075024e379614d835c9bc3004479c4ddfa1b60f042004c7d87560ec41dc8b2515e6275c1948c7c9b83) (ReplayFast.packedGroup 6 0x369e3f187df0fba086c075837b2016269c525905b217239245578b7b16ee1cdc6d34e498a82392285cc7e301d63c6454489bb132939262fb8a6f1c913a963f187dd104e3a9432786510ba640c4351800f001a206c8c645d38792174a837c7db0fa20a5c16550598ffe2b82701c7fb1525156e4138e030ab53f8639b8ad29c07052c4c74cdb9c0641142b7917520b9052e2d583311cf2052c826904518f3038482e455b8fc607ac3ee8c79175a2e0c5a987df171e2e6459f8fe10e5a336c4138ea50c22156c32881d698f331e44c7500b905a20ac74887370ec940067bb85e29d972c6c5898b1d20162c82752ce03200131e64138c790fba03ac3fd8b4916f22c7c7658a92829739e41988d070aea052c17781ed0bc60f2c62d812f1d4939e6198904d1cf240c2800cd4122ea1612765ca6f172d39e6198904d231539265438a9521722a4263cc33118f23b2a4e8c1bd045d15062a08b2b0b1a2a1a2a0c5890b2e2a22110c56d0ade28e411044e7893a126c273854083d707ac4c7493b96062d1458d8a8f159a0d9c65d4327864e1f74442448ba23a2bea0c7cb7716fa2cc47c08b7a81130d9c2c4891912c239e41ef8e63031e02220f5c1eb104e1f744428e4920021f8c3fb848b20b61f7c4e8448b8b560364199893b0ae2122c4105001904e41642d787dd0fc6400282cce4900861f7441387e3127640066728dcd9b9a1fda724c7dd110a209c0f580c50ca2193c71183310fbe3e2c7a28d3103e20bc406c804105da0a6c14a82a3149e1cac115827f0bb22fba621cc43181524ee72480d90666400449d4c4398b6310a7cbc5e320de177a0f5c98f03d61f744428e23104e1f8c3ef8d8f1a623e2c7ce905917322ca45c78ba7157a2e847cb8adaa0b30d5446091130ff64162889cb9f15b22c9c5d2826315753e2e1988d9e9a63363c6ff8d311f160d54889518b8c9e19442b38c511a0d40c63278651206141361e4904ca3131cbc6c05071957a2e847cbcbd504c5317e55f8aef15be2bc41318aa094a72c8c8388b1c8f4707643524721825e3e7406f83c9013e0d740ad80ca8d4315b42b7809d0a1a178a110c4ff0bc507ae3f181eb0fbe462c41188270f4616ac3508221138e1c844c748d584fa078a390c8270b5646448bf8f970ade41142ed85df01c21c8482e47a383d61f7c8c58823104e462446a9195138e206c3d1864f0ca2263c47191188f47209c529886b0f46078c1328c5e94a745fc2ef85db025a12fc39085848f47094c5298f930e4a0bb425f82a30f454656413918b2312208c67e812f187a206c8cf898ea3131f7c0f5918b1046209c1109199232a45fc4c784eb1f2f193c328916b0abb09fc0f144eb8ada28e42ed42218fbe462c46a8826840b0ccc4c741eba316208c44287df104e08142d583271b3e0cc446a86a117ae094c7cb864f0ca2003c0f5912d037615743ba84eb09de08822aeca4f0ab93e5e2b7904522ea038a350ccfd025e30f43508651232e0032350c12f187a15bc5f591751bb245fc350905c9bd73e5c5944205a3161f7c41188272312010446a82051bd6206c40b898f12b207b41e490fc9bd7004c413919522fe468462f864f0ca2119c6f551a184a60cc44ac81ed11c644b432790ea840b271c8cc8cfd025e30f440d8817233e081403e90bf202d467e06f83c90796314417848d59046130446a917f1a1e1784351812704a21cac151919d86b6466e14083a8a333271c67e812f187a119c2b685710ca241748cbc251149e405c8c9c28117dd46268c588230fbe209c2d783412326462463c898ea32b094c7c98725097e28e43d182a30aba15b263cc0d918f1464e26088d522fe343c2f08ed30d4636a40d681050ad627c427784489d9716bc7538e4107923b2a8c8c82711aa4644129886b1f261c940f184bf0f4609f435051918b56271c2cd8ecb079233f27cecea701b20ccc720864f11c63e728c7cc5b05e1463601a803705e1462e3ee87f6a3132f5c069812f0ae230f42334ff5a312429a6c5c40307fa055c0d54d6b970a2c745588b8d170e1b1415887791b1534c65c48b8516ee2e345998ff5170d131e1298d31098e1e44007812d06c235ac7c84df7a1822eb2698c79304a2131a5f7c77521262fba46ac4c11a6223541278df720a146262eb835ea30f3d1c12b4f979f2e2eb271dc37b1c7511e623c8106a30b049c1b1418d831a198a79fcf3f1b4d460e260848ea3031304395517f84ca424a8becdc71e8e412404f517b96a61cd45c185f71d2a29e4519894311fa1ccc02882d29a8312fc6a08eb69c0718443ad89e521d6376470141ad835a055c701517580ee04b42ef85e309c63764132862f06c205746a69173098a005c12b51738982094c03840998b760262102c23504620a4c1024d91867a36427a5c5b71e9511a601f84688cff0cf433f8496a2db2ca465d8a9c98f721dc37d853d18f5459e58e8cbb152136c643c833d0592374432a817f1b61456e3ec91599a521f4a7e2c33f0b7a3f128a5cf49153945264028af6a2770034008913aa2870034008800f12b544ee00789b6a0ef09e43eb48db9146229c44488db01520b5416c830b039933b60588cec9f0f3be47c34fa39f460782800c013200141ae431916c9d971944765425d82fe0972770c8571dc1406e426901a97ab1e9c835438f871e2f52193c7010b7a))) (q (ReplayFast.packedGroup 6 0x1f7c03e87dd0fc63a341bb82651bb20d6c12b81b90262206471e4e8d8fc61f74746437793160ddc8bf4e8d8fbe01f442989590ede155c2228beb00ea3a3487a850d09e61774093805d048e0d6c0a486db22f13a36221807c8aaf01ec03c85570bb538f61768d7e9bf71b6c0984d0780ea110e2218d7e94732d4c59f8adb157a2a740058b8e888707ec68083cf05da1444221495997d61e646878be100e9214e3ef807d0fba1f8c42f917512b21bac429917f1bb208441ad8f3d1122093475749598fba1f8c8ba87df00fa214c8bf8dd912b20d6c79e8299053a28e435948538fba1f8c8ba8007024e217c03e88530bb63cf46bd835b02922d6c8b88415112228e640c91631afd084642f895b1f36004400780390421256642f87df1c4601f44ad8f9b1187004431548918d6a1ac415087a090d71bb40f986b490a7217c3ef8e2300fa256c687862b0dd6084401c882f97c21e6c0074211842237ea315c58108ca37ec3cd800f2276450c6f090430de23fbc00c459b8f42391a2c2c77b1695145674e8b8288771acc0fc81b90876431222ec6eb1d1a07ec22e44eb8d7237ec0dc843a88bb0f3c17687a106663fca1bbc61521ae274c30b876104963fd2113cd47166d088635a8f5d0d610316376846517fa03120a5c5110a1a1ac2098c6b30a2a1ad2062c465006e1ad203ec14f00fa209c32280c480fb1f7c3f187dd029e209c32285a7210615bc1bb814b10f604c4822906d1c7a41741e0807c826319142b7837709d628e4304866f21b604c41ad83bf078208842c281a70a0e1a220a5c827029e169c3228227208a15bc0a5898e86ef04b40bd800682971f8c3ee859b02960384471916b13be3a941ad4227931e053c4138645210628e42f1812d0b4e13ac33781310c1a17942b787df0fc603ac3ee8ea70352117443b83770d1214d42c289c707920d6c1b287f7044e2c545a990b9134e3e7a113c227167e2ca45c78ff71579089e6468227134e292c460889109cf1fec59a445d829e209c32290831472178c09685a709d619bc09885e50ade1f7c3f180eb0fba320c6c7845d207e2fcc1758ead13da06ec8968887037a323443588c31052314c460445d8fba320c32290831472178c09685a709d619bc09885e50fbe1f8c075835b10a60d9444387f7105e269c525845d191a139c4488f43154d117619889c708ba256203ed0db000e217c683835b025a049c315876f00f9341e2348dc0938f271c6834d5d8af63572683d05d1a0d336e43b86fd07c5271e198904c91872e645d38b2920e22e3a435c88719062eb44618ecc90a711a4003885f024e432466d919b029221ac4e3446980b61824875437786ee2794393445190f616dc6c88c6508d101f603e805d10a61f344e384511e893b365cb8b8d174a2c9c56c8f3f1575114629884510aae42a2765c64912b53a964ef8e79a30a0522646cc8d1cf22cca29cc539170d19fe43b86fd0cfe0f8c0204e79a1162e12113c227106220b439b8fba9c932d445c68b3d15b22aec0058a9a9bcf37e464f86f1228644ec0058a409bcb0b2c137827906b5377613f81e09b9b19bc4334bf796ba2c5c5648b5917ee2d8a6c5d14916c918463aa86109af72fac126824310ce01ca04cc33f034e02626bbc24b1aee1ca2683c3311a0e316c1774d6b90f6069c2dd86849a630cfc0d385bb020933be33790ea99b71304687866f1efe429a5e5cde715ed29a617c8cc892b7174c096885f22c201c22e9c07700f2460a273c8871ad62e2210dc07922e9053e41381eb0436031432786510ba6256c0a78f45131e16ac2ad83c505de0bb42b581f1052600fc27388111b15174e413821b018a194432781eb0ba6256e4ad898e944721e419e849705921bf42d7915b00822f2a4adc879065a156c4ad89dd98a2446a2e9c7df0fba209c10d80c50ca2193c0f5814f1e8a174c4c783c514420bb488c8299054246024cec0af05b1256e16083c51b1522c64ee8a2314d222c24aac9d5143629844584951807200d42ba49399b2616bc4db893912b625344ce89510cbe255210dc21b131d1e1e56c8af515361c8617e8d168ba73494698457d80f201dc0968071091e095c271841284371f8c0f583bf0fba209c1968c6301c228841768e410fbe086c327856b228e3d7488c82930532412c1ad836321b617646cc8417080610bc42288791a61086e10d81eb077e1f743ef832d104e390463180e10ba60bb42be8cee8ba716ac2cd90451d9a003a2becdc100b612e487584f11f263eca24dce031539086e41381eb065a318c07083bf14420bb473c904d14ee31442be84bb08ba178c2ed81270fba18bc27484ed09e214644f8862b10f20b2437e87da83d7263c3ee87e3104e07ac06286510c9e126c2ad8ce50ff6086a2adc0d90666463c720449b8fba12343f1882703d60314328864f0662126c0f882f101b21e1a24dc3d1228d114e15f81f10465086e58f8ab31526455418b8d7a83d7263c3ee848d0fbe1f8c07581eb04361bec41385ab0ab63e7401f85d319b640c41e487211bca114c24d84191b9a2e645948abd175a2e845c7837b1bb937968208bd70ad644ca66dc7df0fc61f742d5859b208a45d4471916b00fa41e40f145d38ba640c466d4ddd8d8237726d3cde506c1086e4c787dd091a1f7c3f1855b03d6209c7ce821b1d4a369c58a8ecb163d) (q (ReplayFast.packedGroup 6 0x1f742348cef0fc60b3402b83eb0aba03241f684370f36445c6988de68abb2fac729800d1efe3e6a21bc3ed0eee1e6c52090431362004464f8ef51e8200621f6ca05098228021f5ccef00ae1f8c3ee80770ba63b2c0388d4d02e2032c40885bb0d110dde07387dd00fa11a467787e300ae0fac03b85d31d9601c46a6817b0786032c1bb85af18a90fae3c3885f042200dc3af84c100221e6c500437780fa039c3ee84690fc633bc02b8d7f06ee1e1c108919b21910dde1e58eca843704bc2ae8bea81cf01f410d86e506ee20740098017194a10dc03c879518ea04c464286b103de07ec0dc90f500860f4c07387e310f21f641f683eb07ce20841b090d10b7d214e02c8dd6903b01f410d86e5086e1e540a586b10bc6117c725443784361f741bb807d0dca20721acc4bf10a5086e1bb8867077e1f7421b821b20aa230c40b83590a1a15b46bf435980fa1bb43ef83590d5a1aac28c48c380fa052c2f18d7f08c63dda433c7dd086e086c03d807906ee01f41e981fb0c5604c437686df06b1214e3cc8c0086b31f8c2ed85e304ca0d64539462b8a2214346804437843601ec1bb807d10a60efc21b8511029613ae2868e46886f086c03e87dd0c56176c2f18265024e04bc02e807509d610dc22f84168c5701f43ef862a90a701f41bb821b0fba1f8c03d807907a61f7c31584eb025e2fac1328dd91a3d18ae4c584bf22fe176a2aecebf1a85086e1bb821b0aba0f0c1e0800e8abb1f7403e88530dbe1bb410d855d002e01f43f1862b16b6078c02d826519f5157603e88530dbe1bb410d87dd00fa1f8c315800f16b615747cd485386ee1f7403e881d8f0e0f0c315c7e322e9086e1bb807d04360f0c1e087870c563cf210dc07d043618ac1bb857d103a04b40978f3d18b60f2435c808f1afd207603e87e306ee086c315857d0fba178c2ef84e304ca37642628d1f082a110c2cd462b80fa1bac36f87dd06ee2074096812f06b218ac687917f17b118ae692862a903b01f437586df0fba34941bb85e30bbe138c260917f0c5e293c0ae8d4d00e218ae4a8862a84371f741bb807d0f0e1f8c10d47878442316c5f986b28afb0a8c3d0445da2d2317a221c29f0d710dde03e83770dca117463a844288bb0ddc3ee885f00fa1b9422e879502621ac422f86db00e9117603e86e50887110c3c388790fba217c03e86e508ba00dc2ab82650afa0884008845505821e5c8ad444380fa1b942218787994a003c096800688871f7442f807d0dca117401b85570886105424785e30f2e049c359862f052613c427487d4806f00dc01c86b48aaf176c2ef812d0442105401c445d90be08443c789e5140a049c61744438fba099403e86e50d6a1ac43cb8f5d04ae04b43f18dd906bd0dde03e88530fba217c1bb844300f2118c2b685750b5e038c19682ed0fbe205c0fd9051123a1ac2221c07d10a61f741bb87e31a4a1f7c221888708ba001c0968f3d16b609340fc81bd06b60d941c381e31b2a360c6078dff0e0a402c4d38a4b18221a6c2139058844f2dec5cd8227170d117603e87dd06ee217c3ef8e3d0887217c03e8e9d22fe176c687871d17c225421bbc07d10a61f7442f844304ca117403c807b0fbe0ddc275878702621bb4375808b0aae20744de833f0c251e1e00b85450fba36940f790db09d2155c2c1c4590929155e69289fd1bfd13ae03e917120a2124622f8bc688bb01f43ee885f1a4a155c3ef8491002e117437686eb1bfe11944fe84eb06b60a743d0445d802e01f4448845d08c912462ab807d10a61f7442f844304ca1f7c44385e51a4a45c42be80110fc61e1c37686eb0b0237fc3828e19105226ac24889631392109c5a08b45169a0ae42c14787910e349444884551bfe447c3828e191ab627244d38a4b03c21d746478491202a109c4dd475d867a07cc15e822c8aaf110c03e88530fba217c692895b0aae45fc1088f9b0dd6230a2abc7dd0dbe08443ae8dc08887214c03e8beb0f0e25642ab91710fbe219c2ee8127129e1164221494f8fba1dbc6928dff088a253c37689fd1b4a0d6c123805d09e6142c28386b893fb1c1470c888706ca402c24889c9084e38724e4c7fd1659253e0988da521b613cc28585070d61219e03d8511029612c42868d010dda436c7e586b888bb11746bf478790a61f746928beb00fa176c2ef84a1025a253c79e8d7b10ce45c426287e306b62d6c0fc805b0fbe0d940de81e31f46365465086ed018a1ddc66e8c4f0f0e27245d08fb7171d272688f8fb71c311e1e4bb897911fa26a468d878690cf35ec433838706b5253e2ef812d10a61f746928beb00fa343c87583871b3a00dc01c8a0500e61ad44a786df0c55214e03e87df10a6341c3ee885f22fe41444fe807908c6262c2b68575139216bc071881719fd27f603e88530fba217c3ef90511a0e45fc74e89c90fc645d46ec90571e7927261329171011e105c271862f13fa272274ec85f12b63e6c746c011001e2542683cbeb0bb6177c68384630aae14447bb8d0112a1341e5f585df0fc61f74093812d1a0e3cf46bd835b02922d6c71ec08f0ada205c4484d078bbe049c09685db17d6343c25c89512192216e0a48b5a90a7214c03d80790fbe01f471e86eb08b232142858d070fba217c42d801717fa151424a485ba0a2216a683c85300fa38f422c8beb0aae341a71ec85300f6) (ReplayFast.packedGroup 6 0x6b6073807d035a1b94123825d194a003c328817f02fa0b7e1e78d7e84bb01f407381ad0dca091c3ee87e304ba1e3c734847909a2049c16f864910cd0b7e3c385d32189097603e80e7035a097437287e3048e1f743c382df006e003421bc26518dd0b7e37282470f0e0054008879f0f2e09941f688770fbe1f4c7ac919c848f144c28b86b0835b1f740d64227844e2d2a108cba7171e1b2c59f41ad8422039c03e87e3035a1f7c123881905be194484a8d7e85bf01f407382110fc606b43ef82470dd61bb400b8c83001e2d6c126895111aa10dc1ad846511c6191422e8dfe848f091c03b812d02fe45843d0843a848f1e1c0078b5b049a254473c8468835b01f43f1821101ce091c35d86ed0dbe0b7c0d68951118604b442f807109823b4c8bf8723016a1aa44f848c3801a00444a741ad85be01f412386df01ce1dbc05a825d00fa1bac37680430fc6084407386551e7a230c2b2808f0ad604bc04f8819035a369c0ad81090195230e461807c88bb1ffc384845d18210b7e03e82470dbe1bb435d87e30422039c48e82df12a33e6c3cd82510e5617648c98da685bf192416f800d129f26c452090392086327c00c87771dea3d0248ec0e70c92191403e824704223cf448e86ad1afe20641e482ec923b091c03e86df0ede02d4461c21101ce20cc2218c6f13020d8a221c57d08851e7e32a808f0441091e123821101ce01f43cf88c30caa08843c38cfd011d230e3cf824700fa1f8c073812d10cf05fc42f803709823b4c6ec835c90bf05f40bf917c90b720b43a08c6c903b195488582208f3f091c10880e700fa22443cf807717a609943c38c6f011d1e7e03e821101ce097479e46a1a30e0d8a123c07d0422039c32482210f0e123c12385d38f3609443958c6f098200e2247c64905be003401b424780fa084407386490f0e191479e826518de091c8b18a6b20bd0fb614b82930d65099614c829d0d65091e70280e684231f7403e80e70c9e44a436d807d0fc6039c28985171c5e1ac4287864700f601e440b8211131628048bf84ef1f8e12446c942118c9e191c03d80790ede02d42488a351f8e09946ec8257202d039e073807d0422091c37288770f2a14d40a587d90fa209ec10d437781f600fa123c21101ce174c1f6807d06ee039c10884eb091e182433790db048e1e7c1ad458597122a5c55b800b167115762c28b4c86ef084407385d306ee0fb62ed850521350dde108807d0ba61bb437586bb01ce1f7464184eb091e1f7c3f183ed100e179433782470db606ec0de8e1f0aba320c44383771052269c52586971c35174e03e80e7042213ac6fd848e89d7118c841448f80fa039c10883ed00f61f7424785d30dbe1dbc05a849122e204bc42f85e3077e144427545d380fa052c2ed85e30c1204bc03a845f082e1ac428585570fbe11222abcc6510f616dc24e8d91007d123e03e82110fc6039c1f687dd091e1b7c3b780b5092245c4097807d0dd61b7c37687dd100e205c3508c83025e2fac2f185e50942387c2ab855d87d615745b28ba7175a427459f455d8ffa3a1a2abc88719060ddc41489a91312155c2e98b288aaf1ff45fb448f81ce1f74641807d04221f8c1f688070262052c2ed85e30bca04bc03a859b08be105c35884190eee123c07587df06ee221c41489a71352292c47e89890aae0dec2ae85d3974e2af46c08b8e8abb1ff470d89f51555155e58e8e0b0d29123e0fa8d7e89132d4c8a58b6487db12fc3cc8f39043719bc2ed421181ce01f410886e50912086c00b8ca5001e04b47cb421b81ce01f410886e50912086c01b8dcd0aae1574247841507d91576372807704861e1c1ad43ed8aae01f410886e501ce122410d859b044204b41f6835c8aaf01f410886e501ce122410d8557006e37342cd887704f23dfc3e98797002204b41f6800689131e3c677847984961d6c3924437836a06dc21b86b888d306d40db86b3086f15f41ad4211886e005c07387dd042201f440387e301d61f7c4438f97025a003c5ad81bd08f21aec37686eb1022205c40c81e3216e016c13e8469059a1b5c84d8c830bca122441489a7149623f42ae8b29204a2bda2aec7ff0d2e2baa244cbad0ffe40d223cc0171f2e04b400781f9049a2d6c3ef87e30fba22443c3843b052e0d6c23c827d10f631940f1833d04662084244804088f3005c42984c50bb6178c306812d10b510de07387dd042201f421b86df0ede1bb43f1821b03be45c42cd84791b9a016c3e683871e7a04b44e1855c8b37023c841447988f210da2aec21b22e21bb436f87e303be1f743b785e30bbe1054337859b04863b1c1af44798ba601f43f186eb0dda010c10880e71022205c40c90b708d215746d4847917b915760038da702e23cf2234c4690aba001a2e9c07d0dd6039c3ee87e310a60b341088811102e206484d90b70cde09cc6bf846906c615761769163025a3142234c57d079205c481c4437842201f4448821b011e00e420a8455091e01dc3c384371afe0bd41768333211110de0fe8d7e87d73a145c74377a226433a108c07d01ce0ddc10886eb0fba0fac6778811102e42dc0b8800f16b609fc7cd43ed879635fa1f5c95b105d08461bb825301ce1f7403e8cef00ae08443c383cb025a0d844e6827d03761abc8418d7e8423256c108827f16b50dde03e83770dd61b7c37686bb01ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e0c2bb846b140a2e3c5d386c30e822e647368abd0dda065c1574bef97de0dec50e4bef88d62d4c5c783d714962fbc66d8abd0392324c6024bef91fa45b25eccb531286292c35f8c0503922af466d8a9d015e16442a743ef9a4e0fbc7204bd383ea303a5e6c1c90d9a1d0478246f78dd61bdc5cc8b8f039231222f6c8fd19762d4a0c6c5ed03192f1e6da8b731702179c5a84bb18a822cc42c88a8e94e7393417882ef0c9a192c62d4a6b8dda1112534c14b0989295e2a78b528ec731845db83c717e502e605c87628a5f11642978498949f36d4416488b971e2d4c5028f09111528d616880ea94470b2c148829506b5238e069808f0d710abe5c78ba716ea1bb43ee8c65175a320c2f8909d199e2d9422e842309d60a1e2b780d711c5065e50c8821108a2d4c2e2807d016a1f7c58887dd01d62e3c2228bad15ee0dc4511887b10ee2ca474b8ba705f20abc4e287411bde269c4d089ad032e028405780a90162292c47e88a1113e2a748118a2919a2070c14381831f0215e459f4a2380fa11146bf8a19104201f405a8b110fba03ac3ef8b8f088a2bdc5118497174e2eb41b88b53108a2e0c2fb8d39134e23f46b08a9d125a28d452780d70442116c6ff4a4f9d1e15c44178b3e946b1f7403e864f179e37fa511cbad06e22d4c4228b830bee34e44d388fd1ac22a744d6889f1652221417c8a6919a23d6c8bd80a1030631d408280d703ad28661a0833d06722864198833d144602d4594833915b62bdc5a98341153a2c441b38cbb100a2d94480889d00fa02bc3228e55167e16442a787df1409288e19c8adb16a60cc457b8341153a02bc19e8b2905ee2dd45118b830fba2eb41bd85f11976251c5348901190622743ef8551131e1064502845b1159288e5a98adb16522a745378a1d8fba2eb250cc7dd19c928363f0807c940b2d4c7ff8b8e9403219c5a7430386062a623adc75b14321f4a3cfc73119d21e7c34a49fd935226244d38a4b0d76342c55c86e30dde2e2c7c08b3a93932a0c6b08ac093831d1c7d748db86ce39dc46d4981941a2bf24acc41508c925465a88b4d168e0ae459586cb1345253e0578cc88b271b74358458b8b262a242c58a8e927344c4367491d81ae3e92471c00d1d19230e77c8a571f0d1b460dc81fe8d9f2d1458a8ac71db22a22187cb3d1fe22e320a0c141061d09c6138825685cf07d4173462383de04c2043c08717461b445c44087810e3c6c55c46138c262e8c5c486cf1671184e31186131675219e59d84271715217e5a28bcd16ed1b263648b02905f112c6a3481d86d63a2a364cb8115d22dec58d8b770e6e065a311c6c90c450c161828bb090231b7c110445d8dda11723e6c3fd0806436c1cb828102ae0e9a3cfc4210d9a009c80a476f8bee45422a1c6ef0a850ae615c8b4c831f063c5a247038e06178a368c6d1156d1c0e28684151f2d1b6e38a8bf51a3513665d28ad506e22c2a269c4d909a6198236ac455082d1aa668785db0bbe12e409089e51cf50abe77c8fe5055d19560958f968c471b5459946138d962e2a2ecc19b184117565ce8b8b0e6e2ea22e9ce1318363c422b2cf5f098a3e5c02c90608a8707cc35b44f3861629f225ac37b14d112463a08aea891f1b345df4439934e26b447e889f08720dec169448192d2149c7834469848e052c2f1445d8f363cda224c465044111160fa8331088740f46c2443b8ef62d7484e8b3684cf2be45858aa316122c3c1338ac0886f2bec58586d91545089e3cd872a835b37fc38287ff15c62ba45788ae101cf297c57540b5835a02d40738651044d0d5e03b86a0816b01f407380b50dca091c1ab8359994a003a1abc1ad00fa02d4372887901ce091c11083570caa1f7c22d8a2308c21e1c3f1881d086e24e21abc24706ae003c24743578f2e0b0464b8db304bb19d46ef40b581ce02d432881ad044f425c6bf40f789da1122062c26f04ad02d60d680b50fba039c03e80c501ee1b7c4a8822706b2003a113c07d01ce06b405a87dd018a03dc36f89510dd61aec69282271bc240e489d9043002200348a187770bee3bd400c85271345089e3ee86df12a21bb4894850f0a2e262c79c81ff0e5628745f783bf065a0d5c30940f7848e1e1c110865508c2159467e8bd70fbe254400740c580fa1f8c3ee86450c8e031437686df0dd625440218c5120ba379c07b8098818b191c3c38221105e191c2e9848e816b1f7403e80c50dbe1bb40d680e70fc602d44088819044e44a432786da844f3cf45ad88d50dad02d603e80c50dbe1dbc05a88870dd61bb40d680e7087634946ff870504ba45c4097845d0c9e3cf422183c11b4e188c2258c6f06ca08dc80589a7135224b44bc82270ffe45a438b44438886111222ecdff1a4a19545e989fd2252074c0ff425d802a1244008825d011e195221dc07d018a1bb436f87e303be1dbc37581ad01ce19143238f3d07821f3421d917108ca11164198c6e887719bc0d6807d01ce191c79e80c50dbe1dbc05a801504ba1ab420a81ad00fa039c3238f3d078219144e08d7e84bb0f0441984170bb212d420940c580fa039c12387871e7a099463783ed044206b43f1825d002e2d6c0fc836306b61f7c2ea85d921b61dbc46a833d0466120406284450c8a150c279425d80fa039c12387871e7a099463782210f3e023c03e826518de039c0d68c650e05) (ReplayFast.packedGroup 6 0x98c74787e901d62ea274bc7e101693a3e03482631d1b03ac56b4e8ba16e01640ac90989d0f069c43e840487ef1f541fb87d09d0b2ad439b8ab0937313c47bf89b888130b042044e7d980a2bea6a3c1a70b721a2a147c28f1511243e6a386b090eb21d441b451d84ee0b2a23dc47b0a39022e1ff8405052a022a459c8b3121d1e4e221833107b1110e0fa86e90885024619780908f231e443c9800c9cf70c2c7b34e7982e205bc17a488d9e2a20a21bcc07906f1107e446841f114939de5b3884b16e91ca639285110e5137563cc8dd489cb1c9439584e5098501ae1bd806a9ce70f247ea4e538fc62b6a728c07900f60f42725c5e716e9391e3f08b529c8b16ac6bf488b974e2e3c5d0872f111538fe1b0835b02ee0f4a71ec54b0fbe217a64dccb9193535364b18e5c93730d744dc815300b930061c5835a97d736a460042b996a62d145a182b9204114067eb900c89a344dc3aa861108f21c8c392800d09a245cc5f5850102ba353271cc5eb1e2a368a1f4c87d1ce5073e1f491088023073c008912c83f300340fc90dd0f360a92717c4611c3b15b43258e058ae237342b6468382de1a0a4feca9d0ef62a521c8c58b00da0d4470285770ae215b4318817d1c3a19143258e2f001a038c705883317a63b3c37387770f3615f48b1832100d22e8c5c58b4f17562dc455c8b25173a215c39789af13fa2c3480683911751162e2c590f69c5f38141a88577225538763708e0a9c3309fc0ee4e0b848e0882703c7fd151538161a8845b00db01b454c8b4f0b222cea38ec4e521461c726fdcb8f16ee18d45b44df98f321e6c0064df3878600321eacdf307aa0ff415e82151beb1acc09887a087ab05c41ea87869be710141ff82151f0a1aca6f8c5750ade116c2e14d6382fe358a03ac77b174501ce37482c9045901c6038807500e6003238ec71d0d61378e4148bac9bc328143994ddf8f1e01643ac87d509be2f7a6e1c7590a761f42679d0db07861002669c1f50dd23c9a65ec1c905f6345c60d8fc2993f0cfc628c5af1041311e2d780d90ae239442b74c438a8e208c5c18dd706e21ccc4a489431206269c69c8831108a2174692882716ca0dc41688c3d153a37d42cf8a6b15ed30f6372872d1f8a1f7c6f1878f1cd21c8c3e8841521e930b65a785f116e1302e3cb87950019170634386850a7a1702604cdc30ae92fce61e84bf0c9e176c0a98799131627b475b876121252f5e22c8df296832a2c5558b2d1682002c5ac4bb596d21b345564a67971a1b3455d4a4184de022a4f3c3251c81277646689a0936f0b9c01b81f5176e2fcc0bd82f093631ff458b433b8676311a4d2c52710c217ac4d1494d866e244e43d882091932ad41988aee902332ec6b08ade8aff16442138cd288ef2c6477d8aac86f301ec1e9428f884e2a1a136c03d14cd00e65778f8115d500ce43087411b4500c686e87248037134c2a54019877e0bd2008c26f045d003e2f38e64801b2ed475089a51022169c6f0800f001a00440198019003621540eb401b801e0044006918d102216bc6fc800f0022003401c89b720ba31446058a41015e169c6f08033003216ac8a185270afe244c00d832d066226c464f8191056200ec36c8c91119218a44c4892f123225846798e3f08ee279c77b8667197a09b41478379006120460088dde8de31bf46164033934a0034007801100663a8401cc5a117ad00ce0078011001a26dc4ee833120ba31446058a41188637e40578039006637c4883881100fa1bc46f385ab0ca615b2378c00f002200344db8c9f20ba31446058a410afe450c61487df0de1204664f8a411bf2003c008800d136e02bc2bf803918a22044604894d1852450a6f8c7fd03ad379e2db8dfa98870ccc4ee457f976a1f845da8577001e0044006803320ba26dc6f391070afe37e47028df118862692702cbb5001e004400689b71bce441c2bf8df9066626926fdc6fb1e99379e00885771bbf00340078bd68f77015c12587ba88e31d7c23845738b4a116c2b94dd982be18b26ebcb530bee2eb2693d15b1a4e4442069c0d701a60d6401a43ed98de0fb43cb91589b9b15ac0be82209b8316ac6d9c45b0dd615b4123822102fa15c26c9cb3f158a2c4c2a38659150e122c05a8b2f0bce18d47bc4d9186ca3f7a6bdc7fb16d5351e85886b49a873a3c74f80d7222900de5db846103ea1b8c09882e7212200dc1e7908d18f106a6340868902b206a2698c87b0b6e36425dec829177a39b2671cf0519c5349e29f805b059531b60c88c6c9a3f428c3914d0f88223e32683c7ff15cd33f63ff8b1099f72d1442f8bb10a9533be1b0835b02ee3f42674c6d3084e39121c9ce970726449a66ecaf9109a2c3a668ce0715e9333e6f18bac994b2da45b9873716d92cf659e84271719328659385f1162931be1f68c9698db38e433148118b261e544084c5f8c9a169c2b74c4f9fba40ac0794c219bde44d444c4c019e8e41241ae4bf795d218d45734bef86ce39f46684bd995022b7c76d8adc855f0f644a18b5308d628141578bd91706152c2fb8a1c97b32fdc2358a05171e0b445f78bd916522e6433f86e518ca28e25fbc46b140a2e3c5258ba704221a545fac74114390abe2358a4b17ea1f7410882af17592fd65a98591153a16245c1846b140a2e3c5f78bd916522e643728c64855f2d4c2c88a9d0b12)) (q (ReplayFast.packedGroup 6 0x1a45d18ba7061e2b5421a8b4d0ffe2bc43fd8b9314d61612224c0690fbe2e8a21ac0690fc22e8a047c08f0ad60f3a1f7c17f0f0d0c3e1878ba687ab17ac193c37b1ad2319c4fa430f80d22e8c3fd87fd172637045af42c3974e0c3c16186ed0a590c3e32c8341061e1c041938d9f007a0fbc071898e861f2d345d3852d0fbe29ac3ee80e685bf1f7c03e8233043e2fcc22e800c85870b445a68ba70cb22a5c05782c30fba2e94692915305be01041878b6f00fa02d426c90ad134e332447e82fd133a2bc418ac1bd1e650c3e1688f551286269c85687fb0ffe2e4c0128af085bf2e9c071852c85872d3454b8b2314de1f745d242898e022e9c83f86f71579096660586b683c337740f0805b1f4d08c618a8a81157e0c3456f421f8fc207ca10dc0e31afd07ce03e86ed043e07cc630821a83e707cc84f421b816a01f4376809d06820854118800d04b2086c63a8d7e84b31bb41a085bb07c6191c0a584690bb63d7c4cc867d020908c612c809c843f027403e821f181608c412ccd7f046716bc06b8fd284630d0406a90ec843f01f45358215013a0d0403e86ed016a086c2dd8d7f0c8a38bc62a84eb0ac9086e3ee888518a235fa10ac09d00fa1bb463282df0b5e327c0cb849714d6211464380e39306317204ec07d0dda1f743f180e3013a0cf443c82c91eb6063c0d68d311b6243c42ef85db1b3232242018177001906b624b867f0b7d063e03e8f5b14d60b2443c833d092e1bb42d385ab18ea43c4020800d22b61bc432886af1eee177a04ec0e300fa0b7c10a809d1dca0a243288c0a813b01f43f182df14d6038c376809d057e06b404e8041031e087c07182bf016a0b1412c82150375027602082150fc601f416f8a6b01c61bb4119809d002e188c1ac8651016a206c2b2856e813b01f410d85a70c8a315404e859a84370bdc05a83930fba342c672421580fa1f8c16f8a6b01c61bb40f781f30359063e03e87e305be29ac07186ed057e063c11881ef035b01f405a87dd043631d40478071001a30cc70286b10d4603347af85770b4e1ddc250848d1eda42cc2aa89a7135218a44bc8bf90869063e07182c5016a01f43f182df14d61bb43ee81e1042a188c5fe909f06b21f0c328882101d6169c381848d19ca42cc2aa810d135a1b2444f87ff17b1038e03e80e3052d04ae21385911981038e0d6812b01c61f8c03e818f0b4e191462a809d89d602720c7c7dd110e01f405a892519ca3db48598dc10aaa269c4d48a4b1312063c50a85270d961eb42ae8ea313fa29bc74141ad81c6004c3f1807d0dda02d419e82c3061e0b7c0d683d5046a1d74020800d0ca23b921eac33d00261f8c03e86ed217e078402b80cb20fa1e1c0d583fa861f0cf4376887b1a620104535830f046906b609580e300fa193c2318ee509d644840d642c3857a038c03e86ed14d6086c6bf41ad8fba06b210dc0130436003488582470585086e328821a8587052c800421b802a01e432a412b81c6005400987e300fa1bb405a87dd108a3494641833d1a6229ac41080410b4e0c3c11a812b048e3134448412b858619bc69880150dda086c2ef814b02561122187d0bf07a9086e161821a81c701f407182df002e1bb40478ead10d61ad40fa85d085bf01f414bca6b1afd038e03e86ed00e2188c0f78bfd0d661e8414b857d00ee038c187845b05bd0c3e3ee8d2500fa1bb431181ef0d661e8414b87770fc602d46ff80410e0a08cc117844505ee0cf40de8939061e24947b6848b0cb9038e03e807103de1bb449d85a7181e315402080e3066208ca49dc07d00e20b7e07282de89171dec2458ff11f02306c49d49259c462c8c5d38925161526f620283fd02e226f2643c7ff15de2bac5718af115d2321c5704aa18ffe2a845754ead88c21ac2101c29f04053a9e0e485891edd039e3ff8ae115e2039c57a4e4b974e2eb459f8b8f0b1233c25dec6d9084e2ef25e6c9c5179a269a5dec741177935b657e8a8315f62a8c0058b0493bb27742e74d538a8239642a5828f15212e0603c819f0c9a42da54fc171216d29fe48b8ee0912f06c42f98897118913ce54f8a8509e629fa54fca9f06220c345524a9f95860c5c54f4b1b962a2c6c72c8a8494a7354c5bd43ad964e2a6c57a8ad917022d441d68b0e8873047c1b1430f9272294c21c8ba5173e0c3c5c04439887235b20f3ca8d16d62d0c5978acb15ce079c5564d539aa62d2a6c9ce4b16a528566c98b2a862b0c5450a8ac29aa72a545b68f5515a52b465498b6b16f23d545684c0d83de303a2e8c5d10f4201e46a94939962a2b1c6068afd06ce439c49c476f964e2c5458d848d0edd256625290d4844f0a6c7678959044d15fe2bf8a7c9c2b38542e64b35970a3a9c59a4a3185de0bb451880130401335630f89d685e70b0466a40f581ea0bca4d8c9b116513a9e5688ab300162a4a550cabf15422b8c540800b15c13a965738b69165e2ab45658a8d197a2d0a62bcac7162a2d145548afd1512384c62b8eda96831ff45a08ac89d4307240074e9d866635fa73fca851586002c58a4d5b96320ec4580409f813e01c2685c7ff15be2ba456e88591cfd272656e89c915f9036e5428aa500162c4a01ac0db00690a4e15082930fa5260e2d586eb08b63b942e3c5171c09098e39786cd10ae342c4c289751f6e260c60c8843186e171c6ad885700d2) (q (ReplayFast.packedGroup 6 0x10c56e8c8d00fa32942f890f30e6e07242138d5d16b92be65a58737168d2b6659b873716652b5618c831d110e2aec56a8ad905f60c4c66885d51f8a21e4021902f15bb344474c8c4695ab1f8c568c0690ba92a6e1e283c700190c6618c8abb15362c9a18cce8515a22c7418c830b21952b46742873716422a6e18c830b15a10c7654d8ac1063a3a12567cfe1159d2a6e55d8a9b063b0c4418e8ad181d61752560ca950e6e2a42551c87d072e0ffc1fe81a5058e0172541c6e70a661f42539ca7302ea004a539d13f02ea04ca351c59d0d4527fe330866309ae335a4e4d03d05d924462d4891093371e3c492cf270eb63a6a489c6e905923ee43ea887d137d244619585d091230dec7ef45c798ba116c2e38bce8a5b116c44843158a7a21f46378c0b1909099e0fa8d83065240f20d6c99b19fa099c37581ad15a9099e3ef8b1115f6014458587e115fa099c58284270d961f744888b0e85f30cb448940518fbe01443f18ac080a327244cd86e5062a2a0c5688925160a2be43ee8b0f0fc22bf41338a4713fe0dec17c852d1a9612d426c8aa3134e014466d89431606409c5398ad581c62bfa568c99b15ba1124583431593922be418a87dd161e266c372826715aa1f8c43b8ac110422b4456e833116223b247be8f9e95a31f8457e89c915f21f8c56080af0fba2c3c13389250969272618a899b0dca1f8457e82670fc621e424b8ac110421f7c5518ec9067e0cb45828a8315ba1c8465e890115f622746e08f4915fd0c5618a85ab13922bfa18ac3150b5e2b424e4c80503590c563ee8b0f0fc22bf4133899b1506010458087e30b4e2b0457f8f491292240c3ef8d6d0cfe2be48a7806b062a2722580ca8315f61f745878b031f1e2b5457c8bb1134e1f8457e899b0dca1f8c56080af10f22c0c3ee8b0f1b421cb4580894517ce1f7c58290b516121e3c7dc8fc315452c063f08afd04ce2c025d8c7e115fa1f8c56080af04ce250c580cccb0fbe2c1256acb030fba2c3c3f08afd0fc629bc5604a21834220a24ccc17b01c9099e1338a20927306d40ed42678a8e099c32c87dd227910de696897084cf1f8c13342cd8a9e40ac07742679606151c2f2899b1582099c37286df0dda1bac5858b051546010c1668d6d086e14262dd887b1ad6069c19f81090d1624e40be85090cad0b364cd82670dd61b7c58286e516161bb458185e50b4e266443d87dd161e17c4580864509d61a0474582cd09be3caa4cccaa3158210de57c8bcd15a9099e58185e513362ec44cc8aff0b4e1f747178b11161e17c4580864518aa13ac5ec8d791336037c07081fb06b2111435984370eee445c1334bd98c8a169c43d91410d092ec64cd85b70fba2c3c2f88b0116223c045afc45b0c8a15b2583c1ad15fd2b563ee8b0e95a3266457f4a7395f601a4586868d15a229cc5804ad1843e2c446698d7894e7269c0348b0d128617ac6b38a218fc22bf250ac1a70656100a49ac57b196d1a8e231856c8aab07ec01a41ad8fc22bf43ee8b0f01d61f7c3518add035a17942f88b0100fa29ac49a8a2115f20cb443d89391ada16dc2aa493990f61f8403e85bb1ad615940d386470086042c3459067221d24d656e87e115fa1f7458785f1160201f453585e50d4621dc3728935066616ec41049358dca21dc07587e10fbe00fc6b68de70b6e14f47a584590d0231bc0b98934835b2c442b087e115fa1f7458780eb0fbe1f8c3518add142a2a0c7a48943134e3e7c49c8af9065a00240d68d6c942b1f745878b110fc22bf43ef8b0501d61f8c3518add066616ec50a8af919ba352c4d38a4b144221dc66d88211d921aec37d8e7c94431f7458787df160a03ac5858fb5179a2c1c5358aa2942b2c44582887b142a2c2c7da8849213a2c1c2b28afa942b319435d8b051f8a336c57d8ec9084e357249ccb111616419442488288d472b7449c8069161a1f8457e87df160a03ac581899915fe2c4432987fb15062c1c3518a6b12922a8c4818cac93331ff458846538fc20ccc22485af01b2390403e85711c9a144c0bf8652830f18f40c349838dc61d8c6c1493b884e3d4a16bc0a905ad24e658787dd00d22c32492caf916220f5c66e87dd214922e634b86950386107a44bc8b9145122462d28e1c90db16a4726408990da02220a0c86d028121ae79a8d7c8db71c3436d443b909210ea056c0ad112d098e3bd826290370be45f74357802e343a097c7dd18f901ae186806a817b04a41ab4071817a01c2091c12300e1047608e8070825304a403840df81be01c205bc0b700e102ee05d8070819304bc0384015802a0322099c0150265004e009813281cb004c07247c395122a347ef8a9a8f5b2ab42f88aa88f43328458c478d815e14023aecb6f16e621245ba4705861a278237bca87151e1bdc72f470395a22d222a0c54117622d1237bca8f0c6a2a32364cdd717051a8e2fb8e588cfb2c445a98a9d157a2b6c1889062824b0494038466f801a1e6464246558b4a31da311c0d9067e29ca2e8c0d914e514b6180852c80cf0194033878c8b37309473645658b7a155637588208a5b0dec69a44d998d60b4a245cd331a9511a6034830f97462e9c3fd87fd0ffe2e4c5af8af1061e112619985af1c9a2ee4224808f9442023a224c5af1772118c726817f0ab510d609a83c70d6a382c1759102861f01a45d187e30892) (ReplayFast.packedGroup 6 0x1f745cf91770cb21f8c2c6896112be250c61b87e1173e3a4452980b51a3916363bd87dd173e1f8c75189fd0cb245dc3c1878506aa1f842ae8e910b1a02bc0c3881714d62bbc17e8cc90ef20e0c1c087471161205e1aa877b0fba2e7c8bb89fd0fc215742c687e31d4602bc55a83110ef21f7c02847798a0237bc60b8b6c8e131124384465d8ffe232223ac7dd11161b7c5908475102e31f223acc6b11161b7c59083eb110e1de437686bb174219745bd87e10aba11d454a911f17423fe43844475966e109c5d08ab5007616443fe8b5d0c8a420c22588c708e9197644586df07d62e7c3768779166e221c35d865915a61f8432e4ad3973645dc52f8b4b1052269c5258ab50fde34845694b2191161b7c376877916422e7c5b68ba1173645dc5c38ab5166e1f843f1855d15a617c45de4c8d8bd6401431a8d4d13552c868b78b2118d71dec2344b2191161b7c1f58b210ef21bb40218ba7157a2cfc6358e011bfe145464a81c90fde3a8a635cb75167e0fac635896f113a1f845a98a050be2321e2a585510b22028454e833f1f5931ae5d38f11190d2c86234888b0dbe1bb4590877b17ab2ec40754b2187d62e6c5cf8ab516422f34075488b91162f546354c8997aa2e62445c355174d1de63758355174e1bac1aa8ba10dd60d543bc8b98902f1aec5d38bd517321bb436f86eb008632243f087e301d6205c5d88a391a223c8c050888a99132e9c5ea8b990dbe1bac3f08dfe990f1f8c7514c7d974e2f545cc86eb0d761f8446fc21f157a1f7405a8a05035a1f8c46f4c7786e203aa635c3551731315e3f084ae972f430c5cb4af986e23582566c7df1bfd26063ef8a909297269c4d5894312c6153415c47cb9536458c00647658b4e16846da87e30b5616bc0a780b5035a252c57c8981168a2a3c5578acd0fbe0c441b88d130ec90c66376845d0f1e31d418c86a90019053e4118db50d92053c53587ca95f3208c36487cb8ffe1f2a4c0c5a70b4236d40a785ab0b5e29ac3f188230d92252c3ef85f715522a24563831110462f1c05a81ad06e2212c0a78765130226ec3698c570dca338c43c872d15f231864cd8c518f1e1c92612c77b1f6d0906325800c800302cc000824096130b444d887ff15be29ac55284491b821f845844c1b84ca423c3ea4c17816a06b2607c7fb179a2aca5d8cbad16522e3c5d88ba697e721245c44bef88d212463ff849091bf2eb45c78af715b6237c5d34bd9975a2e3c5028b750be22efa5d8cbcd15792a7e03c8a9e964f0d941b8835b03592c3e1518fda96171d0475a4b099cfe2c4a583c5f110c63102580c6ad0be235c256cc5770d5a326a56ac469035a40bc70d8e210e8234bc3fe89a720222aaa44bc8971a712b165998aa7162633dc56240c38c96030a567c64d1da12b06804882c944b016429d84ed1e752026698867e8d5b208c66787fb03d5143643e82c9063b14f476041eb961e01464118b27104601440f5409d8a2614342ed40519582014404e80e105ea07d435682ef00ee118c18e8ad908d62894583832d18be2054693409d80a22b0451288231aae0bd44048b0080a3027456081351046118c567800d07960c7456c846b144a2c2c0fa8b0915aa349c0288882961303845844b0b863a1aca567c31d03fa1acc04eca2510462022028c7e300a202745674afb85d61ae2568c64b0c9a003235bcd011d5a037c35b4ac1944a0c744118069197e1752404c6e515a10c764118ad1144a302c57d831d01c211243f18ac1159e317c56a809d035a0f2c17782f5065a1abc404857114de168457c46b78d6e07f46044b0790462b4256ccad9160e0c7457dc82315f52c1e51286e708b633fc58580e1160d2c2e411845b0ae216ac568448583ea431c3738d8521da05ec0068c0b052a114c2a184850fa9236e0ae862e86331944327800c837f1f4c6e787a4813b1f8457c8a25037e1b9437d8ad91046027418c8e8506e2344c58541bf813a06fc40488db1582208c18c8371199e212c3f08af9172317dc4a748db944a21e44118c9f03d72bec18e41bf9046027418c8e8506e2196443281eb194a17ac60b84d9134e268400f826b039206fc47e88cd170e286c530873d0fc22be446d84a71bf617320f5c823199e1ff43ff831d19a21f840f54b0f970a1cdc5c841eb87ae196457c81eb14de1124560409d9046333c3fe831d013a2024587821f194902764118ccf0ffa0c744258a250dfa1cb41648879092e327c3ed87e10aee146c57c809d0bee329431a8eea961f2c3c5d8830d15812ec65d88ad9161e2b042cb8fab0fc22be2587ca2510462c3c5934bb1944a1bf42f583710b562ec4404886519921f8457c80af15822c3c5e7c5c7131d2ec65128fc50fc22b0457c858d1f552c9e66887ff199d2c3e66d86529617208c4608cce960721f46058fb116052c264118c5f15a12c1e6058ead01bd2c1643e864b0c9a2c0e605800d05821f4a580c46108c603841ac80de82770cbc09d4aff8ae215b406b8e0a89d313a429f40d388c2118c0694ad595aa2dda57ec73f0e6e255257dc7fd199d2b5639b8b7a86330c645684a358b723c3218ecb5d0e6e2d6218cca3515aa3a1418c831d110e1cb456782fb062633442ea887915f61b946b78c0b0fa2421c358850700192bee56a831d0632221c7428acf0626175443c82fb19a21f8457c8fc515b2)))) (q (q (ReplayFast.packedGroup 6 0x2ec2108cdc11afd081637585b704b614f47e287df0aae00fc18a8455093e44bc892415f98ca0cfc0d3840307fe10b413c805d02be056c3458fad0926010a07dcc0f1181013e10280fb0a6e146c2db825b0fc21f8c3ee87df01d6320c12782750b8e084474b855d009e11a43fe8e1b16c62d5455586cd0e8236244d1837b1941013e3bb804f1a3e1ac213ac7dd190603ac3ef87e1100e01f46c7849b015e2ec43e28275174a2aec5cb90cf14ce0ac43da8e7b130909d61bd8275156e2e245b781c91fbe319c035427586f6303c5c28ab118462da43c086c51fbe361c3da42058b6e2084102827486ef0d6c6778e3f053e1aca13ac72d01f614c429b85b710420bdc12d87e10fc61f743ef80eb0686320c3ba827505020ddc24d8d8f015e102c61087f688170d6c1e583c900190dde3ef87dd0fc603ec298825b0b6e171c108835b07961e1a108cc8315aa157207dc5b701f60ddc278824f007e0842127c5b710420816199824f0b6e081441043778b6e20843458377093e13bc1ab40fb81f616dc410835721ca093c4c743578b6e084624f849d0822084207dc5b7104203ec24f90e5131e16dc127c5c71afd03ee02c85b71042096c27684e108161a0479d80fb033a3834199800d049e033c6f4852d1afd096e37d88770a7a108c12d805b09de41ba12dc4230fc2096c2db86fb10ee208429e83571e961a0407d819d034638346f3800d082231ec3b3844686af108c2db86fb10ee208412d83330fbe44bc1ab898e88471f8412d85b70df621dc410853d0fba22b47ab80fb0d161a2428987df084610ec6379111001a1e3c324862d00ae3d64837443b8df621dc2db8821040a096a211c05b09e241ba12dc53d10ee1bec2db803f1bce127c2088a2504231f7c3f08446819f1f743f18adb019e269c3f0825b04221f8c56d80cf134e292c5d08ba7167e10ec6988423157910ee3f18adb087611d45b28d7f14d6148a23ac7e104222e843f18adb019e269c5258355167e11d420285a7174e3c4455e8701143217445e74475974e2eb456d8a4b153a1f7c5c78f11157a34c4594837b0bd90d5612d8ada84232e845d38bad0e62033c4d48989027e11d459f83550fbe084223ac7e108ea2af43808d2517061f8c56d8bad019e26ac4b189a712862d4c3ef821f16ea3d5454e85bd092a2d9439986330832146c13644958b7a171c329898e88eb1f8c56d8ba1174e033c4d38a4b08473c44202c7df171d0d565d38b831a4a33d2067ce47019e2e0c5d08ba70fba28746929006819f033c50e42298b2214e2067cba1174e1cc41aa847510621f7c2a387f908ea2e845d38b8f0452319454e80cf167e28147c08591196d033e6328a9d1a6216dc55e894d019d08a63fc847517422e9c2698b9904520cb46254229908a1fe423a83650a8e12545ba82290e02208c2848a9d0e022af45d38ba1171e1f8c067c0cf15b5022e20283ff01160a5402d80570c5a1a14211868a8a13069c20283ff01160a5402d80570c5a35ac6a38423884605fc298865684532e9c5d084d317322e3c39886590a8e1c1c59f8a05067a2c043618cb915b225bc2c8889d153a15440d38d9b014208a408544d3971e151c37686eb167e010c5028f8112de22746434495816a31dc0d644758ff221143ef85470be22dd405a81ad00fa17945d08ba7043e2e3c55e84750dd616dc41080eb05ee438223acba7043e2af45c786cd0a8e02d403e804311be1f8c51c84490a110d565d08ba70e62208c2a388290be22dd405a87e31ec104fe19b804f16ca201409f8355009e11d457b8495065a31943f0887b0fc620843ef85b704ce28e224ac04f0e8e0d540758af7104629ac21d43eb967e096e3ef82ae827f0cdc0278b6506aa04fc53583ea827f1d1c12d813f0a29096e0278efe827f013c12d8355066e19743a38779157a1e7c5d0886110461dfc3be87e1146629e459486c91bc62d4c39a89a7134226ac8078a4b128622dc46689630832153426980b50ac618e445488d9092a146c334813f032603a43f1867c892b0cb424a858308aa2a6c8b182ed05de15540064563865a198428d84950b06112c54d8e250ac5134e430900f14f228cc3be877f08d62dd47088e390c66134c2e78663094e1eac049813902c61c823cfc04f22911de61eb87471046013c2ae4747809e2872390c8af0f3e248a384c7311b4516363ee8acc87d735fc19bc3550b1a1c2419f832d1b820cf419b87df009e1f841f58b3f153a2d4c57b8adb197a2af2384c58d06aa11d43bb8c5d0cba21ec2d388208cbb1f843ee87df009e37fa2c6c7df06aa1f8412d804f0eee3b9c3ee80eb17422ca459f8bad055e269c835455d8fbe2f5229cc0af1dbd10ee3ef8bb086ab096c0278c8884b72e9c027c4690ef6447c3bd804f0e120d52027c7e30fc215743bd89fd0fba2e7c8bb8ea3015e013c2f88b6d016a06b43ef8887043e37bc1888ab4809f1f842ae89fd1d4602bc3bd87dd173e45dc027831104b63a0c1bd8cc884b73a8c02787e10aba1dec2c68b7b13fa1f745cf917708ea21ec12d88210fbe0cb444383eb15de20a40e489a711fa1c8212dc77b0b1a2dec751804f040e1f842db85a70fbe14e2027c7e10aba27f43bd858d16f61f745cf917708ea2ad412d804f1d0621ec69887df10420fac2d3843a84b71dec32e4185876e061412d458d8ef6) (q (ReplayFast.packedGroup 6 0x2602032c44f00fa019447d8c37183a0dc441182d106921dbc58a84770c222c8c37288770926208417b82d513f202bc55285551509124e2db85a70b762c4c58b893b150911de3ef8b1c889f019461b882305a20d2422784770f422c643b78b151a7219643fc85a300ca2c2223bc44f00ca30dc60e83711046124c5e38477106234e44258ef110061b942d1868d00a21ffc3fe8e6915d22d5c22d8c4719f5124e22788fb186e0dc424985c90c460bdc19e86390fbe167a31cc37105aa301c16889f91cae26ea311cc37089e124c2e4887b06e20b443ef859f0c2211a400486e50cfe20842d38b408c232124829459f986e2d1c7ef859f17e517261b88c650dca11a44248d2f1fbe1d0478c449391f630dc411849318ca1f7c3728b6916de1d74829449396860dc45468af91dda2b9c5358aac88ef208c5e38476889f113c24945a386e21f7c5bb8b1d0b3f30dc7ef884511f63074168859f15d60cb40048b330cfe2ac40218eed152216ec56e8f2316b202842bd8fdc8b3f3584548833f1f8a336c0218ab11f5a0bec6d544938ff61f7c5c2444f80ca30dc1b8882305a21a343fd8b4916d62c7c2278fdf1726212c5bc8827131e169c1968623092e002459a44779cee34e2032c8d3186e21345f883b10e5a28a411b806509261a34356847718a21f846cb447787ae23ec61b83710a8e3f6465d8fdf08ee314403e447791f630dc1b8882308ee2d9c66d87c2892701943d38c371f3e234c1d88c71027a2fc426e884d1d8a134c47d8493182a22ac4bd874f0e1a1f7c356449380ca3c641eb88fb186e0dc47ec84930b3e1f7c8b3459f99b613ce3ef8b7689270c2c3ef8ab080cb30dc7cf88d3076231c409e8bf109ba28a44268ec507ae134c47d837105a2124c00e80931156229c45188dd11e622f446787e108d2271403282d306160c340598b071fb21ff42cf87ad20d213cc5318aaa8b3f167c3ef8e1a8b3f1f7c54882df16d101960d981cd1f3e04f41d8884d08d241ac71a8f1d122a01943c28c1902361724657449385aa0b64185801f036611a445589c50925134e2698a5100d21f84538459b909229e229cc6e91f71134e61b85391a72134c538884714f1134e61b85391a72134c2c1ca5d109629e2269c06300c2017c0248045008e29e4269855d8ff62762269cc370a7234e453c884914da3e7c52488fb06e21b946328a371dda134a29cc54711f617dc2f88a5d14b201a4538807d0a7202840578a370aba158e3ef8a608abb16ec47d8c3705a2155451d89f91c260bdc17d8a4914863eb42d182f88aab1bb41f18cdb18ca21142348741184d14e62a3807d00c6018402f804901020114023837105aa0b6429c8a370fbe25540e48a3b0dda29ac1f18c651486211440d8a488a73151c03e831109a72be451d8a6b1485088e02d80570c59077617087ed03b9063e3f0818f174e14e457b804f09a62e3c5a9807d016a1bb4588819704462a742aa87dd175a15745c18a5f1c8a2cfa2aecb53009e34c42d387e3140a2d942cf8ada8aab088c027807d0dda065c05a8b1116a6063c5d3853909a62e3c2f283930aaa182c2db85a7175a320c83a455596a62e0c71187e32005088e027853905be35fa0c7c53915ee013c26985e50fba1bf45d687e116a61f8c05a819715b62c440c785bb0b7a16bc6f08a051886250c2468222831f2b6c3ee8bad016a2c441b8804f0dfa065c5a98a9d015e0bf418a8947031e169c24645398fc2013c535807c8a6f0cbc80c45159cd63152284cf9b001913c6065801501a20bba269c7df07b1127e89b8611001a0f0c6e3895a892723740e6447581b20bd40fe84750019122e8b1914d05dd11d62d48ace88531d2c4b58428889f21243fd8741089e20a2223c84908d110ee3fd8ab2809f1f7c027440583920c2c245404f957a2e3c3f18adb009e2e0c2028b290fba2eb43f086c9064d10162028abd171e1f8c56d804f08763f143ee87e1174e2eb469286c90d9a1d04510443b957a2e3c3f18adb0392013c5c18a9d06221f743f08bad20522d4a211c7dd0919101672387df157a324c2a3804f0fba1b245028b8f17062cfc2c487e31ee62b6a1aac2af134d0c560d6827586e23322027c7e1157a09d45d38877062a0d5407587df171e1b9441082f7009e1f8c5a987dd175a2cfc51c8c651f062ca21aacb530fba2eb40278b9900fa2dd42f887e306aa101459f8abd0d8e21ac5a943558fc60c5402787df1472263c19985d0862b013c2dd87e30fbe28e213ac27508090a260508cc884eb287402787e304ea1f843468a3884eb2af43d382750ff20a243f18adb0392169c3a0804f167e1b6402187e1067e188c5a98fad15ee3a24050889a85131e9c13a87f90e821a340278b3f157a1b6402182890fc20cfc5028f351f5a02843f18a570b362b6a144c04f0f4e09d4411868d0fc6315c51c42758e8209d43f081ad009e2cfc3f180eb06aa269c6974275809e2cfc55e86d910461a343f08b53016a2f62127c0d718bd022e0cf8cf2809f1f7c027887710de21ec5ea404f9ca61f7c02786fb01161f745d8408b8fbe2e3c168804f0df62e9c12785b70fba2eb414482750e822f9c3f0832d135201f45a98b750be220c41b28371011606b40d28c6314e6074a13ac24f1ac9013e1278b990b6e013c17c8c4a849f1f7c10285b70dd61f74075821105f2) (ReplayFast.packedGroup 6 0x302c5ed8d7305d61adc6ab86b28237000461b818f01660c6c6978371105a13744698b25076209ac269801f18e204f444988d111f605840b28a99061a3cc465d811b169e17143fe8e0f16c216745678bda82cb000461b818f02ca2dfc10a8b4f0ffe030c5798ab91ae604ec4c8416580f2063c0b28d7317b611d44c84165986e0dc40c780b3063620b44698b25076231c409e80011a5e067403b8457145206cc5d18823069235d41e6817b02ca1a340e485550ba905960008c371a5e09ac1b8882d09ba134c00f88ab11ba063c47d81cd06160b546b98991014216a42b981648167063c22b8069174602cc00082d103922e2c6b98bdb13221b7419dc4351d710b46000818f08ae2e8c0de82d08167115c2348069186e063c0598001037a2dfc10a8b4f01860b4655c807397b6264419481f500e5030e0e48482816700040c788fb06e201a454c80b303923bb42cf8b8a8167063c03480c30166208c168834915720cec43e832908a50cee0c78bc0818701a417540b38002063c059806901850bae0c780010187030c4948ab8818707247df8b8a816701a429a887d000206f40c788fb06e2208c1688349153202cc5a780af1dda2be416a8ab915e60bdc1648235045a1f6c02081f5085a0bac32a88268167063c54c853500f221f400081bd11f602cc57982fd0676030c5c589f915720b243ec8c0b0fe90cee3258548816706f40598ab903922e2c061864b1ae5030e29a887d090a373c35282c7087e42bc1f4805c81670b241948235045a01040fa80c3111d00060c788fb06e2208c168834905a60b6417b84890002211418d885d00d202cc19d8a9905fa02bc1888af3169e2ae416486f508a6373c6e88535090b1da43b390af07d10cee0c7837111f60b4c16c80a1000201a4411885d06360cec55c82fb0b462bca19dc823031e000442e831b034e02cc1b888fb05a612240348bab108a0bdc16486f50676121454d8bc08167063c0348bab1782063c1b888fb05a60b64050800100d22e2c411885d063602cc55c83111532168e72d8d728a1b040408285b9008512160d384851d0d02ce0c7837111f60b4c24480011046217418d884505ee0b441a482c9016624a422980790a6a1f64605899088a70b2454d8403085a067c286800d0082114a059c18f00020c6c24482c9040e0b8c1b888fb05a60b6403483d71046217442282f711a625a407485a3034e3a1c18f83ab153624146388485117604e404986bb0dfe02cc6028b3a890b14d46e787d91ba23dfc3dc400180d2063c5d58bc1031e0dc447d82d9000212142d98a99015e167e3f58b4e890b063c5d58a2b09a6115c61b8371105a34bc26e88fb05b20074000868d028e167c73888a30e5a122416982f711a60ec41858a2918e21fec55c823d01262e5481986f5111212144db84071c6116ce0c7837111f6000424482d305ee2c946b989910dba31d454d8e408b3f01a42cf45a3859221f450a459f91f60dc44698c371d8a0eac16982f7031e2eac1dc8af30b3e2a647208d728b3f122461b8d2f031e1cfc5ce88d31d8a2eac1dc8af311f60dc416983110aab2ae466989908927037c04f4001986e34bc356870d11f60dc416c882d028e1374244801d05a6063c26988d312d201a46b98bdb13222e2c6698f9502d62ae459d889311560c4436988bf11e63014000448988d2115e22b8c37031e208c3d384af1a5e1d0403484838fd62e2a22bcc3706e2063c41187a7095e20b42f28db709a6234c47d848300d2278c5d58b71169e08544618b7f11da35cc5e086451ff2177c54c810d08ae2672241cc3706e2063c41187a7095e20b42e280691859115e1b8834f22460a3478e442d87fa10b43e6444f968e17c45b444459456278c5e2418f8fc2027604e87df00ca30dc1b8818f171e013c5ba8b530be23f7c41888450e822e9c0ebc6fd143220820c7c09d0fbe019460e857716ea2d4c22285f1170639642a58a9d0b7a281204ec7df00ca23ec61b8371009e283437687e1032e2d4c04e8b53009e2e3c1b88ba70e8234bc41888030eca16dc2dd8a6b16ca281422b409d809e087c22e86ed031e1e4c3c78e6915ee02746b081d7153a3b4c35485bd09823132123c24707dd11162d985a70b762d4c2f8848880cb1f8461b84450926019427982158bee212c69c4065888a019461b8611089e21e461b84450c220854227c82322a6349469c4215889e01f42498c370c221554346844500ca208c2cf884b0b462abc24b833d042a0b243c78e6921e21f4c3ec809d090634a22d1c68d11f630744b4837113f2072477682f7151e20847e285771662217c68486d3104a1a722cfc37110460d24697900b0e5a3182249c44500ca113c03e8c3706e2208c1a48ef11a5e1cb478c868d0c22402c5a6878f10f21b944928724888b111478c844500ca113c03e88fb186e0b443468611169a1b94632880908ef2a2431c831115511116032887b089e01f447d8c3708ee124c308855518ca20842d38e0711f611dc43d83710aaa20842db85770fbe307416880af15f23bb42cf84450cfe2bc22cfcce7154d1556372846889270194227807d11f611dc3ef8c3706e2124c37286ed17122ac44248eed1a5e386c5488ff917dd124e43d87df06e231944108a910b6e2be44ce8eed00822bac0de8f33156111de1b882f7067a0cfc16a8639015e))) (q (ReplayFast.packedGroup 6 0x1fe3f080eb186e063c7cf81ad1d2e36d2024cd7f0092442a031c78f0f3200340248d7e80c3017c3d089c5089d017e42d882880931f742d780d71042317c4424047a0762baa022ca7900be01840238063008a01242ae8a7900d229c403f8a3b14d6086a09ed0df1f4d04ae30c841c81e7048c02e408585da14dc17a4083815e1644648407f94f2017c030804700c60114024807f0ab902067b281da80ff04ac03f87dd14e901fe09e81b5147e011c031804900c2011402f88b100fe02040eb81df1492078c10681e114ba082404186e510f2327c3f08dc1146e29442a080af0bee03cc87d8828810704f40ef8a4903c6011c031804900c2011402f88b101060214536813f0f66261461b84d30e1206ca0f0c04700c60124030804500be04f445881d7041a077c52481e3040e020c04281e114da04fc3d9898714963c442b1420d85f60c445218a370892082652a87fd14f1078e10388450b3629b437281e305ee0c444108a370b76160a0f1c59b14da160c0f0c6e500fe020463282050fc228dc5268a51015e164407988c5183a134c7ee8a47016a29620efc37b061608247f3913883af018c030805f009201143ef8afc836b1f8c095413d827a04aa0d9ca471d2e296209ec7e303c229d4041806300c2017c0248045010a011c09e8a6d046a25543a086cd0366078453a8a3f027a29b4023804900be01840318045046a25543668741055d04f60da81e1027a081c3c781d703be078c53087550d4a1fac83d8e6904ca1c8c5dd81b909c211ec85187d51836127c163825483c7077c0eb8a3f03c229d409e82071e4e09940f281b903fe078c1688a4906f60832168c1e114ea04f479381e503c623942698a47077e074c0348a711d2e0cb443c8c6304ff3724539420d91d2246c18591390413213453c41df83ae06d451f813d040e018c030805f00920114023820903be2552104c78f0eaa1a943f58e69177611ec1fb8c1a83bf09cc09e8f271d3629e409e81e114ea0d9479381e503c6239461b878f00d229c474b8a5903be2114425884d14ba29246e190da83bf3f7c3f08a5083af1e3c51f81e114ea04f4031806100be0124022804704da25540ef820903ae078a104c3650106020447288e909a6246c5238771139a0eac1c48a4906160f720efc0470092017c0308063008a04f413689550f1e28fc0f08a7503be07940f188e509a6291c1b08bfb0e4a2794093871c83c70724041807f04120834185831306221b4c5248a71146e3f1452641df827a3c9a0daca3f040e018c030805f0092011402389df046a25540ef81e3036a09fc1688c5114d90b460f08a75027a020c04287410d9a1acc3bb87b1055f3d0c4c3426d8eaa314211ac0690fbe29c210dc7ff148507863ee812a83af079479341cd8f1e1d5c39287230fa61f443ad82910a0a137c165800d13ae017441b815317d2266a09ec0470092017c0308063008a04f44aa812b0d76020c03f808501d61b9437587dd0fc207245368a4d14ea29443a084271cda25bc4b88969126223ac4c28473041a1ec42258c728367166c3db419781c2445a0b2c6930a9d04f636f812b94e21fcc53c40fd833e19ec3c8896c819f0cd474340c384960d82027c3d9007b04ac02787e1018634c459487dd175a394c1bd85b701fa320c5a9816516ea3f7c4d385ed153a00f44d4898914962e9c3808a190fbe2e3c3a080cf17321af46868c49083206f41368fa10469033e061812b0b6e1f840278d3116521f745d68e5306f603f46418b5302ca2dd47ef89a70bda2a7438085f1019e1174535866f15ee067425a80a10af104ae3ef804f027a1f845028b5301861f745d6812b174e336c3f180fd0f262a7456d867f0b4e2bdc17e8b2916ca0dec7a8412b8fc62b6c3f08b53167e2eb45c78741032e04ac54e4197809e04f437687e1167e030c1f18c650fc621145948adb06aa2f4209ecb8f0fc22d4c59f80c317321afc2918b650b4e03f45d3813d0fba03ac5d6874104522a742e8898e827b1f845a98b3f009e0ce41a08adb153a2fd411440fd8186013c43b81d681871f843ee80fd174e065c5cc80c3009e04f40d987df171e1af40b28b531a4a2f6438084948367203c0cbc04f027a0d0406181651706364c5a980fd0dda29ac3ef88210fba211410d8e4a827b04f454e416580fa1bb40cb413d827a03ac5a980fd174e030c5c1804f032e2dd43ef8f55171e1f744a18bad134e00ca09ec0eb01fa2e9c5c1804f0df21c043768b8f167e01f41578b75134e00cc50e40fd81862e0c02787dd092e1f845a980fd1ca61f84061804f0dfa1f74364849716522eb45c18d69134e04f43ef82af092a2cfa09ec9ab12c6269c4a180c3009e1bf43f0819716ea2d4c24b84230fba2eb45c18b650e6618cc20c851b04da1f7c6f040c38fc2030a07ecdeb01d5030e06185ab104e013c5358d8a81871f7c09e85af16ca013c061833d0b1a1f7443c82c9175a1b246f0880112862e644d38c3d023620c407e8caa827b1f7402080c316a61f7c5d68b3f1706013c5c7811b14be2e9a08dc33d10f20b2437e86f10fc608d40da81e0818703ac2118b2907d6269c3ee8bad0d92352a059c5a516bd00060c783d900d2046c0c78457174630dc059831b1a5e00044118bdb1322302c09e8b7f042a2d3c0618ab905ce334c2ea413d8236063c22b8ba31322) (q (ReplayFast.packedGroup 6 0x2e2a18cc73f0e7a07aa18ac40303360d8a113c22703d5011602284448627011473842fd808a385a015c02b008a27fa17dc04500562562175c045005622e216fc0450056107a16ec04500563aaa16ac02b008a3da20a0c02b02810226015804501110ace02282b285a3011430242cf8056011416e42cd805601147de40a7808a00ac05342c3805601146a840278056011401342b9808a1482157c0451ccd0a26022802b0aa509ce022802b1c4d09560228602846b00ac532423380561492002c02b000908c6022802b1c6d089e0158888843f00ac0228bc28437011401588ae843300ac0228894841b00ac02288a88413011444941f7808a22aa025c045009507be02288a483d7011445141e38056011465a41e199b63f1412d41df833a21dc2dd810910421efc0be868883b740540ed405192d230dc0ed80511051076e5c68b51167a1a620ebc7d7012a0b2a0e6c2f113320bb20dac4230f7906ce1e0835e83370a44520418f834e28d20aace090d11047619489b680ff35bc017cc0b21f100ae0158069145500b6377845b0b5a2bfa015c02b141e1ff4519402b8fc601fc501802d13e6047450f8dc1140e1f7c50d86d3005e00ac4fb8155085500b603f818f13de047450f8dc1140e1f7c50d802b005a1f8c53589f70fc208c45058591084e02bc166407f823a287c03f8dc1031e010450387df1436066c3f186ed067a046c3ee80111042289c51781eb043e0cdc2d386cb1426269450b419b93e6047450f8dc1140e1f7c50d86d3031e27bc3f189f706223c2c0aac8e512d21f847e18a0a80ff1f740cd8a170fbe286c03f85a10b5e16ac4f78a07145e282c52f8a2710f21f8c5018a6f13ed01fe517811d143e06cc5138a3300fe05544f9407f8fbe286c08e8a1f0dca01fc36981cc80ff28cc43c8a030fbe286c3f189f7033600bc015842b00fe23920d9c11d143e06d44f986ed036607362e38a06836728bc0cd8a170fbe286c52f81b2836b1f7c50d811d143e1b345198db3036a27bc0c7c11d143e11240c741b5940e28bc3ef8a1b0e82066c50b859714b624ac61b8cc503671f84505419b90ee21bc43d8a33144e28bc50181b3033627ca0d9c11d143e0556535815483371f7c50d8bcd0fc627da0c7c9fb0ffe28ca0aac7ff13f5053e325886c823b1fec51941059ca20f44151822680c7094c1258129023e12dc02e404980c621cc3ab80490f1e1c8c082883709c604744c589d30c1614fc78f411d8eae1e3c3918873020a20dc27187dd0092244c55c8725167603743f48ad70fce2d3c85186b9001606e414c8a9903fe35bc42884bd0a0a034478f90ef1d350416024878f0eae1c8c48980430fba2ae43928b3b01ba21cc3f48ad70fce2d3c1c589d707360e7474d84b70966137c3eb86b905820fc41fa800b08ca09540068a99056a035c08040dd9046433a024c78f0091018e3ee8990809321cc37387571f720732023c7dd16e100465358d7f00220cf43ee87e114d61f8c3ef803d08ba1bb40718047193e31942d7884510f2047457f82df08c2118c5e3800d01ae066c2b78109020a18c41f78155008a02840b08bc70e1a1ddc3c287830d6607bc10c80b70bb227341b28273074e01746ca84cb218220b44d389a11296250c466855110be16245978a071666173444a8421126e12aa023c6ed01c6004453587e10fc61f743ef803d08ba0104024846108c6003408d80470ca2063c06e80630eee1acc0f790ab0bc6177c04f84b911b5018e3ee90c1023a1f7469287e10fbe053c031899f0ffe304452f8ae081bb1f7c3f180110dda038c020811b0092118c22e800d007a29ac0238651031e04743ee8d2508c213fc06e85df03de179484f877702a9063e0cf818e823719fc08d4047808e067c326818f8b4e21ec85b40478fba1f843ef8d25023a011c5448b51168a2d0c5958f190e823232023cbc70a821ffc0238af482ab018c3ff80e715d1018e3f087dd0fbe2d4478c874112a1012637680e300221f743f08a6b01d61f7c01e845d17fa39a43588799001a38146b185770b4e34940248bc7023a018c6ca815506ca063c6a98e3c831f250c4d3882d218105566e38f7706b9018e0d6806306e2430208ec7e101d60b0c5be4063978e018c4d589630ffe2a045708ae917ee3972031ca4f21810126619865109fe30bc06e40118fba1f8453587e301d61f7c01e845d0dda012473486b108d21e64006829701c638142d385af02aa0044328905113e101265358d7f00921174376846108c6038c006804100c6004432685a718be03740b781ef216e205487e401194d61f743f187e108d2320c37680e3008208c407587df007a11740aa80b5023a0eb48a781ef0022053c26c82cf13a105562a08c83178e37dc02f89ab1296258c15c80af0ded047606e8231016a42ac1d6914f013e053c144406388ba003453587e10fba1bb43c78f2703de037462f8063016a194418c90ab079a13540fb862e80c71f7406e8c5f091a1e3c07187e304621f84075803d178e37dc031856f1026055408e8bdf13ca28420aad15b054e027c065805902aa14fc0c087d107561cb42b489a7135a250c44f8fcf1635018e3f087e301d61f748428179013e02845f58314809329ac22e86ed0682018c35981ef009235fc756910b0b5e08cc06b856f02f205cc04f8109016e08645ef8ddf2145) (ReplayFast.packedGroup 6 0x151c1ea81ad016a000c075805f01ce075c01e884b0bee1fec071814d14de3d5458f894310f2269c69d827e81c700f43fe80eb0fbe017c07381d70bee29ac07186531c362aac1938b0910f2084410bc6d31d4d038e0738a6b007a1ff42a383d5035a02d400180eb0fbe075c0718e1b15162aac1888ea081c7017c372854707aa06b407587df01ce075c01e884b0bee0d5407180e10796354c1778943102a0cb44d382170f1e0cda1eac0eb0fbe017c07381d7007a17dc2a38215134e250c72c87fd029a1b941ea8d5301c62a2a1eac0e703ae17dc075803d042a269c4a18e590a8e017c0a68a6b0ffa1f7c3298e1b15560c9c58488791f8a08442c08d08829b00f43fd880b0ca62a4a02fc14d03ae039c02f89a7128603ac3ef803d109617dc2a388231cb20f54329849b1b82354a1eac7df0fc600f44138a6b15a905362a381d701ce017c4d088cd007a02d400186350bee173c08685cd0942212c4d58963134e250c3f184691a2a03ac7aa87df0ffa05341968c6321a60efc4e1836303720f5432980d1104e2cb421786d487ab00f43fd87fd00063d542a387031aa63704545414d85c600f43fe87df0ff6255c00180eb0fc6208c442814d07aa08443818a6b14f9084601e87fd0ca60ccc41385651659053654286531361017e01e84690a8e03ac10a81ad016a000c31a87df0bee212c19b870d105a0e041b28dbb200a1f8c02f803313820cb463183bf03a609fc593810d1b5229cc40985cf029a254c48583fb1286257c0cd8f55088a372c54841ff8e823482073c7df01cd046604981390231039e4c781d7007a10fc10885f701ce07fc4d389430ffe2b846b38aea83ff21e4372884b200a0cdc39680110f1e3c9c3e88293137e07fc0dc872681cf00f441180e6887f075c108803d0bee304482c8d671286269c01e85f70ffe1f8c21f44459666275468a8312842308444c7443f957e35a456f41d78ee6075c6e081d7087e1dcc2248cc2887f03ac5478b31007a25943ff8ae914d62abc00584f2885b15fc553442b8fba0fba102cd310409107e325904487df40bc1f78dc10fed0fde094835c87df37dc1f78abb14d61fda1f7c7df0fc2081c6fb8bad205a1fdc22487e31c910fb616681ea87cf012c49e43c38a260bc40bf8c5a816702cc03e42a985321b4210bcc750d660fb48ad82171a4d079e477821e83bf02a4058822683af0fac5ab41a188b214cc24e416d82da05d40844047800601a45b8400388561f7c2168b6700062ed41548b6e8007000c0d6842d16ce00f42158aad0fbe2da440381a116de011c43b8b7303ae077c58c8d5b06d61f8c56581c919ee0c2c874872d0d5a0a9c0f341df888a06843f08b4316de10b45b3842b155a1f7c5b483f716d6119410288ff165e2f9c7e141d78fc21f8c403804716e600f44268b1916de10b45b383ef0b4e0fdc5b586e505f2115a0d0c7e31596068420f8b728343000c0d6803d08562ab43ef8b69176a00263a081a10c21000e2168b67007a10ac55687df16d2107c5b980030fc62b2c21f80091632341c4268bcd16de21dc1548cf70e5a077c1e583c90f22003429a907703ad077e20f8b73007a002458c884d000610ac55687df16d210b45b387e315962f345b78877055233dc396843f1a0e077c0f3c4851af5077e13c8de5075205447394009887e0d942158aad0fbe2da43f18acb0392107c5b9800916de1d745da874119c5002621f90db085a2d9c43d87e31596000c01e83c303ce0fc40048dc30dca35ea004c42b0012010c5978aad0fbe2da43c881df0fc22a340058b4283cf1d6429d82a910f610ac55687df16d22b2c0e4896d090a1f6c3c886fb033e34f4201833f103e04ac0f343c3a1b61d641e183c107ce1e44045443f890610fa045c96d0a6a14ec045800c890710b45b38483055221dc2158aad0fbe2da43f18acb0006107c5b9803d04fe2c644268cf70e5a12241e583c90f22003429a847903ad122643b8d9d06b60d7412582511446121410082f502ea1e44622800c890b1b943c787d289071f8c565841f16e610b45b3842b155a1f7c5b48b6f179a2c6443d843f04ff0cb463183bf04fe074a240c87b034e411a239c74105623fa2001c0eb083e1f7c6528b6d16e610b45b3803d08562ab45b4800316de0aa45e48be7135211cc5f88b1888e71f7c5b4841f16e610ac556842d16ce000c5b782a9179225c4481803d1af611962158aad0fbe2da40e487e10dca2d0c6328f0f15190aa62158aad0fbe2da436986c1165e08145b540038fbe2da420f8b73069200f42158aad139e2ed4424877b1e221e744b38be712d225cc4d4898517fe30946a28db7228a3c5c2678383055213dc0f588ed126608fc00184a888bb212c6d644538f06087a216c42d007a114c683445790f210ac3ef8dc10dca327c7524453807a10ac55687df16d20fbc2298a8d01d6197c59785ab1b6635ea229c03d089235ea222c7e3159510fe57387ff007910b63f08b42885700f43ff8ae714d635ea20fc807008d0fde3fd803c87df2d541f5c7fd00790f8e36c872f09023c420c6ced71dc606321eec9d710e90f6674f8d5518261b9c3ca8dcc875b102400643a7847608e417d439d8f321caa1cdc2e9013d0d5663a8c0b210e003209fc56d08c642da03ac13f00e90ce67c88da6866f1ab4414407580ea2e7219acba919d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a24111815d14f5014e0ce80d5021100e643b85bb18ca069c19f81090072014c789817d08061f3c2124053867e069c43b83ad013100e62dd81a7067e04247d6887700f214d404c84250d16143c28980f702ba105c15a80d08023008c0089165007100560d380d905823a1c20188d502b6080c14d81bb002a39aa01cc01100be008c12785bb0ade192c2ad898e8023017c011824f000621dc0168011008616ec075854710461b9463a8c0b18ca208470e8787001a1acc17b80d318de0a4c2b786750e5a040c0508beb1bde06b2001c01100be008c2dd80eb0fbe00b401e846900a6027406d824f02b20034001833f103238bc3c38265164e124409f803919461454272400380be008c06d824f00a60564006809d005a004402185bb01d6151c41180fb00c2053411b8299053a057c471810718aa2fac00181ad072617c444b415f80be008c06d824f00a60564006814d053200444ef88230a8e00b407d87df16b6161c8a786ad0071056632584ea829b03ac0308b271046151c02f802d0046004402980db01f6027423487df007a04fc0a6872d0e4a1ab20a6c05f007a208c2a3802d0fbe03ac011801108d2014c04e80db01f604fc030882b135a227c01c904b035a0e4c3ff915e807320ac4d38a4b0fbe00b40088c8f158a02742348039007904fe647879b0d5a346c562813f134d0186411854700be00b4011801100a6036c07d809d0fbe11a402185bb01d600f478983791fa2121c1e683d301da02d414d806109ca269c82c813f949600e207dc0430b7621ec0d38b811f5a04fc0848da90c9615ac006883301f62c3c66c40fb90f616ec1b1815e81b702740118469005a0044021805f0b761f7c411815902e6026443d81a7067e3c4c0b68314813b014c0118469005a0044021805f0b761f7c01e854710460ccc2e88ad502e6434c1df84811f5a07ec1c484f080a711a400880eb0fbe00b42a3803d00fa10ec27380030be22ef4460401180be008c3ef802d0a8e00f40d48cdb000611a42f880530022300c273401180be00f42a387df0352000c0118cdb08d2014c3a0900d134e292c016801114d6416401cc7ff0071014e3ef803d0ff62e145358c10804703ac3ef802d0a8e00f401181a90006014c548843d015e140435680111181014e2a387df004606a4001802d007a014c04e80db0a0216442738a6b20b1036e2a387df0352000c2f880eb005a017c3a080db134e250c47e8ccb0aa22ce4349867f00d62c4a06dc7df0d5a00443a085470352000c075802d00be224401e84690cfe1f1204ec0530a8e1f7c01181a9000617c4075802d00be0a3c2a88943134e22448068a850e8219fc54b4053804603ac01e80af0ffe1fec5408a6b1525008e07587df005a151c02f803d013a03ec00185f10046269c80687410b0a21dc06d8aa08047292c4a188fd029a10b40e481d7015e0c442a8802305b60b5c029838105a9075e0e48e61150d03ee04e80eb005a075c4d38a4b01f62a1c7e18a7c81f702740eb80fb134d075e2a380b5035a01f407587df00be00f43088d2f08d21cb435688770dca318207dc0eb0a8e02d40d68371013a00b44a188fd1dda10b204ec0eb0fbe00b42a38a91087a2ac4057809d128623f47ee8003016a45740d6409d8fbe2ac40758a91062200b4599803b0a8e10f402f803d134e03ec43d809d154103ee2a380eb134e0aac48c890d0fbe275401e8b1d11223e7c5f880030bfe1ab405a870d035a41cc7708ec50625027607580af0fbe151c19680fb089e01f405a81ad013a37bc462872d0d5a03bc4c580cd15360bba07dc0eb0a8e34e441681ad06ca02d413f40db800617c4016803d1a723e7c7ef81ad06ca09fc06d40b3884e1b4c34a402d8fbe017c2db8547005a21dc37d88210166096c19880fb1afd06a603e801103e503ee108802c81671bec29e81e11a6241b4102803f0c9619341ab8e80805b03ec0d6805f0a8e00f40d480b3000600b46988dc101d6111c1b88fdf08d2269c3fd843b14962e1436681fe805b017c2a381a90166000c3f180fb035a00f4576914f1fbe269c47e802d0ff637048ab402d81f603ac02f8547035202cc00185b70fc6453c01e8aed1fbe269c47e802d0f8a32ec70187ff068217445e5402d807a00b453588111bd906a641187e301f6075c01e8aed035205620ebc82300be1f8c07d803d1a62111c0accad5007903ee02f8547016a03ec0ac8d7f1a6221ec2db82f903ae1bac193415981f605640d4c297104d05ce01e87fd02e62b220acc05f1046151c07d815908d20fac075817396b22aac5e68b1682b302d42db81e10a7a21dc3f1820502e61a0434481a904462f740ac81711f9105ce2db81e110ee1bec41082250fc602d432b8dc702e6214c6ec8f4a844b14f403c81a91ba2089470642058df614f4102906d0aae144c22840fb842203ea1abc357001a13bc63d421180be37044c785b70df621dc4108f8b065a096a07dc05f0b6e00f407d8dc1083e1ffc5e58acf138d03ee02f85b71b6603ac2a380b5000617c401e821115da1f1407d8b89080a2ada108c05f0a8e02d443d8211131e0c9e19683bf04fe0bbc176838914e6458473982008423017c43d8547016a263c0ebc32d077e09fc17782ed070e0e245398363053234da0a6c021003a1542073c4f709fa268a071c8cd0b9d009e013869680bf) (ReplayFast.packedGroup 6 0xfee03482a887df302c7b843eb8bba011a1f4c5e3008d07c64368ad103e202721eec5750a0e322c233409d81b20cbc178400380060272038c00300e1021e001808687ab000c31b433580060cd2039c00300e50f4e0018df0808b000c02243cd8006213a1d9c0030b810eb60018612874f000c5f2439180060e42036c00300d90e6e001858a8727000c73a4381800628021bdc00310cd0de600185d486db000c663435780060eca1a8c00308fd0d1e0018dd2868b000c5e0434380062f6a17fc00305fd0d0600184ae867f000c4c8433d80061d42199c00310b90cc60018f24865b000c219432780060d4218dc0031c850c56001858e8613000c4344303800640ca17cc00311690876001821c85b7000c77e42d7800628b215ac003068d0aae00188808553000c55c429b80062dfa14cc00313c50a5e0018b248527000c5ce428f80060d12141c00315e509fe001887e84e3000c441426b80061fc2134c0031751097e0018b3a84b7000c5b0425980062eba127c0030b8509060018b4e847f000c54c420f80062e520edc003171506b6001870a8237000c4c8905f17b5001e0018b7f169e045c003858916763e544c840078006045c5bf8ba9169e0f5c441885d0236000c1118635008e18c42fb899117b620fc3c78f95167606b449f89431142269c40e8d691052089456b872d1a82131c00a8cc7000d06b600189910f1e34245c5826d0dba13444cd411b80062d3c2fb83d713221e3c7ca8b3b023620b44d389ab1286258c68486611716146c3aa836d04d9046e0018bdb1322334c55c8f9516761e3c2fb83d706f60dac11290cb084e1b4c6848945183a2f9c4af86950cc21cb428d8f9b0131045e0018d7281b71d2c0288e3912be133433040d580763c0a037c00306122bcc1818b2480cb000c5d48b9d1a7e2e2a01ec00313d22e7200ac72500c61c8a008c00313c62c345ce811702260842001c7e300ca1f842158003169a2b1c01e801501b600440d687ff1e320354365800914d62aa2032c7e1002a01943ee88790dca0fbc001811b00de327c70f411b8fbe1f843ee83ef0006019400a86e518ca2a2406d811b155200ec5638311002206b400088e508d62d1c4dd84770da6083c47f81e517ce3c9c0ed8b4a8237036c2358065002a1b9463280410fbe046a037c7e10fba0fbc001801500ca21e4563803d00de1f7c5a386e510423bc400881ad06e2036c23580411512046c2df876513762aa418884d880df0194196806e844f215468a40db8fc2089c06d8b2a844f1f843ee83ef0006387c3ee824e80cb0194211803d002a1f741f780030fc600440d687ff01aa1f845638b151c3e00041d88449122e1b3a0f3c717074e1c520dbc7fd044503a63fd822280cb019401e80150ffe29ac06a4065802206b401e842b00061f8458a8aa90fc62b1c00a8065122e3b845a688770dca03a454485bb10420ccc03740e98856000c3f08011035a2c5455487e3158e00f403289171dc22d3400a80e91c3e1b9443b85a710420d0c567835482b306dc13840eb83ce08fa05ac2a904d20d7a008c03d002201be3ff80d480231f840084051986e368a008c0b50fba0fbc0018241162a1f7c075822715523c643f189bb00220cb463183bf22c6434c0f281fb1c3e0fbc00180470892370407080df15122cac89d831100761b4c0ac820f178e2d1477888e5186e01446d19117097a01ba120c0110fc6089c3ee83ef00063c644dd8aa9016a03ac5e68b4d0dca00f44268259151209041aa80e1132a317c4d38bc71a9509661f780030892387a008c7dd0021093e1f780031b82363a120c3ef0006387a113c7dd044d004600883ee844f0fbc0018a6b1b1d06260c483b707c108960d68b0c844700f45d54211894e128c113420583de14aa07cd10305e9031e06c8e4d0aea11840638e4105ea0f3c07c839b0252355a101c1f51baa07fe54d8d8283e7118c12c41e186420bb205dc0e10ae901c605d8071068d075e3e986730fa906ee195848a835321f46e283dc82e721f40b989d70c3e14ec3b5868707ea1f5a0b9c87d01e605cc4ed87c91b5d05ce29d887d04be0f743e7828281e721f4016883707d2276a031c2510496018c00684b3214203ca0b6c3c11be5059e3a581ee82bf340457d8c0882bb010c68840f79de603da0a6c7b50f5e09ac26b81ee827f302c83d41098f1e1f5207dc17d0d0503de119866681b7000c21540d58fc2201c57180032069024e2e785cd0126129c25182dc813b0c6c415407d87be059c1f240618b4a116c3738cff1c5e037c2b84015802a10aa02fc4a30bde173201cc3210a7614d454d8aa2805b26344f540238592366a00ac7e1002300f46cb8003807a000c42680110f8a004401e8003109a1f7c3f18ac316122c72008c7df00be00f40018849005a00443f180148023008c00887e300be16ec3ef802d0a8e2d0401e40238022209c02f803d005a000c42487df0fc611a43728c6505f2151c550401180be00b43f185a70fbe00f40018849108a208c2a38011004611a43728c6505f22a82011c33d0dda2082008c7e30022005633f846880231f8c4228547007a11a400885bb00fa010c19f8fad18ca069c084806102fa00e400a824080231fec59a40038fc6017c01185bb000621dc008809d0dca3a74410409d8022209a04cc725211e1f5a030c10b0426)) (q (ReplayFast.packedGroup 6 0xcfc015831f0662076c3f68e8d04821e541a18349836a0a5c14d8349044a0db401b811686930ec477487fd047e04ec12d43319ee20d0a146c7e5066503ae14680ea811f0d0c08b832b1a46393c09a808e863f00ac3f581da85e703241b142ed809625f43a9412f8942129a071c0e3127d03161df835b21a61b5c1fe8da5018901162bb8e4d04b100ae19f868d06f20114266854705260a6c097811700560e6c2c4825f1d260d0a015c1170536179c1118635044a1cec14c82ed127e307460c88cd12be17342e783430e1e1294086891f036a0a5c42183b500550bb62f384330a9a097c1a18e93047e02bc102412f822e1a341bc87e9025d059606380d920be04f2097c68d098613340878379008a08943968e8d025e0a5c1a182b7047e0b5409e809d118a307447d816485ab3d6c1e481fd056a0bb215bc3430237031c06c813d0792046a118c4d7068504be746810f10e60e2c10585e50462097c0978457055108c674f843f181605b410bc12d06b90596057830d02ca345a105c87317d904be439838b09a63cb441b879509d1043e2a3829b073616246a1825e813b151c14d823f07a603347c440458d1a1334149822309860de439d87390536027431883d50c6a18f431d87e91d1a0cfc09780451496250c47e82b7068501167468293053224344bb8045069a082c1b783ec808b3a341a4854705360a4c14c823b047a087c15781ef026e02c41b78331021a043c24f83e9008a1234203805d098a23c42828463131a0e9c17f8e94825f0ee4097828284170d4c38d810d09420fa204ec2930d1a0de426184cd067e0274102c7e91d19058e88691050dd207d472880e1161e0d6407680de827b1224235800c813f179c4a08d18813b0d0c111809f013a045c3bb873b0e721cbc14d872d041604f426f887309a60aa40e4816312ce398474f825e82c722841a68cad06ca08fc41b85e509ad04f63c587890eee0a6447c89011142258c1a6835310720d941b3836f052e07bc43984d3043e20dc15481630bca199410b8204813b027c1a182230e5a045c105813d044602742f2823112ce24fc47c82b789be0adc039813b1d260aa4730825e856f1a342a3823f073602bc2a78cad06f62f4c154423198322284421834d108a166204ec6a70536135c11f8e59127e252460c89731142240c421871b09be32b442284a105520c0c164809c827b0a6c14c85e709ae08fc7aa893f1292250c60c89030462210c26f8cad06ca211415488370dd22f4c164813c84171cec14d829907760ef409785e709ae08fc1058f5505f63852105c5e709aa254c76b412f87620a5c1d58547053604bc1548eb9047e197c12f86e706aa1224104c0e107a507a617b83111c8208fa04fc223013e0ec414b834b075608f411d8343022e01cc75c83b1052e0b8c35385470e761cbc14d8299047e0e6c057899d11fe240427388e9113a0abc2a7812f11c223d434782a903d20adc188820a813f08f438883430e761ce414d872d022e027c1b28367052e21cc03988370bca139c26b823f195a345c15482f7059226f20efce9304bd027e08b82e306920a6404f810d0662243452588fd09be0f5c0398ea905a6267416c8209047e02a44838e9305aa0c7c12f86d30d31027e08b822305e6137c03982d3133a0b6417b823f0142077c06c840705e207ec04f44df853606d414b8ee91c2608fc09d82a885e70a6c47c8c19108621140da84e70bca179c41b89d7008e127c28784df0912302c179800c89cf240444e8e5909cb08fc26bc13b1d260aa410b825e80e706f40e4807305511356058894311fa15443498ea889a721cc29c41ab862208fa097c329059221cc1d5812f0806016485d82ef01c206aa04ec32906a60d340868365008e02744de44d18ff6083a267c7fd04b51336346837909971f9c12042ff9d1a0bfc16d8f71055113261d884c91366210c388870f069a22cc2e644c991a6242c0f1834c898f1ffc14144c385260c3c39781da89832bec2ba430585261cc41874301860a0a0c18082a8827f316c09f44bf8dce272225ec1fb139107ce37481f503e5107e20f800c853f30fc14f89e689772b44436445190ae11420c2c84d0309005667c80148973192c351405780ae35da25ac5c50cad12ce2e2862c8027171400941338b8a04ca258c5c50c4d12be2e284c88953171426140478bc2011a253c5db008d127e2ef8046893b42ac02340c98192011a092c125008d126e25d8046892f183c02344958c2e011a248c5d7008d04860908046824f049c023412d825a011a246c615008d12263288046890f192402344858c8e011a241c645008d1206306804688ff182c023447b8c12011a23bc607008d11ce25f804688d7193c02344678962011a0a6c4c1008d024e25c8046802f005c230890e803b007404940db8bf6036a00fc01f02991196431847288af1b4c7ba42eb9dde0baa228c77b1d1d0026366800880ff1b9c03f4185861a0612227c8651c75112639b8fec831321640c441df803a077a16fc17f153d008601082de85bb007c16e42d580420b52223c3c5147906ee54d81ba83431b9c0d042678dde099a222c321176510fe3ca8a82887b1e545eb443b8b521742219c5e71acd10b6371876288572184803442580c2291220fc5a5083d018e1298062884701a414c4405882211ea0e7c171039d) (q (ReplayFast.packedGroup 6 0x21c430d847f13d6187c310833f0f2a039421f87d703b6097c162827904ee0aa408b824100f62b446df8463095e03b40a78575047e3e64174800b05c23a32079c02b010214d401683430e5a0de419f80e580f601e43ca86dd21b2164c17387d508be0b2c13b86a50fd63262040c02b010219ac336872d022e2b4432680e513d60aec09987d681cb0d0c07283788103045c040834300561cb40798379067e066612089eb10e2076c2f2806104be0e044368199047e01b40068c0b0a960aec4a287d70fa624bc28d86bb0dd239bc154419981c2018412f82410bca21b4567857505e608fc33b844b0a962514497817305520b1463f41738da63b520a4c461082d03ce3f2834301ca0cfc1a180e102c201dc040802b0e5a00b4079817904d2179414b82930532052409b819902a60c640c088cf07560db4112822305f20dac62082cd134e26a44d0894311fa25e460c88a105b2210c1a782650435052636e80f302f209a434685e5052e12cc27686a50fda432c0de8159029221b4205823f05f21c1411240f381ca038456785750cf219dc2d2833f0dba11843ed8c9904ee1a92072c08b067d0206040802a81171b741aa40818c361fac1bc402d805a09043f38379011600b6072802b10fa0d0c396854702e600b441b826901021a1c34280390a7614d42bb8e8d153610041ff82c705820bdc195805d001a08fc00983b3044a03847d58121030102060b9872d005621f4016883706f2067c12b833e805b05cc072802b010200b40cf867b026603ca016c02b010227ac163834302e621f42008a9b005a0cfa040c1730a8e0394015887d06861cb41bc833f005a1b745818a9b033e10c41ff8321022e067c36e887d00c2038464e83cf19320204352417988f6120402e41738a8e045c0b9833f005633541bc80e506861cb4030802d153600dc36e8c9d19321a941aa87ed04fa24e40a241738686045c2a380e5005621f4396817302f20cfc0308355078e067c07080370d0e30d41e78c9d0a7602047944179932e05ce072802b0e5a0de40d4819f034e073c0b9813398160cfa016c02b0a6a21f43968795005a1f4436e837881cb00ac1a1872d01ca0de408b887d15a20f14160813319c220da099c9d70a7643fc19f40e58fca265c1a1872d005609a419f8b03048e2c1403b848702f205f461a83cf1d1a1fac84a80e50d4235bc12082f7074e0892072c7eb1ade0c9a045c7eb0481004e015887d06861cb41df820b06f2004c072821703a60d6c093813300ba0b1c121808b001a145c28884a682670efc072835b042e21f429d8331001a121423384a681cb0efc43e90db0a7604cc1b1812d01ca40642418201094e0a84233800c81cb14ec43e82ef05ea0fc41f982a103721a1a009c72d04160d0c1bc802b002621f407289830dea0b2422381be81cb436c29d820b0fda3a34134887d047e0aa418880e504020a8456886870d02060c2bb85a50b3a097c120803b015e313a150c2c105421f5a100d0db0a760efc43e90d305ea0fcc20e85670d0d039686d853b04b6039487f8801041d03963f68e8d047e0aa418890db0a7621f41ac86870306067c1f983f5040203946314359a1b60efc43e81b907e2318c518817d04af1b7458141b98a7631a43eb880d0dba1e92099d0db0a760e1c1df887d0662095c09981b9039a0bd41f980e502fa1a1a198c2c1053a1f5a099c38704ae2b440dc868707e6434a009c02b06861cb410583790fda0efc43e823f03a60d6c00982c70582095c6d280c505ea0fe40ba9019001a2b4448440139d1a0efc43e8401034a067c00983bf10fa0ff419482f70802067c0d2818304020cc44b6853b00ba090c1af82a502660ba433a87d30dba083c40083dd04b50cc603d8f5d053a0bd41af8133227d0806154820b04d20efc43e808b001a1e5428585171b9e083c10086810de60bd42bb825f019a200401d825b01e216744628241183a3ff218fc535090a1a1a094c12903010b6636e868d0482154420c86a5219606f416c42f38aee413c03642dd882a3b7210dc64104350a3614d8297036a3462132c5cb1ec60462054c5cd1dc6198a02fc29b0b120a5c0da835105b635a474a84d9134e02c405489431d7a0b72015c2230056432c015838b0056076c02f8225067e1b7408b8c7506860d541b680e100ee0f3c05e422787d2127c2718a6883d300341ac826505e5005e00b8c9d09120d5202fc02b03b60a34015831f04820a6c02f85f7219d017e01581db067e017c36e838a80bf0cc418f805f00560cfc149838b022e076c1a182270552090414d82990f4e0d5408780e1091215bc2ba83d30b5a112c6b7825f052e0b6c1d883671d2a02c405481e905da35a426c889713560b74389841b081d07a639e90ce80bf0a4c01581db063e0cfc08b8343044e090414d863503d2017c4a9890b1286257c7aa8e6303be08fa113c73f219907a614d8635063e0cfc12082930056076c14c81e90dba1b84187807504be1624113896112be25744a1890b183233b42e68843094a09ca0f4c29905260a6c31a836f052e0cc418f8343022e0aa4015833f0482433c21a83051d7207a408783a79f5608fa198c02b06620e2e18290ce86df0d9c264435383ea37d2198c02b03b60cfc1a58330817b02f4350846102ea05e42ba434b8dc6045c1a1842d03ea0d540708c3a8663) (ReplayFast.packedGroup 6 0x116c2d28e55181a1bbc3268ad11c5e15c42a1913f01be0a747e8836282bf01a401640cb8fca0cfc08b806903b61f9c120837b04be0a5c06582250fd23a341b3815f039b089474683671fee0aa20afc15f00da07c41a1415f9d1a0d0c0f8811f847e02bc1868f4e8197074408b80690fd20d0c3f38123023e086c7cd8cf9002a2b441ae80c721ae0e5406581cd0925048e1e4836d0f32118c0af8dd4823f1d844e58d9d06ba0d6c08f81230e3e0944006845f0d6208746c281ac84371e6c3cc8081001a11d415a80e11999082e243800c820b4434882817b0209055e3b08156840301a414941ed8dc60b9c01b82a306a507463f2806904461f9c120830f04be0a4c0168297022e0eb41bd81db13260aa43f48e8d045208fc0e8834483cf0afc8ad41d182760cfa0e7c46f08da1a520e6c4b70e4506fe049804702ff05fc0968790837b18ac1ce40ff893603fa0ccc1d103da29dc178822b02f60a541e8415b86020c1c14b412b834e16d4095410783f60732042c70d005a179430d82410ff6083c042822506861f940ed815b0dd21b9c154804304be0e040db80b304b625bc44e85510a9602842bb806d1a22036414b810719620c94746415b8e1a1f941a18085044a1fec107847f0c3609044f5876d0bca21c40168299037a19ac29e853502b6097c1c082a903320b1412d87d30c7e15ec3bb82c3127e152a0dec7e506861fec10789eb0eda186c43887db0fa21e5408b82bb15a206620adc9eb0eda186c2f2866b0a7a14d40db819904b502163fd870d06861fa474689eb0eda21c43f2861f21ae083c30d85e5037a06fc1548303058a1ba40ad87db06da19ac0cc808506b906fe12f81db048206dc22b825b00da053e0a7836d08e906f6373853d087e1f6c137840a837311cc25341b7805a097c0ed8241070224d40594011844a0a4c01687150532079c0088369069d06a61c281371f3605b410b800c82ff049c0ba8be3019105d60a6872282e3092c853816d0922104a0a8c5a902a105be7cd8cf90e4611cc0a6809302da003486d83f682d71e1422941378f3204da0adc6e91b9d055e0ab872282b31c8c23c8157812601720a8cad1050d051e66f8cc4826f11cc391413380ba049c24f411382f2040e23980ff890a129a07dc16b0396314a07ac093094d03ce0938046805b00b426183052199038e2f9811301c6152a040d163010102f62ba82f503fa2b42040cc7905dd01ee064849e805b0cfc016807b06f202f407d81d905521b743f68e8d05b609dc02d872d00560d0c079807702b201e40de80f504d2020408182dd01fe1fac20584a7048208942f882f913c103fe36e8269052e03fc0eb41038e5a00ac1a1802d00f60de436e80bd01e6164c14b826901ea01dc0ac80fe81f702f4396802b068600b403d83790dba03cc03b815901ea09a414b80fb01ff0be4111877700f21b7434687eb2196102c1208225076200044d98843022e18c403080e110da15d4179823f0d5e11841868fab05ea05dc11340fb9ee241ec3f6893881e7302c7b89087001a14d428e87d4817b01ec1bc86dd005a0d0c39686a50fd602f404580ff00b603ca05ec07b06f21cb43f58269005a1fb41a88e8d0dba1a941a1829701f641ec2c982ff04460be40fd8405017a1f5411282a70762000448b83de81f71cb403d83790dba1a9403c8d5f0fd61fb474680f504d20d0c040802d052e00ac3bb82f901f61abc081822507960d740ba82f48207088c12083b1000226cc42181170c620184070886d05e6129c178823f05ee3eaa07dc07b06f21b7403b834300561ad467f811701c2302205ec07706860f2c05e40f580f60de436e8081005a0d0c015872d0fd603d43f686a50746214c11180ff00ee0f2c08180fb19fe02f605e84ce81f7104420286af08820bd423e80fa82071b747b885931bca10143ea40ff8dba302c2c99087190a3c8207ac343005a01ec1bc80f5036e096a07ac27d0dba31d4045807702b21fb41d183a906da10e2079c6dd18163dc42c99087190a38b422f8d48812f00346058ece80f7132c040872d005621c441b836506861a9c01682e300f609f41cf82790fca3a340ed809505520c0c18e86e9045a08bc1978040812b0b6c689825f084a045a03dc72d010200ac438802d106e01ec1a1822306ca208c14b80950a7a14ec12f805d21ae0e8409b815102ae056c1128e8d0762025c07982a905b603d2079ce8d0f4e03cc6c28b0f1ee103ce12f854705320bdc08140979d1a088c14b83b10a76017409b853d04be151c41187a70532025c07982f105ee03fc081c32f047e01b40578cbb1d2a23e448084dd114222741a6854f04c2109c17640ff85ee3a3412f82a901eb344c86740f39d1a1a9c18181f505ca1434072c7e5047e002c0ed409785ea0bbc0fe81f5056a003402181030ce2060204ac72d010200ac4388343012a1f5c3ed8c0b0d5639e4343817f206d0256396802b005a21c4040883700f60d0c04a82bf001a025c0bf817d1999025e343816f02e2333204ac72d005600b44388081106e01ec1a18293055241bc16586dd0dce1f0403b809503fa076c12f87390e76039407980971d9d03ce41186590532096c2bd84b50fd23a3422b8c29028e0b42072c6870d02442407f80f480f701ec29a87950fae1f4413c86e905950206016834300561cb4040853501e6)))) (q (q (ReplayFast.packedGroup 6 0x76c746800f061e03cc1548343022e088c015829b065a018c149807507c6077a015c34300d2002c11f8117122200aa005c069099601a474680f30552076c0078087001632cc12f802d043a003c0318116801f1fa419f802b00d2003c04787e50482076c0158343001e0cac03480e505363a3408b84d701b2179c75c8d6f02ad003e4118069047e433c03484cb00d23a3407982a903920c44072829b005601241a1800f0016097c19f813d022d03960348e8d00560d0c07982a9067e045c3f380610482010c12f8d1101c903f607e840082d31b04369820f07b2097a0b2c8f51e0501162bb839b008a2ee406c832b07863ae20abc2f1153611ac881413d887a1b9c22d8221002e33fc244849d044d03ce08b833f027a03cc0158343040607b209ec02b05920d0c19f86e917a6035a079c06903b600ac19f834304062f4c3f3813b0fd200b41d6825f048208fc1148e8c81bb067c1e3840281af0ca409d8041194d018e3f280d700d23a341a187e7067e01a415481db010e158401586a700c63a4c0d6833a80c701a412081c90e1a0cb4111829b061e0a6411f839b196602bc188865f001e345c73287430e8a018c47f88f91202240c2fc82af03d608945f38989183222744b1892712661a64210844d095a037431e863b0cb638a414440dd81ba210c139851f0a0503763d48d0502d5035e015834304060cfa065ca9b010102f605e80c79536122a05ecc2b0e5206f470c40858d5e15d2031c02b077e247c8718c0104a2018c0968127001a1d8402e87230a2e021204fc13d013d02a60a683e8813f06e424f812d0019027635b81970179015627084a8809f10dc34b402b8fce01540da802b0fd201a414b824101ba3a34111829b0c6a179c7bc823f067e08c408b402b8fca00ac02787e700d20a5c12081db06861fa474680a9013a08941b3833f013e045c7ca825e81530b6c1548cd3067d027e6698d13055102763ab817f013a12340df409d9ce6435c1ae83610796092c006805d08e61254079402b8fca00aa00dc5f5003500ae02a806905361f9c120802b0bce088c31a81db052e06d426881170fd23a347bc8231047d025614d82410bce0a5c0c8809f051a31b405480a112be10641c084a112160524373845b0b9e33fc086849280570cfc3f380690482013c02a802b021e0962015c06903b6013c02a87e7005609041118297068a045c3f48e8d012a231448b809d1d2604ec15b825f055232c4112409d9d1a0a6c14b823f013a3b6c09e82d5044902560ed824112d2307447d8089047e02bc656854f05522f4c1c040899a8604ec12f80b30551013e027833e810b123407a404f8fca02244da894300d21fa474681db0fce090402a829b009e02142198f55022e097c11f87ff1d260a0a042c089136a24b447e862900d21fa474681db0fce0904187805505360a5c0428117019602543cd8df9027a031c04e40cb9d1a0a5c02782250762137c1a140c781ae24742ba882f04bd022603487e91d1a021404481db061e0a5c02a804f036a1f9c0638843195e0eac1ab822504820a6c08b80cb012a1e6c3cc813d001a059410440c78fd2021403481db00aa0a5c02781b50fce055c02a80690536013c31a83d50c620a5c04287e706ae0ec4063822482af0a6c31a83d50c6209041a28157018f031c04a41579d1a0894774823f02763a4c0e6825e811301a40ed830f009e1e043f480891d1a083c14b834305b604c618682a9023f08fc09d81168113013c0348e8d107601a4187804f0f02083c3c18777107a01a414b8055036a013c3ff82830fce090414d81170112032e2f38f7909c902263f3806904820c3c02a829b052e0a6404281b5012a089477484df047e23f4749808904bd031e063879b0f3231e41e940958f76055c24a8395024e127c6d3813c810b0cfc3f2806900aa0a6c187804f05261ff412d81b500ea0d0c3f3824103b63fc412f8bd30fd207c202ac0cb00d2088c02a833f0fca0a5c1308225076205a202ac33f023e01a411180cb052602143f3824106860b8c4118055044a04c4030806d0fd204ec74682a9012a433a098c577048221c412d83270af6097c29e86e70d1606740d18c0b13b61f4202ac02d048221c441187e9219e3a3402a825b0af6097c29e86e7087a31bc116800c823f0cfc0348131044a032c3f382410686208c1028117219e018412f829706ce0b8c04a8427055204ec08f420580d2081204ac29706ce0252098c33f00d2032c3f48e8d1046433c01687e704820d0c08b80558d4e018412f814f047e002c11482a906061aec02a813106d9015637481f500aa0d520b4c1db0fd23a343ab87e704820a5c438878f04c21c94112823713360d9c1a686bb0dce1ba4486837b02d20aa2130c78f0eae21c47cd847913d620dc86b853b1b86095e3748098845b21c42bb8327033a340c34588351b8d07460968487093d032e3f280cb03a2087608b8343067e086e10d821d0f362b42115c45b0d71087610d81970ae5086e22d8ecf0435074606581d1022e01a414b829304460c3c0ed8225043a3a342e982a9068a2f4c19f421d8196074408b806903b6088c14b822500ea0c3c0168345067e087415489af0c62395210ed10d043a39442be421d88b6150c10dcad11ca9074602780cb022e1fa419f81d103e311a403482970526076c22882a883a3) (q (ReplayFast.packedGroup 6 0x18d4005829706a2352c66484d9134223342e781390fd60904003834905260074154400b80d20a6c11180550c6a0d0c08b833f0032022c0b08e8d03e209641eb834b0552017c00582410162043c00d80231ff6004c3c6823e803707c42f58e8d0532089418d800113c23eac75989a712be071417e89430035017e3f5801880ab0d0c08b833f0032022c070807900d20a6c1118e8d03e2096424485750ade116c2bb825f009e0a5c3f582410bee0d246a582a9134e017c4a1808c809f0d0c19f811701160384244857508b615bc6b787eb049d008e36e878f04da1d540b7872313be052c3528bbb00a9006603481db1d1a0a640f880730cb203942a381170686088c19f859d09720184567825f181600340fe80ed00320a5c1a882290046089400083b1122e3f3c1f082a70306013c15481c91c2632c436982ad09b223fc47c82650e9617940a18be711423c9c35c821304aa1a648098ae50ad6106416782f10abe06bc038404f81ca16745678c0b097200340fe80ed00c21ba409d8d4f0082037c117856f1bba075a00cc34300e60cfc08b806100d2088c0ed80e510fa024400c887d05520554369825e8047167425c814f159e0db4040800d1eb60ad200cc07300d23a340ed81f101ca167425c8097044a05b401182a902aa072412f8019014600b41498bc912e2240c1698365039a08fc147803b07fa0a9c02740a38b3a12e40b6818f01463e6c56880e8803305b45678c0b001a0b0476781fd054a118400c824d01bd008e07284b902da16741ed802301aa03a42b790af09fe3d1a06ac6e905922b440758c96812f039403984b90b3a01a474681db03e2035415481c913f223fc5f390150526131c5678a9b012e00342308d5705820bd40fc80de81ab01a406a40eb8a760972074cc810d0a1a040d2819f0a76003486d805d04860d6a055c3bf06b5028e43e90af058e0e1c07e40998bd613ec0738e3880e701a414d8e8d03b607c414c822304b201cc14b835101320c3c19e8741138a2f344d389a9135626b415488fd1312258c44f81890686045c44c82d30276072c11f81911bb602ac41e883f076a08cc07b8f170aee0b5c35d85c6813301cc102806903e20d4414b825904460a6c74681db0532039404c8343022e0cfc051802d05262f4444c89a7135226b452588fd12f2227c4fa82d303120aa434881cb038604ec11f8ec31bb63cc4055822501d608441ec818081471a9c35d8f2702d20c0c2634099822e1e9c039820500d207c41a8829704b2088c14d8e8d03b60cfc0748917068602641038cd3027600b4149823f17a222643ce81910146269c055828b14960bac47a4099852e076c0f882a9013233da074c1db03e230dc000826b044a0a4c14b81f11f2a03a43968cf70552334c26340e98f1e3e6c39181e7137e095a039c11700d201cc19e80e9010e0eb45e9834281d301a40f881db00e60c3c3a08209067a0964111829b1d1a03a41128109055207246718365098e05961df8ffb03a60d6c6cc819b080104260ed829b04b20cf40748225004a0d0a074c1f1061e1d0411180011ed62614154834304062f4c03a8cf504bd01ce03481db01ca01cc0748169055103a603480e9041e0f6c1a140d587b6131a039c25900d2088c14d8e8d03b607c414c80e501d2083c084802d05261e740b2834300e64054671897117ce0e0c47589a908ba07dc47b83d904be1e9c1eb806907b63fec15480d5047d059612c80691d1a076c0f8822506e206fa084c06901ca076c074820f04b20a6c74681f102ca068c0848da3134e292c039869682130a6c0f885eb0f1e3e540ed872d021233e47cd80150552072405a836509b102d60e980b50d723754076910b02da0fda0b2c06903b603a41078f9504b23a340f8822506e205940dfc07319c5059603481f11d1a089400088e504be03940ed80e9041e1e9c1eb825905361d3408482a90392023c11f81bf02c9042616486e90211002e00584b0800f002c003406580160192135c00b066909a6005917e84cb002c1bc426180160d0212cc00b066508c60058314845b002c184422980160be2110c00b1eb1087600582aa8413002c13f4205801609c20f8c00b04d106f60058774834706f40ab816d08d6068a0dfc00b04d23a341128371053206fc0b3882b0726338c4d380a30396292c17541678e9a059a0dfc3710bfa02ac66441bd837a055c86d835c837b125c3ac81be834711cc1f4418f8b3a279430e81a5071206f43e3402390fa008c09590da82cb00ec0b241558b621b9c29e818f034642bc140827b0fb2302c0cf815483d704dc28441e78fa226fc39141818dd207d40c08c0b03e6079c0064181825a038424483cb1cf2060204cc72d0d5a1e3c392872303d61b9c4df8e33013107ae392875b0fa60a4416540eb97f21a6c38c8789038603aa0efc14d0e55042639686ad02121e3c6ef8e2b0d61073643e81a70ab205420dec87d183e2b420d1c87d0dce063c29e8eb1215d068629e86e71835063e37385b1031e449401f8c0b03423634160800c833b12740c04197868605fe5e981168123003c02081f507de0f1c048416b8bfe10a2058c3830c0202c46644157824e27940bf40f3890615ba072c00b04d5018e253814d00f501262418e54805721f4164832901ba0fba007c2c90dd232a2005c7e90fca0cfc034800b047e) (ReplayFast.packedGroup 6 0xbc22a8035088900767ca813c803701e4242892107d5004e000887d064201640d2848115460c7c54d400b8fda0002004c4730a31000e3f7800180d23a34004800105b60aa41a1833f052e0c3408f400180d2088c08b834500d2002c004801b0d760c3c14b8e8d03e20cfc00e801305521b64000825f044a3a4c001823f122e113c296829a803b0cfc005808717a60eb200dc345001601a418781f100120d4414b8e8d079a006c00982a9003a0ac4000822500061fac48b898504823f3c03e83e501620eac41e883f076a00843da8fdf0be2007c27b8f148003002c034830f00120a5c74681f1000229fa009c33f0016002410e8069052e3a340f881f502760b9c371803703da004c5e9823f1bf20eac1238225008205dc00089171d763f3c14d82a705be08bc2bb859d03b202340bc849e803f002c00483cd00d207c41a88fdf134223344d388fd0be20c3c14b8e8d041a087c46888d90056173c31a8841032a007c035402b80d207c400483511d1a002c1e6811919910086004833f0006245c03482a900160c3c14b8e8d03e2046c11f82b5089e020414d8463026e1a7c04e401d80d207c4004800b00ea00f2001c00900d20a5c74681f100160f3461b87eb1a96090400185f70535006e0058069061e07c40048351052e3a3419f83cd01ca01cc0ed859d09721d045e689c519c603ec56788990552269c4d681c3001a028409d8a4b11fa227c142823f0d2a06146dc8f31083200842af821f0bca11dc32080e71119004e1738bb70c4a00da001c24103e200241a882971d1a002c1e680031a96224418285e50906004c0a684a68027120c029809f00f611c40ea8dfc8013045c19f801b00120d0c034801d00560474009401d80120d0c19f801b05ee039425c80ca8037045c0348223003a0cfc14d800b065a00241a1830f1d1a07c41eb811d0552006c1888e931ff6010c12f82250482149c2c486d9000208542fb895f130a269c77586691c52250c31e863b19da08d200ec11700d2088c0f8800b061e076c3a080e5067e0a6c196800906863a3400e825f075a149c021801b05520094101822500ea0dc46c44043811e0cfa00ec009068601a45e98e930027006c154400980d23a340f8800b04460984021811706860cfc004811d00560aa411f805b0fd60904057801d060a0a4c03a889906ca004c280857700da1b842e34013877e08fc0f880490906097c036801303a600ec462812d01de033407c401d823a007410d80551bf20384326805680b701a419f8043022e0d0c004802b047e04741548659001609841878e8d053207c41eb82250002231402d8241016202bc13a83930be217fc3a4804903de097c03688d7007617a4041405b8fd6002619f8343022e010c005826100d2088c1878e8d03e203940ed808f0b3a12e43a08acf153600340048225004a0aa404381c91a42338c4b3836512e60d6c11b82511f820a4a004c1fd03b60c3c0f880090c220aa44d3820304ce0ca415e90bd14960a4c1d68fcc80af02140a2405583e21fac12085f100560efc11f806d17c202bc280854d0e5a250c00a89a71b22013a00ec48300a6016c02b875f029a11cc0b6801c80a7120c0bc80f50265010e005826100d20c3c74681f1053601cc104833f022e0d0c08e8043044a3fec11f87eb04822e441b281648087045c1a1811d053607c4000837112be1fac12085f7172209d411f80a106560364749825f0086149c2c48dbd0201013e05a8251036500ae08e8e9302b9008e241886c803b0e1c0b88d9d00f500660e881030019005e2f889dd1051002e0058343067e005c00c80691d1a0a5c17f830d0f2e08fc25d81168033005c19f800b068600ac1fd8019003728240d58e8c8033002c1a1833f002e00ac43e82f700ee069c072840902aa16d409580430216014c0608c0b001a017429a82c71e3e1a2c7bf8e86802f0cfc0058343002e01a414b8e8d061604c200bc06900160cfc1a183db07f63a34188823f05ee005c36e8019044a06ec87784bd0f2a034422f8592803301a4005833f06860f6c1fd8e8d062208fc00b8019005a0a4c111825905360a640f88d2f009e26842f58635119a078c44b883d0585006619f86dd06860f6c3c7826d00463c9c3aa89df1d361fac35289ed00fe3cba00bc06900160cfc1a183db07f63a34188823f011e0392005c019001601a408b8343067e07c474682230116038400e8229052e0d4400b87eb048201c42f8894f047d005e36e829903e21a343d3801701e6006c11285770b3a08fc00083b1048202bc48b80b11bde3d3c01684db203e1c34189401d8016045c19f80190686022c32686dd00c201a41a5801d0fd601dc0cf83c7193a017c02a408d9d1a08fc7d5824080ef00ac43e81a70656102403b8079037501de36e8c0b001a1acc2c9853503f6117c3e880d10ece02dc28640559d1a0154112407180ee1b7463a815080bf03841e7812880ab09040f8823f00da3eaa00bc6dd090631d402a801700be04b40e8822709021e3c3aa815880bf1b7409f81e880ab1b743f58c75090601247ad800d025a07441f4848102f23cbc3b387a2803716a400d401d8dba31d4241802b01162a6c00b819f01c20f3c0ce401b9c3a034c0794013986e25d441487150bca04ba005c01904b201a408b8343067e07c474682230536022c03c80550bd6))) (q (ReplayFast.packedGroup 6 0x5419f40218bca33c200fc11700d2088c0018021003e08941a18007067e01a400682310482076c3a08261201a269c4a18a4b0be2003c04382a904363a4c14d8045047e18d4280854b01b606340528421004d0086006833f00d208c4112822303b6003c154829707620dac232815b062e08fc7498116803f01a40018223022e0cfc0348049098e0cfc00380910086032c134846b037100560398342801f002c0348231001e076c00182410be20d0c003800d046201a419f824104c205fc12f909d19e2096c09d80a2801f0034034823103b6003c12f80150006090452f829b00360d0c00ec33f00d20db404e401b80ba0cfa00ac343001a08c4034833f001e097c0ed800301420274120817b14be37e414d801500e2015a00ac33f00ba07fa007c197067d0036234800780160d0c11880690006090400685f1001e001c00a825f0702006c12d857b0a96250c4d382291051006e11880690006076c006800f000e005412f82410be208a400e882919d20aa200ac11700d2003c19f802f0dce00340018e9300c2116c11f80a3036a33fc04a863107a6327406f4007846201a4007829700060cfc1328cd3000e0aa401b825f070200540098116802b01a4118842303b61b4c0018265000e19643a58241001a17c419f87a7047e028c18b803b0a9602b44a28167125e4072009c06900fe02a40918034801f01a4111800f0122004c19f400f846201a40078003048200342f88829134e006c00a825e803701a4525800f03b6000c120833f01660f6c1544015822e024419f843d0195003e0348091067e088c0078013845a016c08b400f822e01a4118842300060cfc132801f0702097c66982a904461e3c0ed874b0e9a1cdc396809107ae090400685f10d4e1e9c05880cb002a0a6c27a8225086618d42c4893f128a30744a180e305723064466892f12be059c139893312fe210c2e6866311ae019c2558193081a05ca006c117068601a411884230006003c19f80490702097c2418013014608fc32c800d04520a5c11181db04821e9c00d802d003a0aa418b803b0da602cc0b5896f17ce232c49889a9036213e480d83e6803b01a419f80a1013a00ac07081f306d9006e03482310cb2088c19f8cd3008e0aa411286d306d60ec404d823108461b4c18b833f0f1e01dc04984730f4e1cb43a587250062127c2f2882d010a269c0b3892d2039004e08b8069001e088c01184c6801f08c4034800d04520a5c0ed800304820cfc14d80070bee00b419b89a71356292c3148963022e003c087823f03223464334863107a60334009825f0166073c15480f105ee110c0374013846201a414d833f0006003414b8229000e09042fb83371356258c08b810f001e08fc0c886690a36346431886e708b6004c01f8c9d09320e942a284a680270cfc0178342801f08c4034800d052e000c003822904820a6c2fb8337134e292c01681db067e02241a1400d868601a4001833f0122003c43e80550026016c01c807d04b60f6c083800d055200fc06e801b005206dc2f2805e801f01a4118822303b6000c120833f053609642fb801d04be0e042c480210082003c15486d308920a4c01e872d028d00861188069000600741c0825f04b20a6c04881db04820cfc1ed82a90da61124149804313ca02f4046808f0115007608b833f0042007205bc23106d60ebc08a834e810b08c41bf8084810316940408acf209a107a04dc595046102160c58ac080ab011c041887d01220312029c09b06ba0d6c0938c58809f012402981ad010a092c02a840b06ed011e0238085009d02d60578001003226e40bc805502d9013e0ab80c3008d0056041801519f2013a058c09100b502be1e08251015d00060d48000807300e400040af9f520002054c9e70001028e1c8800081434414000409da21a000204dcf910001025e1c7800081230c84000408f87320002046c0bf0001022e1708000810b0e340004083870a0002040c323000101fe1928000808f05e40238000806f1cb401b86ac808f055c023801901260ce201ac035000101e6065864b009206b4039806d097a0cdc06f85e501fd017608980558f3211cc4f640359c820a7c7288d7501b230e402a402b82c60002014c001003e00ac03c83c7088a2a8c01a842f08aa00a202dc00101961e54231864b1a0201b402d80df22022a8a010c6e917a60b2406b401b8f2227943eb400d800201f4009887d05820b1c03d817900ba0ecc01083f5001a119c1f5801b0136077203ec001007221f40d3840900f61a1c23d8179072e0b1c067407b890a082a03bc3e9094e054c5ef407380b2080c0d6407180020c8c0fa9105027603b4020819901bd01ae22d84890175017e02f806a80db000419082f1186a15d41e38d5680d700041908039068e121c24287ca80bf0004241887d064200e4343819f1816016c0408aa308ce420202dc135098101660008321097a10d461a808101be1e647564057820a0002018c175006201741228249093a0032018c175024200c409240558002279c61f81fb18b602e4618404380020c8401e8137018d00f60008321026e2a6c22281e122c6020480c81fb001a00d40be80a8806f1e3c0d08724805f00040fa8323097d00ae3738c0b1606363411082c1058e017400684ef0a5d008643e819f090e0eca00fc0010dce0c8425e8e69087a) (q (ReplayFast.packedGroup 5 0xcfc0ed800f044601d413080250122434c1548c6303f6004400182410be2403424789a9083225e47db87fd0942096c0a480de80230cfc00080070122003c86981fb077e025c0418025000602ac0e980c5033630ac06482091fc63e64045400f801600341188007001201a4000800f044a088c03a826103b6004c14b83b116160dac4d489a100ca25e4450823d047202dc0084013800201a40048423067e001c0028231001a0894007811703b6088c03a82610122032c00184f5048217c480689a713522684525897905863e0438b8fb70c8618d412f823b0472128c17d821917a60dd449e80870a523622007c00b000200141188007001200340348225044601d413081db0006045c007829707622c2c1b589a10db6306445084a1069e32bc086863107d1003e0008069000a001c19f8231001a0024211809107ae09040ed822300ea0984065846b08c601b42b680d9001e097c1d6824f07023e040b58bbf12ce2f9c4b4860112e626a44c2871700f20dcc8a2823b040e0aca007c001067e01a40038423001a00241188091019611ac03680d9047e118c2b6857703b6088c03a826100922f4c14d8087014e10ac2fb8d2b030d00260008200800b057c000c00b068600341188069000e0cfc00480050536003c00081ad04be076c1308003048217c484e8cf104b6028c02c80128013001c19f8069001a08c4000825f002a076c00782a904c2002405a8297009e008c12d83ab0006090484e85e500360db40ad801908ca0d94013400980d20034118800104be076c14d8a5f00060902000c33f00d2088c00080050536045c10d84c6800b001c034800d0462108c11181db0e82003c04382a904c21c3401985eb0c6a01444d389851496000c12080171c720264247816b0d2e108425581c1038e24dc002811100950006034800d046200540ed800f0552000c0008297003e008c1d5800902b611941b2802700f638fc125825302f2018a013c33f0f360cfc0038f9b04a2369c0ef872b0192024c02681bc801301a419f83c906da01ec22c87990a620022011c00700d20cfc0068231001e0aa4158808703b6008c3bb8df91fd60d9410b402380a611ec3b882510031007e0038231067e01a4211800d001e0aa40018001052e0ac412080150446076c3a0808704c20a6c66289a7135226b44738989113e36046ac81170eee1e1411581e5003e0d5c0ad8f7b0281007e19f800708b601ac76781eb04d2027a000c33f000e005405a80af000209a404f8116802b01a4001801f0446045c006823100d209040ed825f14be0a6c00782250552005414b83b106d6119417b815b062e10ec11f4015800e) (ReplayFast.packedGroup 3 0x1a1800b000e00040028231067e00340048069001e088c03a826103b6004414b8013002a02741d58003048240343fe89a71342096c5258c191f02210c12f863501020a6a00ac00100d2001c1188423001200340ed822300ea09841548087056246241318feb130a0ed41db837d06fe25d417d8fb68027045c003833f00d20034118800f00060904008829703b6098408d80a300260aa4050809d003a11ac2318afb0a222f4c253802104bd004e0038001067e0034118800900d2076c111807504c246244c9898506f630dc024842b053500460038001000a08c4006800900d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474016 : (runProg 6 (evenMask 217) (s2474016,get4 s2474016 0) p2474016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  intro h58 h59 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474016 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u59 (R u57 Z3013 57) 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z3952,Z947,Z947⟩,Z1637,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3312 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4017,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1829,Z2482⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,⟨Z1380,Z4081,Z1380,Z1380⟩,(R u7 Z1978 7),Z2693⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,⟨Z1499,Z4145,Z1499,Z1499⟩,Z2228,Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z991,Z3968,Z991,Z991⟩,Z1701,Z2371⟩,⟨⟨Z421,Z3341,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4033,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,(R u122 Z2581 122)⟩,⟨⟨Z610,Z3629,Z610,Z610⟩,⟨Z1402,Z4097,Z1402,Z1402⟩,Z2022,Z2736⟩,⟨⟨Z777,Z3873,Z777,Z777⟩,⟨Z1526,(R Z4161 u127 127),Z1526,Z1526⟩,Z2252,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z189,Z3231,Z189,Z189⟩,⟨(R Z1027 u5 5),Z3984,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1741,Z2396⟩,⟨⟨Z460,Z3422,Z460,Z460⟩,⟨Z1198,Z4049,Z1198,Z1198⟩,Z1895,Z2651⟩,⟨⟨(R u6 Z647 6),Z3708,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1421,Z4113,Z1421,Z1421⟩,Z2060,Z2764⟩,⟨⟨Z849,Z3908,Z849,Z849⟩,Z1562,Z2273,Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3278,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,Z2456⟩,⟨⟨Z519,Z3500,Z519,Z519⟩,⟨(R Z1316 u89 89),Z4065,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1938 70),Z2676⟩,⟨⟨Z686,Z3760,Z686,Z686⟩,⟨(R (R Z1479 u89 89) u125 125),Z4129,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2170,Z2787⟩,⟨⟨Z896,Z3932,Z896,Z896⟩,Z1610,(R (R Z2327 u105 105) u125 125),(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u59 Z3057 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z3956,Z972,Z972⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3317,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1834,Z2486⟩,⟨⟨Z578,Z3589,Z578,Z578⟩,⟨Z1385,Z4085,Z1385,Z1385⟩,(R u71 Z1993 71),Z2697⟩,⟨⟨Z749,Z3829,Z749,Z749⟩,⟨Z1510,Z4149,Z1510,Z1510⟩,Z2234,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3179 u58 58) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z996,Z3972,Z996,Z996⟩,Z1710,Z2377⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨Z1170,Z4037,Z1170,Z1170⟩,(R Z1874 u5 5),Z2626⟩,⟨⟨Z618,Z3645,Z618,Z618⟩,⟨Z1406,(R Z4101 u127 127),Z1406,Z1406⟩,Z2033,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z786,Z3877,Z786,Z786⟩,⟨Z1533,Z4165,Z1533,Z1533⟩,Z2256,Z2862⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3266,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z3989,Z1037,Z1037⟩,Z1745,Z2412⟩,⟨⟨Z472,Z3436,Z472,Z472⟩,⟨Z1207,Z4053,Z1207,Z1207⟩,(R Z1903 u69 69),Z2658⟩,⟨⟨(R u6 Z653 6),Z3715,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1428,Z4117,Z1428,Z1428⟩,Z2135,Z2768⟩,⟨⟨Z860,Z3916,Z860,Z860⟩,Z1571,Z2280,Z2901⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3282,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,Z2461⟩,⟨⟨Z527,Z3512,Z527,Z527⟩,⟨Z1356,Z4069,Z1356,Z1356⟩,(R u70 Z1946 70),Z2680⟩,⟨⟨(R u7 Z697 7),Z3776,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1484,Z4133,Z1484,Z1484⟩,Z2205,Z2792⟩,⟨⟨Z924,(R Z3937 u127 127),Z924,Z924⟩,Z1616,Z2331,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3089 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z3960,Z976,Z976⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨(R u1 Z370 1),Z3321,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1841,Z2557⟩,⟨⟨Z587,Z3596,Z587,Z587⟩,⟨Z1389,(R Z4089 u127 127),Z1389,Z1389⟩,(R u71 Z2000 71),Z2704⟩,⟨⟨Z758,Z3859,Z758,Z758⟩,⟨Z1514,Z4153,Z1514,Z1514⟩,Z2238,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z3976,Z1001,Z1001⟩,Z1721,Z2382⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,⟨Z1181,Z4041,Z1181,Z1181⟩,Z1880,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3658,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1410,Z4105,Z1410,Z1410⟩,Z2042,Z2755⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1538,Z2260,Z2882⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3270,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z3993,Z1045,Z1045⟩,Z1773,Z2421⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,⟨Z1269,Z4057,Z1269,Z1269⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨(R u70 Z667 70),Z3735,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4121,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R (R Z2142 u41 41) u58 58),Z2778⟩,⟨⟨Z873,Z3922,Z873,Z873⟩,(R Z1584 u127 127),(R (R Z2302 u41 41) u61 61),Z2906⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3304,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4009,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1820,Z2466⟩,⟨⟨Z552,Z3522,Z552,Z552⟩,⟨(R (R Z1372 u89 89) u123 123),Z4073,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2684⟩,⟨⟨(R u71 Z720 71),Z3783,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1488,Z4137,Z1488,Z1488⟩,(R (R Z2220 u105 105) u123 123),Z2801⟩,⟨⟨Z929,Z3944,Z929,Z929⟩,Z1624,Z2335,(R u122 Z2998 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3093 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z983,Z3964,Z983,Z983⟩,Z1693,Z2366⟩,⟨⟨(R u65 Z396 65),Z3333,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4029,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3616,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1393,Z4093,Z1393,Z1393⟩,Z2005,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z769,Z3863,Z769,Z769⟩,⟨Z1519,(R Z4157 u127 127),Z1519,Z1519⟩,Z2242,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u59 Z3216 59),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z3980,Z1013,Z1013⟩,Z1727,Z2389⟩,⟨⟨Z450,Z3403,Z450,Z450⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,Z1886,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3688,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1416,Z4109,Z1416,Z1416⟩,Z2049,Z2759⟩,⟨⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,Z2267,Z2887⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3274,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),Z3997,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,Z2435⟩,⟨⟨Z510,Z3472,Z510,Z510⟩,⟨(R (R Z1294 u25 25) u58 58),Z4061,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨(R u70 Z674 70),Z3749,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1468,Z4125,Z1468,Z1468⟩,(R u122 Z2159 122),Z2782⟩,⟨⟨Z884,Z3927,Z884,Z884⟩,Z1603,Z2317,Z2910⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3308,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),(R Z4013 u127 127),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1825,Z2473⟩,⟨⟨Z569,Z3563,Z569,Z569⟩,⟨Z1376,Z4077,Z1376,Z1376⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R u71 Z727 71),Z3806,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1493,Z4141,Z1493,Z1493⟩,Z2224,Z2807⟩,⟨⟨Z937,Z3948,Z937,Z937⟩,Z1630,Z2342,(R u59 (R u57 Z3003 57) 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u59 (R u57 Z3014 57) 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z949,Z3953,Z949,Z949⟩,Z1638,Z2351⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3313 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,Z1830,Z2483⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,⟨Z1381,Z4082,Z1381,Z1381⟩,Z1979,Z2694⟩,⟨⟨Z739,Z3826,Z739,Z739⟩,⟨Z1500,(R Z4146 u127 127),Z1500,Z1500⟩,Z2229,Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,Z3969,Z992,Z992⟩,Z1704,Z2372⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4034,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1860,Z2583⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,⟨Z1403,Z4098,Z1403,Z1403⟩,Z2023,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z778,Z3874,Z778,Z778⟩,⟨Z1529,Z4162,Z1529,Z1529⟩,Z2253,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z190,(R Z3235 u61 61),Z190,Z190⟩,⟨Z1032,Z3985,Z1032,Z1032⟩,Z1742,Z2398⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨Z1200,Z4050,Z1200,Z1200⟩,(R Z1900 u69 69),Z2653⟩,⟨⟨(R u6 Z648 6),Z3710,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1422,Z4114,Z1422,Z1422⟩,Z2061,Z2765⟩,⟨⟨Z854,Z3910,Z854,Z854⟩,Z1563,Z2275,Z2894⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3279,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,Z2458⟩,⟨⟨Z521,Z3505,Z521,Z521⟩,⟨Z1322,Z4066,Z1322,Z1322⟩,(R u70 Z1940 70),Z2677⟩,⟨⟨(R u7 Z688 7),Z3762,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4130,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2192 u41 41),Z2788⟩,⟨⟨Z897,Z3933,Z897,Z897⟩,Z1612,(R (R Z2328 u105 105) u125 125),(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u59 Z3058 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z3957,Z973,Z973⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3318,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4022,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,Z2487⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,⟨Z1386,Z4086,Z1386,Z1386⟩,(R u71 Z1994 71),Z2699⟩,⟨⟨Z751,Z3830,Z751,Z751⟩,⟨Z1511,Z4150,Z1511,Z1511⟩,Z2235,Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3180 u58 58) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z3973,Z998,Z998⟩,Z1716,Z2378⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨Z1172,Z4038,Z1172,Z1172⟩,(R Z1875 u5 5),Z2627⟩,⟨⟨Z619,Z3653,Z619,Z619⟩,⟨Z1407,Z4102,Z1407,Z1407⟩,Z2034,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z787,Z3878,Z787,Z787⟩,⟨Z1534,(R Z4166 u127 127),Z1534,Z1534⟩,Z2257,Z2865⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3267,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z3990,Z1039,Z1039⟩,Z1746,Z2413⟩,⟨⟨Z473,Z3437,Z473,Z473⟩,⟨Z1210,Z4054,Z1210,Z1210⟩,Z1905,Z2659⟩,⟨⟨Z656,Z3719,Z656,Z656⟩,⟨Z1430,Z4118,Z1430,Z1430⟩,(R (R Z2138 u41 41) u58 58),Z2770⟩,⟨⟨Z863,Z3918,Z863,Z863⟩,Z1572,Z2291,Z2902⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3283,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2463⟩,⟨⟨Z528,Z3515,Z528,Z528⟩,⟨Z1365,Z4070,Z1365,Z1365⟩,(R u70 Z1947 70),Z2681⟩,⟨⟨(R u7 Z706 7),Z3778,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1485,Z4134,Z1485,Z1485⟩,Z2214,Z2793⟩,⟨⟨Z925,(R Z3938 u127 127),Z925,Z925⟩,Z1618,Z2332,(R u122 (R u121 Z2980 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3090 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z3961,Z977,Z977⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4026,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1844,Z2560⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨Z1390,Z4090,Z1390,Z1390⟩,(R u71 Z2002 71),Z2710⟩,⟨⟨Z760,Z3860,Z760,Z760⟩,⟨Z1516,Z4154,Z1516,Z1516⟩,Z2239,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3197 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,(R Z3977 u127 127),Z1002,Z1002⟩,Z1722,Z2383⟩,⟨⟨Z443,Z3386,Z443,Z443⟩,⟨Z1184,Z4042,Z1184,Z1184⟩,Z1881,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1411,Z4106,Z1411,Z1411⟩,Z2043,Z2756⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1541,Z2261,Z2883⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3271,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z3994,Z1048,Z1048⟩,Z1774,(R Z2432 u127 127)⟩,⟨⟨Z504,Z3456,Z504,Z504⟩,⟨(R (R Z1291 u25 25) u58 58),Z4058,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨(R u70 Z668 70),Z3737,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4122 u127 127),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2143 u58 58),Z2779⟩,⟨⟨Z875,Z3924,Z875,Z875⟩,(R Z1585 u127 127),Z2304,Z2907⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3305,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4010,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1822,Z2469⟩,⟨⟨Z553,Z3524,Z553,Z553⟩,⟨(R Z1373 u123 123),Z4074,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1952,Z2685⟩,⟨⟨(R u71 Z721 71),Z3801,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1490,Z4138,Z1490,Z1490⟩,(R Z2221 u123 123),Z2804⟩,⟨⟨Z931,Z3945,Z931,Z931⟩,Z1625,Z2336,(R u59 (R u57 Z3000 57) 59)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 Z3094 122),Z35,Z35⟩,⟨Z984,Z3965,Z984,Z984⟩,Z1695,Z2367⟩,⟨⟨(R u65 Z399 65),Z3335,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4030,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3617,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1394,Z4094,Z1394,Z1394⟩,Z2011,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z771,Z3864,Z771,Z771⟩,⟨Z1522,Z4158,Z1522,Z1522⟩,Z2243,Z2845⟩⟩,⟨⟨⟨Z161,(R u59 Z3228 59),Z161,Z161⟩,⟨Z1019,Z3981,Z1019,Z1019⟩,Z1730,Z2390⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨Z1193,Z4046,Z1193,Z1193⟩,Z1889,Z2647⟩,⟨⟨(R u6 Z641 6),Z3690,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1418,Z4110,Z1418,Z1418⟩,Z2051,Z2760⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3904,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2268,Z2888⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3275,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,Z1780,Z2437⟩,⟨⟨Z512,Z3491,Z512,Z512⟩,⟨(R Z1295 u58 58),(R Z4062 u127 127),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4126,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u122 Z2160 122),Z2783⟩,⟨⟨Z892,Z3928,Z892,Z892⟩,Z1607,(R (R Z2323 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3309,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),(R Z4014 u127 127),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1826,Z2476⟩,⟨⟨Z570,Z3564,Z570,Z570⟩,⟨Z1377,Z4078,Z1377,Z1377⟩,(R u7 Z1967 7),Z2690⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1494,Z4142,Z1494,Z1494⟩,Z2225,Z2808⟩,⟨⟨Z939,Z3949,Z939,Z939⟩,Z1634,Z2343,(R u59 (R u57 Z3010 57) 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u59 (R u57 Z3015 57) 59),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z3954,Z950,Z950⟩,Z1639,Z2353⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3314 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4019,Z1110,Z1110⟩,Z1832,Z2484⟩,⟨⟨Z576,Z3582,Z576,Z576⟩,⟨Z1382,Z4083,Z1382,Z1382⟩,(R u71 Z1988 71),Z2695⟩,⟨⟨Z745,Z3827,Z745,Z745⟩,⟨Z1508,Z4147,Z1508,Z1508⟩,Z2230,Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3172,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z994,Z3970,Z994,Z994⟩,Z1705,Z2374⟩,⟨⟨Z425,Z3373,Z425,Z425⟩,⟨Z1158,Z4035,Z1158,Z1158⟩,Z1866,(R Z2590 u113 113)⟩,⟨⟨Z613,Z3635,Z613,Z613⟩,⟨Z1404,Z4099,Z1404,Z1404⟩,Z2025,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z781,Z3875,Z781,Z781⟩,⟨Z1530,Z4163,Z1530,Z1530⟩,Z2254,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3264,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z3986,Z1034,Z1034⟩,Z1743,Z2409⟩,⟨⟨Z469,Z3433,Z469,Z469⟩,⟨Z1202,Z4051,Z1202,Z1202⟩,(R Z1901 u69 69),Z2654⟩,⟨⟨(R u6 Z650 6),Z3712,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1425,Z4115,Z1425,Z1425⟩,Z2062,Z2766⟩,⟨⟨Z856,Z3912,Z856,Z856⟩,Z1565,Z2276,Z2898⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3280,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4003,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1794,Z2459⟩,⟨⟨Z522,Z3509,Z522,Z522⟩,⟨Z1353,Z4067,Z1353,Z1353⟩,(R u70 Z1941 70),Z2678⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1481,(R Z4131 u127 127),Z1481,Z1481⟩,Z2201,Z2790⟩,⟨⟨Z898,Z3934,Z898,Z898⟩,Z1613,Z2329,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u59 Z3059 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z3958,Z974,Z974⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3319,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1124 7),Z4023,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1837,Z2541⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,⟨Z1387,Z4087,Z1387,Z1387⟩,(R u71 Z1997 71),Z2700⟩,⟨⟨Z752,Z3854,Z752,Z752⟩,⟨Z1512,Z4151,Z1512,Z1512⟩,Z2236,Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3181 u58 58) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z3974,Z999,Z999⟩,Z1718,Z2380⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨Z1174,Z4039,Z1174,Z1174⟩,(R Z1877 u5 5),Z2630⟩,⟨⟨Z622,Z3654,Z622,Z622⟩,⟨Z1408,Z4103,Z1408,Z1408⟩,Z2035,Z2753⟩,⟨⟨Z789,Z3879,Z789,Z789⟩,⟨Z1535,(R Z4167 u127 127),Z1535,Z1535⟩,Z2258,Z2880⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3268,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z3991,Z1041,Z1041⟩,Z1770,Z2415⟩,⟨⟨Z474,Z3439,Z474,Z474⟩,⟨Z1212,Z4055,Z1212,Z1212⟩,(R u6 Z1909 6),Z2660⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4119,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R (R Z2140 u41 41) u58 58),Z2771⟩,⟨⟨Z868,Z3920,Z868,Z868⟩,(R Z1582 u127 127),(R (R Z2297 u41 41) u61 61),Z2903⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3284,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,Z2464⟩,⟨⟨Z550,Z3517,Z550,Z550⟩,⟨(R (R Z1370 u89 89) u123 123),Z4071,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u71 Z714 71),Z3780,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1486,Z4135,Z1486,Z1486⟩,(R (R Z2217 u105 105) u123 123),Z2794⟩,⟨⟨Z926,Z3941,Z926,Z926⟩,Z1621,Z2333,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3091 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z3962,Z978,Z978⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z596,Z3614,Z596,Z596⟩,⟨Z1391,Z4091,Z1391,Z1391⟩,(R u71 Z2003 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z761,Z3861,Z761,Z761⟩,⟨Z1517,Z4155,Z1517,Z1517⟩,Z2240,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3203 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z3978 u127 127),Z1003,Z1003⟩,Z1724,Z2385⟩,⟨⟨Z446,Z3388,Z446,Z446⟩,⟨Z1186,Z4043,Z1186,Z1186⟩,Z1883,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1413,Z4107,Z1413,Z1413⟩,Z2045,Z2757⟩,⟨⟨(R u65 Z821 65),Z3883,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,Z2262,Z2884⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3272,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,(R Z2433 u127 127)⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,⟨(R (R Z1292 u25 25) u58 58),Z4059,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1920 6),Z2664⟩,⟨⟨(R u70 Z670 70),Z3739,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1457,Z4123,Z1457,Z1457⟩,Z2154,Z2780⟩,⟨⟨Z878,Z3925,Z878,Z878⟩,(R Z1586 u127 127),Z2306,Z2908⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3306,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4011,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1823,Z2470⟩,⟨⟨Z560,Z3546,Z560,Z560⟩,⟨(R (R Z1374 u89 89) u123 123),Z4075,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1958,Z2686⟩,⟨⟨(R u71 Z723 71),Z3803,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1491,(R Z4139 u127 127),Z1491,Z1491⟩,(R (R Z2222 u105 105) u123 123),Z2805⟩,⟨⟨Z933,Z3946,Z933,Z933⟩,Z1627,Z2340,(R u59 (R u57 Z3001 57) 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3096,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,Z3966,Z986,Z986⟩,Z1696,Z2368⟩,⟨⟨(R u65 Z405 65),Z3337,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),(R Z4031 u127 127),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,(R Z2567 u58 58)⟩,⟨⟨Z607,Z3619,Z607,Z607⟩,⟨Z1395,Z4095,Z1395,Z1395⟩,Z2016,Z2729⟩,⟨⟨Z772,Z3866,Z772,Z772⟩,⟨Z1523,Z4159,Z1523,Z1523⟩,Z2250,(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z187,(R u59 Z3229 59),Z187,Z187⟩,⟨Z1022,Z3982,Z1022,Z1022⟩,Z1733,Z2392⟩,⟨⟨Z457,Z3415,Z457,Z457⟩,⟨Z1194,(R Z4047 u127 127),Z1194,Z1194⟩,Z1890,Z2648⟩,⟨⟨(R u6 Z642 6),Z3696,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1419,Z4111,Z1419,Z1419⟩,Z2054,Z2761⟩,⟨⟨Z845,Z3906,Z845,Z845⟩,Z1550,Z2269,Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3276,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),Z3999,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,Z2444⟩,⟨⟨Z513,Z3495,Z513,Z513⟩,⟨(R u122 Z1310 122),Z4063,(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u6 Z1925 6),Z2674⟩,⟨⟨(R u70 Z677 70),Z3758,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4127,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u122 Z2163 122),Z2785⟩,⟨⟨Z894,Z3929,Z894,Z894⟩,Z1608,(R Z2324 u105 105),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3310,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1827,Z2477⟩,⟨⟨Z571,Z3566,Z571,Z571⟩,⟨Z1378,Z4079,Z1378,Z1378⟩,(R u7 Z1974 7),Z2691⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1496,Z4143,Z1496,Z1496⟩,Z2226,Z2809⟩,⟨⟨Z942,Z3950,Z942,Z942⟩,Z1635,Z2345,(R u59 (R u57 Z3011 57) 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z3955,Z951,Z951⟩,Z1640,Z2356⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3315 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1833,Z2485⟩,⟨⟨Z577,Z3585,Z577,Z577⟩,⟨Z1384,Z4084,Z1384,Z1384⟩,(R u71 Z1991 71),Z2696⟩,⟨⟨Z746,Z3828,Z746,Z746⟩,⟨Z1509,Z4148,Z1509,Z1509⟩,Z2233,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3173,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,Z3971,Z995,Z995⟩,Z1707,Z2376⟩,⟨⟨Z428,Z3375,Z428,Z428⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,Z1869,Z2594⟩,⟨⟨Z616,Z3644,Z616,Z616⟩,⟨Z1405,Z4100,Z1405,Z1405⟩,Z2028,(R Z2750 u125 125)⟩,⟨⟨Z784,Z3876,Z784,Z784⟩,⟨Z1532,(R Z4164 u127 127),Z1532,Z1532⟩,Z2255,Z2859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3265,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,Z1744,Z2410⟩,⟨⟨Z471,Z3434,Z471,Z471⟩,⟨Z1204,Z4052,Z1204,Z1204⟩,(R Z1902 u69 69),Z2657⟩,⟨⟨(R u6 Z651 6),Z3713,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1427,Z4116,Z1427,Z1427⟩,Z2117,Z2767⟩,⟨⟨Z858,Z3914,Z858,Z858⟩,Z1566,Z2278,Z2899⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3281,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4004,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1795,Z2460⟩,⟨⟨Z526,Z3510,Z526,Z526⟩,⟨Z1354,Z4068,Z1354,Z1354⟩,(R u70 Z1944 70),Z2679⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1482,Z4132,Z1482,Z1482⟩,Z2203,Z2791⟩,⟨⟨Z907,Z3936,Z907,Z907⟩,Z1615,Z2330,(R u122 (R u121 Z2978 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3078 u58 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,Z3959,Z975,Z975⟩,(R (R Z1661 u41 41) u49 49),Z2360⟩,⟨⟨Z368,Z3320,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,Z2553⟩,⟨⟨Z586,Z3595,Z586,Z586⟩,⟨Z1388,Z4088,Z1388,Z1388⟩,(R u71 Z1999 71),Z2703⟩,⟨⟨Z755,Z3858,Z755,Z755⟩,⟨Z1513,(R Z4152 u127 127),Z1513,Z1513⟩,Z2237,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3182 u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z3975,Z1000,Z1000⟩,Z1720,Z2381⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,⟨Z1178,Z4040,Z1178,Z1178⟩,Z1879,Z2639⟩,⟨⟨Z625,Z3656,Z625,Z625⟩,⟨Z1409,Z4104,Z1409,Z1409⟩,Z2038,Z2754⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,Z1537,Z2259,Z2881⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3269,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z3992,Z1043,Z1043⟩,Z1772,Z2419⟩,⟨⟨Z500,Z3441,Z500,Z500⟩,⟨Z1213,Z4056,Z1213,Z1213⟩,(R u6 Z1914 6),Z2661⟩,⟨⟨(R u70 Z664 70),Z3733,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4120,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R Z2141 u41 41) u58 58),Z2776⟩,⟨⟨Z872,Z3921,Z872,Z872⟩,(R Z1583 u127 127),(R (R Z2299 u41 41) u61 61),Z2904⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3302,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4008,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1818,Z2465⟩,⟨⟨Z551,Z3519,Z551,Z551⟩,⟨(R (R Z1371 u89 89) u123 123),Z4072,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2683⟩,⟨⟨(R u71 Z717 71),Z3782,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1487,Z4136,Z1487,Z1487⟩,(R (R Z2219 u105 105) u123 123),Z2800⟩,⟨⟨Z928,Z3943,Z928,Z928⟩,Z1623,Z2334,(R u122 (R u121 Z2982 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z3092 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,Z3963,Z982,Z982⟩,(R (R Z1687 u105 105) u113 113),Z2365⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3331,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z599,Z3615,Z599,Z599⟩,⟨Z1392,Z4092,Z1392,Z1392⟩,(R u71 Z2004 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z763,Z3862,Z763,Z763⟩,⟨Z1518,Z4156,Z1518,Z1518⟩,Z2241,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,Z1725,Z2388⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨Z1187,Z4044,Z1187,Z1187⟩,Z1884,(R Z2645 u123 123)⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨Z1414,Z4108,Z1414,Z1414⟩,Z2048,Z2758⟩,⟨⟨(R u65 Z824 65),Z3896,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1544,Z2266,Z2885⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3273,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3996,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,(R Z2434 u127 127)⟩,⟨⟨Z507,Z3470,Z507,Z507⟩,⟨(R (R Z1293 u25 25) u58 58),Z4060,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1921 6),Z2665⟩,⟨⟨(R u70 Z673 70),Z3746,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1462,Z4124,Z1462,Z1462⟩,(R u122 Z2157 122),Z2781⟩,⟨⟨Z880,Z3926,Z880,Z880⟩,Z1587,Z2311,Z2909⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4012,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1824,Z2472⟩,⟨⟨Z563,Z3550,Z563,Z563⟩,⟨Z1375,(R Z4076 u127 127),Z1375,Z1375⟩,(R u7 Z1962 7),Z2687⟩,⟨⟨(R u71 Z726 71),Z3805,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1492,Z4140,Z1492,Z1492⟩,Z2223,Z2806⟩,⟨⟨Z935,Z3947,Z935,Z935⟩,Z1628,Z2341,(R u59 (R u57 Z3002 57) 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3098,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z988,Z3967,Z988,Z988⟩,Z1699,Z2369⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3339,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),Z4032,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,(R u122 Z2578 122)⟩,⟨⟨Z609,Z3620,Z609,Z609⟩,⟨Z1400,Z4096,Z1400,Z1400⟩,Z2019,Z2730⟩,⟨⟨Z775,Z3868,Z775,Z775⟩,⟨Z1525,Z4160,Z1525,Z1525⟩,Z2251,(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z188,(R u59 Z3230 59),Z188,Z188⟩,⟨(R Z1025 u5 5),Z3983,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1736,Z2394⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,⟨Z1196,Z4048,Z1196,Z1196⟩,Z1892,Z2650⟩,⟨⟨(R u6 Z644 6),Z3707,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1420,(R Z4112 u127 127),Z1420,Z1420⟩,Z2059,Z2762⟩,⟨⟨Z847,Z3907,Z847,Z847⟩,Z1561,Z2271,Z2891⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3277,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z4000,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,Z2450⟩,⟨⟨Z516,Z3498,Z516,Z516⟩,⟨(R u122 Z1313 122),Z4064,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨(R u70 Z679 70),Z3759,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1478 u125 125),Z4128,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2165 u105 105),Z2786⟩,⟨⟨Z895,Z3930,Z895,Z895⟩,Z1609,(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3311 u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z4016,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,Z2479⟩,⟨⟨Z572,Z3568,Z572,Z572⟩,⟨Z1379,Z4080,Z1379,Z1379⟩,(R u7 Z1976 7),Z2692⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1497,Z4144,Z1497,Z1497⟩,Z2227,Z2810⟩,⟨⟨Z945,Z3951,Z945,Z945⟩,Z1636,Z2346,(R u59 (R u57 Z3012 57) 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474016 ok2474016)
