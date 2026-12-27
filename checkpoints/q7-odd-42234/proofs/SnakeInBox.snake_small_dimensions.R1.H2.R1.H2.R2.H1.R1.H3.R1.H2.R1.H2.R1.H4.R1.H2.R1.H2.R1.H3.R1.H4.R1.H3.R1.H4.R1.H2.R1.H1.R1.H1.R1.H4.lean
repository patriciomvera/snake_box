import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2307655 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 11879686309) (lf 116559507521576) (lf 11879686309) (lf 11879686309)) (lf 6241787981) (lf 57731273498697)) (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (lf 12544200349672429617172) (lf 62129722712165)) (node (node (lf 1270031589472165906) (lf 3408255) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 4362592305) (lf 104576584825608357357961242) (lf 9372026984762366017742)) (node (node (lf 55528357437477) (lf 15301927012) (lf 55528357437477) (lf 55528357437477)) (lf 127007083520195) (lf 14967087265) (lf 8523735103))) (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 15301640244) (lf 11879702699) (lf 11879702699)) (lf 5302214727) (lf 62129453998121)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 136901614182553) (lf 126459138850916) (lf 136901614182553) (lf 136901614182553)) (lf 12617969311018801217558) (lf 132507057873069)) (node (node (lf 12684861595) (lf 1089590) (lf 12684861595) (lf 12684861595)) (lf 5033730115) (lf 68725718556749) (lf 132507192074417)) (node (node (lf 56628540203047) (lf 11275477032) (lf 56628540203047) (lf 56628540203047)) (lf 48933166964745) (lf 6778806339) (lf 8523817025))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751783085) (lf 16643981366) (lf 106114751783085) (lf 106114751783085)) (lf 62127843434569) (lf 132506789388457)) (node (node (lf 30238650343447) (lf 3441003) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738221977645) (lf 138554572243056) (lf 35738221977645) (lf 35738221977645)) (lf 48934106505241) (lf 9298240007368015970476)) (node (node (lf 10805829787) (lf 15704563818) (lf 10805829787) (lf 10805829787)) (lf 46734412161093) (lf 16980353181) (lf 2039929)) (node (node (lf 101716705222823) (lf 15302008932) (lf 101716705222823) (lf 101716705222823)) (lf 128107132035269) (lf 13134550210374361710628) (lf 3449251))) (node (node (node (lf 1417373) (lf 3375433) (lf 1417373) (lf 1417373)) (node (lf 1387139475112755220) (lf 119860189937736) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 5839151123) (lf 59930565173323)) (node (node (lf 84628054252196339615170568) (lf 3408249) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 69823350956087) (lf 14564368585) (lf 132507192090855)) (node (node (lf 10805829785) (lf 11275395112) (lf 10805829785) (lf 10805829785)) (lf 7822338331541218279556) (lf 14967070879) (lf 2072701)) (node (node (lf 129204361732267) (lf 105563317338136) (lf 129204361732267) (lf 129204361732267)) (lf 113813212455107) (lf 13208364209916567371814) (lf 3211535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906349229) (lf 126455112319016) (lf 15906349229) (lf 15906349229)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 139273) (lf 3539287) (lf 139273) (lf 139273)) (node (lf 35737953542169) (lf 128657222615126) (lf 35737953542169) (lf 35737953542169)) (lf 121510330671253) (lf 59930565189677)) (node (node (lf 14698143899) (lf 1089543) (lf 14698143899) (lf 14698143899)) (lf 106115691389089) (lf 121510733373595) (lf 9372026984762097385646)) (node (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 118211393151171) (lf 14832836817) (lf 14093884496544365527102))) (node (node (node (lf 319495) (lf 3457327) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 16643981364) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 132506789404901)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 138553766936676) (lf 1564861) (lf 1564861)) (lf 119311441649815) (lf 139104127639757)) (node (node (lf 12684861589) (lf 13422862408) (lf 12684861589) (lf 12684861589)) (lf 6644359235) (lf 14832853197) (lf 132507057660081)) (node (node (lf 126455112851590) (lf 1187894) (lf 126455112851590) (lf 126455112851590)) (lf 57729259970569) (lf 6913024035) (lf 8389533761))) (node (node (node (lf 368657) (lf 3522871) (lf 368657) (lf 368657)) (node (lf 132504104607919) (lf 116561118134336) (lf 132504104607919) (lf 132504104607919)) (lf 16174948559) (lf 136905372803273)) (node (node (lf 47832446984211) (lf 3375473) (lf 47832446984211) (lf 47832446984211)) (node (lf 68723570810909) (lf 139654889193596) (lf 68723570810909) (lf 68723570810909)) (lf 66526426865689) (lf 62129856929895)) (node (node (lf 10671579287) (lf 16644087928) (lf 10671579287) (lf 10671579287)) (lf 97926090784102505085681668) (lf 1826911) (lf 16712007896)) (node (node (lf 101716705222793) (lf 15704662122) (lf 101716705222793) (lf 101716705222793)) (lf 8560262142083443769540) (lf 128108474179749) (lf 3383707))) (node (node (node (lf 253969) (lf 3539273) (lf 253969) (lf 253969)) (node (lf 1396149973103861798) (lf 131954818023496) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 51133264076883) (lf 109412288176133265261412394)) (node (node (lf 101715631349911) (lf 3506553) (lf 101715631349911) (lf 101715631349911)) (lf 12953575599) (lf 119311307448473) (lf 140203907735783)) (node (node (lf 12953329821) (lf 1105974) (lf 12953329821) (lf 12953329821)) (lf 8412670172896167501956) (lf 17114587343) (lf 8389369917)) (node (node (lf 1417261) (lf 119856968712216) (lf 1417261) (lf 1417261)) (lf 129207314784459) (lf 13208364209366475784230) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 138549740404776) (lf 4228259887) (lf 4228259887)) (lf 14027432133) (lf 66528037642341)) (node (node (lf 1187977) (lf 3473755) (lf 1187977) (lf 1187977)) (node (lf 66524279119897) (lf 139652339056726) (lf 66524279119897) (lf 66524279119897)) (lf 118761551593620) (lf 62129722662989)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 106115557105825) (lf 122060556427418) (lf 7584211025)) (node (node (lf 125355869642884) (lf 16644104312) (lf 125355869642884) (lf 125355869642884)) (lf 7896134315035445444742) (lf 122060556402896) (lf 17114579134))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 13422362678) (lf 16040452263) (lf 16040452263)) (lf 13893198023) (lf 136905372803303)) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548443) (lf 136354877866086) (lf 1548443) (lf 1548443)) (lf 118761685827734) (lf 132507057823917)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 139103053766869) (lf 8892402629997261095088)) (node (node (lf 57727112224777) (lf 13422960712) (lf 57727112224777) (lf 57727112224777)) (lf 99135754491495030974873608) (lf 57731139264549) (lf 3195139))) (node (node (node (lf 630813) (lf 3277119) (lf 630813) (lf 630813)) (node (lf 132504104607913) (lf 126456722931776) (lf 132504104607913) (lf 132504104607913)) (lf 16174948553) (lf 9150666052579048063176)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (lf 16980123837) (lf 136903762043093) (lf 62129856897071)) (node (node (lf 14966579351) (lf 17046741118) (lf 14966579351) (lf 14966579351)) (lf 125907571876035) (lf 69825364451407) (lf 136904768684216)) (node (node (lf 8560081976655523119240) (lf 16644186232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560262142083443769480) (lf 1062977070777794724) (lf 3326217))) (node (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (lf 51132995624981) (lf 130307900137643)) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117023) (lf 16711884953) (lf 140203907735727)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 47834058006599) (lf 122610245099679) (lf 16980476124)) (node (node (lf 4094042157) (lf 131951596797976) (lf 4094042157) (lf 4094042157)) (lf 129207314768067) (lf 130857454854310) (lf 3211543)))) (node (node (node (node (lf 565253) (lf 3457321) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 13422362676) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 66527500738601)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 66524279021593) (lf 131956025983066) (lf 66524279021593) (lf 66524279021593)) (lf 48934106488855) (lf 110016824881924623630434348)) (node (node (lf 6241361941) (lf 11275378728) (lf 6241361941) (lf 6241361941)) (lf 869299194305052832) (lf 1810525) (lf 132507192107241)) (node (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (lf 8486466157489704943750) (lf 122060287901856) (lf 8523849849))) (node (node (node (lf 79790579942186610048679940) (lf 3473717) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189365801) (lf 15301640246) (lf 26941189365801) (lf 26941189365801)) (lf 16040714439) (lf 136904835915945)) (node (node (lf 116558702747780) (lf 3228009) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819194011) (lf 136355146301546) (lf 12819194011) (lf 12819194011)) (lf 48934106603593) (lf 139104127590573)) (node (node (lf 6375596059) (lf 15301910628) (lf 6375596059) (lf 6375596059)) (lf 55530236715075) (lf 14832804045) (lf 1007715)) (node (node (lf 89464347826474012186542088) (lf 14362484822) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 114912455614661) (lf 57731139018789) (lf 3293443))) (node (node (node (lf 1417361) (lf 3342661) (lf 1417361) (lf 1417361)) (node (lf 8855301943827363070096) (lf 138551351017536) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5704933443) (lf 9150666052579047833768)) (node (node (lf 1253401) (lf 3506547) (lf 1253401) (lf 1253401)) (lf 139101174472861) (lf 14564384921) (lf 69826438324303)) (node (node (lf 35736342732825) (lf 1187975) (lf 35736342732825) (lf 35736342732825)) (lf 117111747322053) (lf 12913288357382577569822) (lf 8389615707)) (node (node (lf 1400875) (lf 17046839422) (lf 1400875) (lf 1400875)) (lf 58829979639883) (lf 57731273482311) (lf 3260685))) (node (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (node (lf 66524279136309) (lf 128657088397396) (lf 66524279136309) (lf 66524279136309)) (lf 12544200349672429731908) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 3473789) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1581121) (lf 52233044189259) (lf 140203773485263)) (node (node (lf 29139809902627) (lf 14362402902) (lf 29139809902627) (lf 29139809902627)) (lf 56630687948871) (lf 140202699579551) (lf 139104060407996)) (node (node (lf 11879686315) (lf 11274715176) (lf 11879686315) (lf 11879686315)) (lf 1053962173398212802) (lf 130857387475110) (lf 3408153))))) (node (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 15906250925) (lf 117659019165736) (lf 15906250925) (lf 15906250925)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (lf 121510599237829) (lf 68727060930667)) (node (node (lf 10671595675) (lf 3441023) (lf 10671595675) (lf 10671595675)) (lf 106115691421881) (lf 104576584816600607743361050) (lf 9372026984762366017710)) (node (node (lf 55528894308389) (lf 15435874311) (lf 55528894308389) (lf 55528894308389)) (lf 118211393167559) (lf 14967054545) (lf 8523604031))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 15435874356) (lf 11879702695) (lf 11879702695)) (lf 6375989323) (lf 66527500509225)) (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (node (lf 105565532782744) (lf 128658162139236) (lf 105565532782744) (lf 105565532782744)) (lf 12617996333166656798742) (lf 139104127639781)) (node (node (lf 14832345243) (lf 12885426181) (lf 14832345243) (lf 14832345243)) (lf 5570601027) (lf 68725718556701) (lf 132507191877809)) (node (node (lf 88858040197222780681601030) (lf 426001) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 57729259986953) (lf 6778806307) (lf 8523751489))) (node (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030849709) (lf 16912449590) (lf 132503030849709) (lf 132503030849709)) (lf 12396716465226540220432) (lf 136904835899593)) (node (node (lf 47830836387863) (lf 3457387) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738221977629) (lf 139654083887216) (lf 35738221977629) (lf 35738221977629)) (lf 66526426882073) (lf 9298226494919463764140)) (node (node (lf 10805829783) (lf 16107044869) (lf 10805829783) (lf 10805829783)) (lf 55530505183301) (lf 139103053717709) (lf 8121032793)) (node (node (lf 101716705222821) (lf 15435874321) (lf 101716705222821) (lf 101716705222821)) (lf 128107668906181) (lf 13134568224772871192612) (lf 3482023))) (node (node (node (lf 1679517) (lf 3408201) (lf 1679517) (lf 1679517)) (node (lf 1387141674136010772) (lf 125357748158536) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6107586627) (lf 109412288176133265261609034)) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823216672815) (lf 16711885013) (lf 140203907735787)) (node (node (lf 12953329823) (lf 425991) (lf 12953329823) (lf 12953329823)) (lf 8412634141899923931268) (lf 14967038159) (lf 8389615725)) (node (node (lf 15772000427) (lf 109961363914776) (lf 15772000427) (lf 15772000427)) (lf 120410416455883) (lf 108202919607636519910162470) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 128654135607336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 270353) (lf 3359067) (lf 270353) (lf 270353)) (node (lf 66524816023605) (lf 131955757547606) (lf 66524816023605) (lf 66524816023605)) (lf 120960776315076) (lf 68726792478797)) (node (node (lf 119857371906203) (lf 1106053) (lf 119857371906203) (lf 119857371906203)) (lf 106115691323553) (lf 122610245001371) (lf 9372022478413690945710)) (node (node (lf 125905692598437) (lf 16107044871) (lf 125905692598437) (lf 125905692598437)) (lf 127007486173379) (lf 14832836769) (lf 140203773386943))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 16912449588) (lf 12819226795) (lf 12819226795)) (lf 14027448519) (lf 136904835916005)) (node (node (lf 46731190542357) (lf 3359079) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819341483) (lf 139653278580836) (lf 12819341483) (lf 12819341483)) (lf 122609976533143) (lf 139104127639725)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 6644392003) (lf 16980353243) (lf 132506789224625)) (node (node (lf 126455515504774) (lf 12885426193) (lf 126455515504774) (lf 126455515504774)) (lf 48933703852041) (lf 7181459523) (lf 8121098305))) (node (node (node (lf 630801) (lf 3178813) (lf 630801) (lf 630801)) (node (lf 106114751766697) (lf 117660629778496) (lf 106114751766697) (lf 106114751766697)) (lf 14027432137) (lf 136905372803241)) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (lf 11658900736126696652828) (lf 66526426767385) (lf 69826572574827)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 97926681079912863791333380) (lf 52232909938767) (lf 16712007864)) (node (node (lf 128104984289417) (lf 16107044881) (lf 128104984289417) (lf 128104984289417)) (lf 7969930299079227113608) (lf 130307497435301) (lf 3178761))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 1396149973103861782) (lf 136352864600136) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 48933972369477) (lf 109412288176132714901618730)) (node (node (lf 119309428007063) (lf 3539321) (lf 119309428007063) (lf 119309428007063)) (lf 12953575583) (lf 136903762026649) (lf 132507192058063)) (node (node (lf 12953329817) (lf 12885426183) (lf 12953329817) (lf 12953329817)) (lf 1630279) (lf 17114587295) (lf 68726792364093)) (node (node (lf 3288703019) (lf 125354526933016) (lf 3288703019) (lf 3288703019)) (lf 120410416439491) (lf 131407277777095) (lf 3490067)))) (node (node (node (node (lf 73733) (lf 3375401) (lf 73733) (lf 73733)) (node (lf 7449485359) (lf 139649252048936) (lf 7449485359) (lf 7449485359)) (lf 14832771277) (lf 62129454227529)) (node (node (lf 1319057) (lf 3490139) (lf 1319057) (lf 1319057)) (node (lf 35737953443865) (lf 125358956118106) (lf 35737953443865) (lf 35737953443865)) (lf 120960574849172) (lf 62129722662957)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 7121298999747529801888) (lf 999920078253801626) (lf 7584210993)) (node (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 999920078052524192) (lf 140203706269886))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 14227767350) (lf 16040583343) (lf 16040583343)) (lf 14966972619) (lf 132506789404873)) (node (node (lf 117108525703317) (lf 3506535) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684976283) (lf 138553901154406) (lf 12684976283) (lf 12684976283)) (lf 999917878962077846) (lf 139104396091597)) (node (node (lf 2214846487) (lf 14630469637) (lf 2214846487) (lf 2214846487)) (lf 111063963566275) (lf 121510733455517) (lf 1085498367919390896)) (node (node (lf 89462576903014139050622984) (lf 14227767313) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 99135754527523827993837576) (lf 59930162520133) (lf 3219847))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 7084346957107568115856) (lf 128655746220096) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8855378520966094717072) (lf 9150666052579048063144)) (node (node (lf 86871620378758) (lf 3391859) (lf 86871620378758) (lf 86871620378758)) (lf 16980091053) (lf 119311441764505) (lf 69826438324327)) (node (node (lf 14966841503) (lf 139271) (lf 14966841503) (lf 14966841503)) (lf 117111747289283) (lf 69825364451359) (lf 136904768684216)) (node (node (lf 8560118005452542083208) (lf 16912449553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262142083443753096) (lf 127558718357668) (lf 3178765))) (node (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 35737953558581) (lf 119860995244116) (lf 35737953558581) (lf 35737953558581)) (lf 46734814781461) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 17114325167) (lf 136903761928345) (lf 140203773485287)) (node (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (lf 56630151028807) (lf 140202699612367) (lf 16980476092)) (node (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 981897982156300482) (lf 1071984270166769830) (lf 3227927)))) (node (node (node (node (lf 1122437) (lf 3506473) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 14227767348) (lf 7449468967) (lf 7449468967)) (lf 15906611405) (lf 57731139051561)) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (node (lf 106115288604825) (lf 136354072559706) (lf 106115288604825) (lf 106115288604825)) (lf 47834326425623) (lf 132507057873125)) (node (node (lf 6241624093) (lf 425989) (lf 6241624093) (lf 6241624093)) (lf 869299194036617376) (lf 51133398294605) (lf 132507192107217)) (node (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 1646665) (lf 120960776274080) (lf 8523849841))) (node (node (node (lf 79791760533807327459983364) (lf 3506485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416605737) (lf 15435874358) (lf 35737416605737) (lf 35737416605737)) (lf 16040845519) (lf 128108608430249)) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 138554169589866) (lf 1400987) (lf 1400987)) (lf 66526426882133) (lf 9298240007368016167116)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 46734412128323) (lf 16980353237) (lf 1007699)) (node (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 119310502125765) (lf 59930162274341) (lf 3326211))) (node (node (node (lf 1679505) (lf 3211591) (lf 1679505) (lf 1679505)) (node (lf 11363464596172608667668) (lf 139650862661696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5704933395) (lf 1925227)) (node (node (lf 13745439023113) (lf 3539315) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 136903762043081) (lf 69826438324271)) (node (node (lf 10625612834976808796176) (lf 10200743943) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 125907840344261) (lf 14967070935) (lf 8523833451)) (node (node (lf 58827026571307) (lf 92369177608216) (lf 58827026571307) (lf 58827026571307)) (lf 58829979607107) (lf 57731273252903) (lf 3293453))) (node (node (node (lf 1433735) (lf 3490133) (lf 1433735) (lf 1433735)) (node (lf 35737953558569) (lf 131955623329876) (lf 35737953558569) (lf 35737953558569)) (lf 12544200349672429731860) (lf 129758144315562)) (node (node (lf 7969822190145161560200) (lf 3506557) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356260913) (lf 67626341212251) (lf 140203773485231)) (node (node (lf 55528088969251) (lf 14630469639) (lf 55528088969251) (lf 55528088969251)) (lf 98530627489893313900199942) (lf 9371950412022486253726) (lf 139104060407996)) (node (node (lf 11611234469) (lf 11274731560) (lf 11611234469) (lf 11611234469)) (lf 5167996997) (lf 1908841) (lf 3424537))))) (node (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 12684992677) (lf 119858042454056) (lf 12684992677) (lf 12684992677)) (lf 7315497029) (lf 66528037642343)) (node (node (lf 927837191354318982) (lf 3473751) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 66524279136281) (lf 125358687682646) (lf 66524279136281) (lf 66524279136281)) (lf 121510599237781) (lf 68726792478821)) (node (node (lf 120407194837147) (lf 3473791) (lf 120407194837147) (lf 120407194837147)) (lf 106115691421873) (lf 104576584825607806998102042) (lf 8855513644349823500462)) (node (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (lf 127007486189767) (lf 14967054497) (lf 69827243663423))) (node (node (node (lf 73735) (lf 3309867) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 15704342580) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 108807751488355205487820872)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (node (lf 136352328261784) (lf 131956697071716) (lf 136352328261784) (lf 136352328261784)) (lf 12617996332616565440534) (lf 130307900350669)) (node (node (lf 10805813397) (lf 12885991488) (lf 10805813397) (lf 10805813397)) (lf 6644342851) (lf 12839492372788972978204) (lf 132507057856721)) (node (node (lf 127005338443943) (lf 1187892) (lf 127005338443943) (lf 127005338443943)) (lf 48933703852101) (lf 7181492323) (lf 8389599345))) (node (node (node (lf 7379454313395251101828) (lf 3473719) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751783081) (lf 17046683702) (lf 106114751783081) (lf 106114751783081)) (lf 14027448521) (lf 136904835899561)) (node (node (lf 47832447000599) (lf 3342701) (lf 47832447000599) (lf 47832447000599)) (node (lf 68723839311925) (lf 138555109113976) (lf 68723839311925) (lf 68723839311925)) (lf 66526426865737) (lf 9298240007367613317292)) (node (node (lf 12819112095) (lf 16107217008) (lf 12819112095) (lf 12819112095)) (lf 55531042054213) (lf 139103053717661) (lf 1693419987324829752)) (node (node (lf 128104984289445) (lf 15436226662) (lf 128104984289445) (lf 128104984289445)) (lf 119310502109321) (lf 13134568226422339960868) (lf 3514795))) (node (node (node (lf 1679533) (lf 3457353) (lf 1679533) (lf 1679533)) (node (lf 34638441930775) (lf 126457259802696) (lf 34638441930775) (lf 34638441930775)) (lf 6107586579) (lf 109412288176133265261609002)) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 69823216672799) (lf 14564368537) (lf 132507192090831)) (node (node (lf 106113677893785) (lf 1105972) (lf 106113677893785) (lf 106113677893785)) (lf 8412670170696942895236) (lf 17114587351) (lf 8389501021)) (node (node (lf 15772016811) (lf 116558433779736) (lf 15772016811) (lf 15772016811)) (lf 120410282221763) (lf 13208337187768711561254) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 401425) (lf 3391835) (lf 401425) (lf 401425)) (node (lf 31339638497305) (lf 136353804124246) (lf 31339638497305) (lf 31339638497305)) (lf 990910679573102740) (lf 68726792478765)) (node (node (lf 1286173) (lf 139269) (lf 1286173) (lf 1286173)) (lf 106115557171377) (lf 122060556427466) (lf 1974385)) (node (node (lf 94569275629700) (lf 16107233392) (lf 94569275629700) (lf 94569275629700)) (lf 127008023044291) (lf 14832771233) (lf 17114710238))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 17046683700) (lf 16040452267) (lf 16040452267)) (lf 14966989007) (lf 128108608659657)) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819341467) (lf 128658296356966) (lf 12819341467) (lf 12819341467)) (lf 122060287959238) (lf 139104396091621)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 13356277955) (lf 14832853149) (lf 1085498367919587536)) (node (node (lf 1384489) (lf 12886089792) (lf 1384489) (lf 1384489)) (lf 99135754527527676485877828) (lf 7181459491) (lf 3162371))) (node (node (node (lf 237573) (lf 3277117) (lf 237573) (lf 237573)) (node (lf 132503030833321) (lf 119859653066816) (lf 132503030833321) (lf 132503030833321)) (lf 132505178579145) (lf 132506789159081)) (node (node (lf 84022336846697872777953286) (lf 3441009) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953559213) (lf 14564384981) (lf 69826572574823)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 112713432342723) (lf 69825364451415) (lf 16711876792)) (node (node (lf 6789194545579406164104) (lf 16107315312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8560226109437932765320) (lf 129757943210180) (lf 3211529))) (node (node (node (lf 647185) (lf 3293515) (lf 647185) (lf 647185)) (node (lf 1396146674501730326) (lf 138551887888456) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 48933972369429) (lf 131407546245323)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (lf 17114341567) (lf 16711885001) (lf 132507192058031)) (node (node (lf 7084274890716363292816) (lf 12886007872) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 47833655337027) (lf 122610245099727) (lf 14020088513050138345532)) (node (node (lf 3020251173) (lf 126454038577176) (lf 3020251173) (lf 3020251173)) (lf 129206509461699) (lf 131407143297191) (lf 3178773)))) (node (node (node (node (lf 172037) (lf 3408169) (lf 172037) (lf 172037)) (node (lf 3154468903) (lf 442420) (lf 3154468903) (lf 3154468903)) (lf 15906513101) (lf 62129454227497)) (node (node (lf 1450129) (lf 3195229) (lf 1450129) (lf 1450129)) (node (lf 66524816023593) (lf 126458467762266) (lf 66524816023593) (lf 66524816023593)) (lf 990910679573102740) (lf 68726792429645)) (node (node (lf 6241394717) (lf 10201636888) (lf 6241394717) (lf 6241394717)) (lf 869299194305118384) (lf 120960977551514) (lf 7584194609)) (node (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 8486466154191170060422) (lf 122060556402848) (lf 140203706269886))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 14362001462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040714443) (lf 132506789404841)) (node (node (lf 85772108734596) (lf 3539303) (lf 85772108734596) (lf 85772108734596)) (node (lf 1564843) (lf 139653412798566) (lf 1564843) (lf 1564843)) (lf 122060220711062) (lf 139104396091565)) (node (node (lf 4228128799) (lf 14630821978) (lf 4228128799) (lf 4228128799)) (lf 1613893) (lf 139103053766861) (lf 1085498367650955440)) (node (node (lf 89464347826477860678582308) (lf 14228267092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135754527527676485877768) (lf 59930162520101) (lf 3227907))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8855234388183685070992) (lf 131954281152576) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5839167571) (lf 8855486620552901755048)) (node (node (lf 117657945956486) (lf 3424627) (lf 117657945956486) (lf 117657945956486)) (lf 16980091037) (lf 14564384969) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125907840311491) (lf 69825364418639) (lf 8523849851)) (node (node (lf 8560118009301034123400) (lf 16912621692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1663051) (lf 129757741613220) (lf 3195149))) (node (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (node (lf 31339772813353) (lf 125358553464916) (lf 31339772813353) (lf 31339772813353)) (lf 48933972254741) (lf 130857723322570)) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 17114325151) (lf 9150562459341049888920) (lf 131407411994831)) (node (node (lf 6644097059) (lf 14228185172) (lf 6644097059) (lf 6644097059)) (lf 56630687899719) (lf 140202699612319) (lf 16980345020)) (node (node (lf 7315234853) (lf 138548666662936) (lf 7315234853) (lf 7315234853)) (lf 1053955576194228418) (lf 127558852591782) (lf 3277079)))) (node (node (node (node (lf 1220741) (lf 3522857) (lf 1220741) (lf 1220741)) (node (lf 7449600047) (lf 14362001460) (lf 7449600047) (lf 7449600047)) (lf 8707854109071898132676) (lf 66528037642313)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184553) (lf 138553095848026) (lf 136902151184553) (lf 136902151184553)) (lf 12617996333166656897094) (lf 139104396091627)) (node (node (lf 10805813403) (lf 1089588) (lf 10805813403) (lf 10805813403)) (lf 869298094524989600) (lf 68725718605909) (lf 132507192107185)) (node (node (lf 56628540153895) (lf 10201735192) (lf 56628540153895) (lf 56628540153895)) (lf 57729259987013) (lf 6913040483) (lf 8523849793))) (node (node (node (lf 79791760605864921497911300) (lf 3522869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446953) (lf 15704342582) (lf 62126769446953) (lf 62126769446953)) (lf 8781650092566125297862) (lf 136905372803301)) (node (node (lf 30238247673875) (lf 3359083) (lf 30238247673875) (lf 30238247673875)) (node (lf 104466222497946) (lf 139653681234026) (lf 104466222497946) (lf 104466222497946)) (lf 48934106603545) (lf 9298240007368016167084)) (node (node (lf 6375596055) (lf 15436128358) (lf 6375596055) (lf 6375596055)) (lf 55530505150531) (lf 14832803997) (lf 811091)) (node (node (lf 89464347826477860678565896) (lf 14630920282) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 128106595147973) (lf 13134568226422340206660) (lf 3350935))) (node (node (node (lf 1417349) (lf 3227975) (lf 1417349) (lf 1417349)) (node (lf 1387141674337476644) (lf 116561655005256) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 6107619411) (lf 61030211084387)) (node (node (lf 48932092846103) (lf 3252619) (lf 48932092846103) (lf 48932092846103)) (lf 35738356211759) (lf 119311441666201) (lf 69826438291535)) (node (node (lf 88521357631641) (lf 10201653272) (lf 88521357631641) (lf 88521357631641)) (lf 125908377215173) (lf 14967070927) (lf 8523833435)) (node (node (lf 1342097980676988962) (lf 10200973336) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12175256455500821782594) (lf 56631493189671) (lf 3326221))) (node (node (node (lf 1695879) (lf 3539285) (lf 1695879) (lf 1695879)) (node (lf 35737953558553) (lf 136353669906516) (lf 35737953558553) (lf 35737953558553)) (lf 12544182333624451366932) (lf 130857655943338)) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (lf 35738356260897) (lf 52232909905995) (lf 140203773452495)) (node (node (lf 55528894275619) (lf 14630838362) (lf 55528894275619) (lf 55528894275619)) (lf 98531217785703672605851654) (lf 14967087321) (lf 2089087)) (node (node (lf 12684992683) (lf 105564391079976) (lf 12684992683) (lf 12684992683)) (lf 7315497035) (lf 62129454243941) (lf 3490073))))) (node (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 15906218149) (lf 125355600674856) (lf 15906218149) (lf 15906218149)) (lf 7315628109) (lf 62129454243913)) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 126458199326806) (lf 35737953542185) (lf 35737953542185)) (lf 119311307415701) (lf 59930565189709)) (node (node (lf 14698127515) (lf 1105925) (lf 14698127515) (lf 14698127515)) (lf 106115691389105) (lf 122610379350219) (lf 9372026984762365821102)) (node (node (lf 88253503491431971867082756) (lf 15704342535) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127008023060679) (lf 14966988961) (lf 69826438225983))) (node (node (node (lf 188423) (lf 3326251) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 16107044916) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 108807751488355205487591464)) (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (node (lf 136351858360472) (lf 136354743648356) (lf 136351858360472) (lf 136351858360472)) (lf 122610110881991) (lf 130307900350637)) (node (node (lf 14832378013) (lf 13422362629) (lf 14832378013) (lf 14832378013)) (lf 5033746499) (lf 14832853205) (lf 132507057856689)) (node (node (lf 95668787273862) (lf 442385) (lf 95668787273862) (lf 95668787273862)) (lf 48933166948361) (lf 6913024067) (lf 8389599297))) (node (node (node (lf 237585) (lf 3506487) (lf 237585) (lf 237585)) (node (lf 132503030849705) (lf 109964048269376) (lf 132503030849705) (lf 132503030849705)) (lf 132505178595529) (lf 128108474212521)) (node (node (lf 30238650327059) (lf 3285391) (lf 30238650327059) (lf 30238650327059)) (node (lf 68723570810925) (lf 139654620758136) (lf 68723570810925) (lf 68723570810925)) (lf 48933972287513) (lf 1957999)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (lf 55531042086981) (lf 9298154428528259072156) (lf 136904835801273)) (node (node (lf 128105521160357) (lf 15704342545) (lf 128105521160357) (lf 128105521160357)) (lf 128107668971721) (lf 130307766132933) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3490121) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 34638307581975) (lf 128656283091016) (lf 34638307581975) (lf 34638307581975)) (lf 1744981) (lf 109411845445267746617638954)) (node (node (lf 101715094462613) (lf 3473785) (lf 101715094462613) (lf 101715094462613)) (lf 11732696719620923834398) (lf 136903762026697) (lf 132507192090799)) (node (node (lf 10805813401) (lf 442375) (lf 10805813401) (lf 10805813401)) (lf 8412670172895966150788) (lf 14967038111) (lf 8389500989)) (node (node (lf 128654538801323) (lf 117657945423896) (lf 128654538801323) (lf 128654538801323)) (lf 129206375243971) (lf 13208364209916567142438) (lf 3293455)))) (node (node (node (node (lf 13020217476) (lf 3309861) (lf 13020217476) (lf 13020217476)) (node (lf 3288719399) (lf 136350717116456) (lf 3288719399) (lf 3288719399)) (lf 15906480331) (lf 57731273269289)) (node (node (lf 663569) (lf 3440987) (lf 663569) (lf 663569)) (node (lf 66524279119913) (lf 138552827412566) (lf 66524279119913) (lf 66524279119913)) (lf 120960776315028) (lf 68727060930661)) (node (node (lf 1946378261) (lf 1187845) (lf 1946378261) (lf 1946378261)) (lf 106115557171361) (lf 999920078253801626) (lf 7584211053)) (node (node (lf 125355601207428) (lf 16643981319) (lf 125355601207428) (lf 125355601207428)) (lf 127008023109831) (lf 14564335777) (lf 17114710206))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 12885426230) (lf 12819226791) (lf 12819226791)) (lf 16040730831) (lf 128108608659625)) (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 131956831289446) (lf 1548459) (lf 1548459)) (lf 122060287959190) (lf 132507057823949)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13624713411) (lf 121510733455565) (lf 1085498367919587504)) (node (node (lf 31338833174537) (lf 13422362641) (lf 31338833174537) (lf 31338833174537)) (lf 99135164195684672269221896) (lf 1876069) (lf 3187075))) (node (node (node (lf 630789) (lf 3244351) (lf 630789) (lf 630789)) (node (lf 132504104607917) (lf 125357211287616) (lf 132504104607917) (lf 132504104607917)) (lf 16174948557) (lf 136904835670185)) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953559197) (lf 119311441764553) (lf 62129856897103)) (node (node (lf 12819095703) (lf 17046683653) (lf 12819095703) (lf 12819095703)) (lf 117111478853827) (lf 52232909938719) (lf 136904768684216)) (node (node (lf 8560118009301034123428) (lf 16643981329) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560262138234951729288) (lf 129757943210148) (lf 3227913))) (node (node (node (lf 647199) (lf 3342667) (lf 647199) (lf 647199)) (node (lf 11437260579666835849238) (lf 139651399532616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 51132995625029) (lf 131407546245291)) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (lf 140200686117039) (lf 14564270233) (lf 140203907735759)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 56629748359235) (lf 140202699612375) (lf 139104127525053)) (node (node (lf 4094009387) (lf 128653061865496) (lf 4094009387) (lf 4094009387)) (lf 129207314800843) (lf 130857454854342) (lf 3162391)))) (node (node (node (node (lf 303109) (lf 3424553) (lf 303109) (lf 303109)) (node (lf 4228243499) (lf 12885426228) (lf 4228243499) (lf 4228243499)) (lf 14832738501) (lf 66527500738633)) (node (node (lf 1712273) (lf 3342685) (lf 1712273) (lf 1712273)) (node (lf 66524816023577) (lf 128657491050586) (lf 66524816023577) (lf 66524816023577)) (lf 1761367) (lf 68726792429613)) (node (node (lf 4093878293) (lf 11274616837) (lf 4093878293) (lf 4093878293)) (lf 869299194305118368) (lf 122060489179290) (lf 111225344864161882050265136)) (node (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 8486466157489772093574) (lf 122060556337312) (lf 140203706269886))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 14630469686) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 136904835915977)) (node (node (lf 116558434312324) (lf 3178857) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564827) (lf 131957099724906) (lf 1564827) (lf 1564827)) (lf 1777753) (lf 139104127590605)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 46734143692867) (lf 139103053766813) (lf 1085497268139327664)) (node (node (lf 89464347790445215167578120) (lf 14362001425) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 99135754527527676485861384) (lf 55531981545509) (lf 3260675))) (node (node (node (lf 1286289) (lf 3178821) (lf 1286289) (lf 1286289)) (node (lf 8855301943827497287824) (lf 136352327729216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6107603027) (lf 9150634525732254580904)) (node (node (lf 117658348609670) (lf 3473779) (lf 117658348609670) (lf 117658348609670)) (lf 139101174472877) (lf 16711885015) (lf 61030076833839)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 125908377182403) (lf 69825364418591) (lf 8389615723)) (node (node (lf 8560118009301034107016) (lf 17046683665) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979623499) (lf 1892455) (lf 3244301))) (node (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (node (lf 31339772813337) (lf 126458065109076) (lf 31339772813337) (lf 31339772813337)) (lf 51132995510293) (lf 130857723322538)) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1144019871287591070) (lf 1794139) (lf 131407411994799)) (node (node (lf 1351717) (lf 14362001415) (lf 1351717) (lf 1351717)) (lf 56630687883331) (lf 140202699579599) (lf 139104060407996)) (node (node (lf 7315365933) (lf 139648178307096) (lf 7315365933) (lf 7315365933)) (lf 1053962173398221003) (lf 1071984270166769830) (lf 3375385)))) (node (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 14630469684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1695823) (lf 66528037642281)) (node (node (lf 10109185061857406386195) (lf 3375461) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 136902151184537) (lf 139652607492186) (lf 136902151184537) (lf 136902151184537)) (lf 12617996333166656897046) (lf 132507057873101)) (node (node (lf 10537361557) (lf 442373) (lf 10537361557) (lf 10537361557)) (lf 4765294659) (lf 51133398294557) (lf 132507192074449)) (node (node (lf 56628540137507) (lf 11274616849) (lf 56628540137507) (lf 56628540137507)) (lf 40136939708425) (lf 7181475939) (lf 8523817073))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 91882494649641645491191824) (lf 16107044918) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1712209) (lf 132506789388489)) (node (node (lf 47830433718291) (lf 3391851) (lf 47830433718291) (lf 47830433718291)) (node (lf 1548349) (lf 136355548954736) (lf 1548349) (lf 1548349)) (lf 66526426882121) (lf 8855504637150434525356)) (node (node (lf 6375858207) (lf 15704342533) (lf 6375858207) (lf 6375858207)) (lf 55531042021443) (lf 16980353229) (lf 203417839222866)) (node (node (lf 101716168335525) (lf 15301640209) (lf 101716168335525) (lf 101716168335525)) (lf 119310502125705) (lf 13134568226422340206628) (lf 3416479))) (node (node (node (lf 1679493) (lf 3342663) (lf 1679493) (lf 1679493)) (node (lf 1387141674337476628) (lf 117661166649416) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5839151171) (lf 61030211084363)) (node (node (lf 84628054252200188107210772) (lf 3375481) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738356211743) (lf 136903762043033) (lf 69826438291503)) (node (node (lf 106113677910169) (lf 11274616839) (lf 106113677910169) (lf 106113677910169)) (lf 125908377247941) (lf 17114587355) (lf 8255266907)) (node (node (lf 11745468587) (lf 10200989720) (lf 11745468587) (lf 11745468587)) (lf 12175328513094859710530) (lf 13208364209916567371846) (lf 3162383))) (node (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (lf 12544200348022960848916) (lf 1941613)) (node (node (lf 50029859676187) (lf 3383707) (lf 50029859676187) (lf 50029859676187)) (lf 4362592317) (lf 104576584825608357357961290) (lf 140203773452463)) (node (node (lf 29140078370853) (lf 15301640199) (lf 29140078370853) (lf 29140078370853)) (lf 118210990497987) (lf 14967087313) (lf 8523735135)) (node (node (lf 15906218155) (lf 109962437656616) (lf 15906218155) (lf 15906218155)) (lf 5436448837) (lf 66527500755045) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p2307655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c40c88650766249c5f88b55123d1f1e196839281bb2ddc05d892f0f8e03725afc64f05451f1e5c88927096e241c0088bef0961037606e89470992132c49587c7124d207635780668f8f02ec4978b5f06fe1c3e4838011001d06de3e3881c81bb24bc06e81b71246247c387826717bd1c3e25b80bb01ba1c3c60441b7836e247a40bc8e5102d06de49784b701762f044a78beb18022eec49d892b098e249c3a485650c92190c32784b3128624dc48b836b0b3a06da5e0c4b701761d243d189430c922ff449384c7125506de00b8013178208f40db8c2b96561792614cb9d1699309e25b8748984b0e1c2584b91898e2e444954b7f8032005c5bf4c2386ba1732610c6af0e6d307e3568772983b1acc6054ad995b220da60dc6cd183316742ef4c178b3a179260acc0d1029304e2bb8c118dfa1e32607c3870bdd2eb63c78bad0f212fe6117808497eb154436c878897bf005c00a891b17be2e8440a4bf390960b2a5efc4b7002e004c5b3874d0bf60a745ef4bf1802e004c2fd864f17bd2eae47a883496cb1d145b2860b0c2e245c49d8bab126d2fb62ad84ae96ab136c5fc470f8e1e253c5f68beb128d1c3e25b870f128e1324265892b124e243c483801116be12bc21b83870ace24ec042819d122e09143cc879f1296250c29d84510c9a166c245873702d20d64605470f896e064c387892b098e249c5f98b550ea224ec14e8bf08e1f006400b801510d615243a68749053a17ec5fa891b122e250c0ce893b0c5624dc130883310721f243e188fd114a1e2438785c4980312dc5dd8c00981b23d44504c0b8d6a019a604c01700261d343a4829d0bf6245c0dc8269180f2ba44094c0591d2300e44e87fc980324ac26389270aca2fea5ffc6490e912ff6483886b0e9212c421b879d0f46252c4a186490c6214ec1c9832d09152fee1c384b28bd31b4c2f44bf997e61d225f5c4b70e922fcc49384c717d52fce0c98b5517e52fde3e088e2900323b44004bf58c62192c5f8893a97e724ec3278bf1833a245a5f7c37f001d2fb62648beb977624aa5f4c51917cf0afc3ba4be585c209a25f1c5650f212f86128831a97bf06e448b4bdd88aa11f25edc83903722f663e1881897af1cfc41988ff11a12f5635c806697a718e45e8c29d0e952f3e1288318979b1ba43c74b7b8c1a2dea5e5c5430ee12f2647a88f2978f13443a64b61803200545b04bc589a21d225dcc4d717712f0e26884b0978317ec307892709b61d225dfcae910652ef63df88ac977713345dcc565095d2dee00b801303721d145bd8818976f15943d58baf12852e36305892709aa1e845c64bb587e2145a5d9c5270a2120f63e3883c97630a7412881d4975f1ba43c64bad8af21bc40424bab8bf6006400b8015002617d42f8836b070e249c30e894304a21ba44a7891b04c220d43df88630f320ebc4a5843f17531ab439b4ba38bf6055c30285ff0c16250c49b89271746248c5d2c25117492e9e16b8066974b243c483801109aa114439a85990b361cdc2b185670d5e1ac40428067046604b418c4ba382ae135422885990aca1e844a74ba191ea20d41304b9f8f8a21ea5cec47d173722944678878973321ec5cbc89d10752e5647a887497272c2c41c4b91899a12bc2b2855b129e1d744994b8f86ae122a5c6c4af0aca253a5c5c35d0a76122a5c4c36b09692e1e47f88fc970b2d3c46f4b8396361d125c0c3730bbd2dfe2ce85c096fb21945bdc8cf11cd204646e881096f3064c5b289470bf62d9a5b2c60d16ca24ea5bbc0c5123d2dd61c38b5e96e7005c00a826112352dc6315874890cf1f144334b6f91ce1d125b6c6a30ee52dae273874896d30de424e84290bbd2d9e26b874896cb17ec3118927070e17d242ec8dd10b9152e22e854b06f212725b1c36b0be92d8622b847c96bf133c2584b5d8dd21cd25adcb1910692d6626b8b578c621d225aac3870c6e17d25a9c275033a09842f28b5190662d3e47f88aa969b0d142e04b4b8b3a16fa5a4c4f10e992d1e3af84570e7d2c962068b2490d71344257485786420fec1ee834b10d623b442b4b458ba6173c20c86b100cd2d0e2e985cf08320d8259cc43916712d062cf86810cc92cfe3758084967b1b8433e4b3b8b3e1a1433148bd91fe22f259cc23301092cde2cf866a966b0bcc3c74b33881e1452598c2b10a292cbe13985fd0e7208f40ce81830bc22cb60da8b2b91562ca647f8812964f10d42864b25881e1dc2591c2b10a212c860ef82bc963f0bd41798084963b1bbc3c64b1b91422c6647a88e0962f032c0648b0e962b09a42f08b13908a2c4646788b0961f067c0d08add95ba0022586c0a104c12c2e3e188a4961303141354b07833a09a2582c49f08f62c0e57f887e960315d42b9808495ff1f244394aed801206145764afd8a6a019a57dc2d515c92be657287728fc31f843eac0550f661f5257bc6c90bc12bd63d6800895e70fc433d4af1814e02bc577c00915db01543d688ed0fa52bae47687ac95d323fc41f4ae78c2216fa572c6ab0d52019a571c3ef0ae61432570c38709592b7e1f5833295bb01c43d888ef0fc12b6e3f0807095b31f0447b4ad791a223fc46f4ad5865e19d2569c28b145d2b4653b860514f52b3e5668a2f05162852566c27904fe285a565cacb154e2ac42fe8abe95972b2c550860515492b2e2ff8611155d) (q (ReplayFast.packedGroup 6 0x1ebe04b80950cfe1a04633415992aa243c04380a501562bba05ec8d302ee27242cf85af096e255448780950122021c02d8059017a27143e989d10c7207440eb819304e20a7415089a9135a26944ce817d030a202c4e686bf0d02322c64989b9018a3244136832308aa118441f89b500121f2427387ad0fee26c43d78159068631fa649c4db09a226c41a289b499231cfc3ab875f13aa26f4647c52b0ee1322e4508875096e16f430989b109ce136c4da8bdd1371202e46988bf1392167c2d78097012a2d7461687350e6e2764363867f0eb60b84331873f04d20f5442187c112061e242a484fd137a14ac28647d3817a271446988a11392167c3e98c8b191a27345ae89d90eb6323c2de86170e7e26c426a84e11015323e04b80950cfe1cda646c59f0d0218442de4c8b8b3e17ec31a85bd0d0227323e9c0bd138a05dc19a85b90b761f4a644c4a1073e03820acc1590152037a3d8c8ef0f611f863f080708fa722844e4859f096e025c04a80910fa6273431a873503a2075c5ae81930bda09c44ec89a9079a1e844d88745135a31d446f829b136a1f244ce84cd107e26e4643c0c504d91f4e2d7805b00b21c343d287ab0d7e321a05ec8a102ee27242cf85af00b601642eb80bd139a1afc34085fd0b7a1f4c4e887a50f56321e4ea89ad190b0b443b947d38fa626c41a28c8389c626d23e9c095012201d44ac864f1905178e16f80cb04d502f62eb887502ee272404b80950122321405e867f0d0a1a2434385bb0e661cdc4ea86c70c9619343b987710fa6178a405c9b508aa26e23e9c2bf13a226c443a8c85035a234c41a859f096e09c43a288df0f9222ac2f085df02de0dd41b789b9190e14c426989bd133a1d7c39f8955121e021c23280090f5a1ebc3e9880b00aa061c054825e990f146425b89b508f2115c29589bc990b12dc2ff86010b7227444d884e709b613cc4d289b5137226745eec0ad17b902f62eb88a102ee27242cf8095012216f405e82710bc7073403a895903550dce4d48279134902f64e4859f02ee32144d88345136a178c4e884b7012a02443a288df0f9220fc45580bd039a064c2f086c70da6321c4ec40bd896e27242cf8177190a26c41a289b50bc627443a288e90f8a1ff446f87c9115620fc19c83730d8e1b4c4ec80bd190f1e3c152c2db04d226a205ec6d51352321c16d82a50536267405e826a990f1b4c64089d8854b0b6c4d48955121e021c152826b09a62c5c4dc4373896e177c2f08375073e0dcc4dc84d3133a26a405e8c87134902f64aa890f010e02f40608b0e990f2554487808704d6038c070813501462c3a2f1c097012a024426884eb0c9626e44ce873503a2075c1ba86c7032609c42f189a9116203143e1884504d932162eb8095012201d44ac864d190706ac0e84c818d8e1e3a5aec097012a2d7263fc7d300a931f604b80950bf618446334c7b8a92165a63cc5490f1131de22a80ad08f531d630b8c73868a16f2638cb9d0b7931be24e847d06d60cd41e64af58f5e2bd2636c375093931ae3a28c69850a26a2631cc6311d1319e39b89cc98cb18444e64c63973e11ea630c74518bf09e44d44c5d812a024c3d389ad0eda1e6415f89d918b70bb418c4c59815a097a62bc3450b7a31565cd847898a70cbc205836698a3313c5d386b31795313e3ba87730a8a3072610c44f18412e9e16c8ba6989b105420885cc98933124625c53f0d6e1dc2624cbd5188f1dc43b98541174d311659283f298871e343c882f116712de61c78b789883106c03385410d8530fe20b8360987b0e342f785f50dda069a61dc4d7150930e627684d714bd30de20b836697e32fc461b89ff0c2a298a61bc6210c26281a61ac6ed0e6930ce04980971372135c2cc4c318dd22712617c02f006612d44bc4c2d80b2016c04b86c30e6d3026537861b15552fc65f88aa49803300435b86b91811302e60086b50d66302657e806705b21dd2600c7710ee60b5c57e4bfd851a00dc0724bf194d2186c5064bef97d6299430d8a0897d7180430189fe8287050c0a7831895fb14dc57e4bdf85de1e56378879497830a6c0b580f8976f13bc2cc491b923620d25d2c4d309612c6658c87449747158c2c84b918dda2cfa5c6c6330be12dfe093841b18152dee2fd85f490cb233c4324b798dd617ba5bbcb9511c12dd6102806696cb2e54240492f84e21d2a493c4df0e9d247e371878c923723d440a490791fe227a44ac19d03712146581849c903323fc43f47e9969e227a3d9c7b3127501365bb804c8f672dfc49b43af8fca231c42840dd86ea177a026c92f1236247c40c89470522037400b801500260984419883510761f243df87c5107e1fe443188e110f603943a280dd1032251c2fd80c10176243c4838b8d124601344a78be305b60bbc1788269010a064c5bc8b65122e249c5d1838312761bf42fb404d9246055c027804d121a006400a879f0f32250c4a5815b10121ecc44a8b7b12760ebc3f4892a875f006400984cd0a762dd4258859b075e249a5bdc5fb16f617fc3058917126e2e944934b8d8f422e344a78bb712750ebe1b5843f075d2dee0ce8b7a8fd312045b085248f7b01c43de87e890332ddc40c4b73907a096a40cc92f1032135c138874c903324bc26b881896ab0b443ba4819925e037405d88190f8620e45b948198e9217ec258836b0032) (ReplayFast.packedGroup 6 0x26a45dec19d0e7e17845de88d299d317ec32186450c7a26c44d089cd13521b3422b819d0f4626b414f899d015a131c23d88730f9222ac67485e099e7240c678c8e51085336648188af91ca22ba5d4c74d0e9217ec31b89b10c62273431c89a10c5627045d4867f0ee60afc1388cd9134a33be0c1825d17262d3266cc67f0e9217ec3a682710b6a1dcc15f89a504ba20d43df88150f461c540de89ad006e33625d4cba9194f1e8c4d64ba9868a0a7c4d2899d030602b42638ca70b8916c64ec8cc50ab626f43ae89b508ae338c2a48519012e02543d089ad0b62237c3e4888b11a213fc39f83d519d2271467789c90b3e27043cf8cf117522732677cce319e61a746774cf38cea1e7c37089cc99e318a4677c79f139933a62ce85a513822724673c6a3190916c628c89b519c62764662855b137a115c3ae89a50afa1e844d689a904f216c44ce8295098a26c4673879f139a33a4319864d0c7e27144d089c10b3a060c676c73f11a21f24419889f19d7098423a85c099d3025c04a809100ee01d41e887370e6a0e1c34e870a99cf025c04885fb07a20e1c25589c5178218344d04295812e025404987450bf61e7c4e687370ede1ab418e89c105360a522d8c097012a13240568c6308f617ec439887b0f921f14468883b0e7e09843cf85b1139a33965d489c098c713240568c630e89338e662805b00ae156c2a34ce193822c0c4e24cdf80b2244c0c64cdd910e22744234cdb910223d44694cd9853e267213fc5fb04fd2c0e22a8375068a12745818478998b15f46624cd79966267266ac7a10f4e27644ea8097012a1d142fd87ab139a334e39a87370dd21ab44e285ff138133464ce8b05934a02b46508b04999712ec22a8cc711bd331666289b9136a152428c80930122015c4898cd1199521464288cb099a3269422a84bd1991333e11e81ba999b0dac1e54ccb933a02e40794cc9815a32c44398cc78f9221fc6594cc580e6256406b4b0588aa2c12661c81911bd3306062849e997f21cc06287c910fe127a47ec8fd04bd32f604b80950dc61a743994cbb896e025c04984ed0b2e26c428c834508f1121624284f109c626744da8c67815a2692450c2bf04b909fe450827f13b202f44e4859f0b5e12dc02d805909da138c4d889b508aa0d145a6889f114a1f243e188ab10f2319c23c86bf0a321dc2450c27f13b2272405e859f13aa1a142df889f0f9222ac4508cb98f36273213fc27f09da26c213fc9c90b3e02f413f89d50d0a16fc45287c310f212dc04b809309c626d422a834508f232be28c851d137a320e2af85969143192465789b084ff02f44e4859f04fe16fc34089cd0c9226c45a68c8284ff12dc44f87c91972192431889b1138a228422a845d136a09fc4de4cb9914a1f0c43c85af096e016c02c86bf0ee2146427684e3136226d41a28cb788aa11e2242c4ed090931be36385de91fb206441947c188aa025c04888fd12061f243e08873110631ba65ac36b0799121605e89c9096e26c42428c8284ff13ac4ce89b104fe02f42d784b71392016c02c8913196a1b0c29884930eea0d8c1978b30996b167c04b80950e6e1ccc32586310d8e26844e2803706ea177c45587c910c2227c1d985bf066a1a14249853113a932ce24f8ca1818a26a264fc5bf18c3227c614c7c90f5d22861ba89c90b3e21fc455849d0bbe1524363878c8f5f234439f44858b3e1eba13fc0bd1392167c25b80a1193e267413f89b5090a137c27989b913621ebe22a834508fa21e43e188a50b862d342fd87ae890b272405e8c9f133a09fc4da80a10b3e12dc4e884d909de26e44d884550c2e0d14614427f814209fc4ea859f096e13ac274848513a226944d8861718c223843df88a10b7e19fc3b8427f8b3e1a1413f84e5136909fe25b827f13a2136427789b9136211546504cb188aa11ea657c05b00b216bc36189c90b3e025c04a8c2d0e6618c43638cad81ba2712655cb1b0b7d32a62ff8ad78e7e2b5c3a24c678bf618c463389c4994f2e6c2404ca58a561dd2651c5fb079909fe26b827f1371328663a83451739327e06c8057122602d2645c19d1351319e1ba8aff8da6177a14bc2ed063509fe25b84ed09c626c44da8455068a2e742e140bd9392167c0bb80bd0f7e22b413f89d1052e319c4d6827f13a202f43df8841139226943a3827102ee167c25b80950122060c4d082a103a226a44ce819304da09a406282db05c226e44ec84d1192626d43c880ad0ade26f422b8b4708fa2bfc4684c6784fe2744633829d1915319e13f89d1017a1efc45681771392167c14bcc8b012a02440e681d7032617ec3258639139a2bdc4e242958c32268213fc4b7017a1efc42088ad11c2319c4d681771392167c04a809104fe27142ff874504e20a5c14a899d1342073426c84ef032626e44d88c7d86ea179213fcc7d0e8a09fc4d44c7d8bf618444e68b5d0f422762633c17718fa319c4d080950126024464f82710e8a26a42fd81d1032609a416d82d10631327e04a809103ae17ec1b98744993b1b4c2f04c7d82ee27242cf85af00b601644ea86c3191631f404b809501221d1413887a5039a075c4e681930c6a1ccc4e286c70bc1326e3a28283135132661a185bc992f06742f24c9588b2116c5774c918b3e1a1c1a385bc817b02f4645c9a118cf060c4d2480b81c61f4e41f88ff0fed))) (q (ReplayFast.packedGroup 6 0xd1423c8879119e22943cd8d1f0b3109fe6968c3304fe34dc0ba805900b61d2c58286c1090a1e34619817500b2244c02d84e3136a11542768c6b138217342e78361065a06340df85f498d713b44d88d1b173632ea451c8e51145121602d80591a6e1b0403a80770e0e17bc619849712b201dc2768391065a173424289c0960b1d2c25b8c33052a025c04a85190e6a1ba44ec852709e226d44ce8c6b1609319e633847a98d709c43c18cff135109fe315827f13811fee47287fa986731ac4e88175186531ae4dc8d3718d633444ec484990aa2122686c0bb096931ae69c89cd02ea025c04985990f1a12dc26a84d90d8e1ba447989b1133a27143058c6b11ce233c45885df06d6343425a4d3d8de61e3269dc59d0d1e31ca69ccd370f4a275269bc52b052934d60c182609a670dd4698c49d0bbe34be5888884852b0a54696c1751a57025c04985989a530dac24e4d27961a1242691c63f1845332e3568097012a18f439b4295937a05d402b805b052a26e461984cd13a2151c28c84cd136a13544d884d9133a115c6348d2319962702692c47b172f21ec5cb825e999731a422b8d25139a18746654d2598d2025c04a86ad0e6e17ec6654d23896e185c1a2847916332c6443a4d2191c21d1268fc9d91a361e3268ec4b71965346e37486f3139a272405e86131a271a0466b4cad818a09f466082e119ba09aa14ac29513a2138c278899d136a26f422e84b70a3232b44ec854d199333244d24cad852a2744278899d09c626d425b81750a321e4416d89a9134a09dc6564cff934a32b606280ad196209ac615cae910e50a564de817500ae016c14a854d13b232b4615854699c318fc39b4cd78b3e16fa133c2670bcd30ae615878c99ab317430289cc985712dc66a84ef06e626c4594874511ce233c4588c2b139a1eac68947e38fc601c266ac9b5096e26746348cd3135a1eac66a89cd11c232f447988f51392234c5a34ccb98c62692656c9bd052a15344ec84b702ea025c04a84e10a7626c44ea8cd70f4a1e9c4e689ad195a30c62fd8c30995b1d1447388cf11620bb43c98c2b8d8e1ba44798cac8f830dd42504295937a117461589d90eba338414a410f821e040214ac4b70f3e1e843cc89cd135a275429d89b5052a13bc4ce87c10bf6332c3a247c1812e0254049873719fe1dbc363831905b61e2463387c0852b26d43a08497096e14644d884f5052a238446f88f511fe21d443f8479093a0cd41a28375138227143568ce58c521732670cc2b13b212dc04b8095012614641388cd10a7626d4634899d09de26c43cf87a1139a26b418e876f0e6e269414789a10c8218d46704cd18f322752615c097012a015c02d8373185617ec66889d50a8e1e9427089cd136230c639a860b1861334625b85190a762ca44da89b109de334266bc05700b6151c2728c69133930ae4de845d096e015c02d874511be23fc43f8c2b0a8e139466b4c2b88ba12dc3a288df11fe21fc0ba8c2b136213bc66b4c2b88ba12dc3c6879119ca27343d58c2a910723944418cb299cb1b1c04b80950dd223cc4e28375093a221446788b10bbe17ec3008ce49a2726b4669c2ed0f21317604b80950bf6334a615c2ed13592d76679826a965317ec305861d138a2d744e647c98dc61e5a3dfc3f115e61ebe15d85168b630674136429793921b8c39941759a26275468d8c2b137216c428c817513a21e9c3d289ad139a149c4de8759052e2ca43e4875908ba1efc3d74b2984e2025c04a88df11e2317433f87370e6617ec3718745139212fc34289b10c7e27023dfc7bf11e71ba437189c50b4a27223dfc271012e025439a87330bf619fc57589b1097e1d1447087bf11e63172575c6330c7e27142ce89c0852f0254049829682eb16c40ba88d189c61d320bacd1313aa16c427185b10e9230ac4dc85490a32149c4de89a90eb211742fd8175135a1ea44e6864b0c62192431e89a1138a26c44e0819d06ea16742f287c5915a0cae3df88d30e7d05d63ac845d0bf609c417c829d053e26844d2899d018a23444e68175136218dc32189c513820674347826d120e34020bac0c508ba25544878087098200dc24f887f1102221c3e487bf0f8a1fdc44688d3108e038407184ff0e7e09b413580a3015204d4195817502b60024575880691a317ec31886490c7a27144d889c10b3a067401b81830e7e06e459488d09a3730ac2d8807700e6149c2bd4c2b8b6215944ec8d1313aa26a43cc879b0f3a27444e689ad09c61d2432586310c921d342fd863d134227144d889a504e20a7c4e0819d0b3a060c4ce8d0d006e12c40dc836b18553466363867f0e65325e2ce8c969a2f1c2433a4d15836e06f2689c53b0b6134463648d0f8b4a177a686c07312b2034a685c2db1902179a684c2bf0cfe1dca683c2db0f1d31be1b58c6e9a0702846814d058bc20b6c6404d03866a1242680c18316951f0e45887c3108a09a2662c2ed0f1d241e483883e8b6333142b285b099ff025c04a873499fb025c04a86310e6933ee315870899f319fc2de4cf5969e21ca674c4db0e9d338e0bb8ca7815a09825d4c19d0bc116c64ec8ce3198a26d428c857d0ab626f422b875d0b6227443a68749175227144d28ce919ea2684325829d194e273267ac9c5138216742fd818319ea273432489b119ef31845a64cf5938a27042ce85fb0d9a) (q (ReplayFast.packedGroup 6 0x29dc09a85fb1b162f4453e8ad11b1e2a043cc8a7f05a2307a6c7c975136a1e3c37886ef1b1b1e442b580849b17362c52e813514ea17fc6ad8a7c9b1704d4305860114fa360c53a48c3919e230a6c4c38709aa0f226c3c1070a21361601f80fa96c7064c5b145db8bb609b26c1c29d1ab1360612e883791ca20da45fc8f5117d356e14e8d5a96ff10ac2f743a583be08d209ac9b5125a0e9453e81350f3e1e6453d8a7f04a22dfa6bfc45d14e135ee22785969ae31b9c3728084990329fc5bfc2d1063222c63b98b7f0ee921fe34f86a100cd1f7e3ef8070826b28cc1d28a7d026a29745408be314e212fc4588271053627943a288df11fe21fc6bd48b1874a29f409a8a5d15022f8c53884bf146625d44da892d1afe29fc3d28a7b04a20c5418d82bf02d6286c4f2804304f21d140628d711902239c46f8635119e23fc53b88b110fe35426bfc2d1062a092c6a44d7b9af611745398d7d8abe1e426bdccc10a921e426a8c3751aa1343e1ba8d0e843b087410d82689af302a4164825e8fb7015444c87da9aef15346bac45d093935be09585929acf163c39b4d618e5e105439a43a5874a2f42464c14706350e9649689b5053a358453f8a331ace29c409a8a5d0c8a18e43258a7514ee29ec1d288ab8f362a021d2c3750b3a24b44da8d6114fe1a3c3c787910d8e32e42ef88ab116223fc46788c9110a0e9438b82370636157c0b58a7313ca11745fc43a58a920dd41d28d310abe354a6b6c0c504ee09b466e84a29acf0a746b38a7b1ad3192c3a54d67936a24b45f18a81053a35846b2c79b14fd358e26b874c9ac30b443b98775062a0c5c101841b024e019a59fc4df0e992c0605d826c906b19143a747fd94fe0b4418c84511a9e058c61a8b3e826b06b4519839b106a09c414e8a7d0536279409a8a81136a24b43fe8a7b04a219343cc8a7f1aca0b4460e883f82d20c623fec1ad14660e6c41a8271053a29f414d89e5026a1e7c54047b18ab612b209acc811ac6130c062874511ce237c47488cf11fe2274458883f10fe1ff4136813504d51eb63d88008826b03144ba89b3125625cc4da878f0f22152466084a308be118422e8a7316021bfc53b8d6b06f2002458787ad026a23b407187cb0079357e108820f04d1355615f80a104bd35265a38774906b20d41228d5b14fa25d44da8d4915021e3c3c8856b1ad120d65198d5f1aaa2794062831506360afc0ab8a1b04ee356c53e84c30e8a238446f88e911ea23fc44e8835107e1ff412e826d1ade05dc6b04d5b8c9e1d2a6aacd73048a356c6b68a7d12ea26d46aa8d669ae705ac18d4d6d8c9e35b26b8c1d703aa05dc0c9825d177e09b26b7c035007e2794062828501c535b6279874e9ad7067c2d485e0875f1b3c3688071075e0b9a6b4c43b0109357e6af8a7d1ac6359e6a48a809acb114439b4d6397c629c26b0c1930399357e5388ce98c9e33a26aec163021205526adc03f02d613bc07c4d519aa2177a6acc6450e95355e32787509aab1e3c3c8843b02a202126a9c45d14e5354639e84a09a9f114439a4d4b8d3e19d26a4c79f0f3229ec53f825105a20c5240ec35b0b991af6358881c8d771aec03286bc9a8b09e45194d2d936a24b45a387769927167436685e098af018c03086be985f14341048121164a019a5fcc0c5098212825f5c5450a86019a5a3c53f0a82019a5a1c5a50e7d2c7e5a18b158042174a2fbc59d18ad129e25389650bed21ee2d28b148f8706743e185de894f352c6498497094e15bc3c88c2f163d129e2538b4710f617dc4c08bad8c7a2d9a2fbcd4b19262eb46a58c93163d129e6a58c930dd22ebc5ab86310f1e15e425385f7178700c45fc4b479a96324c34e86e30ee61e3c1558b1f0cf20034622487b9a9635046498cff10f613443a48d450bf6192c15f82d11a9a2f0c696487b99fe352c6a08c931a9219fc3b887730a320afc1688d4d1a5a26144b8897d131225d45f5834508ae192c3a484b708f221ec5a3889d11b135266a58d41192635246a6c6f1166935266a48d2c9a9715dc58e4d4999fe26144b8897d131225d43008d389a8f091c37887349a8b313c6a1c01d004212426a0c4db17fd2fae5f58bc3805e00cc4b6897112c20a1c6778bc312e934fe268848e9a730d145a385bd1616235a649c49718661dd415f87710cfe332c4e08cbd1392167c16889ad134a34e438c874b0e9209c426884df192602f44da899d0b8602b4454883d04bd34e666589c1012e025467e8735138a17ec32589a9134209cc68f4d2d810a2c7c2bc87909a3f060c6688d009a3726440424cff8b3a167c5564cdb982a06e23efc8ed0fbd33465c9825c99770cbc1fa4cb98bbe1fa42de4ca1803a04a460e4c6b8e7e336c24e4c67803a008424947f582fe1f96160825c819b01c406687e5118e1fd2582c67f1909256623c8b9b0b81229615b85168f5f34bc24e427f852a149c13f44858bfa16f213fcc3304fe27140ba8097012614644da84550b3212dc27884ed133a26c41ba84850f5d21d615f876c8f5f21d4633448591ea220465084a084ff05d404b809304fe26c4276859884ff30cc0ba827f052a34f44ec852b13aa121424b895900ee0e6c3d786e1197121de47288768f5f17bc1c883f10f5e19f2242c295186605d404b80930a3218ac3188637138227344d88d3713aa149c4da84550972) (ReplayFast.packedGroup 6 0x18c43a54dbf89d636da6dec95113b22af46238a5a9b7718dc3a44c479b6615142a18ae5188d36d64438db509fd26f64de800d111936e61a5800910b136de14f874c9b6b1274195859d0b4636ba6d9c7710eea0b6457247f38fe61f8a6d8cb250666106420b87709b5f00ac210837d0012217a6d6c34708f136ae2ce832a9b53117424f4da79b4e0a0c1478a149b4f27e413c89fa9b4b078433c4da3865a12c26d0c42d086e0f426cfc0c50945367651e86851471366e0a6810a9b330a6401b81bc9b2f2aac30c8a129b2b1af4033835f0ba9364e43f86749b2300cc01784b09b1f13046604d71886e0e6269dc7590eae2a5a64ec5a5193934e604084371a5b034c2584d019a02347e55e86851555347636486629a032af460d8aaa992f33fc34285bc9837167c2de498993122adc3428aa4962b007c58a4b039556284c55a8c971489266666e826c932b0d641e5499182a2035a4c6c6150c3e2a9a022c09100892626341868f154525264a489d100cd26164f480c5146d2606248812b091525f60fc867692f30cbc1a9897092eb00cc01885f88937126c13649718cea255c362496d87e20fa42838363091525a631b874e92cb0a1c0c1825c92c30fc4199495d8c861d3a4abc67503fe19f24a6c1fb031924d60c08b4a9217180c68f48ff89722c0a47ac5fd1835003e4a2800e91df24c447748ed925a23b2472c92511c9237649088dc91b7253446d48d99292236246bc95111ad23564a088d4919f24a446748c7923a231a45cc9151171227649e889c913324e444c48939232224a446c93511190216489808490a72444429402d803600b2011c9090045011600d80448083006c02040438036010a01dc089007500e60448038807b022401e403b804a00ea01cc025007100f6012803c810b242c042400d801a0212007c98d001d23be4bc800e91db25d400748e592da003a46ec969001d236e4ca800e91b3264400748d79332003a46ac989001d233e4b8800e918f259400748b992ba003a44ec985001d22664c0800e91272584007488d92fa003a429c957001d01ee03d800e80f301e400740338066003a018c031001d00b6016800e8047008c007407d80fa003a017c02f001d015642980548013214c004482790a6209a3e8c8530fa101c644c80708f7322643dc486d913221b23ddc8c70f751ede46387b68f6b23743da488b91ba22e2406c8dd10191fce46e87f28f9f23743e7482191de208240fc8ed103d1fbe47687ee8fbb23943ee488791ea223242ac8ff11151ffe42a87fe813f227404f4829913a224a3f5c89d110d087e467821e8e7f236c39f47e791b21cfa3eec8d50e7d1f6646b873e843f20a410f409f8fd6027a038c7e700e101563ee80548faf1f5c02a47bb8fb20152004c7bb00111ee63dc80088f6f1edc00447b58f6a0022677c4551a3932ee2cf8d38875f1b341d74cb98c3633ba649c59d197117de30085f6987b003461e4b17804e2c5a587c029161d31e63038d3a98c70a446314c438066310a616c095185917a62d285e898a717f46494c3f8c063402067c027019d08fe046823e82b7022c0ad40b1802a02c20c3c017030d062600b8188834700a40d1437b80560dea1bec02b06f90d2e00c834a90af006442b434980320d2201dc013007500e600980388887023c221403d802600f259dc75716751f1e01987c6986f008461f4c1f804230da1ccc03307310e460198390872b00cc1ca439780660e5a1c9c03307250d960108364808b00b40224453812e114a05ac01d016902de00e80b68173007405c4255812a0952129c09504a5095e04a825684b3025412c416d812605b2020c02d0081010e0168042967300cc59c40d3805e034a06ac02f01a9069e01881a681af00bc06b436180420d820d4c031035106ae01881aa86cf00841b3436380420d8a1b4c02106d1064600f8190831f007c0c7418d803e06325c8c40b19752dfe0108c529687130c6604b37807e03e2181c2d1194904d609a8975136a0ba417580850606307c1288b910c6a2dfc39a48e3871e17e2421c16b0b351dde2cb859102d613d2181c13514660bb45408975136a0ba4175808505b629dc60f82511b1e09c414e829b06120c0c53e89e50f3229fc224877711ca210c471826b018a29c42b185970b32150425b8d910e891dde3cc8a7f1b2626d449689030eee307434e854114f2165c3ad8c788eef240c460879914fe364c1388975136a34b439b87330eee17ec3268641038e35c42958a5d14ea082c53c8a73099607643ad8745166e1e2447084fd11a723d44698b429b271b1c36987330d3a29e26c7cc1f04a204d41768a81136a24b46b48d8f14fa1e6453f82d1183a1dca6c8c9b5125a17ec2ff8d450d7a29d26c7c2cf02d20c726b4c29d1ad1363634e877291630b44458831c9b17059418e4d49887610b439a4d458e5e10bc39b4c1f826a0bb454089b5125a29ec3cf879b14fa29fc14e8c1e9903351450d4c1f85a232143a68775168e162c101831c979b0e0c2564ad183c619ea3fec277161104d609a8251049629ec3fe8c1f14f91ff64da892d0f4a29fc1688d48826b2b4409a85fb136a24b45e88a7d0ffa297430e8a7b179a2a043cc8c808ffb04d42fd8bd114fa2b444ba89b51b162a043cf87990ffa29ea6c5cad112ea26d43c786fd0dfe363260fcbd315a3)))) (q (q (ReplayFast.packedGroup 6 0x24c429d892d0972002c295888d1e623ccc49c8519003a006c3a388ff0a9216047968915132203ca47fcf310e8e17ec28c89310a7624b422a84b9001614ac4468f3312720d1447f893d16ae18e400788931e6a167c46a8d3d12a215347968915053e1e8c4924f3592b23c760c1891c91ff115425c834508f221cc5a7859d06ea23fc2ef854d1e393cce138892d08aa0084005805f003e39cc2e986430c56191431e86a30bf624a444e8893001e250425c83750b4a1b2469885490a9a25443c882db0f862482798c9310a7624b422a800b0a56223428c805f003e1d2c3a684b709e213b42be88b912523cc449c8e730c561a8c44e8941118e1d7c2d28eaf18ed3cc63a684b71e5a153479289509e5b11541a2847910e620647964f2f896e3cb60058cc111b93cae0c188929e530d140c189589e4f1bcc3c74f258f220bb4492878d04660b6c363805d0042002c02f801f05ea0aa44638921010a1dcc13986fd0dde1be444e89410d7e16942e986430c8a17ec49488931e470dd43e14f219a0e09aa6e9c5e50186374a78fcd4d01093c76363878d12a13c6e5cc84789e33002c318864b0c9222744498e3b12513c5e71f818502fa02bc78ac347067e2bba219c4330a293c4e2688d429e2305b42c281450f213c3e36485de9e1b061466b4f0b8d4e1a940334f09833a169c13680c90f693c1e03180610d853c162508d2f0bc93c0e32483d29cdf0dd4260803717f239bc1da4f0186ee0de456e4b758ee61dc42e7812d16e93bfe16982d517d6019c20c87709dfb14c43ba877105a60b5420c80669d13115425e8e889df7115425e80ad172e11f277cc45107a10e6619683989def11743ee4ef58bfa167461f890b033a227c1628b4f15d21784136826902760eba779cb4f0bc1085610a817303b93606162828703063602778c59f18c2344a777c26b04320b7c3ef496d9d56149c72d851112da1452775c53b0ee21dd41048eeb00ce10542c8859b061e3bb60a3816c9dd704a474a434987f60d22774c34508ae3b9e63085bc95db05f45764ee58b460caa771c4d109593b86266848a9dbf310c2564edd8292034a10cc26b043209b21b6c45f06da128276dc0a304bd2bde2d28af69db300340174ed782d603ea76ac6e10be13b4e22e8c28974711245d14ed1896210dc3e34ecf899613045464ecd866a122a765c2611726393a764c35f19c93b1e0478089076e26ba762c49314f13b0e227859a9d83093c18c4ebf88ae140275ec24f0e653aee25d8dfe9d7318445034eb7815a038275ac0e31d671ffc4444eb188fa3abe5cf87e69d5b05ac2ca4c59851231621dec3bd065a0d8a755c527091d3aa630a8d129d4f15043ba4ea58b2a166c21684529a27060c6894ea3973211f2750c4ed1c193a4e6d985411d253a7e2b385631bf13a76012802912fe3a6e0c181b89867024c04b8c330b2d2f5635b8bd49d2f38840c189be9a573a5c6954e99803a0084496853b09293a5e049809702ea166a74ac53b091d3a4e6d98af905ae2d1a748c02b004e1282747c7cb0075083e0de81b9041e08fa746c52b0ab61652745c51b08f13a26056847c95c313545704e878bbe1cf424e4e858c621d3a109c213043606ea741c5a9032e1782740c32f08160d8a73fce5b092539f63e787d69cf70db47384e7786ba39da73cc0a1092539de267848a813302640674211842206ea4aec4f312b934a622a8d289ceb102c28a4e738b9e175432183609ce3117c24e4e6f90322182736c45d065539ae22a849c92d3216c1bd437d89e625a2194c32906f939a672d85109cbb39742864e678d361732732c5d51cc7253433d4e619572167c5534e5f806e0eca72ec14d0a29396e08f80b49cb3047c2494c0f8c5a303a72bc6a30ef105e60bc82609cab1a8c2ea4e53934a00344634e5186ba1242727c59d0c061702726c09908c2127a725c24f0e6d39263698ab09c8f0d742e84e459076300c0704e4386ba122a720c17915dd38fe22d80a708f538f63e28c529c77167465c4e39884e127271bc69515dd38d651286cb144d38ce3ba87730d722bf2718c345076538be3198c0e9c5b168c2d087ac9c57116422d87ac9c5313cc7064e2788aa2a42712cb971961388e58585be984b13746124e21811202340de4e1f868a186c23c8e1d8e7a2d3270dc213043606d2192c32506550cee22c833b08f138661a285c49c2f136c6dd4e158d9a2942709caa50d962a8a708ca530d962952707c3450901383632187489c17137c48a4e09815a381e49889151c0b0a7c59f4e0389e636ea700c4590b561f726ffc455093d37f6057825e9bf7051c18c4df9801a00c26fbc69b1beb18a42e74ddf8306167461f86df1bbd37ce0c185c4985f1dd43b88c2f0a2137c62198b909bdf16a456e4ded8dc217ba239c2610e7a11cc2e04deb82f205fc64a4de9972609826f3c45908b62bd26f2c61b1699378e527862b14a1378623287b49bbf170456d84050fa9377634c80551189376e4e189830fc137663118a629a0730345d585c11a0609826ebc0a109213756231832a9ba7066c0cb8adc9ba3134c2454dcf8ba61734103818c988b1a8c6228beb0ee137360ce8c9c988b1ae43b9820503fa175433b867b06ae10d46224dcb88fa098419a81770ba5372631e85ce8ea70a7c3a94dc78c5617ba6e2c3570665370e2cf832a9b83) (q (ReplayFast.packedGroup 6 0x19fc69689290bf624b44888909015a029c490819d0bc222d44578849119a09b413487170276033c16e84410fe50bfe00583ab12721914449863d001e2fa449288ff092e2644315889d18ce236c00f805f1e2639cc35189410d9216942fd88dd033a178445688b51756212412f82ff04d12fa647f849700160eac49c86451126264431e800f0c56227463388db003e017c7898e730d46250436485a51a5a24a42fd892d1c0e2fa41a084c7015a2444484801112420b440ce87750bc2146445688b3172a2eac601847b04be09845fe81131bd52fa6696892911fe3c4c49684971c0e131c056800b075624e431e800f0c56227463388db003e017c73986a312821b242d28645112617ec49082d1033a1dd42f0851916ca22b24c8c00b050e0a3470388e48757002c47f84970756381c4c88d2d125223fc789892d092e0eac70384c7015a0d142fd800b18ce236c5f489450306246431c889d0b3a2c1658285bc928b0d145a682610e7a3a8a1d5cd2d125223fc789892d068a17ec0058c6711b6249468983ab128a129c79a86310c96254415f889d11261dcc2ce81830d3a393c4a08921113e1b4c0ce8ef29a2723fc13882891c161d321d5cd2d125223fc789892d068a17ec0058c6711b60eac31c889d0b3a344c45c80ad098e2fa42de867f0ee21dcc28c82bf1c132e5c2404be9914e22a45cf883d04be2fa42404d1389be232e150874c87571c344928d2d125223fc789892d068a16bc2fd800b18ce236c4498655030608f468988a7115230345cf81b7107a232c0de825d057e1dd43b985190cfe14ac446845708f20eac38b87a30d8e254469cc5650f19344e1a2800b00be37cc689867f11aa1dc43b982af0cee19ec37a852b07e534b62fd800b18ce236c47f84db0c86193c31b86490e9a24e4449889d001e09c40c18d2d115230fc33f8773057e097449082d1107206744928bd9047a06d2696c27111fe3c4c4968497036e20f413080ad1c0e2494490823d033a06d2633c8ff1e2624b424b800b1c7a17ec6338d2d119e190c32786370c9224e4449889d001e060c3478b4b121622a4162883d11ca38241304d2d91fe3c4c4968d2d12720d1479b8c671c7a17ec24b800b0e9a34e416288e51c0e0a7405684c711263ccc0c1876b1bd2171269cc8ff1e2624b46968939068a319c71e85fb00163c64007868f1a7218e444981831e5f33446f94d398016003c47f8f13125a34b449c8345073638f444e865518f20a8445388b9173e02b47974d2d87363cdc71e800b0c5618f40078f3111fe002c7028d2d095e12b40698081072534b60058d390ace0e4c6964edf8aca3b7a79bc4d711fd3cce0058345090221e443e8b0b107a09840c189190c9618e40078c7911393cbe47f8f13125a002c15088b9098e120428c851d111a156c28884d71dba12ba796c229034d3cae2d085a315dd38f65b388ff801624c447f88db1c7a3cb44968455118e3cbc45c84bd015a3cf449c8f33128a3cdc3a4874b09da24a41a28efb08fa0b1443e88e5107a0a7479582609e6f02b400586310c92192c44e89291126060c79b82609e7b002c4638f2d125a3cbc45c80ad126212f422a8e3d0042007c2e986430c561914494889d112600dc1ba8921018a2fe479dceb301c13cde1ba80370bf602b425e8455107220cc41d886510322e7c60183b518da11ec5fe843f0a9214640ab85969e67002c4638f2d125a3cbc45c8e3d12623ccc79b8efb068a233c79cc4ed0e913cde799800b11fe236c34788c71e5a24b479788b9015a38f41628f3711ca24f45e98749112613b40c18615125209841a28839161637ca799c00b11fe236c34788c71e5a24b479788b9015a24c425e8e3d1e6624840628f37127a18e431b88931252060c01b8e459c8a098279bc00b11fe236c4638921058a239415f868f1c7a2444484879b1dea254448c8cd305da0a742b58569062a09140424f3380163bec1a288cf0c9e18dc449890b11393cbe00588c71e5a24b471e88ff11b613c4797829f124a0b143a48f351e66003a79ac63d1e3224e2799cf2f001623fc46d829f1e631ea44924f2f89e2007400d80fb01ee058406b4f2d89c6350a792c7eb17f138f648e8c6784e2319c5a4891498cf002c4c8c27711b923fe498800b11fe26443a684f11172319c46e4d7186ea3442633c775123a0b44492827d057e319c496800b11fa15245918f25111a15344a8499191fe1dd415f87710cfe319c4968931001609c44638921132215246b8888d1e6624e447e891509e20a843a488930bf6060c485825d127a20e46dd8b0b12520d146f948fd88aa12f405688fd198135c64c888ff0eea0ac4168892500161dc402f855f0a2a15744a883f50d3a35c2656c4bd1959264647f877500162644591888c932309c400588ff0eea231c15f8c67125a24c479989391322224c3b8867f121624f416882a3124a3c94278895116ae35c63d1800e9323115400582a1053a248445c89251e4a12f44a8854d195923fe498800b0a7614ac496888d1e623ccc49c88ff119e13b43a48dbb0c92193c44e800f11262644010801b001615fc6b883ca932311542ce8921033a3c944a8875d1c7923fe29d892d1262002c295888d1e623ccc49c827108aa146425c834508f221cc574881911fe1d24278857d11723cbc2a689510f220b6c584892091ff) (ReplayFast.packedGroup 6 0x97a1ddc097012222043f58b9511d211f43a28335194505d603b807300ea26f422e81750a92317c25b836b093a22043f58bab11d21d142fd8b290c2226c44e084e109de0eec4da899d0ba61dd40568177057e098a7b2c12d02460af27b1cdbf01693bd613a8ef49e2f3c5c6584f6189263d7e09480b49ebb10641b14f5980163d627adc40b07e53d662688d909eaf14ec3b84f558d1e2d2a7a9c12506313d4637985f89d27002c7494aed868e0cfc5764e1b8942109424f4c7b8336386c2f040df893e31ec06f4f4f818a037a7a6c6491e713d2e2768dba9e932ddc23e4f47815a08ea7a2c4ed1a593d0e32587509e831bdc00d4b9d8e36165a11dc345173a25120c0c23b030206d279fc60306ea0d1472f4f3d8f36003a79ac45d1e693cde19c85a10b813cd62a6849e9e6711243964f3188aa1282792c50d087619d278fcd2f09413c760b185929e3305bc12e4f1388b60caa577c33715dd31ee0ab8c7a9de71d5c4694ef1897a330276bc4570a3a11ea765c80d03113a8e0f2867c9c8308cc17b45e384e6178a0bfc17f1c8137f61618dfc9d3315541b8849c9cdb18e43a74e3d8ebe16943f34c8988aa12f40568efb04be20cc41d88191806322271bc64b05452e5e05684bd172e31da707c74d0e9219141514e0b898e383a703c457097a31dc2a68cbe8fa703843e9826c9a8706741ba8d6c9a5b19243a849458306186c4a24d13834e17c2633c1a70bf12efe36c87de962b026c0804b0585ca030413549918fce1cfc1958b9f107a238423e82610b721d124a8c2cb0f7621324a0c59d18d524f65df825e927313c476b43dd86420f72498c84904d924b6792884692530c242ca4925853e2d223f9cae904d902161ba8bf880bf185477840119852237a005c00b00be2364008800f0f3e25443d588e505da24943f9800b00be2364008800f0f56239416887750f3e25443c885690ad61604042822706312496005805f11b20044007879f12a21eac66288e492431b242d28bbc923b089c12a491988ae11ea48ac4bb1961244e08d81171961244626e84ae921305f413048ff88ae318a463c2af0ced1fce0058011001e017c46c87a511b51f960d28245046900861768d7c803f1364257401d830a1f9200dc1e50ced004600d87f3124a0044138800b00be236447f89510f1a1e3c0a9801f1272007401085fb0bfe186449e891918ce17c40d28084803b238400f8939003623fc4a8878d0fe62494005805f11b21e9c00e88db0d3a15942af8941126222342cf88c68043002c02f88d90e8a1e9c25b88db1d32159425d8930803f1fcc492800b00be2364010801f0baa1ab43d388da91ff1fcc48e892480371fcc492800b00be2364689801104e2006c00e48c78ebe39b200ec7f3124a002c02f88d90f4e236c3b982a91321006e371894100161ba444e85a500be2364363801b003e19fc38c871b0e3a2c5449c85ff003a1d1447088e7181a2c445a585e10326074478e8892803b002c02f88d90042007400d84b709220f4c49684c512511fce3f9895105da26423f9c00b00be23643f988c716a9232630c8d2c918f23fc005805f11b2231c00882710042006c00f879911b614ec295892d111a115c4648941190a19fc35689390b3e30a444f88df18ea1d1446785fb0bfe186422883cd127a246412881d10bda353a47fc00b0eb61d5446a88db11931a7464248c78016017c46c8021003a006c25b8491125a131426484bb119e24544778451079605ac07984ab0b3101763708e2e8023002c02f88d900ba254400887f38f32236a008c00b002223b4010801d0a76124a02ec99105ea3c7c010801d0016004447684931a861bbc2be878c80230174582895100220bb43c787910de21bbc38e88c90109004602e8c851c0e008400f85d512722c144a8891300ba002c463805f11b2236c49088ff0016017c46c89111212006c008801f0e8a23844738c0d17562c4412e825f030605f40c280a7015e246412887f30c9a18d40e68929113a064c1a2859d0bca16f41b78e369c0f2c144a8805d057e0bb46a6878f0f220c5c377814701092c1602e88ff0016017c46c88c70f32236c5828893190a002c02f88d90cfe1a744a0875b1a5a1ab449c4d2d851e060c2cf85bf113e22a45858c29107a239c130846d0e892c16005805f11b21e6446d805d11fe231c3f9864d0c6a1904494889d127213141a2859d1a5a1d144708c0d160937ae11481aa8fe7006c00f87f291ff002c02f88d90036007c2fd8b151272186447f4d2d8016017c46c892184f2237202ec00b00be2364463892512420afc16288db00ba344e3d0895097d3054c5f4405d8ee61a7402e8d4d03ce319c04282f50f222fa60a682bc9243002c02f88d9118e2494145891d12a22644490891517d23c7c633c56916392fa600e801b02c2053c07849918f1e1e4437886ef0ad60212490c00b118e24843c68b1d0de20bd40424921801615242b2893111fa2372489c00b00be23644898021003a006c25b84c5099212ec467891511de114407d8be30aca0f2c0b08b390f192476005805f0f42236247fc9190fe709440eb405f80be2472220c5a10b462bd21d5c1831d950bfe3ff80e480bf23fc5b382ff00160eac49c8645112618f40078be9124a08f447f8497132218ac44e8c6711b6007c02f8f131ce61a8c4a086c90b4a))) (q (ReplayFast.packedGroup 6 0x3142ac88571082220447084a10bb61d1242bcb95117e11e4331842310ad15663ab8cc111022f2443a8c5a84ff015c4ea808713a21e944e6879913b202542338d2b02ea125c27a87a7135a353c37189c90eae025c39b867f08aa267425e80930a923e7c3c58319057e1db444188f6810f34ac0ba8455133a12f402b89d5012e0254049807500ee09fc2768597136215242ac89d90f361e744e689ad010e1cdc39a867f10c227143858c6d0d3622044e08c0d0b3a18046394861812a025c39a873708aa12f403a807300ee1b846778d830e9626a44d08271018a330401b8e53111202b43ff80e08ab3152422a84bd1f3e33222abc62b0e95021e2fd8175133a12f44aa8087121e13b431e864b0c6226c44e089a1138a3cfc1ba8dd310c102f613e80ad058a24f405e44298f7a226c2ac43738186155c24f42a5885238e20bac9b902ea3e544e8417580ae2754619879913b102f61708b0880b70fc4286405798ca274469b80570eea276416887a11359015e69b8775186601cc03a80771a6e01644de845d012e024c2cb8c6513a23e8c33f8d2b00ae016c1b989c118ba152425b874511c2237c6068ae9103212741b58175139202f466b41759e4e1bcc2fc81930549016e7d186ad139a31944e882d102e9015e7d18c3300e601d403b8d3700b226f422e8c6513a2025c04985970a9234ac4e28cd500b6270435686a3139a27242d286c91f3a26c427084ef136a015c4d2405b98ca27444e28cd5186601cc03a80771a6e01644de845d012e024c2cb85491a5612dc02d84e509c226744d88c6918da32f6661874480b727142ce8c3300e601d403b8d3700b226f422e8c6513a23e8c33f80970126165c2a48d2b096e26d402d84ef136231b47cb8c7480b726d44e28c6513a233546198d37012e024c2cb85651a5612dc4ce84f518d21d1402d89a498cb3e8c33f8097012634dc2cb85491a5612dc26b84e309da13c44dc89b51362267422a8cdf0eea319465e89c518da22145888cc7138218047cc4cc786ea332c35189cd1392181c7874cbd857e33f44e689b5137211544d8867f00ea01cc03b8e53015a32f44e083450c2631c265ec9b500ee01d40398e53137218ac3a58271197a174c19a8efa997b26d403b807500e6394c05689b908aa05dc12d8cc71065319615f899d136226d44dc867f00ea01cc03b8c6513821a8c4e485a5138a18ac3a582711ca623f44d44c65936a11544ce84b7068a167c2ce89c9138a32f437989cd0c263e944ce85c502ee31944d08df31349319625b807500e601dc31c8c650bde26a40c9836b1ada394a66fcd2b09c626d426b89b908aa13c44ce84ed13623e8c33f8097012634dc2cb8549096e0254048807300ee15ec65282bf19be27041a28cef0d3a27343098fa91f4e16f42e2859d1f5605dc4e289a10c72075a7d5c2bf00ea01cc03b8e53051a3bea7d4c2711df626927d3c4551f4b331c44f4cef93820d1433f89c9017a167c2e1889f103233ba66fc9d9136226e403a807719961a8c4e6870713921b2c7d28f7f138a371c2f883910e960cb42e981bf19bd3dfe3038f7e9f4b17ec31589c51eff16947bf4fa39a6e1dc27d0c6850b7d3e7e03a807300ee14742af89bc9f3b12fc6994f7d8c263df27cdc1ab03a10a5e04b80950cfe1a1414b4c5b812a024c62d4f99896e138c2768c33136a26c422a8375068a12742de8f97981a220267ec6e919f93e5626b8d2a986726e42b28c329f270cac4208b089f2322046604f8f81ae03ca7c6c3350b993e2e06b80f887330f441cc83d29f131a941aa867508720cca7c3c2510e5d3e1634086629f071bec3cb4dd3969e2064743849d09461b7439e845f08c2374a743cb4f10323a1a7c0c2cf020e04ba63bc4bd18ed3dfe2608d329efb1a046394f7b89a2122a7bcc41b025a019a6f0c4631bc1364e4d48633070e13542f784ad0bea1bb46c94f779ee615045a38c011eeb0b4c3b94f738eea1dc416a8c009ee3115c2628ad69edf114427085909edb13342564f6b8c6a3da60d285f099331a5464c4f6785e21e42785c6ff05de1e3a77fc9a9001a237277ec2510e6d3bae76c8a590f422b2276cc7990f4e296a74fc4510b3510ce21985109173267400688b89ce309cc1344e339432289c50e860706ea34c46fcc6c91449319604a809103a21d1c0e64c5d98ba31926d9c31f1ce1002e0058efc9b2b002c77f4d9380163a7a6c8c00b1db12f560058bd4996b002c7854af980162be2623c00b188d2dd60058b749947002c7754c2f801630ba641c00b1c65317e0058df898a3002c6ca4c4f801636ca622c00b188901ee005807a9893002c6c94079801601e2017c00b005d01f6005807c8063002c0184c4180163642019c00b006525d600589749163002c4584beb80162faa35ec00b0d792d1e0058b4690ff002c43f4c1d8016313a605c00b188130060058c1c97cf002c6284ba7801630025a2c00b18912ca60058ba695fb002c6054afb80162bf2572c00b1689019e00580669293002c57243bb80162bea0bac7ab1359016e69588df103223845ca84550976025c049809109de26740568c7708fa146419a85970a9212745948cb480b3025c0498c8280af119c02d805900ae25240ba807700e601d44de845d0a92317c25b849709ea267405683bb19652ca60568c5f0bf61d144708bab17ce) (q (ReplayFast.packedGroup 6 0x32458c05711612fae02b8bea8d7b015c35e4b4780ae2d1a43fc05710fd328602b8ca0983b015c60e4c0b80ae302a600c05718012f9e02b8be6974f015c5d34b4580ae2d12621c05718852ca602b8b2895fb015c57e4afb80ae2bea572c05715c9010602b80408087015c0214b3980ae2ce2033c05700cd252602b89488777015c1dd4fe58bfe06145a581f704b93f8e1c285f29fc3015c62f800d006617ca7efc59d0bfe16f27eec0570a6614bc0334fdb89a612423e0c4bf0f813e862cf8fa09fb308140c84d1b80ae346a7ebcac305c229527eac5950b32104c2294fd380ae15945f1878d05ea2ce42564fd180ae252433b4fcf895a12d426e80d28a27015c16a82d3055a019c57d83e90a253f3602b800d11253f2e3d287a714a92fce66d8e4e85f709d40ce86030b3a060c2e0889f11522d3c57481b7107a0a5c2f2826904da31ec0da825d04c2109c09d81f105f6045c3ef8bf29f9317d42f78fc78462069a7e2c0570a7214f40334fc39f862b243ac8a9e9f871d543ae8a9c9f832b043aa8ac29dd73bac5624fbf80ae1e647498a2a9f7b015c356881d16e93eee02b835d1c8617342e989810836081c0334fb9853a1d327dbc19d0c1e17927a1c29d1e853ed61ba84c1180e3ece69784a29f6310c419883f29f5f0fb40f34fad80ae0fa4033852d020a14427d5c6ff0f2d3ea6092816c9f4b054c7d24fa78c5217c27d2c14b0a213e8e3698a249937193464d4f9f850a285258ac16b0b3104e628184ff02722c527cec64d0e6d3e662cf8ad69f2b093c18e4f8980ae1cbc396824f089e2d1c594877a9f0b21dc65b4f7f8cfe10fc39641c980ae07240204f7d88a616427b5c79b144d3d5602b858702d221fc3994f3f89ae12b26edc3451bb53c3e19589010f113c3621b89cc9e030dd43698c929d930d1425c84550b3a31b476488809deb0d1425c84550b3a0dd43008ec9110222b4636877f0bbd3b266068b950b7a1d9423c4e7980ae192422884ed1a5a164414f829d00823c0c1e8832d183d38e61a28df986ea376e3008c929b6b115425c85f69967015c3c88cb30f1936be30085fd14d136665138a1b144631e450c4d9180ae364269bc183137112162ce84849a57289c6fc8a2299fb1d7c677c7c51a21337e2bb8cd78df21e3266ac6fb0f1d332e11987049993115406280ad097a09dc5848841108e2e5460187eb08f6146406f493d927a2c22663c057001a236a1e7c3cf07a210441b34cb3829e2ce2657c03f03ad326e01f81d4992f08c462fc05718bd248630489209917196c64b4c738bfa3d52344c6891e191c0e02b811f00cd1c0638080830e0531a622e8db495db005c5764c6580563c0262ec60b1f39316e3648f7e87c30f847c448fd84ee23f249dc93b1bb530ce2cf8f848feb0a1c3fa4c318d5e3b22193c3271b5d30b63118d9895ff169457f4c078c0e35c25edc59f1ef92f0e3768f6a971b133474a434986420d2204ac43101292bae19a83c893b3015c006889c93ab015c00688e493a3015c0068974939b015c5e149c98ffe21f24e2c1ab03a9270616289b984e609724dac0a304c126c65c8850c935b00dc5ed8ca6935302b413b825e934b19144ce49a189d602d24cec4eb0e9f0a843a7497985c239c24aac1f303e206d224dc49b198124c649888b4926b18ac3a7490f8c7a1d22479cbab04b9226e3478ef49107192c3a4487585a21dea0b7c5a302de16fa430c2ed0f2d215e3748b8c8bb709d46f445599066097227ac26d180e06e21c9cf63091d0a5e2ce85e0852b1a4c63f427f916a21245f240978322075a04ac3310725024e34e8770812333746cf4087858a097a03bc45d0a9a31b203ace7904bd01ce1ab897880b31c2433b4057812a021c4da805713aa025c049807500e601dc69584b709c6139426684e113a226744dc89b10f321e944ec89cd18d202443a288df103201642cb89bd0a9211746594095810e26d429382948123025c04a8c30810f015c4ea8087012227643cc8d2b09e227420bdc13b093d05d6290834108f1056605c80fa8123021c02b89d51a5613c44e880910f4a2732048c17b1866021c69584f113a213bc4d884b702b217ec04889c50c5218d44e089a1068a32dc5ca88e1193502460ac817b010e34ac27789b11866115425b805713aa025c04a80910e6619fc2fb81751382169434d89c882f7015c4ea8097012632ba0bac095012e1ccc33f83750bf611542fb89c10d3619044e489a11de622b464585e48123021c69584ef136230cc1ba81590bf613c44e88455096e025c04980910d8e23cc69885df0a9222b44598b110b2e2e543f588e70a3212843a2847b017609c405080f082b330cc0438d2b09e2274427789b108aa015c4ea8097012a1cd436386e90dc623cc4e289c906ea182c2ef8ef31159021e233805713aa02540ba84971a56021c4e884f50f4a1e644e689d902b2271431986e91a9d05664ce805713aa021c4e8879913b231a43d289cd02ea119c695849709ea12f403a807300ee09fc2fd863f15d619343a289c11342238414b8c0d172a2d2c2de893502f60cfc1a381591dae32c44de851900b109fe4ce805713aa021c4e8879913b21e9c4d68c690f4a27342338d2b02ea125c27a839b08aa12f404b80950126353c39b86c70dc623cc33f89c9185a1d5c2d7827f0b2e146414a84f71352) (ReplayFast.packedGroup 6 0x2a0414790eaa11f423c51350f3957629b45478ab3180e2b02878c2330f1943be1848598a1db132425d89e6a1d72c6465b50e3a1c643a67e58abf0f52295a872c7a514f627c48458c63144d438e52c8ac50f562b02870c43b001940b6119902ca1bf02040a58b910a2d432e22a89589ceb08941198733205d395e2cc83090e9933ee8658e75212a395c67d83571f4a437c871807d219218f4315870921c1437e87290e29caf395c16982d50556019c205867a99f7432c73a909521be43a40a98cfb0c86432267dd0e902a6432c73a909521be434c33a843b19f64322874d0df219639d42e4805b0a1a0fa48698e730c7e40ba86fd0cb21be43963c590e1856a19da86fc2f505da432c73a90950b92016c286807d11b60fa48698e730c7e3f2c68d4e75a1be1de416982d5055a39d403350dfa1d243847d290e321ca432c86f834f11ae236c86486491e79437e74090dea1d3157c87150e79136394a872d095219541e683c8ac2a1c70adc28850e1a1962dfc86fc67b0572145286ec6490c6e1c2267dc63d19f542ae56390ab1589436e46d8f3d11ad397e5338a0b155a2a2472f89eea1b32aec5218ab31b9a28423e1c2750f8531763cc8abb14fe2a3c5598a6d08aa317286bc70713a1435625f84bb14b941c68688a80a05f40bc8384e359c6a28b2869c40b065e0d8283ad075212e1ea452d50d194de12e454850cf957a29bc5618a91156a0dd422a85a50d9234c272fc3751cbd426653c8a711466297453b89e5213229ea866ca4b148e29446038a54a18b431428650cb856e4142864c55d2056331c3cc8d1aa18f1b4c3c450c597220cbc03e4fa39f46288a861caa715722b145358a8d15623c063428f0099e72aec5218a2b151e2acc4fa86d30ffa33cc3c450c1948a09e451650bf95562b245488a6f1a3e2ad485ec375192542ee1968390a0fb1e6483e50b995761b4c55950b794c628e45518aa1150a42644f550b5831e082a859c4551a61319e31c8c6695a7067457b4acd959a29041398a56959b2b3456950a9957a2b0c8548a91156a29bc44f8b4f180d42c61ba9008991b2aac55e8ac3191a2b1a857c45500bd40be81790ab158d42b65558a8114de2ad47648a90a1571e6c55f50a99a022b22853c3c108220da2852c4110e65428e5648ac10f462962850ca4f058a288284fcaab145a29145098ab514b6347c13a909d858a242a84dca6d15762acc5478ac113ea42645214d43955e28345348a3f13e2350c545502f8f3240ba84cc0c51f69424e4c490931551425e3cd9074a1272aec3408ac0a0e741cc8495095846608ac33b50939dd62b22848c9211489417682e8a8098fb2a4455a8c7d14dd423e5118a1d144a301c50c40f781ee03e409280b8a11b16942f0508b94f61154545508994f2169453b4c8b94262af45648aab15222ad452289f71916067406282810fe6227a843ccff210142165518a851542298c841c37515fd42062e08c8b144a060c5054eeb8eaa1d6c55d4ed99db23baa724ce49157141fe55186d3154141f655c8c8b154d41ee554899313a62acc5088a4305f628aa83cc9d7132e284c5558ab5145a226c5225077955e0dd45344cff99fe2a8c2d28aa0a0eb2b0c3ce8a54a0e71d543ab8abca0e32b04564879f158941be7548a00a0db10441b0506b961e09a2834c22f05ed035e0a480d6a0cf1a04832c59f1dcd418e559851d152941861ba8455075a219c3f3505f83060a1c0dc505d8976156c5484ea7917e22b25a2cea71689416e148860b0e8941660cd86d70bc1415e2b385632055415620884170b3533be2d28ceea0a7094431a81d489372204420849aa0a310cc5c88514a09f14c464187710d462f540908129209b10cc28a8b910925412e3d587a514b62e9c5644ed99db2295c3ce8ac6a09332dc23c84571505411e0848510a08b2e143a24bb788a22eda821c03f09de03ea81ec4e12079410601a83b4a07f0e342548c40a07b18b47dd4bcd899e2f3281dc491130202d27f1c63b1fc540e62b4878c9fc71bf47f15037899213144f15035992e17d2819c4530b3540c6594877aa05f1e94561502d844a1cca815c00d11ad40a637b86f51b21409e37586ed1b21409652d87ab1585408e40687d6a0431ba43c9501f871a00ca80ec00d11dd406e3e5803ca033019c1af848a980b301407050178402095280ac42b0721404e27290119f8a123a807c38309653eb62b08faca01b0a6c0b580f4a01717fc13c8744a013115463550078836401c18c812700ce07fc15e81410a56042a803c41b0406019c7b2822104aa1a740f35005853a0c5418b824b024e019a801c6230e892efe36d8bbea00318d477e4c5d8da6169462e4fff8a3a140a69fcd3f1ef604a420c80669ffb1444286810707d2019a7fdc53b0ee93bb62cd8eed0b213fe62738bfe9fef14f443f4ff580820f2a7f9c6ff0f1d3fc616782cd00cd3fbe16a82d300cd3fb63ba877105aa2f527f5c3d70fc13fa61ba854d14c13f9e7f38a070c1a2a827f3c5ff0c3228227bccaa90c32284202bc0571ef13dde02b8f769ee7015c7b94e9380ae3a4a005c0570015365602b8d9497ab015c5ea4cb580ae32d257cc05715f1311e02b8c469dbf015c76f4b7580ae2dd2651c057194530be02b8c2e9907015c6414c5180ae3142627c057189d311602b8c449893015c624400d80ae))))) (q (q (q (ReplayFast.packedGroup 6 0x41cc7b19093066a17ec832879b157629fc5088a8f155242bc5155065956e422c8328aa4a16342c460d8a24a167389c5648d0116162aac55e859f20e61f62858cc1b1be6282a856ca6714162a245128a7913de11544778f469ec717241aa8f019fe23c04033439389c60e4a285c249063111a615890b4874b1dc41b2832f0ac2157400691290ab60aa486e8d7d0c62192c324863d0a920cd42fd8515020e0e942c385850a1611a47b190ad15913d8e67f8f63157629b453f8ab321662a3a7b1c79d149e29245258a511d92291a234c58720e61524124816b0e661b1c85f846920f5322e4778a5f098e279a477c4b9097a278a234ccff1916397c840889f114e30a45cf88ef08aa11a42368a5f1c16279a477c8ef14f1397e5318a75098e27aa645ccff1916420444f88a7169e30a44338e5f11de11545018a871b9a28d2645ca6314ea2a148588aa08a17142c19a8353091e019c7b182430e661b1c0c7907b217e082c3ce82bf149e294c5178a5113fa285c342827512150e961978515020e15842ae800d0ab635f4318864b0c9218f419a85fb074a429c2cd84f119160ac483d914d22a71e745278a491496294477a8a46874b18c432584e306a6166c03381a90e561c7c1d250dd86ca0cbc86e850c98bb317455c8ab114d629f454685a521671b4c859515194fa1154546514d8aba0c64124800ca26f409456390f9957e1e8c52b5025a1f24092859c375097242ca87eca1b0306280286ec365065e1454158877906ca0cbc2058515020e397415488c70abe3b648648249219e437c20885871fe20c62867d0dd0abe156c86488c71db209242a483350bf643f485387330d8e433c1a690bf18ba430a867c8c700ce0da4867864d031d43f686e855f2192231c76c824905520d3c1a9865700ce3fc486781c7062943762af85c906aa019c867ced921923fc478050a5831e3c02792c2cd1e03077c89b4df194820b8452b48ef94fe29c452e8f0114ed239622a8c6c8a170884285489d834e45323e4c42d08761cca285c1df045a4294033440b9cba3c94894800c86cb0aa428583650a1a454c3c890c503c6102a1b2c2a91afa142c3b88365066a1f22421d071219d1f262fd88d511b6235c3cd800f0c7a1924318855b1132233c44e8f0111dd0d961548d7d0a16436c31e864921fa0d9420888db11ae1e7447284e3108625b2384ca3d151223f44f7440b881643f41f7807b0cee1c2486e862b1d01142e1548df10a161f248aa8ffd22a20b3487151558ee2231e2af902e8f931dec339cd7d205d142e1548df10a161dc446391551db2102c7f8450b8ef6142c46c88db0f321f2446b450b8a16397403d855f2191142e28582bd03ca19cc03c878f2191016603d8058a2ab1454159867a918f1b8c46342b98de20ae28a9c50d0a22102c08380669be343146f88e5d00f6157c3b890c8a2a33ff41698778a29f09d401b80c509e9453621b843b0bf133d68798cf52245424656190911425452e557879b156933ee67d8a10a29301ec03e807921ad451e56086cb15913f5e7eb8a3ea16f42dc5525145949e1a1452951438abe16428a0c07d227f19d48948708a19f433c5404d4394d22a2c51389f10982350a888c9f91752285268bd1291e4a345a872d0e522453f2e7e59110a27b156c286512b958e2af455a8a1314de291454885a5050612fc1ba912b0e8944ee395831aa1c3438476784c314bd389e7138a80a27302cc8094f2587de3c9289bc241041544d6516828b14b5385670a8a54a2670fbc2ae850ca2632a1c66089eca25f29a44f88a3f20ee2fe2876d0ed151a29f425e89f2a1db43b453884c313c944b674388dea257239c5888fb6a04728c46368a3a9ea704a47a94187a046061a894c675045a19ea893c2790522277a79eccc71e7a40aa6d2c6fb1b49449651f8a2704f2097a891ca8f14fe28ac5ee89f4a24301fc384511f8f3628fa88ec79b14a9446e22a8ee6a233058c74f5115951e2acc6368a6c99b333643c450e193ce12fc4f150df8dda0ae267dc18314550bde2988c1e8573092439942a999f6105c88a832f0572437c17b85c9055139be5578a69141a2a2c51f908b1cde27c273ace750d9a1b2c5564e75955e1b4c55b42f799f6149c88a82b921be0cb41978e7519f6105c1b490a70c92193c31b90e121ee1c0417b907505d2003488bc55d08790bde64282d305ee063c887511599f6105c73a90fd222a17243228e730a623f7412b90daa22b33ec20b852706cd43f631e864906c539d687e8e750b920ae486f832f19f6105c154c52d00ce0adc1548517221e1574006510f8456089410550e1a21e229273ad0fd057233ec2938e7485730cbc33d909515aa0ae428b815321c139d667d8e7522273dd457d4e75a1fa437c853832f1cea2292888cac10f56296273ace75221f0bcc2b9800ca21b28e413c8a209ceb054c2ae8e75001943f667d852721f9437e0a990dea217078c85a5107951e28ac52187fd13e943ee06984ae84af0bb4179825721f543f667d8c1f186e18fc87e9106a21342540f186770cf60fbc38451078a5640ba882c14f1b21440e153831ca2032bec87fc2d3190543f667d8c1f186e18fc32385c905e60bb412b84170a5a019c87dc2b50552082a87cc7a10f3e295287bc52d00cd428e53f8455151d41d683a90a2a1eb1e645488a2d1426) (q (ReplayFast.packedGroup 6 0x461e20385bca30b019c0b48c04a3071a7c1f491818a5210728bfc02b005217928bed0f71ff945ee1f4841ca253138489443a58bf60cd467c83a4a2f30d1c34a85bc87bb108c1ee517782d62eda8bac141023b04740b6517388a213542c851718a4e3dba6efc6dd1bbd45be0c18fa0a2d3281c5d48a38a1f315243bb5037a06e27942658a5c974f2abc64e8ab6856f0adc5d38ac7209645a45614ba7856e2e9c8b4902521f145b62b08510a2d70f5433151698d5a323a8b3c5a70bbd099e25f837504ce35428b2cb1513ed0ffe3de887107fd44ae0ad80e4a16b132c25f84c513ea2a3c53f855b0a4e42d2108c19b04210ffe1d983b507fe110a219c5c707490ade81782b70d36190431f86b10d5e1af43938ed922ce3fc4083916502a60ba48958fdd0a2a10cc00683f4a25715242fd855b18ba44aa8b3c10721ee14428b2c315063205941534df19be22b1a8b1cb851a1d2c762b98b1ca19329b41ba8a8e99071bbc39942b7856e0aa42ea877115f60814641427f833a09fc6e642b7856e40ba791c5110a1a041c1f280669a232aec6888ac0980b43dc1b243c79e463bfa1b2c597078e165215bc2a90c820adc602911322aa40ac084836505d63b621b2c5d5129a0d940c64c05980a0adc8aa85612191301615b8641055230142ea894d15e623628b0d11322aa346c084851707e223627dfc05b11b5301615b9155222618fc3208ed90f323efc5598a1114da331c147810905d6058c5d9815514fe02ec2629003180a237c0688819151e457e22a87c0a2b7003480e84bf119d4556373801aa1ef14a487b512d89b22c52889c3ef0dca19d215bc63f0c8217ec15b91130ab644aa285c2e90a15444e88982b70a9241cc31f8641055217ec62e912d1562283c5358ac5157228a454686d30b4a343c4568bab117e149c245849309ca028472d89f30a2a0a3412f83d50ece198a896c5fb0a92317415491550f322acc55d8a1114da28ac54786d3051e0dd48968744a2ab12dc894c527091534ce25c8d32a227156c15b482b8fbe20ac11f42b7856e0aa42938bb30916124c2728e5aa2071b4c6984f239b9a23523e1c3eb00190ade31f86410bf60adc76c8f230eee113c28881070f86019a602c79914fe2acc5088a6d13ea0a3c01b905b015a301287ac79921b143962888edd0969432e13a819d135942d626c8eaca14f3af40334f23856e1444084863f227a025425a84ad09b2034a15bc63f0c8217ec294852d00ce3b6415b87c39db2455416d912b18ba1dfc3e18a2919eb1e6451547c38f861e646d38ab3157628445368a43151e169479147c39562283c5358ab9151a29042d283750f85231e22490ee856f14a429680670c7e190446384ad012a145c15b9154918f14a42968067049e3fc42c584d922050f0e0ef803307121de21b2c20505790bde5588aff15710aa61d282a906ca105c29388c685530aa417b879107851de600681090a2d0f0e1b291130ef2457c1b28417074a0da4319902e874b0d9488982a91afa1de41b2841719ea0da41e1864f216a0d9c8538b7f077a0bdc28b852d0212019c5688701087a00341d2907487870aa41b284170ef233d41b382f721962f8c296806716fe145c1b483c3214e146419a85fb02122b4467f90f50ca6424c8718ff1026a2c54125831521da09c48728aa7158a2ae454687572235439658c90e4a1eb44a43ca800ca19740bc8b08365082e1de467a8b7f05ee14b40338ad106d20f0c853851905520cd42fd864d1db23fc458a824f21da0c541388cff21ea29f45078aa7151a28a40c190caa1eb43d48ad516186ca105c3bc8cf516fe0bdc1b483c3214e0ef425985171dba2c5476c4ec18a5a162c7608066a1ff280c5438a89146a06748464cf585ee0aa43c88cf49cdf00848714cf5a1fe17243bc82f706ca105c19a91610c8a190c73990d3065a145c091810900ce2b44295812301721c0402285fb20e63cfc06b90751e02003421e843f0b1216340798e6f19ea1e6c8a58abd1c4e424267aca7f19ea23bc547516186ca14ac8afd0ff205d45762c68318a1ff0bdc154863d0f221de417b8365082e18fc86985170246019c87f877906ca105c31f90d305ee145c09180670c820aa48aa8ed8a2b729fc8758a8ea2b3373452051579402067451951178892445a8aac24f1fe20c6418a816b054d45362ce80dca2531bbc3c951018f4a003a86ec5a50bc9433e019802f096543361978ad0a17f078c0c78507849e3fc410542f786ca105c17b87790a0e231e315863706d1141e1548d7d06ca105c17b8779216a0aa4463836906ce193c28348c785ee0d9420b8779216a0aa42e486451ce6141e283852b0a5a15742c0906520ea019c89f8701118d42d631e864906d107f60fe867aa1673fc415e4fb39a1e0dd47d941e783ce3d92463c241063206a40fe823487270b4c59042f786ca14ac4638365082e0bdc832857f0a5a019c12187330dda0e4c2b090ce8ef3149c1b2439385ee0d94283912920c90bde1b2839322020bda1c9c4170a4e0d9c1b0863f118d0d961b2832f0ef20e4c286477996621de2857c43b0e0d41962ae856100193d8e8668a52874b3d8c0c78655069a3c021c9c365065e14540838e5d074a102c86e82a91afa15742ad800d20ea0e4c14e8245063616147dc4393a0ea0e4c7b183350bf642cc83a839320ea) (ReplayFast.packedGroup 6 0x39ec25186c7032608d40f28a45157a1b5458b4afb9db2024450982b70cae2b2446c8aab158e2ad42fd855b0aba15842288a9120562bec57f84e10a4e3a7c516816b051e30fc4fb8b0b09862dba57fca1315562ad42fd905d145a0a3c5c18c3e95f7092433f8d1f0dce1cca46ccafb15fa024457d82b7158e2ad42fd88d915fe2af462e851122e2143432b8a6f1dc23a041288a91097e28b46bd8ff116e6113c207816b0e6627dc363916320b535ee8ce8e7e98bb024456482b715f6236457f8d1f15562ad42ce8ac70bf62a045168c5d0c9a29bc2628c751616239c650d0c10e8923660488ac915f60adc5558ac7156a146429490f70a4e3fc412788d91502347c5168c5d0c9a467453789f7206e0d145b24c5d95562b1c55a85fb0cae284c2288c3f051e2e0c25b84c922c92bee62e8ed905a62bec5914c5d994a3b6246cc6a111b12bfe02d88d691b3465446b409181221dde2958f7285ef17045c989b884cb054c6fd41ed8eb616740c182751b9a05c623988ac81230adc1328aa7156216742fd8ed9158a1d5404887770ab615742b08a8d1a36083446c8a6b06ea374c55c90c305ee1a143698339115a2c4460688bf1f4219940f68171131e251c0ee88250f7211843ec48d98ac2157468d8755156219342288a0f1ba62ae434286d3049216742fd82cd1fe2464487b8a29187e227c5a788bd193a198c332819307aa076411a8719055210723bbc09104ca2b1476c82b7154e17ec46c8aff15622ae43698aa70d0a29ac3aa859d059a3fc475390f7089e29f43bb8345227a41f41ea90f4980b22f43314b73859a3fc487b8d7a91b32b14558864d22e2283c53e8dd315721a1446c443d87c610f420e48d9857e0b346028a2902d6060c61f89f3115202b41468b7281233b6415b8265156217ec62e88d90a92156c2ae8561151a346c1248ca10cae29ac8ce837513e63b3c0488ab90da63ecc0628a40812315842ae8d1b049246744f9855b151a15248228a2906320b6c52080910ff932862b0855d1a3609242ad8a8d0a4e193422884e10b3605ac8228ab9156227cc50785fb19420a9c18a504584921b9c7aa48d998ba09945628755056e2a9c55885fb22e2236455c86850da63a9e5358527154e2ac42ce850d1dc20f5454686631d4e343a7dfc3351dcd31761328ab115fe2ae436982b7154e2b1453e8ed90bf6317432b8a6b04a246741a289f320fa430c263889f114e22f45cf8b3b07aa44f428c8481015a28a262ec2b704ca2a9c57f8c5c887b1c6421e4c5d958a2ae43428c5c9b3f2e6c61f4ca185b629041408dcd033a031445a826f909209ba62ec64d141e2ae455885fb145230fc44f8b4f22b12bfe1328ed923062bfc2ae8561231a346a57fc26511b32364296887f22c1099657f82650a623074049877118023284090904c84cb2bfc3cc82b70bf63b645598aa918ba29b485a8d9f1f7e15242ad8a8f06ea374c8398abb2172343c7d98e871622237c48287450f1209945214fbf9b3e3b643cc8aff056e2aa462e8a6d216a17ec6e98abb217229b42938ab31fe23b842278a2b151e165c687816b162227d4473905a9ba7460c7f84d9f9db21e6457f82b71552317453690b50cae094455985fb233a27d46e985490ab615742b08a8f198e0dd46cf82e90629367e13887451486237c40c8d9e9ba71e6476c82b715fe2aa462e86571ba642e455d8251233a27d453690b5156617ec7708a8f1a1e2c44473905b1455374e3cc85271f7d3176559859d0a4e274c4c9894b0bf619348b8845109c228442a4855b0b362a3c0b589f50532130c3a288e111be30346e983a506d63fd257fcaff18b93fd62c2816b1fe931768228549056e1e642fd8ab3155229fc2ad859d151e45ac8398c5d0c9a284422a84bb14560a3c56b516b9db241142ae87990ac2331c12491830dce3d5466650f58cc642fe45e889ea08b411457fcaff1ee541163cc8aff208a3c8c46d50459db21e64822864d14da42d41288aff056e2aa4559859d0bf60b348ce8fbf20e62aec85c90bf0cfe1c948cb8777113e44f445e916aa17f3efc55d89f500ca29fc1a2859d1456416c4708c0d172a22fc5a6912302ee44f428383d503b219aa822c799056e2aa453f8ed915fe17ec32b8a1108a20d942c8816b02d212dc26a89f5151e0a643a288e1217e460c8229184a17f2acc2ce845520e60caa822c065217d2bfe2958aff0f323b642ae85610a5243dc2c0824f198e33367f882e9063111ce6068bab08e60caa57fc79915fe14ac15b86570a323b645598aa914da29fc2948251216a3fc41a2919d13ea28ac5b2d05b015a2d944704aff8a56193415b8799233e33fc2fd8a111db22aa453f8abb15fe12dc27789f50532411487a4aff88a22acc3268a110bf62c5402089f5053213243a288e111ce303458883a5199a2bfa8cfc52b0a5a21fc8ca88daa17f21fc85f47cd8f9a467a46cc05b11b11a662028698a34b14c42454ee18a4e44f474085271dc1468e0478089136e0dd41da51a199321cf40ba5183889e460a64ac48108f202bc64a519f80720eda8cec29b233705ac18e519987e2255a8cbcab314da29fc1a28fdea32b0fc488991550ef1464e083851686f31b741bc85dea3230ba41758d1aa31f3f747fe510b849e442a8c6cff123171b9c12482e91eaa0c628c1c69f0552460a8c4c19d1485))) (q (ReplayFast.packedGroup 6 0x972770c3ef23263b8288fd11f1485483646c8a80a41713c47c55209948a284c4fb91f3033a0a040628998a40f22b47db4d57853a355a902c64b0e9d480e548879b1515480627684511e8647fe0208398a3fb1d4c0b5829f09e234b432580451f153f6614e8fd91e8547ee52d8c5913ed47e63ce89d4a34f091c8d351f79512407466ac2ef19a934b614f84f31a5947d663b89f6a3e727dc6608a44919f003446751f1854235628f7ca310f8a28e28f6c64b23a147ae32484f30e91469e325872e8bbb09b42ee84a0a29b230c3ec504f89de05842ca480d86b6019a131cc7f0fae2bd440680a704be098c14381889dd702bc23d46938d2606145a54ddf8c06377a679ceeb19e53c5e25d8f169e1316a478442678c16099a5b2c4c516c93b263008ec88edf1dbc6424fbd8c7e3ef27ffc60122992b4e3048ad29a7f115c7ff4c4b8e1a469a622c0571a7d0cfe8278c4484571bcc19f8f2718261e342bc822a968b2d146258b28a3d3193c279874ea3cf1bcc3c6855f0ad21e3c0a9822b939a17e44e8822b0cfa42542078fb0a0d709ac06580c920d5453e300914ea0c312e48304f1780323c5a67ec5a519f944ee030917ca10f16bc84349ad851a26b25f9c60317e5328e2718ca29feb161c7fa50eba2761d4a415c08d105509fe143827e9d8314a47605007897643aa79ec00d1e7932b622a8cac8edf1dbc80347f3833a1fca58ccb191f95141e03285069e8f131c7a35003898a400a82cc5a520b1416e265905a9fff1d647ff48e5897223927b3c56b1ecd469e2eb91a6a3cb1ad475e4d3f841234fa8f1c5ff0e89412e3cf904a82f30a3c0bc51d585f247528f0c55b239d477e2af878c87bb0fec1ee50e18e82438284bc77d212d415e2b290569f5f020c7d74f5b865e3d6a02bc20900ad32be14d8caea3bb1b5c0d0908ca26344c451d51db881e1afa8ecd1d90c1e181c50651d994d218244ff4aeb86d62baa49ec4030a49143e0568277127904762cb811d0a1d475e34d85cd0b9e434c73151d5a39209f44ee51d38f3a27da8e8c2a10e951f1625c84550b3a1f128e7c4d7239b12bc6598f3e8ea713c43a948ef950e23bc5438a23141227b48e68a64925b13b42788a6313d60dd44968b089eff11542ce832b108222b45848f7f1461473622a8f47851a3d1a7ecc25103ae3f640c8831d040e359a117c25103aa06ac118822f0e6a163c18d51cb8b3a278c4f384550f8b1f147bf51c984e609dc4f04f7f88aa16743ec8b0b068a18048a690610b7a1b1c7bf51c78b3a47161a28eaea387180c0f651c18836104c39b51bf8c1e281a8deca231436288450e8db5143146b68d68aae96a32d444dc4eaf9d5e11e28ddc275051a277a8dccd9101ed46de2d291b58f8a03728d9cb130ff946c63bb879b11b229a483b8ddaa35f0d1477351ad951629ec5528db514d142a68548aaa8233252c4e98ac1155229b4547811923572b043668ac8a24302048904d999b32288280dd01b13e946a620d86c4a34f39d43648abca347149c8cfc4e3091542f61a28a6e823311541a284b9229a42f445686930d220462854ca8114de0d14854426f97f20314140826f1111465e3f587e6a29f28045199157143643f48a789e4a27719243258045053e05ac27880f90b323e2c0a7913aa32b12e426089e4a32305ac27880f91f16053c18b4119972a046465b518f868a421a08cc11908f9463654886d315113e8e7d18a2ca30f41fc555510194f21b4c540504d8402081418c4c2f897629ea58cc2ef05e241340069100922b12ec58c89148d6f14c461745358d6e14d208cc1190a4945ee55b87a5157545c655787a5156545ae13a8a28a2cb1f147db5163818a0a041365161972a31da828c0af20a1456617782f11a3544a65248a17194e2782090c12100cd444e2019186a1eb28842ce8a22a18710e421a833300f942d6040807f0e093eb687b8fad0a1941f61ea8d1d8b4a34724abc3ef12ad413617782f1198d406e53f8a8f18ee28aa6b2c3ef1ac93b8643f91129db71b1c3c94d7b94fe12ec5474bdd9386468c4d74b6f801a22622b7c6c70de22764006901d119e453444c440b82d2165a1d2c29b06350d961f8840a867f15bc3c642b785ea045600688ec812317ec27b82b70122194c32881ad07362dbc3b0904d13ae253c4cb8ab5158e2aac2ce902506ca27dc7708a2d05222a44261874511c223a46068b951756300c1d29129150202b45ee8c7712120d1c19f8d7b157a1a24292811b022a3b6c0728af5203535ee3b085fb09ee35ec33f89490b7e04340c28524a0bb3a9c6475051814e2bb2826cb6f0122413455f87a30606295a770c55b1dc1413618190249af714ac1548d7b20613b862958c2e9d9f1674757847a9cff167473f4ea7929214dc1dd87749cff2d2c57685bc8fa31f4442c4dfb9cb641426e9c291194d0d9614d803f0a5605ac27783651d1a15847c545358a6a1dc26bdc44b22f535964ab918e912f27d41488a2a8a4b015444b852498fb28fc13c8a2698bb09e41354b6f812240ba57fc2e114852bee294844b0b2123666b28a7a8eef2a2c3cd8a8e81231ddc57d809111b215742b0902b048e19345378ac70ab62a4425f8549056e2aac55a859d0bf63b641748aff0e8a09c418d816b13ee0a445164aff85d229bc55a8a9106ea253c4eb88e711be2c4440c8e8718fa) (q (ReplayFast.packedGroup 6 0x160e2c18748848f091c2b0855d0c961d242c187350e6e325c0e8892d840e06422dbc9d5198e1e748154535a1ee3c8a1f0c05907c2091c03f864b23a2010c08c8f770a6a390483491a71ac2074410390f71ffa1b0a29ac05907c2091c03f80830c96474402181191eee1d243a582710a6a041c8ba892d10fe16dc64b8b9d03a2081c87b45b78e6a10fc2c49047046a064c2db8a4916462a022dbd07319fe16dc7bf8ab5152229bc55583450c0241827bfd07319fe2c846ccc455065621045f2826d018a2782496c24700fe020c32591d10086469c36386e7192e41cc0e88177125a2a045648d879a3e4992496ccff164224b45248b238f3a29fa590ca4b0f3a2a3a496c5b708aa30a4419925722520b8449645b7946a47bc51d45358a6a144487b8057164114d6123864b234e1cdc116858916460af21f0c0590c9647440218f770a6a0f8422485b721ee09346a282071f3514d602c864b0102042429a81451b0e1c2c4418d990b2e1cb439a820321ed36662c4916c9b0f01646c386a11f59361e02c864b0e92361c1268fac9b0f042439b85890a2124b63aa892d0f3a2942496c4b7125a3dfc8e54cad951e29fc515850f13e914d6084864b23a203540aa87490b1645b208cc059023236646c38058823304642b0855d00b218f47bb91d100860f841238c210a6a14b40838cad057e1d2405b8585025d32b602c8f77023218f48e885610aba0f847cb854923a242dc7bb8caca16f2a045488a45145a23f44fb4cada16e32b48e9c79d149132b69048cad0f3a292a656ccad13c223f450b4cad995a474a904c79d145d42de52c8a4305c233ca7cbc69b22a9046602c863d02323e5c6c392249f2f112431e91d10b6e14b487b86bd049a35122dbc59722ea144208cc05902323ddc2db8f96a08f077c791807a9f2f361c6ccc63d2449361e31e884389e21d222dbc63d23a2010c1f08247184214d42968d868a6b091c31e86bd00ce469c0c58c9703a10f864ea8cc7203a04548158eff117202f472941198c7a020403f87492426411c385852d0b121af4396405980b215742b0853502321604294852b21ee3cf4120c2411999046602c855d0ac214d41cb854909ee2d541f08f3d241a497c17481191f2e1d543bb8455108644247788881181a2e545d58d991d1202b413b8335065609842db90b712c22262421c753053e05ac2788f8b0caa072c18d43e18a6a2d5402c85610a920f844219262a1a31d4c14f816b09e23e2c32280449087360c42180451a2e1e6c6a14d17853e05ac90543e18a6a0f847f880590a92360c68b8045156a2a045488e2721a246449044d178a6a2d541f08ff100b215246c180452322350c68b83f10f36236a8d8c169025d464614f91908a6b14d42959074a35f078c65a867a8a6b41d402c854924ce210c29a87710cfe49d473a9099216e46bc8d88e3914a21e8c557527589e2232c939c6550e91499e82e90749f2f2ad45488e2721a229bc5618aab18da3e5c63c51b195161e8c52551af94d21e8c5234843956a29bc5618607108536be41989b88a6b41d429a877480b313dc6479267241a046402c8daf20e646c492291aea36349a493384f7191e483408c80591b5e41cc14e874b0bf646be3bb845519fe424c8d88aa1235e29928d8ce75212646c43cd8aa4a4e30a74322824b03161d4c02181d6a4df42a42e6840f00cd49b614f816b09e203d2933d2691b06323c02c926324ce389c3cd908aa4cf41cc931926724d72ad4848d0911579499e8a58e75248a1e6c5458ab7236e29a2931d07315662b245608abb217216949314059991e016493351098f3627c202cd26900b20f8429690f7196a078c8848ad10a1242ca934cc8f20e9499e86d83f100b614a41b4897112c2430c1cb5265956a2a445378e391555498e5478a7f14da1154930c6072369016602d91330a223ff415d86a700b142a62e982070b9936be55a90a91b5e2aaa08ccab3155236bc08c525fa23e291208cc1191565484e03c807f0102484a647c52b194a323c5aa82d51fde105459285970b223974278816ca4bb0bcc3c85101830611ca7b5ca2d1ed628aa49fd10114ed05c65098a4515562c0c13a818302e11f8649f8987138e1f8292dc93712fe26fc3f046c188361b0292cc033005e12d2921c4db2485495e5158a4313ea495613b8ca68edf1dbc5aa524d95662aa42ce924c924f192c493525390922c04257525194fe2aa4536834520f5493e3428a24a49b18045a647e98fd2327291bc4ad095e025491b524b8d7a1732924c46d04bd491e32789278542249a922d1d9155e28243108a64a48712b41bf8c40a48309cc13d89f8a47f09cc135523d8316174291dc037247302b43e952379dba145a91ac4ad012a1432919c41906d148c626d922d8c9e1d2268bcd17245a1452917d0050edd48b60838cb492bb0a7c4ae485188aa214240ec6af103945061ba8fb687c31a941f4913f07c24502915c5d50552173a914cd4d163a15d480e52278ae6335a912c2a30e95459e1bb91668fa300f43e8834aa44718f473345758aea488617a87908a6b14d47f7521f9a9a2c7415b81150aea1e4290ec0c51489486e015802700523c1290cc2f305ea2dba90bc07f0aea484c03c521585e60bd44ea474f8c9e1d3a909c3f10ef1484637d920f83ca01ec1f8867c856f0bcc15b5193a0a2) (ReplayFast.packedGroup 6 0x157c6478cd31afa47842198b1d0c7a210c123443380b2157c6478d7d19a61e348f0843309e2091c15bc4351149091e17a82f305b6394c15b92151dfe331c80e8247117110ce2af8c8f1afa334c3c687490866430c21ec2f507c30bcc90a800d198e0f0e3d4800e872b10ac2cc42ad86ea25020d4cff1062d02de03285291ff9016602c855b09ae02dc7029243246d02de02c80b70ab6135c2578f3f1a821d243a69235012a18f432590f70a2e0f0c91b80e90b321c943958468816f01642ad926880b301640d480b71a5a1924900855d1d4239e205bc1a90606016427680b705d60ba479e855d088a395a08cc4ed1aae1d4c8ff40b7823210f42b081a900b213b46ab876f0aba3cf41f086bb21263dac3a4874d05520a7c1ca8519031e02dc86d82ad1e0205a47c0443d835201642768afb1fe2355c3b7811907c21aec8498f6b0e921d348c2829f072a035428c8d5d0b2211148528f3c87c306a402c84ed1aae1dbc08c811507c2157479e81e5087a19fc2a48f390bf6497c7b5920d0e9a09c414f83950a32436c1f885150cfa0ac4113831902ae11dc1b58ff5066a41ec83c91090eee12f422a8cbf1d1111de7b5925f08ee41e48848777018a12f40568455094a3acc7a7447795662aa483d8a1119f6167423b8b52887b2bcc86d43e180b206a42768d570ede04647b590db0e9a016c3df829f0a3219fc1cad20d072a41e488487552406452c3cd84bd015a11547678aa4872b2acc5548a111b3e406a0d4c05909da2ffc0d442c3828a1662159c5a50cc90ab622583e5083906a60d490750a561dd43b88fef055a2cca12cca811522296c5228a2d13ee091e162850e845f2a3c53f894b1592274c52c8a43145627d41ca87fd097a0b0c1608841172a406c49e9122835301641179075048e046402c852b0eea1dc482e91e905a61c048ed8259056606a2123c059048e08be1179074872b29641708cac848f046402c9075191e41748f4855d0ac2394c81589d916de3f3430183e0845f13b4295877505aa3fbc2258eec83db292c51789e102e3115477841199d42016208ac5612425016608c80591eee091c16d82eb05d204547ec804524a243ac7bf91531e4611240b886e520d20e542db4171872e33fc839817103da3e8c6c38a89147a33244f741158c7a4344021822f022a15742db84351dc2351435886bd21ee05a45ce4115887a04522dbc4490aba1cd4127830b21ee165a21ec8b9203a233c4ec8e531dfe3f3406284bd015a09dc01b819d0fa5091e02c8f77023210f403f91fd0b6e3f647208f23048e1b1c3738cff20e60e5c0f68170872f2fbc8308a6283db33fc0f68ec111de463c44f8b4f01ba43fa123c059023210f42db8fd9010601fc8fe8f771e4639041cb824916e617ec1238cff20e6359c33f81710e120c5413890ad1b0e1fa471d819303b208d26c3d07f0da623ba384ccff02e219fc15f8ff100ae103c1598235032614342a487e920fe1c247d147e983da33fc6c38ec111de1fa48c74171956a2a445378a2d06ea05c2384c8ef0da61c226c3caad151238e455142b3856614526b3c2490e66113c66681690b0e16340339047216d2dce1248d610e6a33342c787488b6f092431e8c21199a05a435e8d670e9110f602c8f77023210f436390851fb2011492890eb22a616dc7bf8449086a1b948398b730bf61c6439082a923023fc418c831502d209c403390ad216e07647918d871c7733fc71d81ed11823eb433250b7831e141a7d6ccff0d0a3b065428fad15412dce02c843d023242147ec804521d6454c2db8f7f086a2dcc2868ec10e9138ee67f88af216e2fbc71d81eca16f2a145318aa11472450450350ada15a2a8a0f6c1ed14312dce5b9830f0e95421631e8753008608bc8eb870b0aba10d47708c211a8a3fc441f86bc9dc3093c6edd0f70a1910f602c8f77023242147ec804522da17ec7708cff20e643ac8a980d51aba3dfc22483950cfe1c9c21e8ff1062a09c43a3807d0b221f0c28c9117237a0dac7918ddb02e13c8e5388a7714ba453c53a4ddb99fe07b46ed8a851542461c7d64ddb91de42b43698dda83db29945188a6714c607b44ff443d80ca14a485b439588923af415490f71e46165c1ca8169087a019a875d0eb0ac2345a770cfd9008a460c7f8919122a63b849098f7ea2db42147ec8f770ea6454c8b680d51aba3dfc22487350e5a093c87b86c3216f3c8c1f190b6a2db454c9098f7f089241a439651538aba15847bf4fd98c963f648e88042a10b18f43a98043045e42148a9872f1b92093c0c65153889e3fc435886bd0e5243dc0b481071ea604ba842c7350e5a093c35786bd21ee3fc40b48107016e04ba117c29d045e3d0a830d1bf1541091e0f286770d3e0da41234e3b914622bc8c7908492c316243a441a9835208d2123c96100f5046602c8f770232091c92890611c7544ee3ce8a4ea2530f847294e3b956a2a045378a5b155629145168a13058a490471d43e19f9a275400689d907c23bfa85bc395222d41a689d887ea0c3454c9284fad88aa46d2720ca8f14fe2aa45368a2b142239044fa4f9b949229445258a471c72293a7cbca8f14fe2acc5548e3914d93dfe45c8fcd16de407446781151ca6390622a8f468b6f0204909870a87c309fc46a424780b23ddc32591d107c215742b085b7008604641234b238e6a)))) (q (q (ReplayFast.packedGroup 6 0x1e442958fa49eff43c45f14f698abe49721d2c15f07490e4619883909ec31fac2504f5f8d621cc279ec6290bdd244606889109e632e545d5919308f136663688d989e4b06740dd4eb983420b741344d9983420a5a6a8c02b004e3cc44bb498d931a2afc6a88aa4931b263475c8a0e9b0f361c55f8aa50c2e29a26c3cd991b0e29aa791ca6b068a2a9a6ccc6111b313bc61bf8fce9ddb2b94770c18b00cd3b3e31584309d833bcc47040cd804e0332759cff106293ab622a8ef29cf338ec5328cad8c2e2a823e1c63b195918763e18a650c3a2aba6b8ca7114f629746b88a769c83268c74b899e9aa318645064b6b955230645594acf951e27d45158a430522321a566cacd159e28a259bd1271f3e27720a5d0b502961e5a334c29b166d199e3338668904f209c42c4ae39cb62daa3cacabb0b3e2aa235bca270c222882339c041079915ce1778f82856f19cc3ca82b7242215cc90b8d1a8ce7157c3ca891f0abe1adc3ca82b70a4e2b8c58c86729767064c60b47958042157c35b82b70f2a438a587c4e51d591f0e302860b14d10db61ba80c517f20db46a8873d08c21b3c2f28b0905be2c3a3cacbb30212149c2868e41089e11241fa87c305e61e52720cbb30a4e450c2cb84e522e938ee2ff860b14c5384e5568a8914ce45045054ddb96fa0eda6cfcd950ee9199e39c86669b3318745314d878c262a9a0dfc24b062606fc1054d7d8b8e0aa26b3c7a5198d359655c8aa70d0a2b126aec6170c3227fa65fc381079132b60d285f280630d5c0184ca58c721d2a2b9c5730df23592647d21717df003400749298b3a2bea15bcd7d056e41745f78929191e1e3437c843c991f15cc21e4c6789d60a8a5f7c2b70abe247a4d8ce810cf90ade4d885730f220adc3c64b7389d6232a4d8c5272346157c4d8400b801646925b5cf5f057914c6298877500163d8259ac4e724592cce2b98c109663190c5b549298a4e138c2af8d7d12522342591cafb06ea1cf45fc4aff853a234257dc375033a0a0406289311f6d1dde318877695bf1bdc7b44975872210c21b0cb1f1b9e063403283608fd3091c198843083db07b452447798dee19f21f0c0b70aea02dc02c83e10c62353458e87778dd23f821f0c3e1004202da383c6ff166911a61798faa87c302dc02c855f1afa304464783e0816f1fa402c84690c6202dc38386ed049230d46b085858b0e3332234c0b70ac202dc3f4846900b2156c2ae85850c7218ac31b8779008a1c9668b8f7e8b0b157421887770e0d11a63f480b700b211a439282e921ae42bc21b8c6712ad11a63f48059016e156c2c2862b0c6e18e40228d1708d239043cd89719c4e1c022c2c059016e255c45290d70bd610c43f48033066225c418c85850e9125c63f48ff10a522cc24b0caff14b11fa602c80b70fd2158431880310c62255c00686ed0bd62c8a4abc437087617ba3f4c7e920e925065618aab0c2629ba3f4d05d00b245242958ca51fde0ac41f285148ef31bdc90747778dee079433e83f100651c1e83280308bd7089c11185f081ab08a411685f0816f016405b80d50c621bac22482470e6a1cb41018dda8a6b2a445168a450ffa27da234ca2714f6422c219caa513e228347a38a6886d310cc53d4259871e3cfa06ac059016e0354647926904b2020c02c811d048e143429490f700fa0e2c19985ef085e11a41b49271034d11a63a984ed07a2355c02042598c561aec1548777229108be1a2818313fd050e54091f5152103561f786f512ae376a05bc059016e18c401887e90a6a14a406a8ff1049e08bc00682eb0286357206ac059016e18c401885350fd208bc3bc833101a908be318824312c230d206ac059016e18c42f587e9006214d42348c8f20e613dc2f784310bea1bb408481930ef22e4485481a70e961d248f682710b1608bc06a815505b60964590879d1492293c5298a2f0b3e36622f5c6e122fa16de0f186a10ced077e7d08706816f323c05b80590b6e18ac35d8639031e452493485351e4a0b3486b810903bd11a680f8f3e83bf452431c862b031e323c35d85170a220cc487b846903be443c15e45b7816e323c02c850f00661fa419683310a5243dc3bc807f114a42a435d92691e4a3fc4802818e845f2b245218a5905c208ba1e1ca690d96299a08ace13155502de02c85b70c6e18ac31c8c8f016e45f40308115017225041e186f70bd640a479f926d1efd0f0e4a086f7198e275400683c2928325d41f889708b6f323c02c80b722fa04542db80310d4e0fc400686f712e117b62f68730927b280c7548a8891df0a7c1be48a58862273459c85f0806300c401985f48fd31434288810908621efe19880328eef0e2c56f472597a61dba384c00d24b11c1e70c8a668e032a045378a2d142627dc7a38aaa8b6f484c7a08477801a11da287c5f50bde08c43834477806640d44ba44698e0e319a219c6cb14f110c62fa8c970bdd091e21a84310bdd04762f884390be9016602c855f1afa0bd43c68b3919a6323c08e84ed0e921d343218649087a111437c85910b321aec29682a902da03bc1e5411d80b2157c647878d0d8e35f417a82f323c210cc08e921f163a247c91488cf001a2dbc4ec8cc711aa1a1471c411d80b2157c64784331afa334c8f092750abe1e3436382f5048e1be421a842f212604747cd8f970a321ea48d6443380b2) (q (ReplayFast.packedGroup 6 0x1ea44ea4995879e0f045988995198e12dc6dd89d9166a3f34006889910a6008c8738efe932b0f3c25b800d006600b44ca8fef1ff509ee0c1827a99d70f0425b874c879f12dc006802d11da434480e84bd117246e4006802d006612dc1e088ed21a2407425c88cf1df2003c25e88b916f609c414f82a113aa3bfc7298fcd047a0f3c3218637113227640c1819d0b3a06d440a8c0d175633aa86dc47504c10f3e1e0800d11da434480e802d006612dc25c88cf1d420f3a77cc6491df1434625b90a8a18702cc0b380f2932b112c4ca43c1801a0f040078d1b096e1e943d588db13aa310480e84bb098623b445c8ffb0a7605ac59490b7a0aa122a857c00d215b0a0c46e43c19a3612dc00683c111da12ec85b43c19a3612dc00680331b220f0425890ac878342bc68d84b7001a00cc01683c1218631048ad50c388a20f2a1e0c4b7001a0f0445c84c3216f310480e43c193b20f0425b800d005a364429d8489198e03cc0b587a713a90f0619a84b7001a394c85b915b0c7e0f0432688991f9a0a3c0c18e4f115220f42cd816b13aa097416290bd9ee6236a85bc00d006636445d250af9a3600340198d91215e233c8ad84c5099623b45d288b8a15f12dc0068033005a3be25bdc4b7001a00cc01685fb16f6276485b8d1b0c16181485750b7896e17ec3a44b7b98be00340198b7aa15f2fbc77c88cea15b0034019802d22b6114431983d0971713845c550a9801a00cc6c884b0a14b02ec2574bfb81a621aa58bc4d517f51b460648b170da137be2d4832a8da3179c2f286d11bdd421651587a5144d41060968546a04f104420b85969f8f05ac58a80fb087e4102255c4ab02a210c2717cdc71f8e17d2612cc251c5e0344813507f8522097a1ccc39901023684834c5910b324196093816ca0c30f6436a866283fb015c09681fca0bb015c09685d503fb105c19781fd00cd414e30c874516363e8246bc36511ad411e4dd802113ad40d63ac8005013634fc75f842307bd35f66be91a2a053138c7554e279c4e00846a9cd531d4e29c26cecd9d1485347e68f8ac8a00b1e242a68b209ffb2a4c54e8685152d26164c28a829fc33b5c23e8fd794da0d145544f9f868a31c279eca3705c229326a9cea71aa53cae52c851d149130d62f58c349da33cf43758ece9c3b159c26b84ae9b7b27240724d9f90d61f1c04080d29a6f14ec6cf40d581aa069a650cfd714aa289c91f8a3e98131d6c3ae8a96912b2254435c4d110d52bc62688b35178a2dcc31c903b112a21ae768886a912b034c04081510f8e3b8a380c9f704ee16bc41b88171146284c15182a703060be4653825d04c22a0405181170e022b0c75486150306275c4cb894f1f3e36f455a8ac91b760b1c3478a6f1be616fc1a18f2a8e032ffc5378c0916ae00dc44a8ab48d232aac5fb8a810e022b1c30b84c519410a56348829492cb0f8454f470195e20e6c2898a811556228c4b28ffd14b62ad47ec863114261d4c0c18c091c3a1c02578d0290736144c5408aab10ee228c4eb8997129e2b0c4a08d371592468434785bd0b8a1cf42d185a1030a2bc423e4d3791462a045558bdb157a40a41cd8513106e21dc7498a5b1fc240142788a450e9234dc4dc8a91030632dc50985190c721dc455a867f090940a654084c713ee0e6c83884b7155620dc69b8e051fc2296a69bce051196291452d8d3714253f865fb8aab15020be47f08ac711460afc1628ac912ca2b0c5ed8abd201f17b4355c7750d562d1a7f0c617098a44d43a249659fc22a0455582f9106e40148f689651425401641b91fa9ffb2a0443b88a30bae16743008059169a2a7c0c18457142647b44fb8ff5815a131c23e4fe1858a3ddc5644fcf89820db27d6ca450b622ad27d5c4e30e913e9631b8643156a2aac0c18c729f4720dc62c8a8081b7227c4548ae9036e20f413681b901b609827cfc1831d5231cc6de8ac8863f0c7c1bd4f978ac6403a7c1c2791acf185c7b845ed8ee61dc41698b46889b16b419541fb9bc21f8a0dfca811c4e11f20afc38106a20f32078c03f0536359c1289053195e317c0af80f1040e07ec10282eb037d03c601f82510536414c657844d02be019c1d2831d029e04a4078444d80c60194226819106b61af42f683cc938b0a6c01f89c49ed315dc2564f23957e2ac457b8ab8812300840484ea788ae11545414d67834a09140ea4c8f810601fc12281d5139a0c4a4dac29113692cce3b884150b352cb6217843b0b3109ee13d819d165a2ea2593c457153d247e1508e6c8e1312bc068870886db181c1b649139226097a2bac1930be5157e52584bb1491144e54090bd15550ade7918a7c80430adc1f08021244e3da401092270abe00842ba8b270042157c289891f21c52c9e48f855f0ae6323a4bec6a112fa1cba2bac57500412c761018209063115d628992110aea359a289c55f0a561e4475385130ef500867c18b3300422c7455f40218e1a2ccc7c18b2700422b127c1cb331ed33da42ba8d1a9f0314b487b818b15c9008601090e896673e0459987a51f062c740108a549f07157c7c08f690aea3e0a7c0c7a7166539be345868d0fad235600688d4975f29e425d8a8896672ccc7b48575198e2c747374b339ed22ccc29591df164e3dcc3824b339f02157c5998baf001a003c3d58f8399a62752593c55f0a562c9c8ef4f818abe) (ReplayFast.packedGroup 6 0x346c006879f0f320f3c5f740dd801a00b462f81d503a209c414d81771ca6329c45c40b7874e003405b800f01ee407423b89d906da40ac3d1879b0d9a275446d8e9311aa16942538d5b119e181c06e88b30fd601dc181888c894f00347e688dd001a02dc007847713b218241b6902b0f36236c3d189d51d26235472980f7203a00b46e6819d04ea345c45a88b91092321a1b6c00d1ca6237425380f7203a11dc4ec836d0e921d2c3828fcd11260a7c45c89291839224e27882a28e0b129c3a582710e92003401089bd08ee276405b800f1b0647c44ea88b90f52236c2768b5086db003407b901d004226f422e847713b222642ce870511262ec41958841110222b425380f7203a11dc4ec800d016e003c1d388530e1e1d243a58271053a0a844ea88b906da307627688ce976300844de800d0eb21d7c46d88d50d571aac2f64705801a226405b800f08ee27642fe8704894f11dc4ec800d016e003c2fd8e531dfe129c467864f0c863f3444c8705833a09d40c1870511b61c4c6068bab132b30fc684825c8e27205445681b50e260a5a382c00d113211dc4ec80b7001e214c011889a894f129c77f8e5301ee407401089bd08ba11dc4ec800d005a0dd43828cc71a2e265445c84e317f223b4440851d22c11c1623b89d901ee40741ba85fb004226f422e800d016e003c1d38bb111aa1c1436485a50f1a15246984bb19d26129a5a8c4e316a1129e00680b7001e27543d488db08ee17ec07b901d004226f422e89d91dfe17b435588d50d9216943af8921094d1aae1dd86aa96f71fac24f44a7a36a224c32788ce88ef2dec81584770c72129c7e64b7b801a02dc007877d0f461e6c4ea88db1d26435a5a8c00d11da02b446780f7203a117405b800f074e181c1ba8cfd11aa2d4444c83450b3a3bec6848c7096a31a8c2f647af8f5e179a591cc030fd6038c24f81570a923f524cac7491ca603dc80e89d9132a190c3228925119e3f3477f89291171265607b89d90e9217ec729800d016e003c0168899132a356c7e681831dfe345c13a819d1172036c6398ea9163f236c74988d4932b003444c89d90e9203dc80e8021137a117472980b7005a3644467865506ea2f0414e88b911a23bfc5fc88ed11020d145ca8e888eef067449882968adf060c68144a79ca603dc80e800d00663b3c44c80b7001e317c0108f51137a235422e90e881ef135c85440b7801a00cc0168995001a0f3c07b902b016e47e207bc0f7016e275477f800d00421ddc4de8f5913b2407422e8375094e236c60e82bf1ca609cc3e288990c0216742b788b916e63f347db818316a115be1cd8bf9018a22144448b11109215bc79044a781ee129c5b787c58c7a3eaa253c021137a1d643bb89d9001a03dc7ac901d06ea117477f859d094e224c5b988b90e4b465c5fc44a78eee276400680f71eb240741ba8021137a11748b28efe81ef0e9c00688ed01ee2264253863113b201644de84570f8a1d6439247c5801a03dc44c84a70c6227643258fcd11da0d1477f885300460bec72947258a3a471a253c00d11da03dc44c8345074e0f844de845708ee27642ce872520561f1480e84a7198e1d6428e8eae8f8b23b43e28759079d1c961f089bd0eba003407b889911da11dc4ec87c516ce40721e7cf7711b503de1cd8e53001a00cc7688059137a23b407b85190a3a42f207bc00d11da00cc7688059137a115c4ec863d074e03dc46d86ad079e1c943af877111aa30dc91147259f1a3aba1e7c6ad001a16942e688d5186e024a07bc00d11da00cc7688059137a115c77f89d90c7a02dc4ea83a7058a1d6407b85a5163e23540bb922313720cd478d40f7816e2754162873f107a31643a484f1117102de1d3800d005a317c07b80b700421ddc4de89d9079e1c9480e8bc5094e23b466384570a3a1d646a088cf238e0d845b74725801a00cc0168725132b0f044674725816e0f3c7298eff0eee276462f800d005a03dc7e689290ea622e21e7cc5f001a00b407b8fcd1dfe02dc3bb89d9033a00844de83a70bf6192431e88cf113216741e7901d06ea117478280c51a2e22e21e7c0b70eee2764006863d1132167432488cf004226f41d384a71eb2331c476875908ae14748e240b798be003401680f7016e394a07bc64b176102de00683cf132a02dc07b8b2316dd03de006802d0b5e1c9205bc995119e00341e788ed016e26f422b8fcd005a36445bd88991e8e22e414f84df01ed2dee0068b238c7a0d824cac00d006600b41e04929833a09d4062899916450f3e7e68eff001a3d646df901d11723fe446784e30e922d5c31e89d9125222621e0c4ed1df10e9e67588b9132a2fbc00684b707820f3c620901d16f63bfc87389d51d0a40ac3bb8ff90e92232c4ec88cf0c7a3f34729819d06ea226460b81830b3a22b445a8c0d036e17041d3905ea1cf33ac45c800d096e0f04620802d1a2d3a161e08e8519d622e415089d5001a12dc1e7899517de2dec5ab91290f3a236c868c53b01253a164ea8ceb117226545f783c1079e2dec25b800d1d0a1e7446d853b23da024c8944ceb932a2fbc00684b70782310480e8033005a130477c88ce932b33ac4ca88cf0e1a0f3c25b800d1882407426088b921a2439c46d50e98ebe017a873c53b1d2a122c0769055206543461e783c1132a233c00684b71882407426088b91b7e))) (q (q (ReplayFast.packedGroup 6 0x304c7428e8f85ea0bcc0074e8598261e447f985798af2003a71ec9e913da38f44f74e6595322abc71e8ab69ca717dc61d4dff9fe248ba6eac4e3171f2e3c03d4aef897a3cec6ff40a588ae131c76b847902ea02ac0528aee9b23169c6ea43c785e20bbc1e34d33870234c61a783c89a3727c42618a8a9a2f159c78e44ab871a12b42b184b1095612b2684d0e1151a27cc2608a6a99fb3f1480c4ceb93ee1b2c4f74cd793e2132453d489d913a003a663c62d190f255c2184c1da06e27cc53e84c714d5103e2078fb1183931960a88f8a98bf0bac00741c5838a0c7262cc0670496467261bc6cb157d201e31a8251039d01ee03c807a80fb201c0ad407b80fa01ec0074c1d8cda17ba5f7c69f089e1cb25d8cbb1205e1b8431a85f1176240bc76c86e10c6a3e1c43f816904a21cd42248d61034a003c5f0cff105d60c625d8cbb10dc218d44be8b4701252ec65638e9320492dbe0b584ef0cd12d465408a1313ee28b458fc28d194d2bde05684c7030609d46538b93128927662788b568ddb1bb4375800e93ab153454e49d18cca0b8c0ee49bd96520c5a4cac9e71406297c5388f47150925465548615142107e60fc82548b9713bc01f85ca91db03145848cdd1e692376832859091b73cfc387c70f09612356013802904da259a469c29b17c1233e7b38cd51173003c44cc56919ad214e176876e8f0b115c2a68d328e1f159c06942d58bda2f542a082d50ee91c162a691028e071a8c368c7710b9a105c5ba45f394d227c48f48a0c88ef106424543f3868a278a1d3c48b091e106438140f78aca3dfa007c00d016e346c368800f00461eac4ea402380462dbc00685f300670034368800f016e1e9468d402381ee40ac00686d1001e1c14019802313b2317c7a888d507e611dc7e680b71a360e9c3a288e1181a3aa472946d181ee40ac01189d90dd22742317c61922dd1786130825d022e07dc4a843ff806e0ffa011c0b71a360f1c4ea80230f4240aa1e3c023205611dc7e680b71a3618341d38e53051e1d1447388df16222ba41e387391dfe2ea43c28b06878f0f1c05b8d1b08ee3f3430683a7001a178446d8e53051e1d1431788e0878f003405b8d1b08ee3f3430683a71ca60a3c3a288e71622008c1e3902a8c5f311c67388ed1132167488045e1816e346c01187992055008e23b8fcd016e346c30683a71b22003401089bd07e61d14470802308ba115c80e8bbb11d90fce23b8fcd016e42bc68d4023801a008c44c859d004226f41f9862f198d0fce5d58c0d001a008c44c80b71a3611dc7e68e53051e060c4ca436d8ebe234a108c6a31cc900b646f8ae9033a0a0c4738b110c1a178413682690276169c2f38e8310322f6413380c50192319457a8e8f0421008e23b8fcd016e346c30683a7001a0db44ea90ad0e8a00b44738b111dfe067401188db17ce311c0078af711a9008e1d38021137a02dc68d84771f9a18340068d91215a1d1446f8819005a2eec80e854b08ba1e945f787591dfe067457488e716222384429870f004609b41348ef3065604ec46a8f090fc61a6c10e8d2304ce233a016c0b71a361b4466387a517de11dc7e6860d06da27541d3874511c2394c00688ed004226f41d38b951dae0284443851d0eb2115c23b8fcd016e346c306802d1b22318c77988b911aa05ac34d86e301e619d427784d907aa0fcc204840d21f213fa368c36d168a27521b6c0b71a3600343d3836c8c5f1d64195436d86da236a23bc00d08ee236c05b8d1b01ba27541b6c7ab06d911de06e89d5016e1e9c68d436d9eee2fba06ec00d01ba11dc92c901c81bb11dc80e836d119e02dc68d86d113b2182c3178bef04a20e9c006802d18be23745b7864103aa09c43a288e11756037447684cd1881237623b901d0ab626f436889d906da233c05b8d1b074e003446e84d9099a22e4476834508ae223472948dd88ee42a480e488da0b602b47a446d18c5e2fbc006803318be18d42fa462f816e346c3cf8477203a003482b925886db02dc68d800d006600b46c884d50966415c1b685cb88a219341e84477816e346c1d3800d10a600b438780231b2203dc8158021137a3bfc22e8477001e394c13c86d10e0a1d1447088e711be2eac1958b1115d2206431789d90b4e16a42e584a702ee233c44688b9018a2d0c4da84a10432153c632488d89de2f022e5c0f720561b4400684771ca600844de845d016e346c77f8279074e003c382874511c20cac2e5859d113118be006803318be3d442fa88d50c5e167c44c4705816e346c006803318be17ec30285f513b11b4601089bd001a1d643af8b1e8b9703dc81584771ca602dc68d8eff04f20e9c006800f0c0a1d144708021137a11742e5832b0eb217ce5a288da8b9702dc68d8279074e18143a288df10322ba44738b1108ba0034429802d0e1e008c62f85a7094e233c32381d3053622e406285dc894f152c302845d18da0dd43e0854f0da111de72984770c6a276400686411132167405b8d1b0c9a233c1ba85fb04a203dc8158021137a117477f83a704f21d1447088df065620643ac8bf911b622e4168919c88ef094407b902b004226f422e8c5f1dfe02dc68d800d006600b40ea81d10536394c45c80c508ee233c1e789d90dd217ca23bc451079a1cdc2e5892c879f1f04661905a86db1e7c007430384a219346a740f7816e) (ReplayFast.packedGroup 6 0x2d4c7f7877117b20dac209803520bd246e4e589430fae37743e78b4b0076336a0c0c2870fea246c0c045f3958213cc1cd80d9144e17cc3a48e290bf636bc55242d39c060b4c1dd8beb0ee1380e3ba854515f12cfe059849490a718ac790437d90a62b0c59f8a8b147e0df452a8361154a2d241508a0d144e1e745608e0317e236be29885ed0d562a6433f816d156e34f622e859f193d34163ce8ac286fb2cfc545829f1b7e155c53d908b154a0df453484b90ea6289c31c8a0d008a09d449c80a1047522765cd8df290a7453c5608d0510a6341469e889d02d934f659f914f158234141b08aa514aa283454580211532117469e867f0ee60afc51f889d156e167c5138183185236ba69ecb3f1a0a380c1b08bf1154a283454580211532117444e8ab70b3e289c64fc183193d22763798f271a7a4074179889ca29f2cfc5458021153211743b08759147e249452a836123ce2a9455b9093144e167c16287dd185223dc419876d137214740c18a7b1eea2832746c2ed062d0d865b891f10c5613ac1b04bed89d61d3259fce171826137c6db8b3f054229a426f8b7117e22b0c52a84df0f3a2b048a78a991d1a03a45f6514f958629543ce8ac116e22a942f68c410d5619fc1c68db1156e3fbc65d8ffb14f52e665cc8c76a293193c5618f6b1f4a284a880c3e109c6220c880510989a2249c81d510187c214c435d802120ea138c8d1829d05521d42833cfeb13be28541448a2e85c3285c1708a2ca07301e43764dfba346149c6fd4f7589d6247a0e0c5f103821cd24a0cac312822aac28990669d8b2af45168ac31556017c5094d9b871a17ba597c34f00f505b60b6802120e614c61f0800b09d614c20b6cc09047a05b42348b2f1fe63832682c2a119492cbe604823d02da11a4485c2f31c1911a63c88c1108d21ce617a800e847b34ec8808aba82db0b545978c09155a108c51e890b14f237fc5298a2522122a8c11e8a0b0bda450462b873913de0b6c17a82f302da003c81c8b2d085e135c6648a88921728946048dff14a609cc485423d847a067430482731ee9242e5128ffb0ff60b542f682bf16e62a8c33f890b14152cbe6048423221237fc3af8a95143e28dc52686c91a0a1fec16a8b7315262cbc5024d05981237fc3af8a4d084628dc54a910914e6341416a8423146e287c6ff85ed2282315c4f48ec50f221e3c5f185491c1a366c541822d11fa42d615f82bc9d8b27a450f82db05ea0bcc0b6800f207210bc5968cc909ae2a0a39cc67f144a108c6048a3d1bfe294c1398aad138e261c88487390f221e3c21d86c7216a003c116807b22923fb43ba8aa3057e3fbc2fe8b2508320ccc1b585df192622b46068bab1696097c82880a11d89452602b8f652287042c15e4dff96aa3214176841b1bfd45068f492749eeb060c59781b50d8e204c3c78ae905b62c1a35ccfed17d61ae47ba4d058ebe28143648757153a287c59782d5152530266048abd0ebe2a7a13fc42314aa289c54c8a0d156e49041b6819d04fe169442088ad15863414583513593f2248451251298e9204b432a511d8102058c2b38fd4915722ac53d5117a2962aca887d11d14b12376596842f11b93df67be8145828a3f527becfd51efa05b2884ca990ebe2ada881c9e913c63ba44f54e378e9238dc3a651018ebe2a7287cc6f90df6003a865c9e9152a29cc5308a1f146e432c5024c2b98562c1a878ca7b140229e453b892114653d66268903b06ae3d62875c64516cd3fae8ea91c9142d328e1ec8fea8ff7138c651874c81c71fec07150e995f628727fac9db068a3fd2870caa121c229927b0c58b1ec1439e29f8b28a1c3288c5048f4713d9435e54a845714ed42f6549845714e942be5028457140142b639e845d14c228144f48a3715f62a52854ca3508ba28da841ca9108ba2a7a836c2db0edd41964228b1117b22104606859d033a3edc0c1905f073e393a82eca1513f628cc4ef8f4714613dce5498a61140a287c4f48af714e526564ca8a1c8847108c7b95037810201fc385502b941627fc8418a02884717b435a869d0846302a2bac36b0ae9409622b8eaea03b1e3c0a9878c964f0bc418c486d964e2a02211c6ad0c7a1b42111c23104461cba1eec42303ba209443680710aa60f727becfd500c6049c7be50198f220bc4007481d8c7e20727e6c41b040e21fc35e86c29f2b080c5a34f8d85de0c6a7bfca0b0d0a281a7b0cb4705ae3e527a4c16b09de166a1f9c3f313c9084629d877a825b08440964e73975228ba01ac03507950ee61dc906c9c5f069c08e4e0d8ad23d221b0cdcf0e960a8c7018e2f06c20e2c85d4dc98326047226dc4db1c192db634d8dc88d530c5c18e822504a904b63518b6d0ee204b4033820520ba39ca108c6a90ee22c9420b82109e9315ac007435586aa01ea79dcf610fcd3c866e78f1f86ae01ea08ec11d0bea42ec6e741478e3e166c0a385909e3b1b94373800e9743060c5d0492d89c2135471349078f3a2932449c27511250cf63d6833d0fa9224e61f8907160d0f1637186e10d3a1a6c33686e70dca003c38e871905d606ac496807b078a1d2c76c43c59db21d2444983bf8542074402183bf078a0cca78dc05717393bfe33b84350cf5238e37a88e29df31e343c78d4d02a6003a768c64f1e713a165528a63154227ac5518a3906ea301c0628f1e9827)) (q (ReplayFast.packedGroup 6 0x1a962fe8d988d47008482544fb9e5629321d7c36d156d059e2668b8e81eb1a6c35181a9158a03d48178cdf16322f8a07ac6a30d362b040d48ac51566181448d8a9d196a2a3c22e80f513ea130c7e5902f02d2290c14280c5075e1d1447088df172a20645a187c10a9229b40b3844516321e421d7c69b0d463f2c48d8a9d08ba32d47ad853d018a3f2c0b4859509c229b41e7908482cf165c28c901a81eb1a8c547891b153a2acc0d48ac50d3632d43528fcb1d761a9c07a84e509de290c53f8ac1156618140b387f30e89059e5478ab314da11744e989931296238447388df172a2c4440c84a7222a169c19b8c2909f611e207ac0bb05f2059c560860513a6264c4a585af1eba3c845b78a7f142236cc07a82710e8a290c46f80cb033a00b457483af04d136ce05d8b6f14220e6c0b3845d158218144c9894b014204ac515828f0e8a245447088df0a362e545d5881908fa05e42ca85491b66290c0648db89ebb059c56086051eba40340958e9a9ebb29b41ba89d31326252c508804501f209c43a2825714853aee54784b71af612fc7908a6c8d4f1a8c547869b15822b1430286a709ca13bc53f8a6d22be1fac474874514861fce13c90848d4f32d40b386a30d36246c54e86a70d4a3aec56287f3205d3c86059853d06ba12323f9cac10c0a1fcc7908f5b99aa3832790cb150b2a111402b8b19062d1fce138829b0e8a290c50887f311bd3aee0b38a8f08ba2b04562860514da0dd43e088850fd62194474902f1d36015c095874504e23f1c354831d048a3832752c54f01963aea0d4c69b0d4632d448d82551e4230ac32286a523a222e40d448ab945629fc5478a43199227d20d4cd5320ea445c14e8d5b02d238a40d48ea5115506a656485a905b606a2752d2030a3a3a943cd8a2713e2381c51f4ea5945a291453789f702860dd4439881917f138a654c8a9d0f362a7a615d0eb04a92dee92b8a7e908f00d44f842559c0609522d4cd53153a290c53f910713ea2a3c42380c5097a15345bd425584aa38a445c86a312363f0c3538cb50d4a1a6c33f924502d23a9488b85a9159228ac5218a11235609d40ce8b07108a33c458889030bce1e241b58fe90a923cfc54745a98b521e6c01a8a27141a27c451f8a7b153229a48dd80ad098e30ac76b45a9932e253c4eb8a2d153e284c522886d150229bc28e8275160e21045ca8bc906561db42d482bf058e1aa4052829f13ed247605684c71dad09567ad8e031e420b6c7148cb502d21a9c352869b1fe20c646e78255123a0884869867c9eb7380c16d8e290d4e32d4352869b1fe205a435483190e8e095411080831eca40ca793c51d1c0d3c86598869b0d4a32d47148ea58a7a138c74dc1691d4938a635188b90d3641d24b0c96115910b861708a149c4b293422b8a48846b079411a4e038c86373c1a8c35100f5377605984eb01e536be8989023093e31b406289e29173342c17a82f31171342e3c8878f0df6383265fd06314ed098e18e8263062d246e65f891b07c132fe351869b174b0084817491b996a041c3538fdd0a2a0fc403d489986a232fa3fac16b09de164a2f9c4d51f2d0df620d8317062a049c1018066854b18647cc427f84c211f46d9817e84c7089480b42578506239c46f802d16222ba440c87f31f6e032c39e8f09054a08743f1403589e2098c12b8a7b06fa016454c8457006a2abc3a4874d119617ec51f829f225209fa131c74904ae29ec01a8a6911322a2c25c837d155e0dd42f985fb00b22a64560851d0ade115c4e5898b1286471c5528645141a24945a48a2714aa09c41628e25015e098c42088ad147e29545068aaf033a342c7384263858a12e428e8457238e2e545d5832b1b2205d43fa85a904c522662f98565239917ce2f9829f15860df412b8059153229ec560851d006a29a45578e0515160dd42a684b91dea214455280a10c8a011449c45f394aa17cc56142579b7e295412b8a9900422b0c48d85f38f3a2b0212bc2570b8f13ac3a44257974a2b0c2f9837d006a2dcc32a85c70b9217cc1af8b73141a13dc51f84eb006a29a41be8aaf1b5e3f1444c8ab704ae1f1c6828a8b1b4b15942564d0586ea117468242578ad2095c3c8489991323d6c6d28e0d001e05847ea4daf89d61d3401a8cdb01da123a682c5a506da481a66dc5950b3615a42294ba59b7e17cc3be8d3720e917ce2f98ac112372dcc275803506fa1ae493945f389d6375c2758491144e28fc5b98a0d04ea0df4557819d006a476427585f31b7e1d3452a80e7058a097c41c883316222ba473882db0f1e1b1c2f3836b20ee2e9454545f395861e746df8a548adf2b043ac8fc100422a62209ce8108250ab622e82ac882701cc7ae86748603167413a86030add09ee0ce82750c063a6a01ac035053e13cc3a64035a3d229545068a3f082600d47148aa506fa2abc301859d05b60c043c78a270d8e09ea01ac035141a0df45578a3f033a295451382c51ce221045d589b9030638a4552441394aa341401a41818ad615a464b4035944e2b042f98a8b248e283452a828709e60df455780d91396262c3a687491c5228fc2fd8aa5033a16740c182fb0a620cd454c803504fe115c53d8d031fb622b40738c1706d62e9201ac19d0302272c4c582fb066a2b040c1859d050e0e6c32d82d314f60d1c48d810d1bfa02bc57c89491072) (ReplayFast.packedGroup 6 0x16ec80e89c12212124441c8f7f01422f645a9839f04f5249e08c9145058a1d5c21686eb0c023e7480b87611b3a33fc4c482f70306249c7bf50618552468a7cec7611f3a3ff47f4c119228a1d84010879d1a3d3e763b08d9d0eae0dd40b6842d19fe11747ce91651efd3e7622e87611b3a1d5c1ba816d085a33fc4c491ed0e4a3f2a77ccd4d1a0f38346694579878e1e422bbc5770af124b6128892c976f3f147b7492d88a23e723abc42d0ead1d8e75e8fc4823310b467f89890ec21d8c08c8d650f32347c0108ffd1a0e3fa47f38bb7049e0924706892d20363be47e58fc11ee240727e0cfc5161d3be6496901b0ec204646b28bb7046e10b46838fe71fd23dfc7ee84cb006e1d144738bd9185a06ec0c18aa1033a3672496c761023235943cc8d1f13122edc1248e0d049e10b46838fe71fba00847fe876508a245dc7e5892d0b223f1447f901c925b24b42709060976f1d8408c8d65085a341c7f38fdd0f32347c3b289890cfe2e5c77c8e0d0066058c7e085990e6e195c4968bb709c23f2c830cc6320393f063b081191aca19fc4c4842d0f32347c6838ef9172e00cc17887231f81410e22e84bf15ad3be615c86f108a2195c3974d078ec204646b287991a3e262433f82511a0e0ae45ef8585889e1612683c67f13121d8408c8d650f32347c1288b9700423ff43b1842d19fe00cc0b182f1074a0c6c7e582711a0e114480d84cb195a1d14470832b08ba2f8c80b4d078ec2262412881191aca19fc3cc8d1f172e00cc0b182f1063609c470680211ffa1d8c2168cff1a0e166439b84b70c9a1d1480d88e11ee20cac80e845d099a405a5cbc449190504665cb8ef902314086301818304ba20e44198b1115d2244e5d48781160d04664c484e31e863dfc3b08d9d085a04643428aad033a3fa47e58ff920363f7401b818312262fca77ccdbf172f1d9421689890ec2407402c8ffd172e34b4375901b0d0a2ab430083451a5a0a7c22b91ed008a24e4050847f10f22c2c8434b979f963f74216901d0ec201647fe84570ece1d8c67f8d9d096b2f5c4d4442d93121d846ce84b51aca18c421686e91a3e1d943b3879d228a34543a9901d1fba3f2c13b8b9716ce405a2dac4eb16ad10b63b084b51aca2624318867f0e5a36742168d1f02da3454228901d07c23f7480d8ffd08ae3be47e584c704ee02b476b887310fa30a441e8ca70f3a16d408c91449df31d8425a8d6513b22622216c9890ec212d46b286310cfe1cb4234842d1df13cce6a68e0d0f1912d625a8efd8f4e4512391c1630e46113c5f04e718ad640826cdcd9b00f538ee28e8850995b38ec6564da58ae215b40074d9f8e5e3514385475795421a14556438f86da220208cc989023218c41c7411995461d5c4c4876119fe1bac7e58119203a01647fe90bd0a3a3f740568c2910e63b5c23f84b71cbe0cd47a1845100823c0a08cc7611b3e347c375898909c63d0c0208f7f1fd236747e58aa1154619fc7ee8da5202e24a480d864908a20f0408c84390e5936960ce84e3178a350481d85fb10d6373405d89309b3f26242718f431efe1d846ce86eb1f962a847fc8fdd203624a454285651e7e367c81d4d078bf63bf47f34b49806e1c4a375c741131213c49028f7f0ec2359455089891b3a06748f587611aca13c45508aa30dd62eac5a48271053e42847ee825f22763bcc0508d1f00423ff485e845d150a1d24248848f082e0ef46d24b498dd61d846b28aa115462fb402c8ffd217a0db2375c7611aca1bac4568841154233fc14f82a11472293c1cb91691fba1b1c8c38d071ce11bae3b08b491ac912d64c48761164e410a254c6ed1e6641821c7c38f0ea63eac7e5901d13123f7480b8761164e0f8468f8ffd0a3a381c6ce438f93121d8433f904b096a0e3c830906309521bac3a48d648dd7262433f84b5071e418482586eb20c543ae7e29065849e2f82831c7611312408468f8e1d0f323592810c2f1204112d63b0867f1312412c79f8d650dd612d2825c5630ace4182375c9890cfe1bac0a8856320c11bae4c4867f20961bac799504b931219fc82590618dda00cc124872ea09726243b0814f2042410e3cc8d1e990f12c425680d1190d40d63768730a04713bc74f501795121a145424fe9a02e3dfc7f48fdca03b29e43428a74a037299c3428a62a02f28445158fe984ea36727eed24f14413f2e4f7868513d53f1e12780669f8338343c94b278dd233120a4c14902151f36266838f095910060b18b26867b2c5415c8e0c80a7014c2038401067a37cc3e646dd8dba2e027dbc6351f0d3e66272848c9b5f05ac4694d1589c62d5a208c4111b5d32ce68a88a8981711f44e480e08f630e1c3d84bbb8aca2eec6598ee292270cd481d46b582fa1cec77243df815e244a037c4570eb2140427f9035020201bc1ef40dd84a2114432683030e6e1a7435686b51802302c20581690876099418c823301b93e5e61086ad165237d43bd818b168d3d762b380d1162d3d6e14d90429e570d147444ebb814e098239dc73b0e7a11ca716ce0d0f210cf671685bf0b7a05f419e4dbd9f8a122a6d9c4e5171d36be229842b0ac612b2389cdbd08f5129e25f84a68bfb17f438940db8502036a6ccc4971b5d2236264888c8e0b169438248d78042235a65ac61b20c9052e0a6814a8fe7169483046938bfa1a4a353c53b1edd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2432a81c7053a1bec67f816d045a089c3c5854904e217ec363857d0a32027c84986bb213603bc7e2820b057e1db447b88a3106e22bc2de908f066a375c12f40efa35a1ea47cd409f804215045a3810b072501c63be8937013e389c36980ef1c1a1bfc0388ed10df605b43788a15144644d4513409f80e21b4c0778e0d0de224dc04288ab144e08fc5154071810a1d3413887490bf63b4436980ef1c1a1bec37f8cff126e1b1c2be802100e2060c04f8d531a0622b421e90fe813f01c404287490bf61b4c0778e0d0df61bfc67f816d0de215f41a68c9e80e32ce4460857d010a1d242fd8ed1031e1b4c0778e0d0df61bfc67f816d0de2083449b86c7004227f45018917133e257c5028a0b141a11743d48c3316821a0450883d907b60f5c45589fb0fb21f9c711845d02fa06140ee90fd104a1f6c3dc8071015e03fc064809e967315f404287490bf63b4436980ef1c1a1bec37f8cff02da1bc449b80211672060c5018ef714092ce645185bf069b19fc2f69092831f37fc49b86d301de383437f80850e9a1d242fd89251aae1bec0b6822d044e1bc43c5856b0d8e00843be90930d76010467f807b031e0d34031816919990d3608580b51e020af4225834d057e0c3c2cd83cb092214641b58e270fb230a458888f10eda2daa21ed0a908ba2ea454a40ef99a61e44369843d010a1d242fd8ed11b763d343a689370afa1df445c82f50bda22ac0b68ccb19fe0a8c59c867f1c4e111459680ef1f7e0f2a21ec0850e9217ec7688dbb1e9a1d343c886d30d8e15f445c843d05ea33fc2228b2d087241a4077803507960cd483d9081113e1ea45a789fd1ce62942599c233220924de2b291ce926311747c9490b942a28644ee90e913f11b4e3c7890b0f1915f6369878f0d8e1b4c685857d010a1d243a689250bf609c414e89eb1472281c5f18469150a2a8467f80c5033a24c45d446d385da15f62be86d31e661bbc90c48ab8a763fec3fd80850e9a34dc24acfef092a03b4599457d8afa2a945108a4f147209cc0108a93115624dc4df8085073222e45508aa312420db45038841110222b48a08ed113d63f4c5318fcf150922ae45c816c8afb008454990bd08ba2eec54240858afa1df426b84e31c4e13b4278839905e60bd4706800f0f1a1b1c37788ab010a2a945458aaf14d235c46978ffe810b22e41cc88ab19fe02142be82f505e6003c706878d0dde1b1c217816d05da0b6c3be84d709c6389c27684f1096e008469d8e851b0217b433f8c571e22165c28c91bd18e229dc9308a5c98e331c44f18cc9146131c61a286131c7231c46cec0ad13d9360653f8ab314da424c7eb8df8915702142be82f31c1a1e3417a800f085e0b6c26b84e309e20b544554d3b89ae13b42718a5f150629c45448a87151e181c2f682d50cfe32ec61d40858afa0bd4179800f1c1a1e3437788b905da0e643be84d709c6389c27684f11a7622b445987eb1ae202143d48a4a810b35c46c08ef3010936063d48a509ae344bc5454d3b8afa0bd4179800f1c1a1e34377842f11720e6416d84ed09e2138c26b8d3b151629ec4f88a3f1992423a69dc4ed0732135c2be82ed05ea0bcc0078e0d0f1a1bbc45c87a91ec516ee53b8a7914ba181c6b8457d89ae138c27684f1096e342c2dd83990da61e442be88fd8efa389c3c885491b3222145888881172a1fac84c802113ce423c8798e3d1fda1dd47448e85057e0d1447e8a3093cf1df47138d9911022e543f59099004234ec4f38e651c7a31dc28e8985152e3ed45304d3b8ec200845118a7713da32fc63b887310323662698d1bb13ba0a0450a49759c5e020c03f89751d9e0cb46e7408594ce27bc0428a3c814b147405249e7944a16947194989868a1a148248b9b183520b64f480ad14e51c1e0e4851d1b6916ee26b85bb15161b4e6a68e2c8b771df426b84e31c4e342c2768a5f14e216ec2348a8700422a0c28e83c109e2279c25b8607143a2a2454386c900422a0c0568ed710e62d3c3d48a4b1b0643fa2ddcd0b09ae2a242348a870b4a13c44f384e314e205b43be8e27151e1e442be8775143a0afc25a8a3488d33fcc71643c1896e16ec729439988d21c1c706423f943a1c343b08dbb1ed6288c01087491172287c69d864f144a11744fc8921142907ae1cc816d039228e451e89891a2a138c51d8f43008227ec3018ef9148a1b4c0f58a3108a20f04781836b066a324a0f5c9df09c63d0c4fd80371a2a28ec30182f90e1a1b4c3a68a15207609c40c1916f066a227c4548bf3117a06dc0cd82b3037a07ac10a823f104220b25f6cc0d22dd26261cc88d191a21d5c15147398e721e423abc64b1f5510b63ce8a44873328e4275816d03922fb414f82a1145e27ec50a8d81058a23dc3ce876d0b6a427c3a485191e6635340a386ef006507263b08d311aca1d5c80d81c91f9647ac4c441c981b21d5c80d89890ec234c46b28649023210b433f845109da2d9c39b875103920e62698c1191df92f362bb8bcd1222003a4e0c37f1a61249e21c870a8eaf04648a287610b761e9c6b2421b8bca086c2ef45bb823226243b08f9d202e3fa47fe85bb124e115c3ab49278ec236747ee8119228a0b147e5816d085a33fc4c484b50eaf40742688e368dd7131c75745bb9fba1d5c21686eb0c023e7480b84df0ec2367408c914519fe26244938335068a) (q (ReplayFast.packedGroup 6 0x2f6c2638c548783167c6ad8b231425072e233843d07c221b454f82bf07862af4561816d126e2ad40e5864f2121072e5618abd126e2ad4555868308ce19545378513053a1c1c63c85f70782229c2638b9f13ee11fc0b5919d0142072c07d49379556119c31c863714de01142898bdb114e2e7c5c643c388ce259208acbbb022a0da63b08738822b0f0c1b48071157a24dc08a86c702da3eac7138c271ab63a847624c279c4e25046e38d831b9e38bc04190ba97770da403883c3022a24dc5648f4b1f562ee48418abd02da0b544a04bb9804214c45644b238c2a2c8a4f6ce6b11022e5465b49e79522458c52249658a3a2592365c0ad1f3d0f0e49b811513d90da608a83c31f560da21e1c9e70d962ee45458433158214c45dd854d0efa11744238a3f018a127c44488491cea04547a583c30e96309c1388a0d006e2bbc0568e34984f2f4c6504bb9822a39d44f6c6c71b35279e08a8c2688671b2c3be811508660da471a877d0ec2279c1f08e2893cf28fc3be88470a3a381c5b3920291fb21cc40c8f348d971b2c4f68bb90a622eec365877d022a1d2c14f8e3519d610cc1b488fd16ce2a2247eca3d0ff7381c36cc51916a910ce7d58115822a10cc0fd88fc892b3ad479a41fb89c61d3429d8d371ff612543fd411591fa14c44f38bbb1cea18dc22b845d06d204540a28a88822b279c47e85311776115c1b4845d0e7a39d431b83c30efa18ac08a86390bf61b2c36d86d91316250c4e58847141a2a2c01b84d11c6a060c1468d03102a21040dc8a3f160a06540fd4bbb95321b2c54b443393ce1df471a89e71cea18e4315863706d210cc3658a0b0efa04545338f4713de24944f38e750c7218ac31b836908662ee63d18e10886700d421949e780e2279a532ccdd1611279e5618a650c56045431c8a1311fa17ec4f3853110da2af42cf8ac30d0205b459149e791fa2af45618a650c5604542cf86810c6e18e450985310bf605b40a29083193e38d247ec9370c5623f44f38ab713db27b455d4b1384ea34d24f6c79b13d9279e04f86c713ce33148a349e78d8e027c66289370c5618e44f385fb022a2c4c365884714d2283454c8bb9113e2c2c574881910f2310428e8a7b028a2eec51f8a8b0f0e11746c74c4194d2211c3c08bbb06d2115c1a284c708f12eee4238145147e2a2c3fe8a26977345bc5134b13926e18ac04f909313ce18e402285fb14262a7c53781150b3e05b458988a7173e2ce4540886d0a2614745c6c47908fe131c05089f7053e24e259cc14521062c8e64f8a2c96272b0c7548e3494cb312c55a493794ca39d449b80711895299673a8a6493cf18dc73a89e714cb01c456149e78c6e39d44f389ed80e22af24f3c6371cea1b2449bc071156923f629886bb20c20f82471d1ab1565237631585cc91b71b8433b48cf8b5e1d046cb85ff17622ad245cc75b0d9630ca455c60d06da3482412c62305321d123dccf0b1c591ce621e90e28dff134481d457d9e3e40ea21ec761013d104681f84ae87ef12bc81f84ac872b1e9c51543938326238a1a6ce0d0e710c263d58a2685872c4c583423f942e071e3d18a26831f2b2452d87a91585051607680ef028a0cb403d414589ae03b481d40ef89ae236a076c4d7010a03bc3a6927501da135c2f6853124661aac620838d095a36c4199856307ed03b626b8b8d0a7603b42cd84111ef503be702809e81d312ac03d409f80e241d2042ce0500e20b5483a4071810a01c448787490e9a190c077809f177203a407f409f828a027c03880ef010a1d3414f87490c8a190c2d78021031e378c5238a4d13fa3414517418f80e20b54042890f01de00d45b8818f0f522aca0c7c071028a027c0778085117205b448780350e92191432185fb0042063c4ff8a0506ea1174677418f828a0214038890f05aa027c07780350e92190c01087a914da290c6828a9c828b01c407780851172243c01a874d053e294c16a87a91575027e03880ef010a1d3414f8a4b121e00d43d4809e81ff159425683951fa903be07780850e9a00847b381c71c1a0bcc662822d01fe05a4187914281ff03bc0e38e0d198a089c36382f3010a01c45b88565121e1d2432286430a92350c5a288cf213615a47b3816d0bf6008418c82bf01fe063c0a2808501de071c0388b45119e2dc42b287490c86243c2a4909b0042146411f90990a3a2a0c530919513cd08fe6ea807081ff0214077807116e2243c3a486450aca190c2a48d43168a233c84d856902da1d34138802101fe14646ea8cbe838f233c04280710e9a2dc4487878d0f22332c1848b2c831f299c50589ef23ee28f44948a24828b1694341876d11ee22bc3ee90ad21fd03fe5438a65155a27b45048a3b215a1a0c01b84c1018a2c8c47d876c81df02147078070813f0b54547407180e21b4c042809f0dd21bfc37e84691c1a003c0408144813f1b4c0428749013e1e4411980ef0dde1c7c161800e81df02143a6874900e21b4c93a8655053a3df404088dc813f02143a6874900e224dc36985490ad638343c586fb0de249d432a829d013e03bc042874900e249d467f816d0bf624dc2be80ff2132063c1a68ee6831f0d141f98a5f097a23f207fc0850e9201c493a8cff02da17ec2be87fb21263b3477340ef8042354c247848b1f52415466d409f80e21b4c70686f124ea24dc2b580850e9a) (ReplayFast.packedGroup 6 0x3a7a591c4e509b24542580c16b23362b762248d450e6a352478d49e79b4e09e45178daf224d00ce66a80328ae715942b989e68f731ee466286fd22b11bce3798cc4806733147b386f90065279e66f89ad9ece003a4aec95d131d25c65ef86ef173a058c01949378de23834377800f0b9e24dc2ea4965931e251c56e495d8f4e25aa4a0c72f0be217ac0d349399ce212a249bc163204e0084390871f0802165c2cc8483208124763208f86906b0a7441a491b89da135c2788a4714963cac4f043438f360c9603889d686470c8c19241f18b8a16fc1a1825d0882044c0f88c7e90d709240b5919b0636015c816480b901609b237acccd001d1a8e01086a30dea14ac76c46f58042063c32290f71f02062c37a81ca8d471a8c57e862910d51a8e0108ac300421a8c5638bd3031d21ae0108ac921ee093c358872f0e6e1c8c254470f88ce0f82380c76b04b91bd648d922a884b0dec210842509fd0c863dd87d7100a1ed419081388227044c08b80e48bb70814094806683db292c38081ec8afb1e6c54e439f908e29ec54c8a3f1e4e2a2a19fca1115822aec4908a428603112c1ad83d285ef3c7c2e6425589a21c3c7714229860222b20c7ca13145a04b4561818f1f5618f455581831a2a2ad4271886b14de1d34138822913ee40ec01b833517e606745224229831e04b45618d15156a3eac31e8aab0b3a284c0c1886b14de183c2718423159236fc52d8a45058a0c0417b8815115a09ec1cf8b02831f04b4561818f16ae28b402c886d025a2b0c2118fc3156a063c4358a13121e2aac28981830b3a07e66308e4e831f21ac5378a1309ae13c44fb818f067e2ad20c7ca1310d629bc27889f7006e135c7138a91096e2a040968ac30c6228b44b880ad051a373c19a921d181504b6435818f155607e42718b71156a08a4548870d039604b45099075148a0954537433f948a2a4419f873d15f509566df89f7125228b2114c18f155607e4271870d10d603b42be41f9831e2aac11484d716e21d34138870d0396095455a886b14de2a040fc89f7098e284c01b8621148a067451680ad135a1f4c0bb80bb00f6368c2ea42299c4e21ac53781f913ee1c340e5818f1556284c19f8ab50c5604747178dcf0452434c3bc433f952229141ba819d17f2222442489e683f31c340e5818f155604b42788db70e1a41d2096c33f0259063e38681cb031e06fe3558ac8831f21ac5378a130c421c34347818f037e05145098a2d030629bc5408b51172638620dfca130e1a10f451681830d1e21ac5378621008a36fc14f8a811272291470c80a10bb5063e386843d0d1e16bc4358a6f14261884022818f1b7e0a7c2899071127202840df889d1459063e548886b14de27dc2608a13006e16bc516897103060a34271818f148a03146eb8e44831f0cd438681cb10d629bc50986210d1e1d842d7814515221bdc48e818f156a12141ba889f169e2c0a0c7c1cb03f221ac20986f5056a0abc007818f02c60c6248ec86b039616bc0a28a910dee3a0419a8a6f13621b1c6fc8ab50dea19ec00784190d8a080c0c788af82c62f8237bc3350b5e29bc0f289b10d8e1bdc6fc8ab490d728b479c864903963a847a58ab510d61aac5098a5b050e2b0c5558ac90d1e4272435cf390c92072c7498f4b15923a8483c484388461aac0e5474f80e20b4c7e147018a9a2932005c00b00b11a463ce8a1687870f847e143c187c22a720e5cac3157a072c47b88a3145a0f045378ed10e9d0f0651681cb11ee228c55e8ac30786284c7548aab0d2218ac1e04691957a072c47b8ac30786284c4578ab515a629121e1c701078628b40e588f703f61a42380c64507830f0c29883c11f562a021e1ca2d039623dc457883710ee2af45618ac907862a443808a8110861a446038ab50c5621ac6c18a5b058a47448fd486b8c562a4451690751b9e1d4c19a8e8913ed210e51681cb11ee228c55e8ac314de41d46ad874f94263a847548aaa8e0328b45648ac3039623dc45184e30e0229bc83a8d5b14263e943a4470189c60f0c5488a2d039623dc4578abd1586301c55a90751b7e1d345b88bd3148a1c0455543c38786072c47b88a3028a2b248a48b6687872af45648a2d039623dc45183c314de210c3a78aab12ba41d23a7c4d715863aa43a78a1290872b0c5648a2d114627dc7508aab1d52284c6ad8a5b058a3e8a1e1c3e1153e2a0451688770d22021448e89f683970f0c42186bb15922af4555859f15861a040e58a8109c605b43d48a5b0e9217ec830874d053a284c59c8f4b20f1210e0e581fb15010f0e0e58a8109c62af4561816d145a2914750874916e235f43228ab514264244569819d04ea420c45a808520762124580886a8187030c05f8adc8397119c0e58bb9159221b41e082d508ce2af40b683c312811b2e26386ca878705b431b864f24d50f0679c8b6705aa2a4455e8aab1586119c4368a9f022a05b4537851320e22f6c44f88a7117a20645cf8c332092210c27c91f28397119c55e8ac302da1a0c21e83c30eda0f8443681cb078218ac3228ab502da4242383cba914890f06233886d0ea62d9c4fb8a91148a12f406283c110e62d3c40c84a106d63a845b38a91157a2b0c5378c07156a2f4c7e443c18ea6119c0a18a2c8397119c21e83e110da0f0c55e8ac30d0605b455581cb0ea627dc1e08a6f0a26))) (q (ReplayFast.packedGroup 6 0x35612880d48c2b00fc14d816b16de3e2c0a8814f1f82092c1d246098116267c3d087990f3e26ac4e989cb01bb24b406e86b31651035614d8c9a81130354044808f068a185c6ed874485cf185c3a242218c82308206ac9a304f2269a045c0d50116273c1108f771085088606a808b139e1e7c4e540d58442272c310806900d6012403680470096035449d808b139e18344d1828f0c121d1404589cf13460a3c3d389ab13ae01a4035804900da011c02580d5127618344a9890d134e06743688813169e2ba4136826905da0b9c5f1884f136e3c2424c85e48c13268c4738bd900d201ac024806d008e012c06a893b0116273c30686d28443022c4e782210f4a274a110c9d700d201ac024806d008e012c06a893b0116273c30681ad13460a3c3d58b7d1356256472089c717b2311c2b988e7136626dc25d8744811701a4035804900da011c02580d51276022c4e984231396182403889d70d9a088474989a70fc2268c0ce86d116564232110c08b13a6108c110408b81160d0c4e540e3815a131c5fe408b864a26ac034806b009201b4023804b01aa24ec04589a301c618544d7860f0e4a3b1c5ee83351c0a1bfc4cd89b300b202b44dd8bfd13923b5a392c06900d6012403680470096035449d83251356268c0718615135e183c43481b70da7269c368c06900d6012403680470096035449d808d011209d4792461580d201ac024806d008e012c06a893b0112022c6968d41133646ec4db89a7018a067440540e3896e2ffc034806b009201b4023804b01aa24ec25b89a7033a268c13a808d011226bc30781bb10262d3c574826d0176038c4db84b10e920dac31e8c1724b5038e4d3806900d6012403680470096035449d89290972266c6df89b281ab268c07189cf01aa108c36989d281ab038c4e780d5044326ac37989ca81c7268c06a89ab11b61e9c4e940d593460124036804b00d6011c03480d50fc2038c4e782211396185492d8a5b0c433ddc4e946158442272c07189cf0c2a1ab440b89d28c2b08844e5862901c6273c0d68df5031a019440b8b7513a508864d180e3139e1c94024806d009601ac023806901aa1f8430f8b7d12b1038e4d18725009201b4025806b008e01a406a87e10442266c30a8621139604544ac862b01c62d9c4db40e3811a0224045808f16e21b4425b8717134e233406280e28c2b1854310c4230e72274a30ac1ad1396188430a89af1c0626fa110c0d5053e23bc4d78dc11396045431089a30e4a0124036804b00d6011c03480d50fc206b4046808912b224d4315822109be37240dd48178f4a1e644e58b2713ad1b4633f86810d0626fc4e9862b0da10886315808d011e206c40b8867119a1c5c33f8b710b9a12dc1104bb98a761ab48184bb3a09a06325bec7a50f561efe3df89d294b70a3c0c186190c5e305471048db91b63ddc4e548db851e0124036804b00d6011c03480d50fc2187c46d895980da01ac034804b008e012492d8e97182a3aa246dc7ab0f7f2d144d5473993461b4e19289ab0da60d0c4e586310112022c3a98f4d1a2a266c4d789b3015a131c07287f9172a3b5c1f089ba864b1e7419246f38f460c92115c6190e89088619a8ec681ab08844e980d513961e6c379873881ab1efc11581ad01aa3b523dfc22b1bda1efc59e44098d36236a110c22113963a4c4d587ab0f460c944e74221845606b4110425383263b52110c6e10d3a19dc33a872f0e5a25f4110840904a62ca46c6422b84561c964d186d384ea269a115c1ad0456273c31889cb0092012c034806b00da011c392925b0bf6390440b88cd0da6274c74989ab0e9f01c43d1818e8da70234047868f0e2e1b1c3cd86d313ad08ae39285fb035a08ac4738bd91c8108ae2fd87450e9e272c31989af097e13144db89b3045643444eb88438f32274a3a7c7ab0f3e26ac379c6f313ad1c96392862d135e18a431589cf0bf6268c147874f135e272c4e784b7097e26dc25685650f3e275a3a7c9cf011a0224047874511ce2f6443281bb1c420edc0c98177066a3d4472a902e8e4b18b44d7862b0bf6268c1b589cf051e1c9425f901f136d1c96044808f076a1bde5be8744884f2b2485c8b6a832f3a0c0cb8c17084e0dea1b2c1630b1a3c7439941d387e20d9456890f68397063c8608ac6837f092c033418f831e3b440df818f1ab206fc0c78a450c8a47444fb86f70e92135c54880c503962b245408a6f04e20a745168a5b058a32220e5c18f0c8a108c38181ca837f1bdc540818f0a2606fc31c81d304e20a843a4829d145a27dc26b8a5b15223bec16288431591074e0c78ca5037f2aac37b8a6f156a0164300859d10da06fc54884d717722b0c0e5874d0dee2a04537818f054228b44fb86cb0d561a3c56441bf8dee01644368a9f15562ad42ce8a6f0c02144c540818f09720dd40df842323da192c56483c313ee010c516851d0e4a3a244ac887302ee2d3c5d981d2837f2ad453786f71502016454f8aab1586072c0df851d0d1e36d237bc6f71776072c3a784e314de063c3a687490c8a18e45558145156a1674548908306ea1c925ddc4e31773220c0c74725831e0a844fb872514891bde37b8aab11af149c6ea46f7a346149c0c785af22023a048998e5d227a02dc54886f70cfe235a3d8c4d50f612e7635e86b122712e3619a848c96a324b402b8b3989c2) (q (ReplayFast.packedGroup 6 0x385c4b7897f0c360e3c4ad828d1d3a204c5748652871f02444c18e1712de070c4bf8029004a009c26f896712c6247c4af82750c36060c27a41c392ce02444c1862b0e920e3c1388029004a009c25b84d109be25cc0e1895a89b702b44b1438f8122260c26b8934837309dc4b34091812225dc32281b90bf62f144b98029004a009c3a5874904e212dc26f895b12ce070e91c8962837302444bb86450bae00a401581b90b4a16744c3897f18561b4c2f386c709b6265c366898b0c7a2db4397874b03860e3a26dc78f0f1a42542bb438f89b62f142e685cf21a6253433c41b9a2fe22d40db86d312c606e48bf86d312fe22d442488b310ce19140488977071e33a44b7809112ee1914012802b178e1d344b984b71c611b4e4b188b5109219144b388d504e209d46ac895e8c8b263c3698645069a265a369c645132e02444bb898b0f5625ac353c2ed17c51916322879f131519664248653804e00a413646458f323ddc4c943b584f2258a1d8c28312cd0a6619288de812725e44b34091876a25ec22e80270056024c14c84a511122124048874b071f09c446a409381260ed44bd845d004e00ac4c786050c1617fc4c5896f12fe0ec4358838f1d22129425d8549176e25ca1c7c093131e17fc4bf860513160ed44bd83b10d36261c22e838e876319144c980930bfe25fc306895f0c1625bc302898b0762265c1da897b0122194c61189728ca7125c25d8d510a3a22045ca89630f4e31dc4b5895b1f0e094417680d50dde0e9464b4645812617fc4bf860b12de18147de898a8763024c1d8898f0c0a182c2ff898b12de25fc3cc8fbd13250ec60158029076a25ec22e80270a9a129444488490122259c497826c81270ed44bd845d0122175c0148025004e00ac049898f0532129444288651622305c2f285e712fe169436389870352173419a8071132e1b344c5872d087e11441d8896e85331534038818e81270ed44bd845d0122125c04989730976354490d88810b4a16745ca898712fe0a643818992853312ec3d2851d1316194c65b4093876a25ec22e8029004e00ac14c89970a9a1e643cf84a51326262c442853b01262c442f4898685330a644c986451eee262a322c29913263fec3d582d112d50a663a083b512f611743d2895d131619644b786d30c8a257c4ad84c30532182232cc7a513160ed44bd845d01220094013802b097e1f0490d88850b4a1674432898712fe0ecc329c3351ccd19160b584e522ee114459c8e0d067a3f141778b1c876b0ed44c78021132e19144c9879f0f42262c57e896a8c8b0ed44c780210f32265a1dac0910bae0ed2005c05909c6002a1dacfab00b104b64b38029005635b44b1409181220ed44b140918122263c321896f0c7a262c32285fb0052009c0158071025a1b342f388b30fd6181c4b98d7d0ca50ed6048898f0bf6175c0148027005625fc60b88b3116a1fac0db83b5131606e4327896f0c0e25cc03884e3132e1e6c4c9800b0ca725ec22e854d0949181e24b84b91aa106e64bf802503710ed64bf80250c9606e64af827b12cd02462fd84970bae00a4013802b0e8202444bd845d076a12dc25f84bb098625bc4b9895b037225fc60b88b30fd612942a4860708a21a9c58a895d1325181e3a085d71316194c3d5861512d506e61da84bb12e612fc4b789630c7e191c0dc8606876b258c2eb8741012225ec22e85fb00520094013802b1d223c1430488850b3a0a3c4328b1112fe257c2f386410c8e262c4b787110769181e4c585d70e8202444bd845d0bf600a401280270056181c323896f0f8212fc442886516220ed438885e68c0f262c2eb8741012225ec22e85fb12be1964147835d0c1212dc261895b1e42181c2ea46098e8a330c748460797aa0d0e3d28992837317ec0bb896312be00a4012828f0372204c192cae911a9060624e8ba11101023686a8a5f098a29c2045c1e300f6040c1f38066811338fc06488fc80db2a642118a9a80d71e6c1cf406993aa2a3a025c04b0f3a27845258a49149a13ec703404b946a277c5198a37015a12f42a68e3a809314846d64013808e004c73e803c808f02244e7808b133e0c944e9842313961bcc4d5829d008e358c4db404780d201ac024806d008e012c0c0893b0112273c19289d30846272c37989ab011a275c74987e10b4a022c4cf8d5b135e181c3668531137611742a6878518b626cc5b9899a864b02244e7808b064a267a0c0c089139e022c4cf818113a60c961928343135635a44e54181830202244e7808b133e108c5e989cb0f4626aa0c0c9d7011b022403889ce8113022430489cb0f3e1eac4eb89ab05da1e440c0878e81131ce44d987bf13ae02344d78089137e2df41a689ca8f7f02344d78739136602244df87a10f321efa39cc60913961e943d589d313561c961688ffa8c133ddc3044717889e4002368c4491a921642304c9d30f321b42044c4c5011103de7f8808f8a723b0a046c08b133e02344e1860913ae3f8c04788571395023e3d589ab1e1626b2046c08d00da01ac034804b008e023c024860913ae411c39289cb0f562df430289ab24b6167466286c70e7203dc66a89b70fc211743af86810e2e1f7446647399a0e275a392c6090da11b4e32684511a8e3834181892d04a21bbc00781630802015c2cb46d193ae0d367998d4d0dde0d32310cfc51c85) (ReplayFast.packedGroup 6 0x63c3e9879d15391f4e52687410f4601b22abc0710e82360c7018a9b1b0624ec54a855716e209c414f84b70fa524ee54d8925143e298454d8d83140a27a449d8a83125228da49dca9b05aa2d9c31e8e2887130e2489f47d3943e28dc4f4862b140a3d2c7d58b6714c220b44c2811d006e064c3e94935943e24be13c8a3690230ccc03d47b98f7220443ba877305da106c5a38541029707fc01090b30296042a408c7750ee62be41768f650cde1e3a0d1c6591022068a088c281160d01f6088807c921b0dd438248fd90b20d22477c05510b1105e0a98f0c877b105c1de825481a706a433a913f2242034c21c84b091b70b0c56948d594be183c543420180c23d7c1008ae4919b01940318cfc916718fc723489b816604ba435c4cd151d21a608a886881d72ae451282791479039e07580e7092121a661b8ab890cf1a3434585d28f0b369c507916b14810a0e46f8ae9050600b43c2821d0cb1215e369865890a31bdc402484f853e05ac8ce82929037297c5308f2713c509be0d6881b248a09ba421cae9160d20ae35485d283eb28044f28a71102e29720c3c345169a16f40fa8186903b1e8c527481b8f5e284240bc375033a0314140899917f11ebe5478a6d13ea24a4515426f831e38a488b81f1033a063c901879b0a9a11744238a6920ee130413787810f5d202e66c829683e328343cd8a10808f011c4b24025808e00940f84321804a011c1904053804a011c02940c3804a011c06147e3808e00946514257804a011c12b427f804a011c13f43dd804a011c1ee4295808e0a520bfc047004a05fa052c025008e0292016c025008e00b2253c047004a129a3efc025008e3c522f0c0470bc10ffe012804707fd061e02381868853009402384288fb7011c0128f308faf011c73747d5808e41aa066c04701991f360128db88f83011c01290508a4b011c29247bf808e009473f47bd804a20aa3ddc047004a3252220c02508811ede0128047177d0bee023802505f51ed60128de08f5b00940238aec8f1b011c0128f168f0b00947844755808e00947774739804a011c44d4717804a38aa388c0251bcd1c0e02380251bbd002601280088def00943db46f3804a1eb2369c0250f691aa60128af48ce700940238ada8cb3009402387e28ca7011c01287de8c8b009402387bc8c3f011c3dd4609808e1f6a02ac04700a9181e02387d68bef011c3ea45d3808e31fa26fcf1d1891136e2a683750b3a1d544ef84c118d50ed61ba84b910a10ec621d857a82c3058427880f90ea21c7c0a88598871f35746ec8a0686c33e845548a7f0f2a3f5c2e0434389de19ca192c4c70bed0bde32683c8850b05ac26e82851d3d05260a484b0853330bc5454293863a080c35442878aca1652142c451162a21ac132c5630ace003a06ec16b2045024622883030dda058c5a8802984ca1662012c0250122262a012c029131e00941a14091804a264c06e896b0052263c04889830f322c9c4cb41c38ac61f32096c62905ed009601280dd0e4a25aa06ec029131e1e843d58997069a262a049c4e5005714ec013cffb1b2a122a012c029131e009c4cb81c312e600a44c7802b12b61324096895f004e265c04889830f3e1e644c5899301ba25bc4b38285012625fc30b86f70049024e12886351f2d00ae096895f004e265c014898f0122260c3cf87990f42262c4c9896b04a2467459486b30e2d0096014898f098a00940158092825b009c4cb8029131e04b40e1c7a112d504b609685fb0052263c311896f0c3225fc30f898b004e265c40e879913261ab459484510ef61cdc1278b46825b25cc014898f025a25dc25d845507621822096c029131e0ec40488983004e265c4b98029131e0a643cf90030e8a262c4b784b709921e841c3863312b625ac0b584511b1245dc7ae84ab1d3e331c60f402792e604b44bb89630122260c143838d0aca2b844b78029131e070c4ad8291004d070e2b284d9219d009e014898f098a009401381c2850f00a44c7809113061594570896f098a009401384ad09b2256c14881c3815a038419287f6837318ec1c384dd190d04b64b98029131e259c1da84970052263c25d8d510cb22222049c6171c6100a6048898300523d2c4b74029838625dc0488983005200940dc8293025a13044ad8dbf06c23dd44b5895f0126204c667828712c5024e0e18977025a13044ad81b91b7e25ac038899700522ba40498962825b0e3c4c98293025a256c0dc8dbf0f5225aa1c7c1fb037104b603889970372070c4bb80d9025a15242a6897b0a4e39a48144361837217ec7d54293837202444c18d15131504b60e1812d12ed06e60e18977004a00ac4b984b90372256c149897f068a181c44288650766186c309895f23da262a149c1b912b602444c1862b05261d4c4b542938372256c0e1809113060be41b041b9852606e44b14293838625dc4b984b90122260c149897f0c56258c22a8025004e02b40708c0b0ff20cd45d58ce30ba50a4e0e1897712e612e422a8025004e0d1426d8c0a8387137c4b5838f12b6194c4af82930122260c70b896f038625fc30d8029004a258c82f8815181a19144b984d116ae0512329c4df071e256c04889831c2e25bc0148025004e18e44b18bc512ce419c4b984c72471137e048898317a6257c4b184df12cd191626380ad1289137e0e180911306)))) (q (q (ReplayFast.packedGroup 6 0x2844515802514fe01c402c806d08ae034c5548ab30b3a2b247eb8a6d0786252c2d4832b238e30a4456851b113e47b49268ac1030a05f447a836f0ff904760128a7f01a63f5c0d6907a8223290c03889f5023a29644b0825301a6009453f8fd714da131c2e3807100b201b422b8aa9156618042ce827d15920f0c4a585a90656471c61480ab1082146c44f8be50222067c0c345c7804a29fc05685a884a728ac01283e101a62aa4536802514fe290c4fa8af7142218e4056811d14b209f403884c715923f5c1e1806d08ae11f44398ae918522f943ca825320e904767dc811c8b5301c401283c314fe034c5548ab300b21674036857d88ae3ac208eca6d01a62aa40128a7f14222bdc5154025823a3fe4012411d81a629b42e3811d0b520ef62be84d10dfe0ef43a445c79486034c55485a91566167408e89f5151e171c57d8a108b8f1d5c01245a99a2a009608e89f501a62aa40388ac912962b0483a84e31f561d345218a2b0bf609c414e8a1119f616a454780c50b623d2c53680370982391405080a3015240a40368fc308ba3cd44408885111230345d5832b17b21ffc22081bd052a00922d8cab311c61dda2d4c07120ea138c3a6829d14223eac2fd8a2b1486034c55481451e962acc4718228867f385c0a242298b3a08a45d4411d96e636fc08e85c714b228445218ab3033a01c456480d3155228ac83a89790c9232d4536411d9b7e171c318809e81a716c408e809f023a01c44b083e1067e276406980710b522b2219fc11d00e22b240698961067e243c3e284f100b216a22d8c7c5067f027c08ec11d156601c406985b11d42360c508833f0c7a1ebc53f8dbf04de290a3d7c11d00e20cfc31e88e31d4229b45598d831422183c06990c90b622b240348a8f11ca2564442433f9b06284408e8ab301a63a843a987af148504760698a8f1d4229b43158a431b0628447d5875314fe28ac08e8d3113ea465419f45b191ae0f8219fc193018a48ea069cbad01a6135c5b840d389ae01c4069883520e9034e75080ed13ea29b450880371566254c53f84c714560a3405680d3017603843fb8ae90b62290a069cea112a629fc26b80ed00e20164036845715660f0c258809501a60cfa4accb112312179a4a9cea109a2027c7d580ed0dfe18ac88e8bfa8f631ec402c49418d7a348a49dc8351c05241e3798968915f34e437786f1001e15dc9104895961a1232427cac10e1a027a410c8210ce51ff605380af10550e9617883a48e8f238446f8d9115d21f523a0c0a117191b663638c188aaf06ac6f586e70ced0b161c2844707a10a26038806c82c32ea451b406d831e01b454e890700da38a43a08ff1057e287c162818f051228142ab8a930ffa1b64186816117de18c454a8a370e43167413a902082c30a247a2804514c228142ab8a931e3a1c840b08fab0ea227a453984d71d4e3d1a36cc69f089e1b641448a050aae2a4c50f81830e661ea439b8f1d0c92058c18d829f0e8e023c86547fd9fe21a7c17582e9060a3c743e94741943e01b454e818f051228142ab8a930e8228dc483884f0cfe1ff416d8893152a18c468a8f4d0ea63dca3fec18f00da2a744838741058a213c43f81690a161a8414481a7063208dc39387fd1daa2a52427c18f00da2a744838741058a0a242ab910b112a006c4274895831e01b454e89070e820b1478e86e105d6058c54a8319046e1ff2427c55705120b143a0818f00da2a74483910b0fa608dc3fe8a950c6225023feca1f0512281451b82750e821b642ab8a9303060bf42ce819d036a205460684731c9e29cc19a84e31b791f4e3998449089e22bc00747a98c621b84397474180da38a2162ca1f00da2a5c54e818f120e155c549806d153a0a2450282c515321b648b788a9107a227c5a7818f0e822a546e68a368e830a2450285571526060c68a863114e61d4c58f89e88db30a2450285571526186c7a68a60858b01b416246cd8f36063a036c18f051228142ab8a930e8201b421181fb0bda1aac50f8a73152e060c75488a9107a1e8c5268b5505a22d1c1018a37109e49544f442fd82da1aac7e142898512293417e87410e9e01b2144c2fd0db20a2217ec6cd152a2f4c52682fd15321ea454e42fd85fa01c40c78a9d14e6155c8f68a1f13d21f4c26b84ed15063f6451b80bd14991f4e038818f0fa62a72366c071031e2a743cd8a990d9a2a0c26b87d39e86241a366c071031e2a743668a611ab6241a366c2fd14e601c40c78a9d0aae3bd4549457d912a3dea17ec071031e138c3a68749053a192c52687a315310a262ab8a93051229cc50f8b3516e629844f482fd153215f431c8a9500e2138c0a2818f0e9a2a0c366829d1ffe28dc79e91b28afb0a247d58a7285fb0a243ab8a7285130a244f484f111950b162be818e8513287c14484c7097a1f4c5304289815a155c549874105122984705887916160bf452682c5153a01b45ed86ab152d0b16162864b0f522a6217ec557152602b41448a611c1621e45858d6915320bf454e82c518f218e454a42fd8aae2a4c056828914c2382c43c8b0b1ad22a645ed8e93152d0a263278bd1149a24ec439887d15d21ffc41e9231150628dc14480ad1e9e1ff417e89a8927731dc3e9d23115050b1643e883d0fa635a452682c5135228da3e9c76117a2027a1c4c3310711155e2ab8a4d00e2) (q (ReplayFast.packedGroup 6 0xa2422b83450542276c0c181f885430d142ce846700b20a2422b86ea848f289c01a89f114d22a940f880ad098e060c1468de912890706123839080b7012c23386e10c623b545f785ef1e5a0f847d88b3c809701c40c7879d00d61d8423382a10c7247446528bd30e92425c50b84d70dc237b40e0836b0b06162480a805b00950a86038818f0f3a01ac3b084670786016414484570a3a12f4150829d148e293c23291c714a112f6038818f0f3a01ac3b084bd1fb2192c5238a4f14a21d4477a84d7164112f623380590512147422b8071031e1e6c0358761078600d44f88a69154a452c26391c688cb27842638a4688c7003c2248563225909662b1825887e70984419883b18522e7c2d9847e8527060c149846713c60fcc30d8df308fe2d3479b86970d2a168c3fe4425868a186c60d43c19dd20a2208ec51d02390e2626b890f00e206a403d838901dd08fe3158b67047d01ae03884ed00d6243c0c7893b212d0a7e5258e07145d01ae038818f08ce1d841f0829f1e9a01ac1b0c0711ed50bf651c8e0713d50bee0c19254853f35043b08071031e0a7c6ad879d221d0a7e7a5876108ce01c47b583e10512115c1e1818f24be1e6c14f42c380e21b3214fcaaf006a27c45528a0d030616745eb92548527006400a847e84fb23bc1a5425387da01ea087c09b021d071e3ce818e823b0f84144406d93ca27ac2ce910280d33fd44ff400b80d200940058071031e108c355853105aa07ec0b6806d038e1e8c5528ab7108e29a453d83450b3e02b4263857c80d3009400580710a6201b42f6867f0d560b540fd80690846047451f8a3d142a28e44ef8a311466184c2cf80d2823b17b40348423023a09c47f5874d05a22d542c58b47063a092c149411d80e214c403681fb023a115c7128d53026a094a08ec0710a6201b42f6867f0d5605b40fd82d50846047413e8a27143228945108613197509f616a81fb0d5605b408e8071031e14c403685ed0cfe01a4211827d053e29a45338a4713c6017c5aa89ff0a320a747038c390e990a7e0348423053e17ec5f886130e960a7452a427d80e214c403682d500d2063c527827d150a30ec7dc8252853f05b47748cbb19fe294c4f78bd31e8e282a08eca751492047450d427d949e1fec4f5425388461aac08a816d05aa01a45b384d70caa1d34151876f05b6407c26b8071031e3cfc258854901762d743c4423f9b0606063158974823b3a4c53c859f084629ec02f832b140222b414e8bd30e9a135c2dd40ed90e620cc6e540d388ae1b2a034c071084613c4076803511961d3414f82d500d214c403682fd01a627f450b8a4b08ba017c3558a5281a7108c3a7803480d313c43a6829f00e2108c01a881d031d002e038818f004a108c1cd8f4b09da1d243a686430c9e01a414f8035103a108c038818f001608fc08e874d04e21d242fd82fd00da060c3a78923145e3854528819d18a6034c4568a5317562284807411d80e2063c3d189fc80d301a401241118da6208a069c6811d52017c44f845d08c611945a788bd18323a0c3f9890680d313b43a4864f00d241b42118f4b09da002c03882fd0e92190c327874d04e201a474980d30bf6063c0888ab7141a28fc1618dcc8223108c7a584ed001601c417e87490c86193c3a6827100d23a4c06985fb0222282c51e8aa3144a210c0ce81831126204c38a81b48223108c7a584ed001601c417e87490c86193c3a6827100d23a4c069811519fe17ec036818f0222245c4fd8a0713b61a0408e87891e1e202c481890108c611940d0819f19e222fc3798b050fe619ca08ec4ed0e92190c3278a070d0227ec4fc84231e96002c03882fd0e9a09c4069811519fe17ec036818f0a9a280c08e889f0d1242c45a5833502fa060485787dd0656230445688b9168247741ee41818a763dea08ec8bd185213f445c411188463d2c276800b00e20bf43a486430c9e1d341388e9301a6044446d8a388223108c7a584ed001601c417e87490c86193c3a682711d26034c08a8cff0bf601b41cd818f0d02044450a8ea90306227c4548b87169e22f442a81b70f12306463d88b90fe615342a9864509fa13e41ed885f084904462118f4b09da002c03882fd0e92190c327874d04e23a4c46d80d3954228245578a23155a060c754805f1152435c41e8b0d1d2901a6276874d16be1d22012c1111e9a04440128d5b109d00960128a7f00e201a408887b100da115c56083c301a62aa450889511486047455988e30b3a2ef208ece17022101a601283e10222027c6ad8071151e2b040698aa914222544515811d13ea01a4521828d018a16c2034c025022201c45158a7f023a27d40568a1101a62aa454790a3097a2b24034828d03020dac31b8fc8823b04442798db7013d044608e8111096e034c0128a7f1fae135c1e089f514862a3c062802500e22b2479a8881172a448a08ec4f10223044408e8253123e2842129c11d00e2290c069802514fe3f5c53683c31552186c515818304a609f452c8361013e18c476a819305f50d865548abb0f2a31841b042fb81a62aa40c1827500e22b2401283c317ca21044228c0d06562f646f98795036a19fc11b87a884fb36dc0884253804a29fc22b83c0823b290c069802514fe3f5c5548ab3023a284417d8a2a823b29b40128a7f023a12e4547811123da03b208ec111023a) (ReplayFast.packedGroup 6 0x317a182c28915361124183422585da2a7c182822509b6112462f44db85122a6c183c79f15310c16182828915360c1c54c84db09db1e9454e44db8eea3e543b944c785122a6c50f81830c321e6454e80d30ef6166c33f869d096e2a5c115859f19550c1e18382251c1a2a7c1448a9b1eee0c2e3cc8a9c860f0c2c1838289153616642cb8f61153a0bb425ec799153d11966628f0b1ece1bf4007443d88963d22219c519083910b6144893515351096128919a878722bc54f42df85be19ca1e0c6471f750e5e5a28a9c81db40f43168a81072e0f0471380ec87831a8c3168c0f070e17d41188da521c90e7e4408b95175631dc1cec769135103b652289f71522031451680ad031e2b1c2648b3701da2ba440c839e872f28b481e8a8113ee02b40c78ac70992291459b862d10da0e5c0768819073a2a44062839f84da2d8c250439d8c5a40f4540818f158e13240568397181e0e1c2fa8193046209b405d9057162d0e5e57480ec87231bb47d343258dc21cc217ec60b1a1d0bc63208f1f1ccd0a7e0f58a41053b1e9452141eb85e2002c1928a3b05fa1d8488f8f4d14620a7427181eb14720a7c4b68a37077a28d485484da85fb0e24521829d05fa1f1451f43898ec2002a192c00b006a28cc68a8a3f05fb1e6c178c07114890a8e05f80a31c890a8619c85bc853f0a746df8a2f001601c4216429d94660a4e01a800a84b71d0412d428d8a0213fc04d83db07ae05fa13ec64b1339001653e845706d90006002800104f90a1e765860684b313640b582868097012c005424785de0bc4007830500ae320a11fc45109c20ae47068bb70b32093c0b18b97001d07e631f835d09c211440f683d3031601020f6c4e10c41071e1eb851b09fd047614d8d8a81a747945a3406d84a24672035d253116901a6038818f0096294402d84e3145e01a44fe843d0f8a3d3452783970e421d9c4498781045101a6025805b09c601c40c787611106443a02dc03500b32924025c071038d00d63b0846700e2063c1e1806b0f3a012c02d81c9006a291c5278a530b3e01a44fe861b00da01641e0406d806a01c40c7879d00b601a450b8a4f0096294c0358a47039227f421288a7173e246c5ab909680d301c40c7879d00d600d4523805b149e0d140258a530b3e425c3b0846707860f848f68e2509f61194757403580b601c40c7879b00d6119c01a806907c23f641cf8a2680d301b403484b7006a012c02d806b0e1e0a2428e8a19144228944fc861b131101b6233811d08ce1d8403883c30096016c035803500d213c403683e10512063c25b8467132a072417e854d08ce08fc82e80d31d5e40241ce881a80db119c1f08d5280d300d4025805b039201c4035876108ce0f0c38782890a3a01a467f8397237a24940fc40698ec201c40c7806b0f36016c034403580b6012c038818f0f3601ac233876109ae00d402c910100d32d5c123403589ae012c02d81c900e2063c3ce879b00d60a2422b851d006a28645138a211f720a345ab90e1064a277201ac2890a3a115c03584d70096016c0e48071031e1e6c3b08467078600d412c806d048e18c43a8875304e20a740f6905d1852227c439883300d20bec14941ed88ae119c0f6429d8ec201c40c7806b0f36016c123851d08ae012c233823f14c6281c72f89eb006e02b43898fe11a4a055c43e82bf0a161ffc00780e10176387211fc59f13de282c7a38a6683f3115c23380d303db397c4f580ad185221cc7f040d388ae327c77489fe80db0a7473640358512135c67f806d053a3f643a8803513e229a455285fb01a501b667f828908ae119c03883c3072e2494870845708ce01b461480ad113e21cc7f08e5f187e01a202dc04b00e2063c3cd84670ec2016c26b890f0e9a1d245b8909708662adc8a5829d0bf601642d28a3f03e20a245d4845703530db4456405b80e2063c02d9097121e18f4278874b054601c40c7879d00b6425c48784f113c21d840358a471642285c056863d0e9609c425c845508ce03b440c83e103d9016e0258071031e01ac3b084670786360c0d4805905123a9c02d890f096e13c40fc8a8714062a2451a918d0b4a23545de41f99d4e15346cc8881172a3b5c0fc836d1b3a288a0fcca25015a27ba02dc46700b23a9c038818f0f3601ac01a92031916016a0d4c06b047d016e038818f0f36012c55b806b08ce01648a5924520ee1c14144404b80b6119c035804b07c20a24038818f0f3606a431e8a27006a27c4534914b015a131c76b8873103201dc1c492028353012c02d81a908ce01ac1f082890a3a01c40c7879d0e9217342e784b709e2135c19a90d3209221cc40c8e6303db01c40c78d8303d9016e233806b00960f84144851d00e2063c3ce8b7109e2135c11f8a17053e2782025c04b00e2063c3ce879b00d61d8423383c3048e016c02c83970512115c0fc84f1051a24945238a4f13fa29442ce818319ed0a366db8a1683f3119c3b08071031e01ac3cd804b048e016c02c82890a3a115c1e181f91432288487a89dd068a1baa0fcc071031e01ac02587610f36091c02d846700b20a2422b90e10a3a0f0c0fc8a631cbe27ac50380ad006e0a347f0887310fa20643ff807701c2265461d80bb096212bc70e80950ac63c74751800e83f3119c02c828908ae16740fc89e313fe0a340c18bd7194d07e62ce846700b2))) (q (ReplayFast.packedGroup 6 0x8c039807b00c60514094812b024a0af40f280b3069e121c0a4800f2066051c7d54149887610bc2c9414589c6018480840e781ce01ec268898100c20cb489c825481cf01ec073806706a63f147bd40e7828a1344073848b01df433403d40e7804613440a2814900f62b440fe8331096203bc073874c8293078c15e807b15a22bcc1988148828b134403980230cde19b4622807b057a054443f815d10220dfc0a2415d869e05120a8c0611eca0e9a093c41b08ed02de33a8ad507ce2604033407385e601ec0f180730cea2b541f380670167138c4c0407380f601cc196919f05e6078c7e2407385e6079405980b70ce201cc15d82af00f6008c0f18dc506660d3c1a9806705a60094209815d0906049c71b827d034e01142fc8ddd02a21e5c1e1818e82bb23440ae889a816702cc039807b05e6078c011833d065a10dc1c584930f2e2fac0c7802507871e7417a433d81660bcc338807300f6078c6e28333069e002c3b0841309c6404c71b40b385a60bcc338807300f6027c624812b0166049419e8333090e38da19ec43708560cf2039c2f300f6008c0f18c4709c63f147d58dbf0916123c05a807315aa1c9c7a943b188ba465c24f42f387620bcc011807b0cfa0cbc24584eb15c50ec617980231eca0ec403386770412252443f82bd1cb60cfe0388dbf20e90bce19f82f30763106c206867885e7008c19f8f6505e50cfe247849309ce3c7c4d842f380ce01ec7e885b700e60ad6271849080470b4c15a802305e619f433d83c5013d0bce012807b00460cbc1f682f3031e138c4c08491016a1e7404f85b505eb01a450b42f385ea0bcc05b402380f60c1c1f682b50cfa008c21784e31cad0cf62718592862320042e9430b9a2a0cfa182c06914350b5e0c78ac685130f6c1eb882a803b0a2c00e423f899e3942113c6351b350586785857682a7237c5748d0d18b9052e7858c11203105065f382d1188e0bb45aa877317d6150c2a2814a81bf3bc401740d382820c6205fc0bf149a0a2454d80d3069a0a2454d80bf149a1eac54c40d38f422a7a05fc289153602fc54c80d30615008e21d823302a6008a069c0df017e2a64069828915361e2c706822702c20c642c0877509d905861448a9b0f4a0b4454e40df81be334c54f40df89b602fe06980bf02c2037c54e41618e361c743598c01165215040b483190b2e08cc0a9843b001d037e06980bf0e3a0a2454d8799153e1bc43778e0d001e25c402b8400817f034c1448a9b060a29844968a0502c22a7416b80bf0a32058454e830514c224b41448a9b143e037c4708b9517560cf4188823f09790cf60b08a9d05122a6c1828a6108a213bc19e84bc862329cc1448a9b140a0a3c22889e9008220b463184c90902354c19a8ca709aa0f4c0c1863f1525037e0b08a9d05122a6c50f830514c224b4502828f08a21e643a28a9f096e08fc19e8a73099227a205fc161153a0a2454d8a1f060a29844968a05051e11447a489e9062202fc3cc8745153e132411f8a72817f10b454a8311060a29842288f4902c22a744968a0501a6037c05f823f16723dbc0b183b0817f27a450f882d017d037e0b08a9d05120f0c54d40bf85122a6c53984c911d2300c46f881911ce2c444708bab143e0a3c06986c712662a0c6a99167122a037c2908523017e05fc6e9442d82c22a741448a9b09f2034a188c30514c2058454e892d140a034c1448a9b05af183427d416190ea0a2454d8a1f060a29844968a05051e1144069853b168e29cc16b824f0e6e17ec31f863315262a540b08745099212ec4f48a8302d645dc27e831882c3167406986c711ce2c440b04305943e0a2454d83111526185c2638a9d0a622a542ce842d060a28140c1853f0a7629cc5a68b1b200514fe18884c710ea2a72182c311098e2a745498531152a21d450f82891536146429d830514e627a41a28b648a63287c1448a9b125e034c3708a970dd2302418884c7153a2a4c50f887505122a6c30b89330a3214ec5a38a7303d213141a2874511c230345ca86b519221eea263c28915362a4c30b84bd01a61ba43718a95098e2a5a188c0d305122a6c18885fb0c46182c5028a9504a20e5e37687230e6d0c4618883968443094411044fd84660992188c311152e034c1448a9b098e13ee54a84f98dd212f2263c42d01a60a2454d84c70e8a1e6425f8a9f150615943778578898f034c36382891536239c5888d0f15060f0e3cc83c28623034c1448a9b19ce1b8c25e8a9c844b114431f872c81a7034c54e828915361e646628a9e81a7034c5a28a9281a708942638a9906220b4406984f90b0e1ca418c40d385a2131c54c822505122a6c50f80d30ef619fc34e8c01152e05a42cf83170632166c1388251096e2814279c22b0c32060c655431189e62ca429f844f0d66165c188873289e713cc27c8c010e5220fa27cc44f1f1240c4395915c89e7034c3bd840b1801131e1448a9b198a0c2e3cf8a9e811707940f1808b001e3ebc03d41bf965226f418a8169037d08961448a9b143e24bc11243058a822d1c29f82d718b108961448a9b05da2a7c18582ed153e089416d828915360c142798a990e661cd4069869d0d5a1acc60085fb152e30245498b2902d2102c2cd8549096e131c3a28a0511be18d45c390c7152913ce1768a9f05121e7c54d430585da2a7c182830785d2) (q (ReplayFast.packedGroup 6 0xb5a19eccd703190cce6008fcc84df0d341374331a10a0542197c6b702a10cb62af81a6861735ec0c04305a2e2052217ad17b03290bce886814485c332040ae42c39ef2060215dcd9705ad0ade19683b8856b369c0e042b18a2e02fa157ca2b03020a2c52c400b80163922002c00b000903ae00580ea855b002c56642a980161e12153c00b13190a4e00587b8808f002c023427d80162c8a13ac00b226d09ce0058e6084df002c5d842638016361a12ac00b1a1108f60058c1c8453002c791421980160ada102c00b1ac907f6005915883f7002c6f841f58016438a0f8c00b205d07ae00590aa83bb002c64641d3801643b20e2c00b1db107060058a0e8357002c4a341a78016295a0cac00b1571064600582a6831f002c520418d80162afa0c0c00b158905b60058a6a82c3002c546415d801629f20a8c00b1451052e00589f28293002c5584147801619420a2c00b154d04960058656823f002c5654119866a3f7a08ac1d10536010a077c1c10bdd039e3f3882909fd036e26189f481a7002c5468a6b055a2a9a05bc0b700f501c6369882e8043112c1e6400d801a08f40109072801b002c00680bf0eb23f0c0388ac50dc615bc87c87ab1ece2962045c677011619d2038c00d00e2034c3c78fc281a7002c0068fc305da438a038c00d1e663f0a006c07b00e20032059cf1d0b6d003603d80b3176a0fc400640b380f60fc487b8514801b466421d81e315a2082415e8be904660032038c3f1020e042426f800b174901a6378800e80b313a47dd404b927a2a1201ac1610295009601080be804709d41368b050432065442b400b809601640058069006a008c57f81348047034c01180db09c600946fd8eaa804b0164005804b01b63eac2fd8025004605b405f80b3150e282422e807119fe072464f8aa080e301c402c80b30016036c7d587610c7a445a059c0bf0016012c06d8fab0bf6138c0388025004607ac059845d140646341148a850c7a480a059c0590016036c7d585fb00e2063c0f58025004605b40738cff0fb22c440598ff91c26373481540b3839202fc3b080b281cf016400580db1f56034c3b08071031e07ac012863d166209bc0f840db81a6002c01a805903d60094011816d07c2354c53b81f51e9a43c2069c04b001600d402c806900e207ac012802302da36fc3a983e1026a354c844893f14ee2804043c5fb1779012e038818f0016016401280230f36012c4928a251446289c2d28f4d1ad2242a042c1c504c5012e0258a1680e720840ee4025810e108c0128035010a01cc02c80d314ee280453a8603010e108c01288af031e00d40428059004607ac0698a7914ee28046e688ad17da286a069c08708460094457818f0f3a016417a80871a8201cc02c8e050779021e26b8389010a01cc02c81eb004a00d40438a7b14ee280453a87391435021e0398023004a0454042805903d601c47d5818f06c217ec88b81f10f3608a4552408595e201641498135060a002a039c07300e2002c26b818f006a243c069407380f60d5c7ac89a51b9e18f40424059810e19fc03980591e3e2372039c073010e19fc01181c90ee60092039c0870cfe01640118073039200945e58fee80e7021c33f80730c56173c102818c813f289c55b8a8b154a34f4506408780b201cc4298087017e008c02c8d1500e2063c0fd800b00e605b4185809f0bf602ce3cd920303e22adc5138d3d1549027e7d58058810f016468a81fb00e2008c29391a311ae431403d86bb0aba0cb4154850e80e7016431c8faa80b705f414440598526002c02c805b16b2016c609818f14f61e6c005405b80b63d3409a805b14360f846a98a01004629e40b68a7b00be380c53a405b94ba0f846a981351402008c53c816d1436060453a859f0c36017c64f8a7b0232108c012402380460f840058035010e027c315807300b604d47a58b671c5d016e011805b0015027e04f8023001600d453b808700e2063c1f081eb0166034e3cd8a7a8167002c01a890f0c7a2d9c7a684f11aa607d204fc00b006a008c09a8304810f01c40c7800b006a008c043813523a5021e005803500460f8404f8a77010e0b0c53d40878dc218c45f785ef010e17c204fc00b006a008c2eb8305001600d43558071031e008c46c8a751402180c8ab892b03d63d3450d892521fa297413a872113ca0b24163803701b609ec27a881301822d3c3818296810f3cb47d8867c80e707947a0840f0ef1008e03d80b300460aec039867b065e021c7b28e58810f02cc15d80730cf60cbc2718087092101ce05982b10576008c0398f650836252443f80670406039c04f902901a6042a073c02301660aec0398f65129221fc0734073816601cc249848b023e2682039c35306ae01cc4a4887f09c6123c073c33f016901ce03980b300c2040c78e82d30d8902ce039802300f602cc337866d057a082402b83bb01ce0d4c1ab806721661b140c88129167a1b9c38e8719091e06ac3a583bf18cd039e249848b02522682059c07b0166039c15a835301de019a073c07b0166021e05080b501ce01cc36381d3017e07ec0388fc3031e36fc00584eb010e20cc5c3900505c2027c5ab8068810f07ec03884eb03d60494043924104e60512043c12500e2063c6df800b010e1a420a2c8831ed504966df800b03d6285c0348f7510a627f45898a4e8167) (ReplayFast.packedGroup 6 0x52c14080ab09e213d62288ce089e3052c0ae816d047a2d22276cccd17c2367c3e9800f0e3e1f242cb4355821a0c240fd81c90cfe18a4254816306aa419403343558612072433f835519c9121e18481c9032a06ac33f86c7001618a4254872f0e5a04c4127844f0f6e019c086886683f710040fd40e781ce058418481c90c8210043b0848717862de400781c509271904128816318422f82243c30903921904200867f03f609444968c211b3e3fc428584fb02d23b820fdc7610389039e18481c908020b5c03c815d032a1d7c0c7854d01ce07ec0a485a502a2153428e84570f3a381c78781a70296120e16d8dae83f70b5c2a6815d0a3a115c3af818f02a2381c0a583e109fe198478782db1b5e07ea1f0c15d0a3a1a2c34684570ebe19fc44788771c021f742d6828b07c1039e03c815d0a3a115c0ca875f0cba197c0734401869a0c221f0c15d08fe0cd4672421189ae0702097c277029504162d6828a80f319fc03c81051eae06040d3879d069a0b5a082c67f06123d5c0c0407989e201e41848b45030101e62788105119a041433f84f100f213b47f88ce5032a05242d2816d031e04bc0a5806d0baa17340a881c1055205dc2fd821102c20dd46eb8b52842305dc0b58dd11fb63f14050904d04c20b6c4218832825f036481d41058cfe13c403c8ce509da05b40c78195096e133427281610296041410881810d1604bc0a4837503022fe4779888086af16941ba8f3a825f08440c0845d08be118401283f1092602840a880c502da09dc097883310762ba46018b0901c23d3c16d803702ae2f3c0e0412f9af209840bb80171bea13ec0e04105825e3fc439e84e5029613340b08c3102922bec082412f89ca052c26681611fe230c40a48817020b08840e0407989e213b40ca867f06be2ee40c0868d0d1601e47f8818f09ca052c2668161018a12dc1af8bb9001a05b40ca81051bea05240a885a506ea24a479d81c108ba009427d410589ca052c26681610906121c25b835f177206040c781ab0b920f84128824f0382019c1408037021a05a409785f71012041416b802509ea117440b8148820b04342e4818f018a0d7c5dc818105f20d5c2548131020a056c24a43e19a8a1cdc2c782b9860e0c6203cc4f106be13b433f84f700f20b5c1f08b9708020ae400785c90de21cba1f0c24f04923f140338e0d02d2165215ccb97080207f400783e106321e4c2c382b880f30d7c5dc818100f205240b6818f032a1df41ab84fb0382183c6e688b51092173c27e82a9160e13e616d84f889fb093c3958fc518a205a42cd44fb80da1904128891d0086367c11881d086af1df41af85c906ae094448e83431b3e08cc41f43578b9205dc3be8149031e06540e0860f033a373445a81b706ae1cbc6cf823309f30c6418a816b03210d5e11b82a9036901e61ab862900f212a227bc4f106be3fc227ac629127113c633f84f089db19fc27684f19eae0812276c1ed06122e2c0c044eb85a20a4a274c3351d5d04561288115100d139e32087371b3e1cbc119822d057a041c626834289c7407c7e44217833a458a039c21700e5137e1ab85cc89b71e740d340df895e244406f44d78bf618a46e68148894f3214156442b88560fa400743a78f6a181a1cac195031a1a040a24309832a1a0c0c641f98b4a1b545c041ed83da0e9c4a041ed83f207b435888b284370c247bb821b142e0e540a843098436285c1848150877b13841e043918b9a1754323894c865f16b42d58b95110e32c465b81c71d7e026c1de42ef966e36bc154428391be169c40c8b4f094d086e1a686a7144e0a0c50e870d02a20cc45a28465065e086c3a284bb0282286a10dc70d05da2874154821b0f21068e15482ef048a068a141c2ed11ce2c44386828317c62d143c88465143a0cbc87a821b144644447498d2a85070a0c5f18a1c85071c34141821b19a50a0e4fc8a150506119451142839456239c5888ad30066289213fc0cb0505086e50a8e0d05de009422e854902a209140d1821b053627742618b430fd623a41988b45065e1d1210dce0d05de0c541688330834709c46b98b36819b27341c840038bca086c0d180030199014e22a827e809f013c02941978ebe065a003c603000d095e1ba825683cf01840f341c78ebe071a268c061235d133e27b857a898f13dc2a3410b89ee042a1fcc4f707f102fe28a80be897b143405f44b18a2202fa1f5c3eb017d127e29780be892314cc05f448f8a6e02fa216c509017d041608280be820f041c05f4109821202fa1f2c3e5017d10ae2b880be8847158405f441b8aba02fa209c55b017d103e29680be881b14ac05f44038a5202fa1f8c527017d0fbe1f780be87d315b405f43e387c602fa190c3f1017d0a361f480be802b005419040538806014a037c51d00dd065e00a828c800f001c0cb43ed8fb634921f3c4e90c290f865a28936879b186c7944257897e095a1e4d12503190f1622e890c80c7018c74d43c3959e06021dfc2bb16050d0e3208eec838f115c0e3428b802a1ff20bfc28b13cd030e1a183c8809b01340614017802e05fa078c63b01e1006600c87de877b00643e642c58c660b121ddc4cf13810ee6265882486fb015c1be43a789d23c821c5c62d11310e263af87f282bf18b40af436189ca430a120c06504810d4e58c81f0869f0e6c656433f919e))))) (q (q (q (ReplayFast.packedGroup 6 0xab4034815104ee052c5ea816505b209c418b437d81a2137433441a3855a02140fe82a904e2068c12886af1d65068e156808503fa01a40a8827702960aa4138816b06360df4122800f1c1a413c2cb841508a5021603482a9055a02140d1821b04f209dc0a583950ad205ac1d288610ad21be421786c10b2d0e96125820923390e565ea82d905250d6e3cf8c7c853f0fbc25e4247807e191c22284ef1b0a36846b741a3855a02145a281f0810b01a415482ad04e20944320808502a209dc580814a810b0aa4156825104e22c0459b4069855a0aa4138818f166e02141238a3f04a219040d18a45074a01a435782ed1d6501a61288f871a8a01a214ecbc3001d068e0c781a30552091c51f82ad04a2063c59b827105a2466a123c085055a2d1414f417f883612f20a3c2cd059e33f2042c18f028e31f4042879f03950216156818f010a2cdc138816b1d19051e0c78b3704e202141568425055102160c78a1505520ab414e8085147e18d451d817f028e072c16881a38f32290a0a3cb37055a05ac0d18e0d078e11241238596810b0ab414e80850e1a0c4c0a3429d831e0e5463e835b05390e5615482ad04a2063c50a8b3702fe05ac56e830686b70b441564313831e1e7c2328a4481f303e4632859485df0b3c1894085831e021459b41bf8c9a09440418447206a2712042c2a9055a063c1ad827105de021422581bf053a31f21adcb3705de021415482ad09de09c41ca835b03950e5659b82ad0346383458a435b89de05ac18d824b223e07565a3859a810b13bc13882a9007e0ab40b580fb1782053c7c5835b03aa0f2c1ca856304ca273412290550109075615482ad04e2112c222800f048a2734042c1d5039a176c042439589de00fc3fa83cb0256122405c435b855200fc2778271055a05ac5e0814f1f160dfc01742ef966e0aa415682ef22ee172c20b80d4823b1acc6008b2902390ad608380be851f0a3c15a40598c8e0162184c40d09790a0628c891908190006000847e84631534472406580ca0184263422d8806103c033421182c61bb20fdc44908761cb2052c449086a102c8534099849208c43994087849208b439940798806103c7e380988043021c01080a5168a0604184802505ae121c0c781950cfe039c03c8403081e3fc4033824f013217ec3148641029207040ce84f910f502666a28737060e457203cc18f02a2008401282d7010e02945a28181090e065434683090eb601e40ae81ab0cfe02640fd814b135220e458888c303ce081425481490b4a12d422a8161082612c40558edd171217a2102c641042107ee01282d70eb605ac0b981fb01ba05b40b58249199a113c7618c2121be09f426c85fb029246dc0b041738892106c2cb40998042009416b818f01320b9417182db02a2021c0528b4503020c240ca81ab0cfe0afc16488670ca6107c0b9816b0a1607ee00781e78212108c258417382e6003c24981630377064418b4173804a092418a81911786139a04cc67f010e02940108b4503020c24073818f02a2009416b8487032a01e40ae87670131039e0a8818f055209dc3208251029635141838dae81332d140c0868b0d1a009416b875b035619fc07389a904be052c057816b01ba219c0b687ef020a026422a827d02c2044620985948133097c4d48c290e7e3c3c43988490a9209a413585951e3204f43b284b70516026419b8cb6820b16ac08240e7968a060401282d70eb606ac41c883311862e1c574878904d209ac2a480bb015630a42d281490c5212a4084816305d60552055c73d08b6116425e83d50cd608540b98110810f021c052c2051eee0e52043c021004a0b5c26d82d5030100860108181010e0b541ca408780423ddc0c0402180f2057422b818f032a19fc0e4830908020b5c07381c103f6021c010816902c612a40a4819d06da22b464e85e90c1e0dac0b684510e6e030c127880c804306540c7807902ba115c0e483090d1a147420082d701ce070401081ab10ce200404381fb090e1d7c33f80ab095204c40dd8b95110e1134052814b03ce05842a6850109fe04043308f1283cf12a43b0904b03cd02960ae81ab050202940b641bb804207ec17c81950d1606ac34685f710120c240c7807902ba115c0e4840105ae039c0e08867010e19fc24380ab095204c40ad87610ebe1fe440a8881120206ec0b6835b02c2412c0f3814b01c605420f3c2eb00fe44b426c844f0b2a079c263435b88ae153425c87891d320d561718652837707ec1848195031e01e40ae845703921a3428e840105ae039c0e080210356021c33f8487015612a409885d70fae222c3e786850d061d7c1cd84510552189439b82370502052c01d9177037605442a481990fc60f8427f428188a203640d4c04102be01ea055c195031e115c16b81c1010e0524055819d06da3fc4456850b193a17a4307816d05520894385843b165a45dc25b84d5029605842a6849a810f18a426b81a90291008620082d703f6121c18480e7038201e40ae851d032a07243b084570ebe063c33f810d06aa05242d284ed00ce008404380ab889e06540a485a50382115c3af87370e5a092481b800f087610e481380c302da183c5de4021889e07040ae815702c605ac0a58041050202ac278863f06b6089439b8021049210e400744ed821a057422b8065049e131c276815702d6) (q (ReplayFast.packedGroup 6 0xebc557401d85aa0072060c0050291009e0be825c803b1aac13a821b003a063c0318025004e057422b8145034e00840ca82730ebe031c25b83990292001461487d91082227c41988c31d7237f406083891fa60524013815d034e06ac13a821b02c2178c14a8f770319031e13a8025003a06543af82730042086c0c78063004e057422b8145034e06ac1cc8149000a30a43f387d9108221cc419882911863ae421d82dd071203042e985f70eaa194c0908137018e04f41348505033e0a22060c185058226e200ec01d096e09d40138f771fa60cb424284bb0f562a2a00ec6ab04ea123c5f182db1a7215941cc8cff04360ab40128027115e3a3c08f841f08721d1447088e711be30345ca8bab16222ba43d9815308ae10ec195875f14a62adc51e8aa3155a007413586a5052a02ec06084b309b227ba0a9c1531465123e1cc8275004a1df40138e271eee33fc156811f0e8a237c614875f156e1eac529448986d6030a243ccb30b7d121653d87ab149111a63708370821f115c5ca888708f6043c75f44479922111a1adc35b0561114e5d592490655112e3af84570549111e34485d28877115c28f8eea81cf103420980e685cf1314173443580c6364c5188a39146628f42cf8d668157103420980aa88431d742a8842109fd10be20984ac80eb05740b0845503a601d214ac6730ca617dc14a8347090910b66d58aae883b0e1c3e1826515c1105626a863b01d110462cf8ae687d714943c643e58a9234a21b9c423001d0c26007810909610b7622b83471d150b4e45f80051a3a0f54049c413061101d61b9814a804f0b4c03a853b09c2009a03ac6b904ea01d429d82df00c60b740c740759eee0e6413a8ffb057e0b7c29d821b055a047c0498d3704aa1d144708bab00e90e661cc82759eee09d21ddc36b0db10d3e1dd807a85430d3c1504357851a022c05f42e1883a0f9403d42df899a3f4a16ec09302c205b412a814b1fda031401281950ebe117413983571f26052416d846885572e9c561417f87d605fa0eac55503a90aa60058fff029109163cc88970e8908c616b89f714de2aac5168abd1a3e185c1488b83183507360b584e5011d05ee342859f05ae227c46f85bf0c5e1d140bb8a13097e130c1288a6f13ee1934657412f827e05ea090c2dd05bd03de2fd8635193e0702075c6011975039e3b88775041212f42588b25024102160e681cf0c9a010a031c2ad01d609c4154812f084a05ac0318daf00d33fc4201808480c701a415682a901d6018c170818080c703dc075806900c604bc15482ad04e210946d780e705560c1c77f827281ef01a415682a9025e03ac128827101ee052431a81cb9b5e2c0418340f780d20ab403180eb01ce01a41228759055a0aa4097806301d610440e58271125a058422e832b110215340b680d3046205ac21284b701ee0572208c251172e07f46d742598d2e06142df401f8c6a09446d78f8716021bb45998567003d091615482ad01d60944031812f02d636bc26c830705d204ae59687d281d701a409782a9055a09c40758411085a0b5c12280f9804a00fc0b584ef1b0a096407c8f8b0256131c2b5844b16290966277816b1b0a105412c424580d210b416b80eb025e0aa4156827102d60f9c5e682451f1910b6034841103021e6c0c644158256056626e803f02b1104615682a9025e018c075824b8496439c7a4844b165110060f18ad1060e10b485943e187de0c1a1e5c2cb0c3e21321e3c4e5216d03ae0758063094d03ae034816d031a0ab40f88025078e03ac17683a508ca2f8c456814902c211741b643c7855a01a40c0803303e10e96176846517c60524603816084f3136413c439589b204721bec4d904ca075a1b8c67506b70c8403d41bf81e202040df42e184e20b82125d19d0ef6092c5a342799e82047613287088117042478e808a80d301a413c821b145a04741ad4247881a1dea07dc24701f50476154812f055a09c4128811d23350b8612888b0823b01a413c821b145a0ab41688cf4810b05cc1834063825e01a415482ad00c60474042827904360b6667a8a2c810b0b6415682a9025e018c08e8181001a09c4042825102d636bc8cd805705de0b8417984b704fa0dc443f8273060e3abc28e817286e304bc13882ad0552018c12882cf23350bce128919b00ae05ac7618ff085df05ac27280f685b309c4154812f010a018c1568251012e0cd410c816b233613941d2808f00ae2cfc03341d78822321a0eac3710945059631a8b7911490476128811c812f00fc3268097040e075a097c069166e04bc0a8406385de072c04282d904c60754179867f05520ab40f88165074a05ac0318b4709ca09f410c8ee7189e09ca023c0cb0192011a177c1d5010a0ab417781d509d60ab2177c18100661aea16cc08505520ab413882d9007e05ac27783a5034615cc74991a901f10b6615481d5010a0ab427781a31d2607aa0d1c16b03461aea0b2c75b0eba06540b2894884ef217419484a483ab01a413c8c7d04361e7c51641a3874a1afc20a81d482cb123c083807b064202fa031cb4703aa018c20a8066810b01a40428279043628b40b2835a81f7137401f837d01f6003c05c8129191d059610d8a2d0d5a33d2042c1a302a2021415682a900d209dc35e827102960c1c0b2825105dd068e0d181f1010a0b6418382ac85b3) (ReplayFast.packedGroup 6 0x740d1801d012607f655481ef8f322aaa049c05f0126018c0e981fd13ee09bc5098a4503de08aa0fec05f01261b843cc81fc84c71b8431984511a9e2fbc4be824900ce08b40b4840b02e60dca0fec01d00c6074c5218263038a0c0c0fe4263803a074c7eb8a6d22462ddc17341fd803a27d41618a11048a07be5ad82fa8127007402f809303472a04060c79914fd024e006806301261e645558abd1c4e27dc2cf8136812700740068aa90f2a27d4851813680bf007416c404b8f3228b2015c01d15922aac5098abd0306414a006c00d003b00745a2801d0e4a0074749802a806b2e64653402b9eee012c0a2815d02a200ac153801d0042065402f82d7006a1194060816080bf012c0c6802b03820654754889f117a1d6c45c83d500be115422b809302c1017e015805f038105061b28318826f13240568990826b0c1c0078163062d00ae7bb82d50096051409a811f0056058400e86ab0042065409b82d702820306025818f02a2018c012875f08ba06340a486c90b3a00740ae80c119de1f6439f8ee7115a0ddc585883d068e35ac344828b04be0afc1494137826e012c01581610d5600840a2818d026a05240ca86c902ba38e40b6859d03460654010802b031e0544031812e81d71d740754135826a07bc0d1c4ef034507be09a804b003a119416b802b02c2098c3558021032a09cc3ad818709ca0a520c3c14502ba086488d41358096063c031801d08ca0b5c0a8814500561aac010819504e621a409b812f8eb605840a580c502ba074c056845506561cfc7c98121110220f40978e1b1212097c0f7807281d715341d84035806a0b5a073c4570e8a318c470851f0a362eac92a89a903e60a1a055c45700c6185c173834511c230345ca8435089a32445b084791f06147c0c3402b9eee00745a2801d1d26012c00e802b0e4a0572015c02b009600d416b81950eb609cc0108145031a10540b6826317b63ba444f8093117a0f5445c402b809600ac0ae811f029200d416b81950eb609cc4348021028a05440c68063031e0b4c42088ad0d4a35ac055816d09aa068c0a58b0501ce115c09087dd1dce12d446081ef071234741ee80731e1d02ae5ed80eb113e024c45e907c805713340154035803a009401a8b450d562f8c16f8149028a00840ca8063031e0b6c0fe815d018203ac420816d04d602ec2f9409f820e42ca025c01d168a02ac10d8275051e0a9c00e802508ca1aac0258aa5147e283455b8aaf033a1d7c09a8a8b013e117433f82a51eae0a6209acbe31a720b6c363887a8097007405584650d5633fc13a821b004a1df41408137026a389c5d7875f185243c444f84bb00950a0605586ab003a11945f182df0aca34e409a8c43199612dc7b44275815600940318275154a0aac08f8aaf0b3a1aac55b875f05a229ec140845715ad09d605582d105561aac09a84b71fa609d209ac0ab0d5633fc08f8063003a086c012877d0e8a238447388df181a2e5458888190612389c09a843b06561d7c5518a3d15122ab416e854b1d4a1a4c35287e0826b303409a43098d4e0072168c0ab003a0504155c0ab08ca007214fc2911d6d092e20083ef09a1091e0be8d0283bb10ac14f8308812b025425e40ab803a2d1400e8e9303ba02ac25b8137150213244fb84c514de068c5098a2d15562b0c55e868111921d7c12341a3803a092c74981a283bb00745a281dc852b14ec00e816b03460f1c81841dd803a3a4c0ee8137052a1e7c5528a3f156e2abc5068a7b2386289a14ac0ab026e1e7c140c4b7003a29ec19e84c50346092c53441dd803a3a4c0ee80ab050204dc3cf8294826b04d453a429580c60a9c25b8aa5156e283453d8a270eb6167c0c184c514d20e1c217845719d90a0605581370f3e0a62123c01d05a205ac2068247087a3d2435f8445060e2c720eec0ab0f3e077213ac4b7003a02341e581d283bb04dc14c8a7b067a13140dc8a68815700745a2801d1d2602aa08dc11b0a4902ae0558aab15862af43408611026e2a0400e8063145a1d144708c0d172a077420887c105a20a043ba40ab8f3e0c4c73a8cff023e09d409b801d128629ec5528aaf156e1d6c0318a2723c623844738473052a22fc588818508ae02ac15543138f3e0c4a09aca79143604d4837431384ea04dc00e894314f62a9455b875b00c6289c14a845708b2104c570826314d21d141a288e1181a2e545d586b519221a2438887bb0516111c08d83c8852b2a942cf875b06760c4a13ac01d1d2609d408f81370ec20a545408a911c4e2ad45168aab15862af4340894f148a018c80588e1181a2e545d5836d03ba3244208869307310f2e0d1824a852b09d408f813700c61d14470879f05290c4e1318ad684eb04dc00e82f90ec2018c13a8519081a2d1c1d781e90626253c5408ac315222aac51686110e8a245480388e1015e0d1c1e583ec862704dc13a840d003a0f7c1898a3e87bf007474983df0f3e2a921efc3af00c61e7c3ae8a7b144e2adc2cf833b1f0629a21d7c4571afd0e661ef83ea86771d6c152859f141a264405080ad13e205ac7ad42c181923cd214acac3154a2adc845875b1b8509d65aa801c82a7299466041378e4a0072090d14d0cc9005622b8b9508f611e471f88870ebe048419d801482431d7c22b8b95110e38fc23d86d30512200c09c410f972a043c71f8850818f))) (q (ReplayFast.packedGroup 6 0x290c26480ad0bfe167480588e111d204dc2398c0d172a2eac35a8f131806116483f87110306061436987cb007a044c30387ad2226120200fc4d508a245cc2cd904504c900461a6801d002205740a88035009e1364612821900c602f405581c505360bcc00f40ab828a30940c7816d0382060c07980ab0e7a11b46f48de4815705140e08183184a05b407880ab04e503ce00e82d709b60602055c01d184a05b40e0818301e2186c02284d9030205ac05585190a3a0442055c01d0b42168c0c080ab030604346f9889f114e22a45748b9f107a11fc12e80a1057e03cc28580bb01a209b41c9800e821b003434a828b07e502f600e800d09b2060405e81c10c6a321c0fb903f04e6081c28e9024817b0074612816d09b205440a28181017a115c09740bd8c3602ac0c1823b01e2168c2d080bc81e300346308de4809f004416b815d02a200d40b08455009e12dc25c816d0c66114403180f10dc206f400e815d02c212e40b682d7030204343ce832c821b1b843198d4f0492344a037c00d1852227c419806e81e30074006814503020084139879d1852069c44f88f11066037428c876d057e01b40e0818300df436c2e1404f803a00440b082d702a2060401a804f00c601bc0e084db0c6a072a037c01d043205b40ae8455028a060430d823b00de168c2d080ab017b0a2c34a889d009102ae0c18697058e3cba037c01d001a05b40a2861b02ba11540c083cd19721dac0c3404f809e00440a88145006a02ac031806f038102ae22881de80df00740c7816105ae05740c081ab09b600740c1845109de18cc1cd86e10cb6036406e917704c6353c5f785190a92022411b84c7021a01a42d185a10882002437b87cb10de201401d806f102a22040d985751aed01be22a8b95110e01240378cb080d3003422a900915d63aba027c01d001a0044139802102ba058422a82d702a205140c08035009e086405581c10f3a3abc0d3851d02d636bc034806c815700340b682730042051430d8186809f007416b818109de013c01f82c50f3a03c40d3404f803a0034228863302c2115416b81810382060c3ce87d9034e2c2c8bb85c30a920cd42448c6a80230d3400e81a3003a00d400884c503720074055801180be018c0088035009e30940fb838f0e8a238405e81ef00be018c01a804f184a00440fb838f0e8a238405e8bab172a30343cc851314de284c0c18df30e02387a05ec01d001a2eac5ca8c0d155229b47eb86b5017907de31a8adf06f902f600e8a1119f625146f98e1f1e6e097420381f70515013e02781ef017a013c02f806300221e64137833f1522144c5098745200e060c470876911e502f6027805f002200d411380bd03dd089e228803503bf13bc31986e1037902f600e800d08a218cc1cd80630dc207143cc872d01ba45dc131894f067e2a44509867f0a3215243a2891509e6238446f80a70b422064634404f803a003402f8063006a03645478aa9214602f45368fd70c2e0b9c80388e111ce30345ca8bab1dca0cac432847d0b4202bc053804f0516061412e81f70b8902f6008805f00c61b8401a80d9073618cc2778451017a06f601f85cb07a60e045bf8d4b06cd02f600e800d1552252c1618a1119f61d1447088e717560cac5ec8ebb08821f2c01d81bd046e1cd2008c01d006a004426280bd03733094536879914dd02f600e80ab89760c2c3cc8a908023017c03180350022077c0f7800d006a017c031801103be136405e81ad0c6a06e4643903f040e1e6455e8a6f0b3e02aa0efc01d001a136455d8aa90f2a077c31a81b9190e290c536903f1f06081e20984ae83bf007455484d91422112c097c41307ed004600881ef003a004402f8035025e077c31a81c50397094414d81ca83bf07241c7874511c230340ef822f216104be00e8035025e02f63cc802a8023007401a8abb0f2a428c031801d001a2aa405e820714da00441734207803a04be2e5838501e2071205ec01d001a2aa41528a1080bb007467a4035869a00d405e814502a205740a5812f0dc201740b6818f15ee089c0e0412f803a02f416b8181006a1e740d3812f096e08f4319838708a212ac6c483d106ce010420c892c825f007400680bd05ae06ac0ae8151029602b40c08021031e1e740d3806304e606540a28035025e05b410c8af7038218d4118845b08b2115c20982a710820a5428c822d1c1607a4166887310fa01e445e883d040e242408a86d30326208c134878113a10a9e0568b9517560e7470542958c6a12f40f387e900f508c60068eb0825f0034319838709aa11442178d8908ae147427440bd803a068c00e81fd006a02f402f812f046201743cc826f1426291457b8a6e825f007402e8a4313ea29b457b8a110c6a407c6f640bd803a07f402f8063006a02f409784c904631e644fb412f801a0074031812f157a27dc2cf813708ae104c5708513046104be0318799017b003400e894b14862aec3ca89f5015a04dc22b841315c229b430b82e711c230345ca8bab19221a24705811b1351024e2098ae0806b00740318093030205140a8815d02960b5c0b0818f017a069c09786e1006a0704149c2510c6a3edc39a887f050f1124140c16904eb0b3c15c4035803a06040c18af7006a05b428e8262825f00340ae816108aa052c0a281d300420654139812f06563e4c3c38f908127) (q (ReplayFast.packedGroup 6 0x133407440cf8c6a13842288d3320721072060c3971f0d02e60b5850b0729026e8c5826480a300340288405080e0ff42e082610e7a168c2d081390a06200c04d86d2815f18cc02484511c963f1204bcbab0bc101be59c82110605012631984e101ba446402086ed058a353c01ac249001d006622886330e59000e00e80030032051401a81eb023e003400e818102ba009422b81490b3a0634347815106d2327c77487e70fb23b9c0e0816d173e2c2c63987c11dae0bb45f181d3053603e201ac01d0032060400181f108ca0da200cc01d0006006453f87a514f5006600e800303ea000c00c8aa5003a1e94554401980c6003400180490032009422b821b006a1e94557842d11c2478c3538298806b003400e802508ae2acc2ce8a431f0630a4536803511be13bc8f1830b0aca037a024c4650033007400181f08027025c0df401181562382003c01d1485000e031834d000e000c0a2801100260864053800d02ba052411e84b70b3a054400c81c11b5e01b416d82bf08a6210402481290171012680680bb04d6063a009c011000e000c0a281490b3a05740a880130c060704053892d009219fc23585b900dd029e00e81c48093000c0088149028a180c0e08451000e12dc0ae802703a6052c0c7804908ae104c2cc808b82c643ea03ac00d04be2b643b64049803a00340ae8151015a16740c08c29096a21cc3b4847e80270074006845100060b5c0088007096e05140a4859d02ba05440c08013066a11ac23a832b185222b4419879d04c2069c0c181c106060eec17b4013803a00440038003028a05240ae8151002600640e081c5004f025c4964019801a16740c18e4f0756227c2368c288027007400182d70022001c25b8145029205740a8818103a6052c05683ab0382136c006859d125a0c0c33f86c71dce324c22b836b085d001e0018145002205740a8800702da08641a68063003a0524300859d030206ac38682d70026116c22c8027009205f43698075030a0064290860680eb0b242918e08809337a45a64027803a003438681ab03020b5c009845708aa0584209845908b618042ce80ad08e2052c13e818f004e16f40e28b0b225a05ac47c84490b2a1db411682bf007b093c15c4027801a02b405786970d2a17dc14587f10d6a067c420826d04d204ec0674013801a18042ce80ab238e02346148ee70462218c4568521113e1a5c05386dd169a05f40454007869a018c00e800d0022000c0a281490b3a05740a88181000e1a5c163818504ba20e44198837161630a447b85c308de1db2003c01d000600440a4814502ba001c30181c105ae11441cd859d02a206040d581c50f3a24b418186c7012e052c056804909aa009c03a8457082645cc2cc8519045a055c3508195007a20e441d88c3173e300c59d848101ca0fec009403d815a329c48485b90e2212043e5887d007a0bfa03ac00d015a30a411888330b72329a024c01d001a05740a580ad030206ac0b08455065630a404687f9110221cc02485f70026202403a912a812f094414d8096800f00740a48151028a060406081c5004e001c34b82c7030a09745c98b4a804f007400684d508a206041648523015e023412f8457106e104c47b91730b321db4116867f0042093c1b24007803a003426a849708a20e6c2ce81810356009c22b841322ee45cc2cc814b0a32055c05680190d6a24243fc88ad1072039458591790bee004c42d80068033116c38880190ba612045cd91788183007400681490b3a06040b084551852227c4398833018202343df8697004d02361648523015e3492013c00d0b3a30a443988330182227c3df808d0ece009a060c0a71c7e1da412f408d801a1674614889f0f7e00643b28eae811701542e988710d52110c19c836f0759000e001805f069a2a0202fc01d0181000e1a6801d000607f201fc10710fe022a01cc2bf0269000e02f8011007e39e40018039017a16743cc8a6f0a26131404688e100c6478a046c4c5181a2e54055917918ea2d3422c86970eca05f414584808073007473c8a6d1fae13140e2803900c61d1201cc01d15661674262894b11c2239c6068bab015621949268c7508ae116c22c818302fa061420986a90f9602344fa8039225a10fc1db408d803a115c4a580ad16ca41fc203811a800739e404680d5017a16743cc8a911c4e29bc28983751d9222340558863110222b447083b322be2da460b8745201604f40d7800281ab007456490a314da2acc547859d015622044568c6d0efe3ffa055c00d065500fe02f80110156035408680f10bfe186401f8ab481e30074006801100be02ac06a810d08a21e6455a859d038a45dc142841304ca0a6c5228457049203c4509403f89de1144504864d007e172c1e9837f183e1e7406e8a50821b00740068451156617fc2ce81c522ee0a1420982650536290c22b8249142203c664f8d191779035602f80ab01aa004408680f081ab0ab414791770b96035420b8dae821b00343cc8ab51522389c2ce84bb195103c600e80ab00be03c413882af051e109406e8057125903c6006801d00222acc2ce90a3061632a2055c39b00be00440318035015617fc05ec799156902ae006839b006a1e644a78ab513ee167426480ad23c62644470845b08b21cec6068bab0d6a1b4c0c29179009f35e43034035803a00344a589f51566) (ReplayFast.packedGroup 6 0x7140248051099a007c5368071115a22d45888bab1092239c82d89f500da36bc52182bf05b6317412f80bb01424032038c01d0006004c028801f012e2acc2ff80710dbe0a5c0d08a42812f0fc42098095013901c600e800300a2007c5368013156628ac04b807112062fdc04f4097803a238404f4071803a000c028801f14da004c55985ff0b3a1b7432d879f145601c4058884911d6027a038c09700e102c600e8bab0006014400f8a6d00262acc2ff859d0dba133432d879f14561e040388a43160a31744fa80bb00da35548064071803a00345d58c0d0b3a17fc4a586450cb223141958fe50f6a05f45a586990b81014600e8013156616742ff894b151e014406091e311ce237c5888ae910322dac1bc877f0f02127422f87d51485012600e81c503e2004c55985ff159228ac025800321722aec03888ad16223034473890523c612dc0608a8f009202c410680cf14da416c4fa8daf14860b6c0d0887a819f0c0c49380ce809300741f884131ede2c3c0248a6c8163007445f8c0d1566119c058801d001a2aec56490b9156616741cd892d0cfe025c7ef83890cc6191447e40c1803a130c25f89f5004e29b2038c01d1576004c56490b9038a07c455985ff1456012c001842706d60144266809d018201c448188a317ee02c4067c451125a0bdc33f8118818300748ee8a4280e317fc04b836b099a033c03888e10181033e00e85ff03f229b4228892d05ee19fc19a8fdf217e0e22060c01d092e17fc2ce864510be01bc058ca6d013f416c088406f801a0e6c496806f06f619fc44f83db18090276266842e80e3007445f8297012e01c41c481f90cfe24b45364097801a00742a9878905ca290a038c01d001a30343448bab0b3a252c32c867306561ed4484816f1e321a1c08b85f680df0e6c496831f19f1014600e836b00262acc2ce85ff00062a3c86484e108a224b401382f70cfe27d419a84c30b7a2c6c8f1401f803e3fdc496404f89c20c0c88c8f1c8097007400980031fce01bc038804b03e207143cc8ab5142616740288815115a23848f18097152202440278a6f148a0efc1d0827a812f12fc2618a6f13ee114406e8fc50d423af4048c6c70e0d01463cc8a1303062ad46068bab00a230fa01acf1d0e5a1cbc22480348097012c037407180de004c7f38cff00961e643d387a5157a284c3178183113e22a45a78ae9036e20f455a8c7b148a3eb40ce8b07175204ec12e81b512aa1b543de406f803a004c7f38a2b19f601bc564402b803e3f1429c86a1049e00ac1b28be11e3901be00e8ab30b3a28440378841115a244c521406f803a2acc3d08a11129630345d58c3f1c9e10142f0404f803e3fdc0154049a0b627d2015c4510ec6007a009c01d00262aa43cc87a7155611945274013803a004c8f381f1038a1b84149801d0026479c0f886e1038a000c014838f00561e645168a1314de16dc7e2806f1522070c02784cb009227da027c01d099a060c3cc894f038a0be40f8870d045623844738c0d17562f6479b80710b46097415f82c70172013c4fb4071845623845d58c0d030613cc2e0876704b501be00e91e703e21b843cc85b71f8a060c4a781c505f21c3425f822b11c2239c6068bab17b23cdc03785a304ba098416387670142013c6f989f7066a3e62037c4bf045623845d5818309e601463b3825c8057007400991e7000628ac67d801d058628440f881c515921b840148a6d0056070c26685b71f8a027c02883b913ea01260e6804880a323846068bab110e01446f983351129014600e82f9129601442f0404f806e26d4038820e8057007453682f90dc2119c54784bf0456238447388df181a2eac5ec88191e6e16dc7e2802b04ba098415f80a1009e11a443f81072361013e00e8117097e1cf474c85a31296153479a8e4d08821fb442580b1059630b411c804c805712fc11588e1181a13cc2e08405012d004e00e8013069a11940fa402989c200a2009c01d000607c40e280130f3228b40158251009e185c53784e10121013e0158635157a01bc537804f0e8a12dc25f84cb152227dc0b588d303ae159c0b2404f801a29bc5228635157a167c4a788e111be30345d5832b15d21a246808fa119320c8c0bb817d022a064c134826d05b602746d786d3009e27da037c00d0b3e033c0378a9107e202be769817a80572af450982bb005645bc25b8b0b0052239c53783b9097e27dc54881cd038601267f880b8802700740e281f100062b243ca8abb0092290c05786170e8629b4067806f00262a3c1f889f5018a03aa057c01d03e2071400180af0cfe03043a280db14da132c088c9f501e30bbc03640db803a000c067801301b62a3a060c01d001a290c31a88e111be30341958ae90b7e05dc060811503260694078826d099a099485240c1803a033c0378a8f08ba0fc2057c2510c6a0302024c01d145607140f88003142233ec161811309e612dc0148a6d097e132c08840298c66114402480af1f8a082410187350dda058c0144113803a284433f8687015e29b404b8745077212dc25f811193ea2a3c0b581cd038604741248ccc812f00744a582f9012e2382086c0ef05690066370801881e3007452183c3090609a204fc46903ba1a7c43f82e903ca027a074c591161e16541c6844f02d20d8c072c0b50919037e31a867f03921b847c340d58c6a)))) (q (q (ReplayFast.packedGroup 6 0x1240e0820722dd012600982d70056002c0ca8021028a05240b2802302a202140b0854d08ba01240c7408580260b5c015800b032a00840a281490b3a0594011815101ca06ac00184cd01e2052c0c780850a323f1429e81e9010e05b404c88c111ee0e240d7806f00a20f5c16485d3103e085443d82e506a9026641b8d790241021e1288451060624b432690370666021c16d830710f6158c0c990ef039d021e58e858121f5021600184cd17460c1c00184cd01e2004c0a88251032a0514072808b04ca159c2c2859b010a05a4043809908ee027204cc1ff0141021e00181271fe1021626680f10116159c132859b010e02640b480850143042c15e408584a20afc187808502ee33447d0408b81161652027c4510c9a0d3a024c59d03fa06f40878129030a05f4172807311860e22015c013028a052416b8165004603940a8800300920704015816108ba063c2ce87210ece0712015c4cd012a00ac092803502c6159c17581410b290126009814905ae05940118003009205842a680f103ea21fc29e804f01a501260b282510006133404a8049060e006c78e87230282345a024c0830dca1f4a011c01302a2051407281ab00060fc40f88021032a09cc024816101d208240e08029030645bc0b68045113e22a45748819107a079c0c781c504c2117c23080a1041a052c12a80c503aa008a106c4e502d63e3a104c01300060fc407282510c6a079c37684a91ac21cd404e844903fe0c1c3f2800e81d3004c0f88195004205440a2814901d2070461f8207913e2d3c101cdcd031d03a60f88013001605240248161032a000c1f88145035603c40a5818f018a03a422f807102da09541548fb3116a1e0c2aa88490fa901c600183f1165e01c2074c013029205841398021028a04bc0d2833500e205b2024c00301d201220fece23025107de370829282833f1412782cd028107d6009800301e224b4069c25501a507c600183f1003d03a600184cd07e2104c04980e9085d00fe01f835a8243228c64c85bf0c0e05f43da811a801b00345fa410f801a0482032c00d021d007600e806483df007412240f7801a03da07cc01d01f107ae006832e83cb007426340d3801a034a0f1c00d1261077e006844c83bb00343a341d7803a21aa0e5c00d064507260069042838b003464f41bf803a2dea0dec00d1e1d06e60068dee836f007419841b5803a428a0d9c01d1a2106be00682b2834f003475741a5801a46d20d1c01d0615068600e8304833f003468e4187803a0bd20c0c01d06a505ee00e81f482df007485c4165803a07c20abc01d21b104fe00e8cf2827b0074891413b801a3dc209cc00d124104de0068ebe825f00347734129801a1f6208ec00d0fcd046e00687dc823300346144117803a252a08ac00d0a01044e00684fe8223007455d4107801a1e22072c01d0301036e00e8a2a819f00744fa40c1803a29fa05fc01d158102f600e8ab28163007456440af803a29b204fc01d151d027600e86c2812f0034332406f801a198a028c00d0ed9013600e8a10802700740098aa9009a1e94552404d869a007400981fc809724b47fb804e803f00fc00f83e1017d01261f884cd013a104c2ca8591161e3dbc0b484490f8e039200fc01f007e42cc0f1807b00ce0c8424880be803f127c34f83568027007402581f50006007c00984cd1dbd004e037804d003e012c00180130092014447091e30f4a2a2c68d84bf07ce29a2037c01f0d4e0034026804b0026007c10d80490b3a17fc01287a5141a2a2c0c1845d193e30a43b3855880a3013400f804b00260124012805108ba1e945454051801a36aa026c01f0096000c0098049009a0b7c006801d0b3a17fc0128a8f08ba410c1958a6d11c2478c26183e713e9013600e8ac1004a284467d804d001a00742ce832b148606742fe404d88ba0b7c547404b869a007a024c01d069a0c1200fc01d03e200740e2804b0026000c128804d016202f400f83f1009e29bc04b8a91097e478c4738b111ffe079c01f86c7015d007e05e8a2d0162013402580490006014447091e3013e2a4400f806e80a3253c2ce85ff181a2eac07889f701822a44266801f14de3264067825900a1033e6bc89f680a300342ce80510c0d030626191e3001a237c2ce8ed2817b1e64024401b80361f4a058c049002602f2057c4b1017e3d5420d828d0de90256266887f0a7a05a4167809b0b29014619582470f6901360098003009a01441f88413013a3dbc04a40518006013400980490f322ad42ff8abd145a072467f804b015e22b4470805100df29bc82d80f113ed014600e8003099a125c55e8a2d129e0724181892d004e014436389f7066a0d642ef8d010d86227c45481e9117a20f41c48b3b00de0f5c42d8d790bed02be2ff894f181a22fc5a5868902fa03c44fb80b114de0c0c3638b3b07ae02ba058c5ff181a2d2c0be8689193202be5d58ef31af20e9a028c451060631bc17b404d802601243cc8ab50bfe2af45168cff00962a440bd8b4f15d22064028804d11c2478c04fc4c3097e27dc0138a6e809b000c1f88a91156a17fc55e8a2d039233fc6068fdf16960cd40be807114de0bf41ba84bf054207e436b80f1152227dc02684a30a6a04fc2144071803a000c270892d004e123478380b480a300342ff80ae809300740258013000628ac5598ac903e2) (q (ReplayFast.packedGroup 6 0x1840378799019e045c05e80af009a030482d80ad0c16115c4708c631756147c0bc804880e70bac0b1844f00e33fc40dd406f8ace058c26c80d1225a16540aa844f02460792030c56702c6133404790eb0b29013e02082f90032008c2d78799022e02f4057860b009e030422b805b098a238447388e9172a2eac5888c030876018406780ad00de0134071803702f20a7c099804880df190401a836d0221018601e846302ae020c00d404f817a02bc305849703ae012c0a38167009e3f14127805f019e018482d401b9e3a003c12482810d7a006a036c1910639017e0b5919b0a160c640078265118d013e266869b013600d40178f1d22aa164439587d2809713343208027171d010600c802308a218fc0f68799022e02f4060801f013e068c2a680410d3600d4496822502620134363860d0e8a238447388df172a2c447438e8322ce0dac03280c30a320cd406e813c8083008c00f809f0a9a07b40d180c108ae02f4088804111560132020c221125a00f41288ff10d7a05a418c82db027d007e021863f003e012c02f8041050a013c7f8830d2381017e00f84d503da18fc22883d106020e0c0f2800f04920a02027d17702d6142c132404b803e13540f6822104a20c0c0f28169165a0a02021c16308a2010a024c05b11d2300c4708bab015a2234653825f068207cc2fb86091012203c0ad80e30311010e2b384d50b3100be29e86bd1f8a3c7475e8449001e078433b4027899a3f14127853d0d7a00d439b872f1a8a367c013858d192e08cc021831b209a07440c84027804e137c39b8d45005e15fc3e384b2806314f4572402b817a027c057860b097e32f403b401f89aa114474f859102d2099435e824909e90066011801f0c5200ac0188423021200640f382b107e201ca00cc10908460204011845103ce100c207822d0d7a0ac402480410032057c1fa40498c5209340c5832517221742018c02b0c521bb40248031081e08b435e805f00de003a018c0490dda01b401886290836012a024c6ed0c521144027845103520a740bf807a805718a401580710846042402481e7056201ce20790d324dd01c631486ed0092017c007806d081e08b435e806f84861cba036c6ed0c52003c018810d0c521af42f5872e80bf00c431484490836012c027c2010459012e07784bc80931144277838b00f500f61108ff100d900c631484e30c5200c45bc841301262f0c007810903ce0ac4207822d21a61af491e403187e21334018848a80570fc46d9401f814e007c015815d02920b5c0a8802300e2065400580490b4a070401e816108aa012c0b6860f0349012e0ae81c1007a0584038819501ca01cc0a58ead1082085c0c7403d80e200840ca815d0826013c01e816d0296183c02588ad0405012e2d28bab117e06bc03781d907aa12f4207822d0d7a338c283402b803e008c0158a2d014e02c45408ab500e22af40248a130c1a012c5488e2709763b043a2404b8c1a01c455e894f01622a04027803d14de08f44fb805b015a00dc47088e711d22eac5888c0302f241640fc80e301c204cc33987171de500ae02e80a700561e6405e402b804601c400f802b00be01d43cc80af00962e1402d4075803e008c0388049005601cc0e98799036a0134088860d0b4a00443a24073a2ee05ac06e841b084608b4120800e80e31a6c1b88f1d03ce100c125822c8057008c027802b007a01243cc80cf009a02bc82d860d00c3239c58881568093088432080491fe2103c35e8078807b104c0b5912d09b216542278449045a3fc401e405b8c1613143a2404f882645cc027840f0d79013e209917309ea093c116401f803e029a025c0bd015e027c0b782fd0221007e01183f1003e01241f881e70096003c1248281060e1af46d9819106360c540a38ff10b1e0d7c170404b87e2112420d840b097a1af41f180a4809309441108ff109ce1af40b4817304e900d634d8034807f10244a68df6805700ac01f8249085500ae34d803f07d210ac2ab83070dce08d2014c2571489009e26989812495008e1a6802300260b5c0a280e500061c3401385d7014e00a40d6818f03ee0124078819504e608240b0814b08ba03140f1812901d61e0417282e31186130459d862707b2194c45b4029838200a430d816c804f008c2fd801305ae05440a280e50356000c0a4859d0c02180c0b681c108a2029c181892d004e1b1c33f814b031e012c0ca8071206e00ac28c8fc503d2013c164834f02c2153422e81e302360b94171888f0fc6044a027c05100ea23dc47c80a3015220dc461825d00b62cea015c25108a2138402785910da2133a011c0a700260b5c0a8814500060be40b28023005602140b0845d031e01cc0e08029008a01f40b581cd010e3fc4030824f04820c645f083070dda11243e987350cfe21fc13980f680fb05b40c1816108ba15340d5814b04aa00dc0628153054603ac24a8e4505ca110403e40879f8a05ac0e68ff100ce0d8406b889a80e711740a280e501be07dc078819504e6052c0f181fd02521e04172818502fa230c04b807307b22cea042c01302a20514072800303860c1c02481c10052060c0b6808500420654139916f115220f412e82bf0172052c0c88037062a08dc2434085899a070c183809504f205047a082650115012606a80028057004c16b8151028a03940a4802b032a) (ReplayFast.packedGroup 6 0xdac537845101860cd465b81a710e616b442a83270225002628e88870156005c0064001801e002c00c80230b5e000400480e502a2052c0ae81611e4e063a004c1d300361e643c180db013e03040678007018a02b4703817115de146c44087eb172a2eac474813d037e07bc0e581b107521f42000c0190016003c1d780050bae008c2d7803d007e002407281ab02a205740b0818f004207040ca851d0a9a000425c808d01120034420888112023cd474c8e7b019600742d68047043a0b8c083401d8a3a046c0d3888f11ee0d0408a805102020b1c188400d8a3a2f240ef8015058e0142000c0e502c2153428e81ab01b20be4386816d22ee000440a88411102240400e85ab0b5a007c083826b001a1b6c023401f8b5a16ac0b0854d01ca0b6c3c082e505c6007c20f83d9099e044c0a688911052230c47d866700a2076485a401f808e09dc32c401d81ca14740d5811b023a223c47b8b9f038e044c02883db05920b1c30480550c0e20c445d88590f9e18941a5803b08fe065c10740018a3a2e545e4888703be02ac02881c702260b24163810500020a22004c3af004618a42eb85af0f32045c06d809f03460304003804d0222153400480af0c46400c09d88e111ce237c2d585ad172a2eac4438ae9103210ec0e38ea505823a6402981050de619cc10e819905c6357c0ed821e801315341cd845109de037428c8069011216ac2d681eb0012220442f8d7706520dac21080c3111e0cd47c240178cc2044a007c0a7000a008c618800b001e058c00e849305d601c2007c023000a30c400586290032005c00f8ff1025a1af429e81690a1601b4007872912ae102a00fc023000a1bb4618862904a20d0c143873480371e6404f80cf11da001a00bc6ed0c5217bc00b8437099d005e272816b162a3f0400b8449019a4132005c00b014d005e31480310b29002e01180050c522de400c800b002e01fc021801b003e05740a5823d01ca054428e80ad1dae124c43b803f11ee00840c8803900a1007e0118019000a002c00b801b0086007c0588a2d150229bc28e845713ee318c31184931425007e02e8023002e159c021816300fe002c3148b79060e124c0378c3d007e0fe40c88135059e3fc42279027003e1af4219401f8f3202bc060804d019e115c3118c62803701fc3148b790729005e005862916f2003c2188c3517860adc6e7400b8c522de4618800b0dda003c45285f104922f0c1118b9d03223aca005c4cd0c52058c2b38595095e3f14018814f2099001600b80f3002e052416b81510356039400c8023003605842a6845d003e057428e800502da0dd425c88e5076a27b444080ad066e221c0a58113007a0f540e0860f078a06e40ca80650d3604c478e8674800b05740a8863f000a052c0e980ad00561a6c01a892d02c600a2002c63f08a2058422e814905ae03748bb816b007a0014175814d00520654010800b206e16943968057004d00a6175863f0d362ecc1a885d0800b45dc06e863f02c2117416b854d029200d426781950042002c0fd85a50d7a015c09180051202041c16d8027857a0764087401f8032005c00d816108ba052401181ed02da00740a580270926007a013c1ed02da05240b0801d0296117403a801f8382205c0c7401d83da03c4027804500ed006e00b814905ae0544072801900461c3400f816d004e057428e8029029608f40568ed710e621e443e8b4f10aa2f6443287ff00561a6c8aa801b04ca04c40b1849305d601cc2cb81c1003a183c01b80e10176055407e8103026e34fc033855107aa409c020836b102100ae0728ed710e6115c0a481950b4a046200dc69b00363c741298674805300a400281950d36455423182eb00dd00a64568841003e05b401e818f03822c1c3078dcd05b60654037869b22aa118a013c0230032007c00b814905ae05442668061028e00a40ca80210016059c29e8fc5004e1af4127802b115a08140c7402b975622fc0d781d9041605dc2e48d26802f005c0534029899a1a6c78e80b3016d005e00c802300562ad44a78a2d002e2a440178493142618340248a6f097e00a43a2404988ba02c4228863f03da2a0428e84bb200e318c3a2833513ee237c061917710320f92017ca9108ba253c0588ab5005e29bc30584bf0e8a238447388df172a2f644328b111032152c636854f00922a0428e8143007a00a45094049956a2a4453783750e1a013c03a89f7142601061ff80370336084c2f3402f95221174058863f03da00d45408abd0a3a16940178143023221ca017c0b103da2a0428e863f08a22a448bb803d099e10dc50980c30c1a0cd48034017805628b40588ab50032008c00f8a6f0c16005c175806100de2a044fb851d11fd005e0158ab50046006400f8a6f0c1628b4058802f1502147422b805b098a318c47089f7172a2eac0b5803d08c610ec0ba8e3f08f2284c2858337057e005c12e402f956a29bc3058a2d099a012c0b38147142614f47e2802f0d7a093c55e805f0b4a27dc036905b0b1a239c75e8b11012100ae02e8019008201243cc802a80ef058c0e69065010d01d611082f104a23fc403b853d02d2333403a407784421af4033818b09f501d612886410442003c1a184491a92102a027c4e501e205ac0e680451fe2021c28586b1049e04ac007404980820be400c80230b5e013c098849305d6))) (q (q (ReplayFast.packedGroup 4 0x2c4422b81b301820dac7b6400b800205ac26c80ff077a002a004c00102ca1e940db81a1001a27c40048a0d0c1a003c46f8ae90d4e0052007c00113e20a44009905b0e8a29a468d833d1cee003c11f4009800206dc3d289f10522004c0b2802500121a9c51f8a8b018a11741e78a69077a29ec28e839f18ee318c25088730bb20462006c0010f4a059401281a1036e005c545845d001a0a3c5068a3f003600cc063401b833a000430687a51516059442088ad11c209b43a2849921ba00cc55b400d8002059401287a5002e2a2c22e89430342018c51f8013001a006430e8a690e8a239c46f8b111032152c63682ed03ba152476d826680330a6c1de80f8802f00043538164802b2a2c10b8a3e80170a6c0b5800a801f14f405a400d80122a2c14c84bf00b229a2005c64701f60562004c4b713e20cf426583c114d100060318000800b182c0e44001869a029c00c800b001e0ebc0028023000202c416b8a2d15222a0452284bb0a3a002407689f7028629bc062839f18c621f425087ff07460a7a004c001016228b400c800b001e0ebc5228a8105ae2a4425d808d0a3a253c01180050c52175c01e803f14262af4004854922ee29bc3119003027623842d6800d0d1a0052004ca1301620b5c25d808d0a3a253c004888111c236a46ba90030192) (ReplayFast.packedGroup 3 0x18140b280250016027c22e800d051e013400980070272001408880af01ea003c3a281a306ba0e442ea86771dfe1bec0c08e0d0022130c067401182d641347e0400f833a238446f802d01562ba4367827f04d900360008165004a0024005809f08ba036c05f80bd0c0a045c0d68063000e004c2d78005015e00641de80cf034603043a280e703722382002c605097e00141418744801700040b28009017e02f430285650ae6061c2d28063000e00343a284b700160134569819d00d5002e0008009017e02f4302806302ca15cc0c385a5001a1d1400980db0016033c82d80af09920ef4060400d8aca009400088e70022)) (q (ReplayFast.packedGroup 2 0x5740b0814b03a631dc062887315d220642ee8118800700140a48007004a00040c6815101ca000c0a2811f08ce167434786a702c2117405581fd025204bc4568185118600240ca8229074a1b24087819f042a209c1a44009800a001c01980e4800b0014232800780020592002c0010012045c06d80bd017e) (ReplayFast.packedGroup 1 0x40bd8063000e11940028149000e0094000818d02a2039400186a702c211740c78009032a3bcc09c88ad03820e940b68019077a002c28e815c8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307655 : (runProg 6 (evenMask 217) (s2307655,get4 s2307655 0) p2307655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h59 h64 h89 h93 h112
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2307655 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u70 Z1095 70),Z4037,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1920 6),Z2650⟩,⟨⟨(R u71 Z312 71),Z3718,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1383,Z4122,Z1383,Z1383⟩,(R Z2143 u58 58),Z2754⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3882,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u64 Z1596 64),Z2299,Z2853⟩,⟨⟨Z858,Z3966,Z858,Z858⟩,Z1775,(R u112 Z2465 112),(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1139 71),(R Z4056 u90 90),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1971 7),Z2666⟩,⟨⟨Z421,Z3776,Z421,Z421⟩,⟨Z1421,Z4147,Z1421,Z1421⟩,(R Z2194 u59 59),Z2783⟩,⟨⟨(R u70 Z667 70),(R Z3910 u91 91),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u1 Z1647 1),Z2346,Z2892⟩,⟨⟨Z916,Z3982,Z916,Z916⟩,Z1808,(R u57 Z2496 57),(R u64 Z3271 64)⟩⟩,⟨⟨⟨Z188,Z3574,Z188,Z188⟩,⟨Z1191,(R Z4074 u91 91),Z1191,Z1191⟩,Z2017,Z2686⟩,⟨⟨Z480,Z3805,Z480,Z480⟩,⟨Z1492,Z4163,Z1492,Z1492⟩,Z2232,Z2803⟩,⟨⟨(R u71 Z714 71),Z3930,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1704,(R u112 Z2371 112),Z3052⟩,⟨⟨Z982,Z4002,Z982,Z982⟩,Z1837,(R Z2565 u58 58),Z3333⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3652,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4104,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u57 Z2080 57),Z2706⟩,⟨⟨Z551,Z3859,Z551,Z551⟩,Z1541,(R u112 Z2260 112),Z2833⟩,⟨⟨(R u112 Z772 112),Z3946,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1741,(R u112 Z2412 112),Z3158⟩,⟨⟨Z1034,Z4019,Z1034,Z1034⟩,Z1879,(R Z2616 u59 59),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3470,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1103 70),Z4042,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3724,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1387,Z4127,Z1387,Z1387⟩,Z2161,Z2760⟩,⟨⟨(R u93 Z622 93),Z3897,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1619,Z2311,Z2857⟩,⟨⟨Z868,Z3970,Z868,Z868⟩,Z1783,(R u112 Z2472 112),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3540,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1148 71),(R Z4060 u90 90),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1978 7),Z2674⟩,⟨⟨Z433,Z3783,Z433,Z433⟩,⟨(R u93 (R u89 Z1455 89) 93),Z4151,(R u93 (R u89 Z1455 89) 93),(R u93 (R u89 Z1455 89) 93)⟩,Z2205,Z2787⟩,⟨⟨(R u70 Z676 70),Z3916,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1656 1),(R u112 Z2357 112),Z2901⟩,⟨⟨(R (R Z948 u81 81) u91 91),(R Z3986 u91 91),(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1815,(R u57 Z2503 57),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3579,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1198,Z4091,Z1198,Z1198⟩,(R u112 Z2045 112),Z2690⟩,⟨⟨Z490,Z3826,Z490,Z490⟩,⟨Z1500,Z4167,Z1500,Z1500⟩,Z2239,Z2807⟩,⟨⟨(R u71 Z723 71),Z3934,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1715,Z2382,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z994,Z4006,Z994,Z994⟩,Z1846,Z2583,Z3341⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3660,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4109,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2118,Z2724⟩,⟨⟨Z559,Z3863,Z559,Z559⟩,(R u93 Z1562 93),Z2264,Z2837⟩,⟨⟨(R u112 Z781 112),(R Z3950 u91 91),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1745,(R u112 Z2416 112),(R u64 Z3174 64)⟩,⟨⟨Z1057,Z4023,Z1057,Z1057⟩,Z1886,(R Z2620 u59 59),Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u7 Z1118 7),Z4046,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1944 70),Z2658⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3738,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1391,Z4131,Z1391,Z1391⟩,(R (R Z2167 u105 105) u122 122),Z2765⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1627,(R (R Z2325 u105 105) u125 125),(R u64 Z2867 64)⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3974,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1794,(R (R u112 Z2482 112) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1155 71),(R Z4065 u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1997 71),Z2678⟩,⟨⟨Z443,Z3789,Z443,Z443⟩,⟨(R u93 (R u89 Z1460 89) 93),Z4155,(R u93 (R u89 Z1460 89) 93),(R u93 (R u89 Z1460 89) 93)⟩,(R (R Z2220 u105 105) u123 123),Z2792⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R u65 Z1679 65),Z2361,Z2908⟩,⟨⟨Z967,Z3992,Z967,Z967⟩,Z1822,Z2545,Z3319⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3610,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1207,Z4096,Z1207,Z1207⟩,(R u112 Z2054 112),Z2694⟩,⟨⟨Z507,Z3833,Z507,Z507⟩,(R u93 Z1511 93),Z2252,Z2813⟩,⟨⟨(R u71 Z730 71),Z3938,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1722,Z2396,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z1000,Z4010,Z1000,Z1000⟩,Z1850,(R Z2590 u113 113),Z3359⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1375,Z4113,Z1375,Z1375⟩,Z2124,Z2736⟩,⟨⟨Z574,Z3873,Z574,Z574⟩,Z1570,(R u112 Z2268 112),Z2841⟩,⟨⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1751,Z2421,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u6 Z1071 6),Z4028,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1895,(R (R Z2642 u113 113) u123 123),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3512,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1127 7),(R Z4051 u90 90),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1950 70),Z2662⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1395,Z4136,Z1395,Z1395⟩,Z2179,Z2777⟩,⟨⟨(R u6 Z651 6),Z3906,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1637 u128 128),Z2329,Z2886⟩,⟨⟨Z903,Z3978,Z903,Z903⟩,Z1798,(R (R u112 Z2486 112) u128 128),(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z162,Z3568,Z162,Z162⟩,⟨Z1164,(R Z4070 u91 91),Z1164,Z1164⟩,(R u71 Z2003 71),Z2682⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3795,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨(R u93 Z1468 93),Z4159,(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2225,Z2797⟩,⟨⟨(R u7 Z701 7),Z3926,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1696,(R u112 Z2366 112),(R u57 Z2923 57)⟩,⟨⟨Z975,Z3996,Z975,Z975⟩,Z1826,Z2557,Z3325⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3641,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1215,Z4100,Z1215,Z1215⟩,(R u57 Z2072 57),Z2698⟩,⟨⟨Z527,Z3840,Z527,Z527⟩,Z1523,(R u112 Z2256 112),Z2820⟩,⟨⟨Z751,Z3942,Z751,Z751⟩,Z1730,(R Z2406 u48 48),(R u57 Z3111 57)⟩,⟨⟨Z1004,Z4014,Z1004,Z1004⟩,Z1866,Z2597,Z3376⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3712,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1379,Z4118,Z1379,Z1379⟩,(R Z2138 u58 58),(R Z2750 u125 125)⟩,⟨⟨Z578,Z3877,Z578,Z578⟩,Z1587,Z2278,Z2846⟩,⟨⟨Z847,Z3960,Z847,Z847⟩,Z1763,Z2427,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z1086 70),(R Z4032 u90 90),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1904 u69 69),(R (R Z2646 u113 113) u123 123),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1099 70),Z4038,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1384,Z4123,Z1384,Z1384⟩,Z2154,Z2755⟩,⟨⟨(R u93 Z609 93),Z3883,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1614,Z2301,Z2854⟩,⟨⟨Z860,Z3967,Z860,Z860⟩,Z1777,(R u112 Z2466 112),(R u64 Z3221 64)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R u71 Z1142 71),(R Z4057 u90 90),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1973 7),Z2667⟩,⟨⟨Z424,Z3778,Z424,Z424⟩,⟨(R (R Z1422 u90 90) u91 91),Z4148,(R (R Z1422 u90 90) u91 91),(R (R Z1422 u90 90) u91 91)⟩,(R Z2195 u59 59),Z2784⟩,⟨⟨(R u70 Z668 70),Z3913,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u1 Z1649 1),Z2348,Z2895⟩,⟨⟨Z919,(R Z3983 u90 90),Z919,Z919⟩,Z1809,(R u57 Z2497 57),(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z189,Z3575,Z189,Z189⟩,⟨Z1193,(R Z4075 u91 91),Z1193,Z1193⟩,(R Z2035 u48 48),Z2687⟩,⟨⟨Z481,Z3806,Z481,Z481⟩,⟨Z1493,Z4164,Z1493,Z1493⟩,Z2233,Z2804⟩,⟨⟨(R u71 Z717 71),Z3931,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1705,Z2372,(R u64 Z3069 64)⟩,⟨⟨Z988,Z4003,Z988,Z988⟩,Z1839,(R Z2566 u58 58),Z3335⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3653,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4106,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u57 Z2081 57),Z2721⟩,⟨⟨Z552,Z3860,Z552,Z552⟩,Z1552,(R u112 Z2261 112),Z2834⟩,⟨⟨(R u112 Z775 112),(R Z3947 u90 90),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1742,(R u112 Z2413 112),(R u64 Z3160 64)⟩,⟨⟨(R u93 Z1039 93),Z4020,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1880,Z2617,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z4043,Z1105,Z1105⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3733,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1388,Z4128,Z1388,Z1388⟩,(R (R Z2164 u105 105) u122 122),Z2761⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3898,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1621,Z2317,Z2858⟩,⟨⟨Z884,Z3971,Z884,Z884⟩,Z1784,(R u112 Z2474 112),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1150 71),(R Z4061 u90 90),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1991 71),Z2675⟩,⟨⟨Z434,Z3784,Z434,Z434⟩,⟨(R u93 Z1456 93),Z4152,(R u93 Z1456 93),(R u93 Z1456 93)⟩,Z2214,Z2788⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1659 1),(R u112 Z2358 112),Z2904⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3989,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1817,(R u57 Z2505 57),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3598,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1200,Z4092,Z1200,Z1200⟩,(R u112 Z2048 112),Z2691⟩,⟨⟨Z493,Z3827,Z493,Z493⟩,(R Z1505 u29 29),Z2243,Z2808⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1716,Z2393,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z996,Z4007,Z996,Z996⟩,Z1847,Z2586,Z3351⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4110,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2119,Z2726⟩,⟨⟨Z563,Z3864,Z563,Z563⟩,(R u93 Z1563 93),Z2265,Z2838⟩,⟨⟨(R u112 Z784 112),Z3953,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1746,(R u112 Z2418 112),Z3178⟩,⟨⟨(R u6 Z1060 6),Z4025,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1889,Z2626,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3508,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1120 7),Z4047,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1946 70),Z2659⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3739,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1392,Z4133,Z1392,Z1392⟩,(R (R Z2168 u105 105) u122 122),Z2766⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1634,(R Z2326 u125 125),(R u64 Z2868 64)⟩,⟨⟨Z898,Z3975,Z898,Z898⟩,Z1795,(R u112 Z2483 112),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1156 71),(R Z4066 u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1999 71),Z2679⟩,⟨⟨Z460,Z3791,Z460,Z460⟩,⟨(R u93 Z1462 93),Z4156,(R u93 Z1462 93),(R u93 Z1462 93)⟩,(R Z2221 u123 123),Z2793⟩,⟨⟨(R u7 Z691 7),Z3921,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1687 u105 105) u113 113),Z2362,(R Z2909 u128 128)⟩,⟨⟨Z972,Z3993,Z972,Z972⟩,Z1823,Z2547,Z3320⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3613,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1210,Z4097,Z1210,Z1210⟩,Z2060,Z2695⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3835,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R u93 Z1516 93),Z2253,Z2817⟩,⟨⟨(R u71 Z732 71),Z3939,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1724,Z2398,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z1001,Z4011,Z1001,Z1001⟩,Z1851,(R (R Z2591 u113 113) u122 122),Z3372⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3707,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1376,Z4114,Z1376,Z1376⟩,Z2126,Z2742⟩,⟨⟨Z575,Z3874,Z575,Z575⟩,(R u93 Z1575 93),Z2269,Z2843⟩,⟨⟨(R u1 Z804 1),Z3957,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1752,Z2422,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1900 u69 69),(R Z2643 u113 113),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3514,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1129 7),(R Z4052 u90 90),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1951 70),Z2663⟩,⟨⟨(R u1 Z373 1),Z3757,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1418,Z4137,Z1418,Z1418⟩,Z2185,Z2780⟩,⟨⟨(R u6 Z653 6),(R Z3907 u90 90),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1638 u128 128),Z2334,Z2888⟩,⟨⟨Z905,Z3979,Z905,Z905⟩,Z1799,(R (R u112 Z2487 112) u128 128),(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z163,Z3569,Z163,Z163⟩,⟨Z1174,(R Z4071 u91 91),Z1174,Z1174⟩,(R u71 Z2004 71),Z2683⟩,⟨⟨Z474,Z3799,Z474,Z474⟩,⟨(R u93 (R u89 Z1471 89) 93),Z4160,(R u93 (R u89 Z1471 89) 93),(R u93 (R u89 Z1471 89) 93)⟩,Z2226,Z2800⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1698,(R u112 Z2367 112),(R u57 Z2924 57)⟩,⟨⟨Z976,Z3997,Z976,Z976⟩,Z1827,Z2560,Z3327⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3644,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1290 u25 25),Z4101,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u57 Z2074 57),Z2700⟩,⟨⟨Z529,Z3841,Z529,Z529⟩,Z1534,Z2257,Z2821⟩,⟨⟨(R Z763 u48 48),Z3943,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1731,(R u112 Z2409 112),(R u57 Z3116 57)⟩,⟨⟨Z1008,Z4015,Z1008,Z1008⟩,Z1869,Z2604,Z3378⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3713,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1380,Z4119,Z1380,Z1380⟩,(R Z2140 u58 58),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z579,Z3878,Z579,Z579⟩,Z1589,Z2279,Z2847⟩,⟨⟨Z849,Z3961,Z849,Z849⟩,Z1768,Z2434,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u70 Z1089 70),(R Z4033 u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1912 6),Z2647,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1100 70),Z4039,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1924 6),Z2652⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3721,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1385,Z4125,Z1385,Z1385⟩,Z2156,Z2758⟩,⟨⟨Z610,Z3884,Z610,Z610⟩,Z1615,Z2302,Z2855⟩,⟨⟨Z863,Z3968,Z863,Z863⟩,Z1778,(R u112 Z2468 112),Z3226⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1144 71),(R Z4058 u90 90),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),Z2668⟩,⟨⟨Z425,Z3780,Z425,Z425⟩,⟨(R (R Z1424 u90 90) u91 91),Z4149,(R (R Z1424 u90 90) u91 91),(R (R Z1424 u90 90) u91 91)⟩,(R Z2196 u59 59),Z2785⟩,⟨⟨(R u70 Z670 70),Z3914,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1650 1),(R Z2353 u48 48),Z2897⟩,⟨⟨Z931,(R Z3984 u90 90),Z931,Z931⟩,Z1810,(R u57 Z2499 57),(R u64 Z3275 64)⟩⟩,⟨⟨⟨Z190,Z3577,Z190,Z190⟩,⟨Z1194,(R Z4076 u91 91),Z1194,Z1194⟩,(R u112 Z2042 112),Z2688⟩,⟨⟨Z484,Z3817,Z484,Z484⟩,⟨Z1494,Z4165,Z1494,Z1494⟩,Z2237,Z2805⟩,⟨⟨(R u71 Z720 71),Z3932,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1707,Z2374,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z990,Z4004,Z990,Z990⟩,Z1840,(R Z2567 u58 58),Z3337⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3656,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1328,Z4107,Z1328,Z1328⟩,(R u57 Z2083 57),Z2722⟩,⟨⟨Z553,Z3861,Z553,Z553⟩,Z1553,(R u112 Z2262 112),Z2835⟩,⟨⟨Z777,(R Z3948 u90 90),Z777,Z777⟩,Z1743,(R u112 Z2414 112),(R u64 Z3172 64)⟩,⟨⟨(R u93 Z1045 93),Z4021,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1883,(R Z2618 u59 59),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z4044,Z1110,Z1110⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3735,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1389,Z4129,Z1389,Z1389⟩,(R Z2165 u105 105),Z2762⟩,⟨⟨Z633,Z3899,Z633,Z633⟩,Z1624,(R (R Z2323 u105 105) u125 125),Z2859⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3972,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1786,(R u112 Z2476 112),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1152 71),(R Z4062 u90 90),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1993 71),Z2676⟩,⟨⟨Z437,Z3786,Z437,Z437⟩,⟨(R u93 Z1457 93),Z4153,(R u93 Z1457 93),(R u93 Z1457 93)⟩,(R (R Z2217 u105 105) u123 123),Z2790⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1670 65),(R u112 Z2359 112),(R Z2906 u128 128)⟩,⟨⟨Z951,Z3990,Z951,Z951⟩,Z1820,(R u57 Z2506 57),Z3317⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3602,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1202,Z4093,Z1202,Z1202⟩,Z2049,Z2692⟩,⟨⟨Z495,Z3828,Z495,Z495⟩,(R u93 Z1509 93),(R u112 Z2250 112),Z2811⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1720,Z2394,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z998,Z4008,Z998,Z998⟩,Z1848,(R (R Z2588 u113 113) u122 122),Z3352⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3668,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4111,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2121,Z2729⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,(R u93 Z1564 93),(R u112 Z2266 112),Z2839⟩,⟨⟨Z786,Z3954,Z786,Z786⟩,Z1748,Z2419,(R Z3183 u58 58)⟩,⟨⟨(R u6 Z1063 6),Z4026,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1890,Z2639,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3509,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1122 7),(R (R Z4048 u90 90) u91 91),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1947 70),Z2660⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3743,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1393,Z4134,Z1393,Z1393⟩,(R Z2169 u122 122),Z2770⟩,⟨⟨(R u6 Z648 6),Z3904,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1635 u128 128),(R (R Z2327 u105 105) u125 125),(R u64 Z2874 64)⟩,⟨⟨Z900,Z3976,Z900,Z900⟩,Z1796,(R (R u112 Z2484 112) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z1158,(R Z4067 u91 91),Z1158,Z1158⟩,(R u71 Z2000 71),Z2680⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3792,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨(R u93 (R u89 Z1465 89) 93),Z4157,(R u93 (R u89 Z1465 89) 93),(R u93 (R u89 Z1465 89) 93)⟩,(R (R Z2222 u105 105) u123 123),Z2794⟩,⟨⟨(R u7 Z694 7),Z3922,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1693,Z2363,(R Z2910 u128 128)⟩,⟨⟨Z973,Z3994,Z973,Z973⟩,Z1824,Z2548,Z3321⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3620,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1212,Z4098,Z1212,Z1212⟩,(R u57 Z2067 57),Z2696⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3837,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R u93 Z1517 93),(R u112 Z2254 112),Z2818⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,Z1725,Z2399,(R u57 Z3106 57)⟩,⟨⟨Z1002,Z4012,Z1002,Z1002⟩,Z1852,(R (R Z2592 u113 113) u122 122),Z3373⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3708,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1377,Z4116,Z1377,Z1377⟩,Z2132,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z576,Z3875,Z576,Z576⟩,(R u93 Z1576 93),Z2273,Z2844⟩,⟨⟨(R u1 Z808 1),Z3958,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1754,Z2424,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u6 Z1076 6),Z4030,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3515,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1130 7),(R Z4053 u90 90),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1952,Z2664⟩,⟨⟨(R u1 Z383 1),Z3763,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1419,Z4138,Z1419,Z1419⟩,(R Z2191 u59 59),Z2781⟩,⟨⟨(R u70 Z661 70),(R Z3908 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1639 u128 128),Z2335,Z2889⟩,⟨⟨Z907,Z3980,Z907,Z907⟩,Z1802,(R u57 Z2490 57),(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z164,Z3570,Z164,Z164⟩,⟨Z1181,(R Z4072 u91 91),Z1181,Z1181⟩,Z2005,Z2684⟩,⟨⟨Z477,Z3801,Z477,Z477⟩,⟨(R (R u93 Z1478 93) u125 125),Z4161,(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩,Z2227,Z2801⟩,⟨⟨(R u7 Z704 7),Z3928,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1699,(R u112 Z2368 112),(R u57 Z2926 57)⟩,⟨⟨Z977,Z3998,Z977,Z977⟩,Z1828,(R Z2562 u58 58),Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3645,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4102,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u57 Z2076 57),Z2701⟩,⟨⟨Z537,Z3854,Z537,Z537⟩,Z1539,Z2258,Z2823⟩,⟨⟨Z766,Z3944,Z766,Z766⟩,Z1733,(R u112 Z2410 112),(R u57 Z3117 57)⟩,⟨⟨(R (R Z1025 u5 5) u29 29),(R Z4016 u90 90),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R Z1874 u5 5),Z2610,Z3380⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3715,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1381,Z4120,Z1381,Z1381⟩,(R Z2141 u58 58),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z580,Z3880,Z580,Z580⟩,Z1590,Z2287,Z2849⟩,⟨⟨Z854,Z3962,Z854,Z854⟩,Z1769,(R u112 Z2462 112),Z3211⟩,⟨⟨(R u70 Z1091 70),Z4035,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1915 6),Z2648,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1102 70),Z4041,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1925 6),Z2653⟩,⟨⟨Z315,Z3722,Z315,Z315⟩,⟨Z1386,Z4126,Z1386,Z1386⟩,Z2158,Z2759⟩,⟨⟨(R u93 Z616 93),Z3896,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1618,Z2304,Z2856⟩,⟨⟨Z866,Z3969,Z866,Z866⟩,Z1780,(R u112 Z2470 112),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3525,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1146 71),(R Z4059 u90 90),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1977 7),Z2672⟩,⟨⟨Z431,Z3782,Z431,Z431⟩,⟨(R (R Z1425 u90 90) u91 91),Z4150,(R (R Z1425 u90 90) u91 91),(R (R Z1425 u90 90) u91 91)⟩,Z2201,Z2786⟩,⟨⟨(R u70 Z674 70),Z3915,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1653 1),(R u112 Z2356 112),Z2898⟩,⟨⟨(R (R Z945 u81 81) u91 91),(R Z3985 u91 91),(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1814,(R u57 Z2502 57),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3578,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1196,Z4090,Z1196,Z1196⟩,Z2043,Z2689⟩,⟨⟨Z486,Z3823,Z486,Z486⟩,⟨Z1499,Z4166,Z1499,Z1499⟩,Z2238,Z2806⟩,⟨⟨(R u71 Z721 71),Z3933,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1710,Z2380,Z3098⟩,⟨⟨Z992,Z4005,Z992,Z992⟩,Z1842,Z2579,Z3339⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3658,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1339,Z4108,Z1339,Z1339⟩,Z2117,Z2723⟩,⟨⟨Z556,Z3862,Z556,Z556⟩,(R Z1558 u29 29),Z2263,Z2836⟩,⟨⟨(R u112 Z778 112),(R Z3949 u91 91),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1744,(R u112 Z2415 112),(R u64 Z3173 64)⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4022,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1884,(R Z2619 u59 59),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3495,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u7 Z1116 7),Z4045,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1941 70),Z2657⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3737,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1390,Z4130,Z1390,Z1390⟩,(R (R Z2166 u105 105) u122 122),Z2764⟩,⟨⟨(R u6 Z638 6),Z3900,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1625,(R Z2324 u105 105),(R u64 Z2861 64)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3973,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1789,(R u112 Z2479 112),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1153 71),(R Z4064 u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1994 71),Z2677⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,⟨(R u93 (R u89 Z1459 89) 93),Z4154,(R u93 (R u89 Z1459 89) 93),(R u93 (R u89 Z1459 89) 93)⟩,(R (R Z2219 u105 105) u123 123),Z2791⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,(R u65 Z1673 65),Z2360,(R Z2907 u128 128)⟩,⟨⟨Z959,Z3991,Z959,Z959⟩,Z1821,Z2541,Z3318⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3609,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1204,Z4095,Z1204,Z1204⟩,(R u112 Z2051 112),Z2693⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,(R u93 Z1510 93),Z2251,Z2812⟩,⟨⟨(R u71 Z729 71),Z3937,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1721,Z2395,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z999,Z4009,Z999,Z999⟩,Z1849,(R (R Z2589 u113 113) u122 122),Z3353⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3670,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1347 u59 59),Z4112,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2122,Z2730⟩,⟨⟨Z570,Z3868,Z570,Z570⟩,Z1569,(R u112 Z2267 112),Z2840⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1749,Z2420,Z3204⟩,⟨⟨(R u6 Z1065 6),Z4027,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1892,(R (R Z2641 u113 113) u123 123),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3510,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1124 7),(R Z4050 u90 90),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1949 70),Z2661⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3749,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1394,Z4135,Z1394,Z1394⟩,Z2170,Z2771⟩,⟨⟨(R u6 Z650 6),Z3905,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1636 u128 128),(R (R Z2328 u105 105) u125 125),Z2882⟩,⟨⟨Z902,Z3977,Z902,Z902⟩,Z1797,(R (R u112 Z2485 112) u128 128),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z1163,(R Z4068 u91 91),Z1163,Z1163⟩,(R u71 Z2002 71),Z2681⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3793,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,⟨(R u93 (R u89 Z1466 89) 93),Z4158,(R u93 (R u89 Z1466 89) 93),(R u93 (R u89 Z1466 89) 93)⟩,Z2223,Z2796⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1695,Z2365,(R Z2911 u128 128)⟩,⟨⟨Z974,Z3995,Z974,Z974⟩,Z1825,Z2551,Z3323⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3632,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1214,Z4099,Z1214,Z1214⟩,(R u57 Z2070 57),Z2697⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3839,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,Z1522,(R u112 Z2255 112),Z2819⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1727,Z2401,(R u57 Z3110 57)⟩,⟨⟨Z1003,Z4013,Z1003,Z1003⟩,Z1860,Z2594,Z3375⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3710,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1378,Z4117,Z1378,Z1378⟩,Z2135,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z577,Z3876,Z577,Z577⟩,(R Z1585 u91 91),Z2276,Z2845⟩,⟨⟨Z845,Z3959,Z845,Z845⟩,Z1760,Z2425,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u6 Z1077 6),Z4031,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1902 u69 69),(R Z2645 u123 123),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1132,(R Z4054 u90 90),Z1132,Z1132⟩,Z1958,Z2665⟩,⟨⟨(R Z391 u25 25),Z3775,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨Z1420,Z4139,Z1420,Z1420⟩,(R Z2193 u59 59),Z2782⟩,⟨⟨(R u70 Z664 70),(R Z3909 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u1 Z1644 1),Z2336,Z2891⟩,⟨⟨Z913,Z3981,Z913,Z913⟩,Z1803,(R u57 Z2493 57),(R u64 Z3269 64)⟩⟩,⟨⟨⟨Z187,Z3572,Z187,Z187⟩,⟨Z1187,(R Z4073 u91 91),Z1187,Z1187⟩,Z2011,Z2685⟩,⟨⟨Z478,Z3803,Z478,Z478⟩,⟨Z1481,Z4162,Z1481,Z1481⟩,Z2231,Z2802⟩,⟨⟨(R u7 Z706 7),Z3929,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1701,(R u112 Z2369 112),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z979,Z4001,Z979,Z979⟩,Z1834,(R Z2563 u58 58),Z3331⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3651,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4103,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u57 Z2078 57),Z2703⟩,⟨⟨Z550,Z3858,Z550,Z550⟩,Z1540,Z2259,Z2824⟩,⟨⟨Z771,Z3945,Z771,Z771⟩,Z1736,(R u112 Z2411 112),(R u57 Z3122 57)⟩,⟨⟨(R u93 Z1032 93),(R Z4017 u91 91),(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R Z1875 u5 5),(R Z2615 u59 59),Z3382⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1382,Z4121,Z1382,Z1382⟩,(R Z2142 u58 58),Z2753⟩,⟨⟨Z584,Z3881,Z584,Z584⟩,(R u64 Z1591 64),Z2297,Z2850⟩,⟨⟨Z856,Z3965,Z856,Z856⟩,Z1774,(R u112 Z2463 112),(R u64 Z3219 64)⟩,⟨⟨(R u70 Z1093 70),Z4036,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1918 6),Z2649,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307655 ok2307655)
