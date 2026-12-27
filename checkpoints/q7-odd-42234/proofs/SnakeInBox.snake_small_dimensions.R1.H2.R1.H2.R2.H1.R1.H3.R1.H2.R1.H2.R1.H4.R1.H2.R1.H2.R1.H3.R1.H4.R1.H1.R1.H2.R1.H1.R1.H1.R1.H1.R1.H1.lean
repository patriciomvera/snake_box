import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1217555 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 131407411765419) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 3309867) (lf 127005338443943) (lf 127005338443943)) (node (lf 7121298999747529801888) (lf 139653412798566) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1777753)) (node (node (lf 954848893111279762) (lf 140203907735787) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719399) (lf 3391835) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 68725718556701)) (node (node (lf 120407060603027) (lf 15168323762) (lf 120407060603027) (lf 120407060603027)) (node (lf 93091568025196665124454420) (lf 98966247473176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6241787981) (lf 53332690051105)) (node (node (lf 123708011454621) (lf 70926889525313) (lf 123708011454621) (lf 123708011454621)) (node (lf 12416524441) (lf 1884262) (lf 12416524441) (lf 12416524441)) (lf 6107619411) (lf 1062977070778040484))) (node (node (node (lf 147339658756124) (lf 68727060930661) (lf 147339658756124) (lf 147339658756124)) (node (lf 89464347826474012186542088) (lf 3277117) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161600707) (lf 15101272279)) (node (node (lf 100615582834835) (lf 9372026984762366017710) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 3506533) (lf 16040583343) (lf 16040583343)) (lf 57729796874249) (lf 139103322218653)) (node (node (lf 12684861595) (lf 1769656) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 123710025113761)) (node (node (lf 12013838499) (lf 3383707) (lf 12013838499) (lf 12013838499)) (node (lf 139101174472877) (lf 116561655005256) (lf 139101174472877) (lf 139101174472877)) (lf 46734814781461) (lf 131407277777095))) (node (node (node (lf 3422773267) (lf 139104127639725) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034107016) (lf 3227973) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512800755778) (lf 52233044189211)) (node (node (lf 13745439023113) (lf 132507192074449) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 3408241) (lf 132503030849705) (lf 132503030849705)) (lf 119310502109321) (lf 53332690001951)) (node (node (lf 6375596059) (lf 114852675792889672658288700) (lf 6375596059) (lf 6375596059)) (node (lf 855785096552530070) (lf 105565196386356) (lf 855785096552530070) (lf 855785096552530070)) (lf 14966972619) (lf 6913024067)) (node (node (lf 10773132750418941878306) (lf 3424531) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 69823216672799) (lf 131955623329876) (lf 69823216672799) (lf 69823216672799)) (lf 990910679573217476) (lf 57731273269289))) (node (node (node (lf 29139004497941) (lf 69826572574827) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 3211601) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 999919527894007962)) (node (node (lf 119307817394325) (lf 958547) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691405331) (lf 3219847) (lf 3691405331) (lf 3691405331)) (lf 12175328519692063703115) (lf 140202833862863)) (node (node (lf 35736342749209) (lf 115457138711704186097745982) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974313) (lf 117659958689846) (lf 101717107974313) (lf 101717107974313)) (lf 123709085573325) (lf 59930162274341)) (node (node (lf 1026919682631073957) (lf 3277083) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 35738356260913) (lf 138553095848026) (lf 35738356260913) (lf 35738356260913)) (lf 103367511432038389123694614) (lf 132506789388457)))) (node (node (node (node (lf 1597603) (lf 1062978719843958954) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 3424565) (lf 127005875298467) (lf 127005875298467)) (node (lf 869299194036617376) (lf 138554572243056) (lf 869299194036617376) (lf 869299194036617376)) (lf 53332287348809)) (node (node (lf 1237015) (lf 132507192058063) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 3318163) (lf 4228243495) (lf 4228243495)) (lf 1035941177416278210) (lf 123709890977997)) (node (node (lf 1286173) (lf 7852564565) (lf 1286173) (lf 1286173)) (node (lf 101716973740181) (lf 109961363914776) (lf 101716973740181) (lf 101716973740181)) (lf 7315628109) (lf 53332555735073)) (node (node (lf 1008911880453079196) (lf 3187075) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738221977629) (lf 2080894) (lf 35738221977629) (lf 35738221977629)) (lf 6107586579) (lf 1892455))) (node (node (node (lf 13691617436) (lf 68727060930605) (lf 13691617436) (lf 13691617436)) (node (lf 101716168335525) (lf 3277119) (lf 101716168335525) (lf 101716168335525)) (lf 8338874188302428700867) (lf 15101272277)) (node (node (lf 118209782161559) (lf 9372022478413690945710) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 3424615) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527527676485861384) (lf 8265136760400524181660)) (node (node (lf 14832378013) (lf 8523849851) (lf 14832378013) (lf 14832378013)) (node (lf 93696104703966975552176150) (lf 116559507521576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7449747535) (lf 1013431976714764496)) (node (node (lf 15235080355) (lf 3178765) (lf 15235080355) (lf 15235080355)) (node (lf 864795044384964764) (lf 125357748158536) (lf 864795044384964764) (lf 864795044384964764)) (lf 102762974726248130400632852) (lf 131407143297191))) (node (node (node (lf 12013707411) (lf 139104396091597) (lf 12013707411) (lf 12013707411)) (node (lf 129204361732267) (lf 3227975) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 122610379350227)) (node (node (lf 84628054252200188107210772) (lf 132507057856689) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607917) (lf 3506545) (lf 132504104607917) (lf 132504104607917)) (lf 7969930299079227113608) (lf 69825364451415)) (node (node (lf 10805829787) (lf 139104127525053) (lf 10805829787) (lf 10805829787)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (lf 16040845519) (lf 15504023779)) (node (node (lf 125905424130211) (lf 3227927) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691372703) (lf 123159664394326) (lf 106115691372703) (lf 106115691372703)) (lf 990910679573102740) (lf 62129453998121))) (node (node (node (lf 10182981059645553156114) (lf 62129856897071) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11611234469) (lf 3391829) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 68725987057755)) (node (node (lf 119307817394313) (lf 974931) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282388643) (lf 3441021) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 122610245099679)) (node (node (lf 53328528777241) (lf 17114710238) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526455) (lf 126456051843126) (lf 12953526455) (lf 12953526455)) (lf 132505178579145) (lf 107598678058756990325784612)) (node (node (lf 30239724216359) (lf 3178789) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788228421268288241712) (lf 128657893703776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 122610110881991) (lf 16175145161)))) (node (node (node (node (lf 145138219417609) (lf 68727060930667) (lf 145138219417609) (lf 145138219417609)) (node (lf 1035927981128999074) (lf 3359031) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5033730115) (lf 53332287332377)) (node (node (lf 47830836387863) (lf 140203773485287) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 3473761) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 139103053766869)) (node (node (lf 2214830101) (lf 8523800663) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 123155503644696) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 106390194929471084095537184)) (node (node (lf 2617548835) (lf 3260675) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 119859653066816) (lf 68723570810925) (lf 68723570810925)) (lf 14295916691) (lf 108203214782563847118798918))) (node (node (node (lf 1695903) (lf 132507057873125) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 3440961) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 14564368537)) (node (node (lf 118209782210711) (lf 111225898279995991999184976) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 3359083) (lf 62126769446957) (lf 62126769446957)) (lf 110514274869385) (lf 9298167940976408625308)) (node (node (lf 8117414157133615939732) (lf 8523833435) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107957927) (lf 125355600674856) (lf 101717107957927) (lf 101717107957927)) (lf 6375989319) (lf 1013431976446263456)) (node (node (lf 1351717) (lf 3293453) (lf 1351717) (lf 1351717)) (node (lf 1135011022027194524) (lf 138551887888456) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 119311307530437) (lf 1071984270166769830))) (node (node (node (lf 14161207443) (lf 9298240007368016167116) (lf 14161207443) (lf 14161207443)) (node (lf 128654538801323) (lf 3424585) (lf 128654538801323) (lf 128654538801323)) (lf 125907840344261) (lf 122610245066955)) (node (node (lf 88520954929301) (lf 1085498367919587504) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564880044) (lf 3424627) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262142083443753096) (lf 69825364418591)) (node (node (lf 10671579287) (lf 139104060407996) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558569) (lf 128654940913716) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192783) (lf 15772475619)) (node (node (lf 99517413531813) (lf 3408153) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551833775) (lf 131955757547606) (lf 140200551833775) (lf 140200551833775)) (lf 48934106488855) (lf 128108608659625))) (node (node (node (lf 99516339626131) (lf 61030076833871) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 3539285) (lf 12685025453) (lf 12685025453)) (lf 12027664488512367419458) (lf 51133398294557)) (node (node (lf 7969822190145161576584) (lf 1007667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579237) (lf 3359103) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 140202699579551)) (node (node (lf 10625756950164884652056) (lf 140203706269886) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115288703145) (lf 139650191573046) (lf 106115288703145) (lf 106115288703145)) (lf 1080978823360118984) (lf 128108474425541)) (node (node (lf 56628540137507) (lf 3375401) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691421881) (lf 126459138850916) (lf 106115691421881) (lf 106115691421881)) (lf 122609976631447) (lf 1925227)))) (node (node (node (node (lf 11275534473) (lf 59930565189709) (lf 11275534473) (lf 11275534473)) (node (lf 26940786663461) (lf 3506487) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 119311441764553)) (node (node (lf 47832447049751) (lf 140203773485231) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 3375461) (lf 12819226795) (lf 12819226795)) (lf 44535120453641) (lf 123709890928845)) (node (node (lf 6241361941) (lf 7986667575) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571348) (lf 131951596797976) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 123710025212121)) (node (node (lf 3422871587) (lf 3449251) (lf 3422871587) (lf 3422871587)) (node (lf 11658900734476825231388) (lf 128655746220096) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 14698569923) (lf 108203214782563297027211302))) (node (node (node (lf 1543675923) (lf 139104127639781) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 3547567) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 14564270233)) (node (node (lf 963870386419859607) (lf 111225898279994892218925104) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 97318524526761) (lf 3309933) (lf 97318524526761) (lf 97318524526761)) (lf 128106595147913) (lf 69825498701915)) (node (node (lf 4228128799) (lf 70926889492573) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 138549740404776) (lf 101717107859607) (lf 101717107859607)) (lf 14027448519) (lf 7181475939)) (node (node (lf 29140078370853) (lf 3244303) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956087) (lf 123159530176596) (lf 69823350956087) (lf 69823350956087)) (lf 121510599237829) (lf 57731273498697))) (node (node (node (lf 1220629) (lf 9298226494919463764140) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 3162443) (lf 3288703019) (lf 3288703019)) (lf 1026932878649893058) (lf 8191345281055680184474)) (node (node (lf 119307817394327) (lf 1085497268139327664) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421747) (lf 3252619) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 123710025195679)) (node (node (lf 14966579351) (lf 69826438225983) (lf 14966579351) (lf 14966579351)) (node (lf 35737953542169) (lf 1490998) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192777) (lf 15772442787)) (node (node (lf 810742502202319010) (lf 3522841) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1144019871287656606) (lf 125358956118106) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 103367511432038939215151174) (lf 15638257865))) (node (node (node (lf 117108525703317) (lf 69826438291535) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 3473751) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 53332555767837)) (node (node (lf 1270031589472165906) (lf 111830139851395718072385586) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 93089501971846011145191444) (lf 3473791) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1679437) (lf 9371954918371161129118)) (node (node (lf 123705863954585) (lf 70927023743073) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416622761) (lf 1753174) (lf 12416622761) (lf 12416622761)) (lf 5839167571) (lf 130307766132901)) (node (node (lf 96218610196643) (lf 3506473) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691389089) (lf 139653278580836) (lf 106115691389089) (lf 106115691389089)) (lf 999917878962176150) (lf 109412288176132714901618730))))) (node (node (node (node (node (lf 141841429446674) (lf 1071986469458690250) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005875314855) (lf 3211569) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305118384) (lf 131957099724906) (lf 869299194305118384) (lf 869299194305118384)) (lf 53332287348821)) (node (node (lf 954862087250813074) (lf 132507192090831) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228259887) (lf 3440987) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 105180088500219139439820828)) (node (node (lf 120407194820755) (lf 8389566565) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025198314593222676) (lf 100065759117336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315529805) (lf 70925010329633)) (node (node (lf 123708011454617) (lf 70926889394241) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084382990303170461848) (lf 1917034) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5839151171) (lf 1044961022799544484))) (node (node (node (lf 1417373) (lf 62129722662989) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 3309885) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235342531) (lf 14564384969)) (node (node (lf 118207768879251) (lf 8855513644349823500462) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 3539301) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485877828) (lf 139103053717709)) (node (node (lf 14832345243) (lf 15571026104) (lf 14832345243) (lf 14832345243)) (node (lf 34638307581975) (lf 1376296) (lf 34638307581975) (lf 34638307581975)) (lf 5436465227) (lf 123709890961617)) (node (node (lf 15235063971) (lf 3178761) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472861) (lf 117661166649416) (lf 139101174472861) (lf 139101174472861)) (lf 51132995510293) (lf 131407277777063))) (node (node (node (lf 82814444134824463330082835) (lf 139104396091621) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1342097980676988962) (lf 3342661) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 11953940565911115702338) (lf 104576584825608357357961290)) (node (node (lf 31338296188951) (lf 132507192074417) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607919) (lf 3441009) (lf 132504104607919) (lf 132504104607919)) (lf 128106595131529) (lf 69825498701903)) (node (node (lf 4228112407) (lf 114852675792889672121417788) (lf 4228112407) (lf 4228112407)) (node (lf 828762948696850582) (lf 109963242962996) (lf 828762948696850582) (lf 828762948696850582)) (lf 16040714443) (lf 6913024035)) (node (node (lf 10773348923201055662114) (lf 3522835) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 11732417495893667069982) (lf 138552693194836) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 990910679573217428) (lf 62129454227529))) (node (node (node (lf 46731190542357) (lf 62129856929839) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 3260753) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 1810525)) (node (node (lf 119307280490633) (lf 958515) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282405043) (lf 3375485) (lf 12282405043) (lf 12282405043)) (lf 120410416455883) (lf 140202833862815)) (node (node (lf 53328528793625) (lf 115457138711701987074490430) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974297) (lf 119858981978166) (lf 101717107974297) (lf 101717107974297)) (lf 132505178595529) (lf 107598678076773038304280644)) (node (node (lf 1368103) (lf 3277089) (lf 1368103) (lf 1368103)) (node (lf 35738356260897) (lf 139652607492186) (lf 35738356260897) (lf 35738356260897)) (lf 122610110882003) (lf 15638241481)))) (node (node (node (node (lf 13020446866) (lf 1071985919098699946) (lf 13020446866) (lf 13020446866)) (node (lf 127005875364007) (lf 3473717) (lf 127005875364007) (lf 127005875364007)) (node (lf 869298094524989600) (lf 139654083887216) (lf 869298094524989600) (lf 869298094524989600)) (lf 53332287348761)) (node (node (lf 30238247673875) (lf 132507192058031) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 3375457) (lf 7449468967) (lf 7449468967)) (lf 1035945575462789314) (lf 139103322218715)) (node (node (lf 2214830107) (lf 7852564533) (lf 2214830107) (lf 2214830107)) (node (lf 103915996995749) (lf 116558433779736) (lf 103915996995749) (lf 103915996995749)) (lf 14027432139) (lf 53332287299617)) (node (node (lf 1008911880453079192) (lf 3195139) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723839311925) (lf 109964048269376) (lf 68723839311925) (lf 68723839311925)) (lf 14430150867) (lf 61029942616163))) (node (node (node (lf 647199) (lf 68726792429645) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 3350935) (lf 101716705222823) (lf 101716705222823)) (lf 1613893) (lf 123709622493337)) (node (node (lf 100615985488019) (lf 1974385) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 3457383) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614661) (lf 9298167940976811344028)) (node (node (lf 12684861589) (lf 8389615723) (lf 12684861589) (lf 12684861589)) (node (lf 93696104730989123407757334) (lf 117659019165736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5302214727) (lf 8302034753247350751392)) (node (node (lf 12013887651) (lf 3195149) (lf 12013887651) (lf 12013887651)) (node (lf 1135012671898681516) (lf 126457259802696) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 102762974708232082422267924) (lf 1071984270166999238))) (node (node (node (lf 14161191059) (lf 139104396091565) (lf 14161191059) (lf 14161191059)) (node (lf 129204227498147) (lf 3342663) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 122610379350219)) (node (node (lf 84628054252196339615170568) (lf 132507057660081) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607913) (lf 3539313) (lf 132504104607913) (lf 132504104607913)) (lf 8560226109437932765320) (lf 69825364451407)) (node (node (lf 10805829783) (lf 16980476124) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (lf 8781650092566125297862) (lf 15772459235)) (node (node (lf 99517413499043) (lf 3277079) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200686117047) (lf 125358687682646) (lf 140200686117047) (lf 140200686117047)) (lf 1761367) (lf 132506789404901))) (node (node (node (lf 10182981059645553180693) (lf 69826572574799) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12684992683) (lf 3424597) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 53332555816989)) (node (node (lf 6789122479188201341064) (lf 974899) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388627) (lf 3473789) (lf 12282388627) (lf 12282388627)) (lf 129206509461699) (lf 140202699612367)) (node (node (lf 53330676293661) (lf 17114710206) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107875993) (lf 128655075131446) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353741) (lf 107598678076771388835266596)) (node (node (lf 56628003282983) (lf 3227941) (lf 56628003282983) (lf 56628003282983)) (node (lf 96718788228421268288241696) (lf 131956428636256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 122610110881943) (lf 16175145129)))) (node (node (node (node (lf 145140366901257) (lf 62129722712141) (lf 145140366901257) (lf 145140366901257)) (node (lf 1035927981531660455) (lf 3408183) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 6644359235) (lf 48933972287513)) (node (node (lf 47832447000599) (lf 131407411994831) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 3490145) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 121510733455517)) (node (node (lf 4093911069) (lf 8523800631) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 125354526933016) (lf 101716973625493) (lf 101716973625493)) (lf 14027432133) (lf 106390194929471084095471648)) (node (node (lf 2885984291) (lf 3326211) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810909) (lf 123158187999296) (lf 68723570810909) (lf 68723570810909)) (lf 14698602707) (lf 108203214782563847118798886))) (node (node (node (lf 1695919) (lf 139104396091627) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 3473729) (lf 128105521160357) (lf 128105521160357)) (lf 55530505150531) (lf 15101272265)) (node (node (lf 819742003801809042) (lf 111225898279995991999184944) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62126769446953) (lf 3391851) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013063) (lf 1826911)) (node (node (lf 1302559) (lf 8255266907) (lf 1302559) (lf 1302559)) (node (lf 101717107957911) (lf 126455112319016) (lf 101717107957911) (lf 101717107957911)) (lf 7449731143) (lf 1013430876934635680)) (node (node (lf 29139809902627) (lf 3326221) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (lf 121510330785989) (lf 1071983720075411622))) (node (node (node (lf 12013756563) (lf 9298240007368016167084) (lf 12013756563) (lf 12013756563)) (node (lf 128654404575394) (lf 3457353) (lf 128654404575394) (lf 128654404575394)) (lf 125908377215173) (lf 122610245001371)) (node (node (lf 101715094462613) (lf 8892402629997261095088) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080969475564880040) (lf 3473779) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1663051) (lf 123710025195735)) (node (node (lf 12819095707) (lf 139104060407996) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558553) (lf 131953475846196) (lf 35737953558553) (lf 35737953558553)) (lf 53331750395977) (lf 15504007363)) (node (node (lf 125905692598437) (lf 3424537) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833759) (lf 138552827412566) (lf 140200551833759) (lf 140200551833759)) (lf 52232641470535) (lf 16175145191))) (node (node (node (lf 117108525670547) (lf 61030076833839) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 3359063) (lf 15906250925) (lf 15906250925)) (lf 12027736546106405347394) (lf 68725718605853)) (node (node (lf 7969822190145161560200) (lf 811091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 3383707) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 9371954918371161194702)) (node (node (lf 106113677910173) (lf 70927023841393) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288703129) (lf 1572928) (lf 106115288703129) (lf 106115288703129)) (lf 1080987069898670284) (lf 128108474425509)) (node (node (lf 56628540203047) (lf 3408169) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691421873) (lf 128658162139236) (lf 106115691421873) (lf 106115691421873)) (lf 118211661586583) (lf 61030211084363)))) (node (node (node (node (lf 13423018121) (lf 59930565189677) (lf 13423018121) (lf 13423018121)) (node (lf 22542605918217) (lf 3522871) (lf 22542605918217) (lf 22542605918217)) (lf 14161584323) (lf 14564384981)) (node (node (lf 10256632915856673923090) (lf 140203773452495) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040452267) (lf 3391845) (lf 16040452267) (lf 16040452267)) (lf 48933703852101) (lf 139103322218709)) (node (node (lf 6241624093) (lf 15638143161) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 138548666662936) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 123710025212065)) (node (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115557138605) (lf 131954281152576) (lf 106115557138605) (lf 106115557138605)) (lf 14698569875) (lf 131407277777123))) (node (node (node (lf 1812111379) (lf 130307900350669) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 3391811) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 8265118743802991411352)) (node (node (lf 963870386419851410) (lf 132507192107241) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106114751783085) (lf 3285391) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013061) (lf 53332690034719)) (node (node (lf 6375612447) (lf 68726792364093) (lf 6375612447) (lf 6375612447)) (node (lf 105015642841239) (lf 139649252048936) (lf 105015642841239) (lf 105015642841239)) (lf 14966989007) (lf 6778806339)) (node (node (lf 55528357437477) (lf 3260687) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823350956079) (lf 125358553464916) (lf 69823350956079) (lf 69823350956079)) (lf 121510599237781) (lf 57731273498665))) (node (node (node (lf 29138736029715) (lf 9298240007367613317292) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 3244363) (lf 3288703013) (lf 3288703013)) (lf 1026937276696404162) (lf 999920078253867162)) (node (node (lf 101715094462601) (lf 974965) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 3449251) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 123710025162959)) (node (node (lf 14966841503) (lf 115457138711704186634747998) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 105565330604086) (lf 31339638497305) (lf 31339638497305)) (lf 12396644407632502292552) (lf 8634112179769926238370)) (node (node (lf 1026915284316102818) (lf 3162395) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019871287591070) (lf 126458467762266) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 103367511432038939215151126) (lf 15638257833))) (node (node (node (lf 117110136316053) (lf 69826438291503) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 3490135) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 68725987057741)) (node (node (lf 1270064574955225115) (lf 1859795) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 93091568025198314593337380) (lf 3506559) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5167996997) (lf 9371954918370892693662)) (node (node (lf 123708011454623) (lf 70927023743041) (lf 123708011454623) (lf 123708011454623)) (node (lf 12416622745) (lf 1785946) (lf 12416622745) (lf 12416622745)) (lf 6107603027) (lf 128108474179749)) (node (node (lf 100616656707747) (lf 3522857) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557171377) (lf 128658296356966) (lf 106115557171377) (lf 106115557171377)) (lf 972895731106496662) (lf 131407546245323))))) (node (node (node (node (node (lf 1335443) (lf 1071986469458690218) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 3375413) (lf 100617059360931) (lf 100617059360931)) (node (lf 869299194305118368) (lf 138554169589866) (lf 869299194305118368) (lf 869299194305118368)) (lf 48934106603593)) (node (node (lf 954862087519248530) (lf 132507192090799) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449485359) (lf 3277149) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 105181121531399715726917660)) (node (node (lf 86871888846994) (lf 8389566549) (lf 86871888846994) (lf 86871888846994)) (node (lf 103916265447603) (lf 1245208) (lf 103916265447603) (lf 103916265447603)) (lf 6241755205) (lf 53332555800657)) (node (node (lf 864779649745649816) (lf 70926084087873) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1548349) (lf 1966192) (lf 1548349) (lf 1548349)) (lf 5839151123) (lf 1062975421309026468))) (node (node (node (lf 1679517) (lf 62129722662957) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 3162431) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161633475) (lf 14564384921)) (node (node (lf 100615985504407) (lf 9372026984762365821102) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 3359079) (lf 1450033) (lf 1450033)) (lf 99135754527523827993837576) (lf 139103053717661)) (node (node (lf 10805813397) (lf 15571026104) (lf 10805813397) (lf 10805813397)) (node (lf 93696104730989123407855654) (lf 105564391079976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5436465223) (lf 123709890961569)) (node (node (lf 11476983971) (lf 3211529) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 119860189937736) (lf 139100905971885) (lf 139100905971885)) (lf 102762974726248130400632900) (lf 131407143526599))) (node (node (node (lf 10134659219) (lf 132507057823949) (lf 10134659219) (lf 10134659219)) (node (lf 1342130966160048171) (lf 3162439) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 117111478853827) (lf 104576584825608357357961242)) (node (node (lf 84626873552489231146975240) (lf 132507191877809) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 3457393) (lf 106114751766697) (lf 106114751766697)) (lf 128107668971721) (lf 69825498701855)) (node (node (lf 6375596055) (lf 114852565098911132447113276) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552431766) (lf 116560312827956) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972615) (lf 7181459523)) (node (node (lf 95119098552483) (lf 3227925) (lf 95119098552483) (lf 95119098552483)) (node (lf 11732696719620923834398) (lf 139652204838996) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 972894631594852500) (lf 62129454227497))) (node (node (node (lf 46732801155093) (lf 69826572574823) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 3342673) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 53332555817045)) (node (node (lf 119309428007061) (lf 1007735) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 3391869) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 122610245099727)) (node (node (lf 53330676293663) (lf 115457101795695841518534718) (lf 53330676293663) (lf 53330676293663)) (node (lf 12416639157) (lf 123157516910646) (lf 12416639157) (lf 12416639157)) (lf 132506252353743) (lf 107598678076773038304280612)) (node (node (lf 30239321546787) (lf 3424547) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356162593) (lf 125359358771296) (lf 35738356162593) (lf 35738356162593)) (lf 119311441748167) (lf 15638241449)))) (node (node (node (node (lf 1122313) (lf 1941613) (lf 1122313) (lf 1122313)) (node (lf 819750800968704162) (lf 3506485) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1597507) (lf 139654889193596) (lf 1597507) (lf 1597507)) (lf 48934106505241)) (node (node (lf 47830433718291) (lf 140203907735759) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 3408225) (lf 7449600047) (lf 7449600047)) (lf 1035945575865450695) (lf 123709890977949)) (node (node (lf 1946378261) (lf 7852433461) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995733) (lf 117657945423896) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 106390194929471084095537232)) (node (node (lf 1008911880453062808) (lf 3219847) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723839311917) (lf 116561118134336) (lf 68723839311917) (lf 68723839311917)) (lf 14698586323) (lf 61029808365607))) (node (node (node (lf 148439304618014) (lf 68726792429613) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104447402121) (lf 3375425) (lf 128104447402121) (lf 128104447402121)) (lf 46734143692867) (lf 14564368585)) (node (node (lf 118208171532435) (lf 70926084202545) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 3506535) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125765) (lf 9298167940976811278492)) (node (node (lf 14832345237) (lf 8389615707) (lf 14832345237) (lf 14832345237)) (node (lf 93696104730988573316399126) (lf 119858042454056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6375989323) (lf 1013431976714764448)) (node (node (lf 15235113123) (lf 3244301) (lf 15235113123) (lf 15235113123)) (node (lf 1135012671898681500) (lf 128656283091016) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 102762974726246480931749908) (lf 1071984270166999206))) (node (node (node (lf 10403111059) (lf 139104127590605) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 3375433) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 122610379350171)) (node (node (lf 84628054252200188107210760) (lf 132506789224625) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 864788446912544936) (lf 3359091) (lf 864788446912544936) (lf 864788446912544936)) (lf 8560262138234951729288) (lf 69825364451359)) (node (node (lf 12819112095) (lf 16980476092) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813353) (lf 125356405981236) (lf 31339772813353) (lf 31339772813353)) (lf 1712209) (lf 15369789635)) (node (node (lf 125905692565667) (lf 3326231) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200686117039) (lf 126458199326806) (lf 140200686117039) (lf 140200686117039)) (lf 48934106587207) (lf 15638257893))) (node (node (node (lf 99516071190675) (lf 69826572574767) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 3473749) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 51133398294605)) (node (node (lf 7969714099905612644488) (lf 1007715) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 819754100241744018) (lf 3506557) (lf 819754100241744018) (lf 819754100241744018)) (lf 129207314800843) (lf 140202699612319)) (node (node (lf 53330676293657) (lf 17114579134) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416639145) (lf 131953610063926) (lf 12416639145) (lf 12416639145)) (lf 132506252353737) (lf 107598678076773038304034852)) (node (node (lf 56628540153895) (lf 3309861) (lf 56628540153895) (lf 56628540153895)) (node (lf 96718788228421268019740704) (lf 138553498501216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 119311441649815) (lf 15638012073)))) (node (node (node (node (lf 145140367032329) (lf 62129722712109) (lf 145140367032329) (lf 145140367032329)) (node (lf 1035927981531652258) (lf 3424567) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 97322144410151951708749891) (lf 53332287234073)) (node (node (lf 47830836371475) (lf 131407411994799) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040468655) (lf 3514795) (lf 16040468655) (lf 16040468655)) (lf 48933166964805) (lf 139103053766861)) (node (node (lf 6241394717) (lf 7986798679) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 126454038577176) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 106390194929471083827036192)) (node (node (lf 3422855203) (lf 3350935) (lf 3422855203) (lf 3422855203)) (node (lf 11658630518499183001628) (lf 125357211287616) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 14430134467) (lf 108203214755541699262988326))) (node (node (node (lf 13825851550) (lf 132507057873101) (lf 13825851550) (lf 13825851550)) (node (lf 101716705222793) (lf 3506497) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 123709622395033)) (node (node (lf 963857191877664914) (lf 111225898279995991998988336) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11215908654132681343016) (lf 3441003) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128107132035271) (lf 53332690034775)) (node (node (lf 2214846491) (lf 13946306041455445885018) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091751) (lf 128654135607336) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 1859683)) (node (node (lf 55528088969251) (lf 3162383) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356211759) (lf 117661971955796) (lf 35738356211759) (lf 35738356211759)) (lf 121510330785941) (lf 1908841))) (node (node (node (lf 14161240211) (lf 8855504637150434525356) (lf 14161240211) (lf 14161240211)) (node (lf 128654538793122) (lf 3490121) (lf 128654538793122) (lf 128654538793122)) (lf 125908377247941) (lf 120410684874907)) (node (node (lf 119307280507029) (lf 1085498367919390896) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080969475564863656) (lf 3506547) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 50032947060803) (lf 123710025195727)) (node (node (lf 14966579355) (lf 2089087) (lf 14966579355) (lf 14966579355)) (node (lf 31339772715033) (lf 138550545711156) (lf 31339772715033) (lf 31339772715033)) (lf 62127843418185) (lf 15504007331)) (node (node (lf 125906229469349) (lf 3473689) (lf 125906229469349) (lf 125906229469349)) (node (lf 864796144030826654) (lf 139652339056726) (lf 864796144030826654) (lf 864796144030826654)) (lf 47834326425623) (lf 132506789404873))) (node (node (node (lf 117110136283283) (lf 69826438324303) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 3408215) (lf 12684992677) (lf 12684992677)) (lf 12027736550504854511682) (lf 53332555767885)) (node (node (lf 50029859676187) (lf 811059) (lf 50029859676187) (lf 50029859676187)) (node (lf 29140480991253) (lf 3408255) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398221003) (lf 8265145767599913156766)) (node (node (lf 123705863954589) (lf 70927023841377) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526453) (lf 1638472) (lf 12953526453) (lf 12953526453)) (lf 1080987069898670280) (lf 130307497681093)) (node (node (lf 10846928735012546469922) (lf 3424553) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 106115691421857) (lf 131956697071716) (lf 106115691421857) (lf 106115691421857)) (lf 122609976533143) (lf 109412288176133265261609034)))) (node (node (node (node (lf 13423149193) (lf 68726792478797) (lf 13423149193) (lf 13423149193)) (node (lf 31338833174537) (lf 3178813) (lf 31338833174537) (lf 31338833174537)) (lf 15235326147) (lf 119311441764505)) (node (node (lf 10256777031044749778962) (lf 140203773452463) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226791) (lf 3424613) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 123709890928797)) (node (node (lf 10805813403) (lf 1900760) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 139648178307096) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 123710025179345)) (node (node (lf 11208532131) (lf 3514795) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 138551351017536) (lf 106115557138589) (lf 106115557138589)) (lf 8043744303020015894674) (lf 128108608643271))) (node (node (node (lf 1812127763) (lf 130307900350637) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 3178821) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 1794139)) (node (node (lf 1253401) (lf 132507192107217) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 3342703) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 53332690001999)) (node (node (lf 2080595991) (lf 114852675792889672658419804) (lf 2080595991) (lf 2080595991)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (lf 16040730831) (lf 6778806307)) (node (node (lf 55528894308389) (lf 3293455) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956063) (lf 126458065109076) (lf 69823350956063) (lf 69823350956063)) (lf 119311307415701) (lf 62129454243913))) (node (node (node (lf 46730922074131) (lf 1957999) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 3342667) (lf 4094042157) (lf 4094042157)) (lf 1026937276964839618) (lf 999920078253801626)) (node (node (lf 119309428007063) (lf 1007733) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187603) (lf 3187075) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 140202833862871)) (node (node (lf 8191210140627843104918) (lf 115457138711704186634747966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953443865) (lf 109963377180726) (lf 35737953443865) (lf 35737953443865)) (lf 12396716465226540220488) (lf 1876069)) (node (node (lf 1026919682362613922) (lf 3195163) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1144019320927797406) (lf 128657491050586) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 103367511405016791359471638) (lf 128108608430249))) (node (node (node (lf 117110136348821) (lf 110621361574202983892762670) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 3539287) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 68725987057693)) (node (node (lf 87421711769747) (lf 1859763) (lf 87421711769747) (lf 87421711769747)) (node (lf 93091568025198314593337364) (lf 3539327) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315497035) (lf 1843297)) (node (node (lf 106113677893785) (lf 70927023611969) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953526441) (lf 1835104) (lf 12953526441) (lf 12953526441)) (lf 5704933443) (lf 130307497435301)) (node (node (lf 127004935774371) (lf 3195179) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115557171361) (lf 131956831289446) (lf 106115557171361) (lf 106115557171361)) (lf 999917878962077846) (lf 131407546245291))))) (node (node (node (node (node (lf 1597587) (lf 1071986469458493610) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 3391797) (lf 127005338427555) (lf 127005338427555)) (node (lf 869299194305052832) (lf 139653681234026) (lf 869299194305052832) (lf 869299194305052832)) (lf 48934106603545)) (node (node (lf 954862087519273109) (lf 140203907735783) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3154468903) (lf 3342685) (lf 3154468903) (lf 3154468903)) (lf 963883583378350274) (lf 123709890978005)) (node (node (lf 119857371898002) (lf 8389566517) (lf 119857371898002) (lf 119857371898002)) (node (lf 101716973740197) (lf 105563317338136) (lf 101716973740197) (lf 101716973740197)) (lf 7315497029) (lf 53332555800609)) (node (node (lf 1008894837821505688) (lf 3162371) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221977645) (lf 2064508) (lf 35738221977645) (lf 35738221977645)) (lf 6107586627) (lf 1062977070777794724))) (node (node (node (lf 1679533) (lf 68727060930637) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 3244351) (lf 97318121824421) (lf 97318121824421)) (lf 15235375299) (lf 123709622493385)) (node (node (lf 118208171548823) (lf 9372026984762097385646) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 3408231) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485877768) (lf 9298167940976811344076)) (node (node (lf 12684894365) (lf 15571026104) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730989123407855638) (lf 109962437656616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376005711) (lf 123709622460577)) (node (node (lf 12013854883) (lf 3227913) (lf 12013854883) (lf 12013854883)) (node (lf 139100905971869) (lf 123158724870216) (lf 139100905971869) (lf 139100905971869)) (lf 102762089264516544363790356) (lf 127008828350631))) (node (node (node (lf 10403094675) (lf 132507057823917) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 3211591) (lf 96218878664867) (lf 96218878664867)) (lf 125907571876035) (lf 104576584816600607743361050)) (node (node (lf 84628054144109948558278664) (lf 132507057856721) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030833321) (lf 3482023) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769540) (lf 52232909938767)) (node (node (lf 6375858207) (lf 114852675792886373586534460) (lf 6375858207) (lf 6375858207)) (node (lf 855784546461073558) (lf 117659824472116) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040714439) (lf 7181459491)) (node (node (lf 99517145063587) (lf 3211543) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691372719) (lf 119861129461846) (lf 106115691372719) (lf 106115691372719)) (lf 990909030104334484) (lf 57731139051561))) (node (node (node (lf 46732801187861) (lf 62129856897103) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 3375445) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 53332555817037)) (node (node (lf 101715631349897) (lf 974947) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 3416479) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 140202699612375)) (node (node (lf 35736342732825) (lf 140203773386943) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719529) (lf 125356540198966) (lf 106115288719529) (lf 106115288719529)) (lf 123709085556937) (lf 107598382910851810972958756)) (node (node (lf 56627600613411) (lf 3522851) (lf 56627600613411) (lf 56627600613411)) (node (lf 70922862469153) (lf 126458870415456) (lf 70922862469153) (lf 70922862469153)) (lf 119311441748119) (lf 128108474212521)))) (node (node (node (node (lf 40134926082057) (lf 62129722712165) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487970) (lf 3522869) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 4765294659) (lf 53332287332425)) (node (node (lf 30238650343447) (lf 140203907735727) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 3440993) (lf 11879702699) (lf 11879702699)) (lf 1035945575865442498) (lf 121510733455565)) (node (node (lf 4093878299) (lf 8523800679) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 119856968712216) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 106389051217826615441096736)) (node (node (lf 1335331) (lf 3227907) (lf 1335331) (lf 1335331)) (node (lf 68723839311901) (lf 117660629778496) (lf 68723839311901) (lf 68723839311901)) (lf 14295916739) (lf 61029808136231))) (node (node (node (lf 1433759) (lf 110016382146554406048989228) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 3408193) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715075) (lf 119311307448473)) (node (node (lf 118209782145171) (lf 62129722499121) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 3539303) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 9298154428528259072156)) (node (node (lf 14832607389) (lf 8523833451) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091763) (lf 123156577386536) (lf 105015777091763) (lf 105015777091763)) (lf 7449731147) (lf 1013431976714698912)) (node (node (lf 8338730055520019054755) (lf 3260685) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135012671898615964) (lf 131954818023496) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 102762974726248130400518164) (lf 1044962122311188646))) (node (node (node (lf 12013723795) (lf 139104127590573) (lf 12013723795) (lf 12013723795)) (node (lf 95669055742114) (lf 3408201) (lf 95669055742114) (lf 95669055742114)) (lf 117111747322053) (lf 121510733439179)) (node (node (lf 84628054252200188107194376) (lf 1085498367919587536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1080961229026328744) (lf 3391859) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560262142083443769480) (lf 69825364418639)) (node (node (lf 14966595743) (lf 16980345020) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813337) (lf 126455917625396) (lf 31339772813337) (lf 31339772813337)) (lf 53331750412361) (lf 15369789603)) (node (node (lf 125906229436579) (lf 3375385) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200686117023) (lf 128657222615126) (lf 140200686117023) (lf 140200686117023)) (lf 52232775721031) (lf 128108608659657))) (node (node (node (lf 117108257235091) (lf 69826438324327) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 3490133) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 68725718605909)) (node (node (lf 7969822186296669536392) (lf 1007699) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 3539325) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 140202699579599)) (node (node (lf 10625612834976808796184) (lf 140203706269886) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12416639129) (lf 138550679928886) (lf 12416639129) (lf 12416639129)) (lf 1008921229322191048) (lf 130307766132963)) (node (node (lf 30239724199971) (lf 3227943) (lf 30239724199971) (lf 30239724199971)) (node (lf 96718788228420168508112928) (lf 139653010145376) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 122609976631495) (lf 8855486620552901755048)))) (node (node (node (node (lf 110512261243017) (lf 68726792478821) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 3473719) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 123709622509781)) (node (node (lf 47832446984211) (lf 140203773485263) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 3539297) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 139103053766813)) (node (node (lf 4093878293) (lf 7986798647) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571364) (lf 128653061865496) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 106390194929469984315408416)) (node (node (lf 2886000675) (lf 3416479) (lf 2886000675) (lf 2886000675)) (node (lf 11658900736126696652828) (lf 126456722931776) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 14430134419) (lf 108203214782563847118569510))) (node (node (node (lf 1204243) (lf 132507057873069) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 3522881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 15101272217)) (node (node (lf 963870386017198226) (lf 111225898279995991730552880) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11216124835161333678124) (lf 3457387) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107668906183) (lf 53332690034767)) (node (node (lf 2214846487) (lf 2072701) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091735) (lf 131952670539816) (lf 105015777091735) (lf 105015777091735)) (lf 14027448523) (lf 6913040483)) (node (node (lf 55528894275619) (lf 3211535) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356211743) (lf 119860995244116) (lf 35738356211743) (lf 35738356211743)) (lf 117112149942421) (lf 62129454243941))) (node (node (node (lf 7748434236364146507923) (lf 9298240007368015970476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 3539273) (lf 1417261) (lf 1417261)) (lf 954875284611965122) (lf 999920078253867210)) (node (node (lf 101715631349911) (lf 1085498367650955440) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 3539315) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 140202833862875)) (node (node (lf 12819095703) (lf 70927023726687) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (lf 62128917192781) (lf 15772442819)) (node (node (lf 125906229502117) (lf 3490073) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287656622) (lf 123159932829786) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 52232641372183) (lf 132506789404841))) (node (node (node (lf 99516339658901) (lf 69826438324271) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 3424599) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 68725987057749)) (node (node (lf 50029725442067) (lf 679987) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661720085) (lf 3441023) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173263995074) (lf 9371954918371161194654)) (node (node (lf 106113677910169) (lf 70927023841345) (lf 106113677910169) (lf 106113677910169)) (node (lf 101716973658265) (lf 1736788) (lf 101716973658265) (lf 101716973658265)) (lf 1728595) (lf 130307766132933)) (node (node (lf 10847144907794660253730) (lf 3457321) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 106115691389105) (lf 138553766936676) (lf 106115691389105) (lf 106115691389105)) (lf 999917878962176198) (lf 109412288176133265261609002)))) (node (node (node (node (lf 630829) (lf 68726792478765) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 3244349) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 123709622509769)) (node (node (lf 10256777044239291965458) (lf 9372026984762366017742) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040452263) (lf 3457381) (lf 16040452263) (lf 16040452263)) (lf 48933166948361) (lf 139103322218701)) (node (node (lf 10537361557) (lf 1900728) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 98967321215016) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 123710025179297)) (node (node (lf 11476967587) (lf 3547567) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472885) (lf 139650862661696) (lf 139101174472885) (lf 139101174472885)) (lf 1744981) (lf 128108608643239))) (node (node (node (lf 5570224147) (lf 139104127639757) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123400) (lf 3195205) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953868503918762827842) (lf 52233044189267)) (node (node (lf 18143619768341) (lf 132507192107185) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783081) (lf 3375473) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906181) (lf 69825498701911)) (node (node (lf 4228112411) (lf 114852675792889672658419772) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552530086) (lf 1474612) (lf 855785096552530086) (lf 855785096552530086)) (lf 13893198023) (lf 7181492323)) (node (node (lf 55528894341157) (lf 3326223) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 128657088397396) (lf 69823216672815) (lf 69823216672815)) (lf 121510330671253) (lf 62129454243881))) (node (node (node (lf 46732801122323) (lf 62129856929895) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 3178833) (lf 7315267629) (lf 7315267629)) (lf 1026937276964864197) (lf 990912328639266970)) (node (node (lf 101715631349909) (lf 958563) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691405347) (lf 3195259) (lf 3691405347) (lf 3691405347)) (lf 12175328513094859710530) (lf 123710025162911)) (node (node (lf 1318945) (lf 115457138711704186634616894) (lf 1318945) (lf 1318945)) (node (lf 106115288719541) (lf 116560447045686) (lf 106115288719541) (lf 106115288719541)) (lf 12396716473473078771788) (lf 59930162520133)) (node (node (lf 1026919682631049378) (lf 3244315) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (lf 103367511432038939215052822) (lf 16175145189))) (node (node (node (lf 810733705035423890) (lf 132507192090855) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719403) (lf 3359067) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 68725718556749)) (node (node (lf 120407194837147) (lf 1728691) (lf 120407194837147) (lf 120407194837147)) (node (lf 93091568007182266614972436) (lf 92369177608216) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 5436448837) (lf 53332690051153)) (node (node (lf 123705863938201) (lf 70926889525345) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953526425) (lf 1867876) (lf 12953526425) (lf 12953526425)) (lf 5704933395) (lf 1062977070778040516)) (node (node (lf 100617059377319) (lf 3244331) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115288670369) (lf 138553901154406) (lf 106115288670369) (lf 106115288670369)) (lf 999917328870719638) (lf 131407411962059))))))
set_option maxRecDepth 524288 in
private def p1217555 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x145c289877e9beb222c10387ac9be337c434f884d129537c66848df09be70604350872c9be3252c4a686a119cd37be63c84f09bdb25a44b683cf1921369e2428da69bd7147401486a110b1196607f86589bd3146422b4de78b2a120c6f187ab0bfe222c4448de5816200d26f1c009090637863d58ddf8f5e222c1064ddd97ca18845e54ddb9bb62e9c3108ba29bb7188c3198bc89bb3146422e4dc39b86376459387c5175137663e487c31661375e44588d69b6736cc59b8b27006a1ef444d8b329b67375c3e487c11b662ff26ebcbaf006a1efc44d8baa9bab2ecc3e38bf89b87370c5fa4dcf9b9621344278dce9ba71d243c14dd19b96212c4248dcf98a200a46e6c3a3129d372e4a5894d074231426e4c35b001e033a6e3cbd50c362f126e2c2d916b1370e5d787c7166d37066df8bab0f8e2cca6dfc7b90f762c9a6dec14b02ae101a628c69718a136ee2a1853711ad158e446856311ad36e61e5896c8c6b18d43984db7873e0c626dac47b0f5536ce44d803499fb187467e4db18faa1eb2691c1290a3a348a6d7c2c111ad36b64988d869b57236414a88ce9b5307ec1a14a53958e294a6d3c8890f553696406877e9b4708241a14da18d6a1c426cfc275005136761dc895c9b370dec4904d9986f6247a6cbca9910ca268457889649b2b24f46c9ccd115c5364644089689b1f203445a4d8d8d7e361a6c5ccd305f136265798a989b0f244c1dc895e9b0b1afc6a38d839972176253bcadb14ed360663085d89aff2bcc5394d7d856608926bdccab153135e601683c3145326ec55d8a289ae30e9c1d28d709aef11ac3c84d758e962402696c5271a5935ce2df831c9ae3212401449bf86460fb24cac02d132a26fa6b7caa515e62932693c5931a4d35b669284a8933326642d34d6b94d22b9c5464d6991ee16aa6b3c41709113596487887912b5358e1b28922908b21140144d61873e253a4fdc99f13f527d656d89f49abf334454c4d5d82b60a741ed4d5b9aa225026accce3194d355e36189629aab114c3bf4d539092348a6a8cc1f141133166628aac9a9f307c5354d4d90ca352e39b87908edb1cdc3ca47678ece237c3b64d4984061eb26a3c6bf1222257a6a2ca9b13e5350e2a388d69a831bbc69fc89b12d134f623e87aa9a77256c69cccd1151533ae4b58ceb12d934de14e8034933329ac38b8999151d315e62b8af09a6b1f4c48e4d3388c21e42698c365124134be5038a2e9a5b14a44ad4d2b943a0e5a694c3751241281e5738a069a4f1b4c2fc4d25949e2a6e5738a9a9a47212c0144d21987227c24ebca9513ad347e3f4891c8f3321bc3cc4d1d9422346e5798a2c93b72b744ed4d198fda33522d7c95f0a6a25722d3c5a711c216ba4eecae113b9345e2ec853312b5345622a80289a2715e42d54d1185c60d941a049f7941608844cdc99b13ed343e5028af3159934363728d0b89da1982684c84f0051341e3ed8d0586fa247a681c6a312952b965738ae49a03188448e4c7b98f62bc267fc6210dba1cc42fc85fd0b2a14e448e84b5091133f62c585fa99f7188c48e4cf9864a33de61c8a04932f265c5534cf58b16185c679c6dd0bf133c62c686870cb533be4db887b005933b64cf8a0e99d71bc4674c88f0069339e1d0802899cb0b8c1b08342933b26745374ce38b56338654f8ac714d9337e17f8cdd94de336e54a8a0c99b3293c66bcae714d133561bc892299a731a45054cd195e62bc2667c8fd062d333637385fe999719a44a049ef95b227ba181c369123d0be617c88e3060533261b48920998f1f3448e4cc5894a330e4ce8a54998320e44a64cbf8c5a247265ec46f0bb214d43c84cbb8bb2259465cca7715b62bda65bc375123d32d636f8730996711f43d74a4995b22922363c9150b021b1c23785d89963162c30c85fa995f0b8c1b28342995b2814655caf3154932a628c8028994f242421d8768994b1cdc3b24ca38c6e2482650c39b0051327e499857b11f131e62878c78993b162c30d85f8993709fc1214c99882213ec26e8441192f296456e8a3c992b1e0c3c0851b108e00a2649c7830f02146c22b4c918a8e3212647c89d0a8e00d2646c739101e1fda645c1fd0fb61eba644c739102e1fd2643cae315632bcc5584c85854200d2641c907071625dc49f4c8190be2f9a63fc34b0f6e23b447282b303da06f43c9821f18fb2a9463dcaf313e131e6288894a98ef22344b44c758132025c6374c73942e31c65638aaa98df07c40f98c239846000a636c0590b5131ae0d8878498d3266c54f4c6781260c9a632c8ef11ba10ec30285a498c707b41924c6198ae29ca62fc6ed18bb1bac01a4c5b8ea2240262cc99714d216a262bc9a114cd31563c2877f0fca0762629c7b5123930ee00181bf1875314634a8028989f20144058279189b14440144c4b936e3126010898d931a26aa623c85f0f2531164c4805f1887261c0014c418eae13bc4044c3f80ce30f60018c3b8042261c56e89a898732bcc5084c37805a156c4da8add14bd30d655287909867210441f8028986323f460a4c2f904230b61c5893e985711f42fb4c2988762e9a613c9150f2130962748428984700b44c58ae1136d30864db802c983f26645744c1d883a10644014c1b8b2a165c0054c1983fa1eba60bc0a90bf5305610187ae9827071c18d4c1180f61712607c11f0051) (ReplayFast.packedGroup 6 0x3c3e78785fe9eb7001c0048f0c9e9b2dfc7a68b769eb3317c7a9c65b0cba10942794f4d910e22047ab888d1e9a3d4c4a54f578e6e1ce45fd4f539e8221242c685c71e96354c7a7c1210cbd3d3642e888711022234662894b1e9e3d047a685c91ea62e027aacd4504413d4e314862d0c022dec5ba846b0f723c4c35a8b7c9e9b21744438cc5129622ec406842b170224547a68f53123926d656e89b49ea718b45ba4f5199a60bea7a7cf41109220342bb88e90b02171c2158d531e96170c090865f1e922f6c7a6c46b0f723d1a7a5c41909e53d263168ba49e8f1e446bd87629e8304ac6a94e7591f239d42ec4cc5998a3d044858b7e9e83253c4a588e111be3d244848f431e8e3d027a4cd7116993d1e4a588bb129e221c42e891d0c0218b43148d71169e2d345a18b4b1aa611ac3dc81211e261acc35a8e011691331647088df111e2234443885d17fe2fdc01a890912162f0c7a38b551e9216345f08cc50c0218b43148bb117da11ac3dc8e278d6a3c4a662c8e311be236c490891d1a62366c662834906f21ed43f48b6f163610ac59c8bb1012618342e481ed001e01645088e2701953d264858b5512122f0c7a485c1085633127a4c9091786238446f86010c5a18a45d88bed08d61ee478986b30d6a2f8432d815312d9331646f88db124224746988d9b06f21ed43f48b6f16362ce45d8860d03da003c2358cc50f253d1e447888d110e3d0c5e98bc3006a162c30d86f10bee170448e84af1acd3d0e4a5894f1e823d0c6a9858b02563d1630d85c29e8735c45a34f419ae22d124e5c02d013626ec55d89ca9e7f169467087689e2724547894f3d9e22176279dcc7306493ce63db843b094633642d24f3785b2319a79ac92b102e24f2721c9291c853cce494893c9e630acc45c4f2f8f6e1d8a796c905104210ec795c93d1a9e1692535cadb14d53ca644889689e4f240c4bf87c3127a307c3b24a9d95b62a724e9cadb13a53c8e7918af89db324a44108d4d1d9624f2528cadb14a1186630c8ed89e4b2ba450a8326943728e450d4f2398e21e42724c007009a3922790c92f12b93c7e02981049e3b1d2478c4f1b800e120c05985fe9e330b8c4804f178e6e20847074f15910e25a2789c5d90f223c466388a789e1f1224003800908463c3617689009e173bec5194f098f6e243c6a68e8312bd3a363048e8c9e0f3a0c4ad4f0590ba200a781c7cd0f593c061c5890712813bfe3b989009dfb22dc77dcac715893be62358ef78ab2128a77aced10bb13bce17389009de3162c2fb4cdb8e9207543e8878294df29bc66d82fc9ddf203c7714eed90ca11ac775cd8312b53ba604983531cd60ee407283269dcf0014004859c9dcb30e45334ee38e721d92770c8f506493b7e1938c75064926e64dc802c9dbb246c2044edb9a721c42549ca9515253b662c58c2a9daf24ac408893c9dab05b47358ed38e223b466bf8a8a9d9f23c41924ecd90ca256a765ccab15c53b264a081bd1d8f2bbc67682fa9d8b22c4578caf11d872bcc55f4ec1914e200a75fc07b01e53af66c989409d77364c4ad4eb993f6089275bcae515193ad61b780f09d67217c758c73f0f213abe1d983249d5b0b6417d4ea580b23a92755c3b31d5222ca508ca11154a0c943c983b31d5321744b54ea780ea0c7267ec0a919f93a9621585c49d4739dc4804ea1921606f46524d899b12284274fc6251b3539764978e5c9d3b08644594e9b901a1d8a74cccab14cd3a5e23e87d90c46133a74ac16d0e213a4e03282fe9d2307b43c94e8f8c1e3a362ac870c9d1707b447c8793132f265c5674e8992f60ee46c38e87864a3a1657b8a1595b62852741caf71d032b6c5544e7f921206f417d8cd3194d39f657d899d0b4939ee3a8880281cb29ec54a8a1881bb039406e80569cf30c945678ae7142539de00280070eb539d653a8ae7159d39ce48a857908d610ec2ec8c610b4936066c08e509cd724647354e718566088a737c37b01e539b64868e129cd7024c2ed49a194ce246404989a114e6176a72fce5f05f939a615988b29ccf10ec2d24e65870a0bea731c6d70e5d39862bc85a49cbf35fc5024e5d90c2256a72dc59b020936364be8d8c9cb3357c3b24e5790ba25a272ac36d0685394e1bc891e9ca315e42d44e4f84121eca726c2090f5d392e345894e9c9313cc3304e4795fa28de1f5899f933e28da722c86f0f21390e35f895a9c8315644bf88b8983f307c54e4e3f86ca0b8c18b4e3d8ab222c271dc9850ab222e271cc86f0f2538de21c87629c6b10bc23184a49c67160c4c44e31902e24fa717c57d0afe30f2716c739103210f43b14e2b8fa6247a714ca111c4f2bcc4e74e2588c2132c31d4e238bba125c065498b95c2262a710c16d07dd312e625802c9c3f11842ee4e1d84c2096c1f74e1b81260ca261ac46b0ab222c455f8af3122a30d270cc2d9064d1fe63fc87f709fa137270bc165076e0fb2689c0651a2526a64d480209c2b1acc3974e138af2384603285a89c1f10ec3b14c4399c61d8a4c4c9891885383623585d89c17019417e4e098876381e3b18e0599c21692686c5931a19380e26d84d71879296656e8a58875b1064286845c87570eb401183aa9c03163432d4d039bfe339c4248d029bff253c4a686a51aa537f617f830106920e142054dfb809e02ca6fcc203047d339e1d18ce69bef)) (q (ReplayFast.packedGroup 6 0x1fac72943059f0a33ac7c28f4d060a223c14989690dba3dcc3f583050526223c4b486dd1f0a3d347b98f6911aa20cc40687b5153e283c7be8f3b1eae12545a78bdb17ce2eac6a983a7129e37fc3318bbd121210ec508c57b142112567a68f851efa283c182888f05260f444b486dd1ee63cec7b488d510663d5c40687b5092a236c4748917167a2d745b28d53074e253c6ff866316be10ec508c60f1c0d12567a68f851efa283c54f8305111e0a4c1e889690dba3dcc79d8f6911aa20cc7ab880d0f6a125459e8b5d16d62d8c5b28d53074e253c6ff866316be24242bd860f1ed60b5c78744959e9a3e147be8a0f153e0c14447829312d21b747b98f3b1ed2235441987b516ea2df45c18b3f1646354c24a83a705ae23dc4a78dff0cc62ddc3078f0e932f2b3c47c4495860a0f3424a834906a20d544908625160d12560f68f7d060a0a4c44789690dba3e147a68f731ed223544198f57101a1ed435983d1079a00bc1d98a9f141e172c1928a111426285c5798ae7158e2a6454589f1159e2aac3ca89971e8625246ff8b8d101a354c09784610f6a3d344a78dff0cc604b45a28ba1177212543b381b1063e0c7448d837b11fe37ec2fd4495892a124c24b870f0e1a0f9c11149979212327c3b1843b17490c167c28f7d1e9a00d437883cf07a605340ab896919fe3d9c1828595091217f4312899714d23cee3ef8b7e94d3283c534891f07063e1c79d4a6991f61fac48f8379169a306c42181c90f01265e50789970fd6247c52ac379167d265e7c280350de23df40ab8f4d060a165424485fd0c4a180464e814d19fe0f4c1e78b771e9a3df454f8f85006a1bc44b48d91132e29546e082131eae23fc2bb88fb1ece24247b688bb129a04bc35480271836094453481ae9edb370448f83831e1e3cee4a688d9074a0b32787c9091eae252442486a9025a0c74534c1b11f063cfa52ac663132f252c4a788bb123e35c41c143058de225a442e8157193a36441e983cf1f0a0ecc54f8f7d1e9a3c3c2fc85ff0c0218942308d670912108c48082d71eda253418583051ee2247c3da87eb14aa252c331899694ab2e545898b3106ba3cea4cbcf571f1229545908b2d166a2ca448b89090f22265c64f4a5594d23e347c5890914a93e2e5c68f8b16bd3e365c58b5d1f170d7473c4a558876003c52a84a494d32c0c58383511cf129565278a5515ce2a545348aad0b4a23a43c84f89977a2f6c5d58b15166615ec484843b001e3dde2d28cd909493db642e880d108622ec48f834906f23cec7ab8dc11eda3e2473c8bbd17563ddc58a4f8996be2d745818f77921210ec00787631a4a129273cc9171cf13db66e08b2912123db279dcb6717e22ea45f98b31122e1cfc3e08e7983da3cec3c84a9f9f0a1b9c2c9896d12d23644447803502a6055c32d86610bfe1a547bb4a0f9efa3e147a682ef141e1b9c2c9896d12d2223c01a83d302ae3c3a507cf7d1cf22a7c7a68a0f129a3e1e4218b7e9efb3e144438f151a6a1f4c4b586f10bd234dc3d84e799066220473c894c953f2a7c30d8f7c953f3d3454f880d141e253254fc90b1e9a3df450786010c4a253c3318a9e9f0b1bbc63b4a9f96ee2a7c5ba87b917012a7e7ab8a9f1f0710ec5ba4a9f8ec62a7c5638a6d0b4a169c2bd8065161d3e06160888f11ad3dfe37886ef00693df67a68a0f129a210c419880d129e198c69a891d0f6a1fac45d896912d61b9c36e86ef0de237fc01a8f6f07a237145bf8f571eda06f43b28a9f158e29b45bb8b7516fa2dec7bdc60f1ef315ec7334f4d8c46347a507ce79111e22344408a0f1e9a1b9c2c9869512da00d40a981570cc217fc7bbc41f09e53d36507812f1cf2223444788871e9a009c01a86f112da05340ab8cff193a1aa27a6ca0f025e39e4447888d05de0ea47a68f758de200d27b8c7df0f0d3d36446888f1a1f25b4662c3cf0069283e73c888d111e343c49b85cb129609e442188491176331448f891d069218943108f4d1eb2283a7b0c3d312d93d3637385930cb6376e09080289a1f0b647b04a0f926e3d343008881110e0e145078f711bb62fc45ec8b1317e6245c032873f193e343c17e4ddb910e0e1421d8ddb17b62f9c58a857b0cca019453785a49ee324dc7a6888716ce376c5b44f67917a3d9a73cc96912d61b7437786f11eca39e448f891d0c4a188c7b8836d07aa0a4c7b9c8d111ae21242b74f7185de3dc41c14e7992d625a437786f11eca1b7437387b50fa61f7c3f487eb1ed239e47b8c32107a23d8273cc3b3070a0f5414988d5101a25244198f411e8a3dbc6e28e789edf24344858bba9cf33dbc5f88bf317762d9c5ca8bd91662245c0f6873f193e0d2c73c4f6f9eae3db47b78357069a2d6a7b6cf6d16413dbe7a88bbd1cfe2eaa7b6cf5716662c9c5968b351652245c7b54f458b163d127b5c43b193e1d8c6348ad29ed3231c7b3c56f0a2a252a7b2c3cd00693d8e28a88d49ec32d647acc03507a61bc44b64ddb929622ec48f8349123a22fc406888711023d5c4868385141e1ee421d8e7f0ec62a6454f8af3158e282c17e82fb00ca06c457f801b06da08ec58181e3122e2842507c601129621244868385111e22344408ddb1612354c032812105fa3d645078ba5147215ec3328a710b513d367a68b77129622ec7afc91d0c362de27a8c1bd1ea23a827aec1570bfd) (ReplayFast.packedGroup 6 0x418682b905f980e205c5fc505d980e302c600905b90be1fd282cc1550209415e603904f17f141567ab9053902e1d8a828cb731b0e2d62827c7390ec540b68168c03102e2fd2826c559001e129a825c549114e412601786faa08f1d6437bc2e512011bce37b80310de541164948b88a087163c3ab8900a083056405a503f91de23c42ed903d81ca0ca281dc445099140e60ac80baa06f1d4c3d54c8199022fa281ac2e51202068c18b503386320c7c17281daa06340bc590835315fd40be1ae8351160540b6408882117e540ae587809316c540a63ab90278eb2002a812c5c5025a1702811c2e70b222402809c68f202540860578340a03f24b45bd501d859e09cc1338804a03710642249016a02300141739010a033009408245d58baa0ca280bc80315e6216a570c19f15c140565b3836f1625404e325869315e600a2808c0751ed70c6c18c827503b53d462c684ef09ce192c22c85c09e372dec496893c9e2f18b476cc7d9124539ce1ab81bd05f5390e1748e3185d6002a6f3c74b0b1a11346f1c4ef085135363168c2f8fc6248a579c80304da202a573c16d06ba0fba570c26903b12b7e68e83e895bb2df456dc66916f52b660dd8ca495af25cc76c4ad592123daa569c7bb1ea1283e4848a0e95a31d4c6f34acd8ea6378a55dc9051e2d2a562ca8f1a951318147394a81930230ba53fc9751c8529ee3db8d4c945724ac7184799921e1e62010ca2b0041000e5158002939b28ac4e6402d951200b24d7cabb135d264e55d899293232aec4c84a639576298a4c7cad9131d27ae56c89ea93932b644e449c595b227124d3cad9134d24d6570893493fb2b844fe4a2595ba28924e1cadb1385066e56d819a80872b6c021499795ce265a20acae7082928ee5738a8093832bcc4e04a3995e629fa4ddca39137526ce51c89b293b328e44ec49e7952a29ea49acadf126923e656b88f893cb2b5447c49c395a223e24e0cacd11f126f656988f8882b28ec20a419b93ca066a4ddc9e70335010e4e080429367270c021402d937a00b24d7c9bb005900864d98020935b26b40104993935e0082001c993000526464c88002931f263c001500f8a3a00a276fc9171dbd2aa648b8aa89e73242479c4ed98f6e3b627b5c7391ed528a64328a289d8b24447624f9f922a3e7a774c9191dd139fe3e38e7e9e4f20847934e8992263a227a8c90b1ea13cfe4848f3e9e8f1cdc7a34a0f8f72283a65ec91519793b3e4758ece9d47014c7514e498b36392278bc7bd1e2d39ce4848e72985f240c6174fdf920e3f7a7f0c9131fc13db64898f6c9fcf241c7f34ceb92fe33aa7b3c9191ecd390e4888e429a9b243c6a64e31920638c23ccc73f0f313f0e1c08fc29f2b1edc7ca500d8fca34127c4c2e91f113eee1c08fba9d431eec7504df58eaa37d2716c9091c59322e3aa8c8a990724a46414c8992563222805c7e31f55326e12c8c9a9e9714347a54e1f8fca248a4f4c32b064e078c47b8e1f0f61261e39b87410e86000c0e1898715ba27a2804c16d06b20faa803c4ed0cad40162768808a0072bc44ae5001906625327ffc5490a76235a7fec8d10a7a23627fdc27308153fe624988b09fef13b43a8889310053fd6276854a9fe725d45dc4ac7882e1eba55bcac7156d3fc60f184610f5d3f966688e5c94132b6c5044ab395ce2aca4dbc11d080926ae35f8fd0903b24a47f38875005a26dc57089ab1fca207c40e80209a472534691894e9fdf20d441b80289fdb12142a549b5936a00b27f5c6dd12d93ac62358eb09fd3129c254840f08853f9e33e839312813f9649f893d07260e4433d80209fc70a3414583249fc30f04362895e9fbf01841c982fc9363008454489b09fbb23cc3b14fdb92563f66408893e9faf19a45db47278e4e23627eac8d10a2e235a762c9730ab23b147214ac5958a2b1c5484fd3829e10227e8c2d91232024c1a7832901ca177a7e7cae514e93e6e7cd88b09f9b36944584fcb81120ca27e4c929127d262e4c580029f8f0ad44c6c021131a280a520cad914813f1647b8e6a947f2b8451f4fc38fda3f0631c89249f7f005c0754fbd95e222ca7ddc0170c7203c27dcc92d0cd224f27dbc09316153ed665c8e6a9f67245c0f887430f2528a64338869005a28a41e24fb18fda3eaa7d7c86f12b53eb623b85fa9f57188c4914fa98dce25c27d3c59312013e960a4811d030d3e7e7cf87909f471f9448f4ec391622a967618aa49f4316045db4f9f91e617727cec8b31f3724fc429cae51581211e228877e908b211c422485190a2009c4294ea380aa3a8a7ccc92b1919291656e8a449f2f1d943b3873b087d3e5639b890f10ca1e4a7c9c203067d3e463e28e689f1f3e3c489891917a93e3e5b0891116e13e365ac891916f13e2e600891117993e2610483469f0f009401188549efb1634348894f1c02346e32b8279024231e401443d982ae056c64e43d787b200bc1eb4a739a3629ca7b9cae9151e19f44a081130e213db61e08f698da2257a726c7551c993d9e049860d0bb93b3e47888f515573c8c4ae4aa98f2e2aa45558adb158e2bdc50b8ecf12b93d0e35286a300513c3e34f86a10051382635e87150a4a1762703c025004e0ea267fc15b07b533ae2ac885f0f7a20444584c9f8c063982567c31b062e04ac0404a9f8a2e15ba534c9831e01283e39b8e08892b))) (q (q (ReplayFast.packedGroup 6 0x3c8c6b252018b0617628ffc2af105222ca8fecd7f149947ee2bc85d8a3f3156443288b088eb003c23a51f78fb234f276cc6391db13ad605486251d6911d689284a7085a11d2615c623185547d651c8a8aa3e7058c62551f1a0b2197a8f7c62d235547b67a291d31c0147ae8ec8656a3d320c43bf51e78f0a47965708808a3c7166c8f0c2eb1201204e2aa88131161477e17487591201477600784a4a3b7055402b51d982aa197a0b7c16f13c726bc4f151d78e2a140438851d5840a0cfa8e9c11f008e01fa87cc00f094e43e425451d18f9e34f28e7c83912a147368898c20a397142462451c988c2129a8e3cc710f2d153e2a78467094d47164168ad8a387142c2b751c1817e1c427ebc6771fad46fe0a18139019946f60a386bd18412a1639b87bb0ed11a0e3418993150946ee5058a53094546e657691b795261c42873c67b21cd46d660f893ea36700e42c285daa3631f7c18151af8a9e1c528d6c61b0c622c328d5c4530b8146a60d98c3ca34f161401e85daa34b11342e051a382721c428d0c5930c4a43c28cfc57f00be16a28cecc711379466e39b8e7ea3331f8c31d4d178d9e345a6c1c6cf1b0635928a9c6c322a510c64da843118414476348894b129e163488e8d1aa32f10f462551958e722d428c9cb5310ca2d3a8c8cb5110c22d4a8c7c063019d46363318385129d462e4a7894d109e3142218c9a90862262a8c4c73d0e76262a8c3c6bf225946165f3886f17d1460e8898e11230315f42bf898aa2ff28344eb899d1416294c63480650c22003c21d91591b921c24254517d88561e0a8bdc74b0f0145e63a490b50906324a8bbc9b5184226e44c789a9222610c28bac1a5049d45ce3729171878e00d28b7c9a703ce004c110516da27e30cc6e5516b8c7245028b4c57917a9459e15689a8a2cb29bc728516393822a643b251618c4a42aa8afc6e500694576276880aa2b7121401a515988761f1c2d288f3194d0a2e142828b043d455e4da8c211352444c21e85a6886315f421885a4a12b0c9c7f19095013945562158784a2a734b43865151951a3a3a8a7c43b0ecd453631190a6a29721945cb5149973221845cd51478e722f3a8a2c37f06d22c0a8a1c43b0b4d45063f1891ca27f1a5c6e6513d96262f2c89dc37f222d44e631c90a6a26f188c2685135916622c4154907ea2673bec536513180ca402469782fca25f1d641258804a25b15e42ed512b80ce0bf2894c14f080d449e3a5883d0f09449600784a8a2471d243e58780a243208c2ab88b0a1f706f439b8ea110f643ea88fc1bd0ecd44761d18ce718f2146c32f911d0b8d346e4a7894b1a36196a7becc3312993d3e348894f129609e42c68f7d1e9e20e44268029024204ac32f85c70a823d2a7a7c691129e252c13c858d1efa3d3c095802918f2197c88ec04720b13d3e13c858d0d22170c2e3862d0a36116401484191e9d446e3a087431845446643f87aaa22f18944905115882e17fa889c6790cea31222d0c2ff11e616843b45111836606e4717510f94a62752886ccd305fd442e21d8a6b0b49337e0328cdf1c2144262be857f1311441e33a90e6a20b3a3c58c5103972a1f345cb51018ab218543864e118c22384287fc281136943f63598089193916262c4898ea1f71da461085071891292630a800f1372129c2548a4921f3103c23a50f78ab2218445850f58c362472752ca9b140e1da475282fea1e7162c30e90f1815217e2877c587132d43b60f581e7184543ae2a688d4a1d3199c873c5530e19439621590e38f061dfc13b81d8a1c337dc2b750df81520d0286ec2b315cd37be41c8def1e86252a86dc1ed1c7142de86d8559216e2db286dcb8b06d22d7286ccc030ab22eb26f7c84f0e96253413a826b0f0a2014404844d0a8637ba86bca59135143563e687df217e15645fe44418c0615e457b8afb14d629dc22089c2a1a735ac2d24d3b90ca34ec74750d1885606c46e950cf8e9620e44a5894d0efe1464866c12f0d51432e004819d192543268648bb90c0a2e9a864c6030c122e82863ccb912b543164cf8afca18711ac78950c18fbe1e0285fc7cd0fc62eaa493c37f124d42f61a68c62a1771cfc437899715ea256a85cc547090d42de1b48b9aa16b1d243e687aaa1670acc71d50b190861dfa857c58f089a10a24c6c2a9116d0ade4c682b6a15b18c4855c36f124142a60448340a13718c484d50a78fb22472852ca450d4a1a8c61990a399ce2532850c6391241427e39b8739170222445c1509d97ca2f2c35a8bd888832a4c2ec870d0827104c29285a90b4a017c24984ff0881426e1bf8920821704dc01e810b01f142665e289111769425e1b7891e948b252c4a783a3186511062208a3d148a26243a18472a12b27244dc509385d2083a848c99715e9423e0018a4aa11b19d421e85a4a1172d2435a8b4693bb2774610508992622dea843d08721122f5c3648bc8a1131ae435f8bc6a10f2fbc5ea86b517c542161248806a107171420b85faa10314ec2a284cea0ff155c2a88c4aa0fb01f41ce8318a0f7024c2ef507996d6205c5b3507797de19a45f15075829e061a839c4550f0941c614d829f035d41be10387b2a0db3fbc401506b80661504834c80b15e6093a3eac7d50f55419e4958b828173056405c50658a7615d2389c16d0e25418e58c8f3115fd38e639f890f1c71) (ReplayFast.packedGroup 6 0x31da988c6211a514c3e3108920a61b2944254530b8e761cf44c4517f837a45fc17f5309847a090414882d0a60f10ec4868ca705fe23cc92853058c4a4c0e1c08920a6030acc10f52ff83da087a97ec92910ca3e7297dc73b0e7a30f297cd26501954bde235800f0f6a01943038579141628145068a531afe26744eb84a71c1a16a46e492f58a9a1acc331815f0e5d309e235873f184d397e48685790c0e019472f8e6aa5e7181c77452f1837a1f14159929514620fa2977c6c91dd14bb648c8c66a5d7052c0c452e98af238347688e8ea5cf180c0b68e1325cb35ac38852e3887606f479f52e191fa0cc448d87aea5bf25fc7468a8f151a29dc57285d911de24f296ec79525b7024487652d98fda248a96bc43d086a30f296ac9c115c54b4e30185791cd6318470852d18e7e3c4a967c5410cbd4b3614a8408a597054c1ea52c9a42a0faa963c18d030a1c7c0a6896ca58b053c0c4500f84ee403a961c9851d19383648a8e0c984f217c61352c1905a0e344a3523b8c2e48ea771c1bf1dc54afe41e883b00514af603d8318a57700940118858985b241c61652b9922a177495bcf110f294ad66b784a6a56707b4049891508d61f040078f6714f229f44cd89d91436088c06683e506554ac63f484d0a55f108429c848e984711b42378c22a55b0e941d38028995325344a583a5074e32a2955c94d12961e040978d9ea553286c47c522d8af2181c91652a78af2181c0328a6f0b554a9620b848ea54715b439952a181262c7294fc2d90f6e1cdc7508ad303da2a641c58cab18721e4c1948287864a050c5144243850e065c121529d83aa1e0294dc90307160d5c0de92949e4b0ee416c8f251905492e3e2873910c21d8c777cf9114c32a6c5604a3f92161ce49258eee8ab7156c51f8a60a5330e3c0b383eea52f0c9c94083b7136948e649f893d071e0e342809238a52b2a745048765252323d417d528f8b1a495c34391d30cb63d4432f51198d36252c4a78279223200a428b87290e660ff492fc14f03094466093812b24bd10fe27d843e9ff3242421d857b1d3b492c3b14d2d907a20ec18b831b025600a261dc50f00512b5e39e82db1385297e0db8c3a94071d4488c49ed92060e44416893e88e31cf416d8996856b25cc494882112061cdc3db890f10ca0ad44ae895b028e4a3c23887911e8e2b5c5538e810a0a2a6c5728ac3194a24fc458811b04c226a469689b488e325cc432890f12520ad44ae928f12b61edc39b8821120611c45618ac1153a2b946528763127a24fc282811b04c24a4a37fc365067d11c6494897310ca243c15a895b0a623fe44ae928f028e1edc39b8821120622c44da899514be292c238876318d22bac49e85010dfe156a238c531081e13fc23886bf0ab50ad643287b70e6e25cc494882112062bdc57a8af9153a3a045728efb194a1d8c7ca8e9d127a24fc459826103221414140811b189226c450189ed056a320c0e04ff990ca243c3db873712e624a441089032522256c57b8af9153a3bec7fc8762a5234a44432890f0f6e1cdc4b989291042240c5618ac1157e2a745728cd1194a1d8c49e893f12ba098421c811b251e4a4e6249284a523219448787b70e6e25cc4948821120622c4459855509261d8c54c8c6919a22bac4ae893d127e4a3c942811b04ba3122947c8650f6e25cc410828905063e5455288b2a51b33742d4528b82a202ca944c753250f1d5400552858a624a0e0a38c20a5030c9c1448328a4ff160c23185dca4fb080c1b6823ca4f7016c16e82fca4f30e2c1ac8a09153a240c17c82fb00c2016c47a82db0eca1da4415882d085e30f283ed07d1941311e39f8c46a0d323f483446cb8d96359293bc87f0f5949d62fd92738a8a359a938c629199149be21585c0a4db0bfc6698a84a4d715ec3225269859223526f9c6d31be53bae43584671dd5499e066926593b229f2931cae31472190a930c99d13c9382e1ac8e0aa4bf1a6c2e487330e5a14ec289891d097a15c292ec12724b709e41d45259895e105c22c52578b1a1a1c2e1510fa21e449292ac7c51ddd494e39687330a7615c2915ce8114ee18349154eef837a3bba928ccdd0b55493e4ad8e5d10ca2fea6f8c633228137366f886a11b99490e52286a12485493602c85aaa49731a44de5249837a0882923c86d12b934264268d08a48b10dc251523f8d3648ee2c585c29be737cc3458593247648fc32d5243948a3df4920c3a11e1d48fe0bd8105009a349a91ec73f132d48ee34586d30e5948e62ad923780422992622cc45135148d621e8823223d48ce66083a31be148c64078762a3a31d248e8522f901a2542916c0650b5548ae23592298f2223cc2ec51f38fa6248a87cc61521f1475617491d49483156430a910121ce1c5433e91f28887110c52089aca44f0abc45c5225951e3dcc87389a8a44720a449f40bf94ee29ac89680bf1ca13a767ca88211d3a32928e0ca6b14ee2a4c72891c1225948861ae816d07d9487e41288b2a43b1d0c0f38792a43710647cbc50d08b128fe51f8c4903763e5a90cd1d30b8d485e4d389aca42b267c54b5213a3fa128a8aac1b122a948062319200a42305ac08c871093c7163434885c282e3278c0b8520f94120bf2906c639185d482e5728a12a413156459352078f021e143f18456a40b0d6c70552039aa20bf2791c87908d2)) (q (ReplayFast.packedGroup 6 0x1172707c9090f86383aa46c90519d619dc5608ae51dad522e2ac843b116229843b154899d062572a43c6770c1e521621d8903141e1d8c477948398d22bac49e5481883a116294fc917253d51fe20e9418a8fb0efc4368962a6d335fc668936910d651ee477895aa8f303cc0788045017551de4c78143137151d603d85c2a8e71da447a82fea8e3133c95284d0a8df0b8c5ac546d85962342a1cc7d1287151ae3f5946986da247aa33c80f0fe9175648c88f70ba93e5e60e8f96a8cb2d645c490db17054e7e1a1939f0681518e4878f20a8bf0c6c18b812b28bd5186172874f06360c5c3c087830256146ca2fc27900512af64ca8abca48f0a0c923545d8fb6335296eccab1afe48a42ec85df10f223cc2c1858525b948a66558d7f2451516e1bc837b0031516631d8019099539b63038e6ca8af240ca2ac9811f39514e30690c29c1f203c70749af8b1626baa28c74f0f0926be30d85c08b13166c2cc800a8b0f147409780288a5f161c2c4413f947624c4321926b12be14bc09f803b021a0a344d789e101f1513e61983a7129d513654e8a0925221da2313c56d0c4e1ca2a25c7d7289308043d64e37920620ac71b51c592064712a23ce2b16d105ce512840502e600a2512c2c908050f0e1e18a251351511601a86f128870f3c4b65441913a0f344b5543f8e9a1d3c005543d85ca50ee173800aa75325742d793a9050a3082a1cc7d710b550de3d687ab08f208240055435a71e0b7c4c752cf8b1a4b3c70054338c062434033942d1ad63942a18c05120814ce616c891912164ce2a17c2d906960c92a16c16b0cf21c42a15c8ff067e0d0c0ab80b4a55f134495784cc8097012c041529191be4a42a14cb4316a62d1c3de846b1e26509e42f8b50a84b25b48208346a8472de448c8325064e07b40498b14a84312fc6f4541f8636012c567541d923608daa0dc2b11895460e032816d27e64f640679183134a005294fc34d253d506628d8458a82f24c4364895aa82b144427954138a1a13c2a08c26b049d503e0908104a81b0e947a1540b90423292a04c269049d501e0928406a80b04a40c352838a4e4a0aa01c7510f65500618c831d06f2076a9ffc6d1077a258a9fec6bf0e194fee1c5894694bf10f421a8a5ea7f3177429885daa7eb329456c93f4851707ac1458792827702442ed813b019138562ed8e1501914fde0dd93f5836a30f29f9c1b705b60bfa9f8c09301914fbe3f493daa7db18cc8534ce380ca338a9f5c63326914fa63f58924a7cf23dc73f53e5912225aa9f1c93f11da1d929f0c15101694f7e3648e5ca7bb22f43974ce392161f1c21d8ce3260d4f6e319891ca7b30e1c0df82f8a7af1ba42fc53d5855a06ec10f53d38f7611ac21d91dca7a33bec7c853c3801e4f0a9e7c39300c20be26b2c6cf1ac94dce9b9820ea79b0a442045373853e4dca9e3c581278d4c1e0de930711ea329a9e5c42f0e761da29e4c1e304794f1e36485daa78b05b406453c388ca12929e0c67726b623dc70853bf81120ecc1a053bd8c5224829ddc3bb27730ef462553b792621b244af53b58b021ad42ed53b38cee39828c3c911230d49f63ed927ca763195c9d7c54910054eb644b93ab8dd625c29d4c1390276257a9d3c7a90bfd4e960c28730a747267c53853a19e2217729cfc29d041d4e7655288b6a737241c159838b1f394e661b2831aa72f2b945175395879625aa9c8c28927214e4e0cc819105f54e4614083e8a71f0b842bf8996a71b00e461e538b885a30f2457c8af07dd4bd60078a13142e286466b8a5313ae279c7309125019a4bd48964e1582be38524f4c919142a29dc4f45389925648f29c3c6071cd54e16482866f125a25029c1c57b0cde16a29c0c2b326ff156445b537d870e06e417d537b870e0bec4ddc25b07d109164dd8387048926ce02f89b2a6f302ec81c815712d9485e90b8010938f31244e35377945e2b947805375807242529b9c297100907de4f781f6a6e30e2c1dc82d906962bdc57e8a09142a267c17d832526df08649b6c38b12ee0fa29b5c91905b20d2c1db8099064d46a60dc91a8a25724341c4912aa6d31b3c23385d8a6cf057c076536590c23c829b1c14b01754d863ed8922a6bf10d44c7535d92661cfc4f2535b8716241c03286770c220bf45068a09133a2ba42d488ef14d14d6635e91ae9c4715e43038065121a4a9c17e8a05141a35fc4eb8e229c271fac1c14a6f80ca181c5378e12a6af248448e87e507054d564c08821128d450e3099142a6a715ec48686071c261b244d0517f80ca24348bf5351837a3c9a9a7c0cb1c520ca29a6c1ed269711ac7e853498fd22492983c1bd0f8e4c1a9a3c907240624fa9a2c20d0f654d0e43a89b48783244c1e08327028a257a9a0c03b01f14cfe9408c20a4470e44911533d92260f040478326a67716342e34a21872e264e4c98a20a6731cdc73a53378cfe24f299ac327266733dc17e533186360fc418e44dd8822137281ec1e320794cbe50d8328a65b0fe4396532b86fe328a8d1c6c123450e564c98a21072928fe3e28a3e9d17217c39f8e8aa6530a541674d5790d6355a993c86b0d9e258a992c6b51d19044e1f6811307d14c8e27f85011cc14c861558fe311653bae3678eeaa63f1b5c4b6531d8d6a4b0a98dc5590e2d4c660ff83c706894c5e1dc8324a62b24a478053138dc2) (ReplayFast.packedGroup 6 0x180c2bc87b70e6e4ce447c89bd132e555c237846d19da31c453a83b5076e44b44dc802d012e31d44c78a0129d206dc42f824505f555667358b1aaaaf15e43018e7511f211bc2368a1b1dbd55561e8954eaaa71bbcaa8c89712d1553e44c896aaa9b180c2bc87b708d610ec2ac92131c1938a615088a281930d2c30182d9012601940b692ed1c520322aa5c6330fda131a70ac2d90af2024c0328607069e4bb45098a1919ae275c4f385a90cc63852999d33325d9552626684cf0a261172aa3c3cf1ec95516149823eaa87055c648554183624082a91c3d307a200d2a8ac1bd19bd536614f8034a917205c4108bcf11022f42209c8f3082550d64759434a53f208494f54858f725212a43c90929153a2e3df8e8aa5e3242c978540b8f72521a9f1c97f27c545fe1ad917ea5671834959524b901e492a85dc90f2175319e1a98c66a6e3244c9b853c1921a4f02792c9131e49397e16c8e5ea2f31f348bc50558fe2415292ac97929b13cde1a78f36a0431edca054ee390363b8a722c90b24a922864878e44913f0bac81046ab913e00cc45046a78d4e0094355441391be104a752c90b1d4922be4c288aea86b23d4a1a52f7921a4bda23ac61308e9521639b9484a9171f0ca454e8b922e3a2a978c35725e1515e41094569e5724ac7955473921651caa41c90329054f8e3e193e2a60f1f1c983517f8f8e45fa9cdc98127354ace1a892b2a5cf243497352fd92e64bf2925c97b249502fe30380be99bf243466f51599212456285dc92f2175529e42f94a6a45324549144fdd92123f7268bc9111a2d319e4888c66a7a7181c9e94a6f921a29ba94ac90b252948ae48a922aa54f24349534f2586963c92969c90d25a5397e1a78e5ea2f347448bc501b883a406a81fc919207d41564819054a107163c84154d99222548aa5ac9072a2951f6489947ca8cf1ce4a335463922252d2749c90d1d254c5e48993169e6f246479b535b86b24d6a9acc60926b1355e4bc8d56a64f24449935223920e488a9fdc90727f54d564819354a817240ca05537d86ae4df256bc90b15ad4b0648192c0a46b1f1491a4ee392163b8a238c90b08e138464868e10a20f183c883454f8c12153a902c90d24092b663dd8ad8a0d71524835507b923241ea722c73f1c8947163dd91c49e6b240c79a4c278f7a309a707c7391c1d512e4379462a807222ca2553b792224eda9c1c90527054f1e48893c6a7e7242c9f946cb92621b2a98ac9772629467e486919ea0df1d5483753199122500a1b3c367263148fe30b923e887f104421f50af8e9a42ba8bac29722e951fe29f94d88eeb1dd4a3f541183565042a04c19f28114a2e026928a9b6b36d401a53e1809a4f82a9fc9d914e154f61b7920caa7700140e78aceaa731ae4388553787163ab61a58eacaa6b0ee40f6942eaa67243c35f846b094648a45265371920e4dc2a98c58b120154be35c86690e1954b62f2891caa57003c1ae8224aa53366431d5527833a1ebaa92c42509e1548e35f8e5caa430b8c0548363068527de486800f13ee3a4a8e6c869239952961718acf294a00149cf51c195d24704576551f8fbe32da87bc7c921ed54764948d8caa3725d479955199dce2402a8bc065069e0bf2a8ac98327f50dde1bb831a9833121c60c5513834e08322eac5d51cd5544602c89d7019d4cbe9978aaeaa1f1f3449154878e6e521a4c9cefb1e610e664c983988c5f18bc2e1550d80b20c7a757c8f11d5d33362c98ccc9fbb335c54d8fdcaa1707ec19f55098842123a7eecfdd0b49541e1d9832aaa0b0b64194550385b22ba450a8328a7c7240c21d8677290538761c68e1d27c52af639e81910ec921f655e887c9b63221c6d855018cf226a2a7fc5c90b86163c22c4d218652348411054fda13634a403f54fb800e01faa7cccc9227602ca75ecebd12b953de33b8f32a9eb1f1c007835d02da0acc2ac8715151e2a444fa8a511df6089489287611c7553ce31891f2a9e3244435f85790cee17647e78f32a9df4ac495284cea9db097c13283eea9d714242818716a35f1b0c8d754e98e6e1e4a9e0c3592781539e17186fea30f180c8c354e59206205c39c8a2b0eca0e140d88316a9c706740ed54e1904a26a2a6fc35112260ee439b87bb03da1e4c5578c7114362be498b88f112b9400e43090031f21537615389b4a9b725f43348dad1b263cca6d6c97d0d7236b2a6cc41f0911535e419894aa9ab29dc57b8d8ca9a7444c4d254d195161c52a67c5810d923832a66c14718dd406e226901aa99711ac7cf54c9920a0e3ca63c68112815316482867f086e1692a61c42b0b5953061b78922a8370aaca0d50938682424c1a254bf83c650baa5ec7cd123d52ee2cc8900a9730d4c482806507160b649998c66a96f019417c54b581221b442ed4d179afe334468b54b38f9235f6007835d1af952c64828af715ea29ac57285a5295f24f46d2c42b1b4952b61c683e88a4f149c29a88b0a95706c46524c678772319aa54c4ef0cad30563e88c149d573aac1f454a78f7a1cfca2948af915e1c52a52c31b008a2b3aa51c1630e21108e2118488a943108c247549f84be0fa2a4ec8170ec9526e1c582fca46f48dc2ae54839042520c3b14f2b90222414795549998e22be453f50c38af2430aa4bc38505f1525631c862d010d524e4788a80a92305b476d548f883a)))) (q (q (q (ReplayFast.packedGroup 6 0x7b45f34aab91be236c46e88650f7a2aaab05c72d0e6214542b85609922e3acc6398326ac0f1b747f5896905420f54ac0814d0bfa12d439856058b2e02cab01c12f075d48de13c8277063d48463869211246d580633b8f34abff24ac4818677032624f40b286c1237157f63ec84cb098e18e400c55fb920a25d4a7b4e638cde19dc5968e63165d550e1a187af2a861eb2ab4c85311613d562a185930cc255a46664d2b808a02ca1f0cf5515090a2e1a681ed122e1eec39b890b037a1da454c8aa3195630e44fd8ced29d21e5419283290516087c17d82ff0a66050c12e83e1022e26d469555f991fa1ebc81b95f7853e0832909d2130bb933ce3108cf28d331a6434e8028abeb0bac0028caf06ca01147b555f38c123832af8c90f12c63a0ca7455ef8d1e197aaf5c97b2bc70ee44b14ee991e223bc35f8ee8a43f3efc606892d17c53efe494893117c126866048929181513e6aec95db21122e2427c8833170a20e45bf8c330d4a04b44a4851d101a23b447288dd134200243ac82e5208e0c7477381b1033e071caa98b2309e21f14405876510ba22644488a99006a2e04655921f07a61e4c0f68b589343576427c8c330d422df441995db21122e244d0889912d600bc01989690dea0a7442095dd0a3a15cc3528b772bd620e45bf812d1292203433188ef280223f440583ad2b9a4c645c08a0f16ea3efc311945b09912686aec84f91866576c8448b89107204b44208949134225ac4b4815b006a150483494009343576427c8c330d4a2ddc3508b7d2bb642245c495eb10662e1441c8b7f16f604a409688411292203433188ef10ba225c44880351702283c5ba89a116f21bc44b681572802188c47f85f89f7f3ec481949a196fe2e043db81332bd61ad47df83d302ae26827dfcb7f17021edc09995eb12da0564af189a196b22684582837b1f7e40caaf6c98516e5578e1718347063a0c64114820e934323b44778f1308da11bc47288dd1cd629d453c8cd718e216a43c9805d18dd13e6aec95db0cc623bc46e894d074a4ab47a18f0f0a1e42245bb8b7d171213e4af595e32bca23f43ab896d12d6002c3598549113200d48ed81590de20164188806d06822de42d48b0513422d62af2c80910060a6c12755e389f22534aec95db21122e24956850f074a3d0c3ac880910060a6c44b8035243f25b482386f11dcd13e64a695d92bb642245c483a51e1e2df47a18b77255a143c27c839f16e604bc1c28ca90cc60eccaef95e110ba0a8444b889112ce2e145c08985006a0f4c0ab815316b2578c002818f0eb20b9482388091dce50243c28b7f0f6e579490f95eb8c021844af4cd9b1609487e3db88ef11ba16942d4843500b20c6c1a4921f2bcf0dec582521f930a05b4031805d07d6263c51989ad1df60ac490f55e591da23945338cab0f261e440f68461164617f41bc8625159d578e1d988ef11ba577440488fb11fa1d5c005805700b201b4582861106a605b42d493a307d5577e40195df100d5786440906d100e25acaefc7592bbb0a6412755db8d2a1a5c9568f7cabb3513c4a555d7825a0c62807c45323561dfc3c19025201d51ee6388af9155a279c43289110c1225e435f947b1c19575635f8eecaba707b43e08794a7d30df49f455d188d6183448a8c272b9f3c442ef51db91fa23ec0ac91daab9b14fc20f84f0ab97139c014868d01fe196aae4c7db0f5932ce3ee8cb2ab8f02bc1a355c5839241c2ae1c00701695706396872f0c3e15c2adfc81116a156f63628c20ab7719bc79955b990de2d42adbc15b2b3d3b7e65e8edea86b0e3415883e8a68350d44cb41418c8e190c0a093409ca319dc35f8a890c0615e4487892915ee2bd457d8a6b14ee2b945498e611ca21764799894127fa10f408b846f105a48daa77d4ef046b08d400c55b58ae21ca2ad9c9291e66244c75d55b192523ccc6c98d86ab5f0ad45a955ad8e4206047f788d4817f02fc38855ab9fba2a32ad4c16520fd569e311947e9f3318842fb49fd932e2bd44b2427f92563aec79a419392fe19dc79a8aeb156e3e6477d8ae9153a205c39c8765116222cc0c9855104fe30844fe8c9aab4b056c1e695a38dc200d2ad0c25d1169567e36a8034ab3b21bca6f559b841656661b4833e927310ec30285790e6e383449c8a74a0a71ce4829559789de121a4abc43b0c0a24442bc873708d61ee449c8a75154e38344ab879092732a6c66b876312721692acac7e90ada18cc9a4872906fe0df400c92b1099e105c6ec5593887611ac3dc8f46ab2315e43028a0eab1f1fa431984c6ab1b143c279558b8c061ad438655898af2561e96a893ca53f2e145bf8b2317024a7c5ac558596fe06f4591558386960d5c590558182ae0f52ab3c6612ace195aabfc0230d6155f65c2957b90422dfaabcc96d2a8625a277bc7c30876183c77b55778f721edc5d7557596ee55ce0328b04aae3226401a556faade2ef2ab6c7372ad93cbe39b8f2eaadf2d3c5f38b9727822c52a13cb53284e2d3aab6c7910f761edc59b4fd79fae2ee43378bd6aad71984ab4c65702a20134ab3c123020930fe0f182a5047115f62be81b7187d55960a8804d0209558eab086610cae048c28a86b0aac314dc2858572aabf0eb4330865702461464358555da33a3acaaadc61102da4b9470853c583fe0cfa122c06506b24f12016c34b05b2) (ReplayFast.packedGroup 6 0x2bdc4af896512ea4612b9fca9d1d025cf4b9dcf572c4a5ceab9ecbf317962fc45d4846b11415cee3b4905516a206f459a5709ae123e2c5ea5739925224bc602573787ee2352b91cbf310de2fc2b1ec3792c795c3e5d8972318115c2e7ab902d2e165cc4b8797331f16493c57b8a9d1d0258943b18bf317962fc46138ba8ae6b0de418b573397f2240c5f78bb3180e30048308a6119d55cc68168c0b17fa300c5fa8bd12e2e3e2c43789031e8d5cbe5fb8bff16722dbc5aa828b85b20a2aaf8cc0b17fa300c6048b3717ea2fac5b6886f03da25d4af8572d981a2f4c35f8becae575ca415a9701ae022f2ab94cbe70d7e2f32b93cc0b17a21afc5f557258eaa2402862cc01172e2f9c5e68b3317f62c5492a90c52c7d5c8e6068bd3180a2fb45ff947b184d5c86b8e8bd0ae3f1f345f390d50e295c766058bfd18065c5c43792d0ae372fbc5d98bc5180219dc974571998162ff47838c02ae2f2ff42358bae9f17243c7c55715981230345e98c0517ee2f0c5f6880f12121d8cb89cd5f24a93d5e7ab8bf30e7e2fc2b88d70f181625d45f5570f92e625fc5f7570d981625dc5cd570b925224ac6035709922a3e2ab83cd5f0ec55c164308ec4ae074d6c58957018d7e2f92b7fc67717c95bf64c0897f172557fe481890517754f469e895ff1616182c5dc55ff8c06181c58853d197922ed43088b0c9cc757fc73185a51e5629b45cc8b3527a22fca731c6771cc62f945c98f9114c22a12affcb9717ce2fecaff8bf0adf72ff45fa8bc117d61cdc33b8f3eadf32f245da8bd1179e19dc79556f7adee246448b8bccadef2d8448a8b68adeb0b6419256f396ba2db45b58b6919d62d92b78cc2d127a2e3433b8b92addf12ec2898456addb07b470d56eb82a2013405d56e98d263d12b73c7391d395b965ff866f17b55b8e012802707615b860798e1f00395b7e0de8357044152a62cc94a8adbb23ec3a485fb0bf2151421156db82c61c440a280cc90e707ac4398792aabb1cfcaae56d9878e1022716c43b1536335c716857d994e467c2d3857d0b495b5e1d2884b1299310e4848c428bab29d450985d4adab16349678f4b0cbd5b4e348858d2316252c41c8d09024204ac967865f1e96171a3f0c8d5119e0a3c13387e105995b4673085a50af62f1ab2cc0291942596231ac56d0c695b3e4488970ad9b50f448056cb80b203cab64c8fd06355b1e2cb80ad0bfd5b163a888911a795b0e3a487d12d8307246494da59df6294c4588da50945485e0b5816d242d5afe03d861cab5356a41f656bd8e921f443d6566b88fa59aab5dc29d04195ae61d684ca9ccf23a446d8e66ad6f239c46d81bd0ec95ad6408939aad6739144078eeead630bac01a820b2b8d5abe4d489db01f15ab63328e10ad57223c4b556a9830e1022b53c3d300695a962e2902500fd5a8e0ff8344ad431f7423c8c30ad3f1b844b4569d87a602ac1a3569b814a0d12b4cc48300155a5e1c583eaad2b0dac00e80ec982b1d2460a56938e661b6c2b856918ae21ccab47c0af25115a3614988d4a31f15240ad8c8482cf059c8c75171879245c2b45c889111600d2b44c8d7119e09cc166568793d626b2b42c84511a55a0e27795e4ad03049c0c2567f85c60d849d4439d873a061a917c663245d268e4d18014acfb04b4040567b8032133ab3cc23f047a09bc1685677912e25c2b3ac02908aa1702b39c753001559c6567966f8102008c0ed566d84de0b3ab35c7dd0f6159a629c8486accf073c18d566584160f4419f566383ae517c3c255cb8db2572ab30c8850582234ab2fc1a7034208eab2ec2e50015288696980931d26397c33b86790cea09140df8a20acb715e44888e74835b201c40181ad049d4d0e43b9342a48b4c8c92256579292595ab2cc0770631595e18c80771aa54ea610183428c8f19bc3234ca1873a32829c6cf45135e04ac28d80288f1b25dc49483b912261e343a0938ca3970e2c4bb892914622ba457b936d07d6320c780825f275204548e5565591f6202c5799174aca736646cd86390fdd34be1f48d2f05f559461b7836d0031593e30d8ef0ac9b1fb4316964b86da248a92fc73324be1ca2b24c93316f54e4ea1581fb001535c66ff8d712725591e3168d1ea7272534a06894aa1a7199421d90d32b154e361c5890706960b644ae8af715ea2bf45048a1515ca267c19283271e0230b49bd82fd27260464284938cac8b09ac12856439c2e41fab1fc9852c7d59060e487829e0f21bc7838e38ac7f0acc910563d838e0c5ab1dc94f1ae2252a85cc7ad21721ebab1cc673189558de00c84c8ac6b093401a55a592d256944b5563384da2532b18c6f512e158be47f81cb074a0c72b16c7b30f5a1f3c2435073913a25aa2dac5b5074a0e9c83945b591fe0c74b1585b51a122542b15c8ff00fa0c72839c8fb00523424839562988d61b245d2549f84ca527a4ddc2611375589e1a882df03ca4c5ab12c903120e2d32b11c5490069332e31e901f199518be037862e872b09941ca56218d261a3c014561f8b021ad4706461d8b1618742e2561d80f6049c09492bd11fe170aa4ec7392939586e13a81de9ce723ac46d8e72a4f70d6493d5619920e016c17e56178d6625b2b0ac98b18920b6c9be5485902e5212b09c1d5253a1e0c28d945eac23302c1dc8b9aac1f245c6558c392ba623d4194560d96ca)) (q (ReplayFast.packedGroup 6 0x2dccbf5c38b25e15fa65a98b4d16862c7c5a58b4129ea2c02bf3c4bd0a2615babc8d7bb2daa054cbb3858d0cae143420c9790afcb15e478953458fb64d12bf1c60f17915f0e0f68c46af77071cbe1894b2f7536de1718db6af770eb4bbc842b0f6a5f8cbf29019006a162432b86e50daa1fa43ec97baafcb0eb42c4865eafc70eb401a86eb2fc3162432b57d9afbe5f645bb57df97ee301439c9714afb3419c5c18b7f16ea2df4bec8b84afbb2fe45e28c07176630346058bef2fb31ce49f14ff3afb23fcc5e157d9afb22e1abedc46b2cb55f664ba8ba717ce2f9449c8bc8aecb419cbb28b86afaf0fd439957c3875a071c2c4865f2f8600bc80c87d91d46503c4a857d582425592be4cb89125e2e0abe1c3ad038e162432f97c32f915f4ebe78b86afa315e451f57cf92e62e12bb3c0472ecd5f261d685890cbe195cbe4802f20325f363ec9774af93419c0179019097e1acc2c483b30f6a0f4436b86e70fb25f22be5cb6717964bb45895067a0ce2e1abe4d5ff170e3d5c215902d1d465f1c20e800aaf8f5bdc480892105ae0d24be28b6717e22f2c5f2955717755f16ba98e9caf8700bc3f49018af8324841fc8732af7f5c446068c0912f22fb2918cbf7180a48c460457bda05a24fabddcf572ee65c52bdcc02f00665e5c2f586faaf6f2c1453593c0af6b23ac4878bbd16662fc45d58b4f17ce45fc58a57b397f22f145d98c0d1802417ca058beeaf634184606501988b6117c0039018af5f12f4289845eaf5b009401383aeaf5712bc20b845aaf533034604897b17395e9e81696252eee257c57b8af5153a2b943b1893f2f272e541c58b4caeef58945fc8b5718162e7c8308c1f15015d8e5fc8b5716e22cec6008b9f20be0b641a6838b15a50cf6bbe8b71122e30020e3c33d038e5e6c01a829305320a8469b858d00121ed4bc9874f0ef6114c40281af2eee3d2c17282e92daa195c30097630242047435989512f3a41bc3ef87e50c62246c30d840b2f475e8cbd2cbb1180a2ffc5e98c09163657445b757a3a0ce2cfcbcf8b812f432e0c42f881116e64e6c591579f97fa2cdc5d78b6d16324d345e855d181265742bcec5e9090d5e6e0ad81531c015e661598b94af2f0cdc49057778b1a0014bbb96d4af2b242c3b4578da05a5e345fb4d6d8c2a35b2a4ec90329395e4ebc987591cc55e4e01781c70b1a002400296d5020a5d9c0129791aebe1162bc7c6b32bfe57c4bc3978f2df62fdc6028b391812492c5ce56fb92e65c32af8d77f0d663e3cb7d86d32be15e3ebbf8f572f0e5e2c4af8af7153a1d8c816978d980a203c604578b96622fc45f98b6728963a0c86d578997fa2fec9258b96af0f2cec6068c01180e302c5b8906103da2a646558c46aef72efc5af8b8d17762f045de8b2910c2537a0e3c009000a071c47d877108ba0eb401291f10cad071e19e977b0fc6071abc2d045170d5e0e4af895d2e4e2194b944e6385420a6440241c7867a5dec25e84af097e0024215845d075a5de40129763004e00d41508803038e398abc0cd3107ad5dfe82297391819398e73183d70fda34a40f056fbadf65df6487891316d15bee47588e9167630046038e8b16e1398e6988e62838f0014082865d006a0a4c15083b3079a1b5c373865f11aa41bc0c485771296071c731c7ed03c1071eaff81b10f6a071cb2993d11cc62e1cb7e96faabff57fc5fb89091785398e5c393d11eae40b4b7d96f91cc61d8c5518b7316462df4582899f2c7d398e5f98bbb17e2217c731577b8012116c22b874f0ef600942869763aec65de60ad81530cb95d8e00280351a6e041414c865f11fe06ba19ec33d2ec612fc018858d000a4b3cbbbd7670b855dd65c3977397122dfc5c0976f856a2e12bb3c11f02095d8ebb1833d2ede5d9abb8c02304a15db63da87df2ed95dbe2c6803100660f74bb4c74f2ed15db65ba8b8916f22e045c18b7d170a11aca3d88a0aed72d3c5a38b4b16ae2d4c5a1947b2eb15da61748900aecf00c419e8009000a11640128105259d5d96b848b3f171256148c25763867a163437586572ec3150c4b4575f897e170abaecc272eb72a946755759969e2d1c5a88c2716855d1e3d981a712010cf600497470e9e1dec19e84e3240d5d3e07780f1024a0212ba6c73f0f255d2e5e0857917a15c7e5df873f17795836b068b2eae37164c2fb433dae8e1dec3a7803300620024002842b2e960f741ed82e92e9e481c1b48025004e041432e86b30dca1b542a4880304a206bc0f1833d12965c2401287e30fca00743ef800507661ed4b8790452e225c64ba68317010a5d6407780eb0c02057cb8d895f15f62a4cb8f8b7516f25d4c776575996ea2de45c08b832ea6529c582574dae1e5c4482283b3070a5b8cba696670c020164b8497192e36257c57b8af514d62b94bab89050b563f642bc8bceaeaf2efc7838bbcae375c6c5ea575599420d7c18b575396f215e45bb5751897e12bc2fb574f85d21dec3a7803300123fdc3e7820908ae06bc0138250ae9b5b8c1fa80f12a755d2eba3877b0e9e00c400480052e865d260828025240d5d1e01980310012001422e83ad08b6009425f81052e865d161ee8cc907b55bfeb7f8bbaae871bac32e5185a30a3d5c54e8e812e7a240c3b4574197662cec6038c0d17f22f546008b71163a11ac82a81ed01260d54b078a98a30b) (ReplayFast.packedGroup 6 0x15c42448dfd30a61bec31497c0b0a73d1430d80450bf537f63e68dfd2c9e613e314976c88ff1f342c683c724e25db430d915f08fd612e2358eb29d4f0b9c753507d85c60d7c83e8316a3bb2eb459a8bfb179e477458b5331a8962e028b9d70d23c21c843bd8771038e1ed48b987df0f9a1f943f19330b05b5f3c5c45331a0ce612c99898452ffa1b4cc2053318d660cf4c0083dd00663d2c2c49067076610ac1ba983d070a32842258d2900161804173933100b201b4c2786d3302a5e94c15982d12e65d2cb90582d920a257c57b8af514d62b942d5893f2e9615e4c16584f867a5efcc26895f15ee2bd457c8e8115ca3becba498512de6613c4828bbf177a436c5945851980a2dbc5ff90db1671613e4a08677177e3f645e0584daf7e301c6068bc51766302c600948d17dd612e2c49732b0935f4c5c45847b08a419cc205845b0862f0c4868b54b087241c4828b44b0832cfc6e28b832ea62d645c08b231d162e12c1fc5ff0bee1894945583d863e5d9c32f55b7970251945915173a3c20f1cb8698010e42071c3e687e3307660f48b995b72ed960f63e687e5041e0da43f187710cba60f4bb68cc90c6e5fdc1a188ff2e6560f62c99732b05f60bc5e25191a3222d5ac1dc50d0832115ac1ccb81306b21945c25829aaca1972b86d1e10e42071c1e687710b125c32ba4cbeb17ce2fa45b297c3165d5c36c008c5d2e654786c0087210ee2071cba483d707b600cc2c48f4b2e1a254432f812123c20412b86d749038e16241eb87210ee25c3422691e10015609603a8073075609ec014570db04a1accba4872107661ed43ef87cd0fc660a45c398352df75c34b7d8981173d60d6b8497c916ee60d4c1c982f12be2de457b86050ba23a045d588a1175960e6b8497c93056257c5bc8af70af229dc2ec8b8108d62dd2c1ad835306f2de43028b74b06b5c24be4982b12be60ce57b8a77225a2de2c18cbd12e2e1782c17cbb30c0a2f52c16c811179d60ae6038bb318162f54600846b0af21cfc42f8f12b0531b4cbfe582780e2015a8eec46b23b96096c00974907b600cc7a581c72fc1608e74188a0b0432e0c4088b84ae931c843b881c72e9211342c696d51202014c0055749b0021c843bd8771038e5d2437589670dce3d2c69b98090f661f943f185891202197c029976720b20484a9182ed063e0decc0ed75316e6606e5bc8b5916ea2e045919819a5662c12c0acbbf176a2d7c5d08bbd161657445e05803971e2e2c5cb8c27173560060188f4b2ef15ff6bdf8b8716ee2e0c5ba8b81170a5eeea468b7caf2330344878bfeae93071cba485890cb6195c0a98f4b2eef00cc1ea57498e421dec3b881c707a65ccc2cc859b1ada5d2432e57339202196c32b80531ad953fe2c689009adb1064005472192965eecbcd858d038e5e44bbb87211ada0f74bfe98032f3635b41ee80330df660047a25185981a5ccc605502d91b6239c489876316cd35b693894ff0d66419cbcd83b308561ed48b98cc9097e16f41b486311ada1f6cb84970f2e165cc4c029733036246126b6d7bf2f1a419c6b6902d12be2bdc57c8a9d1df65d940d897ff300b0b8c18d573bae76002ab12d62530295ffeac28b3eaecb1d9cba0cba917e62cc45f290f717e940b65fc8c0d12065d026b6c8db2e8224445d18bcb16562f4c5e88bcf17922c34007902d209e15646b6574197aa2fbc5d98b1d18162cecbd885590c1234966929124a9ff5e6c2c694ff06d25d0425f9804ae8316346fe85c30832486c00587ed05d65cee022939ea9ff16343ec98049bfb1634c0d865c8e435ddcbc890672f765e6c1d9842b0f6a5d94c0c83dd00660a8414e82932ffa2354bff86b30da612f428987211f1e5204c0e87eb29fe016484d8d292e82607cb9f962515ee2594b91973b154633b4adc8dc52b0a37f2adcd5b9169d607e6028b6f16aa2f4c5ff8b1b10de3cdc7428964b03b60243d9581baece170ac0cd7652eee49c4bdd57e988d63d1abb2d7912f765e6cbb283dd00660a8414997e8b02701140055765aeee5e44bdd979b076610ac3da98130d66332425f85bd0c361bec2a4853b2e6e1fac3e988d505920fcc8199764b02f48ac57b581597ee242c5aa58138b1a1fa4c02d21b0cad11fe2fc8ef1006a02bc23f800aaeef5e44bdd979b0b1a071c1d983db07ae5ff4c029777300718a4c01581180ea002ac04c4af2ff15dde01986fb2eee60243f7861b301f0db44905809895e111465897a7815e002abbbd7bf0d66419c21587b50c3634c43ed977717ee30145ce8c0d16aa2ce4604890b24955ddebbb980916fe5e9cc06c73917056026b12902d11ce2e14c04980b8ec62dfac04ca9919a22584c03c86117056016bdd979b2f220f6cbfe8293054200cc2c697e92ffe600e2e19801aece5b52bffc71d11a95ff6bdd858d00665fee7a58656aff3105c24357f7809a02d2bfacc0510de2ffabf4d7e711a95e46bdd858d038e5b540a997910d661bac4b386d70dce34dcbf3803502a65d9c1d9842b0f6a0a4c1e883cd11aa5fa420b8445089210743d994ff0c625e94bf8cb852fe25fce5d48b6717e62fc45e595d116255fc68168f5712061d8c54c8cab17062de45c08c2716e95fa600580530b863a8c30084bf0c62246c3ed8f6b2fd25fbe5c396fdadfa2e12bf6cb5313022d02bf4d7e9170a2e1c8168b7f1646))) (q (q (ReplayFast.packedGroup 6 0x114c3438aab02b619243b886e70dd61f94490801d1eca2404197815b258a6092be0d82112795ea66e783d69557071c55580070b325f02b7dd6fb2f514cc6c228b8716ee60dcc338b791cc2299c66893311705619e6038bd5181615e479558618c6e42aabc0cb531dae2d42bb0c31d062e0d8c0405745825a04bc18e4aab87f2071c28c86632c46163434384530b721a44bb097450f9a2aacbe584890bee5db2555c7cd2f7e114c2c6877b07665e04bb685f708c26184c338bb117fe30245558c0cb0cf2e244838b53169e2aac5a158618f9a5efc5c18b8716fa2e045c28b7530c23b5abc0d07d2f015f2e01897cab0cb0d84c025761838e588c34983f90b1a1dc4bc489011e3e1984bb08f4ab0c73b5c5c1586190a633aac2fc32730bb2de40498b04aeb35d645a95755980a2ec45e98bff184e3022ba2c7df07f1588e1fc877b0ee2071c28c9206a4630b8cbaa517385c60c72803cbc1177226145c64ff59c8624021fcc1c707f23fd40ad864b0e42401cb118c1ca00f0fe40e38ff50c961c840ad91730d221a1c803851908b21fa491886fb1fee5dd2918c15b18b945ce28c8dd9291e00248b94ff5838e48c4ba286911fea60263f497cca00b092c01a875920093fd60e383f924625d1422285bf097a130c25f851924b260241e783cd1fe960262c698090fda25a415083d52b0224840a6815301da0e0c33090470ffe616e811800ab0b32e1cc2bd29f167d614e02b800ab0130f4c1e88ff59fea5ee644b80349feb3fd401a5745875a376400385992f3548c628c980908bd401e1fc81c7200e056c32586e50e4200d2803c593038e146492c9007097e17da803c5930a32117c2dc85f687f3071c1fc86870b7248c4c29815b2e8a614c0ad81c724620fe4b1086910b7216fc343858d0a32496433183b308561ed43728d370bf600d415098572f7e5ee41eb9859088a1f6419e9007287a0dd46508318b0b34964a4084590f66240400380090fde0bb41be81d119420c7ac2bd8530dca056c0e3851924b20fe42c685b90bf600d415086872fce48c4b1087e924d25204a7f833b07ad5a36150968cb0a748c40e383f92c421a442dc85bf0d0e163428c92590cc60ecc21587b50bee614c22287e90fda1f64bdf9709200e5e041ba8ca120220c7cc2ac1cb0015401eb129006b0a7071c28c83f93013163490d980908b16146c288bed12fa2e72c28c97712ea2e4a803d06717062dfc5c38817200d6026003979aafaf603c3f757cb80660f72918c1c707f21a44b1085b90b7e1a4c343858d0a32198c918815b12ce1b9c37598091a6e5f9c01a89212fae0ecc14c829307a20f3446a81892f96001c0048445083a24043d982ed06f21fbabe5d78d0692419c21587b508b2130c3f687d9304a1d6c73b81a3017609ec0768385170e5bf44a1980b15d2238c4818a152f95602ebc690672dfa24f45748a9d3015609648098252046013cc005825801602ec172980181da0e0abebc7350f663d5a918c3f90b1a071c91880072f831064bcd523187f21634bc481c70d26146422c92312f821f644b485430cc23a8c082462faf1a18babe3ce772f355f06bc48034af3711fc33057898062054c7a58660a463071c1fc86930b1a00cc0178f4b0cc204143ec8ea287f3071c28c83ad2f563764a47845f000e166425f847f07f21a2c330815b24625c54ba2c6fb00665d12b8ac5fb120257c619d8dfb22760f5a918c5990012001c37595231f2f25346cbd2ad1e190fe60e3851908be12fca478dd92f5e5eac1d68663076610ac3da95ff20ce3e5c1fc815b1b2e00d436a86e50fd21f64bdf97092fbe5e348034d978d66419caff866307661ed43f487ed0fb22e247ab95f12e2a30249188d9717fd5c56bc690672bfe0eccbe79006abe30eccaf8890f078e5c46599978917e10fe621581c70a320eb4bd597af1bb2523c22f84bf1f2e419caff85990cc61ed42fb97110fd21f647ab97090d560fe42a59715006a05343985711838e37642cc851908be12fcbd583ad0bee10acbd7948f1f2e419caff86630f6a0a8414e87b31eae5c243f487ed07f22fdc6028c0d181248c459c8a99249632ac5ce83c730a10fe6bc683b3200e5becb88873107f22482803cf57127a2ba45718a9d19a25ec43b1972312b93e5e83395ff000e11fc2cc83b30f6a1984359815b12ce1b9c37586d71a6e00d4a9187b305263d5c46a978d2f8d18be54d8ae5127a48c223fc12302a604120e3c62f200e11340e3979b08fe1dc473191731cc63e5c005575f936a209c4d4500788fe18bc3b88e63038e401c8f0c15b22e741ac01a500788fe18bc3b881c729521f8c6fe4f978b36401c01a4dfdb07637f422b462f8c5e071c23f91e12f361634b869173000e00d496785492ece5d7c7cb5173838e11fc8f0979b0b1a45cc222800aa2e7486c32f8105004a008ca4095e49f2f3e5c8b98458ae1b163432b865b24365d9cbaf462f838e11fc8f0979b0b1a00cc150829905261c8460e8f9709ce002c25f84af097a18bc2e1976700ea01140398e01196200a4b8686fb0fda077413d97d724bd5c3603a829305320f344a598250fda07728f0c3ad2ef21c8401a85890cae41ac2a4948f22e7009caef4dfd804e5792390c2a1210a577a23fc94b23c2600439081c72e1a45cc226858d08a611543ef87cd08fe0f74019800b1e96) (ReplayFast.packedGroup 6 0x4c7cc83593991f6626418e81a3280164de56088b2b26b1ed421581c7263e1f7c3f187711bd260ec3bd9207004a64ac48085930fca166cc9798dbb08a5f8e8648b75170e2df45c08b77170a636c5bc50c9a1922e8cbf18bb4b26762fc5de58c7b18e2f4ac98cc090cee2faac5fd8bf17fd64be0138025325a5eb41ba8d2912d60c6c56780e126521022c96c31d062e0dec040592b91fe197c8f58f1eb25341144a05927891217f2c92cb89167e4c545b9592396fa2cfc5348b729f530fe47d4854709113be65ff8bd318122fb477c8bb0b243635c59f591fa0ce5f04baa591d928223b45ba8b811aee2de2c8dc5930da6195ac8ccc05179e2fa49d98bbeb22f2e0c4378b80b22b15142445913902222cab99c2e52e6563f6c7e8b82b223016418e590f970638e45c0590d8b366382c85cec516f956feadf8b52b213330c5645907970e2df4c82c67716ed05460ac8150b2070ee45b9590194fe2df20a8c1510cb945a68b48bc4b1f71b64c7d865cb1ff60e44ad58fd9cba2e123f0c7e110095ea65c397a916f963ee0a4872eb1f3047478f53b189da4ec2124c249057609ea9d7c4ed275d62f635f8b78a297452c5cd512fa25e5d9a1b0c2e306c20c5a6fed83b08ae37f440188093176009400298bd0062229ac7bc1211e3d63d62c98031225e1ba432d58f3b1e21b64897865ab1e313b436a8656b1df2e345ce8b9327662e3ac76d4d9068963ae32d865f0dd63d2ac74cbe71aee2e9ac73cb4316963be45a758e5979a39ac58a58e39d162bfac70c035319e002a12fc8b704be22c2c6fcb0b165243745c658dd97722f245a58d131621636e2ac846b2766336425158d9968e2d149d98b4ab1af0e2c5b958d5ac2a30824dbc121136d634e480896b1e3e230c090811d080d63465ae8e0d16d1633e47f8205068d63365de8bb5177257cc5d058cb91fe41c42c458c998c244b2a03c12b280d631e5e4867717695a1ec5d8034a7573d2cc5493aa83835a1c0e05799af322cc2c62c03520de002ac61c0971845630636c98b0b17f19dc5f358bd820a58d42a4865cb13b62ec27398a1100a0924c4e58bb90060a6c40458b997a62f0c5aa8d13163507160e281aea25f00bc453912eb16f55f44a358b59132092440258b38206002ac58c65d0e56052408258af8da63bc2c56cb67056a2db2c55c2b51735357e6af9052b1230afc2015881b1025b54c4885c2b153150c7a5559f8db2567ac53d8812daa170c3769766b14b2dcc1dc8b58b147604c2fd58a18eb258d4402589f8eb2092c404512f81fe040c8978028b13b00a4c4dc0730015409e2fd8901015e409ac4cc6573122197a897d12f0015625e6e28b3eb12b23fc1a3833f06c650c2c49c33f0016081401a589182aa5d9ac47c6e50dd2227c01a91d500154d8e079901126c603babd8cbf9180e3034bd88c1f1e69414e5bf9053170562365bf8b832ffe1ce43b4588b8c2e349ac44d21b08b2146432b58878d223762c42c2c311a9620e3438dd8b103195cb8680311e9561fe5bf8f35170561f6c3e886510c22feac3ecbfd10de300ac3dce8f171561e636a854aa2bf457cb2758778fbe1fa422c587585320a4c13d58738cc2048c358578982b65e228a3d1471795478647e875930a52aae5e98b5516de3cdc58d43f98dce5c6a1ecc805101213b4453432f96d620445b641c7838e14641fc87710ef60cbc7318aab23c250843e687e50fc6481c00e858d0d0e16fcc3583dd02ae05341ec900501da4d2e5be8b5916462e2459f8b7517022de458281ed0d7e18249a5586b8b1a3fd28f0c00923c24cc2c1bc15b0069607e32588030a92229aa10c5b928415ea653f8b7895570cbc1fc87711cc61dec0e385192f362aac99887df0f9a1f943f19207003a163434386930b7e16e448082d71c864014bd483cf2be15ea61d983d52b0205340768b3f1a3b2df45ac8b8516462dcc582834d28463474b1f579b8c96259c4015715862e0c7c1738080abe33c7c6858034a663166499850059202411ca1d4aab865e0fe43b88e63038e164c4809331155616e4b1085f902ae013c802800aa663001c277979a955737a4a1084af2e350cbe1fc877b0ee2071c28c8663076610ac55586b302b60cbc20b8447089a57c4be487df0f9a1f9400e97152e125ea436a868d0e361a2c38c803500520a64149827b306e4cc41d583c707e22e245c2947912e6607ac1bcd3119420f5abd4c7cd2ed95c563e687df2f92056c32486b30eba198c1d986e50da600d4c1b97152f52189478c83c730d661bec37987117d625ec5c9587192f225f45cd586f97de302c4c28b9eb0d760945c4895f15f62a4cc358ba117722f04c36d101161561ae5c2986996fa3a3c5ba582591d2619c4878bbd162a2f9cc128b4eb0cf2fbc5e28b57173e556c58e58378f9a1f7cbfe5825aab6440ac10cd391d1d588e3468028abe30fe4197844d088e105c00480071556056c0e386490d661dec3b885190cc610ac3da86e70dae259c37589012a4634dc01a97e705da1ecc1e6968d19525bdc83386b1025a04bc18f87e506f660549e897a52dfa24147b285791cc2299c5368a6b1afe294c57485d923ba24f440897169ecb2e8c5e48bcf179a52345e8432f9556071c32483f90ee2588c34384530b720cbc3e6976d02b61b9448084892be217ea197c1c72c4616e42df869307f2)) (q (ReplayFast.packedGroup 6 0x5ceab99d2930c5234a4949862924ae01f42c680d1310651d425e925ea52703441fc980908b53676c83893c8f371e6c5744aa9897e34a2068c0d12da603443f18de9129512bec158bc481a31f8c3f287cd0fbe1dc41fc842b0f6a12bc06886632c421a1c12b97bf15523674c35833d17125e146fd8b8722764a4a765cb83170a56dc7658ed6a5272dd45918b7d17022e1459f8b59160a15640f68865120e18548928a4f149a2b946688cab1fce24f44ad895d0f2e209c897c3bf252537ee5c4833d16f22dd45918b7d17022e145ac846b28f607b443287969b3b1f7c34397bf0fca1f34c35833d167e2e24bc28b23170e2e045c28b7316b221949b88d9c95531634b66424987722aa2068c4af08aa16343f187e50f9a1f7c3bd877107f2071c3da97331bf60344c2798b10b8503462c68ff501a218c430d97aa81a316347fa9897067a4ec42b885c300b244bc70086b301a25efc39986d303060924200897317fe2ec459c8bd316aa2dbcc608b1a88032ebc5e88b5316321834bcf4249b1ee2f52068c58d276244bc70086b300b2122412498f50bf6628c8af8d2b01a2628414a837f10ba10041c28b87312e0cf48228b8912b62bdc5048b23167e2d64483834d05f948ae58f8e91167909262c693b1225e380400e82490df6053c0ac934b06fe03c2124c58d276244bc70086b300b215c4c7987330302060c0148035313a092442e8385170e625c19e904516f263dc4ad8af7141248ac48382fd16460d345ac522b96862d3c9158b00b1ef0cf46008b3b17662d5c5b88b1d318307b4007834d012618349a758b18b1a6264b6a8f4b312700c4bb3584f8fc61f3430d984e9bf70fe43b887df0f9a1f9425797330ef61f8c22a8dfb3053419c3da8b8729ff2c8c5c08b89170a2cfc5b98b8310ca5ad26fdc58d276212247fa94ff0c363d14c7a85fb120237ec0698920a9ff16347fa94ff0c625eae314934aa9ff1634b7d8ff5312e4ec41d587b50b8644bc70086b329fe012417681ab100a2174453829504f600a403c97ab17fe302459c8c0d173a2dbc0f6902f2f0a3a22bd5d04516f22e248288af716ea2e049158b04ae6712bc22a877b2e660dd4650943d062d5cce257858d0f9a1f7c3b883f92e663b042c6877b2daa47acc4c989331ee170c48d831e9d8362ec9d88ec0ae670fe43b8877b0fbe1f343f184af2f5616343f287b528fe60a47a580310a8214dcb99964f316216f448d831ab163170ca3a807d030a1cacc54cb8930fa3aa4bd458938b1a61e63b88900b0531634811980ba08e002abd5c365300a37f62de8d30895f1f8c3e687df0ef61dc41fc81c7240e37a46fe84aeaf470dbc92f4fd1b05217e27d4c6b32ba13aa657b879b9d0256da257c513004e00943f1983b1bd21dec3b8992b095e1e6c3f1983b32561f943ef877b0ee20dd418d98990b3602046cd80e108120b3c1478291035e16226c5c6371a5112be012992b2f5a12bc3cdc901308a64ac3ef87cd0d56419c3f187e50b26166cbb6848b30f261046c598b131821e6a6c5c91b31f6624a3cdd89331c20dbca1844afb25664b418e859b31310fe60e384af07f21f343ec921b08b2116c01285190b1a64ac480879b12d512be7a7894b129a14646ec8c5104ea1dc490343f9838e4c7c3da97ab0b1a3ea4bd18ea9097e12bc3f68d8b07f2248484d834906ea0da44b698970d66615c5fb8bed17fe2ce45e98b5516de2c6c39b81bd03da182c7e88ea50ba93aa62c6921b08b2622401295ef0dda1bac82c80352a9e3a8a6c5cb870fda071cbd58fa92f463aa498f8d8b0cc62dfcbff8b7d17022e14abe8b3f16e6408460f94b49b171fb425f97a31d5216342e1805916fe2c8cbff8b81170a2cfc5b9902107160d5c6c557f7983e1d8abd1c96d284325ac37686eb19d13aa62c68ea9243611643f780250a325eb41bc992b31320c62754d31f2fde2e1c3f6842b1d5146ee1718365300a24040d18f6a9d531ed45bf8b2317022e14abe8b730e6e240c3b18a9b15823aa47c84fa9af5616340e387710fbe1f8c4808fa9213625b44b586b30dda1b9c3759421199246ec32596872ba32dd45c095d117095086a10891b301664ac4db865eacbb2eb4be18b26a37716342e198992ae24eaa7d4d7ab0b1a1dc448087e30fca1f7c3bd81c7263e10ac3da97ef2cba0eac8dd8663284258847d497a316ea2e1c5be8b81170a2cfc5bc8b7308d615643048907122a0e2c2518a4f149a2b94655991f323a62ecc4f885d20d15e8e32589713152226440082d304f546eebd5858d0ee21f7c3f28901038e4c7cb2e87e308561ed48dd86010c62186c48d980b12da25acc95865f23d61acc37581012fee5364005834503562024bd155d196f22c145ac95d1170546ee16b858d1f52170c02c8b7516462e1c5be8b81170a2cfc5bc8b7308d61564304838b120e46eac05c96d12d64eac37686eb2ae146ee1ab91bb05f95976811965caf57071c98f842b0f6a64d46ec845d08b60eb4bd58025004e12fc3f487ed07f2602c694896d12d65b8c37693290806101c1bf8186b0174c7cc9d980b327b2dfcbff8b7d17022ddc5bc8737325d64e60de992f8af264f2c05d93b2f5a0094c95802732724c7cbf780272bfe24042bb859b325e06c40ed819f033a20248338f570c5e2a9c37f96f72e92602c5fb8bd3178664f63018f3eb277) (q (ReplayFast.packedGroup 6 0x240038447089615c416a97df2df50b5601985710fca1b4c35987b50f9a12bc83397df05a95d56baa906729fd0b56359906115ee3a04355865f20b2008c12982d50546078cc8757df8cbe26de82c9969023a246c39940df883a10642cc8007089a111406f89b6af3f5894bcf8b8881bf5f640198445089215c4017862901be1ccabecd59f30d6634cbb9c7b5085662fcbef97d90fb25dcabecc42b2fb1634e37286e9006962fe3e684472ed961aeacf8417089a11148af98038f6a5c165c3978d17122de45c18b8516ea5c145be57d192222de28c2c549114926de359842b0f6a197c8f5989931024164a0796e90c62246c01189b712025f443ed91852e1e0b8cbf857d1af7e61ac8199764af1f1b6401a570397622f0c59c8bf717da45fc58d56f1abfe5bc45748a9d14d624e4c7798dd2e062eeaaf7d5ef25a95e2ec018b98a78b0db49e2578796ca19dc5af573d980a2ec45e18bf732ae2fb2b94d8bf17d158464b98c0517862ce45e98bf72fa22d528f8ca9d1d021d8cb9e5061ae1264fa7f9d78d15ee2bd454e8ae512722fdc7f98bf4927324e48278b509fe72fcc5a698f317292896aff97872e225e3cbc59809056a584249cd04f223e2cd20b9c94b32ca1f4c3f587e90fbe1acc25e8419083a5a1c20b85990012001c0e3842b0f6a419c8f8942130a205ccaff845f004a28945e28c07181a2ecc5f78bf91802418440b8677127231a45ea8aeb0dca1ba489d8945006a061c1c282c3080d2896012802703b664acaff98510d661ed45128375159e3fcc6944a25804a6144b71972919922892b94d5ff0d661ed448d840520ea3fce3128ff2944b6144490837f26961ba4a7c85fa82e75084c28841d082e10642cc8009000e11243f587df02e62894c7586ed31a52896b94836932d505ce6508375144a05cc0ed983cae531f4c3f587e92e5218c430d934aae531f4c3f587e90b8624841bf996105864d2c8afc6e922bd47c625e84190fd21f7c2cc80072e52117c01291f0ae53071c25e80070b32106420e968732ca5ca43e987eb0fd21f7c359842b0f6a6534318861b20825084cb6d06717125c2c688973eb29b12f42cc8419083a5a1c3ef9880ae7f2e248338f8b170e5cfc57b995aae531f4c3f487df2e522e1c5c18b7517022df45bf994d16ed5ca6b94891b32d7197ccb4c9b720b16146c288c0d17de260c5cf5965897a106420e86d90daa00d4c5d9964b2cf25dc5b9596588321664cb240df8b32001c2e18921024a53f406f8184b2cb1b643f487df32ca406680c865eb2cb1f7c3149880b2c7240c5c35961a80e53f2cafc6050c0e2c22caecba91776184c58957db97522eec5e597db17e15fde39c97f71455386e5af8e1b1615656ec8b895aafcb11ac30297e4b2b3203ccabc73910c2521acaacb45037a2ca2ca9c38b1cfd65264af99491cba5842ca8cb951b0e2d9aca7c5791c19653640b940ab29714ec2a488d4b2932e646c38b6aad0f16648f593b12d0d651e5a98beb17a22f04c7a8b6d25a62c62257d82f095d65165e58ba917ea2fe4b9e947b17c9650e5fd8c07175a2f3c5f48c0330fa51ec6bb5941859a2352c9fd87d12b564ee61c9504b26f223cc42593596d60ee45cc4fbd9cba21847de59318a8a15243d950c5a18a300275dd87d1d7543165fe98f72189647e6008b3b17662f545b88b9f25662c72c8ecc0b16762dc416c8e8ab2332ff44b98c00abab2eb460195d517d15c7e86491dd19b264626b7cef91ade5d52af7d71f0e7e2ff4af78bfe88b71f343ec845aac2358445b658f7972e0ee45b456f9adf22f4ac7ad931178163ce1c58fd8af172d9c5ca83b92f155fcebf98bf4b183276455158bf8cee2efac4ed7ef1eae5e34aff8bf117ee2fd45988b9517e65bfc495885f056618bcc9b559d979a2cac5c78bcf2b3a2d82c15cbbd16522e345df959d16bd57bec5f8f2aa527200cc5d88a6897b034425e9887129516f65bf8b2317020a2c5ac44bd81a20fe40e39293097a60ac3ec87d30fb6486c22c8025004e14642de96e32e5618c448d95ef08061014167802f030d57bebdf95ef17122e145bf8b23170e55f459f8b7316b20e2c1dc92f0abdf486c0128519325616340e383412aca57babcfd8592f3d5d965c18b8516fe2c8c59f8b7310c25aca2dec7d924361164012851932561f6c2c6972b0b7a246cb928f6aae832bdc57a8af9153a2b9477d976503620c5c1c2893f12065d02c35d78d17f230346058b3b17de2ecc58e8c071206156430a8d25209d61664898b58a0a72ba454e9052b09f054405a582b897a4a4c2c680d107f260ac3f498772436009401385192e56186c32b865f23d6416437d80051d4600cc441984ea09300cc824572b8b1a5ca6c4c85c2ae17614475497a9170641444379728a30b4614b8797312e565c2ac27c24f100d60ae1fc80d12ee960a64818b7eb0132ffc5fb8c0916722e745b797ab90ca537abd1c2b516fd12f6949858d01a2620c3149257097a1f64b99579fb1fa2bdc54e988c897b4a4c314925701a2620c2c684bd0fd25cca25ed2930c52495c06898830b1a12f4b99d21b313112f694980d10fda5ccc25e927130b112f625e92930c52495c06898832f3e0494399579f87f21fb4b99982907f203443f697332526113c25e862924ae620c2c681c731e663c401a98590c525e8c7fa91d511fa) (ReplayFast.packedGroup 6 0x1f343f29293003a26dc34b8dcb258a5f248af8f191d6a60945c4993f15f62a4c9948b84a3bb2ee4c368ba0a2bf2e24be49053067a652457b8afb1d022a4c5ba97491d1e2ca45de8b5f03da5d5a829c33d166e2ff45b681ed2e3118be3178efd888a12f2317c0df0d220fe43738e6f0c961464331842b0f6a4ebc92c948122be62ec317996316fd2896604890317e918bebd8978d170e414c79943f99cde037c32486b30a32198c0e3842b0f6a18bc98f86eb0dda289462886970d22372c9628ca9129a25ac1c2826b10ba53641fc8c41000e002420e902d010a24046cb82d71dfa117c7ab84bf0fda2484855834927a25bc485f95ef28523dbc8ee56f1979e2f445e58b2b179a2d1c4078ad2abdf3d5c85f94291cc229b4634988ca8532ca45df8bbb171a5acc5a250bf966e2f045fa8beb32722d4a77ec7b50fca1f8c8648efd217e237c47095ef319a2434a148b4eabdf237c46d90c91ade29e453b8a5318e22a3cc73978b31d224349618ba0a17f1f8c86487b50fca3bf46b795ef217e2454b788089068a246cb4a9703174e2e2c5d08b4325ce2c22b81c9151d622a9c5568cd715263a34c6e50bfa17e2f9c5de8e8f1ad6398277ecbd1176a2f245d18b2b171e3a3c2ac82b31dfa2a42b78d0c91ade57bcb788ba12b9e2ef2b78d8c91cc1573e758846b2b9d57be5d68be917f64ba45df52d196ea2df45bb92e9170135be6018bfd2e965c5c9684a258c5e1bb437581c7263e39bc06f864b0a32198c21587b5144a1ac4011812d025204bc6b7948f08be57fc3f687d9006a357cc5d989d1eae5e343b18aa118d22674575993d20ce40ccbe0837b17862f4c9e88e609adf037c28c81c70c5e4c7c51286b1025e04b437686eb1cde192c32486b30cc610ac3da87710ef61f343f287e330f2481c0038009006a62ec6b78f1931b535be83390c91ade0b5cb7b82ed063e0decc0a89051eca5f04b8f85792bdd289631781c7205a39bc31793af01be16e432483f9000e002420e844512021fbc512837912412896c0782ec8c5f39bc06f85190c5e1a2c34884bd20921074512845f0fda1f64c0f8dcb19525baaacecf5716fe5decc97959cadd75d945c453c59ede2d148eec9091699289606f862f0d16314425e841d0012001c82486910d2e39bc35985190cc610ac3da877b0f9a1f943f19709303e0074257987d2f9209544ad8af715f6294453b8e811526373c96282d304f64ab404295b723ba0dbc0758089144a4ca6c348b76a3bb1ed4257987d21925c248ee8b8116ea3ac45bc462f9cde037c28c93290c5e41249e2845d291e117c3ec981f2ee54f1631793291cde1ed425e84452e0a18bc25e8445265239bc3da8c1d10ba4f12b08d61118162fbc5ea8bf917662e7c59d8b1d0c1253d2b08d7a915ea2bec5728a932dd660a4b088becadd75e145be959b2c232ec45e98e8d1811566eabe893ca78b2e245c28b7d170e2dd45bc957d1d894186ca28bf08c5f4ca473780df0c961acc28c866308561ed4c418687083a567c22f95ff31761f64bd88f572efe41843178af4a65339bc06f864b0a321dc43e687e32652412c40193af2ee6115a9d7c44d09794ca63f187e50f9a1dc473780df0c961acc28c81c70f6a1a1c38c868d0daa1b6438d845700524a4c01a8009095e5dfc355906115ee3a0415d97551a6256da15dc2bb1992101c108826b054539be06f86490a32071c3ef87e90fd661dca40845f003a001c00485b90d2616fc343942126521ba48418901275e46ec69480b3258a39ba9d7c2ed06662482994c0df0fbe14643f4845f0d0e1a442df85b930ee001c3f587d30c921acc0e3842b0f6a4ca4b9f91bb207234a4cb6532981be1f7c28c87e908be1a1c34885bf0b721fac00e948130ee1f4c35987b5183a4ebc42e86fb02b2053c0768b892f522dd45bc8b81302e2c128b9c29b052e1eca816c6eb0dda41cc01a5019a5362ba20b9ca931d19037e25e80070b3210640b980df0cad2aa65be948d16ed130eb818b5485ab18a4396417392a2197c8f5940e81bf05cc25e8419083a5a1c2cc8009000e071c21587b501be4c7cc7586eb0dda1b9cc4c9059281e00d4011811d05aa2aa425f84c3088a1fb43ec81db1abe40648b9990732794066aff8f572f1a627483396eb2dee03b480c831d05ae5f1280cd3d12bfe3d5cbc6989d0ec62a844ce97ef20ce2cfcc4b96f13171357e203932912d52aa6c759059004a1b9c37686eb263e1acc21587b508be629c3008631123641044b5907329b235bc1a297f085ab1bb42cc98eb000e503c98f84190dce1acc20e800908561dec223844d0f9a61e416a8f190f6a1f34c6d4a25ae9660c216ac2ed307a0decae840df82e61acc25e8419083a5a1c0048007038e5f6406f82d5144a5f3421587b508be0094c958aa90fb64f14bdf90672fba3fccaff833d1abe64fa554d7bf20ce5f7401380250f6a1fbc0ed8aa92f5a64b4bb24aa9af7e419cbee8ff32bfe5e34acd979f325a0dd41c28aa89fe75e34b9e8c0895535d04bde98fd15d22a748164a25888e26de3e697fc85ab037cbec84190b32001c21586d305aa5ebc80c84bf0fda1f644db96fb15523324b0849b78da65c24aff90670d661ed432f9899136e28945c4906123763fca80cc02f203147c67ab91f0ac233e3c8338b89170a625cb0842d581be5f6401984190b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec4d954c78726531a068c7b508563a6c06853b9a9924ee2bb2c43d10561d8aa4ed11302d61c5a86bc92f12b62bd45598ae515ee2a7413f949d20aa28ac644850504c2046c29590d709b95396a7288ff0f35539654d8ae529c904760a4811d0309189e3438626a1f721e487d5761837a52723cdcab315ca3cd43cd8c88aeaf02240665663804e598abaac86f17315d3603a933aae935d240eb8c51239d5d2613a88390e96073c95684e72bc95d066018be921b222c2b9fc74b09de55eca54973d8cc2048c95f573b85c61e1418d874d0e9e5cea696c7791a595cc603b831ea6e71d043c84c118b1a30421ecc5270a622b0c74088a0834b4dcc0d2820507b112de2ff84b70bf15c7e4068c6aa4335964b109218ae33166c7794a658b1a2992b88c5891abf3bcc0054a6580fa357a2afc99514ca157a0d2c1a526e5157e25284a709fe157ab85c2e30b263c643a6874f0ee65cecb6457058eee0342b81d34313515bc677d8ceaacb358847005623974219dc5d356118dd631daacec1ed21b60b646399316aaff1664abdc4ef0852200c2a392929b2b36544ae4d5fac42171a60ec47708511e6e33184d30cad131639784c50e590dce1b996588e371a24b114649a8fe17fa25fc4ed1106200a1fcc86f1e250aee013957e84cf2cbc5f490db16c909561a682d903da27da0e3d1cb1809037e15d81c712da03443ec87db003a037c28c86490d2616343e6921b05761984ab285bf0b7211640038105029203b492c964f0d0e1a44b1087d30cc6071c12a8c1d188221741358267080e5efcb0897272e5a0fe4481970117f10fe68228d5f15ea2b94abd893c84ab1f4c3ec87cd3005034615d81c712da12fc6e582bb07f2037c28c80d108be11742cc97510fda26dc1d686610d161a5c6288009000e523c33181c708561ed438d9565020a00c4017929305a60954b7592ad1a22240413d82d703622dfc3cd890930562f123cdcb7f2f923d5cb848769153232ac4e097492b3a45a225fc3f901be1464068845f08ba166400384bf2f5e0eb415d955f0cc21a3408281490e61034615d81c712da037c3cd868b07f2034422382bb0b32105c34b84190cc255942ff8519136e372c3f28007020a00bc1698009006231443bd8771038e10ac949825504f60e14956976b30f2365c84982d706920dbc5bb8b79254e2c123cdc0d1083216641fc82bb01be14640e3879b263e61cab4ad5cf170d57be018814b2c151e6e06f851905760fe43bd80d10b32106422389b70fca002400387710cc6071c3da86610246559408280290d6200c401781492526083c12a879b2c16246c202827108111e6ebe496fb05a609ec1d58caf170e1e6cbe095cf920a2ddaa10d2ad2ec14ebeba286b0a6532cac5e68bcf16c207b4ba6515f977215645d050bfa2d2647a841cb2903da2d7a830d74d0f2e11ac5d643f98576071c4b683f8a05b2824a9b44bd83a20c6a1fcc2bb01be14649d792592c9e1a1c1fc871b0d221a4c2c6866308561ed425e8007083210742228661020a00c49498f572efe5c3cb98948320c10fe615d80df0a321f7c92c964f30ee001c3f487eb24361a1c34896210d26163433181c70f6a1984816977f2aca0414018802f2fce22a49348b892e163444c8b83f8a05b1f7c3f4921b0b1a0aec33080df0a324964b2787eb003a5204c3b86870d2258842df86930b72198c0e387b5183a3104c5d885d1106230c1358269006a55940a4840701da0fe4698831d063e0d2416b83f92e1251bc6af8af7142a3a045bc8b75205a35bc5bf502d96663004c7b94229adf1cdc6bb4d5faf522e221fccb8717124114c918d932f510b2640b8b948577037c28c82c90c920aec37383f88c931f343ec845e87f3037c28c82c9136e0fe43248663038e10ac3da82bb263e1bac376896b1ade523c22f845d097e1fb40038009006a357c44c8dcb195225347ab89011242401c1c28d9705ae0d241b796f11dfa42fc4c28b07254e2d026b7c2bb0dd61bb40e380df07f225aca6c885d263e146416489b70c921acc21587b50ee21dec3f287e330f2481c86482d7000e002401a88991abe1a5c6e58ca9129a4b148038085070a365c6b78e6f205a02248af8985171e2e2c8418b96a2bf2f245d38be721072454ae7502d868a0d2448d96951dfa26145c78b8b160e2e5c2bc94a69dfb2f245a592a7162139be5f48985173135be6b78bd09abf1ac4bf78023025204bc6af42bb81be146416489b707f2071c38d8e6f291e117c22e87ed057539be1fc80df0a320b244db871b038e1dc43bd87e50576481a38dd7bf1b9661ba15dc0090c961a2c38c868d0daa1c6cacf96fb00524a4c35582ba936f1f7c3f4845e85930fe406f8519038e16e42df86910d0e26dc16486e70dd26144bdf9877000e53e484149b78fa640b4bdf42c981be1a1c34885b907f2071c164892128425fbc9d7837d1dfa1fba164c0df0d0e1a44b1083f90c9614640e398512f7e4ebc82482c90fd25204ca597e70df649a40a788a9080e18be135880887f3037c32586b30a3210ac3da8e6f07f21b9c372862f136e1f8c3f687d9291e4a4cbba8dcb1f4e5bac1718b8916fe5dec48497c920a60cf47ab987d16fe5c44ca48af7153a3a043b194e9101e2cd40f68b6a936f18bc1fc86e50dce1b4c73780df0c96192435985190cc61ed422f875d0ee2) (ReplayFast.packedGroup 6 0x217444788bb01be6064a45858d1c02198c01a83d3079e054cb7b866109a62e045bc8f57170e65cccca8ae930fd665674099d0b2e73d5ccb98aa7156666465c18c8916fd65cec748d77318f260c5c5548bb03225a4cba87eb0fbe1fa43da997321922174cc898c7291566465c090c92bfe3d5c83399d311ee2e0c5bb8b8716ea2dfcc838817141d60664b488bb01be66544b4961132ea25b4aa399730fbe57fc460888f10ba3d5c83387eb0fd21ed4cc883d50cc6053439886010c6e522c5c099d311ee2c8c5ba8b5930322dcaceac43b2fd1522eb7b885d17462f4c5da8bcb2652522c21d8fdd154d674eb7b9753137a31c4ce8cd7716e9673e2c686911a3539264b48e4912d967364268695129566564b488c133291a1608c8684ac6731d43b64e499c9238a20fdce810f2d07160fd81c52c8a58ca327cc510c9e2104c4f54e9855607cc1f494e9195628b2ce5cab1157d4cd604b805f26693b7e47888ef0e6e3ab4c978a0b140a10d46388c391afe3b7aac4c6772b11515e155886928ad67265c08b851706217cce3cb85164639a45b959c5971a2d047498b06b3872df45bb8b3f16e6091458259c18a8613cacdfc02509e566f65e792ed162d66ee5f4816d162d612e5c08b8516ea2e0cc258b78b0cb0754c3259b980121d3478659b78d1625a4cd499b70b36392c4b6940f337238a2cdbc9690d1666dacdcc5430cb966de32b85431c5225b2cb6cb7d16e62d645bc996d160966d65bb97530b515dde0189776b36700c400384e9020a19826edc2751bb54bfe5c08b8516462dcc15992feb363252c61987fb0cba04844a759af96ca2d7c59e8e11160566b6c3a83d4b3572e045c28b831022416acd4c031005e228a7aac27906391a3695f87fb0d1a3d52c59c661313e62ca7aac0ff0cb939262a38f54809b013472486610a1e196acd3cae5320e618acd2c66330c5668ea5482bb2e794bfe59192ff16b166862c6973d107a449c134c26918815cf627794a92e7a5a0accfc7410e86262c61191bd0bb1667647e8773062d666e0e7800aa0b71cfc82d59998d26588495f912704d22012c31d86317096596cb2896cb32f25b4cc6c2a12d4d405e2769016b2cb0a842c9996b19223d5401a5937829a055c078570dae1a6632af0c0250a3a396a25fc74b097d1f863a5888110625784cb2880531421f849349937049d66563438cf126761cbcbb3c1492ecd664e09083aeb3232304447872f331f05341ea4e1b977a420c70d4e019c024cec0a99766b31b3804bb3933ab3171d2c731880528121e12cc4cfef097d661e42e8e90b30b02646114ad990362b62cc0d9811751660eb948c04b2df65bc5e7598197e22eecca78bcab2ff2e045bc8b752ea63832cbecbbd176a35bc5d0597b806200cc44683d512dd38b65bf8b3f17062dd47168b76b2f325a4cbbc8bb129565d62c986e7329a58444b6888f32d600d2cb9d61112d225b444796a6b2d71b9c0ab815332d61982cb8d90730fd65be5cc8be9162e2daccb6c16d27e165ae25b8648b2d31b5c34681810e5d65966c886eb0add578601280272bc15a1e3ab84ef2d0d658e5fb8ca7178529960118a64928f641c4a359578e222df2ca6c6e712d15786af080289bc716646f140a38146002aaf0c4e72bc1652e6388efb10d253a414088b28ec3208c4d493f305fe44243b085aab27b1a442c6894f12964ab428d85113273626499d4e479c8e512ac8fc737194a297c3b1590f8b260bac05784b70c9a015ac77d5610ae614f440158e798a20b1420154ab901e24bcc9f8f071f7a2bdc0f182a5153a52ac11b58db89de002ac64c27504e208dac11c07924ad48c62c9939286e30dc41cf869518a20744162982324620c5c1728215053a100ac5fc371073e1a4462886972e2b0744b8a58b9b17a2df2c53c59305c643c4a9090df0dca1ba469b55dbabb65762c4ed2372c412a1e15a8bea8d0b00845438684a72716642cd9392a25744ac625588d824a049c18c45678d12159c394587997820ad45e1587797a20ad45e951c391aa470c4035873940e3ab2bf8c8c72fe2354ac36c76919a63ab2894c15b225161ae16c892f0e6e06f41a690db0b43168455355ad85862214ad64e5b8cae396c32e586999c23a82c1eca1b065560c65098324b0531a446ff94d71296354c7a081212daa4ceac12c84b0742254a842cfef110a42122d0ca9b140e16844cb582386e2074411b58178b1a17027d7c92f1f5d60565d186bf174d435e5d6886f12b6435cc11550b85d2542abb2c1ff006927b621d873715362b94653976513da531c0db89a9135a296488484e1132e0b744c7846508295dce2b597729dc73b8c60f89ec8afb10ec39b86c30d8a183cbe68677281660544168ae9153a29ac2be581592521cdc4f694c7135226d443d9803154e2bd4a74828912b9600e21d8a9b19ae15f2717c5a70b4a019c717550d83625432b41c0090eae5a0abf8c1270e5d5f9e096831eafbf24a457491cb2fb30eec9dc487990f211bc3c854f7a38a20b4a7b57cd90565d94a7bcc1f29ed30768e28c1f2f6120d63ab84ef183915a641a84e70ad2113c347851e8a4b14943c857c5a55a2542bb9c83501be5dcabd8c82d071a3f226f1c7571bc55ebe49486c30d8a3084624867d071e2502bcfc1eb10f653a2bb9c83509ce1a2428f54ad855a52b207dc9db1312)) (q (ReplayFast.packedGroup 6 0x5e8ec2697bf056a61e45d7940b17d555a621d8bb2a39b09bc138831c8327064c5c346858af2245421d86051ade5fa4553882510461a120c9c193056e473442880df2ad2098ab1bc6331a6155a698f8969335238a464884e30a7a150cab4837919462484b1b9777194265a40148e5b058a1c94205563785c64e4c48097c70cad55a63f796530c6658da8e6cb7f032657fc15b87b5239a1fb477c931f12d2217444c88972d4e5bdc5c2882116ee2de4cea8b74a6ab344404499d2a39b1cdc0c982b70f6a1fbc3198ef91a5234c44b496f710ba2e14abe8b2316e62d644c08e69154a3a428aed56912793be615b82638afa2e220c9c193170d067e5f68bd30c0615e448a873718122ec421d846b0ab2553477c8f390d7a1b045278a4d153632ac65387631ade098c8e64193abfe0adc3da819f20ce5e345c28b8316f22ddcba98b7f16fa641c42f8193122a180c4bf893d0d822ba45768a771526176c09b87109d5f2ee44bf8bc0833f57fc15b87b5033e1fb45bb8b7516fe10ecbf1481997a22f245d18bb51042502a0cfc8192bfe0adc3da8b8516f22c8c5bb8b892ea62dfcabe8b7d320e25fc48a87370c06067c5ac81ed1c722dcc159835121f62a7450a8e8120423a440da885d197a3abc4b850fb86a20acc4bf8a3115862ba470b8f911e624d549608869071e41fa65ec6030e6e24544bf893d290656245748aeb15de10d41708a771d02652c4cf898b197a385c6104e3992da25a4667c3cd079e5ee20cfcb7f16460d94a728db911f6166c2cc8b730016067c54e8a6b2042333ccda419f85c62b0c5748f9126aa21741c28971062e548c0cf915c999f06c402c980490330adc2bed7a317090b561b282b51c72300a15bcb81103236445c48b87103236443f487df0afa0b544ab82b716fe61442c69785121e1fac3ef87e90f6a240c39b8b7916462dd45be8b7329fa11ac30486bf183a333ca728b3f2ffe0d5c8568b0525ba49e454c91cb1ee60ef487d4ccf921e2d646679050a6c701ec1bd863126c50ade3ef8b7f0afa0b5479d87e90afa255c15b8b74b07b3a1419549578c3653da15bc73707be20642be82d50b1a3644bc2890f0fd61f7c45587b516f22c8c5be94fd08d6182435f887b12ae2cfcbff82b7160a18c4856989716b20d34ae989ed9d4a2a9a15bc6bf0c1211ac39b890f001e0d6c96e8a9915c627c471b91c51fce0adc112495788d62c8c2c694e521362d6458295d31e2241ea2bec7df2bfe15f44f687df16fe1fa4ce88b7916ee255c5ba49ed8fbe27b45bf5803a5ee48129e9cf6701260d54c1e8a7c93db1fa440c857d33a21f7caff8d912f0a243c3f587b50e6e27b49e98b7916462ddcba98b7516e62cfcbff846b0c0a10ec60e835707163cfc6c1944d0cfe5f7a9e9c8191b225e143ef95ff0afa27b439b87e933a2243c3f5801d0f6a4f4c5ac8b7916462ddcba98b7516e607b4959846b0876181495c8795160a0224553837b0c6e03bc926ccd724994f4e698836529ca18dc2cd8599300652924f6c7370fd26744bb9890f0fe21fac00e87b50c7a2de45918b772ea62dd423586051b06640459f89ed149e29d455393d30bba574c5828089228a060c31b80f0b2030dd46508d58aa1b18143068b0a9ab310ec6ac82d713822a645338ca72a1a16aa6acc43b06320c5c02c81b11ab1600ea1597cd833a002a2bec57d1e7725d45be457d9e761fa42be8e829b0b243c2358d849d072de45bb8b7516fa641c40d4ccf9d06574a2bec7df103236443f587e90f6a15f4a7b891b0c4a333c5ba990716e62cfcbff8b05324a49e45744ccf8b26411ca72990128fe198432b812305763fbc1d781db199e5792a7bc59332e617e2a72c36529c915f63ef95ff10323644bc287eb0fd21ed41ef99d716462ddc5be9907167e5ffc5ba94f70e6e5f34487843b0c1e15f4c018ca71e7e3c8c5468aa715ea2a7447b87112f3e257c7b9917f027205bacebc59306ea411ca72990128fe198432b812305763fbc0ed96832bca002c02396c8b203164c823955f0bfe60fc6f1956b0cb6604c27382bb0d6204bc81954e5a08e0b8c8dd8901273e1d5cc09548b82da033a82acb8310de5ea240ccb81170e522c40c8b88918f35dca728aa690332e0c31e87b50fd2419c40c87df118e2dfc7ab858d20aa41f443794fca0fb243c5d3981512ea435a082d0ad20fa1a3c32e984f020a054c68854fd921e2de46bb8c7115f2640271cc86f05c653945538af51c72512c0f183b30dfd41568338c9d2c9e11845c1861b121e240c40b886f11423d1c553842b15ca26bc81285c50cc60114a8d893d29fa25dc5c94c1f983e413a678d1a12949231e5c387df16fe1fa45ba87b510322ddc4638b830876205c82a8c6915d657ec5be48c7a9162e2240dc6bf1511206640c858d0d0e18a439485c1118e037a40ccb810fbe522c3f487b50c7a6744aff86fd1eae5c245bb8cf117a630346028bb117ee15e4302846b2fea10ec7a387911032206c553868599ae1a147304cf196ea2dfc5bb8cf117055d9e5748fc899e32de421d9055153232ac23588a117110b562c6868719e218a416a97670b85674e95c85dd03c629d419f82d7132d1a1634285aab3a318842c98d2732e717dca3f956ab0332eb44378bb2ae475c8c5fc44e38062009434484e31cb5522e3ef87e90f6a25b4cba961112d2) (ReplayFast.packedGroup 6 0x113c0829625056e1ed45c2882116f22ddc5ba843b1cae5fa225ec44f020a0adc3da863d1b725b8425e86fd263e0ecc4b4907d0fda2e1c5bf8b8510422c8c5b98b3f13025faa83ec85d2c4a41f45bf885d16ee2e144108b7916ea564e48a9592adc339244b695552aa65a9a25ec4bd170e2dfc3f687b5170a20845be990716462dcc59f929b15d252d225ed6250f6a12f4b31cb7f2fde2ddc5c2882116fa502c5ba54fdaf7e53f4c2698f51fe60ad4b7f562388763a72aeac5930cb6195ca3f983ea9fb5efcbc6984d1fe63cccbd18aeb17ea2ea45f296f117e5519614e8214a73b30244328c0ca0fb30245fb8bc317621a145e950618e6e2dfa753c51d10b512f65fb819f1785113e15b819285ab2f445e08a6f1631064e1318b86820b064c16a9705089e343c22782d52e0a04140c982b72c42075c89384bd06ea1dca25ec1932c420b54b8281d7224e419c3f189570b1a1bdc53287e5020a0adc3da84bd00ea002c3a699b30f0a123440690af09a62e145c196f70e7e416c42f8ab5118f3a04cca9328889f064c16a97051dfe29943f287e3020a0adc3da8957089e62a237bc74f0ded12f60eb96c9246e1e12227d705257e65aa16ac193056e0b543f68379118e12f42278d0f9c0225b2227c2b70326041416a88c70fda0de425e844f0d1e58840e88773124232842dd831e897b1634753444f8b1a411c1bc98130fda299425e844f0015231e16a83790fda04140c982b70f6a0cf4687906710a2037c77f88c71ff7186c49048c7af7e3d5c31e994532865c3c7fd987d20fa231cc3b4ffb98162ecc5ea875b118d343e1bc87ed0b1a0adc6878ea7a436622406f86570892216c2df92369a1f1fb44ab83790b1a2994227980b097b5d341738075097a5882227cde33366123216ac10503260adc3f7862d05aa113c694877392da25a4bbb8e28889f1634823877301be113c222885b04f209dc753800a8ee71634823862d0b82171403a800b266225b216ac193056e041416a885101be3bfcbdf8d0f06ea1dca687cb8916fe5dbcc04477383260adc3f7862d12411d6ec3e885f180d0b5615b87ef0b1a0b5406f844f088a216c13c82771d4e602a16ac2b70fde18b42c685c500ea411c005904306122482082c1930b1a0d9417182d52e0a1f9453286ff2cc6588401489af2e9a17043188105075e0c5c0e7939f00161394c2741058b1a0b8c1b296632c421704318974d135e2994014875b039e1e1428881048eb70b8c1b2939f1a1e02d237fc7730ede5cea16ac2e306ca064c2c682b705aa604c4808eb110a239dc06f8a651ff61d6c0d481a3195e1bfcc0283d300f602d27fdc2e3120266cc21395232ad63442758c96d12d2555444b96a685ab0b543168d309a1f0b8c01783c9041e1bfa16acd0f10a2037c77f87b505aa3ac4b874eff8b1a1a1c31485c085ab5efc16a8eb18c3634c216acf5706ca5c24ca2994305aa302c5d98bd510be231a687c2e306ca163482394e520861fb4c44800b2e9a01d4b1081d13009064e0c98b8689c7048c78f41939d62064cb8282b71dfe343c7248f65263e25a471499a90a7a150cbbb84e332d20dd46948ca10052396ccce81d70e4a3fec3c24f65856e2e147b2897f16f93d963f187b5056e1f94b7b896910ba2e149aa89051eca669c5538ac120c25bcc0f6965d184e2cd29aacbbf28ca2e82687ceff1d62064c3f197050e964d54ce8931f12d2226444b848d1bc6343c1ea868d200a1e142cd999aa6ab064c3a593550b26668c80253559d620adc4b48899112e4d5468796fca6ab3ac415b81931dfe25a442e87e52dee2e143f187b51c722de45be8b2316b22dd45b9846b03da1564159939d0f2d3bfe75881930fca1f8c15b836505c636e4b85935529fa328ca52953b0b123bfaa7ed7ef170a2e0c5ba97bb28cb2ee4bae8bb4a6ab0b8cb82874b1a5a3c64b9d90bf8b361664ccd4eb1970e3ac42c990bf03261f943f182b70f6a4d54554c33d15524c447cc96fb08c22e145c188111d663a0456199c895535efc5ba8b8515522e0a9aac1930fca0d94b858eb0a56b4ad43c84eb1970e42fc0c987e50fc60adc3da8eb126aa2e245ba970930fa2e144b98b8316465194cb988111d02362c56199c6a6ab419cc2697bf21925b84c3e95cf2baa1cfc40894fd2c453ac65c48b7520ce5c24b8e8eb130fa573c5bc897306ca11ac5c18b772ea61cfc302955d26aa0ecc7674eb1b0fa0b8c1b28bd118062f04ba58baf2e2e18147588aad13ce177404498612e4f54ec9cf571da0ce6134bdf90c930fa5b84aea88112e3a2e9c5d08ba314fe364cafd571d8e7e61f4a7e55d5ae12650c5e788f32ba95b868648bd12e965c9cb8e50bf83265c1415b96cd217e2e1ab66c74b0b265cfcb6650bf856e064cc8087e50fc65c14cb5883d257e605438d94a92dc2675485f943d06ea34b2ceac7e332020cf4b82996b257e2e145ba88650fc65b843f287b532e72de4ba98b2316b22c1423581ed1ece3c443cb590b85ca54eab70c37b0c6e01dc0bf96e0b02b064c15b97bf1712573c3f19901170a2194b8287b532d62034b11990b16f1588ec0a96232b662d72cb5c74b0f0a55fc0e79710b2031d2cb82836505c63c64696859b0b32666c3c2419383262e1a678c36519e1064e0c98ef93027164c15b8c8592da39244b4996b2aa63212be3d8131ed5))) (q (q (ReplayFast.packedGroup 6 0x5854b0491a10b260dc408287b533a253dc68d866316fe1804b7056f1a4c21692b70c737167e2ddc5918b752ffe2df4582843b22fe23dc79f5615a15258263f48b84a15304143f790a91c961a2cbf8894aa15304143f787b521522dfaabfcb8925c72df44be8b72a1531cdc8648b892152198c5bc975316ea2df4a6b846b0d7e645c78951bd96ae2ecc59d916925c546765e28bb912fa2e32854cb8916f22ddc5ba881b16f9159e485890916890dc608287b5284242a48de85670fda46745c0844f2bb60dc22b3c567170142a68548b80a8431a2c725894b255a144428b98fb2bc10dc6a10994481c70de46e58d61317e0dc46288d9b01c648daa7fcb7f28430cf45c4886516f22dd4a7f8b7ca33b0de43f681052baa53dc34a869718a218949569714a153159c1bc87ed020a113c3da919d284246f4854957f0d1657c6c3093931a3555fe3ad8f572e126514c379943101e55fc5d98bc5290e2fbaabfcb7916ee2dd45be955d8d7e5532a7fd47b1add508617181050b263e9caed8d1b1cee1a5434b8c5103a25082678d7791cb5159e082844f0fde33c45c292f70ace41f6c37907ca92713cc01286952aca196a2b3c6331c96159c95652f7889e372c1ba913f073e35846289653033f09dc91b819f062d33c68548105089e1fbc8ce963719e261bc97b91bc99e30b8c1b28105089e1fbc2c98fa719e212dcab581a3084e5f1a97bd709233a1ed4948529b977e2f3c8c38be8a5232de45c48b7f16462df45c18b730d7e0acc4078fbca37b04142278b84a33b0b8c1b28dcb1ac21474a2f827718a142a6aed8104a0fb2e247b2cb7f16462d64bd58b729df32f945f78b2f16ca5eac5c94c6bac863cc2227d6d718a258ea082c105170109263f283650dfe3c620d2c2b31a5d067e0248080820b2e1c0828249312e067cb82844f1dfe0adc3f181a5097a1f943da8c6b20ce37ec5c297a1097a1ed45bc8b5916ea11acb044dfb96a62d2c5a197592eb62d42635c2b7033e069425e8249020a625cb82844f1dfe16343f2874b12022cfc6358dfb0c6225b41d98d1c9bf716342e085c52c42012489381cd05d931ae2c6896d1c020f341e786932be109265c3819f2e0a113c15b81a51b721f9408287b50492419c59f97a1170909262c68248889f0adc0cf87e3034a12f408287e5089e31acb7b896910ba1ed46fd8773265638c6cb98b749bf71f8c25e96f7263e25a4150885d0fca1ed444b8b75006a65cc0a686372c1532161a6835b160531ae5c38db912d221743da8b851d62419c59f8b2316e65ad45c1444f970e0adc0cf87e3034a12f422796f7020a625c86498450fca1ed47b28b85167e31ac71c8b7716f22c8c5ac8b7516fa5f8cc838b7325a20d340f68437085a0acc1c5916500be019c56f83b3076a46f44b8898b2c2a21746568fb295bf2b7ca174c6b9c725bf2227c44f170d255e48a8b78889f0adc0d28db92fde067c3f18b8516ee2dd45be948d1d622e0a0d2c19f0fc606944ab8b87034a067c3f199d1089e0414c4b9045308a06940cf87e50fc65c1415b87b52f7e5ff45c48b3f170a2ddc3a5886516462d645ba8b7d320e53dc1a681ed0ab218948ae8b05101a31ac4fb444f834a164c0cf87e3056e6744bfe874b33463fd20d2c19f0fca1f8cb8282b70f6a06942c68eff2eda37ec124c74b33423fd20d2cb87020a067c3f287e3003a0adc3da844f034a38c464296fb17122e145bc8865167e2c8c5ac8b7516e60d340f6846b049138c6b8487b5170a2e245ba886532e5321631b818306fe582c0189478834b0adc082819f0fc6113cc229705034a1f8c3f29045308a5c243da96fb16ee2e145bc8579167e32145c494ff16462dd45b988650e96181477583570716395c9cd880d1052209c3c297df036228249484c858af2411447a8b8916462dd45b988650c0a3bac1ab939b1aee20a44138e812fbd06967188b85034a25cc5c441a58fc61f94c308b85199218041b490452e125c143da8b7716f215e46428b2316ea2c14235806525ee0d6cc01955d05fe0e145c181b1034a449c95f8181080a102c1e382ce990b2e245ba886508d63212718ccc90c0261841b490452e121f943f197050f6a2d5c5a99193163e2d145a18b47160225cc2358579001e3214aae8b83034a203441e92bf0e360604397854d1162642425341a58e961e14abf81a515c2202440284ed114e0f1c8ea8e31067d395e8ce8d76990b0b5c47a8ecf076642a4ce9444fa1925efc5c48b8516f22df4c8386bf25a1067e15b819f097a113a0cfcb8716fe0adc082819f0fda615c15b8105033e1fb4bba8b8510421ed46dc8b23167e2dcc1ab838b25362b4c5749492833f2e1c5bf907d033e3be415b81052de25bdc5bc8821190a1ed4b708e56ac13426c71c896d160a2e0c1d98093069e5822b70d6fd12fe25b44b4909b16ca2e9c5a583b310ba5b8458856f1a0fa067c77c8c85056e36e4bf78b79104232143da89151caf2dd45be85591cae3b0c6b756e19e6e31cc6b7507d856e2e1277cc19f020a589415b8ef918122fdc5d88c0d17a61cdc2358a7b154e51ec54d8bed01a23bfa642c58d0d0e3bfcb86921b23d5067e15b844f033e12f62c98c84833f041425e82b7033e2e1c3f69856833f113c0829625056e1ed431e907d18122fdc5e18bb117a6067c37e8e570d0941f65bf84bd2dee) (ReplayFast.packedGroup 6 0x1ed431e81a50fda1fac25e90c901d20714c4b877307aa5604099814d02a632b4331869718a23df41c28e2d1ede34745fe8bbd17e22da45f38bcd17562e5c064834b22ca10ec2ac8b1500b2327c1c095f114da003452984a89a3b3dbcb7b90c91d323ce480386858d0a2e544c28be48d0b1a144c28d1c9e733dbc1c2825722560d241c08b7f2dee43245bb86851a3a44c479c8579161944ae7b7838504ae5bdc8648217225652fc3428b792ea658261628b74a2573dbc8648ba917762e545f28bcb16ce11ac2ac834b266a459402c95f1001a4ad4253898730e6293a79cc7370d7a2e8c5b0843b290e15641a585a510463ce4a748a7108d233b489546bd8e6e0b145ae834b266a4594a7480670d7a10c661184310f2134765c58d1d171d52fe39b96f721922e845da915f171a2d7ccbe846b256a2abc0068a1b297e632274ccbeb17a22ebc5e08bf5087635bc74c8c9e9c5b43245a78b53168a2d345a38b43169634762bc82c588d6156479c41c58fd604144b481c51296253c7038279336221520e2c10512da0f4c3f5896905421a5462882c51c525c742a1847f0cc223ec47f81c50b110b1615097b881d306943f583710fda12f48648361020a25b44b4885d0f6a36e46e5837d22da5bdc40689211eae38a431d854329fe198c628894904ae0b1413b840b01d208dc0f18c7d1ede2e043c98e2d154d31f65a78b45169a2d1cac88b42834b0d841b8896912da0eccb0487ef32ca5854b9f9897034a2cfc31c8d1c834b04141b896092c2a5cfc3b9896d12d20a841ea8153195a4cc4c4387ef32ca5ddc24786950ae60d84b7b8b8510ba1ed44908349034a5d64bad84c9001a31f44c28b7c995b25a44a587fb0cb90696082837112420d241b096092c2a5cfc5c2896d0ee6625c1d986971efa0e1459f8f6f16465ffc0d28b728d7b06dc7d98cad1d5910c67898aa70d7a335c218576db16623ec4044c7d972a2d6c592873703da06f41108c7d1d215cfeb0a9609170a5cfcbaed5ed16f95d6e5f38985172d5d665a0898516955cfe1b8960912d20d84b0a8eb110ba2e14b9dcb7f16462cfc5b996b317055c767519492ae2b2d3458f8f9116815856b0487ef06e204144b689691b9637b489f916d079e38a42a1853d29fe31444a482732c2a246c1bf801909925c2e6ec859933655856490840b0c72061ab04c361020a0dc44b4896d05421fa41828d911ba231dc00e99790d2a1a5ca9183d52b0205340a99493010a57c448d9800abe32484075863aa927001c2cd99c10cc10d861b8810512da25a422795db1c52150ca7f869529264ab4af880e306c21dcaaf8c10506e2113caed896912da38a42a194ff2926594c97b877306ca5292a7fc96d12963e1c67854938d2a3144956902f84ee25321b8c10506e240bc3458e4b339a252c41c8d09277704840938f530cba14dc397502f820a0dc46e787e50fc65c143da907d0b2653dc48d86252316131468d8c51129209d489394510f0a23f43a6800b015e2e045c48b3f16462d645b98b83205e5672057c0af273d41f66e787df30de1f943f187b5170a2e045c490c910ca2de45918b7516fa2dcc23586bf0ab20acc9148abf116d13168c599cd255912de3f2970506ca09242cd859900160b8c0e7953b2cce5cec03b8d0886e304141b884b70d16392c4a597f104f2272470383a910aa0484093865d0e5e13b426285709393392c345913f19ce31e428b98fb1cb512de4e48371020a41f425b87ed0fd65754a7b866318a2180448d862500364eeca498b84a777314434a8dcb19ce0b1413b98e7046e497620597cb029a34da25bd07d0b262724082925d0fd212dc311956b0bee107c29f93bb30de2dfc5c48b2316b22dcc5c09415af562e129ddcdcb22da505292ed07d13920dc43da95d529ee198c300862517025b845bf50a996ae2ecc59d917f163941f64e487b520fa1fb43f58b8129fe2e1283ec9c906e2041485487e924ba2dfc5c0970b22da41f292ed61517f942a68548b80939304144e487ed06da57c44e4836d0fda58241b8810524ba164c8d094f70c02346c3318c512776524e5bf88ab30de5c4ca498b80ae2722acc378b5717662f145cf8bef163a55ce21d85592a6701940b68998a9272ddc5be801b16ea219439b843b290e20344a698c903c63e545538cd70b4e55cc59f53bb98a21a5c34a836d19ce0b14c73840b0792061a92ecb7f13921fb4b04837117025c2408289370f6a18f45c485678ace4324432925d0d0a2dd421d85592a662de2342cba70d0a2f2292ecba1176a2ee4a3d997c93935824455832106e204143da87ef092227244d3868b0c66392c2628cc924ba252a4e4c593096e188c057956b0bee107c29f800b05d23e9c3ac9492934f5c245bf8b81013722ac39b856716ee5c2c8b6986f167e2e245bc975316465ffc5be8b7310ca1afc30182b31e2611b4237809b134e0e144a8880d338e298475049a785660d5c35f8865139219e433a89a693930acc1ab86bf10ca1cdcc979433087a269e4d38ad31a5e20949dd49a791e20b7416d895b131e2bdc4d688252529026e1ab86030d7e198c628992f25ce50cc12b843d135a269c4e48013044a27cc4f88cd719a235fc8cf93ff0136461ab86c63921555c2e5c496ff967e2e0c5bc8b2316fa5c4c7225609ac121fac5c255f18d166744af856099702)) (q (ReplayFast.packedGroup 6 0x335c6898b3e81cf15b431a872901ce4ac4267841731053a0e2b687310e5204a438d8185006200bca778e6791b2235c41b88a89c1315e468ec35b19c51c9e165823f04820674b0d81df081609dc3934cbd8e6e284c50b8a15132e31c457b85830b0a21e43b68f6d18dd206674092790eda06c49e441c586960d3c5834015970e071400a8db91d063a641ba837d30ad00565c38b8116fe2df474197ef20c220641b28b7706f6516caff80e9002a164caaf9563226e2dd4abe940a802b2ddc9e896f7160a00545ac481996fe2df407489230c023a0c65e86250c722ddc5c086772fde20642bc9609170932f65c08b770cee418407489230c023a0cbf795ff197a239447489172b362ba454e8a6b1cce16a402c8d1d1f565b245ae82bb05c6580c18c4d1d922a5bdc5e89541300932f65bb906101d2248c3008e832fde57fcabe8b0528162dd47d5801516b20b8c4a48d1d1bb6155e33082bb0a1e580caeb86b0802b5d4c5bc8b7302da2e143db957d0cee024c1a9801511e23824c5b92c1071e32f454787170e2215442ab86c1135241fc94b994b142d32f65bc80932ea61cdc54e8a6b142a29dc3b199b506520c9c73593f9197938265bc80932ea61cdc5748aed153a29ac50a8a7715261d8ccda8329064e38247358cbd886a0174a66401586a6024c0b6940b0f6e1cdc33b959b29065624574843505c20b7c4e9898b197a03344d282b30029418674197ef20c257fcb3157a3a6b62c12b31cb7d16ee598c1c0836f30ad598e5b98b3f0cee0e2cc5b97b715d146869e08b04a0c32e0483080e91d063eacb3150619d065fbc074906111ca23a447589230c02255c5fe8bbd17e264cc5f38b97169e3cb49ad9127975618e458a506196fa2e0474197ef01d241844788b7716fe55f45b98b3f28164d6c5ba8fc11609418683095ff1d062ddc33b992315d229ac54e912711ee2e145bc8b7f167e180c81082f50b51449eaff867732462ba4ba989c29d0707144b696112a8e2e1c0e2896d2c2225a444780e9123a192448f885d1b223a0c1b2837916fa2e047ab91272dee2ba47408b5916463a443dd8b7e9d072df40e2896d2c2225a444780e9123a192442e8d9120ce57fc74191268c93164c311803502a6055c32486609d073d5c74196a72ded449ecb8898316e53a0ea918ae9312e0f5474189c302a6134c2bb86609d072ba457589c3156e3a0c2bc8bcb19122f3a741cbbb19122efa543cbed17ca2f9c5438bee838b0714bba4371b0f22eea0e2cb7d170e449c74181c506e25e8c5bb867723415e8e2c9836506f6575432d8623251617e2893ce83038a22acb848b81224e2df2bd0c9c32395449e5c398512f4261441b291269d073a0c5be574386b20194907d20f23953a0e5c397a31d0607140748b77124619dc3129742af472e045c38e83038a22acb8498512f432ddc33b8ad7167d3a0e5c081c506e25b247415485a90a2e0a6edc04706320c6cbd68ddaad9303a449186250c46164c68e95d49d070714c288371115603a44918e83224e252468ec2e30cb6240402396c9063246ec0e8999292930b8c2cd859928565f3456741c581d2071474c834906fa0da41bf8b8116fa625c4a4891d16ee180431184c30cee34724a4cb77170e19dc4a44047808e047c040576f8702248a8d0d1a1167d5d0eba18b3e98db0b5c47b8c6d06312b5eaff8b7716f22e245c3975316fe2dcc30186bf1ca25e14c91895b1a8e2ba443d83bd14d629dc56b919f18461762741c6391d0546861a495ff16ee2e1c5b9978532460e2c5748a6b14124f0458291a10702625cac282faae872ddc5c38b73160a5e14b9fd9232dc3353c9e053af97162c1c7b7c06522850dc607483711702198c455891f1ede3d3448e86010c4a5b842c9985105762ddc5c48b8716fe2df45b98b75160a5214a058b83101a5a0c9d78379312e4d6c59f53af96e62d645bf82bb16460e0ca6f904710ba076c00588cf05ce14549d756e186ca0db4b0acb7f097a2e027b7d8512bfe2e047b79851212e0d94ab5cb89167e2de45bb8b7d16e62c14a5fc6bf25cd3dbe5bc8b7717122e1c5bf8b591ede2df2a28c737225710ecb785127abfe2de45bb8b89170e2dfc5ac8f6f96e63944a8e4e83971236fe7418b7e90372dc45ae8b6110362d9a1b8c6632bfe03a4181833d06e23a641a4837506fa0dfc5c08f3912923d346df4f3997ca2ee45f78b4b165e2fa45b287bb30d538b628e8e2c9d3303a448f437181d20dc4165837d1d3204bc094840a9d333fbc3588e2d8a2a23621b8c0e90cc607145c083711e9a44ec6dfc91d0c0234765bf84bd9b7e5b821b8c0e9060607143318371097a0d241bf8b7d1293625c5bb9753167e5ffc66f8b04897b0c0c492863916fa625c5bb975316462cfcbff8b05190a337a1b8c1c501d20c0c48f837f269507160748cb6820b1f0459840e9820a3d3c082837101d21f7c1b0868b03890d86ce6918b12da25a468d894b0b3220e468499c11c520484ba141c581d21f8c3ef8371097a04148c587e51b9e5c144b6896910ba1ed4628894904ea449ca2887851c521dcc2c4873511fa150cab5939f06de2e145c08b79122a43240d2cb7d16f22c8c5ba8b0508d6156400792b481d304141b8836101d21a2c725894b04f25fc44e483a9336e048465640e986c204141b8896912da0a841d9885d126e) (q (ReplayFast.packedGroup 6 0x11ac4d14ccf80ca0d3c99947f78fee4c7a500cb87002a03a45008ccf208a5efc7ec874b16ee2df45bc8b890c0615e433b94b1307229fa7ecd7bf312e61145c08b7d16f25d4c5c48ecf9d9e2e0a667ca01048600544b68969201a333cc234a0184860054074892714022e02493d8970e9620c43c081b10d1a249c5828b7716fa641cba98b3f16b20d3c66f4ee1a7d20b2c25d88d8924f18e44934a018486625c500984516fa2de4ba98b89170625d4767c6bf2175354615088a8940325b43fbd6112a8d090e1218b868f1b1cfc4e0468daac647922abc6372edd090e074878d1c1200542ab878d0d1a3b3cb7d9709208a03a4ae78b8116ee2de4ba98b7317122e145ac88650772257457b8a151d02090c6a88b230f7e07b41a88ee11d21090e5b983b9170a21944ae8af515ca53245598af71d025f045c1867f10223f649c4873f0fee0e3417082df136226a45008989048611b43cc4d5186f235443198d189d9f03a49ed8e091932006cc0e8ddb83aa0de4a308241047a0b0410a4c998c6e0dec492468d81d24c7c4b48e0905421a3431a83d48f1b155c00a875d01d218f4c228ecf1bb64114b8496fb0f1a53045bc8b0517022ddcba98b7317122cfc5c28359071632643a594cd15d22bdc8e59315244635941dd867f27715336032860714d62824689917d05f132663038b8517022e0c7ec8ae915d62b8c5358e81156e345c6898c27193266aaa60c63729811e366ed9709208a6114c4b8b812ea62dcc5c48b3f16b20ee43c6505583623ab23c6c34b239628544e1878d285d376e5b98557002a03a448f8ecf0d1a0db448e8633263e25a415083d31b6625a442e8b3f170a3ac45c18b2320ce5ad2346c0e9123a18cc98f896905421dcc1ea874b0d1a1dfc3c0983b1bb53b3e2ab86fd002a03a4455905527b6533484b946b123a18048f28b7917022dccb849045308a5d4c5c48b7517062c145918977322e11ac3e0800f0e7e360c4508f131cae2ab43688ecf19860eec2af51e58e9620c43bf878130764792a66c0e920aa5c24a668b78abaf07141a98b00a99b247431b8b7316ee2e2459f8b5929722c1282ac0e9263e36444b4891d123e584444786330c6e548c1ea838302a6039c47d859b0b325b0400545578aae2e1a6a8c74b2999155e5c0855721923544c28905516ee2df4c838b7917122dd45c286bf25d14156aeb8d510aae432400a80e92c062df45bc8b890d7e415465c997eac071d2c418877f0f0260ec0eb81cf2bc9575e6a885572b2b43245be990716f22e24c9286bf15d229dccbf55638e9620c43bf87813076074c0e495e49aa303a42ab95631aa154ee798953aaac72474a94d0970c7535462ab80e92a523542aa0c9fb159554a6a94891caa770ac490b4d51adee2ddc4828557002a03a4c4b8b7d320e5d4c5b98b3f16ea2d644c1838b2a0e36443a58b850f7a5f8c21587830efe06c44068ead1aa2251aa83d067170629a439f92d4a9df073c64954cd83aa584c94e8c9311fe20f4b9e5409b0763eaec5d8ddba8122022358c381123d155e00a80e909221ac4822970930a23eac5bb8b7d320e2e249e4836505c654f46ed89490aad4f265bc86bf0c062dccba9890516b24144ad88af715ea2beca588a6b14ee2b94549874b336a327c2ec894127fa2e0c27f846f071a204490845578aae196a7d5c6b1002a37dec28904516ee2df4c838b7916e62e2459f99250d7e2b8c9738cd1160a54f482846b1802a3eac5bb89051bee1ac46afc37b24191ac607480150d622d645bc891516fa2ddc3018b732ea6641c58283530126357c47d88ff0b36166400581cf2a761e0c1bc842b164616940f68a6712da30e4a834d5f802a1bdc9e4874b3346357a9e4c0e9002a1ac43b94df796ee2dccc838b7d002a2cfc6fb953d160a4f049ad8a6b11e22ba4c914df796e62cfc1c58b79122a2df45bb8603120a5d4cc838fab170a5fbc00a80e916b237dcc4b834b26b64594582805f241a18e41c093c9164600343df82b303da088c56f89f107660ed41db8cab1afe25c4ccf99868d630d94171920d2a76376c4a486b128171d2c78c517d836245f26fbd56311f637dc2b9853d1ad94f2626784d1254a151c6b6d77712e11ac632d86610576143c358960310ae04b418c88fd05ce35b43bf4fab802a03a44b4891d111e223431c896d07662ddc5be8b7916e600d458283d30c6a2d640648b3e8c6b25b4074891f12d222344478d91092a084c31a88fb11fe166c2cc800b039e3254bb881ae8c6b054cbc4865b0cc2143c279874d12020c1c3c140e78cb6198428784f3292666e200acb87002a039c31a85931f3218847d585f8a563164c830c6210bf255e47cc4fab970255e41314e838c6e249a31acb7f16ee039c00a95ff01d22e04abe826316f225a442e95930c6938261b2891e81cf00540748e9916ee039caca837506fa0dfc6808b7f16f25d4c59f8b23160a2dd4caf8d1c99d32f34caf8bcd169e2ccc58a8e091755039e00a80e91a02005474c8b7701d2039c1b2836d06de2dfc5bc9753167e2c8c58286071a3a18d69ed8b7481cf57fc00a8e9916ee0d240748b8116fe5d4c5b98b590e6e18d431b837b0702039c59f98971646654c5ba463596e62de45c080e9160a18d45ba86330ada3a0c398931f12d258440a68ce88c6b181c21d846b25663d9c5918a7506f2) (ReplayFast.packedGroup 6 0x188c31c88a88473005411a80e701d236ec6cc97c9278a3b7c89d823930813b7ec3786b12dd536ee00a8695046a039c0748dbb1ca64bdc956894d101a3d5cc378edf1f6e24743118b7f170a2e24c3e8b75290e2df27dbc33d218a61bc5bf8b850f6e4a4276fd77b178936ee33180e7046a00540748dbb04723b7c48e86010c4658527cbcbf516a62c645d7917f166d3ce68548bf89dbf4f14be498409d6325e45c2423998a2372c13982770d2a339c1be98e724ba08e26ddcf5701ce08d4074986f170a2dfc454891d0c02188cb89987d16ee2df45c18b75199f203ca4348a9b12e0b5211ac0e7002a03a42278dd1046a535c331868b0d0a3d34218909716ee2df45bc975316e62e2459f8b050d7e1af64be955a8863535c3458685195a535c22798970d161a147a68430846b00546e8844f046a1a2c725894b1c0e354c09381210e5e15947a94235802a03a448e845d046a164c7a686851a3511768c588431f2e252c3a68c5104ea09c47b896ef11b108d6073801501d2117448f8349212e113c11a86630d2a1a5c6288d53129a0e1413888d11ffa22a4b8e802f05420a7c05a834705ae2ddc5bc8b3f14de2c1222ec01501d2117435e8685195b18e448e4aa99f8619249e28f570c7224941a4833d312e5f245c08b7716f22dcc5c48b590d7e0ee4aab46bd9ba2252c68d894f1aa621242cc8121123e19747a98381338200cc29b96888d0b1a5434b8c511aa6253413885a08c934f1419e8f3917cd117600a8dd1089e03a422e85931e9a247c68d83830d2a1a5c62882c71aa6168646c8ffd0add117600a844f312e039c218cdd105a90d865c7897d179108d64a58d1b129e354c42485990242247c48e845d0cba3d4c31d8dbb0a7e14dc11a84ca85ab2ddc5be8b792ea62dcc5c48b0516b21afc979428b96962d044be8b5681cf0054074891f01ce0a2caed837506ca1dca145c28b1d6200544b6896905160f4c64880e9123e594484b8db9123a039c32483b3336e38a431d853d09960b548c58361070a198c5c28b7716fa5d4c5b98b3f160a38444c293a320110b564b4854329fe1a5cb85428b802a03a448e80e70c92180448f834912d225b415083b310ba24dc31e96f7312e0a2c8b683d50266054c65686630d2a1a5c628868b26623df46198257070a09acbb687ff25564f1416a83810c722e1459f8b771b8610c45c08b7f16fa2de4ba986bd16e510c6342975a85ab4f14c4b96f70c020b545c28b7916ee2cfc2188b5885ab625c803847f16f20b545378b0285ab401c66782d5160d11febac8b5285ab0b546678985162110c62bc8ccf266a459458a8b11160e2c4c03387370f6e53a421881b71f663b7c2d0428b802a03a448e80e70c92247c4b68969336e1dcc71499a91b9e372c1be837f1bda0fc429e85432bc2006431d894f09965c7423f98870b321982073c01512d225b415096111ba2548c1ea80e7029a1a2c9ee894a81cf00546e8844f060a03a448e891f12d225b415083b3126e0f540a980e711f63e5c55483810c722ddc5c08b7f167e2d645918f8305153e5ece6884325553a665f98bad1cfe2cd2554cb7716fa2de45b98b3f160a03245ac40fb9f6e2ed2073d6111b22346c33080e70d2a1a5cb8e84f31aa600242138f96802b03a407d8d0101d2247474c8aa906d2005407d8ee106fe0df41ba83490b2603a43118fd92ffa1d2ccd195d51202324c15d81a103b13f663468b870c023f647f3cb7d12ea2e227ecd067308a0cf45c09897167e2e245bb8b7d320e2c145c18b75322e2d6459180650e7e07b43e089f71d222a9c66b8ae52712169c7f3843722213b86074891d28c21922724c33d16e62e245c18b5916460ee40f6983d28952aa65c38ee101f603a448e86232ac619247248e9906f20d942c98aa91701392674c836501f6164c7ec80148c9325a4724896d2aa62264324556381d200547708e9906ca516c07d891d0c46580ca309547b0a24ee65b98ddb16e93b865c38ee101f603a448e86251f3d3b8607d80152a8e4ee47248eb11dc1551e07480fb123a1894a3094c79f3e2e1aa30c96912da58444478648a77303ec0748cfaa667013c0d0800a9f3f3e7c5bb51a196fa44be3088b049fb3668caea8de92d992aa65548ea99d521f043de8b369d532ebc3df8b269bb72e0c5c48b811bb62d6459183b90f823aa4a254f9f96fa19dcc928ae914d62cfc8d08b729dc3164c074874b3346240464981a105da014c0278d0d09123332719c5110efd38c690692d09403161471947f7839e5182121c6bf017d03ee0748243196e03ea368c5190efd03ee12180e906066114121801514022e1c5bc87f701d23a0cc4b96f70c7a38c48228b770af22e045c48b3f170a2d64582886512e6181c1a7809301f62dd4319892506fa2c8c3df81ed2a0a284c50b8a19142a335c5728c7113ce2bdc7369223298e3e7c735895d0cfe44ba07dc093069e181c4b988650af21ef4776846b1c46395c3688f6707220e4c3a0874314ea29f407d8cd7298a26a2718c7f701d23a0c98f944312d2247480683cd0c6636cc42e96f71c622e023fbc0e913461fdc5bc49a39d061d2c418868d097e1dfc319856d254a3b84b3d47f781d25bdc3fb8e83312e2e245c08b772ea62cfc5ac8b83160a4e243038065069e024c4e88a1314ea032c99e92812a0a17749fc89b503da))))) (q (q (q (ReplayFast.packedGroup 6 0x180c8694e15921a3852801c80f200544c64869130858b15e4162560f8f72583aa7ad88f2e354da64889368a9e32414a784d838c2a53d24a4c9151b051dc62c98948815f001405746ff8ee21bfa60ec903183957564c095d49e0f24bc78355bd92ee56f26b7c7b91add56ee48795baab4f1efcad353b38c064eca8f0c75723c148b6486922c8c8f15ec32349b385ba26ca3adc8ab0eb55a76175969ca71b161c9c655c785d6571a6f7d6d31bdd59ee448994d0ea24f946a089690de259eab64d6d71e1e58eab61c89112d21b5c3a886e112d6056cb3dcd370f6600d414c880b1cc61444ae64761904a1d828c1c359230528861a78a20805b246401652f58c0e4bd2220c90d0881599e4829742a1f71f1487d566392525f6296ec97d2f5d394648a92dc948325fc520481d92ea2072717c90d1c5d38764ba8e50905b20b470e54cd921a5332b1ec90b323d581ec4085c08c3f187cb0352df8c124b7a72bc9151cad562648b986a8fc32414ac440e781ce1f82b0fc9553291586eb849782a1a715e48694e1592323852776c9111dd9400e4979002a2630d648984c6d91c631b2162c60f0589092678e82489bf71e246fd4adf86962b7a4a3c937128d5866485986ca7a724649e94d858c123612b07c9152fd14ca6b7b9328ac134f44c6e4fd18b263f42afcd77f2fb957aec2198d8a48b181492249f786b627da1f0c7bb07c14da63679368a9e325d4a7854f5930a53d2775c9111dd544663149118a5d3183c9744d8388de360a791c90f1e451a163458684815f0bac05754578f6e515a37fc7490dfd575e3db994aab3b0d5cace4c1d92ee3072aeac92b31e5574e3aa9746a5e715e49794f07921e3c1a87bc97921ed573e0f6960eab6325dcad854338cf250caa26c90b289952e648c94b8a7871f049e14e0b921a382aac9c9092b253b8e4958ee2ab8b1d2cccc4879922221e2adec9032f6135be48a8d6e9d23245c74855bb8f765e7a846c909211916fe2df98b0ab4f245cbe153b3920a4eca8f0c8fb23c1563e2cc990c9a3b184c68e558b80125b0a439c73f10e535de48a8d768c8f24b43235435930250d2ab5c9172ba509163088244aac72414add555d801257e2a97c9752a5d555e332958aa9ff0b74b0c54f7922657aa774c60b1dd152364bf948ca7ff24449ff49b38afe26ca867cdef219d18ae3159822a9d30d8cc535085804642127d7c90f1f5d525e302994ea8631b8ca21475b8f121d6a41ac599106949a642592688c2f185cc575331a66252a2a09c2e52c794e3613c938ca81315ecb564e4f8eaa393a9d1c74f2b894e4e304961ea72315b4ac7533587be575a958c6d325614b5634898169b6f23ecc65435f86be36da8bdc5452f393f06172966689bb13ec26e4f8b92aa5e120a4c14931f1344e4aa8f8a8be317c4a1848698832504a2c3c2790b0d159e41c917a897f1b0411cc1650e2108d643493910f25039e41884be802b4b54c91400d802a08e4aed80e9002a08d411c8567001a164c073916d30de33eca7b809b0c0218945bf9335170a2e045bb8b7d16e62c1459f8b7510ca1cdc2ac816d00ca10eca438999101a198c32b865b12a25f549d148a9a22656f22b3d16d0d165084725894b1c0e30cc0908127123a1974397863309da15c2006cb81046a005411c9335001a2e14074809b08a32ddc5be8b7916ea55745bf43ad96fe55dc2b3409b8e9620e43bf94090f01003600680152bb608e2006d33501ce005411c916d046a5c24074809b0e9620e43bf878108a206c4c7782891f8218e45c28ae1100a202442e8543254a133c006953d16fa2de45b98b2316b21afc15995eb19a22e0459f83570f7e27c411242898e9620e43bf8781036210ac8b6986f27a22ddc5be8b792ea62dcc5828b3f0d7e01941ac890d1a26556c538866319da525c8e7409b89224cd40738015047245b411a986f2e1203a41448fc116fe2e145c08b7316461edca0a809a85134cd40738015047245b411a970901d222a45c0832130de2e145bf93d109221cdc3db886501360db49c98b7716fa2de4ba98b73160a2cfc35f816d00ca0d64aad8f130cc619e4230846f0cae55841d684cb001a033c4e889d5139e335c5038c7119a24f647ca93ff12c60a248ab54618e9620e4ba487809f830e047e0545997e22ef4a25cbe717fa2fec6678baaa77723ec2cc8c92a74717e4ad385fea66b039c5c45291808e196a7dad3d116fa2de4ba98b85160a2d645c186bf1f6a495292ed8e516d13b3e5c08b7d16f25d4c76751658a222152888c0d5273d43165c98b99199e2e2a854cb77121a2cfa7dbc625124508e607397c9046a00540748dbb04720c0c7049097123e2474c37836d1f6e252c68d894f11fe166c2c982791c0e0ea4b84812117122e147a9803100660f6c05a834703c62e045be8b7916462e0c35f87bf1e0d3edec3786630d2a1a5c6288edf2316342413a92ab0f0e1d346f486232ad53b7ec3796ea9b771a2ca108e4b129609e44e48e0727760ea211cc0e72f9208d400a80e90472346c2c9891f1b76373c26288a922d60e04bb59841121a2dda6ddc01501d2346c48e891f1296253c13c85990b2608d47c3885518f2146c28b8e5b0062123c6dd8e0706f60de4a2c4dbb86fe0df4a2c423981ce005407486950d2e314411c8dcf23161314684827525561e1c3a6891d1bd2) (ReplayFast.packedGroup 6 0x525cb2d894914ea29dc16d82dd19ae2bdca62895f1f5e0ef44ca8c2114ba262c270842d082915f65b98b8712ee0e2c7c5890d05de18cc81f8b850afa21943f1895b15ee2bd44e18ae5312e5754a608b83185e2c143a58349299940fe3198b73170e25dc7c5827d121a0bbc49387e9101a24946418ae915c6270c66882db312e0b744af995b06de0db41de8831160a2c8c6118b7f0c0e1eec7284fd38c661ccc1fe89209f6b1ef46bb4f0b8c664a8a042c0850fd23c2a788cbd512e62f42785c6330ada4fa400c9470810b3a0c0c1837f0c6e2b5c3f5801d28f203cc07880a1006a021416183c7280d1c9e1be872727d136ae5cf8e0b1639249e3f4856d1b5502665ca8e0b162500b6006802d01322e020f8c37f123d026647a88e711da1acc17787370e7e07c404c8ecf16f22ddc5be8b8916fe2e0c5c3990712ea11044ad8865170a46c43ef89269bef23cc4768c0d18123bb45d8428986fa0b2c7ff86fb02b63f4a04cc1f10e7e1cdc47a88f311ce23b435982ef16ee2de45be8b7317122dfc5c1860312fa37dc5c2886501323bb44ad8b7508821f8ca9e8289320d37de22e87df0d1a37dc5c341f18e7e1bac3768e3103e13b3e6e7916d1ead38c65c1904b006907c637686eb0e7e1cdc39a81f116fe2e0c01a88391132398c4b541f183e22de4b1e8b8683e32ddc47988e703e22e1cc838b792a0e2dca54fc7df22d6114646b8a9f11a107c639a845d1eae2204a6b88332f3625aa016cb81001a00b45bc903f2e123c443598b77121a2e145be8b8912f211441bf8e3122da07c46e28ece9c632e145be8b8912f2180c5c399071c62098a228cb8516fa2e244bc82ef160a3c2c6e7916d16fe11447da8ad92dfd3c2e5be8579121a641c7c58f0aa07f1bb43758f110d662ddc4868b79170a2df401a8603079a25ac14a8899207e0dfc204815f20fa373c4908b7f0c7255345ba507d97062df48338b87320e25fc40891b9127940fe1e6896b11320bbc582907d207e44fc0c3507d97062df44869067170e641c4bf88111cda353c49e504b879a553a81fcdcb22da373c1e6896b052a1024203837d19ce0e842c381e10a2236dc751c65f1d46503a788cf11126a5c22788c2ef1ba261143598b79170e5d4c5bb8b7d320e180c49a8b89208a25d47858b0515ae65fc6df8a75236237144cb4f0b8c0638449698a6716b233446bf89c106d2351c89682d7277d2b5e1bf89a78c724d2249ac6eb0dda10c60f98034875b39b458e42d5963a39ac5b841f3879a5aaa016c957001a1acc1778ad708622de45c39753170a2ddc5be8b730c06261416a802d17120264190836f03e641f4906809b16ea5f2477641f397122df45c28b77170e2de4359863d16fe0eb4aa687b71f76269a0f8cb892e1a425c83e8450813321946e28b5907720d2ca7b8af7142a29dc9b58325064e17640f981f1318500b65bc8b770c062e14359863d12aa1bac376803504fa00b45ac970d212e5554cbf87b51e22612a016cb7916ee180c0168b7f22d65c2ccbf8b75164629e42358c712ad500b61a586032a9a00b45ba8fc3164607b463f903f10be219c04c893518410b565be8b770d662dcc5bc8b85130a50cc301890d15ae2e1cba982ef160a556c33186751e16412c5c4886505aa0c848ab8b230f7e0acc789945308da269c83e82891d9e2e0c16d82dd1f7a263c40a89aca2af2e24824836d2462455c01a83db0a82542c32f93e106820b5c8348ecea2af056c0ac91eb06820b5c72184ef1d9d0b566e282d49e172df45c28b73130a2ddcba986b3160a556c3318b790dd61bb401a918d1296253c5ac880d070a455caaa8b230f7e0accce48f0b15cd3eee31c80170fda420437d8159029e3eeab8ec85f199d463672f918d25a55c4e1ac8b02ae170e047d1515786da2b6431d892095b31fb4a344431801a2b5c35982ef16f22e1c5bb8b7d16e61174486860316fe5c2c56c8b05086265fc5ba8a7508761ee45448a9b0ec6391e331880d12952b665be8b7716f22e244be94330c062434ba982ef00ca0d64973816d0cc6535c4a799171d9e5f245c1838512b6625c4a48e4715ee51ac1de83bb153a29ac5918ad922ad5c2e5bf86eb0dda00d4b5583b307a22d640648b05195a1ac45ba8aa9887616f2218c45d0fd25c342188aa886c30d845ea56fd962225f458e50eb854a43aa22ec7df08ba2472358c7eb0d6132b63f48cac95af2b5c5bc963dadfa2ddc49b990716fa180c3598b7328660e2cb1e8b8525a24b9c8b58b04ac7b2e14483957d16fe62dc3db8ae9153a29ac8cf963caddf001c00482ecab2b145c2b95517806a0ba4a9198cf12012b5e49b82ef11562de4ba98b7716fa2dccc8389832a0e56546fb8ad6aa0f2df44c186b325ce2c141c58907126e1bac3768035111e25ac14983d11b8a2d64a83834b2dde545c5bf56ef95122dd43f48fc311a22c8c4068ad2add7631c5d35517a2d6039a4f5cb1113062c1a4e4c90d2a2d22d64e48dca8f1722e43c588b4838724344d489ad131227ac02f82fd06020d5c0e156d3921a019c33c85a8ad9b20940df8ca48ec324243b05183921a460a09fc57b027d28863018a20805b2434016553b930a54eab33c38b2ccd43ee41090faacc725dcb3153f58f764fd240ec877103938764818e1c905b240c41656078b1a581aac4c90d2b11586e4aa961aa1a7)) (q (ReplayFast.packedGroup 6 0x578a236c91508da4dca826c46b20990a263ef8288a6ab19f433d941aa683506c4cf83ec812b02544c752f78cf24b460b48710a4cb2a3c56188b7055648bc36286c318425274a0d522f95ee2b0c54792650e29456621d81bd153a29aca269159229e0e1491752cd82ca1c52951c82520fd49964b183e5116d48c6301824524ca44b2777ceef1d413b0e42f8559184e1ef4761518394d6274c5049182a3d33cc4458885f1669465e277880aa2e30aec753515792520b641dc834b2f4143ee3ab94baa0fb5dfc5e28bef22d230345b8905f0cee0b64ac34fbbb0ee2f2a784d8ad16dd0dc61b88bc48e3f0dd466482e322e20cfc38f93cd0069376e16188852b5a102c65097731fa936fe00686d72e121acc5bc8b81167e5d4c5bb8b73171236fc2628b871f1625dc6ed8b8510ca256c57b8a77292e2dd478483651c393c263598b7916e625dc5c2886512b62bdc53b949716ea1f8c5ac938719322c126edc00d0dae2e246df84c5170e25dc36a87df1c62382464c8b752c06006c6ed4dbf801a1b5c5c48b7717022de436a86b316fe1cdc7dd844f0d1636fc4a58b85129e57645ac880d10ca25ec95697c907721054ac9851b0a2e3c245918b7508c2552a7ddcb8116fe1cdc5c48b792e122e1c7c5897704c638c45ba949715121ee453a8a770cfe3c8c5728af72b7a598c4af4e318fd238c2767d83b252538c6319856d124a516ca384e1d8c6630ba6dfc68b129e4ab463c95d9001a1b641b298610ee23a8a6c2c67719ae2b94a5793b2929307543fb839d848208f4148821485131d2c8f441b5970200b40da8289167e0e7439b8ecf001a1acc6c297bf16ee2de45be8b85320e2dfc301894925a1361601681b505122cfc39b951f16fd0e7639f839c98eb553c01a439d801a1bac3768e3085132e0400686b3167e038c1ce82892f7e2de45bb8b7d170a2e1cc83860325a2098c4a4c7e3196d0a261ce970901c600345c4951f1b7e0a243f4830316b10a265c48b7916ee2df43018b87208a5d4c4ba8949120a22ac3598b7f1b7e38743f48ad714fe3db41448b0510f626e459180931cd607b43dd92b914ea11b49a0493594d616a21cec0e306ea00343598d290dd61bb43008935073a38c401a8b85170e1fc41e6890520fa25ac0af92cc81c7373c07192f698db2a9cab54a9f8c722c4a1cecd2906ea00d45e18bc1079a25ac44c829526aa10242018639073924d649a800c83870b5cacc9896836b2e040da88f311ce1cd4476800d0d6600b439b873f16f22cfc5bb8b7d16e62dfc5c1860303862e144c28a9f17122194776895b16ea1f8ca308b87320e52c254fcb8516e600343598c7516b243ec33195d9320d070e54f87df06ca3c640e19602836b2e0400686b3005a2de459f8b7716fa2dcc48a81b518da2e144c28c7520922e2467f886529ce34440f18089230e29e453b8c7115ee3e543c9895b2f522dfc3da94612f9131d600686eb0dda00d41e8868d29cd31b61b28b7916ee2df43018b732ea6113c5c39907120a260c23790491712411467f8d110112461c53a8cd715ca265cc94838518d911be37586ed124e00d20dacb7916ee2df4301891516e65d4c00686b316b22a7c5c28985036a2e2443283b912c62bdc53b8e81230e39accbf85d9160a11bc2368fbb18ea2c8c3df8792836b2a7c5c28b5916e65d4c5bc800d0d661bac376803504fa361459181b516fe43ec2629906a1f72df44c28b770c06455a0dacb7d130a06d4aed8b8310be203c20a41b596ee24245bc8b7d0c062454ba98b87320e43ec54e8a6b14ee4084cda912d0bb206d401c99849b0b2df41bc8fa31b09455e9688ed51abe2c126c2cb8516f22ddc5bf954d207e2dd254fcb5916f22ddc5be8603122a2dccba9800d0d6622ac2278b87320e260c76a8b05153e2e248229051077238746c28b7f0fbe4f2254fc6b30dd61bb401a96ab111e0a4c6568a9f16ea2a245bf503f86f23f4e3f6891e9e17502ca724c539d6e3a3a4d1c16d2371249e1e896aa8d1b0a7c4b544158f6e3e445528e90838748343b8408586d65a8a016c00d0d660bbc01686d90daa1b5cb84808511da23d45bc8b8116ee2e2401a87370e7e1d043a18b7f170614245c381c3082a2e14432897312b62bdc50a8a77292e2dd431987e3199215f4741892516b22c8c58283492dd910563ef89a283872dfc5c18509170e2e245bb82ef16e610544bb8b8510ca256c57b8af514122b940e145098d16138641c894a838725ec1c58c8329923c0491185090385105620a84e08afb0df496c44e196fe1f7c3468b82882b20c449340859702003401686d72e121b5436c86b316f25d4c5bb8b89006a1054042868b1b9e45b46e58e4b16fe645c4068ce72b26145c7e98b74810b2ddc48680352ea62de41778f8b010a2dd423586052cb60b5cc4b8369078e0d0419f808903fe674c3e08b22810b3e2c5c38b77121a5d4c1778633010a2e144b9886512b6332457b8dc51385105613e8b8916ee0bbc31e8b73082a1a2c4a5894f04f20ea4084812709c22dd4a4b8a7918e215f45c288651f6915f64068b7708ba20cc5bf99172b251386406890d171218cc7858733170a15344bd886509c25f2441c8b7f0f6e22c45618abf153a3a0466887632d9a21e49ff919689c3256c57c8efb18a622c220acb7304fa24345c38f8b12ee15f45ba846b0c0a) (ReplayFast.packedGroup 6 0x1acc04281ff00363c2c1b88a87042e064a785c4a9298d07fe10b833d30de02f431283812e16366c4928a870f6a07fc5c444b7971a2c2c1a98b5e89531f941bc8948850312a4042800d0d6612dc10b8b7d170a0cf4c378b8916ee63f457d8a9315f23becc3e8b81160a184497b8e2f16ea1ef42ac881326fe3c1cba3825f050205b47e34e2faeda2e6225bcb7d096e003410b80850d662e245bb8193b0de2dfc5c2833d170255dc0c98b72896f1f9404d44a9a60a06d2102cbe517d62e9c7078be8832721945ba8b7f16b2183c21d85590e6e53dc917948715f6294441188251526064c25441ff96e62ddc5c080d11709064e90b871481a321945ba8b3f16fe1cdc7174085836a02140688623170245040c940d181a2021400686b330de06d410286250bd607fca25919705c60d94b9341ff836a081431280d1010a003435985931e1607fc3b0420581a20074042800d0d6606d42c98d31106a1d848cb81ff96e62df45c3874b12022cfc16b97a316ed034604281b5001a1ba4372986f06da5acca7e8035289607fc06885eb1241021600686b3036a164c04282052526188cc69827d25b253d41718365294a12dc7d380af2376068cb3754f597122df4a7a8349185e3b7aa7acb73170a2ddcc3e97c930de2e04487993f15f22bec57e8efb1526267ca55cb23160a1efc1598e692c7e05b430892f7116e53b4a2cc3bd20fd4b66311859301520dbc7db8835097217ea949c205010a06d400686e90dca1acc94986250bd6465c457c8af195d4a4e102801d010a003435981b5106a465c1b284b70fde248a25bc365096e248a8cbd75730de465c6008bc5173e2fbc6058b3b163a2ecc5ab875b001e05b4308806527022b2c4ec8357019d465e5b98b7d170a61f4bab97c930de2e04487993f15f23bec862cb7527022c8a41ad4e901520dbc057974e840b06d4a7e836d010a06d400686e90dca1accc0786250bd6006c41a87b50fca0814672cce5115f34dc6884835806a07fcaa28344840b006cc37971d2f9261f4a2c890f327e2bec5498f57278a2dfc5c290c529565db45df8be90c1e2eb2042cb89036a164c042862318aa003437292d929ca61bc37498d3040a2dfc5c28b7316fa22bc5c094f5101a037c4a588350d2e31443258087313e643c00548af96e62ddc0da80850c4661bc00686e931a6315410285930dca4b64a728b8525260d245bf80190d662e0448788650f6e53d44068b0502da18448cb80072a921184ab68aad1d022a4c91788af0e21465e81491971f4d4a4e0da8593010a188c62a800d0dca4b64a728b7f015e40a47d382e9001613bc949880d171261bc5c28b73170253d64328b3f1dde2c8a102c6230b2602a41b785fb01a202bc23b820500154b663a588391f4e478c8cbd29305d2636a62ac36d25b1021600686b3036a315404287ef0ec20dbc7db476196fe2e145be8b7316ea2c8c6c18b04810b06d400686e90dca0db4042833b8bd65d94068c343068a23f417482eb07b60a641509197001502161b681b518aa003437286b30b26634c49181ff010a034482382e319ca43ecbd340d1b0de4f145bf8b89170a2dcc5bb8b7d0f6a2e0448787610f6a164c432873712b62bdc54e8e8101a21e442308de30bf6409c19d94f48ec323b45c08b75167e2c14432860f06b205b40328760810b02a404285fb05320a84a3f84231015315600686e50b26502c3a5883901363e9c949970505d2192c3c28c5504ea473ababcea917fa2ccc3e48baaa89757fca2556b386da3e8aac6c6612b1a196aaa6cc0516aa2e7460496b3167153f61b68fb0a8970dc47ab95f92a9a53f4c3e944a8bff5d5c2ff54599eae5162bb6cbe93376436438a571dae3a2f12862cb8d218a2e6a20ec4cd083a5522bb5cbe918062eb458b8d8316695d661a58351163d5d265cd90c5172938661a58e18ae3b3d5c6008bf917de302c5d9971d180d5d1e38a8d391f5d5d0e59e8b5b16ca091458156ff83da27dab2ece8f2cba2eaab76d59d180552be5b58b5b16da52bc59041d38d2e314468481d30f015a8e13a81e09b530a5411f4d69815236a23b0c43b0ab2521c4cc8823104a19e49328a6b141235a43b054d39a6e0d0a717c43b0c1e1564a438823104a499454e8a6b14a2329c25481b70022534c71741878812100c09381869d0f3a1c4ae563da4062502930d2611c21578e59d95151639288616c8579270e29d453e8a0713b22882ad6d0831e0d55ee1bf863aaabf0dfc906554f83aa5cd251bc3b912523f846c38c2125ba3124577816b071e28da9afca6b1386169417082df26bd55365fa8bf117ca2fdc5d4948d17e53be6c378be71df22faa9b5d85112b624a49b54d818af236029b5d851173a4dac5b7437186e22ef2760c59909de3b04abd98bb303e557aaa5c0250046215aa83c5790cee3b5264ac02303ae3252a5dc46b2ad552be1598fbca93b1f941bc9612a8670d94a05877132023662a07c78501be1e029bfc7bd26fd363e864953d27a11c2633183e907da0e143848d8f12a14ffe1c3907e897f24a435f86770c064c549738ae915c62bb45358a7719a22a4c8cf91871b0e12fc4e553c9921a303458e838b0cee4d6c4788940a1bb0e2c86e48af901a2a3c51886630e1225441c288ae85570ed415583eca6e715649b953bf96de54f45d85373a83622da9b5cc0d2e5a))) (q (q (ReplayFast.packedGroup 6 0xd242dc1b5001a1b94359808522da216c7a69775136f5efc311900b2abe1f8c1b4837d067a2e145c08b89003221947c598ff16462d649498af703da1efc23081fa90b702148b681b5001a1ba4372859319ca216c22e913b097a0dd48238cb71a5217a401a8fef11fa0b9c00584ef1bc662ec28d89b69fdf43ec7b588850586002c0388fef20ea470c14c8408897b2e045be990716fe064c25e5171969e2d5c5aa95af1699339604281b510b6117467287df23c9216e042800d0d6645b442d97bf067a2e245bb8b87170a3e2c5be98ff0cee60845ba485b810a45b40da800d0dd21b941b4921710b644ec760c035030f0b0c1e3818690b700d41e3889f23aa002c87d875709de3b048b8992b004a008c42d5217810a0da40da800d0dd21b942c9874b1202478c17492172e0a00d400583c709de378c2fa93b8a42f485c0da85930e962404174808528160da4006892321c617acc1d98d3078e4ee61a2829725b30a7c4055217836a02141b4800d1c3e17ac1b398d2a25f3a047484ebb9d76546a7cfc7bb2b113b3e5de95ad177d215e28e88569c932d545b782d916aa2dbc58d8799869e3a4a22ec37d0fd6247a19dd7bf28950346054836f29a6437a042c00d0d6602140da859301a2113c19d845d1f3e1f7c6728ef917025f24c28921706922ddc96c86231c9202242fd84611712414457b8afb1d022a4c5be8b83225e1e647678b5b03da2c9296cc0190fbe551a90bc0190fbe614480593b89f3f61447cf87e9003a2e245ba8b7d25b2064c90b52d98c4a0dec7c5905115f62a4c57b8a6b170e2df45bb86770c1e2dfccab843b02be5b2c2d34f9f9df22e245bb985123423e7a90bcb771f3f3e2c8288afb15262dcc767cb8716fa39fe33b8b0502da655a672c5930fbe1d2c418960312021e043118307185d117619d808501a2113cc2881b5001a1ba437286b30b261fac66a915906f21804311801b12922e247c5905108ba20d657a868595ca65c45c3445d96ee614400d89491f1641445ba8af7153a411c1ce81b108ba2e043428b9316ca2f9439b94868d0b414457d8a9315ea2b94767445d97fe2fdc39b921686770214068844f30a206d400686e90dca1acc1b2833b08ba5f243428f57106a52940d888af0bd6248c3da87e919ca2e04bd9890f32b5339657b8af5153a2b94cb8996316e920d631294e88d0b0b8c1b287df0fee248c2f5939e88bb06d4042800d0dca1ba419d85932866539219dc7eb19aa17ac67240d1836a003437286b3010a0cecc4b80d108ba20d47a68f5725b21a5434b8c510d0a15bc6a987b50fd625345bf86491f3e0e14138862511aa248442e8349298e46741458e992a8a2cec73f8bb2aa8b25f45cb8b5b2b122c92a63cb89232e2e0296cc593129e252c7038d530242197c27980070012109c1768fa681a361440689159170e2e248228b3f16e62c8c5ac937120a145663f581fe81a3614419e8b89170e3e2c068905115ea2b94c829924906b06d400686e90dca55bc042433b801a1acc04281b52ada0cec8ac9851298e2e1c41a997125b22e24aa28b3ea98f1faca635159867655b400686b3010a06d4a358f4d22c23e7eabf8b8916fe3704be48b7316fa5ed40c9995b15ee2ddc59f8b0516ea2c8c1ae9158867706d400686e90dca0214ab7833b170e20d496c8f9e86771ba437287eb06da0cec491556fa9ae31443259085006955b60da80850fbe1174a638b87106a54f47cf4835970e06d400e88351f3d55260c98b7c906b189441a54c783fe531aaa2cae915c629ac668956f1f5e2efc5f48b1727822e62a9ad82b177553f65ff8b55173a2ce4a9a8b6ea9eb236446782950599099e5f38b2f0f82099aa6fc67709c1130e5e18b1b09862d545fb8b39176223dc68e54ab97862fdc5d8843b2e5d3eb600580b31f59521e4948d8715ee2bd457d8a9d15ca2a4c7678be5174e485e3dc8ca69d9f19dcafd870d101a1534b30803489c35b8498a419383262e843088b088327183c30a8b0a81a32ee45c98bed16ca2c445a583b905b2599a042cb89032602142708b8903260344042833d036a003437486e50d6661bc7858af915f62bf477d8a93133e2e145c08ecf20160d2490b5293899e13342898572a42f21945bb803516fa2dcc13e94aa9d9f021419e986f001a1acc7858af703265d5c0da80d115f23bec90b8e8117022194767891d2e0a671c406996b2b6d3b3e0c980d130de00343598085067a3c2c5c0886515ee5d5c0da8af91df6485c74086e50b2617a4ce3880d2b6e411c3a58ecf0e96378cb885217b0de2e145b98b7d07062e048058ea910ca4312068cb890326021406884e0a32f2dcc5918b7f29be2d62270d86f16e62dfc5c08b23282a2d62068d16b171202f40c98085001a1acc0da84e10fde034477cc37b1f6d034677c833d30de3c2c57b8b75153a5d5c5c28b7316ee2dfc9e2843b17020344bff8a8489c3021419e819330de00343598f0b15ee2dd457d8a931d025d5c5c28b7d16ee3a3cadb84e10cee2e1a270ce8f0cc613820c9c085067a0034359986f036a164c0c986230fda34641408b8517123c2c57b89d3142a3a0490b8b7f232e0d244915217810a06d40c986231a320a049ab5197b12e2ddc5c08a7b08c217ec04497431f8f640c1934f0bb07262944b142818fda07fe1c08fb683272e2414081b5001a) (ReplayFast.packedGroup 6 0x5e346fd8b2f16662cd45938b2b12fe3b0a6fdd7af1bf65ec47508a612de55ebebd78baaaf633a446fd8aa715363a82bd7cbfb17ce2d3c2ac897f1c8a298445856a98b1a1fbc85797050c96171c2e0940712365aa2222d09b088a18b469496a48863510cb088430af530f2c1b49092a65f11ac48a81ed06aa024c997956aa8871bb4a215449912a512280bc893202d5e8e2439432af43324c87181d9004e115aaa1c20306da550c7c9579f967e2ddc5b98b5929722c12b5acb73170a2c8c5c18b872d6a2cfabcecb75170a1f24591579ba42e107ca1957938fb651a2b38d6711ed55b9e5bb975316ea2dfc5c1843b2dcd4e1e5bc8b772ea62d649c38b049b8337045c65787901a1dfcbc65783912a202abbdcb9d16722ec45f68d83163541be0048035090e2274837409981322d32bbac80f1c1e2984798577386f63b62bb8d88d0311333e39c8cceaedf214c798576d9772637c5e0441d8a2a15ca06dc74911f611f4311841d0bf6248c06d8018aaf755ec48f445f8a32117ab65c80d2245563eb65958eaecb2e741dc8b6eae9315142a487aaae87121c837471d852a0a443d6429b8e3a247214bc29705361eb238cc71912395cbe5a68bcb16ce3cdc589572797aa2d5c5b88f3716395536aa68bf6ae432fd458c8b371a3a2ebaa5dd4bb17815c7621d8ba31cda2c22b89c4851f315c467418633099e15f400c56e1b2be3982aa3ca9d0ed60bd44e143ad978a0eb45ea40999776551c04c472b89561caab65cbc317da180c5e9507d9f1e61145ab8c0717f21ce483e566f86fe3b62b30c5430a7e393ab0ad4331a6e32443d6560385422292ad7c43b174556b65da8bb9171a36345af558f9f1e5cb45f68bd3173a2dbca6a85d8aaff11ecafe4c2589023092ab7d787335d55b699a9484a95f2d845b286bf295d551e5a682d916cd55165e28bb316ae2cec58e8d1d17f13a664768e98a9fb23cca4154e98f5e1eac14f88a4a9a71f6c10087aea98f3e5c5f554bb90c22efaa43c739237952161dc8e86a8972e545cc87392e9150ce3d794d90f554ee62438c8b00154ce623c84471bc53d4e3a484871ea6324a90bc5430a7e1eaa848c7ad0a8e1eba7a9d7cd0f5d38ce32e8f530a1a38ca006c02d036a1b5c006501d93022b0c5748e691dae2cd275ed3352e2538c61bd8ca29b7f11ac99c4557b0322eaa0c1c7eb0aad038e75e9792805b06d401686d3001900b60da8183005a00346df8b3f0daa0dd40718e311c3a5dd26e8cdd116353fbe3df8e689fcf139428f4fdb9802302c5cf8b7116ae2cec1c582b303da2b7a7ced6fb17fe30346048b9d16de2d54a7e8b39273a5d6416c8a170f7e07b4638879311da3a1a788c7bf27353af6c558b969cc70b648484ddb96b625ec5b64dc1971e2d6c5838579270d060e0da8183005a00346df8b3f0d661b5436c83752a3e2de45c08b7717122dd401a8b7f0c0a1ee439b8ddb322e430a082cdc1020a2ea272fcbcb17522fc45b394bb16611c9e3f587270aae006a082c10517e1229e494895f1b263f2238fcb97164a2d045cc958916b50b2683c993507720b22355c9291d79139e13b81de87371cdc8ab428f8012438a129cbc517aa2dc45ab8e5f163908462f8958e830706d4016800d1b7e1b5436c8b3f0e3e060c0719774830706d40168dbf167e0dd400686d90daa1accb848dcf0306006cc8584a92eae2ddc14797c91fce61f4acf97a50422094c15284030766259457b8a771d024ca42bc995f1fde63449c3925d21b62bfa129cfe72e12094c5e88bcf1e2220447de42539fce61f4b84857932be5c844b9924f15ee2be453b8efb32263fba108cb77120a3f9cc3e86ab2f925d5c1089709070a0e6c12984e7054a0a8c1d9896515ee2bd453b8e8115ca4ca42bc995f1fde5c844b98fda89cf24147f384e7179a2f445e7881125f9139e4828fe730fa5c242bc995f2e4225cc9278f9d15ee204453b8fee851f1d2c27388a7051e0a4c731840b03024afa147c74b080a100c0c08295051e4afc40248a787ba229c80e840289cf1d2c650839b09ce20ecaf251e586fa62420c1ce8306fe060c31b94790fca007287dc1250815435e31b93030fde2472674cce917e13a66478892f177e3a645a84fef977e2feca4b8bac9fcf30045d98c0b0f7a12ba7ecca051d593eee98187ee989b26dc626877e9e13301cc8e8b569d9f25cc760c9291b293a8e7dd8bcc93930b644e44dd1962a2c6415a8b1299cb11ac0f693d2936f1e0c13b877e90b72dc47848b688c930b641a5963c897b2f4c5ff8bb116362ce49598b6e86cf0e0470f41b5836a0cec373800c867706d419d8f4d06ce5dd41b38085036a0cec311885b01c633242be891d0f6a2ddc5c48b8316fe2e0459f8b232b122d621b3c085036a0cec7a6800d0dca1acc6e789b68677216c0da800d0d66021431e833b1ba2117489d83670c9212f465b8d290f6a18045c38fe7170e0cf4be497b31d9e3394c9999830cee58347834ce597022dfca4290d68c93021419d81b52276003437486e506d23b021b3c1b5010a0cec89d845d1ba246c43ef951f123e24741a48fd88677216c0da800d0dd202142c98ce50676372c071913f227641d41b38ea30cc631442c3827308160df432481932c293a8e4a783a122ca3a8a1b3c6e90dca332418185eb06ce1fba672c0851b9e216cbfe436786ce)) (q (ReplayFast.packedGroup 6 0x411c246846f0e96379cc2d446f81ce01fc0d2858d0fde2474160896926622264c4483d52b02380480281530b764782160c58d208e0694376896707aa0a64160846f2436231c403446f9bc65d3400542c1ac42192c80985bb100e23f413b8f5481cf01fcb0896471102364437686d701ce1fac22882c10069039e03f8d9108de01fc6c886d70dda591c073888112d621c4b0881a50b1a04dc14c8293238620dcb1088c70b8218c45b98b8116fe1cdc552cb7916b22c8c5ba8635160927aea5a8b3e918f486c3ba880a8ee718c4981407f80fe1bacce781a52c2225a442e90670ee603a4704891d123e18b4a03441d954a4e0203fc07f083a228c2188968883b21c420e8631123a60a403f8431056d21c6cba90f4883b01fc20e96a708de25b231ad32f11ee4aca20ec07f034a163409b841d092a18d4217c3d512ce054c330958d000e00242138f0c883b069403f8137083a1f7c48f8383085e18d64b684318dda00d2217c3d512ce18d220ec1a500fe04dc42e982920ce5bdcb2384310b1a3d5c0828b87006a1bb44b6978902a63804330958d0cc6134c2138b791702240477088c705ae2ad476e841d20f261fcb7589eb13064cbc597441d8fea61fc4c18be8826f25a44b586ed07a901fe21881a504fa1074c149647111e249cb55906712d2653414986b308a21ed43ef87eb170e01fc3188d9b2c0e5894331868f0ade5a344068b8110e23d5cc918ae915da2a7453b8e81284a2a4c5bc81371cbd01fe0d28431083a60a4b238927111e6534b55829308a21fac3ef8f570f6a25a4359802f0b1a39dc480842f206a4aec78f9029009201fc5c08b79160a0b5ca378b23265e2dd281ac4510b1a235406f856f0b8e142cc4c442fb0522e1c13e842e9dbb2e5c5838b8f17162c949978b5a9cef60a43f587df170e1ed413e8e771dba50fc81a842f8cc61a3c2b7968d101a10bc438cb7313062df2217cf5730fe2ba45768a9d14ee3a045498b791cbe3b844818b81026f5bdc5ba8763085e11ac5be8b830eda57cc3048871157a16142ef8711131e04dc4dc4ee1adee3b8457450358b1a17042e398991236109c00584f32f5a40d2a1fce7730523d5c5c390672c4a50fc331868f0ade5a344069493153a3a0472f97ff0ec9524e5748b3f16e60e2c4a2543f8b1a171cc4c807f084e66faa12cf572dee3b864638b809dbb1dd406f44318b1a1a1c77f86d72ff510760d2858d083a25a44b5994d07a23d3c83397ef1dba18c44908d9b08620d24c4b8b3f00b216fc5c385c10cc6635c2224edd87a206942c68edd12023ea4316891d124210c43f6830907053b7635983d11dba3d3c0d2943f10a23ea4316891d124210c43f6960707060c4418998752c413b762c68ee11202012476e84309dc339dc6fd95d0883b069442e841d1e9e18c46cd891d26061ed46d9d0672d6910c648e858d13c6171421891e4883b00bca6c82a110ba16346d98f4f083a2404770862d1bf62474490885101be5a9418485c49dc30694017885d054253646d98f4f12da1b9c8208ee11a220d14833940786da5d5cb5a4ee19dc225b29d5c38b05f54cb63f284a92cbe0bb220ec02f10ba0a84a6c8db31e9e25b437388fd284a1074967802f10ba0a84a6c8db312da1b9c47e94251dc31acc37395d0883b52842c68019287e21447d4862d2526037c264841d0b8136ce4b686e70d6606946d9902323c63b84ae892cf8c5a44763f6891ca0531634c75933a9dc30e0c4908edd8c5a57426d9c96d0dce1acc73b8dfb1b665accae84db39cee37ec0d28f4f20ce25b437386b32eae5744a7396b48863163448e97050b8906960d2843109d31bac69f4431834a0afea208d0a834b4cb42189443213613a439a82bf00661bac6dc89691dc203a442e8cb7123e24741be86010c5a2de46d98b81312e069459b8b19175e4cbc5b641a5adee069215fc2bf09d223f42189443213600d41e6904b12da25ac73b86b30dce53646fd95992ba137ee3f18cbe888b241cb1e42bfa8861634967902909d2447499684312886426cbd28035079a0afc4b6896b00321acc373885d052a5284222800b0e9e37ec316929332c23b726fdc7ef1bf51116274909b288610c481497a5006a0f344b686e7294225ac14a885d0d664cb415f911d0b1a1d3422296a91bf732dc6fd5029a05213a2996c6870c521b5c98f932d2779342ea21803489d3510c2c684e9000a342c01a92cf8dd625a42a195669a17510c2748d0b0b1a24047a781a105ca0ba4002843121360f3498f896d12d60afc35986e710ba0a549678edd123a18b46fd87810f06552c9d585b932554b3ea03807e9a17412c01a86eb2aa113a62c68901288613a40298d0b2f621bac96789690d1e524abd8c58d288613a448080531a163d3c02491e32046001c218909b006a56341e686b30dce1b5c4b582bf10ba0a5476e891d0c5a37ec87185b92da93b762c68edd2e0a479642880de9dbb171c2e294051db9342e82580350dd6342a274d4430b1a4794375800b09d2559a8f2d09b2f4a4792bd7d32f08d623cc7b3504d8c161efc82657a5a88636e41e583690dce25ac82098eca3cb510c84d97a506fa4ef401a82bf86fa0f348f282bf12da10240939074af4b163448084312886426c01a83cd00164c7c4b6896b0dce0a54222848d2d5232dc1764dfbaf4a1004bab8f572fe6) (q (ReplayFast.packedGroup 6 0x50ca037cee100fe069403781738fa6221c620891c80df0624770807f034a16343b092d50b821714428962102e610c41c0806f0756410cb9281ab034209ec1698033005e41ba0b9c58d0ec217140c48ee100fe06940b98c5f06125a948e980072b190c262c6830900ea2404b92967282e716343b085c10cc64b5477f807f034a1acc0b98d0f8fb624720b9cb852fde5e346e181728ec33bfc0c48ee100fe06943008631123613a47a7978d2fde2e14620885d113a1d8433180350dda343a620c4e912d225ac37683d5053a3104b0a4761a0222e1a2dccb6513d62d2a0c4c07f0b1a06243b087490f9a543c22689010b725b54029800b034e4244bfc87ae8ec3062403f93bd034a163490d89210c6216e43b08656a08f3d3c8f247619c563c7c3598760831301fca5e807f1e3e0622808d87f15d62bb477d8a9320222e4c5ca8b8b0f8638f2808cb7d16ea156445887170f8605b45894e0192e2054cac686611913107c81b44c9805e25c40a9958d0cc200243a9841f2689062603f8e2b0312343c03f8e2b031213246e181a5277a1634331869120ce5e34bf78b8516e625b44b4815310ba19842698c89167230145fb8e693396519a644cdc330fe2bac77d8ab71cd25d046448b309adb121c3d544c9834a01fc77084c918bf226c6b644c9806a09f644e896883bb1d4c2434189831224820b9d04730fe07745768b93171e05cc5c541ddb0fe2df45758aed1df62a4c70082b31c762dd20c4c07f03121bac3768f1f20de1acc9de81dd14ca404482c8c5f001664f403f8753113a09f43008ee10f1206942c6978d23e641cc14e87b308c2107c32f86632c42095c2648b9b17262e3c5ce8b5b2386440a8f9d78d0ea61634a19979b08c2197c331962104ae13245cd8b93171e2e745ad8b9523872e2c48c890325bd1326bf78b850992411ebbd8bf6899361fc5be8aed15261c44386816502d641fa0eec07f0dd61bb483786b31dc206942c681dd006a3d3c83983ab10a266b4b1085c700b22dcc5c2962520622dfcbbd976b0992575459f504385da002c80ec75312013c7e3ed891e98831ec43a9917a83134ef4770807f034a1634318818926c24094376801d258a51e24f5c2d9071627aa0c4d3bd1dc201fc3c481a50b1a18c421891f326c2248c96a85c10b8a5e34bf7801d2c4a198c02c8189326e25c442e954d1e3e31045cd4f1f9e3e2e4c8818b8b17322d04592873912564d4278fcdc3203a2a7478f8ac115ca4fecbc04189831251e281ad6a712d93b8603f8ee10dda1bac814c035201f0f448394f5585d25c9278fcdc32e8222c445997152f3239149048b2e9e1b080cb3c4ee180fe13a4ccb89689cef1e7c1a14e01965e2cac9618b269bcf4a949494de387a225c26d4d043001535ce1ab8afe98eb163490c4c5d889a002a620cb6d18062d4c4958c118716192255ac41731112a965fe97571e622cca4f6c63106cd27ae90193fa90e3063c61e41898312049409485c2906f1cdc16c956b037a27b2360c559151a2b049ac87150e2e3904360935490031d2c80747ff8f8a520a329c00700120bb4821464d806a53646d445d5a0122c12263c06f0b8910c6318858d28ea01ec1bd989d0c620dec60882c181be248a11bcae915ca29dc2ea907a81cf15cc26340b98c5a346203fc07f086202e4aaa836d123e317c07440b988624b3c073807f034a16347a782c1017225b44b480e90766226448e891f07aa18a41a481530cc2196cb2c8b870ff620043ff86630d2616e46268b732c4a0eac11b82a504f606c42378b7f170a2df441089ea88df625c5748a0927562cfa11bd7ef046e28cc77d8b8116fe2e145ba8b7d104255dc71d4237967e0e2c1f440b980fe1bac3768c750dae069421887730dda062c7a782c107564b3c00d807f0b1a259c1ea80b905320a4c3a5890120262014405932d257e194c024813081733d3c21892cf170e06945b9807f12ce069437683d510e202e421897771a6e0a64149801b08de0b0436b80e7106e1934abe801b1e9e0b04b129897086201fc2c68aa5123e08dc3da81b103be09dcc5a80df0e6a171c02c8b7f0eca2a8c6768b3f1d7a0bfa552c60100363d3c1609625034a039c438843100fe16341a4891b047606c40ef8277004e62d462084590e6a171c02c8b8517022dfc3db8765318265b2326c58d0c9a404c2dd88fd0eae614a41bcf4f2c4a16344908f510692201c40688c70b8217143318059170e2dcc26489eb16f91326c4b8ae91412526c59f446f8b1a1d64c5089012026231cb2f81a1283a1702160c871086201fc81f83791ca624847d180e90dd61bb424682c118e910c603f846f2aaa13244b693ad08611326aaa83d309925ee44b444c987a63172237c46f0c521b5c074891c88df01fc41b81a508de2a9407480e71e9e2cfc5c3887100fe259c2648dfb253d2a9648e891f0c620e0a264c58d099218c448e87ef2e0a57142e044c99e9e2cfc5c398972fde16341c1891f0fde5c14ae285c7331601644068b7320620e2c5c0934711da2a92237c87100fe20dc264846f28b6428400c4871a1ea1b9ccb28968906f25b44b593ad0dda55c2264c58d00fe411c7a780e7034a5ddc237862d123a03a4376896707aa0a6426485c10b86406cc0844c9ac421a3c32590130ae6201c47e94a10992161c13b8d7288df0694bbb858d00fe) (ReplayFast.packedGroup 6 0x166c7a944c980920034064827b0f9a1d843a481a50cae198415d885701fe1b440144309809213a4006427b81920124c838049001a06943fa827b0b26132444380c92f1a30ac42e9067265a231a13dc7f528860324024800d034a25b44b483d304f6221cbc68b73170a21741848b8732e22bac77d842fa6aa2dfa184c8872f1a2ddc3ec8b7d20ce394cc4b8e0084f7012406487f5288606944b6800d12d2221cbc68b7310ba054c018842f0cc663d4bbc865b09a616642cd827b16ee4ee45608dc3061110be024800d034a25a444380c9085d457e3ed8e529cd3390cb5084792bf938065bc8b5916fe2e1c84f915e86130c247348677165d10be42e90672f1a231c864842e999b5d14c9648c7abfe2f0c5e08bbb208e231c5d044c992e20f4c0188049001a132470048c78f864572217d753170a2dfc5c38f2d16e90326024800d034a25a44b68d3f11221fd40a980c90f9a1d248c599cd1c66161c95540c98fea0324024800d034a25a44488d3f12da3c5421785990b36002c64588c70d2a621c2b995fd009200340d2896911223c5442e8ccc885f06944b687f502a60f4ca2180c9009200344b4889110ba34fc78a91c32f1210bc3309561199a40fcafe4ccda65a2dda3fac049001a069469f91c300690326024800d034a25a44488d3f12da1e9464787a1199a054c48e853f0b32121c25680c90fea314471940c9809211840d28ded12da00344b48891191e33341e987a1123a18040a9853f0aee34fc2cc848722722ddc1d9885d1e2a0322463c94b129e231cbbc53ab971e2e6448c92ed0e724aa2064cb7d16f22e0c5c28b7316b22dfc7c68b05101e024c06485dd167e29e481f8efb26ab3e44591535193ce177220ec41d1d211f2e3a487cb0f554d165cb8bab27022cca998cef7170933362c9815702a614fc666532d96fa2e0c5c28b7f199e2dd297fd7ff25fd4c8e3bf87611ba626dc42b81cf2fc14b7e0ce8214a5ab31c474852c59762333c5fb52c38eaa3daa81acd3f20694a9663b96a6a53f044cad4525b856220544594c5f916622c4991941a931b0b8c62f486390c6263290cc2032d79317e0528c5ea407205415788b2a3af440c5c151d38eaa07f48484c29977230a45f251c3834a012413e800ca2bf24643f04ef796ee2df45bf8ef716e9440e5ba8e0f16fd31ce63995a6a0df204c9b94a21aac25ae2375c7492c59069637586ed034a00d2373c7cd0e9250ca0d2c1a50092003437393e4913b1d443ed94488dcf0124006875111321bb437586e7053a0a64b0a931910161f64acb43b19072159c1698784834b01240d29441001909862018409194209e409383b0834b1bac02481a5111e0034b5587d3053a0a4c69a87b108a212cc6eb41a5970a1b9c3758049001a440c13081a50f6a2dfc3e28e53164506960d28b7716fa2cfc5bf8a210f8a2c8a0d2c1a51b8509868818b851706470c024800d0dd61b9c44e826122be4322130c049001a1b9c37591c3113a41bc17786b323a65dcc901975316fa2dcc5bc8b7f16462d649c38b052062242439c880f056629d453e8a7702da541c76a8a9b133e2a3c1f791d70cf21d941308398a407012400687d91ca547ce5308e3a913b22748f2cb7d0c062de244ed3c523a61f6444e86b316fa2dcc5bc8b3f16fe1ce44078a212b0a2c8c3b2835705662a645518d7f13f6087c0f187b108c2403c7c691fa94432de43598ad916b228847e18b04a3a706945ba8b7316fa2dfc59185592ee9470e0248b76a2bf5dcc9e851038092003437686eb0f9a1d24b0a9072a0df0d941719664834b1f6c0d24c19a85a1564883937f08d2306282dc55908ce38ec60ccc190e2941661c28eaca08f457c5e04ab5929e2ad44a5504397ce2ee45d39497179108161028bb88c97588432590849c4301cc2e34103800e040c01a4d4b82a614fe29f8660992f2df45828e2116e5321e5fb8d4b17fd1f9e3f3964092573014604905b17fd1fd63e78749136d14fe29f841f2b19137649587f5190e5ef221fc43f192e1372809c50509fe1c32808c47908513d2e5b28b0329162d6a770cb7516fe35bc5bc4c6f88d62de262fc36306811e5623580931ece49fca6588f311ee1614433879525da0edc63745ff8ab2217c458449988c212642ff4c4d803a03aa0e6c74f039a1e02612cd090052254413a878098330594a0d4ab59f0e496a463c27922c9040e081958c8ec31d2490b8f4b0efe552c626468fa5123064005430998122ce47348b9c85a71ddc06f427ba0ce2acccc88c09180a519c5fb41ddb0fe2e1a0d2c89d04021eb40c4c1dd0f6105ce3a98c25006901fe5a58b531c762d0a024c0490c5a429c03f404980921b9c64e806faaf2593a024c07f034a1634770806f0ea222440b986eb0dda012401a97f922e642d4463880482e722443a896cf18be4cc424393190f56574c14e9344809301bc03f858d18b622443a886eb0dda404c83785c731320124c6d406f9dc201fc0d2858d031201bc3a487cd120205cc226827b18be5634bfc97a300a61ebc01793b92a2509ee37586ed2f4505ce2c689b70f06588418381a10b8e0124176406f9dc201fc0d2817300de0624770807f0b1a411c13d8ab53112001c0048753120255741bc82ec84f701bc823921b1dc201fc0d286eb0dda5fe413d972b006a2274620427b8d1e1a44a40885101be))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18842fc561f8e921f4c23e8da705ce527464a8cb721c253d2b0ed53f019d54e6489895d15ee2bec5358a930b4e2e345db8b0b02da54e2b08c0ad0f520834b63815b1a2158263f58cd494871b743944a3da4ea359c0188d2a8a6728f452189b5004214cc12f5607b1ae4d1a27ec9291e66250427e810f072933deb0886b3193a0224b0399250cc63d1402c8cf6ab8b2d9435c8b6299ef571467b9608ac0f581c57456119252186c2c5961100b2170c3318e32ac233e2c8288af714122e1cb04d897167e635c17e50fd945a33445188a151226414487e8fc6ac0f2854ae2d8592b8957aec2c961eabab2e145bf8a7b17015716c4b95c4aba762944ae55c59f8e2d62abcc61b008a55e493a55bf925e24c45ee55a992160bf2acccb7d16ea44045c252758c36162c93a55978c36162c96790f512421dcc3f287db06f20db4022957924eb49d464e55798c36162cabc803102b2359cb2755799a5602cc2e180070d461162ab8c7eb21e901162c585c52d4a01140038c9d322a17eaab4c0931232182c9da55679d6e3a32263c6310b22131a975c63101e603bc2e4812925d5538641194e0aabb16ac03286b116391e5648b8e8114ee28543068794aa9b02a4ba7428798021efc4838b7103da0cf41a682d9127a45745748a15050e2dc4600833d03da5412a65ca4d1afe4e4aa50c62912394a860de87c510424a52156cdc9055a01846244dc78b3e18c49508dc6a5a3145447d91ee957b0b6454c8aa3187227ec67695050442030417f425b8cd64b4210ccca511662af412d82190381526e7eb8be117da19945e1549383262e9c3098b10a9172d345ec8be528f315ec332955a897312e400e4471940e265c23882f905ba26241c489a8a893198c4a5520f8716483aa21c751287f1f6caa14d59921235624d5cb8916f22d645be8b3f13562c12a12d21709e54b668ba92d89397056437a4473932a292c2bc912d0bb2272c0008472a83b11e422384ca908f00a46848846885323f447f84288deb1bd402486faa80f147435453ad8dde17da9aad38926aa16a29c4c57b0af22f1a9bbc2270f5d4dbe5748a6b2da14d567eb866517c13a8e7518bd4a66f001c05d47cf8e921f3c3bf532d9296145c39953238a7a1524398531f839e4b2e2c78591001527b64f6801d256301f41bd86312c3a03ca8e1d29d0efe00cc14a91c3119d4a763bf8ffd11b2470e25d90e0a0d315ec5f15067873e2532830c94d129640b634f92ac8f2b1ef43ca50298dfa172c5f190870cd23b5252fca5f0b551bae3a487cd21221baa7b0cb572e4e2c7450a8a31201138ce8288d933249380647f91a49bc723fc36e90609a170e2c159898126ee0fa2665c38b120e0ee498a91cb15de282450a899f05f64dbc98b4c8f93060e2c1ef890705de332cc928c4180922dea537c359071619bc5374c3b92220d641dc8c6714c328548e54827834e23fc47e90910f5a22543fd91eb006906ae024880b035641a4aee8033005e58c23fac897112212223cdc74b257e1e140eb81cf1876579236bcb7b0d722df2134c2692d051a3e3a489008d1310fc495442f809210ba221d013088510be372847d29d109f65e2956917f1032639c880f2e0e3972024c0c90dae0124006827d2d8636ec78a842f09d32e1c5c2898116e510be13e80c90dae25a4024800d09d2665c217427d81921b5c024800d09d209f468544dd838a0c92217c0c9263e012436b800d04fa4b2c3fa80c90dae25a442e8049001a13a478a96c31b762ddc5c18b851022209c3448049001a032436b8f1512d221745bb96c317062e14408882709d24ac45bf842f0b32166c48e863322062dd43478a9b0f862b04ce3442f8092032436b896916fe427c0068f1510ba2ddcb618b83170a2044413890516e61e6c3308ac109a610bc26e8e5307162cfa413cb850f6a1f6c3e687d9338e298488147f581921b5c024800d2d8636ec5c34689998e1d243b08e330c661984344871b0b32115c4db46ed84e609e420346e783ae1e02368c8991bc5138e3e8929c89934e24c18432f960a272459f4309904e4cda15fc2b303d205c41f642bb9fd60a844b441378e722e52064c049019204dc00684e9205104de3768f608193012400684e9057e012400684e901921f4c69a8f15110e3104376813712d634dc1498dd702a312cc3d840c982a2032213dc601214e43220d2cb7d130a2e120a8cb7d2bda2e12064c049034a003479481a50092003478a80c904f61f343a4876102a2164c48086570cc21324271415180920034064827b0f9a069478a87610e92419c8e186d1061236e46c7953d23c650dc44d86e709920f4c2bb88ff0b12550c7c4820902a2539c33182bb10ae2e143bf842b2df20cbc5c68b9d1e562e62197d845170e648c5748aef14d6267c73096092bd60e2cc6f430980920324c838049001a03240d28f1504f61f3436891c306121b9c26487490b1215dca2187f5101a5e1c3c0842b0362073c1978b8d171e2e4c5ce8b991736180c795432fb08a419c5c3832f324656fc8168ae88feb012400691c304f61b4418486e728862dcc024800d0192069478a827b0f9a419c5bb8b87120a24f45748a6b141224143a48b7d16f22d649d9842b1ba64c8c0d89537167d1b9e3a487cd1b6a323c37346d1834a01240068f1506120124006827b0f9a470c01a84c90b32) (ReplayFast.packedGroup 6 0x6144aff8b7732e22dfc5ac8b8916e62c8c58290312c4e0e3a2bfc75120090e3e0b6861112262b8c5778cd1133e3f842d7922107d652b4153838f146e45dc2bf908c997303ecc834c99977230a4a4985a4983f442c57b485997763cd45df47cb81f61f4c65b975310b25dcc3e5844f16fa2eb6582908727a22de45bb8b5917122dcc5bd897d0cca3b523e5c7d3196e03ec42c97730f9625de07d8b7c8f976144b5c8b7917123e2c3e548598fa6366407d87d30c7624723e5c6bf0e4b351c2cecaf714ee4e1a1d7c6bf1a8e32e48fd40fbad9203ea188c6c923f503ee3e98d011c12394c18880090ea60ebc6f08461123a18a43198c99196e03ec43f87ad03c62d64b5c8db081f71f4c7048e53062200243a983af01f62e221d7c7d3110e1eb4106829d21c20a6c4b74137a2d2012444440fb8fa638245ac87d3123a18a465b8e091ca60c4400487531bc203ec64c8d0116ee03f4319895507ae3e3caff8ddf0902107c00380b7123e0d2409b885d111600d439280ff0b3a0e14c968b7f160a2dd45bc985d16e62c8c16b8c6708761f1c97a413792aa5ae46f084610f5a078c6d840fb8fa6340470489551f1e5ce407e891d0c5257fc729831100121d4c6f08461123e0d243198601193232dc44491cd01f604dc42e87ad041a43842a68c1e81f703f43e98c991a023824729891d0c0218cc314831100121d4c6f08461111225547c797392bfe377c2068007123e0d2437e8cb7075e03ec42e87ad03c6083438e8fd511a2216495d8279325a5ae416b92a92cc90ebe5af8b6716422d74b3983af0f8e10ec621838528de644207dc601111247344aa8f8f2e7257fc07d89771bba2e545d48bd927120ee43e54977ae723c845c58ba5175a0ee44bb866f102e3652790d73923fa29d457a9389171e2f3c85883b91e414e267b391fb0d922c3a8fec43b1536335c9c794c52da21a043378b2d2c624fdc3b551cd97622c6c59c8b6f17862f4c5fb961f001e3d9c3e391fd0949377e18887d31c12394c00487531bc2118464c8d01123e247431486330c0203f4183831303b6473413b88d111b2221c2a68dde81f72e341dc80fa826f04dc909cb670e722daa09bd14711ea04dc909897712ba2bdc50a99bd18ce1ce45894137b26a0ee409b5213960e4eac5ca4ddf9f1e307e5bb8b5916fe2dd45bc8b232ea661743e3843b24250c463e9891d0c66394c6808cb7183e0c446ef87552a4d377e3e980fd1c12394c65b8d01123a18cc60f83111bbe221c42e891f06260c1c0d88a030c52180464c81db1bc2009c8e682770e6a23ecce088d92d920a6c391977f0cae2224b5c80fb16fe2dd45918b870f8e10ec79f8fa18cde2dea6efc7ab0f621d5410694e3052209dc4684c1f890e59a40198fa081f73e3c5af8bb5178a03ec5db93c70f9732e4b1e43d5841a1ec2188c7d31c125b2465b8311110e25a44b587b10dc60a741ea43118fa6382472983111bc223f439a8a03123a18a431986011a0203f460f8385063a01645bf8b7516ee2c8c5c38b832ea6205c3e54c1f81fa1f4c48e86292bfe280c3198e53196e2dfc5ba8b7716462e1c5c1968d102e1f1c21d8c1e9113377c9c48bb48b3b5f247c796a515ea5a121d7d5ff16be2d6c5b38b7116d62c845ae8b6f2ce61f1c21d89772fed0c463e98a03123e0d2448e86291ca638246808c9901fa32dc00282e50eaa02dc3d587af110e2224a6c81e3075e0c442ce86d907ae590418e83852d525ae6c528b88ad533e3c5ac966514265a96572968d96fe2e245c38b83205228aab42d0292ba51c9636c865d0e4a0572b39d07916dd5996c2e832aac83011c040812502b916763e9891d0c5200141728d010b3a5c9282fd05f181958f64ae89650d9242c2b18cbd917c2205c5ee561f976210ec5fb4df58cde3652188c311063a0e94956856b29e90c461888953810204b44a943af85ca1f4c48e86290c6618047298d0101fa32dc40683af089e2124956831d00b22ddc9c48b7f16ea2c8c5c187390f9710ec3e38c42875f0b9400292bb325a09e41d745b196c60ee45c840fd8fa61d2407e8009039e24742d886330c52324a2d8cdf50f96221c3e980fd0fee0d943a48009039e448cb08891d108620c4bbf885d101a1e0c65b8b7d0b623256c288f8f17122ddcae98af515ca3252b08d0f51e9a324a2d8c5b10ded37d63a487d301fa073c3c182e5293a37d40048cb7123a12b464990f52cd2121c7d0c8892d11377e9c48fa081fb03f43a487d31c12394c48f8ddf082e10846e9958f860e24029e9cb0d17923a545c7515b973a19bc5c650b197a625dc5c75029b2ce2e1a6d8cb0516ea2de4591975327a503f63a487d300160b9ca4e80fd1c1224746ef90290c5a18cc25690b11b6140a6b34848721c208348484db18fa61d2400582e7293a38246ef8461123a18046cc80fd196e18ec25684b3051243841068db11de65dfcc2885770b36421ca4d9028a1c31c746eb4ddf8e92377c3e5502996ee43846068b9f17de2dc45ea902916394386ac794b120a121165bc8b7729e22e1a07ec7d30e92002c6d3884501fa50cc01a94d908fa1c746808450992b57ec5c340fd8b2e1f4c3a48da705ce527464a8cb7005e02b416696112c5a03f48e890e12d0921163e987490016165c3d687af1116456c056962d01fa2114b0f40fd85ce03f4c13562d8dbe)) (q (ReplayFast.packedGroup 6 0x57dc3d74de5803213423e8cc150906080c3e8874921224864ae3800b05d23e249d18de4889f41447859089089e3e2a87cc97d16f22c14b328ee9142a2bdc6a350a38e521cc4826c1290309191e4d49297076a0b6416f832b03d20702317c6330af914b62c3812f0eae1e1428c84190c5e00a2000c92d000200ec323926b0a5a137a7eac6bf0d6a2dc40248b629c03162c81186f71202002c226879b1c0128f630d8593135e170c93a8a3d1a561ba47784f798cd219945b7959716bd3d2e5ae87bd0f122c0c5b286150ab22c848188f4b0f1e44943318665085626bc5af4f4b96062d74007821716ca18545b487bd0ab2293452b8a5314a233444ec89fb133e2a445618fd51ef22d6c1598985206205b47389221270222e43c78f4b29da07ac8df886729d604646254fd596d22dc419e897910ca1ae4498895a9ef329445618a4f19ae2a6c4558b6516ba28dc5b596f316de3de45af857b0cca383ccd78b6706ea3584833839f196e34243bc97e69ef343d430d87ef1a52011422a8777214539eea65904c946f412caa994448f1f0acc3de8559001e05b438b8a8f152227d45288efb1ce2129c3c7937e925324a4432897f0f7a182448c86bf11e63bb2169c2d31dfd2466a4c8d768863162c31892b108625afca3a85190d59216648392952ecd20b685a848323a21d243e69179033a08a4bd0457f8c52495a0eec0fb16fa15fc3598f1503b915be2b78027059907760ee8b888aff07745c4857f105a38ac1bd804301f603f43e98cb70092246442c8bc717b259ec79a8bdc90b31f4c65b80fd01f6010c715837b0afe20b448c891d0c02221c7dc880d11a2233c2a6870d151a28ec51b857b10b236443a893e52e921c74c1b4859926e216487a8fd5179d28de496864309a639ecc3f4919923a18040248ae915da29ac549871127a605b47a690f5172a2e445c58f79171915fe2bf882dabce38aa2bfc1dd1c560d9402180fd0fa632dc305882d173e2d6c02488871232024c2bf8b91276a1c3453a854d15ca233c4068fb8905b182c0ee8e2b06ca010c07e87d302da1c445ac857f951a2b945478a770c1624dc735907b2ad223bc230893d1406417c0249630850b182c41641dd9c560de41b2893712aa0774142862d1a690e3e5ca8b1317522f645b3816d0c2a0e3a142ce2b06f20d9449b895503ba24a41bd8349008603ec3e98cb72d7243e42c68b7d0afe2b8c5768aef19a22a4c4cf8b0516ea2dcc5ac8b230c2a05b44899221295a1c5c8d7895d050a154c51b457f808603f43e9893d30fe2034501875110fe15fc20f8802a1f338ac1b287d3196e0dec02180fb16fa2c145ba861521f224a48288afb15261c440b68b72a1f31ae45bd50b1981a1ae45f0508fb3762e6283bca8315d213f632184fd0c89401694487aa9fab2f2c79a8bd28a9f2c145ce854f16dd35b66449287242e35b2021c7d31c12010a7e2d07718193dde5e48bd30cd22f1a790c8fb0b32162410490b89db70b8c1b2904919fe539c68882092f8e001c820497791f616642cd800b03fa42e2416cddf2a39153e606972d1dd2377c6c34043892a198c07d80fd0fa632dc4bb963b00860124715891d110e591c1a4837b21ea18046f08b7d0c02012433e867b0cd23d245b18bd9161e2e445968bc70f8e003c0b689831232024c06689d113aa273c4e98a9b15ca294c61c8d7f1462153c41689a912d24a5c3598fc49bc32c6c59c8bed173a2dbc5f08bb117a605b4ab4800f0126499a6efcaf7142a29dc6334cb98ea632e204bcaf7142a59945ac40439a6a1f4c65b80fb0cc625dcb1d9851170e2df430d8f8f17122dcc318903116b219ec33e862d0c3618c4300859f05de010c5bc406b801e05b44e98a1514a20334b1384a7224a43e4045840f211d010e1dc89291b1a1afc57b8afd142a29dc4cf8c6715fe2c24b1394ad240226b44d489c5131e280403582e1012e469c0214c679f8a319a65cc4171bc125de07d89770f9607742278c1f96ee19945bd47cb8cc60124b1d949a8a071f2c0ee8d350c46180407e844f0fa63be407d8cb716e6140c5be4a358e722e62281c50316062c745858b13161e2c246d689090af6307a281c16d0a0646745af8bc5071e2eda281c49912fa2e2224ccb7b02da12644848b67071e2fe224cc57b02da2e2484486b90e222a3c5458a6b19a216946d6995108762d720eec7d30f963be407d8cb730a225dc0ee949b243e32e45c480fb293603f4aff87d31df232dc24c8b07172a2d6c5928b8d1722244c30886b90af6140c5018b990e72580413f887715d22b8c43a935f19a23f844dc450388c211f45c5800f0f8e10ec7bb44998fa63be458287d31df240c407d949b01fa57fc5ac816d00321f4c24c8bbb176e1ae46d694db15f6205c5498bbf0e22280c23e819289330ee4489816d0c22140c6d68d870b5e25745ec8b2d09321c5c5468a9715ca267c49e92c107da20ac1428a3689331acc308816d0a9a3a5c5d2800f0f8e10ec2a9849915da28d496092dd054e0fb224cc99d13ae330c2d284a50aee1262281caf515f62bf45728a93133e532449e87110e2e0fb428194ed0d721b0c36289a929ba2cb265ccb1b173a2dbc5e18c0d17c205b4308838f8d723b6c6d641dd92ee1f4c65b80fb30a203f43e58ef9159a164c65c857f071e2ba40ee438f970e2854535977f2d72) (ReplayFast.packedGroup 6 0x4324821935531995b1e5948bbb177a1cdc3dd8764ad7b558cb54cd4f2705539e1718365273e00bc0ab820f29cd4e2e482857b0c264e0c2d294c500c601749c550ef8e8243bab52c3f52d011936b3c802f0c994f869f080b5029604c2151c035040e58d444a82a2aceb1d5410390710f5931162fd8c450bed1a6634c96749a2b1e043bf81d71a295a3e03e869d0b855a3658e8861162d50ceba49432a83f23fca0f56898ea222448ba9318ad0b1ae45dc567f97f22f9435c8bd8ac83407c49f5377a08e1c32118c23126ed58f644e80349ebb5a643d98f5d1a6d58c63d69091114958b6844895a9ebb056c7ae52f39f0e067c42a407580ea16442e3522781fe197a3ebc2030fae49da669c0650c2606f41a682d91d26334c9834ff78fd618c4a35801b244e08fa753c6371a690b5609b8bd5075a318416a4d0d9a1a13b437285930cae048c44987511fee2bcccc48c331d4d49de3a89276975b25546e2962d06c246744aa908711122eb45828b9325e62d92b16c955210e42242ce9050ac4f2c345958ba3176a34745e550dd92221764a86995f17413dde5e98bc71eee2c345a38b2b125a29a49cb90dca7632f7c5e88b5316322fac604860b0d6a05b4334892d23723c029d2d5df12e1405e90d865723d61bd49d8851b202d290e5218cf50dba1a7405893a4946b28d45ca504da09a1ca2b0fc08919e91dd665487751e3157760248b90a303262c8c0840f0b5545d68ba880aab9b48643e88203182a32440ab83430906390aaa8c0492aa2201440195dd004e5732aa8c049107620f4ae695dd1015536eb109938a78b256c146895ea52f15644bf866922b949b62c08e56a3c350c48258ff1806a1b84aa84e9ba9b632da733c1bd12161a6c94b85c100b210ac93642bb9fd61b7415d8dcd2eee397ecc7960a87f31b241fc4d978f92266c5298e711fe21292632c375124920263a5883912961dfc28c92aa900f490c404880716e520269218759070a37146278a0d133a282c634806512162dd42cf843b2286184c40486630b561ed43e194d71a025d2a627ce0b13922d6a404c43b2286184c33185ab129623cc74d48078eb20e146e28e0b1416266c1ac92430c66429c3ae82ef123a1ed43f487ed25fd1d664a786a11ef9021ea6b96c910661a7c3508f0f0d162534138826b084e221444180350eb2021c59f47598d161a6c2bb88890c421b7cb16880702961cc2043c83329ae1a7c350868b129a3c3c138826b084e220c442887f2c261a6cb648087312e0dbc1b68b77160a2c8c4038e670fbe1fa45bf8d1d16e9021e41994d70d3e1a84345894d1e1e09c413584271106221401a887f10ba584c34d96c90692201c733891b0fd21fac04387df10124f142788007001210946cb890106de0cccaa2962d2112265c5538ee11701021e41994d70d3e1a84345894d1e1e09c41358427110621fc4429613100e399c3f587e90f6a00d442e83850d36198cb6488fb0eb21d2c3ab93c50846313c02c808731460bf4c308a0b140a283463889c1133a2de472f8b7518ca65f2627c7570eb2002c92191db0e6205e408e814b23c1201e46087231239109e4038c4f11aa109c2b284f0ac27535c7878833129a09ac3458881262657fe4a58805100e1a7c3ab84f0abef5ddc4b5854912d9041e083818b0261579e21d8b08a803243c4b0895f126221945ef4ecd804604b4a00496392121564869496192c623944b04d139a263b345e654fda9fa3a3aa93c61b08fa1f6430c9081a1024a4aa8ec9090cca4404a7ecd6b1ef553ae1ba8b729c1f2dac7078b66a9b70dd4833839f1a523584a7594db1b9a18cc3f754eb873e419c1ba965329c73424a6ec7792e61536ea6c840512da04a483a54d9879e0f34a02840b04e60b3aa6ac97f120620847dc5155aa56455489244b982da185438b422d9df218948d39521015208b425c85fca9971b7415d5499874a253240fc81f07223f22a3ac309189151be0f696f48f2723d416d82dd131e43b44dc887b0f2548f6499923ca3cf20e43a591e6a88b30cc4a854078cca15ec66f512f83da25747438af711ea44ba79ec9151e7a1e5a9ffc9d713ce03342ed815f0d66582a863c911278e1b248634eed8b0224c43648eec9d4b06f475253ab951e29aca0453a386d24e261e58344a5bf024c77494d5230d18d631a88f325654b7616c8c3a850b1afc1424e7d8af639f46d652c18f0e247c187894c81cb07b41a682d901265ebc0729504a577160451f52a980f205fc07652978d36170a155ce1705564ffc1f748a986f238aa12ed1af07720fac1f6825d0556156438a88a90e2d499e28c8f44a44f4b7c120454f8dfa2f4c58d860b30a2153a910c12f0d5d485e17196128adf11442b79688988b17d40ac9432948f0d5c15981bd12260ee46c382d91d122bdc69781e5153a28244e18387071248d417f873b1889273633284d98d72556a26bcd6120ce03de7c39406813f24cc00785590cca15ec880864324d62a3c54884d709b2274c5288efb08ea291c52589cd23fa31240b480f700c603d406780c706aa027a8fec815244d04fe498813f12b5140e715804306ca140a8e6c43b0f8e18442ac8d251c1d469e1bd82e31d6a437c0a69770a2ef15643e28d83224a295c528899f158658fc4ac9380a2d31f6c171967f2d1e550a885d4fd1e593e2e3a490b51e17))) (q (q (ReplayFast.packedGroup 6 0xc62038c2e700e20c723cdc8392bb23304654812f0f3554864a6894f109e3c3aa7ec07100151b9e42786e6a06b403c81a93778dc24dda72fd3ed1fd6188436e94cb1a820cdc72f44818e92438c48f838322723e2cbd084812ff153ce0f1828ea7031f249c054b786f618dca875499a4aa2bc487b4fe59fca2a2aa3ac96d12d666a4a34c5490de90cde7f586210dba0f4c4908969066e50de64885fca83b1ae4ba350c1a83a11e42b9853d216925263a58831218113063f289491c3e1e0c260801aa86b10142058293059d4fce0968375207e40ca296c74b107233044a5812f005209d4296920695c32b8440253d98e963eaa9d4c7cd01354e5e3ed81fea3cf20fc4a58c790a32479a964d2c9274d4dee00484252bc9211e3f18846a6ef1b8c01a4d43890e59a46a15351870253ca948d35113c90dae1b5969aa4c700243aa90b890331ee440c516fa72e0fba400c62d1001437e3a5877f0f023eac57088690a862012143c559050d0a3e84887af21725fe414747a380120014be687a30f0122164418885006900b62cf8f3f005a2f8c332986117dd0e2648493d905fe4fcc17c82dd07124b5a6aec7bb135a45bc96b447186ae06f43dd873712122a6c5038ea12f2a4f6417f8507086a23c447b88eb08e108b6171836f21be54846ae822ca20f1f34abd8cc685ab0b545ab5057800a3934a1b8547114940b6931893c8fbb1f74a3445258f6e219c29288b08c8f28c45749435299251d2184c3531042181c57b8af5153a285453b8ae525da4fe4a3194c9061256f447a82df05c2312496b8c210c8e1daa219c98b086631226c4c2d91d423624631502b95d22b8c50a8cd112ca5c9a810c8fb0b2a164c402880b0a2213c2731c57b1a3935167318d8694b740846a28a5a9e3b524c7a693d099370e2ca5b4c8d8bb2177435a902a94b70acc3e2821e93ff18c41bd807b01dd27be24297492c9d14ae1b287711e3a46ec76d929085e300c401983da846b0acc3e48f31101a45520fac66517c5066661893a880831cdc21a843d1d0215ec498890f1f2a219453d89c312b6066457a8a3b156649ac32180410a56263c4ff8a5b09be203c7de8c9b191907060cc87b70e6e24243368671043226b496b89ef0ed2070417981f484331edcb668825043107d60cc81c105b20bc411a81f49deb2fd469d8ba89a73236c69c4465a6ee2ee21bbd5d9205a1d620cfc19f2931065610b8737121215ec4e182d7153a1edc7408a6b0876329c3b18825104606541bb82f51ef62d2a0cac1950cca19c45f781c1135a29ec16e8465131d0dde4848a9d14d61da42d681b100b20dda69cc90f138d0ad65d78bb117520ad45d54a359f62006a17ac90d153a29ac4e18ca705ea16b24e3cbfd175653f45f8470fae121fc48438bc717922f545d18933327e34e4bb346bd971e2e4c5cd8b8b25d22e5a301c865282d13ee30184fb082226a452c84df0aa214ac77a955689435bac5a7409d8fd651ac9828305123a180404e8b8d17722edc5af8b0b233a2f14a488dac813b1fac48e8601123e0d2418293052dea172ca358b7d013a2d045c88b5b160e2e7c48682d90af65024498891314ce29c44e08ced13920e144a68833108628d204ec6bd013a0a2cb7e897d121a01940b68be3176650245368a7119ae31a44ec8ced151a033c4e4870f093a12841c2894d101a20cc4219056813b2dd4b98891307725dac57b8afb15fa29ac5048a151526267ca1691070e2205b40b28b01121a0b6470c919f26f6271c04e576b9b5a361c47797388d7b2d8c59e8b0316e215ec35e52e5b0de522c9728b74a9172c4ca458b94a5cb5dac9728b532a3a2d22972c43b2ed64b945c8951d17355dae58c94fd161d4b96032816d25ca169abb3cbd1171e2614747574d9c22335c546955b30f5433e5888b0116322c1c5878b09121a26142bd8e8f151e2a4c535935d1ef62c4c3f290ceae732d245c88bd72ab62c3ab98cbe30af6619a7bacd4112da41cc7ba571597422edc5dc8bb51112432498e8ed11c195c1e562870ca6bb2c3c5818b1526ba2c5ab82c90d172e2e445ad8b99122e5c0e39f82d912664982b7ccbdf16da2ff4601935d85b2245c9ae53a7930a4e9aa99cb5316022d2c23f8b41274e2d0a837c90d2a660b6470896d3160e2c3c5848b19162a2c5c35d8985122e1ef491e8ac120dd08ae66b8a8d14e233b44ec8bef173e5bd45d98663163a006c12280892ae651ac5b88799139206c41c2894d1aa604b4091822aaae72fbc5cf986f18164e9e2ac84b884572034b7a8bb30fd6210c48f8bf9141e3004a9c8da72ae608ac0fe845118364e9aab9c23b117e1eb2a9cc8fb11fa015c9445533921a16a42d2806518525c2c5885341a10e5bd45a48b9117ae2e944be860f268251ac8b096b317be2c3cab9967ea6832f5cb7a8ba50c1e1b143618b9112fa57142d8834b05b24d045ef86b1161e01940b69131070a0e241c3894d1066210c5ee838f125e10ec4cc95390aa65c0a9a0c5b12dea2e943078b9112fa1564a998381161e01940b69131097226641c48a97086e4d02b7ac7ed19f554ce5d2860f172225f44908fa30c4a0e3c587843b2a655bce16c9260add72d0ca4b8b46a34b1a4c00646998c521a642e191a531351e6616c879881c70e2c07152f98c0e4be489656d5aefe64fab67c44f17114d5653b8a6b1112) (ReplayFast.packedGroup 6 0x5b3c4b2919d22565c8a626c33d00da421c4448b8911a20b5c4e189e515ee279cb678dc111b325f45be48d1ae8a3b340d1951890872dac5cc8be91b5a2f72391cf5700da5f24c4b89c313ca2bdc4f3938715ae5ae45c08b8916fa25944af897d2ea914664f3938684a72cec5fc8bc51802094c3dd873715ae46f21fdcc4d0c75040e5e686c917b5025e28c894b129a04bc48f891d07f60d2401492ad19ce09c446c88d11ffa1c8c42e85a10c4618e431684b30f9e01240428a0311161ebc04b8103120216246458e4d0705040e19881a705d9025e0f180492f92478c2cd81032d723e3c3598b89012e259228cc94b129a04bc47d891d07f600a49568ce704e223644688ffd0e461684316949509661f3c024808514065a2c445928923b6040a1fdc91f025e009c716851507f653d424a83a889771f7c42184bb123e252c4a6812f04e20fec01485190a2a3dc411794f48977210c3ef88d9123a252c4a687231c5a04bc2d08029097609d47b84e95a53a470c3c0428b96962d041458e94a3cf188c3ec847d185615246224c318fb630c203fc2b311562d0c3e4807ea2ef1b744b487a10bf94446b058025025256d2662d4411a8233147ba4187805e061a866c9271f81420616196d89f8336e4a1895a29eb3579c5854f4b970a2dfc5ba8b2322ee2df2785cf0b0f553c660b6835325913b5635a8ed4958b4c7456293808da33c643688c1b3129389e0f68e86995341842c395d898332c4c3ec8be516ce4b7c5e5862308fa346400c879092a70e7c52290671efa21049f9406d80da433246ed5532aaa3d6215dcd010c420cdc3f182ba919f2d1c84586bf00922d5a036cb77121a01b459f44e3a3ce14b21b1c6b525d109063a4837903aa138c1208273119d08d64fa8a511df608d2036c06d2d290c2ea6e92be80db01b41b18e9f06150d8e704806d196e3be41b1891e919f07549844791a1024a4c2fb85fd006258123b7c6230fc63a5c23e91d10a7a4a4a1b1c06d0616340446784c50ede1d245be95ed06f224743118d010c020d8a3b7c06d0616247431186ff1836563c036830b123a188c37f8601098a0de468088cf19261e0c20b8f8b16fa57b41b1c8cf16ee0d8c5c0472596d22d8c7a58b5a8e1f318c59646ff80121d3ca77430b86161d3c172844b839e555c1d38d0919521e12185c8cf06160dd41b295212eba2ddc3f194930f9a00343f288cf062e0d8e5be8b7b0cca0c3218bc7cd17010c2e036930f0f9a1f943f188cf06161dbc37f90671296198cbae8b81119e2ddca49830d96fa2dcc5828b2316ea40c43c7430b80da306c48082e700160b9c1858317061a59f44a74317863e0c5c1d38d0912950c2e3bc830b12990c5e18f92ad0b0e112c3c243158d7234ea10ec6651659075e18a895280db5484392806d03ae1f8c31d8d3083af3824392406d8e4a3824392953d043a2554a9088cf1156389cc378d8f05c60d945bb88e111be236c46e87b50f9a1f94006908700da3f049cf80890f36656cc3e8af715f22bec53b8e811df62a4c82185db2f164d145d18c190f2101b6a90821d0e4a0d946c78e272a7a1f343f2800d03ae0e9c68492ad0dfe0c5403687850896485400541d792aa421c37f88cf115661bc1718b7711c2236c46e831706c6538c0eb81cf00164e7c044890112a24dec331995b15ee29dc2ed870f2535389e1718365073e0c0c1af8cc9201a0c5c3e687e3039e444431d47258e4a0dec713839f196e538c4a64e27843a2554b5c9521119e22acc3788dd1c4e0034b0d908715ee29dc95a87e3219265fa95ad521043a255446788ab30de2374b5c961b15f23bec57b8e8114ee00348438725256a357c04d904330fa5c2c46788ab16ee237cbab8b75268a430c99452b586f618044914e278e4a1f346cc4725843a2de446795211c4e2df435f88dd12aa22acc3796b90e49389ea90821d1b9e1e6c5be8955210e233c45588db12f216762ce98fc843b2de410e87cd1c1208745c487490f9a1b9c66395211b3218ec42383a7123e0d2465b915f04f61314467894f0cc648547c5846116fa389c1d9896d0d662d6458288e116e63b564c28ed49c4f238446d8b231c4e323290acee70ded389e4718a7d1436267c7138b0725da2d6a713d63f16090876a9088cf115608743cd8b8928ea448c74d95f71c5225a4257c15b0de90876b5988cf1156087474d8b88843b54846c782e306ca003446788ab11b61e6c70487b50fc61bfc25794751e32555c1d98ee7070a0e9c9cf8d090112252c3318b75256a48545ee8b2d043a389a95ac8e111be236c6408be731d211ac9d0421d91c2237c46d8559242a2f6c235885f256a087495c521591564ed453c8a7718e22a3c98e978a9c4f238446f921517322e445cb8b9310be11ac713521591c2236c159921508d6177453c8a7d18e2267c6138e6f07d14856bad8bdb17ce0fa490a9324895f421c25748cf919e2e12891c7e51ca5233e46790cca1f70e7c6a9884b119243ec81950cd96ee24245bf48cf919e5a52854c1ed133631c41118e91054a217422886ef32f5233e96090a88f9f252c866894c84631f7c3a491230f9e34d49f684bb095a4a7446787af046209bc3d181d8aaf71d3c0ec51c3a38609bc16652c190861f7c65492c0aaaf25344a78d090ef25d12a90d521074a0e9c6848cc19e1e252a1b1c06d06c6)) (q (ReplayFast.packedGroup 6 0x13de0828f5700da13dc2bd92610f4a2c4a27bcbdd17b22f6cac48b2c815b2b4427b8fed006a05742f680ad200908ae48e86250c020e3c48f8f4d012e212c7a18c51097620cc6f586630456223c2ab809c911f2474312838f123e02ac04b884b059a0e0c019802f052604f4b5892890e39155eadf866306da625c40d422b9e9a198c25d8b5717de2f145f18b1d19325514a04809d0d6608aa055c09710963d0c0368c51097620cc6f58663123e2474300838f01561ac41b6845d312e31342ab87230c460274359881b16ae2f1464c827d0456557240dc4bb2cfe01b4ae2891310361ae45f48bb918521ce42bd96f090374d045db4723967e2eb45c44557812e20cc4258c511e8612ec6f580ab189a0e3c48f836d312e1ac41a4806d0cc625541828421026e1c7c1b088871eae5bdc4cb89e5142629d44ce99af270e1acc4b683b330bd0d864b5815b12d102ae1c784bb012e02ac1b08cad0aad1c7e01a86f5111e25a22abc84b1e8620cc6288deb101a0eb65c08b7f16ee2cfc5918b7d16f62c147508ce128110d861b0830501560e3c48e891f012e212c7a184bb106637ac331880d0c760dbc1d68b6916ce2d7c5b0959116b90eb618284bb1e86198c63e8c5105b20eb2210cfff18ed0eb6b7b810500da3134b734361812e20cc25d80ab1eae0e3c48e8601123e212c7a1806d1aa604a46288deb0b0e198c406813d067a0d8408283ad06fe189444490870e1e31f46e095bf09660b64bed842107721c7a259cb6910362d92210cf5700da27f4bed96f10876155a1d6c91f0706101cbe58d5108a10d8619e8833097624744258f4318a237ac3118889210e1c8a09ec097106612ec7ab838f123a180448f834910963d0c6288deb0cc6203418190970842188c1d695bf167e0eb43d490872e12222403684b3027a2c945958aff165e0d8459444b3977a2f9c5cb8b15179a0d864be92e6827b421c7508a99154232ac6bf8a3913822a4cadd82db05ba0d842ec85db1846518c09e8645161d0eb65ab8b3b17f23004c3483ac8843108447497b52a8910860828601096623dc64c87a9117a10845ba48bd97d22f5c5d38ad517711f565ed8ba5141e2eda3d4cbe52cfe2eec5ca897d29151e9603689bd18d21d947669954896718045bf82d597022dd45078b7681570e3c48e8601012e212c7a18c51097620cc6f58663101a0b54181909711a223dc5be80ab0c460c14aa28b7f16ea2c8c3e38cb9066b2ddc0a8cd1d160902ae46888eb11ee0b5c04b8833109631446a98123123e0b54626909706060e3c25d81e1123a04b40948f431bd6198c424863b0ac6421c3798b8902a21f5423c84b311ae375cb4587a90f4a0944055815c82a318ec30083b3066a054442e88bd12ca2bdc57d8a7715260d847fc85d886c30d849e948d1812e20cc4258d530246247c16a909706060e3c1a4891d025a04a47a18c51097637ac33188491c5a18ec4688563924e221c78a8563006a056c4b548d18c76222462681e10692421c3798b7f1ee223443ea8479096612b446b8dd72d161e943d4825102ba39a4055c1af0156002a3ead2e11ffa1f543d8903711f64a1c19c80569ffb22f4b4595fd02ba523c19c87ae91a3180403683b3066a054442e88bd11a23fe623095fd291e1eba7b8cf7117de24445e44f71a1323dc45918911168e54545864f71abc62d5a468cb8911a227f20a8c15111ad38b64258f4318a212ec4198deb0cc6203418286230c022df45ba8b7f084337545918c4d1c5a1f1c2108cb89c5b01b447388f30e723b345df4cb996922d1458086b9087656ac14544218f8e01b40de8765154226745bd8f7b16ed0b561c7891f0692247404b8d530252048c4258f4318a212ec4198deb0b0e198c40684210706101c1d982d50b96188c1828cb910ba625c6268cbb1a863dc45f48bd7165e2e9c6ee8e2d17713dc66ea8d4300da3dc45db8bbb177e2ca4caa8ba10d721ce43e38e5912c93dc67b8857b16922f645878ba519a62cb27b8cecd169a59fc89e896518ae3842766cecd16a22c7c5a48e2d16853b367668b3515fe3ce639c92609d9b06f466f8b0f162e2c24716c7390f8e3fe26eacbef1e722f126a1c8e91226551265dcb3d16ce2c845b2914516ba45fc5af4cb988a200cc2428da70f621d5410642d58c0218ec16a88d709661f543d887552d750b5644483b310ba221c8438f8f312e313416a806d12ca27f457b8a6b142a66bcb9784f58e7266f2210c91d123e189489c84f5084123464768cbb228d1c3e59d8bf9178a301c6ea948688431c3c004875312021084785470f9a861c3c47d875501ba002a387c9011dce3c2a27ac8fd2dde350c85c87ab053e544a1c7c91d0c02247c1a4809710963d0c62884bb106637ac2c386631aa6212465b8365092a36641c78955060a57dc09b863b11a213d447e88ff05ca0b9c005870f19724042387cc4d1eae1c3a626d64917051c3eb7b82d700da23e44f28a1b133a279c5be8b791c365b44646842b08c210a21c7c6010cc6140cbe48f57189a188c716870f05ae5d140d88b89020a3d5c6e08ecd17ca2e544be838e9d9b3e0c79f4e2d993237042bd8b9117ae2c3c4be84989b834674a9a4c99a0d22f12387c33d1eae5f24b5c806d13ca23e44ce8a1b19322e245ba8dc10d7257143878bda9b830cf47ab97c900da2e244e18af72d72) (q (ReplayFast.packedGroup 6 0x1f1c0368b7712fa10ec49c8aa3133e175459f40dd810a247c1a48057129e0e14b1d8099012e20cc25d809d1d32255448e8d5302420e8c424880d042218dc1b78b7f312e60340d480dd16e906a62bb81a9111103764aa8f8f00da265c57a80dd2b5a1f1cb11421180ae58ec04c84bb013a08445bf832716e9084604e891d0c76026402b963b123e025c6a9894f07460e0c4198dbb001a0844acf829b0526375a042c955013a247404c80971aa6015c4a78121074658ec424883309760eccb5c8b7516fe425c042862104220c9e4448b23066a2cfa108d097013a025c6a98057129e048442488331b761b64006959f05361b5410890e10cbe1d4c279408596fe2dd44aa863b16fa2c8c1938b7b010a164c32f865b0a8213cc37487532f350c9e1938b071682398c5c643278d7225f459f8b7728f22c1204ec91d0c02247c1a48099012e354c02b894f07460e14b1d81091066203425d98290c3618b43148631064e255404e908716fe2dec5bc8b8316ea2dcc48883bd167e2c8c5be8b0504f623645188a8f15ee505c57390e92686459a193c09900ae58ec48f80971aa6253c1d1891d0c620e0c19086290c5a186cc14884b1066203425d832717b242745e58bf9202a2ea42c08927059a10842b7885d110e3d5c082945317e10c9ec148327071e2bfc5968b2f16762c9c59586b50b02249c16684210ade2174443810528a62cca1c7d8292c760e3c5ab8b49168e2d2c8458b011686249c2c087c7059a10842b7885d110e514c5a7438fb052242c0de8b8916f22df45bd8b75015a249c3b282cd153210846bf856f2726221c5c043278e6a3d5c39c8c07124e221c78a97490add02764aa9087013a2de4626891125c6257a13dc1bd015a4a5206ecb2f16562c944be8d46813b0d2457b8b3f16fe0274056cb230f8e2dd204ed7ff25290266a35809700ae253c7a0963b109212ec04c8577013a4b3c13d409d815a02642bb80971aa6015c4a783a328d60374b5c88332f92247430086b12c76625c0908385109206a43918c991e9a027440d863f17222d245eb8b0f176e25f4898409d80ae58ec04b8d53129e0e8ca3586b1123e0d2406e96b9015a02644198849024215dc0d48c9916b21c8c47497c9312e3d041c2809d071e0c9c192808903c613d44b283f710ba54e43d644f595ee282405543f7993223a44b2895f108621bc8ce857b17b50e3eb5c8a1515ee2df44af8b770cca25f45c841a9810a197c32d854109e61d4c7ad40ad8132247404b88330c4218a44448dbb0db2003436a829b2d1636bc01a4099812e354c02b894f074651ac06e96b910665f2448e891f06921ac4b1d9897070a12ec04c86210c523e3c03680ab140a270405692128133025c6a98057129e0e8ca3580dd2d7220ccbe4891f06921ac448e963b070a12ec04c86230c5a3e3c0368b59015a281405540adb12e30e44e084f516fd026604b8d5300ae253c1d1946b01ba5ae41eb88332f922474300891f06921ac4b1d9897024e04841c284bb035218ec1c78b59122602b439a8f571b4e500c01a8099140a30e419383250112078c0ae85e90f5d026611580990e722e6458b8e0b177d0e3e0368b57178a09f46d58cdd2ab902b60369897015906a604b8d5300ae253c1d1946b01ba0f5c41997c9123a1804358963b312e049c0908f41109212ecc14957104f61bcc47d858f0b22002c05b815d03523d5c1c741a9a3a65e8a06ec91d0c021ac402b963b28d6625c04b8d53129e049c7a083a3070a212441984bb00920c14afb8c4d03521c7c06e83612c8e221c7ab827b0aee0e3e14882c3967e2de45bf8b8116fa2dec5ba86b51b7d0a46b7b8b3d16d22d9c5b28b6116ba11ac4858fd51ce909ee2e3941929023d6a0d4c1a927ba25a20d4d37705363e0209ed6ab02474ddc4b640dd92aa0c1409b806d00923134afb989709761c7c1b088871eae5bdc056c8f919da02ae5ac832f16ed015e04b884b106612ec6f580ab117e015c182896b12d20d8448f83f705261bd4166946b2bed015e055809710963d0c62884bb106637ac0568057059651ac1c786b10e45015e25d80971066212c6f58c51015a3d0c406805701ba0e3c3319897123a048cb848f57210e22240d48b5717c6301c499813c83533d5c444806d2b7e265c553813d169a2d4458f8b4f167a1eec86d413d80da265c53a8601027a2f945dd998124c22a7a09ec06d137a31a409e99552d8d04f64f2899d137a31a43008e6d2de210ec09e8ea1224d04f657f8639164d048e5ea8b47176a2cac5e58bcd16c23e7c5e740dd827a015e25d80971066212c6f58c51015a421c7a18889015622fc6a9812d0246198c7158d350a0609ec1a482c3059a0a4438e87b10e6a23ec47e8753250e1184626805701ba02240d488eb16f2176453e89d9338506a65bf806d1ee24a440d442c3a10e22241b4837f1f1e625c62681a905860da40368b3d16ce2d948a28b6b1e722d7a161d89700da2c147358a7519ae265c1158e6d16ed08ae8ca8b4c835301b45a38bb517922c348a39260815b025c05588cb117e354c094812310963d0c62884bb106637ac3318849101a172c7a6891f123a0e3c1a4862504560da422e82c307ee625c65d8dd51a8613dc56680ad22f61ec43d581a9041913de6269897020a2ddc27b88bd1bb913de08284f7169a2d445a48ad51685) (ReplayFast.packedGroup 6 0x67465785e7120108ae01696c907ee167c0a88f1d00ae1fa425d822a8bd3054401685e916e6015c3f587d3064e2d645828b2317024acc5bc45e98b3e015c3f48d312d9218ea0a8c02d04e20c9c1fb80570fd21f4c3da8e9f1c62421c5c4859f219205445f38bc90e6e11ac54483f90cc657645f441518b3e01b43328f7b14ce35fccbf402d8b3e0c9c02b87e90fd612ec2f4802d22c205445a68b31172a65745898357010909f65a78b331a3a2c520a8c0570fd62c8c19385e9005a45840a88b3e805b17a42cf832707ee015c3f487d30fd61ed425d87230c7e2d5c5fc8b3b180260bcaa2827d037a1cdc01647238b3e01b45ec8bc7165a2f6c5a4843b1a3a06f45878a8530c22a645eb90871afe57ca31fc0570fa65c2419387eb0f6a12ec5bc86c916fe18fc5c046a999d21a8e5bf863f8c0a383453c8c7114a629d454d846b08761cdc3b684a5194e086c59145e989762dfc59f80570fd610ec3e984bb126e16f2193c3270af617861fb8b7a864f0c9c5bb45d5ad0a2eda2b7cbdb0af62ef22b1cba50af62e822abcb2d0af62ca2281cb0b0af62c3a27ac02700461aa4c1241d786be0b8c87d81d7159d0c9e68184f5064e186c2bb84bb00ae1f4c3f490ad1a620cce022892124ea0ccc6ff89011c0e5202193c3f7064d13de96d80cc89eb15dc1fb80570fd21fac00e87d30f6a12ec68184f50c62034c5bc93630b02021c5ec8ba5165a2d245b18bdb0ba60d3441b40d38c62015c25d8e9f1242021c3598c9d1de2034c2e185c50d46496227ac0570fd21f4c25d87eb07ee0b0c5bc8d712af10b0e47b88f30b022e945968b0f16c64cbc5ed429b80ae1f4c14d833d05b209c4485808707ee1fac3da84bb0586429424c42c380ae1f4c14d833d05b209c4485808707ee1fac3da84bb0586490c24cc427154e56da161c4bb00ae1f4c3f483f704e2242c16c829b21920cf45bb82c317662f5424c8c0085874224161429b85b209c4485808707ee015c3e984bb060a340cb7b88890536284c2139243106622046c8900112d60d8437a85410742577a213cf57189a265a1c7cb2716563834599429b860a0fdc0438d0300ae1f4c0f982d904e21fa425d829b079e00d44468c77262614ec2a0926908424324444838e884320ccaef438f989a0b0a14dc30507ee340c44480570fa65bdc3f5890b0fd212ec4b6896b027a152437a88bb118622040a7894b1eae3134204866313820d241bf8a672c4e386cb8e96e084e312ec5bf408787ee015c3e987eb0f6a12ec14d8305067a021c5a68b3116ce2e545ec8bf117f207b4ace8931077250bc5f98a1529ae20cc57b894d1b5a25940978be510ba3c3c34f826b04e2109a043c0570fa62e045b98087167e2d6402b87eb2b061f4c14d8305067a2e2416c83b918c6015c3f58b22810f1cdc02b87d305360c1419e83f70fd61ed450b8a1518e22bdc1c78b5716922cf45a0922b1b5a56e40438b4a871f12ec02b87b50fd61f4c3f4829b060a0e3c27a890b142e31c44cd8a1315361cdc5928b5b03da55ac0de834d0842088227ac4bb00ae1fac3e987e905360c141c7833d16b2285457b8737060a0fdc02b87eb0f6a13cc5968b3b077224c46d6896510de2cbc59a80878c42021c49044f39216285c638899b14262a6c39b81ed2ad606f4b6f8421892e2a121c7c33d17522d0c5938b8b16ba2eac5d9890b05b206f41a681ed07724c5c6c48a13101a281c732894c8537015c3f48b7509762dfc5bc80570fa62e045ac80570fd61f4c3f4801d07ee5bdc1c784210c620a6c23587372ad62c8a14dc29b155a279c23595f30bc22df4044869b2552354c4a544998c0a1cdc2358a891cea198ca6b8c4c884312ec5bf84bb00ae1fac3e987e916ea2ddc49b8aa9167d0fde02b87d3305200321c7c0570fd60e0c49080570fd21f4c3f584bb071e22245ba8b7f07ee025c582989716fe2e0439b932f16450fde59e8b2116be2c0c68e8b5c875b06a45b1438f80ae18043f487d30fd61ed425d8629312e4d2cafb871f06c221744408f571dba0e3c7a48bc7165a2c3c5b1863517b50e3e6268f5716fe625c1c1838f167a511c5b08b5d121649b21c7cc4d066b2de42c082c2864f2de414dc58116f508ae5bf8b7b171208ac14d8b0284573e0c115429b96b62d944be8665093108ae0368b7316fa199473e4211864e08445a5822b05362d0a193cb35165e2c9c39c829b8cca44aa108ccd3037a501c5d341a997b22e945968b49161e334c5db40dd866a2d2204ec57b16f502665a4857b1689025eb138b46810b2cfc5bb8b7f1646338c5ba40578976025c4198d5300ae58ec4a783850746026448f891d0692180404e80850c464fbc31c80dd12aa5f245bf980d2fa22de45b9806d167e5d4c5bb958516fa2c1435f897d24620194046809105f228145068cd11afe270468b899d278a47ec16d91811841037604c80572c76247c04b8d53129e0e8c48e80850c720e0c9f7809d1096203425d8b890092249c16685630759021604e891d123e026404b8d5300ae253c1d1963b1066203404280dd0c6e18941b78b89312e01b425d80492bee313438f8361110e5bdc08296e681bb12ec1c180dd026e18ecaa29313027a249cb5340dd860a2e22042c09d123a026404b8d5300ae253c1d183852c7620cc40684bb010a03743108b7d0c4a2dd45bf8b731646))))) (q (q (q (ReplayFast.packedGroup 6 0x18a488c8920805b00b468181a8805b021c01680d500ae34c430d8b7680af021c06a9161005a015c3f487d309762ddc30d858b0665068e582861516f904f64e980cc81ab021c016832707ee015c3e987eb0f6a12ec0d18b7316fe2c8c5bd8b8116ee2de439b90ad122a2c14306800f06ba06b459f97ff1216075c5c48927027a37fc06a871f070a2df429086b502da4e4c0698a7514fa2a6c50389d9279649ec27b41d7801e183423586c907f2514c7288b8310ba27c452688332a5643ac253413d924e0354235836107a62174440896d1eae1acc78994530c122c4206ad3132d4e04f2069c46b256e3832043c1d70352034c5bc83f716f6075c0d480570fd612ec3f4801d01aa034c9b180870d661b2435a8b8916fa25a434d997683af075c06a802d064e0fdc02b87e90fa61fac25d913b2dee426c0368bbb17422edc5948b5f176a1cdc235956b154e2ab44f393931772490c7189897084d075e06a802d00ae1f4c5de909b005a015c3e98bbd0fd22eac25d8bf101aa1fac00e80d326c6075c5a78c0112160b32069c0d50b16034a0ebc02d00ae1f4c5de80d507ee1fa43f5801d09764d8c081808681ab03540d6cd71035300b45bb40d581aa00b419383f700ae1fa43e984bb03522d3c5d58b69177a242cabc829b0206300468182cc835300b45bb8b5900ae1fac59180570fd22dd402b87d30fd212ecabc80d50e6e625c582932f16f1035601680570fd21f4c3f584bb169a2cc45d48bf117762d9c5899579122e03945e5402d864e0fdc02b87d30fd61ed425d859f00da00b40d480d5067a08ac0d69243312e12620d6c22b0352015c3e980d5067a00b42cf806d064e0fdc3f487eb097609c40eb913b06fe421c86481ad129a252cc4b83850cc6094c259908905362d3ca288b4283af08ac06a98970976015c3f587d30fd20c9c11581d704e21cdc0d4859f2a8a03541fb83ad12620cf4016806d132e084455386630cca29141338ba6842312ec02b87e9064e08ac0d487eb0b3e551406a83f7075a24c478e87d3067a01b44f296f1133a30a410882708457015c01687eb09760dd411541d797e209f45d540dd86820cfc8208005041d0356016836900ae06b44a6894b2482015c0168369035a252c664859f07ee1f4c3f580d522c2061c3e78c790a2a037484985eb016217b401a94050a96230c20440dd8976015c3f4832701aa45840d487eb0b3e00b41b487d3015e075caa283f7035a5ed44a58663199218041d9829110ba0a7cb3f8b2316fa1ae406e8ba4853f42242cf806d12ca2df457b8a6b0b4a2dfc108c59f08763d645d29409168506b642488c919ce348c20540d587ee167c01684f506d233240d480570fd2421c379863b04220a7c06a80d9014a0d7c8408035035a0a4442488c919ce102a0d6c02d06d2420402b87d303525c2466486010b3e01b419383f70fd21fac25d84050812339c46688c918f2252c0d6854b0cc63d5c626870f08c2122c004820f03865f6cb78965b2b5d0a7e108802d06d2167c1fb80570fa61fac14f894b0f9e0a4428a988521250a7e0168cc900ae1fa42cf863b1aa605f402b88c9005a0da42cf87e90fd60074af88f4108150a46016859f07ee25344a587cf07e63d8a108c02d1992015c3f4859f0c760fdc0d490870fa65c24300836900da0c9c3f5801d0976217445d88c320ce25344a58663052208444418c4d0e1e0a7c84983b307ea2594af88af700b224d214fc6010112036420483b330662592148c2a1053e420406c8344842300d405283c9212506a601680570fa61fac18281f3035236e49ca90cd2f5222344e541a9805a015c3f584bb04220dfc0d4822ba1f6419a0d4c057005a0fdc0f981a9006a22344b5859f262613d463b8541084231342f483050fd2432435987d32dee01b419384bb312e265c1488a7505361282108c0570fd600b41fb81f3035200d4446896b0b3e4c4c27a8c770a82108462685e90a760c143e996f7064e1fa43da863b124234a41a483f12e6e625c138894f101a198c3d288bc83530c1402b87d32dee1fac016859f00da0c9c1fb87e909760d841e794311176230c440896d219217a4833894b189a053cc4b866304e2102414896f106920dfc0d482111eb100b62cf806d064e015c3e984bb005a0c140d1822b0bc257dc16696c90f963c7438f8b7f06c210ec42e85a514ce32ac5bc85e79ade2e022f0c02d124e178401689270456068c182859f064e015c3f487d30fd61ed425d86b326ee18ec6988b81012e2454354422b834600b4182859f00da0c9c02b87e90fa61fac25d822b059a618486485e91702255c2f3463f929a381c3e745e78bce2de22f4c3f700ae1f4c25d87351eae535c41988811006143c3e745e7924e1ed45c085e710ba25a435986a28bcf1ed486186b30bc34a944b642cd860a0c9c1fb80570fa61ed425d8087312e1acc4b48d9110ba3d5c6268b791cae2e02115c1a3005a0c142cf806d064e0fdc02b87e90fa61ed425d8e310f9608ac86495f70e3e0d8442e88811eae2dfc21d85a516f2299c1668cab1ade2f6a166cb7d0d6a430c5c0422badae58ec1bd8e31060a0fdc02b87eb05c6249cb2b82cd0f9e145446a888d0e3e66344c641a380ae05463f48b74805b015c3f48b750bc2167c01680570fa61fac25d81510bd208ac1b28d3105c6529405796710346) (ReplayFast.packedGroup 6 0x162c22585930aee1f343da8197013200b449083450cc606a41b48b7d067a06b45ed8bfd177a2fec1208c0112661ae44bc8c57249d06b619e806d066656fc0d6897916322f046018b53064e2db20d6c33d06660f24c3e95bf035a256c57b8afb14d63a0454999af2cba47721e4d5bf00da571435c85d5161e2f741938b48835b56fc5ef86b920a506a62c585930aee09c4c3783c916ea06b40d48bdf17362f0460584d916a506a647f88fb0eb615644588ac91526440425c81a8879301b45f58b1117262ee46408b4b165e524c0328fef226616a21a2c29f109e342442682f3101a23ec47f8c1b0b16112c2c987cd0f6a065c016894f19ce09c4c378b850eb62df45ba855911620a461488ac285e700b4787894f024e0b36b49872c853f23ec47f8c1b0b16112c2ca829f1296253434f8f0f04ea481a14fc58b00da164c2ca857711f61f343da8197013200b44a589210cc637a41a4878503620b341b49897189a0bcc1af829f068a451458b98e316290d7e0368bc116522efc5de8e8b16bd0d1666f829f169e2c7c5a88e8b16790bce5888bb9174e2d2c597960d13ed0b3603687cd0f6a00b4138986f048a2fac5888b9317722e9c5a58b2f292601946be82678b5226744fc4245805a064c5ba81ad048a2e6c5c68b4117222e7c12ec6b92e9906b658581ad162d0916122802d17be2f046058b5328921362122c16d0eb615641228b2d1676507459a42458ab20acc9c08ac313ea29448aa421585660d644ae8af715fa27d44e1899f1afa0bcc1f441ad96322c3c58e8665126606b20cbc0991bde1e6c27140998fca07fc10a874d02b2026441c85670efe10649ec41598b2a00240038fb10c4611dc1b685f70bf605647d64099ab2e2ddc01695970fca34040ff900d03ae003410a874d0036099c1388595081a0974a4982cd11ee140c2bd80990ac62f7c5c88bd700ca15643de898510be05b41ac83450cea19e40cb89d514162a441228e930e2a02240d886b3222a1e0a0cbc85f0f7a15ec47488ef0e7e3bec6388ab71b4a496c62384691352296488481970ff10d160b689850ab24e9c4cc8a8f1522274c6d28497019d0b363f281ff2b2e3404a49900d005a075c00682150e9a006c133825d04e201b41a282cd07920d7c58c8b0f10be1994b5990cf335e1adc837435fa8120d7c5c843c988fe2d4ca138b49168619942ac87bd2a661694548842b1df63f321afc16d281201941ac8bdf174a16ac4c2885f0ab21ef421587830efe06c440688b11586274c5048e81019e3a4c24b88eb1d650d163f28d0116fa335c5468a7113b229b477d87e503fe565c6809493201a00b40eb800d042a1d3400d826704ba09c41a28bdf17222c3c5d28b49130a217c122816d0ab21ef49d3937f0e2a204c6d286790a620514a0d434599ae2a344ce81d7042a1d343f281ff0036099cacb802d001a4034680806d0cca54cc1a296b326b90d16806802d03ae08543a687e503fe006c1338cd7151a34043329533133a565c006806d2d665c14b7c82a1a74e2dd214dc3b32c2d09c65cb8b1517b62ff45de8be70ade2eac12086650541099e3f284a904530de490b4215ab2e00b40eb800d201a1f940ff8d01059a5acc1388229042a2e5c58a8bdb17fa2ef42b782410cca335c54696f5274e2eaa114c2670fca565c2b382291f62026a10ac29b04290d063a796c085370b3480687e503fe075cb5982712b2e0a6a10ac1d72d6609c416682672b2e00343f281ff2dea0ccc48f822919261d3c10a94650d190cce036833d16e22f145f18b1d1932301c5ab86652e050c9e39f96f2860b0164c3242cd8fca09f66808b7c84cf40343f28d0104fa099c5be427d83fe00b41b68fb1003608fcb3c829323aa571c0054267ab2e00b40eb800d201a1f940ff827104ce5bd413e8b6d16b62d8c5818b3d16ba3de4a0482a19ad64e9a13ec7e503fe40340eb8271038a099cc4b9597005a0034680806d2dea006c04d8c4d04fa06c4649823b0e6a0a941508099169e11fc5a994271686245c9bf8efb13790a860368b0516f631342bd866524c2245c5c041c5a66a07145a0429f97be2c64a038b5284fb09f4506899d045509f613e8b04853700b40068c4d30e25df4c3e95d315ee0a46535822a84e31f940ff84a906f228d2133d59716ed09760168c03211e2fa458b8bdd16a239bc30886652812335c54687172dea4362129cb1717ba50245a84241962a2f6c5f396ad169d084610888a500622a520ebc749201a1f940ff9597005a075c3d790b5182a322c60d91e7003609047ad825283af1f946808b7d005a565c3f281ff08fa1d242418c930362075413384851e06006c326834906da2ddcc4b809b04ba075c1388b0484fb625c138ce93167d097601695970fca34040ff847d0e92120c64981b103aa099c2428f03003619341a4836d16ee625cc37847f00922dcc4c28bdf280e2c620ebca0519a22ddcc4b885d04ba2c1c5a08b99280e57740eb425d88fa064c5068a07145e2a4c4ce802d16ee2e145ba8b59160a08ac0b6804904ba2e22133c47d2b2e1d243f2848304a7324c1148f1e84572dec5bb8b0528122cfa108cf7f2309075e5cf892f16b6244cae941ad8d72243c69d41a997262e7c35c8fa7172103563e48af5149e15646ab8a48810f1d449f288911e52056c37a95f720d615147274057805a)) (q (ReplayFast.packedGroup 6 0x90658d8bc304822ec2119c3ad16ee558c5c28ae903f32a748eb417b806205ec36f960a834b1fbc2c983490f6a162c03685970b2a23ec05981a50bfa51fc24485390e621ca40c086631bd21abc28e87851f5606c40fc8ecb170d06963f7833d0b26487c3da858b183623fc2bb88fb0d661b6c01a9897034a0fcc42e9071036209540fc8b8716ee2c1433782330ef2190c2698faa84672a0c51d8a0915ea3a4c4ad8b5683f3625c0d6982d16362d545e18bb116725bfc5b741a5b12e487c03681a5035a3c24be78c0916722dbc7458c04835b64645ff41a59702625c78490bb17050616b7183fd24425a42071cd01030a1b6c36f80350be2188460d88ff11f606943ed87e50fd607e472a80e3124208cc0d79635048e3c3c55a41a58b1615dc21381a50fbe0f220d2c62101ee06943f781ad091506960c286db0dbe17c42f785970b2a306cc62918f1f1213d20c2c621030a0a7c68084f7030a18842cb85950fd606942fe95ef0165038e07b8b890b16164c1b884bb22e2019442d96fb243e01b45b98b8701c63e8432444f79a0218840c287db053d13d6310829f870624820f9c031053d061607b81f31a0213d43e98c1b0c423e242f980b11c9e0614991853d209913d63e9862105e206140a6960a89b319bc68544c391fe23eca1f44bb9ba22c72245c59301ee162c2bb848a82cf059c3388c5913a1122e0368b8716ee2c147d0992515d229ac59f845780ca16a43098b74884f109c5838d731601109e213835b06b22c92213cb4106ba2c7a0f9c5770b161884490836d123a16540d285fd016207cc0c287df06920f265bb8b75160a184c042424196aa2ce468e8bf6830b582c888818483e7188448e87b501ee162c2c9859511f60904394872d0a9a159429b85610a7a5a040c287ef08ae253c90f8b8716e607cc148cfa116ed0906310891d01ee162c2c9859511f637a412081850e62159428a87ef035a1aba120c6630f6a1a84094921f0e624c8c2a685650a6e1fbc5b981f380da5bec5c3992515d63bec0f98803101a2a945c2915d1e62219459d41f3970e649457489f52a961e140d881f3162a2ff45d58d7d166507ce5c2875b2d69069624485390062428a07bc59503e609041e480f70c421b74a658969034a548c2a384ba834b1b74ac09777324d03de2c9858b03e609041e48427005a09c4245952311ba1bbc31f8969101a217407b80992eae2dcc0d28b8516fa0a447f7920923d112eebcb85fc81ef03dc55a44a1999e2f62245c58b03e609042c98427005a15dc1e497770c7e20342458b7704e2524c225448b805a07cc12083c9032e4d5c71485e312d1112e5bd8b7d16fe2dd43328a0e884f15dc2c9858b03e609041e4844b1f0a548c23485e31b22109c5c04469923a384c490444b8b26162ca4d8577183616540f98241079209c4bf784a12a4623743778b85167e31344b4847710ba11a454e8a6b0896122cb5a88112d66475c46344a1afde162c2c9827129360ecc60d818f0aee1284234ca8f15d211a425bd01f32451286535949b335e07142508b4116a62c045a48b4b168a2d0c5aa8f1909670e349c544a1922e28545048a6b293601b423f82d91c32318c245838b1d5a0bf42508f010072270c5778987133e26ea250c92d16fa2c3c7088bb689172c6c5f68e11178511fe5c68b931c222c1a23bc7b50f7a3aa4abb834117510f261e486ef12d911a66048b9d16362fb49d38bb08897094c5f44427a93601b4c4b8c4d170e648c5748ae314d666bc5be89170f1a094a1e4c3c912d91086496929687f32d4c58f8b0116961e3c5a143f797822e345948b0b174212dc3c743c9879207cc60d88ff11f6178c378803512d62474490907104660e0a1facc0916362d545f6974d17850fce60d963520410f262cb859512da1bc437785f131c109061208f74868b01b45bb944b068a302460292c517d90d162379862853f121405985fc848307cc6a0952304820e0c49085e303e609041c189210c4259ec4b48f1510ba2df42c982410b160e0c48f87cd075a1ed462698970dfa0a7c7cb8b75068a0d7e55a80f70c7d0d1637e806d09865e3494b429f9782401ca14424198361f6ca968c8a83e73314193829f0b16164c60d88ff0aee23ec5be83450bc61bc4377891d124200d43da834906fa412c1e681f312d6217483881b104aa09045df8b1716a22dac16c940684ab2c3c5ed8bb7174a2d245b1825516590906036893304822d3c5a98b1f167a625c7454241926609045af82d906bd0906499806d0cca0f2412099af0e7e0cce16c8332879329c44ce8ced26ba625c74943458b160c9c5be8193053e01b42c9859711f625a44b68ded079e0f34c4b803501662234aa985fd068a2db45b48b5f16c62dac5818b3d16ba1564a4687bd00ca50245b78a6d14e231a45298ced1c1e0264590835b224a481417f842b070a06c43c183c90f090d1614f896d079e0f3401a955312d222341d9885d0b160c9c5be85930aee0d145c043c9929e246ca6c4345989a625c0368917068a40347ab89c114ce08aa129c253177d0d1648b806d2eae0d7c199873f166a2c5c5ee8b5106b650247728c628667245c4cb89c1154e299c748922b15fe502459643278b2e50c47f586210dba5694a7c9436853f33242f18db883eb07d45e241ad853e213c684884d05e6203447d88ff1836) (ReplayFast.packedGroup 6 0x2da4b72838b087606f40b4961918023d5c0fac8810dba25a20f9c58b0b262f7c5cd8bc117fa30245b681a90cde05a460541e18c4a162c2cb836f2a9906a67538625031f247436e8ca322ee350406b960a82d30b641ab89131995042e16c83b912f634ba071c35715020e2c9508ae8807b44ec001c0e316fa03dc5c4858b16ee15dc60d85950b26162c07b81e1046a064c0d480e300062f7c5878ba512f200f4331949b148a253c4a58bdd19ce218442684a0807b164c5d28bdf0ab225e42c58595183615dc47d85cb1c22299c5368cd719563bec546870d0e2e1b143618169007a2cb41be821d048a59fc5ed87d52aee21947ca94e121fe22da01ec9790ab2384466b8a8d0e2e05a438686c30d8a29b45298efb14ce32ac3e4835b1a3a003c253912517b2103c2158437007a292c23a890f10ca1e4c458971f19bd00f6010899510da097a001c577183616542c9858b01ee078411a819303520f7c071818f11fe24c433286b9048207cc00197bf12f2065c5d78b19166e300c032940906b6003c5338a711472276432186451b92032c26d803d1322278408540038d721994498819300da063c129825516322bfc7478559151e2a345488a6b14763becb6985a5233e190c21684370006262452e81f51351095635c866512620194a048a6714e2335c6688a3913b22a3432186450e1a1c447478523026a2cdc1ad800f0196022412a93c513ba042a12ac913121e2db485b8da317f9094e33286b91612502466b8a8d2b3107ce0c981f319ae2a34b9089791d1e2c24593835b0109090635c86651262162c0c9806d0b2a306c2bb88fb06fa08740f98a6719a228e432184d3048a3ac435c86651262271c69c8ef512b609044328bae848b306c64585e526c1090635c86651262271c69c8a0f12b664fc4068f04846b064c036818f16a62c045a48b4516862d5c2ac89310cca1ae44bc91012a3a2a3c5468a91169a29ac51d8efb0b4a16a4321842d086e018c02e8003131229744d481f5163e08763f2834083eb1f248fe825f10d6137a0d4c1e101c603dc2c5806d1836063c2c988fb30de06a45a08b5316022d245a58b4516862d5c12085590c22199410e93a701322a3c5488235163d06a60f080e301ee61bc2c5806d0b26306c2bb829f03262dd40fa81a9048a094c5c68b0b208e2edc2ea816d0e2a2a2c6688dad16be130c1b682712a160ecca004253843a2dea0d4c5770b26162c07b80e303c20a7c5ba8253013206a20facbc517c62c740fa93ab2ae5094ec37949b04a609545e24253a936487c0c9986f04a6097435c90b117221384587425d87ea0974583974d17350976aad8f0118a62c62129d49b171a17545e184651d6e3c02122cb75032601b4aa287a9048a2e3458585d51652360c5e04245843a2c3c68e8b2c843b199435c92e483530a7c0f080e301ee61bc2c585930b2a15dc47d8197043a324c3da87cd04e2307c0d4880d048908762c580f703c2038cc37829f16ea164c2cb8595183615dc47d81b12f9a08743da97570f5e3c0c84885e50be6580c4918f89070508761298bc517c62c746058b9f043a5022129c19304a62e345838b911736199412e425384a62f7c58c89cd1781094e1298b0b29760dc459442538ab2094c0328b0f15fe5a3433286b92e0e4e02129c253160a087666b8a8d14da266c2ac84b91afa0872129c06d0b52094c3328861161e2cb41b8d3812a8235f214fc0e316f9091e7eb96a91e01078607180f70b16306c0c785930aee00b490f949b03c26144120824717262c445dc8bd717da3c0403294932d510a2e5359382848f063c016824130a2526c90f8193048e2e345858bc50baa2f0c4d18f00848f063c016824130a2526c12a8247173a2c6c858955a84ab2c745cf93c91a9e3842123c18f005a090412386b91722537c5874247805a61445ba8193031e0904a4d921f00da5ce4123847f233e1694b698f01085a2b8c576898f14722a4c4ef86450e22059407c4247805a526c5358ae9096d0906c28949b243e01b45a08b0116922d2c5a28b4316ae2d5430886b905162a3c5468a6b15ca4e2c1c6894083c32cfc2c9858b01c609048d8859511f61f7cb0881b1123e0d240f085e50b2e5f343d7845d005a526c2bb8b77048e2c14c4b8cde848f2f9c5888ba7165e2d94b0687c105b227da120c45d0b1615dc59f823396ee2c145ba8b231a3a2dfa0f0c45d01c6162c2bb891d12421f7c1a481e083e7064c0368e110b4a3d6458941e196ee2c14a498084834b625c59f8f3b2aea1112071c0f70b1601b42c985950aee18840718d0119921ed4490837d034a00b43e987df067a07cc24482330dbe00d4c4b824103c2009c278908509310906c4b8035067a162c0368593183623fc2bb88fb20e20fcc24c4233805a3404310858b0b26165c2fe94f902961cb4398856b119a48846de41f38b16164c2cb80310db6159405985fd0e621ca42a383ff03021abc28e88d4834b038c310892106fa33246808597034a37343f7823304821b6c0f9424182f6306c47f88fb006a081c0d79173048e17bc787960b07fa253a119c1e12d4640ba0d2c62101c605ec490837d1a02332407b858b0b26165c2ca8577034a1f34aa2824104aa17bc36d8035318a225411942558aee162c12095450b2e02cc2c985fd03e61e841f98233af9e5e3412082332a89))) (q (q (ReplayFast.packedGroup 6 0x1184c7d89aa823f00c4ba495e081033d3c0069289053a02043e6811f1a1264ac61289510f02240485f8e06823f3d3c00680810f9a4a2414e8049031a072400483412e9242446dd86570cba078c0d382092f9a164c08f81211f1e5ae418e8b89084e2df45b990f916b10d060168f4f001a0a7404081c900124a240c68019004a1f341a0857306e23e9c74b81a119250dc614e8f4f001a02040e4800906821f347a9802d1e9e003414e808103924a240c687cd009213144a7891f02420e0c32e904920ad0d0600687cd32364fb47a9418d805a3d3c0068049031a07262c4865f0242462a0c6c7cd00120d040e491d303fa322c3f395c90962229438e823a810300b455a829d005a3d3c00683c9010264ac0c6837107590f260128f872f89063614e8f4f001a64ac0c683ad8016166480e418d929e3d3c040800d053a0124c9597252c5e00a43aa8fa7309e0024036825d075a1ed43ec818d20c2508440686b30daa1b6424388af006a63147c796b9171236dc42e8b7f03622594c068e58831b3d3c016800d00120124c9597252c5e00a41d6845b0fb21ed43aa8fa7003261bc0c6852b07923e3cb5c964516fa2e241f9851f101a52bcaf88349061e2dcc0d781e321f10fce2ba90650062396a1d6c3ad0a36252a1e4c049005e412472d43ad805a3d3c006804932561d547d380091296145c704891d16f20f24c3780491e9e5ae47c7801904ba2ddc5be83ad17110f269f6942131f61b54bd143ad8c021bf471283ae87372f3c58b92df16d50dc61bc8c12853b252c0168f4f001a0124288829d0f9a215413c894e862b00b40248ede853b0a74644928728490a7e2419036853b150c45299c1005e4a24bcd425f97663b0c600425d989a0124be4425587023c7a120c7151da239aa10fc7c90566203c8f98e4483c30acc0f687bf069623c447281e083eb3f0c86b41e1837a31fc10f885d13e225ac61c83b318c5063e0c78b8281af2b0c77d8a151f96035a0c7c06d031e3a2c591418f8642625a0bcc985083905a614e821281af29b454885a90e2e01649b3403d97122e145bb8b75062a2dea001c0032276000c312930303ea063c01e8789000618942c580d7005a2fac5a98b9b1d522cdc0d482452dda302a06bc03d03ea245c0c780030c4a162c03685930b2a15dc12a80d716a62f7c5cd8bc118122cdc16c834b0cde05a40f68c0b0dba328c7f58969076609042648c0281af245c3c481e1000618942c5806d0aee34043ef892104ba035c59d8b1f16722c941cd8b3081af164c3c4825d243e245c2c5806d0aee035c5c68b8b16822e5416c843b0e6e06f44e08a991509035e59f85930f12097490f83490b1615dc16c825f01ae221446081791969035e2bb858b06921e2412e8593243e0b6412f859501ae12241f980a70dbe17f206bc6db01ae2dd212fc1ed122e1e240368f57132e284c98b97632955035e3c4825d0b16164c2ca80d70bfa122429c80330a8e1cc4394817f0d5e009c28e994081af07b41a487b5122e022406b95050e5a13cc3318bf902d22fda12ec59526261b74a658489006a029c2fe425597722e9c5a58b9317d62fb459782d906960e2c8cd8be504a71f7c48e41f5831e07840018625017a094c5ad8b5d167a2db48ac8b212b062d942c58b5f0b262d8c5b7866f125a0e2c0368d010f6a1f7c4909015087606f4a268ae9262a25145b881f52ce507860018c1b11fe0dbc0f08d690039094e0168beb30c22db20c7c003031e4c1400e81e116b1063e00186252606063c190858b115600f43c480030c4a01b42c9857716fa06a4490824506923134c4b8b89046a2c947458b98846b25ec11a81ed1645091648e84e30fdd08d648b88652909063e01e8b7d11561e2400186250b2a4c0c4908349031e1b744b68969048238a499185470469090636e95530fea582c11ac0d70bf9063e60d85950b1622ac23b85932df6487c0c781f3922e1e245a08b1f16ae464c1dc912e831f2e244328b7302e30b6490f891706421e24036958307723e74743838b210607b4355866f165900f60018625260600f45be8171005a2e140d480030c4a24841a48d01005a00740f0858b00da063c5af8b5b16ba2cf45908b6916e20acc3e68ddb16ce10ec0de924b16d61d64b5c9897070a34ba0c7cb230352063c5b941a99a0200b472f82bb0fdd063e59f80030c4a24841a48d010b16063c4bd8b88831f0c5c0368b8905b20ee40c783850eb2601cb9d418f85665ffc6974171800600740f08b7d007a189405e858b0b2606a459e8b4116922d3c58f8b5506a23a9cbf68b530566063c4968b450cde2d0459e8b57324a0ee44898ae315de33444cf8d870b5e25741f681130d9a21b40b841a99646000c00e81e10b16164c11a81f304822d7c5ad8b6316de2da43378357125a06a4b5c8d0a8483000c00e81e1046a07cc2c58593048209145de8b9717fe5b940b4424596e62554b7d85931f7e000c05e858b170e0ee41598913069a0b6403685cb0716038c9b8936d021616bc4ae8a31036221745048a1522f20bf41e0909500be2eea120c34d0b1601b42c9859511f609040d496fb243e2f145f18b9f181a19bc1c580e31e022fe457487cd1926282482a42418b16164c5ed8bbd172e2ffcb728c01125a342c36e83b312d908d62c585931a023a9c3da87df177a2e5c5d58bff17e2) (ReplayFast.packedGroup 6 0xb8c7aa967112021e7cafa4047814200647a7808118a2014c06c83a5045a00c4345802d001a012406d80e712024a2409091bb1ac63b6cafa80470c761e9c51086608243014c04086951e9e00b40068c5101b20e9411680490d1600c406d80e71202523cb9280a127a261bcb5c8f8f170a2ddc08f8b8902421184afe85730a7a00cc1ea4121831a2dca08fc04907360482073c04911fa0b94a1e82e31e1611e41cd82f081b700b47a780db0102014c34580a10391038606d8f4f0102314402980d9074a08b401880a10d16198c016800d0092097435986e90dca00d40708365041657d41718f552ce10386090986f2bd62bdc57d8a9d152608140c98e2f0e220ebc5cd816d1631014e05080810d2a1a2c34b8c51005a3d3c00680490f9a1d24427877f039a074c2c480191202014cba480e129d21dbc20b8de880a716240248053082e66cca7440538b12509400580530cc103868249749230a53a43d684171c86083206cc34101b2085c01880810d160284024802d30de3d3c5bf8b850d2a03845c18b77160a2df459f886106861844667918301ce2bdc92a8b7881cf00343ed859302b230ac23e86231bb21b9407340e180622dca06cc03101021a2c18a40318142020434a868b18a2198c0168f4f001a012412e8dcf1b96339c1398d0701b20da41ba989700621cd408f80e1229a0722070d8971f1e5d4c070411f80da2f046058beb16322db45a994c7122649848a6974a8063020434580a10d2a339c6288dcb04e603641b4802d1e9e00346838dcf0092097401898971f4e24047c78577170a03865c18b7f164628fc59f403181021a2c050869519ce31446e5827301b20da40168f4f001a341c6e78697009223fcb7780310dda5f2c07096150fb20722070d12902a65632018d0751f4a5014018958c81b3102c201814d2809028604086950d1631440168f4f001a012414e81a70142373c6e5913b123e2484673845f101a09b413b82730f6a102c20180e101b205dc91b811f079223fc0a4817307ba5f2cb7790492b1905ce47f83c723c60ba40b9800a8793012448085990b36002c1e481af04125f2a08fc25d00da23f408f98971f1e5b9a1d0c7cd0dcd0e6e0248f8f30de5ae41b8422d91fe16642cd985519990286040868b053a1a5c628802d1e9e003402480a1045a0e6c3e68749109e1dfc7908de9082e53a4ba499b287372ddc5c18b8930de0e821a1c86116ea333c5be40a1834e0204345829d005a3d3c006804901424e5c3ed81d3171201241a18b8283a71d240e94343970a3e3cb5c986f26ca2bdc54e910316ed0286b5c986f01423e3c312950f05e2244c1cd8b6a85e3301c1d78c0a834f0204345829d009200b41bf838106de5ae4050985917110286c378371171102060168f4f001a02040508637198e24846cd837f156902860508f4f01020a740d3822d06de00b4006804911f623fc2cc859b001608241a1833f014a0f24b3082f1326244fc67843c9890e580cc6240a1834e02047a7800d0142240417183c881430dbc47e928901420d0c3cf891e8793069c040836f123e00b47a7800d12021f344a78ab519ce0e8c63c992a845b0dbc00680490b2644ec31293970152305c1168fb7003a5d3c3ce91e2834f020414e8f4f001a069c2c9939707921f343a4868f1df25bbc64981a12f410f260248f4f0102069c89d802d001a4e5c14e8b83170a0ebe1d791d716ed0ebe6e196b930de2a6454d8cd115822dfc40783af0736244c9b243af973e2fbc59d90b317650eb65c18b7707432df45c28b7f32b22dd21cdcb6716be2db45b2995916b9069e0408f4f001a09540248f8f01020a747a7806d005a09741cd8dcf1b96370c4068d61034d0e6e0248f8f01020a74016986f2d720d041b8cb8316fa2e145b98b2316ea21849b28af127010d060248b88853b00b47a7800d00920974b3797731db23f0cc37834906de5ae4c4b80db1f1e3b7c5bb875d16fa2dcc59f8b2316f22e245c28b8303f2218457c8afd05661afc2208efb133e1c2206dc02d1e9e00343ec85931856036c217425196ee2c145be8b5925be2de20fcd3651705063612e8b7d18320e6c1d79003165504865e28c0704a2302a04bc36d26c102060908081000e3d3c006894b012e1f343a484c5339a342448f91e3284a06341c140979296253c13c80810b36346c090802d1e9e00340248ab522ca21548af91eb0a36145c0fc914d012d07e60168f4f001a0124040800702422ad4a1e915f0b36252c4a7827922ca626477992c32376346c35981c932363e3ca758b8517122ddc4bd98fd03f22bda128cbef163a2ecc5fc91cd16750486040859b005a3d3c00680491b9e372c683880d1f0e253c6b08d1b0032339c63c851b0a2e197c8f5992b2aca2404090991b1d2e07265c18b77160a2df45c28b7f164647345ba4121823e341c04b8f8f1a0e370c08f989700da0974b73411f86d239dc1814097aafe4fb437d4081805a3d3c006804900da097414e92890102373c6e58d07101a3e1c4a78d6132565a8c7d389010aee1664005811f0f6a1f6404b95451222048431d8cc9034f625cb734121920216647d388b52b3e1b548389742823f00b47a7800d25120a7402480811b9e372c7c3992b12021664005894f19ce145c7d383a11a0e3584b518303123a59d43008251035e078c08f94e9006a)) (q (ReplayFast.packedGroup 6 0x292070c767120646d2052cd0700a700bc0268d0f0c5a006c314861b0fb600c4024825d30a20294931808102a6063478f80e1023e08ec1528053173e2c745ab8bef01ce0e2c0b6916e80a7038400d823b058e5884024818d02a66144b1286010b1a053440680530292625c0b9921b18ea171c359805920a238cc57b893b14120bf459f41738ea6195c8f5917b2d161ec2029c2c92c42054c0248f8f0b1a00a40b987ad21721ebc42e968b083e105c4ae86590b8e2bdc57a86b300b2274c572805316fe65bc49d8a2a82e74a24a408e20829b2d64c2e8b3f1e4a2dca0a4c7ad217223142248fe6823f08bc27381df004e1682070c049031a6144b12801b2f1a047c11d81b12d72625c5c28b3f16fe05240708b8b17262e3c8a487c31d89047e08f82d100660a540c4871c823f5e34024818d02a63e3cc289625004e0ae4b1894812d72625c5c28b3f029207e4b038af500b22b94cd2933a81031f6c1b68080814b343c017804d03c6080c314862d0c361804018804904ba054c052811f031a05cc5a0814d16ad05ce02480310c3618a40c6825d0c0218b40a980a5023e3e3cc28962502e62e7c5cc8b0717262e3c35f8093046e541440e8a1515ee3db20b9c6290c3600c4024825d02e6284c50a8ae502ed06362a78bec82ef2bdcc2896250716039c49f8d870772071c40b970082e70b64a8293171b8d047e0a98f8f30a258945b78b712ce62dac5818b65167a2d9c5ae8b6116b6047c39c887710ea05b4616838b15d22bb457788a7141229dc549899f077a49ec90090e70e220fbc9a189b90cfa26a44c781bf04b20b6c0cd4153838a2c0c59e835916b5029601880490c52614430d825d02a62dbcb398b3d16b6047c0528c2c82a7186c0248f8f006218a4c28825d02a605640b98c0d01ce371ca81417385b255b45ce8b0717262e3c0498a7f1d0a54120accb4107722d5a0a9cf8f30a2052474382d916822d540a6cb01168e0a145a54149b0a22e7c5ab8c0d17de0e2c7b0411f96ca3f545b040e7973e2d5c82f8c2c814b3e3c5718cd126d62c745ea8b7117de182c11b40539f1e5ae48159924809b18c41c09360805f003401783811db201340178381001a1f6c024811f01ce014c0528d4907b623f47c940e78fb600cc10095c90f621d4c9cb848680a70124006802f009a039c02988a9006209749cb814881cf0e040734149b0a241f4b5c8b7d0d0a2bd46a38b78823f0134017800d009200c412e885d023e060c454888b2d1602940a480a78b26189405393d6829361447c7907d106a574a052c3810fb6012410184c3014a0dac0cc8cff1a95047e0178381001a014c073c63726c103668f38d3c809b0034017966f006200bc22e800d0fb63a0c024804c80a70124018804daf7e0eb4afc402f805e1174017800d009a164c0738053185659ac374968a80a701240068053009a164c05096b90fb600c400d811f054a03641a48d0130a22e245bf8b8732e22ba45778a6b133e2df459f936d171a19dc9d7412199a2574a08fc01b01ce0124029800d009a164c05098970fb601b4018823f04760d240d88d0130a22e1ccb88ae908de2824ce240e780920034029804d0b260284b5c98970fb600c407340d980920034029804d0b260284b5c98970fb600c406c823d01cf078c680985117122e1ccb88ae9142a2d6459f891309b9036601782c700920034029804d0b260284b5c87db006209740ef82270eaa572442e89250c4261445c48b8732e22b8c6688b5912262572050c7db06da3ec47aa801b010349f40508df8809b014c00687db009200c412e804d003602041b6820324fa37e493180a184de077a040cb3f2d723e3c5c4989700da2e1c8148081171a2ed45858c3b16bd0206c4b8b731d7a0284032808120f2581a050cb1716122c4c58691cb241e1ce440b843b0af2551a040d4b916f101360188341205200c4029802f001a01343198d34809b2e1ccb88ae9160a2ddc5358b7316fa4f0459f402f80a60034024803101b200bc02687dd171202045c3404d805e00c4bc68053167e2dfc5bb8b05170a2dd421d86130f862de40328579301a310a017c0d9014200bc2cd8053001a039c31086d31a4e5c4c02640e780625e340068049170a2e245bf8b87229a65c45748aeb153a3bec1028b750ab21f0c45894bb23225a34a6f914881b3341c00640a1801a01240188d072df500be0188b87009200bc00680a101b21f6c5c480531a0a0202070cc2d07163af476340d9af260032050c00925121f6cb4c829f29a61ebc1018210808f01b45828b7d167e641cba99260805f0034944803100a61f6c024825d0016474c0fe8c8b0f5a229414a9603005e0284bdf80d908fa02d47c4804681b300c402497bf001a1f6c8e981fd0f5a229414a885d00a657e400d8ff32cbe08fc11d954306920df40d88b77068a2e145bf83432e510286006800b03fa4a243ed80a10c4232cc693801b01660db411f40a1801a1f6c944800b03fa1eb442e91d300924ee405a862f1f125bec5c496b91f1e257457b8a1515560206bcf8b7880a7457c006404797123e3cc5c859c80633d3c0408c510142014c06c83a5006207441bc9735063e0b9cb3e40319e9e0204628805301b20e94116803101421a2c34b802d001a011c3ec80db023e038407385f90bee4a2c29f40e7874a246c0cf40db86ca) (q (ReplayFast.packedGroup 6 0x842102c83d010658842c68049107220c400397bf257e00cc8f78489040a08346068bed2e5a2ffc9ce821197a62ec46fb947b1f6908365c0858d107a58848f78049000e081e5c48b7516fa24a45bc42058b1a186cb748a3d23be628a100c6f7001505d6a7e831881071634277844d29b5001e41e871b257e1d2c0418005000e166c080865b31e21a6436986d9001a1f349f697a2816f0eac0984083907a1c6c3a5808300161664a5484ef2b3e1a6400687cd052e5e0a041c049257e20ec102808305ca073ca2f837b06ea0d941eb80b7001a01f42bf40b7839e0b943a589010f9a59d47d3858d041a4eec05b820102ea0572102c83d0e364afc41d874b181e03fc2bf800d0f9a209c4808655040e224cb2a9090810720f438d92bf0e96020c2c68593001a1f34106865d09da1fec6b68f03216a0814319819d006a374c0ba872a841b1b6436a8651040f00d4b1a9782810720f438d92bf0cbe196cc7895cb0ff61b4c01a8205001a18ac041857e840b002410386ea81074afc092883d0e3663c441d8831010647bc3149690823b1b4c2c9991b0cb6047439785370a165702100c035112636d20ffc75115e65a220fec2932cd902be1a8860f122e19bc2bd806d07160b645348247023e2ba4033805f14d6270ca628741235102a6054836f003a02bc8d3974e83f3143461241df88d6160448b873f247a31b20e9c72d0e661b842b841d180f21a4c2e141cd981224b44d0804917bd01ee03d837b0c6200749588ebf13fe052c0e68e9f01764d8c1738455257a367c18d41cd93fe0dec3188ebf0296131cb5f80ba838f0b6439b834d0f763a920e2c1ed069a1eec924414986a205220d3ca61285d067e4a786a51ef9066e31880310d22278c03c944483330b640de89c11fb1064e16c81bd22c50636b61808682ef1f3484b8173998e5c2c3e6874922d618c46cc848121960a3a0a6c631124105261c582d91d91047e6ad82fa81d300242418f8a81cf0dbc05480e711fe368c60d40e786de18948788c17090a039c0ad80e911fa0342073c89f01cd03a63128c17090a43c40ad80d119220ba41758f5c81cf5a642fa8f888193199421d87c7142100be3128367001a029c0178d0d2c7902e60d8927c80eb1fac1be93e9059618b47fb803308a100be052802f0062012412e978d10a2047c03a87b50fda037c77f8a870172236c51280c930fa0ad471e8abf19a2493c35980e881932fe44818c0c817301240188eff150e5e3412e814d01723a8c4d78663127a2ba45758ae31d023bec66880c9180e302c60085ff17650326bc6987d056a5d0471e8bfd1f5e052445040b9af1a3d5c05c987d056a24647628bfc80eb00c40178851023e5e34052804904ba01d41a4837906fa0db4b12917110b60cf416c81730afe3bfc073805908563a8cb0380c882e700c4052804900ea0db41bc91712c4a00bc428811f21ea32fc0c64075806200bc428811f2f1a02940248177150e43d4b848ea300ea58940a689230c5a02e40b982b515ee3a040c98bf512522fc20c9d87d0bcd05360248031150e5e347ab814d17ed063602480311d465c24543978d0b1a0974b8780b930fa1afc0b982b51d762bdc57a8afb0cc6285453b8ae515265ef41c8818d0c62170421591f103262fd4b078bfc832724a43e18bf0831b216c16c84bb0c160d3c049928120f65c5c0c4c467148102e6603825f181501d601880a5005e05dc87a80b92826249470486310c5a006c428858d073a0744b10818900ea171c532800b005213947f390650aea624c32e41898b1a486c7d4865682ef00bc314892281935e347ab8c0d180a2fdc60497f517fe1edc0648f470ba63a7208fc0492f7e5bec3148eff06fa0b0205cc03110a200bc02480b90c523bfc06f811f2df60df4492411f809200c4052802f0172214477f80df01ce3a8cb84842b2f1a3d5c12e8177181a30145fb8c092fea2ffc3db81892c4a45c40648f472c1e174c15a8e9d2c9a047a0c4c02f017200c44288eff01be18a466a41778062214401780b91dfe037c2bf80590c520e14bc680a50092097466a892322e20d241b69347023f0b6442d40e78d0e18a436981ff19aa47b205cc3850092029401888512f1a00bc2cf863d04ba2a1cbdf811f0172589449f8ae319a2039c30d90f50fda037c3b9804481cf5e347ab97091d4605dc0b98bf88173047c01880492f7e029454383852f1a3d5c017859f0c7a097407397091d4605dc5fa8bf917e224a405c8ba882ef240c49f8ae915d62b8c54e8e811df62adc6688173180e302c600905d184e3cbc292843e82e71afcb6a411f80620124bdf80a5150e5e347ab802f2f2230346028bf718122ffc3db811f03620534b12837901ce5c3cb9687ed1e0e30fc7de414d8062012460697912f7e167c31e825d029a05ccb96414d98122ffc3db97f5180a493c0648af715ea2be47408ab31df614940a64173806230245ff87b700923034bfa8c052f22167c31e825d0d660f64b27846114f63d1c5538e8115662b0c0a6c92b1162156421f411f806230245fb80a517fe1edc0248c0d2fea5e44bdf978d005e167c31e825d023e039cb128ca51532334465596d5190e052635984612c9d047e6048bf717fe1edc6028c0d150e5e347ab970f1d46124492a8af715ea2a747408ab30ece21e434440e786f23fea052c7db1ca6) (ReplayFast.packedGroup 6 0x2e1412c826f0e4a2dcc12f8b7684df111c89b425f84260554a4d806d16462e1c78d8ae916f62e045828b7d13ea28542bd87bf122e07b43088e71065203042d44259970a5fbca4d87e316ee524c1868316842740c45838b2506aa2d6a0e7cbbd07ee2ee2038c0711a52466465b4071a7a25fbc5bb8b7900e22df45ac8b87160a541c5b9407196f22df435a8b7a80a3014412c874b293a040495f883b106201c43f187791a5a246cba2834906ea073c0e98127024a0c720e7c83b000e1d2c48095f72a4a20e4418880d2fde084c12f896b12d2202c0ad963480e3014412c874b120215dca4e8007257e20e4418880d123e0d241ba807104de5fbc12f81cf0dfe58ac2c58385170a2e1c80f828515862ba4b20894311be238c76e8b7517022df4334855902062cb2142d6f714ee2df45ba8b7917021824142425f920215dc60d825f2dee01b4a4d93d11bc2407c49e8ae914ee2df45ba8b7917020a162358c8c84271d2c4808007107220c4406885d11321ff4109828504be306c036949b2fde5d5c9e88de1203e24f411fc23f15d50a160e781ae84df01c448f805104b21d2c080949d1a0209bc139c96d12d622649bb426f86ea24042bb83b3303604c65cb8b8f160e2c945ad8ce5171501c69ed891f06ea1d2ca4e80510032096408089010aee001c95f883b107220c4406826d02625ddc13786010c4618b490a806d16ee526c038877d2a12132a137d7ef00322034a3884d12a6210ac036949b02aa2ddc8d085a482ab526c0368a6b15d23c6c5c341319062040448f874b000e4afc41c880d04de0dd448e8dfb12d61804311806d16ee1a9ca4d9469242a05540a78071061e0c4c0984071afde1e0c21584472da2002c535807115d20e14b208b8684df25b4080426d8ae614ecbbb967684bf408c6d4405184b21d2c0808901293a001c41e92bf107620e4418880d1c6201dc1b9837b1abe5fbc696988d12463edc4f6975707f601b4a4d8051170e02ec81c901f127a055c57589711df62174ce342598e960404480949d107a0d9469687f729ce4e7c028800b084a09641e892d90da109661278035112e202a0aecb391652558c59641038f7e3cc2080d2bf1076040403e810306ea328418f8779196d040e0808007257e20e4418874b02060b8c1b2815c82075bec5c4921f101a5ae408191231bf65d5c5c0823b2c362e1457c8865047f3becce3423b8c36162c87a87772049040eb5c96fb171201f490f880d0d3a18a46fd823d0b9248ecb478b870efa58ac1c2810311be2e04b5c833d04762bdcc1a895c84775d5c7408b8516f22dd44328d76820759045718cd116f64edc5bc41019072001c90f8831101a01b408182e3067a08ecb7d96b902022e2211ec37903aa130431b8e1e847720ec6508375107a4afc4188cb70fca1de418f8125286908b659786b91659080658886b9161d07f650a89f506aa08840608328820720e40038831101a040c0aecd2d123d040e036921f06ea0d94b7d96b917120cf4080cb870522030a07fd6e51779030ec1c8d94814f21940814083a936421c444921f31fe52c45bb404f881607f42024007907a0124003804f014e020c19d40a7809e1f3465b883d009e020c3a597190f9a029c0248839000e5e144068177123a382431d93390016073c6e984ad216a217464a8b7c81071d2c2c6808320460802053c5930e9601cc277973d0906634c8b9978280e71d2c7d386f72875013e3a58205009e163441e80831fea58840038049257e1f348f78901045e209c176810100e659642e196e904761bea027c839170e1d2c40688311072012400380a7040a1f34bdf8b7d009e02fc0369785320e2ddc59f8b05127a18440328ae914d638442d385771eaa439205fcb8717122d645bb8b05320e2cfcafd861100ca2ba45358a090b4e45f43cc404f901a20e4003804910625efc10280a716fa1d2c41e87cd045e5e1495f889d006a03fc6638601017e18ecac585931f4e1ba416b973d0cc2196c649800b1c861fec33181290362013cae4815d03c60ecc0618c0d17862d545b78b1b1c920d3c4898cf8818701b449e8ae914122d640618bc5163a1e645ab40c380da24f45768a9315d22854535822d064a0cb4582834f01862d4c98d8b42845b23a4489956e817f20c441c8049000e081466397bf101a029c5be87dd0c462e1c5c49785320a4f44c5e806d127a2bb45498ae91f1e2ddc5bc80bf1609029e102800722722df41168205107220c4003883d0e961f34053822f2c2a00d414b871d2f060a8c27797a0845f13b444991752121029e5c28049014e2e245c38b7900da5efcbc286bf16ee641c5ba8d8522a108b610288391062001c406822d045e2e1a11dd2bf01fe489c32d87fb22f642d2117c0491712001c5be8b770cee203441c80492f0a001c41897bf00da36745768a9315d229ac41d883d28721d2c3ae802f170a3f0c864897712020b5c1178ba329e224449fe84130fc108be41c8aed1526012441880072f7e15649fe8b78845b0124bdf8b5316ae2d545a58b45005e3f0cafd8677168e233cab38b42844f224c9494211a1221932102c831170a4afc102800d0b1a18c40e84205800e20f4006858d2c42081430091ab041b068c5ba4205907220c4003883d2c42081410698d323d908365c08049171216348f78049040e2194bdf8bed2e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144003883d107220c4406874b0fc618e43118019026e0154825891f059e0d2471c86b3016e0e141f8896b112e565406e842b21c6132c004848e81bb651cc4b949b00da037407785a51dfa299c4bf8d7f16de55645e940ef9d5e2f0a06ed49b00da03745e18bbd16be2ed458590830289037603685a514e229ac6768ae9128e2d545b789c9163502de8259129006a51a483585411dce06ac480405592aa01e431181370c72012c41c800700e20144418880d05225fbca4d989702aa2ddc5b9825f335d012e41c800700e201e43538051257e1d2c06e80ef2a7a1f8c311830301da438c223800b05d6240402580552aaa083cb4e818b016d03be46e80dd064201e40388051000e20f441d88391062203431d836f01de412c1e582cf04c103be5c2975700da5fbc077814f17a503bebf78b852eae526c0838b7d0c76526c077823f12aa04dc300806d0d6a3ee45748aeb15de29dc77d899f071e01fc159835707163aaa077cbff178609345f040dd864220e4003807100f2526c0288831101a3324bf788dd1b1e03745c2836f2a7a03bc5ff8bc317c22fb45e9824d86c64efa077d757170a5fbc03680ef029f2f245e38b2b17462e3c7dc82b3029d03bebab8923170a5fbca4d806d020e2df407788e5122a24f459990d52edd03be00e949b01de08fe5968b49174a0acc9fd814f90a63902077c06d0d6a3ee45748a7726aa4ed402c808901dd041e5c8825917190376038807911ba363c418883919925fbc003949b00a2203400c814f05220374138826f020e2e445838b93164a39ec5c54107884e0fe49fd838b15d22bb45778a6b1526267cbb68e6d16222c3c98e8b0881bb001c03c88dd01ba03b6773976881bb1f8c0388051107a20c43a590e31bce00cc44b906b049e25c440595512ac2133a03cd2bf0e9603b403c95310b16186c174810680f303b40388051000e20e4418880d0e9609b403c8631049a23fc2c8858f00160374142891b052625a4a1580b52a2e1504b2a40dd9132225ca9180dd06065fbc0a7823f04dd037648d80dd12d90936076826d00e220f43a5890123be0bac005824d112e1fec24690ae849b06ac4b584eb2a4501e607692bf0e9601e448091df020f40941758c5c80f320c4038883901da3324bf7826d00a2001c95f880d0b2201e43bb85b30b6e248c1b7814f04de08fc1d593e1049a0f4c083424d91fe25c41a396550a8221a203cc0ed199209b400e8071257e093403c836f25d509360768cc9106201c41368051000e20e4406824c85270f4c4b5423faeae08fa148d7ef27622e6a142c83100e201440038839101a0c0c126d7ef029e0934137423f90ba407cc908285047e2d4c5a48b4f163e2c0473d8b42847f241c11f9640850b2fac5a58b2f27362e4a126cadd049909be6048bff17c22ce45f68bb11cf62c6a126d7ef04de2a34572824c84df5fbc5bd8b0516fa1ad4acc426daa7a1f8c316845300324abc400424d970e08f680f9921128508ee53b8b7516fa18249da8b7a829f2f445e48f77171d04c603f8b1e8203182c76a40ed80e2014400392bf107220c44068dfb04760074bab810112da25ac359885d112e51a44e5814f025203b4200813102d32f245e38b4702d22e8a098c01d16ea0b0c0984145846e5902098c131028a2d3c5ed8be702d3241c210414588d648a479e8abf2c1a25fc71e40ed80f218c407641318c0218243068b1100f203b2094cbff17c22dbc59c8bed17a62ec423581ed0b02182479e4101a57e08ecb7b8dfb003a01c40288007107a20e4418874b02d20404094904b079e00d444b89690d66150420081ab120215dc0988b5517fe2dbc59c8bd3163603945d841319bf608345bc812d14ee2a3c5ba813116962d24580897f0cd24402098cb81160a2c8c9a68b58825b5bdc92e98d10bb638340498b08825337ec00e816902024afc11d807100a2001c41c8831101a5fbc21393570c02378459f9921120e2de4b2082c3050a2ba2080d2bf0e9601e484d8631123a1de43bb9025098e172447f858f001604a40d780ed049a5602038c051257e20ec41891e104e601dc03893bd0d3a18a46fd838302fe074a03bd55507a63fc2038c27323c2001c95f883b10621d2cafb807102fe18dc8b5801d2222074c36e93770dc6259c0968299101603b499b84f080e30144c4b82730766478400392bf021220e4418880d26ae18840a24051800e20f495f8839106220343a5810100a223fc16b82e305ca01c411e91e11c6209cc6f183b300ee1a7434c4077abee25540848137028a24743f1911102621acc5ba80772a1a2de203bcb7504da01dc574414592aa04dc03696f7042618043199757026212f41368ae915d629ac50a8a771df62de45c08b8516ea386c2358e0d130217743598527028a25a442e8c5e84db12f45ba84e900da3c6c5ac80ff160a2c8c31a8b7880ef29dc5bc8e0d170101c6891805105ca0b9c00582e311fe20f495f8839106201c403e844d0b8a171c30086310c5a198c2c3812900ee5fbc5c2830d170101de1ba943480e3014417382e3020201c41bd8d5f003a01dc48f425997261ad435e40eb9e362b945be86c116e901de12c837b257e01dc185812726f203aa12cc37b257e01dc3128fb701e6049c18540719072001c02882e505ce002c17182d7020220ec418880d003201c451b97ef04da) (ReplayFast.packedGroup 6 0x30345aa8bff16de2ce49ce80a680ab012c41c88312f7e5d5c041833d000e487c028805511be241c5ab8b4f232652249154055809620e441897bf2eae020c01c83df067a001c90f8051101a0154057895f15ee2bd457c8a1515ca3bec0618b4b17ce2d9459782d92179030e7dc8bdf17b602fe8fc8ba4815f001c36b408380960cf441c8007106202bc04180bf018503765768a9332ad015602a8c0c817f20e40038051009602bc07580dd1a022ddc5c380bf171103760758083015e00e40258051000e20f495f883b107220c440683b3067a03740618181286a101c48d82cf006615c488887330d66198cc24806d067a487c5c38b8931fe364c78d40c3a43e5efc06140dda43e0e14910812701ba10241a4891b01de526c5c481a5170d03be0c287330a761cb206ed757054a01b45c48b8101ba2e12075c83101065d5c057806d076600e402592bf107620e44068b8502fa0dfc1308405054a0e145c48b8101bb4bf45c340c3a9362e0401e8b7c810700e4aaf87e3015e012c003883910621d2c8a086330c46020a05fcb0516f22cfc5ac8b7b0cde4d4a041d3d101062e2205dc0bf16f9020ebdf833d01062e1a057c039015e02de3f1862d08a62004aaf858b00324aba057c03900960cf441c8007243e014495f8109107620c4406975700f25efc5c48b87015e2bac5718efb19a263fc0a38959045a2e148ff913516f902be5be8b7b1f72241c59f40798d3a18a4038c18124a50156bdf921f18162d5c59d8bb31f8a0a1c5f740399072001c02580511062203402a975700725ae4b7d833d243e3e74038807922962e5c5a08b2516b6029e16c834d1c4d01e65c28071067a01e459e8b2116d201fe432939a80f35d6403c81f3169d01e64838c831e4a0e2c5718089114e3344359895d193a029a038c33d1fb500e6bab96fb067a487c5c280391f3a01c45ab8be316762dc45cf8bc5069a1362038c33d1f3a5bec90f807100f22d8c59e8b2116be560c26c4079a43e5bec038975900f2464c43282d9166603fc6654079a43e5bec038975900da365407f817103e501c6036914b1722456c6ca403980da0cf490f807f007202bc03898f70b62219403c8b8d164a2d6c5c5915b2ac607b48ae8ae9092607ea01cc039015f5d94606403980fe0cf490f8071007263da03fc159167900e643285b100da01e45c68b2516b603dc8ad95630f7e0efc16c81ed069a56ccac3915d15d21d0c3a0928314d628544c585ad0072541203cc86507723c44590407180da0cf46008b5717c62cec5b88b9f19322f1433787bf05b230441db939b076a561c02f88672235015640688311072001c028804b1bf62e14b7d8b89170e6484b5c833d243e01b45bb893f01865b9457188650241012e02a891d00aa012c41c800700e201e4a4d806d12aa014495f8109107a20c4406874b0fe21ed43f1807f2096248471c8a37059e0dfc35980b7026e4324ca3838507e225ac42e812902d2407c0968fcf128901fe3f187b5312e526cbf78b3f16ee2e1cc90823d15d228246278b7d01de01fc05d80af0b9603ac3078b7480ff5fbc2bc80f70a06155ca4d806d017a2e1406e857b178601fc5dc40dda93601b45f08bd700ff01fc06e40f7972215ec5c6407f83562bac5778efb133e053cbac807f05663cc438582aa81d72df45c287e30f6a03ac077c7e3169e2e5c86a94b510a62a92075c0bd003a01b406e8b9116822e345928b5b17163ee4496834d03da245c2ac8ae92b0e035c3c58a6b0e861d0415794c5233e30f206ec06d03562ba45758aed15de29ac5048a151df62a4c4cf814f2eb2245c03680dd26422d0c593937d056631aa06ec9170ab238f471d81030e1a1c5c43383e5163e2cb459486bb233e4252057d7ef293603dc213827112020b5caa480af18122ce45f68bb1173a1e3c58d40af84e2109cbf7949b00da073c0758b7501ba07345a98b3716da2e6c0578bde81d72d2c5888b9300ca16e206ec42700da2dd42ac80dd17222d047dc8d4f08fd03761fc94b526b62bac77d906281775fbca4d87e3020e1ed4490935706922e145be80bb17a62f1c5e68b61168e2ed459580eb174502eea4d810721925bdc00e806d01762cb45a48bb717c22f6c5b18ba503da0acc16c855901ae390205dd49b020e5bdc03686b5017603745ff8b4f16662ef4098892d01de40b206ec6b52dee526c036971501ba062c974892d205a2d0c59380ef837213ea05dd0c9293602ec0774107820e2e3a0d5d3fb1f722d220c5c01d02622d545ff8b6f16722ec416c891703da0acc307855901ae38ea098cfb915d22bac5048efb029e54dc098414f96422d742ac8f30828b5e8420d90e281df01b45ff8b4f177a2e5c9b793fa81774324a4d806d01765c545c640bb81ba5b4435e8a6714d635fc57493fb2dd501560258839000e01c403c949b00a220c4406874b0c02015405d862501ee240416b8a372fde073cbf78b8516e6097c39240bb80aa012c03c807100a2001c41e92bf107220c4406874b017503ae49680ae81bb2ffc5f08bed17a60d8c5d840bb970a5d5c300949b00da02ecbf7815516ee2de40838b872dee08f45748aeb15da294411d8efb15262dd45be8e8d0bae15649228e3b094e54ec07540bb8c76412c0be837f1c720b3ca1a840902560f3c1fd80350176001483540558c02012c03c807112aa)) (q (ReplayFast.packedGroup 6 0x24b4332859f00da15ec53a8a7715ca28ec5478f73128224f4322871104ca00ec09a96ae859b00b45c3892d11560bbc2cf806d0af619942d285a9092200ac53a8a7715ca28ec5478f73128224f4321870d202609941ca8523242100ae2cf87e91e9a38246569386800315ec49686450c86000407c802b09bd04365bb866f0af622ac0368ae915c62bb45358a7714722a4c9c185a5085610ec21e8b7505921914321803b021a0b345be80710e1a03e4291855d14c62782166cf4d27222de423089150bb10b263f482c905974f6c5be42c98d6a3d345bc42c78fd2247a087c3df0cde15ec1778941127a3cd44158b83072a045c08785a914ce28e493586b31b222e2436486b916f24c445be42c3a63e16d2160cb7b0d66189a15fc3bd1ed10aee43683bb12b90ae61e9888d00690ad68228b89170a55f44b9893c85571acc35f90f316f10aa636294a282470b7402f82fe80ef01dcaaa8122854b2dcc14e8b89005a2e1c4c18b7d054734045bc802d170e0c840248b7b123a4fbc314863716ea2ddc582829f092a03ec591863517010a7e59f989714dd0a761ef902912f60a660168b84836f242c8c487650ec606dc21942598f8a0acc70b811304b226d4a708f30852f1e742114295a57e3452149c5710a721b6c77840d38e6e034a148d61d0b510a36a5993a7165d0a1e4be9264842b1f2410a428586a20afa13dc90f197908664c29372803f007c10c427191d61e4a137c90926bd0916016824484db08341864261864243f212fc90914bd09664c2929e849f01b4b7340a981ce02a20d3c34b034d093648384568483054c237423f92fa48ba11ec9051b0908ee48391568333242c0cc41939216064a0b3c06302cd08e64898d44845b25e469d421d86aa2af2107c3530f290806486926083ff26148624145a59605120a4c90b0291047e483811e83f7182c120410b8696042a069c91501a507ce39b852483a3085c13d41cf805a51d20e6c985158906e60168e5e8107261404141ad8f7a30d20d5d77d31fd06964898e8683171cdc20a41859306541a0c0ce43204d032648480c882ff1f1c279417d8b1a536a0b8c59f1e3905be4898fc682d3241c608415d9212434a0acc97b2005053e4878602828f22440ff413780120872098c02d057504b61ac8c9a8253245c631412592224f7a090c907103d041e488831081ff164c79040f792123dea072c91701c903be2c9897681d7184497b40dd930a4e02061c7b72d9902fe2c681d0817716343b840b78a1200c205ac64f0b1102ceb508e42806f45b4018400b806e002a002c005016502be00280b4814f0d74980408386ba1e3a03fc3d31a6d01e61a9806513d501c6332823880a31a7491d81250599012e3068eec8073015441c88312fa620e45c3806d00aa00e441c80070096487c028883b106220340388b5316922d3c8c98b1f168a19bcab1890f1b2a1efc57583b31df63fbc4598b41054a0da4130407180da015401c804b000e20e4418880d0e9601c4a9e87e316ee020c03c8b3716322f7c04e806506b619bcab196bd15d218045358a09185e16b41b4842b173601fc3c1408380da15bc5ed8b3301fe2c54ab1806506b62ba4b5e8a6b141218042d6842b19921e0c5cb807f8362326a03cc7e32a7a01b400392bf021220e4406874b121e219404e807906920da403f87bf165a057457f8b250cde2ba4032838b14d6282417c917d0b5901fe432890f2a7a0064036921f00fe320c1c5939b15d22b8ca2a8f9b165a2bfc5358cd10cde01942d686cb12ba13fc1de941a80ff219448787e32a7a01b490f807906d22c1c5c880650cde558cb5e915d15d2181c2a68a6b171e530c89b40798fc6487c8058e1d1b1e421ca4d94b112b501c65bb88312eae00740368055007220e4003804b243e4afc406807100f201fc337956315d22bac5718a771df633440538b851646219404140a797562c541b7863702fe3ad40788bcd011218149e3408386424e6c45982a901062e5c58a86371991020e48786cb1b2a256c0a38d7880ff2f7c5968bdb161e219431b939b19922e4203cc80d106220e4003804b0072015490f806500f25af45bd4079aeae18043098cc9175e2eac593807f171501c6036921f293624f45748aeb14d63bec03880bd00ca55249c1808317bd01c6036921f293624f45768a9300e201e2041cbdb017e2f5a03ccb09162208048824071a936487c08490ab170a2bb45498ae319a22ba453b86010c4a5c24b0d90872086256c1468d1301ba454c25f91a302dd01560258b88807300e402a80b7101a014441c804b007201546f887e30e96557c05d4055810600e4025833d1072001c90f8051107a4afc41d8831101a5d5c02a86fd030201e403881ad014e30345aa8b6f16724e7416c834d03da318c50b8a1518e22bdc3cb896508c258a43598bd300063e62053d7cf00da2d5c5f18b3b16e232645e28bb30cde0b641a68c631426335c5728997128a1d0c1c28391286a4e2c1bf8b1c80e301e4036833d243e029c0388c0116ae2f8c59d8b71178a19bc16c834d127a482c6314071a43e029c03c833d015e01c45c040af80da2d248c98df5168901c690f80a7306a01e4036833d243e25746ca8af715ea198c50a8ae500e2057431b8c8528de2d62053c33d014d0156041804b067a20e4003921f00a220c4bdf8055014f) (ReplayFast.packedGroup 6 0x2d64c4b81e306964c5a0e9cae90fb62bb45498a6b0cd203dc5bb804d160a05b438886b51ebd06e65ba8ae915de267c5768a9314d62e1c59f838b07be1bf43ae87510eaa02945bd866901ee2ddc0268b05041a006c0b6900901021c441d996172d71063e5be8b750c122e1c4c1874916fe1d445c1881704ba063c4548b3f185a2ba45768a6b152602945bd86b50cd21c4407b816d16ee0134582418f93061d245bf89030ea22e0c40b825d164602b40a281dd167d051680c8c2c824f01245bd8b83023a03b46e68b7f0e7200b45c2880f024e5104a6583cd17022de43db8581122a4cac4b68b050d66529c5ba862f0c662c8c74d8cc9167e064c5ac412781da37345bf8b83005a2e144078fc126ee2d640a28b81024e217c6e68b7f265625a44b68b0500ae37b429e83b316ee063c5bc8621064e4eb20c7d5931c2a2dd459f86331a5105169bb8d3f024f50c401a40ed96e601245bd8b83005a2e140dc8b7f2a4204c45bc8df10b022dd40c7894b129e34244268385024e074c3148637160a03b45c094a70d6625a44b6872f0a7a38a2076cb3f160a0d645bb8b7516f21f34a5e80ed254e382c2158a0b1ba6266c0d894b316460db45ac8f8d30ba388a076c7cd0e92012416b8dc51202550c0768144831f06e45bf9521167e37c45ba804916f604c45bc8581005a2e145c186630d421a7c34d8d0916ee063c5828e6d14ce32ac6138b810e921f34955418f805a2e1408e98612e1605dc5ac818f170106e60168b8500922dec5c1811d0e7206e44b589690d664ddc36e83d116f22d642c081f50cc61a6c38c806d16ee1ed412793ed0fda2e04591885f1d163a44c4b8aad1c621462127c75d16ea440c21d8605049e2a820fac1b912d625a49bb83d10dba1acc1b0875d005a2e145c18ab5129e4ab471896a500ae4e1c9968b7714ea18cc54d9102837300b45c28b83101e1d7442e81f51f0e06e455a894f255a38c428b805724be2ddc3198621258e2dd45bc872f2b264ddc4b39073170106e60fa885d17061ce43ae802d170a198c6f5851d0d36161c13b806d16ee06e459f8e311c7e4bcc5828b592bee0de459187c504aa4fb45c088a31c52245c74894cb12da2de4556985d0d66181c4f3912c84ab1d740168b8516ea440c0d4843b0c262a845bc824f933a39820dcc69b005a2e145c1880f0eba0474177824f16b257dcc4b81b8849f1a6c5bb86630eba00b45c2824f170507d63ae802d170a2e0c4a590610cc61a6c59f8b7703ea2d64127d861066e2c145bc8e6d14da31a472291d7164618cc62a41f5a0c22cfc4a5869b005a2e145c1880f0eba047419082d92bee06e60fa81b927da3e345ba87c3049d07d60248b7b16ee15ec0368b851706203c3ae811d1702228c71489171d161edca65896d1646093c3f68718823b04ac08e825c82572e1cbc28049203d047608e924316e604ac5c4961300ee13e45c28b59167e252cb6181f50d3e1a6c5c0885d0a5a2ddc5bf880718fe2c14591822f8c6e4c0a095c11d21121a2c4a5411da4862104787883916fe20cc4788b73025601dc5c4908930c23d3c3ac84f9160a04745bb800d070a2cfc1ac8b7927da3e0c953412b845e2dcc619883916fe20cc5c2880d0eb213e41c2812b167e09ac1398b892d724224978857f16462ddc006880704aa2c12135cb73076609ac1eb422f96e621047878833170a20fc619897b171209cc3ac81f52bee259c093872d0e5e18cc2b841f58092407c5c38759070a584c27c8b3f16e623c4117880d10722dfc03b8b5906965b0c5c08ad303ea2c8a135c049203e2e1c03b8b7f0eb20e145c284f9167e4bc459196c303eb07d45828057100e2dda117c75900923304135969f2bfd06f636186b701df31045c4405f8c1e1f0c21d882505623f745608e3a80232dec5c391d716ea2dfc3e1843b0b3e198c02f8b3f001a391c88f914f164606fc3ed889d01de06f45be8675002254020ded8f12f1e346a008cb7f167e2dd43e18e47229e06fc331867522262694008405f96f6475caed8b868023167c00691d70ea22dd45bf87c3087601b459f8011101a210488f876316464c2c3ed889d01de08bc01a890123d6209c277800a80232cfc01b8b750c1e475c5bf87c30876167c03689512d0e0e14008979511e623d4985805f24a20c02008c385167e167c006875116e62dd4307855900922e244bc8b7f0f8610ecbff81bd0fb6227407789011fea0b5ca088b592d722014489913110ba0044986828684cb1f0c41281bb229d096e3a88b7f16ee01b42bb88f30af624043b18b7b287a203427784832d0e117c214414b80922dec5ac835105662c1409a8b7d29aa2bac5778efb133e3cc494c9642826b162c3118d0119e61b747cc9751096a1714398814b1a55045e5c28865121e0a7459187c505660f7c31e962d15ee2be457d8afd1d023bec549899f2b76671c45b825b2c7e2094a2c402b8b3e01b40168b8703ba00345bd802b18c200ea000c57b0b3e01b433285a9125a250408b85a5127a141c13289a914b2276c32184110002205c76b8b7f170a167c31e87df007664840f8822a8077167c036857b0cca169421585a9005a2e1c49681dd17020b345ba843b298a2dfc3ef828917061cfc01d997f1df232dc5828b7302da1c445478a8d1d022b9451d893d0c861fcc24a8e0916462d643e08e908077))) (q (q (ReplayFast.packedGroup 6 0x2e0459f84b701a232b40b8810c814f2dfc3dd8b73170e260c37e866f025615ec39b837b06ca2c145ac8611122e07b410a8a8f15d239fc164959a80cf07d45bb800d16f615ec5bf8b81005a2e143db820f16fa19940338b83101e217c0538b73130a06f412a903f06bd09565b98b8310be2dfc4078b232e76062c1b28b58837b2e145b989851242247c30086390c461fb45828b79338e05b435a91b71591029e5c18b7d005a2e145bf84d7167e07841158a6d18d23914591837d1fa5019e5c08b7f16ee00345bd857b03ea083c5be80a7167e019c51b8e3920962de48f286b3037a078458241bd970224545bb800d16f61994736918d14ce2d646bf836907962b649da80892125019e59f8b77001a2dec5c0857b041e2df4332802d170a1edc39b8b730c7e2614033880d18662c1411581090c2201941ac816d2ab629ac62186bb037a095421e941a814f2ddc0068b7b17022dfc2bd81f5041e2df4332802d170a1edc0368953207e594c5b98b23160a26140b6835d0566184412a8a9d14d627d484685a90b4a018c02e843527ee4fd4053882503ce4b5a12aca31151e0fb414d8710842b18441ae8a6b13ea09bc84685a927aa018c4d6420f8e6e0474319812723c201dc48e875916e62d643f68385122e2c8c0cc820599522cfa0fac00d16f62ddc5bf8b8116ea07d45c2820504aa2e1c1078b05042a198c332894b16fa049c03b944f100e2cfa10acb0516ee10ec2bd806d141e1694406880f14e2335c4a68b8319da2a341c2826b16fa08549d38b79146e2dca135c07720c202aa12acb770af62dfcabe866f05a9083e0fa8b8516ea00345bd8b7716fe2e0486b8b7d042a2de4312820e842b1994162420f96ee07d41028b7f16ea10ec0068b7b0af62e0489d80330fde340477c844b01522cfcabe85bc840b2dd4300860f0c0a184c5be8b79160a3eec68041f596ea2ddc5bf8b8103ea08143008613160a00b45c3891d12421fac1a4837b06de2c8c59f9921312e466a102c00d16f62ddc0168b870cde04ac5ba843b0af601b45c08a0f0b4a203440b8a67170635fc51c8d9111021acc4b5864332fe134c3908f7e83eb00345bd8b77005a2e1c3378b7f16ea10ec2bd806d170207d45828613141e169440b8a67170635fc71c8a370d6665fa0fac02d170e19bc1bf8ca322762df45bc86b5151107ce5bd8b7f06fe2e240f08b7503a6445c5bc41e186fe42820e9c6c90e6e1ee454497e50cde21940dbc299170d06b61bf81ad0fbe247a0d6c37f17022e1484d8b77001a2dec33281ad1712247c7d1913b2abe1ed45bc8b75122a1ad4a4b92e914f225fc6388b8730963a6c27141ad96f619941bf890f21121ae4116920d16e906565c4897916ea1bf45bc82070c122e1c776803716f505363588033845e2df45b9816716f60e045c289851f864c140a68fa316ea2de45bb896316fd005e5b98b89053a08bc5be816716f62e0401680c315ee29dc00b809916f24e4c7e18b74802f2e045b98b89053a059c5bd822f16fa00b40618af71d022e144329089121e2dfcaea8f9508c2078c00b82812b2e2dd40ca8b76802f08bc1c08b811dc2005c31c87ed099a379c019967882cf0e040a6800c807b00340168b8517020f7c59f803d2d662c8c27187bf1706049c39f885f16fa18fc4c2880d338e2b0c535822b00ce45845ba81ad16f100f6b598b892112243c14e8b3f16ee2dec2bd802d02ce2df433286b92ab600f4a9e8b0482cf2c8c14e8b3f16ee01b40168b8530c2138c5828b8302ce37c45ba41678e7e0d5c3df82b310ca243c2bd8613001e08540b383bb077a06dc21b842d03a6282c57c89bd0d960b74c6a41d39df631c445b84931d6506de3098065121e15ec2d58a6714da334465589c114a61b2c9e1827082d305a40da8b7d30c2015a0dacb7b17022e1459187bf0566219414e80c315f23bec45b81ff0a9a1f8ca9e862d08a637920b4c031040a1a442c696871c8635d2091c35705b20ee40f68129034a285c47692d480cf2e144c286fd05de2e040da8b7b02462e2484480c315ee019c7e18b7f164654f41ab8b59312e08d2091cb7716f615ec17783df2e1a18fc5ac880d22d62dfc7e18b230f7e245c39b81e10325030e84486b9121e63fa033cb77017a12444858b81170a1edc39b875d153a27d450480c31f862c8cac28357246a048c3b48d5d00ce0e22068c2ef17022e141ef875d170e04ac274957d07162a04071945715d22bac5778b23153a29ac5048e811df6267c068816916fa3f0c48580c307160bbc3db8b0504560d6480494ff2c9a2d64c4b8917076e3f7c0f981b7184105a63f68633124a3f0c967836d015503465c0875d170e55f44858b8502562a045748a9d1e5e10ac5768a9315d63bec53b826307be13a417787b716ea2aec5bb80d116fa18a49de90d706da2c140228b59041e2de2068c12b170e2dec37e8e3d19d619a49c9885d17064e9c5bc8b05235a162c4d7861d204a1ab402c80270a3a143c0b48803274a2d6447e86ef0de203420dccb75167e04ac5c38c2d15d22bb45498a51142a0e2c37e89030eba1f6c0dc8053170a15643e18f9b10ba57243d58d4903c611845ac989726620d2c98b804d17122c140248adb0971014e5ba8ae9142a29ac37e875d00a62dec33481d301ee08349a88b7680a71f6c1ef8b3f0092014c5c487d724ee) (ReplayFast.packedGroup 6 0x30c57b8af515f23a0451d8efb2baa44842308067002e2c8c8cb99c7056656ec67e8825101e22dc5bc85510e0a160423686430c8a137c52e802101ea2652033cb8916e60a745be860104c62e1c5c2886516fe1edc582820d0c162de4acb858b2c9e32c48cb99c7003202c440786f9170614ec81d818080832e245c08263170e01045be804797022e14432801f008e015c5b9829d170261841179196808f426c02b4041971224c45c08263170e2e144328b7f0f6e243c00f86b912f2256c57b8af91d023bec02090a51706203c71e8b750c5a33242be95b680832e2449886b91702243c5c2886512f2256c57b8e8114ee28541318b87003e2dfc5b98041160a045cacb8b791dc2319cb268b5880832dfc5c28b8104c62e1c5c486b91262243c432897912b62bdc7408af91df62bec54980410cd62dccaea84610f6e448453b801f002e2c8c8cb99c7056656ec90e8cfd104a22dc5bc907f135a4ed4236809480832dcc5c08b8910ca1edc4bc91210e221c340b6816b02ca1544582941b002e22cc59188252b7641fa00fcb8116ee00345bd857b008e2e24487908900ce2c14038808b16fa199435c801f16e64b8c0b6955b0e222cfc5478a8b14d6334401d98fe803f00345bd80471712022c5be86b916ee199400f807116b2019c8448b81121e15ec0368b7f0e6e0da40208b750f7210ec1168f3f170a06c4a3594a52ffd01065c48b7f1242188c5bc8041058e2e12020c6b90cca15ec3db8979029e2bdc53580410b49022e00f8b59008e00345bd8b8101160da40758633199103ae5c48b7716fe2dd40e9930f16f1022e038801f16b2019c0068047171242245c0890f16f62ddc0368b7f0e6e022c5ba87b903a62de431080eb2fae2472075c43b0af600b45c38d310cde649459f82f515d1022e582857b0c66022c0168b871a6219bcc928b3f15d20194145408b8c662e245b9829d160a2dfc5c2826310ca2e1c62a96371646109cbff973b167e3bbc3ac8065101a0e144a582f90cc64a32038c01f16b2019c582804717122ddc30086130c222dd45be8cc916e60a74b1b8067160a2ddc59f80650c22184c5ba8601003e2d640068047171242245c0890f16f62dfc5b98c5516461eec2388aa715822bd4add86cb00e22e14c7f886505663e4436688b7104630da038cb770c0e2de43098f4d16e9007e0338b05001a011c5c490891702243c5bb8b7b0af601b45bf8737064201c40a6801f0c02184c3038b7516f2022c59f9897138228143cc911d2ffd022e6948d191e9a2dcca0a8b22803f2e040068b7b008e2e24844806716fe01b45bb8b0500e20534190890f0af61cdc045801f005a03ac5c38b730cde043449e94c92b7a20ac4d68c4904de2bdc365844f2ba61b34677401f829a0c845828b89121e2ddc2bd806d16fe1cdc5c282630f6e21945c381bd16e6574cbd58af715ea2be457e8a9d14d63a044e1938f1df6267c7ca8fb3038216a42d28063003e4b5a045c3211702243c2bd8737167e625c05380651386270447c866f0ce22bdc5338a05170e1e64016825f0356022c32089b2829b0c845828b89121e2ddc0368b7f053a2dcc0a68b8504c61edc5c392431706203c0a881bd167e625c7cf8ad5164618bc5ba41bd96fe2e143db8b770af61cdc1ba839f1ab234a43198b7482a3184c3038b7516f218bc9888b231f3e2cfa0a6c321121e15ec5bf8737005a2e1c33780eb167e625c05389c10c0228149f4810faffe1e62075d31106ea2de49f581d316e9029e59f989700ca270453385a880e32df4038897912ea06da038c32116fa199435c861100e20f7c5c0890f0af61cdc0538fe10d964f140d589b9005a09bc5c38ae9021e41dcc4b8200814f184435c86650af62bdc57a8afb04de28ec9c78a9313be49ac07582a901f101c65be8b7325c652448284067801a011c5c4908916ee2dec2bd806d17022dfc39b81f316e60a74033862500e2029c5be86650d7236b40a6823915ee2c8c59f8a6b2f563be407b81511709029e5b9829d1702243c39b822f16465eac5c2802d170e366c11d8b3e80e3019c31290ab16b1019e0238b89170200345bb81f316e60a74844890f16f62dfc5bc86c903a62dd431c806716b20dbc62a8923134e2c8c3da8b8531fe21941598af715f22becc308e811df62a4c5be91e52b76671c45b8071285a4a8a033cb8116fe2ddc0068b7b008e2e240e98b750c721b2403681f316e60a74844857b0e6e0c8411c8b3f06f6019c5c3802d002e3d945c24067a692098a023c1f5001a2dec5c08b7f0e6e019c5c380a702e2180431c862316f22454023863316f9011e5bc8b0502562e1c5bb806d0dfa06f45c287e9060632dcc4b8046837b1ad4337897f238253520b8cd29199215f468f9856814f00345bd8b7700ce2e1c337812b03ea01b40538171037a2df210ac6010c72188c5828b7902da36820decb731306248448f86010c72188c3f48b0516f2566c0b686b5237105c63198920814f2dcc0068b7b16ee019c5c3866f025607d40368b8116fe1cdc1a480a716fa18cc48e93ef0f6a1fb45c2957d09d2566c0688b23290609541598ae915de2cfc21e843504e62a7450a899f1c620d941d98ca516b2187c089942305c24fda053c06703ea00345bd8b7700da2dfc5c0817106f2029c591417196e62e1c4c186fd001a2dec5bb866f0256)) (q (ReplayFast.packedGroup 6 0x1147398c6f0ed901064c18985036d00fe00f8921069224745918b7f170207b401f8b7d008200b4b238b8716ea240c4c18b73213634a45828b3f2ffe003c07283e116f210ac022404197022c8c0f6891716fe1eec00b801f170a1fbc4bf8985170e2dcc85281e11d362e0c5828b3f2ffe3914485821c807f0c8400f8017123a2c8c0248b7b16fe2e0401f87ef008204d45bc8581041e2e1c0b884e8808324841a4909b1b3613a459f9897041e15dc733403f8642005c00f892106922c8c5bf8b81005a591c5c38b75007e426c03d8b73167e625cc90817f15a604a440b83b304e62e0a01fc017003e591c5ba8b81164607b448b832112420d245bf87bb160a003c01f8d29167e625cbff80672c3e348201fcb75001e2e040f6832116e618d45bc858b0dba33d42fb997b011211846b395cf0b8a27c44e7805904460f9c0624017803e2e045c48017005a2e1c0208b79007e2d64023897520522df431493e91646426c5828067167e31943f48b750c1a01d2033cb79160a03949f78b74808f00fc5ac804116f2005c0168b871712007c0338b7d0c52011c3f593e9030624945b98b0506f24b7459f4047802e019c5be801f0c5200fc5ac8041005a2e1c5c08b89121e2dfc59181ed008e01d43f4806900e224945b996b915ee4dc41a48a15167e0decb32407597022dfc00f8629007e2d640208b7917121cdc5ba846b2ad62ab44f394cf16f6163492b8eff0d0e5cca023cb8116fe2c8c3dd801f00ce2df4314803f16b201045bc80170e6e011c57b807116ea11ac306956b160a2a9c557807b153627ec59f97ff038a127cbca4071802e019c5be801f0c5200fc0208b79005a04ac5c48b7f170201a4b5c9051276e0b02034c7e9124a0d242b68b5903da1eec5bc802d170e240c095890f15ae5c44632985d08c22cfcc4b827b2a09011e5c08b5903da1eec0168b87120604ac5c4890f0e6e3a043b685cf0ba211ac2e6804716ea270c9a48375312d019e00f801700ce591c5ba406780822de45c486bf007e2d6400b802d02562e044878b7f0e6e1ee423586091e46019c53b8e810bbe4804b19406797122e0400b802d170e2dfc3dc804116f21cdc48c887b10ba04ac35f8f230c1211ac37e803f16b2240c00f8a8f15ee3dcc87390511fc201d46108b23189255ac6bd91c4807f01045bc8b7f002e00b45c3890302562e045c4890f003e167c39b806724e2117484d964706d22df45918105160a061c1068b7512ea1afc007846b12323c8c728887b1532273c5268e37238a38d401f8af71ee648946a389ad136a0ecc09c89c5026602448df9093018e0d6cae180af001601a201fca771d0217642ef876d007e4b6a033c04116f2005c016812b170e2e045c4890f003e2dfc39b8b732052019c30086290c6218b45be8b0516ea006c35f87b908d62464791887b00e229dc74085d90bbe48043b6803f011202440f190ed195e2c8c59f87eb06da2062038c90315d256f435f8af7244a0afc4da406780822de400b8b89003e2e04016902916e604ac5c3890f16fe34c4856946b123a2cfcbff8b05084e2c8c3da87e9028a30745ba882b102e49e45c18ae915ee472c7808d65057e0eec6108c490ce619f45bd928f16f9010600b802d02562e1c5c08b89121e007c5bf861b00822dec033807119922dcc7a68d31215a51ac5ba8105167e5ffc5828427164649e40a28c1d15d22bdc8e5882b1e021b2c1de83bb2c7101c6664902880cf007c30d8b7f002e00b45c3890317022e24487873716b2019c8148f4d08ba44ec6948105008a2c8c5828b3f2ffe10ac0f6821d2f29019e5bf8017005a2e1c4818b89003e2e040388b230f76019a038c61b005a4564b04845d02a633da033cb59003e186c2c58b811712243c5bf81ed00ce1accb278c9d08c202243b68921154e2abc1a481c714362cfc1958d292d71019e5c08b5903da007c30d858b002e00b40958b89121e2dfc03380890bf611843b68aa718e2071c57c8b3f1a524142033c0171702007c5c4802d02562d640f690f50fd22dd410b861b121e011c89d8d2912422c14c4b97ff0692003c690404797022d640f68b89121e2dccb5c905106a260f2020c01f0c362dfc00b802d170e240c5c48b8100822d640238b230f7607b487a87e9056e1acc37286e90da600d45be89751e0e2e0c7a8972b210a5882023cb590c3600b45c38b8902ce582422e87eb02a60a9467b4041803e186c00b80410fd6592a020c01f0c362dfc00b802d170e240c5c08b89121e1cdc59187bb00822e0cc8b8817008e26bc21587631e8e2a6466884610c2e5c6c5be86b312ea3eba023c8171206243c39b86630d0e2df44ba951b04fe2ba43598e811a66593a020c01f0c36005c020875709de5cac8d2962120da421444298d301623272020c01f0b16539459f91df17022dfc59187bb0c36005c016812b170e2e240c08e432f4e622c64e939f16fa1b9437498d306d225d4244888516e605142b4880d0c961fa44d78f450956626c46982bd0051005e5c08263170e005c5bd8f4f003d00867748d8d0c161afc6ef40179702098c5c38b89170a21945bf87b7121e007c31e80410c02011c5be86b9002e25e4b168cc9214a2bdc57c8b831d023bec40795b71c7a15f45ba401797122e041318b870082011c5be86b9126218f45c2886516fe1edc00f8b73053a) (q (ReplayFast.packedGroup 6 0x1545c480a316e6426c582834d0f7e07b448b8b75032a08342ac861b008a10ac93a9125011264ec52640059702019c5918b5900ea2e1459f80551712028c5b9909b160a21941a698970f7e07b448b8017023a18a46fd8b7501ca003c5bc90f5008a05ec169844d24ea34ac0028b7b011248fc00595051a422e1c5098a17142a06cc483897321de266c6388af71316069411187970356491c94240a390ca1efc4bd812280ab019c5918b59167e0d34c4b8b8100ea2e143df81ed122e005c6fd8b750162426c02a8b7908d6028c5c1873f10be39e46d983b3024e073a051cb8516e60acc6fd8b7500922dec59f8def170e13a4c908adf076609cc4b58b7d10ba19a40e64055816218c484d80171bf62dd44aa807516b2019c2c580c100aa554c32984890bee17ec7bf86f101462264c5040c196e62e045918b850f7e005c5c1873f10be05e46d9813116f902c600b8dfb16ea019c5918b59167e0d3403a8b85170207b448b8b0501ca2de430d804526ae49d451b8089170631cca82407596b2019c591801717021f7cb23891d21ea01d45ba863116f22cfc0728b0480eb005c3ef8b8100ce2c8c5ac90f51bf62de45ba807b160a18d4037ccb716e501a65c48b5916e65ae40d34067802e1f947af806700d20de459f8381160a0df45b98b8116b2005c3f2806f170a01d4045d4a116f901d6020802102da2e240248b7b0b021ad40fd85591bf62dd2037cb0516e600b41528b8725ba2e24a5080492c8e2df41068b7b16ea05b400f40699f46005a033d6b3002d011e1ac8c832d2e53b41dd8c4a807f2dcc3888a8d15162b94668931532b6502c59f401f8cd2022a00bcb8116fe007c00b803f008e51ac5c2964d16ea1ee41b693bd16fa01245bd87370ee62484582861b16f2160435a939328a6529c53a8a7d10ba2e0c572899f29aa25ac5c383b30796067c0348b73070a2cfc0209008808f00fc00b804916f6007c5ac804716e6019c01684952c8e1fac095877308d20a8c87a86010669019e0238b73007e005c024801f16fe019cacb861b01a229544904067803e005c01f92cf16ea011c5b98b5900662c141a98b81122e01245bd8b7930ba1604235860d0bba29e453e8c7114363b8442e896912d657dc0ad83b30dea4bb49de8379312d011e5ac803f002e01245bd801f16fe426c22e837d259e2c145c28921277a186c5be8b790d6a55a4ae88a75214a2b94a6a8b86807f005c00f8b7f17022c8c3dd804716fa18a403a8b0500ae2e1c481803f16e649c46948b59167e5ffcc2b891703da019c10e8a372ec22e0a01fc075160a005c0238b7d1646007c5c0806f16f200fcb2380b116ea4ddc31a896d12d20ae45ac403f803e005c0238b7d00ea015c314804916fe034401f8d31167d02c6b23892716ea18d45ac409596f224540f6985d065101be36e806f19e900fe5c08b2316b207b448b83df16fe007c00b804716fa01d402b8b8712064ef41a48629123a047401f8b850fde55f412a84910c3e062c1398867076659945098a1715ca3bec91c810280eb007c00b804716fa4ef41a48629023a00fc5c08b7f16461eec39b909b1c6242b45b98b3f312e5ffc5ac891700ea2e1c0168e6721ae15dc1074075b24205240cc96190cc615dc9374047807e2c8c00b804916f6007c5bf804716e601d40168b87025619a404a8631215a366c5ac8149167d025600b804916f601d40168b870cd2007cb238b75008e2dcc37e803f16462e04582820d06ba05b4007808b16f2162c30d80950d661c4454789d3019a033c044805924ea171204acd91193a61fc044813d15d1022e35a8ed3272501d6591801700922dec00f8b81170a01d45ba87ef123a43d43188b791cf62c1203acb85008e2dcc01f8b8116fe2c8c3dd80170092007c3168075160a24848568d9b069209545ac8b3f2ffe4bfc48580d113e6067c503905880eb2c8c0238b7306ba02f400f862d170a0acc37e803f17022dfc3dd801700922dec490825500ea34c446e8b3f2ffe2de406889150b021ad4305819f070a325c51889f5141229dc11282f90182176a03acb850c5a248412a8b2316e60d7405e8b7f0f7601245bd8b590706245c0f68069170e5354abe8a5b15d22bac0dd8a772bae55a40a58b7880d3067ca0695d8808f2e045bf8b230f76005c00f909b160a011c5c2806916ea18b40b88d29170e2cfcbff90a512162e0c6648e4516b2245c0f6821c80d32e0400f8017008e2e1484d8b05164601245bd84911cf61fbc7af4047a1362c1437e8b7f16461eec0169647170e2dd41068903008e2de430d8a37199234a45c18b59167e5ffc40b891703da0874750404780922dec3dd87370b021ad4023403f97022dfc59187bb002e01245bd801f0e6e00fc30086290c62186c3168b7d160a2de45ba80410b021ad45b9804781a6514c0f6885d272a2d6201fcb23002e00fc5ac8cc91a622dccbff804116fa011c2748077024d011e5be8d31167e007c8568b05002e33245b9892106922e045bf87bb00922dec455802d2c8e2e1c5ba9921001e011c0f581e700d201c45bc858b0dba011452185f70aca359a034c90b0f761cdc54d8e37279601a2038c60d08d6160448a8a4f14ea177436380910abd01a654d8a07238a4f3ca7f8c3c808f2c145ba800f16fe2cfc4858b810f76007cb6f83e113e627c42158a071956) (ReplayFast.packedGroup 6 0x648400a8029023d007e0138b7316b200ec59f834b312e011c5be804116ea00145bb860f001a2dec3328b81122e15ec036801711561ef42ac801f00962e245bc803f04561694019862508562c8c00e80c103da0acc01c874b01ae22dc3c2885d15c100fe5c0800516ee00345bd8b75008e2df400f8b890f7a22ac0138b73008219945368cd71df62a349d38e8f160a1acc019896910ba07fa01dc02716e6011c5be804116ea00145bb800d16f62e0401d8b85007e012c74f8b788003183c3328e8f151e2a345358ae514760002025c66506c500fe01d8b85004e2dcc0238b7d008200145bb800d16f6199400b8b81003612a4136403b80962e240138b73008e2df40208b75000a2ddc307800d16f619945c08b59122e15ec0368017005a1f7c24a8b87025636645918213160a00fc3e0800f00a200ec3598d9117061cfc8548aeb137a4e1416f84b280a31f7c48e802d001a29b40aa90a9101a1cd474a404b804e2dcc0238b7d00822dd40028b770c1e2d640068b7b17021ae400f8dad170a2bdc535803a808f011c718804b16f22e045ac8027008e08bc59181ed0c6e245c5b98b75000a00345bd806d002e2cfcc4b81df170601445c2802d0fbe0a8c0348b8680a32cfc0138b7316460d445c081ed023a245c00288ab056608d45c48273048a0ecc5c384e932422b7a025cb59004e2dcc023822f16460d4431b811d0dfa00145bb800d16f615ec03680171702094c5c2804b0006625c11a8e8b17122e0c6f18d7480973a7c023c11d17022d6448b802716e62dd40028b77001a2dec2bd806d002e2c1400d8353007e18841298b850f7a011c2548b23001e07b473889f313e2335c5728cab2b4e2e0c0cb8b8709d219bc9c2838d27161d0c16f8996808f4d5c00b403f804e2dcc5ac8b0506a62dd40028b770c26006c5c08917001a2dec2bd801716f2617423586350bba2c8c53a8a7d0952281c4ec8a1b167e0cbc79b806507c64fc2013cb75000a2ddc0068b7b0af601b400b8b81004e2e1401687df23622e1c5ac866f122e00fc6808e8316f26174582801b0c0a11ac2ee8a7514f2335c63896e11cda10ac59f828909522e0c591873f2ad500fe5c08017004e2e148d88b59122e00140068b7b16ee00b45c3866f02561f7c5ba857b00da2df430781ad160a547c48f8b3f312e029c1a4940700531cfc0d889491705009e0028017004e00fc5be81ad0c763324014403f807e4cac014cb5917022dd40138b7908d60f7c0028b77001a2dec2bd8017160a006c7b3802914ea1f9409b837d0952281c1ce8b3f008b06c43cc403f97022dd40138b7908d600145bb8605001a2dec01f8107292e2e243598db8807f2e040138b79122a2dd43de88ab000a00345bd801714f229dc6388af7309648cc03b8b87171225cc0a7402996ea2c14591800f16f211ac5bb8605122a1ef40f6835530ba573c7b38db1139e29e48df8a29238d009e5c08b750f7a00145bb800d16f615ec0368017004e2df408e93110c42403489d8b3f000633245918b0506b601945ac9897001e184c48b81ed13ee4d3c74581b101122e0cb6e85fb0bf200e49398784804f2e043de88ab000a2ddc0068b7b0af601b400b81ad003e2e2451b825d17061cfca46885f170e009c8068e9b06d22cfc1998b58804f2e040028b77291a2e1c0068b7b003e2e2400b81ad160a183c33288ab0af601b47d18b23001e3a6c59f822b06b601945338a71052232ac4ec815f2b4e032c5ac808907964e249e697a8803f199448790890d7208b2002c0171702019c5918005003e49c41b491b116fa35345c281ad160a009c30d8cc8804f01545ba401f9702019c5918017000a007c3148253170a1efc8568d31004e2e2402b80771706217c6d94027803e005c0028629123a0b4c5bd8dfb16ea42b458289211a622e040338b2304a62e143df8b7310ca25ec0b48db30e96012c5bc804508aa11343bd927500a200a403a83390496390c0d7401f96e6001400b801f004e1f7c7044027804e011c5c3800506ca2e045c2803f00923fec103403f970a2df40138047170e019c00e8b75000a2c8c00b8b8116f606d43348b89007e2de42188b05041a020a023c005002e0b0c70487750491007e5b98027000a005c00f80470b16186c8569769008a113403a4047970a009c5ba8b7d000a019c591801717022de401f8b89040e05a45c3403f80922dec73d90ad1609007e59f8b73004e2dd45be8041000a019c5918017170200b45c3812b3242011c30086310c362c145bc816d003e00fc077404784a6005a01fcb7302da2e0448783570f8211ac00f86bf16f639442c6803f15c62a2c516867d0cf64d641f583bd008d01d6bd39274804f37ec00b400b88a656542b98d550f0e009cabd400580ce005c5c08075170a001400580a3016218b46a684530fc6516c26884cd0a7256542b992d11aa902c65b98b7d00822c8c5ac83510f7e07b45ba807b04da08345828663001e18d40b68e7116f227e4a888f44814701d45c280671646002c5b98b5906a200145c087bf03da005c3148dfb16ea01ec582800f0c6a39c45bc89f10b1632acb4795a717061d2c700400b800a0dd49de8017000a0dd46a68b7521362c1403a8b8500ce2c8c5c08b7d0016186c02acb79032a39ec620400b9a52001600b8dfb000a2df45c0806716462d6403a8b85167e))))) (q (q (q (ReplayFast.packedGroup 6 0x21744f486468007000c3318033002a35845c3401596ea2df4019800500060dd4a5e8b7f0876457c5918d8b160a003c07d979d0b3e4c44ba98b79196e34a43008b85023a01b4337957d16f601245c4891112e63bac01d801501b62d64049835525ea009c01f875105ae240201fce9d23124cf499f401596fe2c8c582859f0176507c2c48b590362072c049835501c200541c28059206500ee4b98b7f16ea167c0368b8323ae1ce46348d5915d60e147e44033800a2df40198621007600f66638b7e807700140018b7d006618845ba859f00da198c21d827d00762e1c3378b7b0b261b4cb8985f709060a5ca1e8fa680770014310945d16462dcc07d8b85035257645c4924b170500ce002800322be2dd45bc86050b3e2dcc0028b7d000603ec5c28b232f3a0acc01987cd0e9252dc37f8b05001e0d7401d803d2966088c0d881e319262b1c3c1403d800a2c8c3e694b7160a003c4fc8cc3094a11847048f8a807700140018b7d01f62e145b9860516461f34a5b8b05007227541ae800f0b46032c0498e0916b100e61ae800f0e92266c6cb90d1296500ce5b98b7f087600145be800301f62e1459182b316f218142cf975300da38c4582800f06ba00cc044809316b20d941718caf03c608241118f6b249a27ca019c00300722de42cf97530c0a10ec0028b7d1c622c14007835d004e03ec5c2806d002a016408c803314f200eca5989f31536099497d876880772de40d893f7081a49fca1e93991f1900e6331867f0cda2e1c5bd95d9006100ce007899b14a652cc71a91250aaa4fda00ac59f00da0052013c59f00da023402e80158b5654fc065400396fa04742cf806d000a2cfc00a87d30f9a1f6c3ec8b8516fe5ffc59180032ea608cc9958b7301c60acc5c3986116b2625c7c68a3f170606343ac8b89070a042a001c005002a1f645ba87cd16fe10ec3e98b850fb62cfc5be859f00da198c3108003002e009c5c3866f16f61b4cb898729222215c42858fd0804f18842cf8df322762dec2bd8232802f18845918b3f023a2dcc0718b8703522e249258b830eb2381c4a5827905e630ca00acb7d005200545ba8b3f123a18dc5828065002e2dcc0138b870cde2dec0248b89122200ae1818b3f160a01945ba86050af2172c2cf8b59312e024c59f834f16ea00146838b23010a003c3a494f3269d009e2e58005006e247c9218d0706062dec1a4812716462d647c68b89001e024c36492f8802f247431b8b05002a2dd430285790b962cfc08e859f07be0d6400b8b87123e007c1b68b59312e3e340498e23070a1d6472580ed16f64bbc5c4401f805a2e1459f835907be172c5ba800516460214bce84e3001e0acc3a480b7170603b41478b7b1712078c14e812518f6088a00bcb05167e0d641ef801b16ea18142bc859f000a19bc340867f16f601245c48911053a5e7c07f801715d22bdc8e58c83057e007cb3189b113521b3c68b8eeb1572256c5339343245a10ec417401f80922e24641880d053a095cade812116fe2e0c3a496831fe9005e59f80051412003405c812c802b4fb4002400d967e29ac504922d025a10ac0d88dd32ffd001600b800516ee00345bd80150fc6007c33282ca803f005c00a87e3000a00345bd802700562df400f8a8f14d629dc11580330c462de435a8e09270d00ce00b91410029007e002800d16f6007c0158b7d16e6010400b80150fc6085448e402b802e37c400a40299a022de200fc017002a37c41ef8027160a007c4558017002a1f8c002800d17022df4014834906d20dd41be8b59312e08ac5918019122e299c3df81ed195630e419480950252023c3118791145211843cb4029802e00543f1891e804f00548b58016803f00545c28cad000a00345bd8b77005a2e1c3378017002a0b242bd8b05003e2df4308802723622dcc020955b00562cfa013c017002a1f8c67d8b59000a2ddc582801f16fa18440068b7b005a2e1c3378017002a0b243f18b7925a606140378b3e803f4fbc00ac005001a2dec5bb801717022dd40138b73002a007c14e80412d662e245be8b2300ee61843e08b8301da2c145c384e9001e19bc4c087df1a0238245bc8b3f122a39b45338cd7195621cc038401f802a009c5b98005001a2dec5bb8017003e19bc3328b8716fa548401e401f803e2e1400a802716e62dd4002800d16f62ddc00b8b8100522df40258b79007200cc31280a880732ddc3078b7b0af601b458293a701062a3c5918a6b04560c142d44029800a00345bd8b77002e00a401c803b070a4e14a908b868077005401482e306ca007c5c2802716e62dd40028b77001a2dec2bd806d002e38fc18c954f03620164591803b1c622c1201dc61304ce52ca01cc01506ca007c5c2802716e62dd4002801715d227d47189123160a529459181b1296500a608e8015004e2dcc0028b77001a2dec2bd8017167e00f45c38f0115d229ac12698611609007e00a802716e600140068b7b16ee005c01687df170e04ac337801f16fa3404a608e0916f22c1459f8e6d1a9e3c0200fc0170fbe00547048b75000a2ddc30786fd001a2dec0168b870cde04ac00b87df002a009c5b98b81167e648c1238ae900ca29dc582939306de3edc5bc4015804e2dcc0028b77001a2dec2bd806d002e2e045ac8917008e2df4332804100762cfcc4b834b003e2e140168b870256) (ReplayFast.packedGroup 6 0x18240288631160a01745b98d611a0e42941d18b3f16465e745c18d0906b656140078b7f1c8a242c54c8aa31afe27ec6768e6b04420bec5ac81e30796070a02ec6090ab20014020816d0e2a07ec5488b591df60174bc98b2280bb1f247984051800a000c5bb8b7d00922dec3348b87004e2dd4331894b129e4e345bc86b51156331c48e8b7f0fb62c8c0288b73010e360caf48ab480a3001448e87db1646331c5bf804916f62de42c08d291992429459f98971f1a097451f8b82803b000c5bb8005004e00745b9800316ee01445c3909b160a2df401b8b7b0d72198c5228b8300ce2c8c4bc88ab16ea5e741068559001e017489284a70856103c4d78b7929324954407881515f62a4c221405d90c22dec35c8979149a294c5288cd115222b0cb1689610e2a480c431891302c60f0a028c067003a2dcc5be800316ee198c002866916f6163402e80510c620dfc2e180710b81017649b8b231156000c5bb8663000a18b478b91ef0b8617041a4836906ea2dfcabe805908562cfcc4b97ff2c4a1f14886911e80a32c140018b7716fa19a45bd858d12aa41140338b23003a2dcc4558663000a2dd4bce820d001e01a45ac891306aa01d45bc985d00de01745c1885d0ea2240416b805126760164c4c934f09de13b40f184870f6501460018b77000a2df43348b7b0b1a1d44480885d041a24dc45586632036405ca1e87cd00a101d61aa8913001e15644bc86631e8a26bc02c842b224a293452b8a5319a227644fd8a91019e032c380947d12b6257c435832314820abc111406996ea000c5bb8b7d0cd22dec2c68663000a0da4034861b1e8a26bc038d50f2e6501a60018b7716fa19a45bd858d0cc600145bc806f17061d447fa91df295213bc835806880df2044a4c4069a3d61bd2033c01d16e6341c002405d8ab2244435f897914fe2bdc57a8af915f6285453b8ae51df62a4c90085df0bb6119c47088f70b0a01744d68a41131e0efc0f7832c80bb20a4ad08fc880ab2d64c2e8b7912222df435f8b0512f22cfcc4b834f00a229fc57b8af515f6285453b8ae515264a042ef9223031101464aa800510ba21845c187510f561eb4025c46103c626aa00ec00316ee001400e804796ea009e3ec8cbe803b0f7c5be89791156000c5bb8663000a12442ac8011003a0154026863116465e740ff8f3110ba21844068b830ea2014401383bd009618240238b79146226bc0738e9f142a2d6459f98972eb2244c130942f2112078c06f87ac804f001424888ab2f3a07fc4308b830ea225e42ac8b231e622034436885d004e30845bf8c490f9a543c781878104ae0dec0ce81d880a312445be88ab000a000c5bb8055009a25e459182b315162a5c668899f215a014202ac01d00062ddc0088b7d0ab212441ef897911560014582801b041a05b402a87db21ea2de435f80210e2a2d64545836d19a23c3492a889d170501562ac849112f222ac591979d03fe3cc4007886d00aa2a5c52b804b094e009c2998fe880ab0d7400782b302da27644fd899f019e52cc57394ed05ee24ec1cc401d80062ddc0088b7d0ab212444bc88ab0cc600145618abf15922b2c54e89f51412294453b8cd11526267c023804b28360074582816d0e2a1acc35c86bf16f62de430d89af23da593c215945d08c25e74251401d89222df40018b77000a01343188b23003a5e74028836f01ce0aaca878b790e2a2dfc488815f1d7e03cc0788b3f2ffe01640448357044a51cc24b85de80a300140018b77009a2c8c31883df12aa2df43318b592d7201ec48983511b5a2cfc1b883e916f64db41c280bf288a2e1a023c49107be2df44bc895500062ddc002820d0e0e18240268b791646039c74f82b316b25ae4bac83ec802312444558b7d000a1b0c4358011005e5e740ff8b7f157e2b246688a9329ee2d640238601041a0dbca87404790d61b0c66894f716b225e40029369235e2de40b680e7160900be591886b0d8612444bc80050f8607fc6c18abf160a3344a7b8b5901ce2de4304936880232df43618559092225e400287db009a43d4582820d16f205b49b494d08007198c002859f00061bf433286750cf219dcc838b7b005a01240188037170a2e24c378b7300262dd4307855927522dfc0088a9915422a6c54e8a9315821f0c0238b790096009c8d7886b02da07fc0178b0480971b1496640278f861564a0d8219117221b401340478f8635fc2ac860f0d7e24449b491fb047e1c5482d886d02ca009e4da94e0802700dc5b9800500621d4437e802d009261bc5c48b850b3e01b4248802716fe00ec5bc97530d7e00fc05e97731f863b6459f97ff16460d241b782b30f8a2d640858a47070a0e1c4768951189220344d2876500263ae4551403f80922e2400280310ea200ec5bc89110d7e1bf48f287d9006e2dcc0168b850b3e2c141288033164614ac59f9231011200fc2c48e4d1f1211841d991fb14e658fa01fc7511fea11e4a5484ef206e4764a34403b8fb2164c06c40338166510a013c0050fb200dc5b980310ea200b4024986f17122e142cf91cf0762518499c838504ea009c0eb8fc304a2390ca214027967e06c400287d916e61d440248b890b3e01b459181d905660d5c0d0810b1f4e2d645bc953d160a325ca668a30800700145be93ed000500565ac891316e6167c0368005057e0aecae993271842)) (q (ReplayFast.packedGroup 6 0x242c02c8b892d72244c0ac810b17060e140cf4059800a013eb6180ec807b04740018005003b052401e4009800a002400e804d2ee601ea00ec005003a0dd402780fb00d213a402c406980ae013a02cc009003a0d24a2d837906ea013c00280fb170e0164033c7cd29410176159805d13e627c44cd8ae519a228cc79982bb0b5e527c94c975e80bb003c3a487cd296639c40d881e30f023c0c406885d1d9d01665918b73170a0acc314811d0dfa2c145ac859f00062dfcabe87c51206566c5748aeb15da2bbc54e89f5142a3bec4cf99c71e624a64294805900ba52b4033855b1892003c61081e91ce1019e2a68003000a155427f8b750ffe3a5c47388f530bd0176294885d16e62c145ac80050f120eccb5c83b9076a01244b7887d16f64fb436e86e1209e2dd45bc8f8d30ba126c24e858127fd01661db816107d9013e00e837516e60de4a2d834900122d640028b7d0082013c5c2802d01fa2e1c5bf890303b9013e5828b7d02da01045918003000a22ac159802116f2549c5ba979d041a003c9d38a8f152e274c4fa899f019a26fc73840218042008c077401d960a00245ac8003000a38ac78b8b8516ea4ef45be820d12423c7c30d8b2316f261740278b73003a008c620404f800a3c5c5ba8f1f1646003c0048b5906aa248430d8f8d16f252f45bf8b7d1c562e1402e804916f655a453a8a7d15ca2764a6a80cd01962e1c0af8059073e013c18f405d96b20d545ba8b8516fa15640018b8912f24ff435f80171516429466898fc80471604080401d97122d641aa87c916fa1564002878916e65ae4010963f002201ac518401796fe2e245ba800f170a1f245be8559000600143c48b87025655f448182b522ba2ba45768ae510da274c54996db2b324ff44ac80d4801300746fe800506ca3c5c8568b05003a38ac17180030632601400486010c52186c00b915f16ea2e145be8559036209d42158b232f3a076c892845514ae294c65089fb15220a345b9400986ca6014171831904ea3c5ca2e950f03b6002400b926708b1007685680051a62186c0118017259600742e3401786ca0b8c1048016804700141b28f1716ea38ac5c2862916fa156430d8b790c020b8c00185bb063260141c2812f04ea58847a18b7b170e04ac35a897f0e1a2a345728943102255f45c187cd0e920a5200ec2e31eaa24043a99810802f0cfc6578157015d000e00e800316ee18a400b8d31000a000c5bb801d0c52005c04b8b2300ba008c0018b7700ae007202ec00316ee007400b9271170e00143148d35167e2dcc5c2811d01c600f2011c01d30c2005e5ac800500062ddc00e86291a6a2e1433193ed123a331c4908b750f6a1f6c1a48b23002e01ec6948b0516e6003c0118b7930ba183402e85c900b201f402b80cb24be2e1c27489d50a9a55f44c9405d885601742c78459004a144c92f405d801e5a3c2e1925f00b2153488780ca804718a4694858b135e5a3c92f85130525005e002800316ee0074314891d0fb62c8c4908349198e2dfc3da93ed1a6a2e143318b3f312e5ffc4858023247626bc02c842b05fe005c5058c691c8a447c5c188210087490c5c34023b12e2cfc002800316ee0074314891d0fb62c8c6638b7f1a6a2e1408e8b791f1a008c5c480492d862dec95d8b8280473e345bc800316ee00743148005198e2dfc59f890b123a1f6cbff9897164624841a48b591a6a2e1408e895500462e1c7a78b7b0b0228fc5c19243033e2dccb5c838505660a74697402396f200140018b77003a18a448e87db164624841a48cc716fe1ed49f68b751a6a2e1408e86fd2afa038c4b9885916e60e4408d909b160a6174306800f1a4207940f480230a0a1404692911e8047183462489a90d0628049e38eeb14fa308450d933c803b000c5bb800516fa00745c2802d00862e1c334867d0cf62dec0248b8912ea008c02e80670c36012a033c01d170a014669a800480972de45ac8b89167e00b40958b87000a1f4c30086310c5a2c1496e8b7308ba01445c18a03009649da028cb0516ea2c8c0078b3f16b20d3cc2e8b8916fa2de435f8913312e25d40028051051e078c4d58237269e1184231812100b621c4785405196462cfc5bf97ff102e1ce4056805080bb01245c48b591226625c59f802d02562e1c00287d30e6a1d243a88b7f014a5ffc5c1881716460d3469a802721ea18c45ba80ad16f26174582800f00a33b8c0c98d2113520794500402396fa00745c2802d170e19a45bd800500861f4c0018b770cc6008c7a289af01ce47b4c69820b24ee16fa011c00316ee00745c280050fa60c0c5b98b7d005a2e1c3348b7b0086198c5bc802316fa00745c2802d170e19a45bd80491712000c5bb858d000a010c59f89070cc61cd43a4875116fe02945c188172ffe320c0c78ae90c5a2a742e0842b0ed5008e2c687d31202390c02e802300a2106420f85c125c238aa02ec58d3256106499d85c10c6253ea028c58d23d605f432b8417286500765be8051171225e402e801d0cce2dec0018b770cf63d3c5c3405d80062ddc3318005021219f43358115023604645c38b7b0b1a00dc0188b730ea2511461989012d0e0b5c721943d16b25ae459f83a9069609d41f5940f14622dfc50495a880a322ac5be800316ee198c002804916f619a45c3894b129e20341c2938d16f2160435a802716ea) (ReplayFast.packedGroup 6 0x443108b79000a03ec3e9800916ee00ac8d88f8c80232c145ba8601005a2e1c00287d300122ddc5be863b00162dcc65b8b3f002225d45c48049110e2dec2bd801704661d24a5e882d1e05005e3e98d048023002c5b9801715d200245bb80050fa632dc59f806516fa00b40958b8700da3674406801d14da29c46348ced00222dfcb008b8310fe51b4591835b260d004600287d3196e2cfc0048b770e9246c40088780803b00245bb8003000a169c8a1842b16fe1d243bf401780122ddc00287d3196e2cfc032800314d628242d3914308562dfc8d88dd3002301145ac400b96fa00b40958b8700122ddc0368003000a0f7c02081dd2e7e2cfa004c003000a002459f8011160a005c5b9835900462c8c005802d170e64840268b7d008205b46478ae915da2bbc4e98a93133e325c80482a7003a180431687170e222dd42a982ad250500760028d350017001400e87cd01162e14008802300322c8c002801d0f9a005c5b98b050012000c37e800b16ea08349d380391521008e002801d0e921f3400b8b7300222c140018023005a0264a508b8516f22df40108b592c9a080c90c836d00360842011c005003a1f3400b8b7300222c140048b3f00062e1c0118b7d008205b46478aed15262474300861b0e222de435f86b501dd008e0028067003b001400e87db2942005c0048027170e648400e8b3f16fe242c0088b0516e60d64001800516fa01046478ae915da2bbc5048a93133e325c8048283007a59345ac989704825ae41db8fdf037e0124b238b7b170a008c83f8b790e261acc30c403d970e2dfc0dc80532af9009e002801d0fb6005c5b98011160a000c0169597170a2de4a508b7d00422d641b6801d1e3e001200ecb7f0022002400b800516465ffc01383831e2e0074016803d170a2a5c0278920803b2c8c00b8b7300222c140048b3f170e007402a8ae8808f1d447fa402780125ffc0088b23167e2dfc582801716e60014023804b007a2e1c00e8ae9004e01565ba80ad24f1012e0028209259600245918b3f16fe2a8c5778a97003a00b45c28e45009e2e0c3a8890106622482023c01100962bbc54b801d00ae00b45c2801716e600445828003000a2df49d38046809f005c5b98011160a000c314862d05422df200ec01716e6002459f8003000a2e1c00e8c8f170a2df4026c7d32941012e0048b3f12160044582801716e60d640018005007a2e1c095801d32422e143e992771706205c4a28ae9004e074201ec9fb00222c1400b8b73000a00b45c294b3008d005e0088b0500122cfc001800507be005c49b802d006e42945c280271a0e2dec12e8b8316ea5e74591800f06b600f45bf97ff1216203c7228a9915462a6c51c89fb19da2b04110822503c60abc025927119922df430d90f7171236e41e593a3139615244b5404b967e0d6c5ac989703ca0bec17f806100b60e5c50e8a23143e276c4c489b10a5e13540a0403d80222c140048b3f000a005c6838b2306b600dc5bd80270f9a1d24a50830321ea2df45ac98971f1a2de4147985d207a55a200bc0051a0e00f400280170f9a528400880090032002c181804a80171f343168453099a134423d800a80972dd45ac803d170a001400b87cd02562e1c0088b0500062df44bf804b171201245bd90f516f24c94768956880972dd45c28b7d0ab225fc008820d160a2c8c007979d000a1d243e68009167e241c00180550b16186c07489ef188a11842538a4f14a62b94548893d2a5e44044068b7b0d661e047d39333193900f600280170e921f345c38011160a002459f91b12c8e117469a8e2b21ea2d64c4b8f8d16ea0a3c59186010c520d245bc985d001e078c5be934f2a0a018450c89e7152655a45bd80491712012c4ba86bf21cd005e0048b3f170e241c09583df00222c14001800516fe005c5c287d32c8e117448f8303123a43d45ba80ad16465ffc1a48b59312e3e34300862916f2003cc2e8b7d1a42078c0f281e924ee2e0c39c88172ec2064c54c8aa118d2160c2c28c3913ae2bac4c792ed2a36289c8df83c4802f00146838b7f00122cfc5c3890702560044582800516465ffc1ad87c5002e2d64c4b803d12fe25cc0138b7d17122dd402496c3001e2dec5c18e4515322a8c55889fb19da08941108fdf05fe0abc45681e500b6380ca33403d8f8a00445828009167e0d6c5c38821120e04ac0018005127a047c574839107262a7450496b70ece1d9417f873500b607f498581e3135213fc21c915d16ea21743ec87ac802f00445828009167e2c8c1ad97ff11562dfc0958b87000600141b492711e2e2df41068b7512fe3c9c4738739002e2e0c1e593e4802342b4008401d970e04ac0714011800a009c3188005002234d484d8b7309d20a740208b89009e2df2008d09b000a01345918009167e2d64318800316e600445c3812b0039004601e8b7d16e62dd4002804d164618c40048b3f005a2e140088b89198e2dfc10f8b832cf60632008c02d170a00f45be8b7316ea2d643188005009a0024489801107720dc43a880690f9a159c41c90df1f561dfc34880bf03f101a65ac83b9000a0134591802d170a0acc0048b3f069a625c5bf97ff1216042c1c2838703362dec8448dad0d722be457e8e891df6267c0f48258807b2dcc5ac8005009a2c8c3188009167e3a9c5c282b3007a2e1c6638b7f2ffe))) (q (q (ReplayFast.packedGroup 6 0xee41a88a31158603744368258804700445b983b91226002c00b8005001e1f6c01087d906e200240368b7716ea1f345bf843b16fa183c3da8003153a29ac3b48c9f0b4a5ffc12d8b788043005c0058b85000a003c3ed8b2300222dcc159835100122ddc3ec8b750f9a2dfc21d87b5064201b40108b892d72492c5c18023170e1d641c283e914622a7401387690ec65ffc4069060804f005c08e80211712244c00883212d722dcc002800f0fb62c8c1a8800b170a0acc0048b770fb22dd43e68b7f087601b49258b8300462e1c3ac838507d228b466885af2ba628c450a8a6b000623cc47a85ad0b4a0f040b786130c0a4dd2011c01106420084b5c8b89023a1bf400b800b170a001400787db16462dcc159835100122ddc3ec8b750f9a2dfc21d87b500da000cacd94832afa2ba45758ae315de23cc47a95b1142a3bec668899f1e5a0f0429393170226184c1424021823a005c0048b77000a003c3ec8b750f9a2dfc21d87b500162e1400196c31706049c39c9483170d005e0088b73001613a414e8041171201645be401180122ddc002800f0fb22dd43e68b7f0876002c5c2806d0006005c0088021170e00dc5bd857b0b4a29b46348a5323ae490c5be8ef712f211845c48147146e38e49f28541095d00860048b77000a1f645ba87cd16fe10ec0058b8500da000c4bf897316fa2e2402496c316f6475c2bd8e048023003c00287d916ea00240088b76802f003c00287d916ea00245bb8021002e0046309860500222c12010c00916ee00143ec8b750f9a2dfc21d87b500162e1400188ef11e615eca418b7b003b00dc5c3401780122ddc002800f0fb22dd43e68b7f0876002c5c2806d000616945368c6923ae005c5be811d1e5a010a00bc005001e1f340058b850fb200245bb8a6d18d2475c66b8a8d14a62dd45bf843b0fb62c8c3da80030ab23a3c89286b3160a38e45c486bf002344ec5bc400f802232dc0048b77002e2c140078b790c0e61741908f8d2ea6000c0028789167e625c032834f1cda299c5388c391afe2764676950525024fe4065813b0f3206444dc821b03ed003e002914d001e2dfc0088017160a00245bb8b75196e2cfc6698d051645003e0088017160a0c840058b8500122ddc0028d0116fa184400a8b750ab232dc80680e9000a1d240048c930362005c5828b751646003c005979d16ee2cfcbd08799033a282c3d78a5323910056805876f06fa0062008c0170642002c5c2800900da000c002801d170e04ac274801500222e24b5c891300421d24011847d23a203643d7885d18363b3c40687a28047007400b8b73170e04ac00584e9002a0084008891f000a1d245c4891306425ae45828353170a00245bb806d00062dd430980232962361cae9885d1e0645e4416830703aa3e9c591979d16f61b3402e402380122ddc3098b7300162e140368003000a15dc47b857b2cce2dec59f8379164603a401c807315d6618a010cb0500162e140048b77000600145bf914d16ea184c21d87c32215004600a800b003a13a40958b87002e2c145c2800916ee000c00280491a022dec5be857b0c2200845bf8f2d002100860048b7700922dec2bd80151a022df4005801d09d22e1c00b8b85000a1d2401096c511222dd485a8f0322f200040ce86b32aa225c2010c00916ee2c145be861116e6002c5c2806d000600145c1986310223cac576807908562a4c59f8cdb274e00643b78b74802b002c00e84e9170e2dcc00b8b0506422e140048b7700da000c0028b790042181c5be801500925b0c5bd9863053e2ba4575915f153a4fb459191d700722dd200ac00916ee005c5828b790c0e61741908f8d2ea6002c00e84e902562e1c5b98353170a01b4001800517125ae400a830916fe1d24a58401d96e6005c582832100162e140048b77000600745bc985d0042181c5be811d123a18cc02c8b89053a008c04d875916fe201c102402380162e145c1803110c2431c5bd401d800a45340048b77002e2c140028d0116fa184448f8b7300162e140018b75274e2a3c5488a6b003a0124115915f2cf62c8c01c81c8803b2dcc0058b85160a000c5ba93a7152e267c5458cd1151e29ac020832100122ddc5c496b912264d94b1f8b831646065c1bc8b7f1ede2cfa00bc1f100462df45b9801d0082005a00ec6251239005e0118b7d00162e140048b7700da000c5bc91e5123a18e45ba801d0ab22dfc0ae843b16f639840248cd7002e2e22011c6371239007619081730009005e54693fc802345345ba400b80a2005c00480110c465d4c0018639160a18cc5be8b77000a1f4c0058b73196e2cfc7088a7119da0c0c22e810f16b1005e00480110c465d4c0018639160a18cc5be8b77000a1f4c0058b73196e2cfc7088a6b15d229c44ec8a671afe01945bc8601005a04ac5c3806d046246c4a5e880d16b24e1c1a48d9d0e064fc2008c00500122dd400886370c4a2de400b8b7f220e05da00bcb7d005a2e1c00287d300122ddc21d93b314d62ba40f88b7d005a04ac5c3800900da000c0028b7300820774c914011805a2e1c0048b7700060014582801b002203ec3108b3f16f25d4c7368a7119da005c119872716e6648409680b90155005e002801101f62cfc0018b0500122ddc3108b791cda29ac5748a7119da00b40958b8700da005c5b99921025a25140d896ca802f) (ReplayFast.packedGroup 6 0x457200cc36d2b99005e00287490f9a2dd40058b8516fa156400a8b8912f2003c0068b59001201b40018019170e04ac0008b7b01fe001c5c18861102245740128ec08003002c5c28015171225e45ba800916ee1ae4000400d802a2e245ba800b170a00245bb806d000600145bc89110c0a00345be89790d7e3a3c5478a8b14d629dc6688c9f23f6495421d846117062dfc85a93a910ba29fc5c3400d80122ddc5ba8b790c0a00545c48911001e5d4c0098b5900162e140368003000a0474c30800d16fe10ec3e1824f2de23cfc5c182d703621d4400b890100360d94a0f400d823a003c5bc8b5930c22c140068b8700122ddc5ba86052ea600143e696b31b9a548400f8b72801b00245bb8b7516f218140079753002a2e245ac800b170a000c00289731e5a2dfc3e696b3060638245b9800d15d2649200ac00f16b2001481a800f16b2002c5c2800916ee01b40018005201e00545c18027006a0f4c7ba8b79049e2dfc3e69529198d009e0058b8500122ddc0368003000a350469f889b16f2151412790b516fd0056b3d93e50796021a009c00f16b2002c5c2800916ee000c0028013171201245bd801516fe1ce484f8b832d862df40138b7501ee29b45298ef708c2051c98c896b12d2150403f4027801e004c5c48005002a2dfc39c8b832d86427c39a8b590fb247dc1818086802b001400a8027229a2de2013c00f16b20054a9e8b0500262e2400287cd06062dcc024802396f6003c5ac800916ee000c0028e0927da2cfc5be80410d6a4b9a00ac00f16b200143e6830316ea00540bb800f16b200143e6801317120c0c5ba801516f2382459f891d16e601245bd88f500122ddc582863b14de5b0c0768b86802b004c5c4800f16b200143e6830316e6012439a800b170a002400180e71a022c140d18b7d274e2a3c5488a6b007208ac1148b22802700140098b7f0f9a008c5be801516f600ac0144015802a004c5bf80050f9a1cd40078b5901fe001c013402b800a004c5bf87cd005a00545ba800916ee003c5ac802316fa5304582861311e6239c39a88ed00162e14036800300561b245c1809b170e52c44ad885d216a35242308b2321ba360453a8a7900ca2b9451d803909f900b60078b59053a0c0c5b9402b8d921d143a3886111e623b409290c715ee2bd4048808d14d628ec4c885a90c8a278403180f8804f2e0c00a8b7500122ddc0098b7f001e2d6400287cd00462df4a608b050c2623cc473873511da002c5c2806d000600c45c3876112e652c47958ed71cba4d942158ae90d660ecc3bf89b714d6215caa585a90cba0194ab28d11167d008e00a8b7500262dfc00287cd11e6239c39a88ed001e2d640058b8500122ddc036800312f215643078019170e52c401186b90d7e2dec5bc80ff000e2e0c408886126ca4574012c3b30fa25e72011c00b170a25e40098b7f11da23cc00a8b7500122ddc3078003000a1f3439a88e700322e1ca58800f16b239740008b8316f603fc003c007008e09a43c0401980162e144bc8b75000a1f340048b770006026c5c1803116f61ae47f28e8e802b00140098b7f0f9a23cc39a800f16b2002c5c2800916ee000c3c484912a7a2c140138b7d12f2184400a8019167e38440118b790ede188cb288922803354f43e683a105c60d9490b88470fee006401283a7218205d200ac01316fe003c5ac80050f9a2e1c00a8e09167d00560048b7700262dfc0078b592a7a2c140138b7d0c22002c5c28979092223d44798003000a1e24708935b00462dcc00a8b78804f004c6f88b7e802700140098b7d27da004c5be895500122ddc5ba843b000a003c5ac87350eba1ce45c1801711e6002c03680030036009c58286130b4a29ac57482b506ee2e1a013c00f30c22d6200dc00f16b2002459f98610465005e3ed95430066530417482e300360202009c73917061d7439a800f16b2002c5c2800916ee01b400180050dfa004c59187db2a86025c0198e43186218045ba8461090610ec77b8b7919b23982009c00b170a25e437e873917061cec39e88f311ce1cd4476800f16b200245bb806d000600143c4821700222dd400b8b790d7e479401185a900262a3c5458a7719a2345c8c391b31a8e4f14a3b401380122ddc00188f30dfa0014005800f16b21cd439c8b83042e00445ba801723ca01b43c48b8512f22de401185a9004e1d7c21e842b0d7e239c9fe87110a9a0444afe846108f247ec4228e4314ea29dc4808af7027e2dec05a801280471afc47988e711da299c66b8cd11afe345c5468022804f1afc47988e711da16945338cd719a235fc54691530047461c6a38143278a1c44239802182da35e200bc7d901ce188c23e91f70032089a008c00b170a1f144bc800f16b200245bb806d0006001421d85590c1e16945368cd714a62a3489293fd160a039c5bc400f80162e140048b7700da000c0028789001e1f343ed87d916fe2c8c5ba843b00222dcc1a882b3002e00845be860f00be008c47388f311ea1ce42d28a6714da29c466b8a6b18723bec4cf8a8d01ba385c74785351fc6009c43e4023800a003c3ec8b7500162e140108b7d0ab2005c3ed8b230f9a2dfc0048b7700462e240248b7b02ba03245bc880f2cf62e0a011c01116e6001400787d916ea00245bb800b170a1f345bf800300422df402f80170fb62c8c0178023004f)) (q (ReplayFast.packedGroup 4 0x1c5c4830316e601245bd812b170e54f4582800916ee2df4308800d1ac62cfc0328246801b001400087d9001e2d640038b8906062dcc0248b7b02562e1c3a4800916ee000c311821516f208f4546400782562e1c000800f16b254f458280050e921f640048b77000625540038b7d0c22429c3118b792ea6244411e86bf296229d454687111a8e4f14a3191530041001e0958b870002003c5ac953d160a00143ec800916ee01b400186331c3a358c6648349167e6484c928b7300ca2ba42228a6b141223dc2d690d102590006002800d0002001c3e68d00800f2dd40058b8516fe1f0c0048b77087600140078b59001a00043108097164604740738b05002a2e24009806d000633245b9829d24960d74a418b83170e1d646988385167e4f9c00d4001800a003c5ac800d01ce000400384c322d20282003c00916ee2dd40008b7f0876002c5c2801517122df44bc800f000a2d6400680e7160a184c0098b231e9600445b988ef013a4f8c00e400180162e1400a8b8916fa25e45ba800916ee00140078b59001a039c58286130b96000c3c4801916465e740008b8727522e0c0188b7b0d72027c8fa8e8e8003002c002800f16b2003400c979d002e23943a487cd16ea2e145be8559002a2e244bc800900da000c0008b7b01fe001c5c188611022) (q (ReplayFast.packedGroup 3 0x40088b0516ee2df485386110c462de44888242802b00140078b5900020044582800d00122ddc00193ed16fa00545bd8049006200dc01f8b890ea22dcc05a8c5b00760b8c5bc94bf167d005600280010fb22df448f801380122ddc002800f16b200040088b050c2215ec31e800716fe004c0058b8500060d241b2836906da2cfcbff822b16e62c8c0328a710f8a33b41c48f3e80230dbc76c4007800e00040078b592a7a2c1400287d9229a0c0c4048b7916e600c4011400d800a00043ec800f16b24fb41818b7d00822dca003c00500021f640078b590016001c18184e8800f000400293ed000a00043ec800f16b2) (ReplayFast.packedGroup 2 0x500021f640078b59001600240368003001a001c00a8b87025655f449e8aed152600445bd801716fa004c1818923042a2dca00bc00527da0002008c005000201249f68b89001201b40068015170e000c0958007001655f449e8aed15262ba4002800f16b2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1217555 : (runProg 6 (evenMask 217) (s1217555,get4 s1217555 0) p1217555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h29 h60 h93 h122 h123 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3911 u29 29) u93 93)
  have u66 := (R (R Z3912 u29 29) u93 93)
  have u3 := (R (R Z3951 u29 29) u93 93)
  have u67 := (R (R Z3952 u29 29) u93 93)
  have u8 := (R (R Z3987 u29 29) u93 93)
  have u72 := (R (R Z3988 u29 29) u93 93)
  have u124 := (R (R (R Z4087 u29 29) u60 60) u93 93)
  have good : Claims4 f s1217555 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z3524,Z931,Z931⟩,⟨Z1634,Z4157,Z1634,Z1634⟩,Z2223⟩,⟨⟨(R Z469 u66 66),Z2834,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1116 7),Z3735,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2348⟩,⟨⟨Z613,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z613,Z613⟩,⟨Z1294,Z4016,Z1294,Z1294⟩,(R u6 Z1920 6),Z2439⟩,⟨⟨Z781,Z3279,Z781,Z781⟩,⟨(R u124 Z1421 124),(R (R Z4084 u29 29) u93 93),(R u124 Z1421 124),(R u124 Z1421 124)⟩,(R u57 Z2076 57),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2764,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z975,Z3602,Z975,Z975⟩,(R u65 Z1681 65),(R u124 Z2255 124)⟩,⟨⟨Z503,Z2854,Z503,Z503⟩,⟨(R u71 Z1156 71),Z3782,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1818,Z2371⟩,⟨⟨(R u70 Z667 70),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z4033,Z1322,Z1322⟩,Z1958,Z2470⟩,⟨⟨(R u65 Z826 65),Z3341,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1522,Z4102,Z1522,Z1522⟩,Z2126,Z2626⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2788,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1003,Z3635,Z1003,Z1003⟩,(R Z1716 u2 2),Z2280⟩,⟨⟨Z529,Z2891,Z529,Z529⟩,⟨Z1196,Z3827,Z1196,Z1196⟩,Z1840,Z2389⟩,⟨⟨(R u7 Z701 7),Z3181,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1371 u123 123),Z4050,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1999 71),(R u57 Z2502 57)⟩,⟨⟨(R Z866 u2 2),Z3405,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1553,Z4119,Z1553,Z1553⟩,(R Z2164 u122 122),Z2657⟩⟩,⟨⟨⟨Z433,Z2808,Z433,Z433⟩,⟨(R u6 Z1074 6),Z3690,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R Z2328 u125 125)⟩,⟨⟨Z566,(R u57 Z2917 57),Z566,Z566⟩,⟨(R u57 Z1232 57),Z3868,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1876 u5 5),Z2416⟩,⟨⟨Z745,Z3235,Z745,Z745⟩,⟨Z1403,Z4067,Z1403,Z1403⟩,Z2039,Z2560⟩,⟨⟨(R Z897 u66 66),Z3446,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨Z1589,Z4138,Z1589,Z1589⟩,Z2196,Z2686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2751 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3566,Z939,Z939⟩,⟨(R Z1638 u128 128),Z4163,(R Z1638 u128 128),(R Z1638 u128 128)⟩,Z2228⟩,⟨⟨Z474,Z2838,Z474,Z474⟩,⟨(R u7 Z1127 7),Z3756,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1795 u67 67),Z2357⟩,⟨⟨Z633,(R u57 Z2954 57),Z633,Z633⟩,⟨Z1298,Z4020,Z1298,Z1298⟩,(R u6 Z1925 6),Z2450⟩,⟨⟨(R Z789 u72 72),Z3318,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1493,(R (R Z4089 u29 29) u93 93),Z1493,Z1493⟩,(R u57 Z2083 57),Z2594⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2768,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z979,Z3610,Z979,Z979⟩,Z1687,(R u124 Z2261 124)⟩,⟨⟨Z510,Z2858,Z510,Z510⟩,⟨Z1170,Z3787,Z1170,Z1170⟩,Z1825,Z2377⟩,⟨⟨(R u70 Z674 70),(R u57 Z3106 57),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1346,Z4037,Z1346,Z1346⟩,(R u7 Z1968 7),(R Z2482 u128 128)⟩,⟨⟨(R u65 Z834 65),Z3372,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1528 u93 93),Z4106,(R Z1528 u93 93),(R Z1528 u93 93)⟩,Z2140,Z2639⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2793,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1034,Z3645,Z1034,Z1034⟩,Z1724,Z2303⟩,⟨⟨Z550,Z2898,Z550,Z550⟩,⟨Z1204,Z3831,Z1204,Z1204⟩,Z1847,Z2394⟩,⟨⟨(R u71 Z714 71),Z3204,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1375,Z4054,Z1375,Z1375⟩,(R u71 Z2004 71),(R u121 Z2516 121)⟩,⟨⟨Z875,Z3425,Z875,Z875⟩,⟨Z1566,Z4124,Z1566,Z1566⟩,(R Z2169 u122 122),Z2666⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2813,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1089 70),Z3708,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2332⟩,⟨⟨Z571,(R u57 Z2921 57),Z571,Z571⟩,⟨(R u121 Z1257 121),Z3876,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,Z2421⟩,⟨⟨Z752,(R (R (R Z3258 u123 123) u125 125) u128 128),Z752,Z752⟩,⟨(R u124 Z1408 124),Z4071,(R u124 Z1408 124),(R u124 Z1408 124)⟩,Z2049,Z2565⟩,⟨⟨Z903,Z3488,Z903,Z903⟩,⟨Z1609,Z4142,Z1609,Z1609⟩,Z2201,(R u124 Z2690 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2755,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z948 u67 67),Z3572,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u1 Z1647 1),Z2236⟩,⟨⟨Z481,Z2843,Z481,Z481⟩,⟨(R u71 Z1142 71),Z3761,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2361⟩,⟨⟨(R u6 Z644 6),(R u57 Z3011 57),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z4024,Z1307,Z1307⟩,(R u70 Z1941 70),Z2458⟩,⟨⟨(R u1 Z795 1),Z3323,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1499,Z4093,Z1499,Z1499⟩,(R u121 Z2100 121),Z2615⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2780,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z3616,Z990,Z990⟩,Z1698,(R u124 Z2265 124)⟩,⟨⟨Z519,Z2880,Z519,Z519⟩,⟨Z1178,Z3801,Z1178,Z1178⟩,Z1829,Z2381⟩,⟨⟨Z682,(R u57 Z3117 57),Z682,Z682⟩,⟨Z1350,Z4041,Z1350,Z1350⟩,(R u7 Z1976 7),(R Z2486 u128 128)⟩,⟨⟨Z845,Z3378,Z845,Z845⟩,⟨(R Z1532 u93 93),Z4111,(R Z1532 u93 93),(R Z1532 u93 93)⟩,Z2145,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2800,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R (R Z1054 u69 69) u93 93),Z3654,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,Z1731,Z2313⟩,⟨⟨Z554,(R Z2907 u128 128),Z554,Z554⟩,⟨(R Z1213 u72 72),Z3837,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1851,Z2401⟩,⟨⟨(R u71 Z723 71),(R (R Z3209 u122 122) u125 125),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1380,Z4058,Z1380,Z1380⟩,Z2019,(R u121 Z2525 121)⟩,⟨⟨Z882,Z3433,Z882,Z882⟩,⟨Z1578,Z4128,Z1578,Z1578⟩,Z2179,Z2677⟩⟩,⟨⟨⟨Z453,Z2818,Z453,Z453⟩,⟨(R u70 Z1097 70),Z3715,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1768 u3 3),Z2336⟩,⟨⟨Z578,(R u57 Z2925 57),Z578,Z578⟩,⟨Z1271,Z3880,Z1271,Z1271⟩,(R Z1900 u69 69),Z2427⟩,⟨⟨(R Z761 u8 8),(R (R Z3263 u123 123) u125 125),(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1412,Z4076,Z1412,Z1412⟩,(R Z2060 u72 72),Z2570⟩,⟨⟨Z913,Z3508,Z913,Z913⟩,⟨Z1614,Z4147,Z1614,Z1614⟩,Z2209,Z2700⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2759,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z952,Z3578,Z952,Z952⟩,(R u65 Z1673 65),Z2251⟩,⟨⟨Z493,Z2847,Z493,Z493⟩,⟨(R u71 Z1150 71),Z3775,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1806,Z2366⟩,⟨⟨(R u6 Z651 6),(R u57 Z3015 57),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1318 u122 122),Z4028,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),Z2462⟩,⟨⟨(R u1 Z806 1),Z3333,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1506 u29 29),Z4097,(R Z1506 u29 29),(R Z1506 u29 29)⟩,(R u121 Z2107 121),Z2620⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2784,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z3620,Z999,Z999⟩,Z1705,(R u124 Z2269 124)⟩,⟨⟨(R Z525 u67 67),Z2885,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1190,Z3816,Z1190,Z1190⟩,Z1835,Z2385⟩,⟨⟨(R u7 Z694 7),Z3172,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,Z4046,Z1356,Z1356⟩,(R u71 Z1991 71),(R u57 Z2493 57)⟩,⟨⟨Z856,Z3385,Z856,Z856⟩,⟨Z1541,Z4115,Z1541,Z1541⟩,Z2154,Z2650⟩⟩,⟨⟨⟨Z421,Z2804,Z421,Z421⟩,⟨(R u6 Z1060 6),Z3661,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u66 66),Z2324⟩,⟨⟨Z560,(R Z2911 u128 128),Z560,Z560⟩,⟨(R u57 Z1220 57),Z3854,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2412⟩,⟨⟨(R u71 Z730 71),Z3231,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1387,(R (R Z4063 u29 29) u93 93),Z1387,Z1387⟩,Z2028,(R u121 Z2532 121)⟩,⟨⟨(R Z892 u66 66),Z3439,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨(R Z1583 u93 93),Z4133,(R Z1583 u93 93),(R Z1583 u93 93)⟩,Z2191,(R u124 Z2681 124)⟩⟩,⟨⟨⟨Z460,Z2823,Z460,Z460⟩,⟨(R u70 Z1103 70),Z3721,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,Z2342⟩,⟨⟨(R (R Z601 u5 5) u29 29),(R u57 Z2929 57),(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1290,Z3884,Z1290,Z1290⟩,Z1905,Z2432⟩,⟨⟨Z772,Z3272,Z772,Z772⟩,⟨(R u124 Z1416 124),(R (R Z4080 u29 29) u93 93),(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R u57 Z2067 57),Z2580⟩,⟨⟨Z925,Z3514,Z925,Z925⟩,⟨Z1619,Z4152,Z1619,Z1619⟩,(R Z2219 u123 123),Z2726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2747 u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z933,Z3546,Z933,Z933⟩,⟨(R Z1635 u128 128),Z4158,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2224⟩,⟨⟨(R Z471 u66 66),Z2835,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1118 7),Z3737,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2351⟩,⟨⟨Z619,(R u57 Z2951 57),Z619,Z619⟩,⟨Z1295,Z4017,Z1295,Z1295⟩,(R u6 Z1921 6),Z2445⟩,⟨⟨Z784,Z3280,Z784,Z784⟩,⟨Z1422,(R (R Z4085 u29 29) u93 93),Z1422,Z1422⟩,(R u57 Z2078 57),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2765,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3603,Z976,Z976⟩,(R u65 Z1682 65),(R u124 Z2257 124)⟩,⟨⟨Z504,Z2855,Z504,Z504⟩,⟨Z1158,Z3783,Z1158,Z1158⟩,Z1820,Z2372⟩,⟨⟨(R u70 Z668 70),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1339,(R (R Z4034 u29 29) u93 93),Z1339,Z1339⟩,(R u7 Z1962 7),Z2472⟩,⟨⟨(R u65 Z828 65),Z3351,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1523,Z4103,Z1523,Z1523⟩,Z2135,Z2627⟩⟩,⟨⟨⟨Z391,Z2790,Z391,Z391⟩,⟨(R (R Z1025 u5 5) u29 29),Z3641,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R Z1718 u2 2),Z2297⟩,⟨⟨Z533,Z2892,Z533,Z533⟩,⟨Z1198,Z3828,Z1198,Z1198⟩,Z1841,Z2390⟩,⟨⟨(R u7 Z703 7),Z3182,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1372 u123 123),Z4051,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2000 71),(R u57 Z2503 57)⟩,⟨⟨(R Z868 u2 2),Z3410,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨(R Z1555 u29 29),Z4121,(R Z1555 u29 29),(R Z1555 u29 29)⟩,(R Z2166 u122 122),Z2659⟩⟩,⟨⟨⟨Z434,Z2810,Z434,Z434⟩,⟨(R u6 Z1076 6),Z3692,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,Z2329⟩,⟨⟨Z568,(R u57 Z2918 57),Z568,Z568⟩,⟨(R u121 Z1246 121),Z3873,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1880,Z2418⟩,⟨⟨Z746,Z3236,Z746,Z746⟩,⟨Z1404,Z4068,Z1404,Z1404⟩,Z2043,Z2562⟩,⟨⟨Z898,Z3472,Z898,Z898⟩,⟨Z1590,Z4139,Z1590,Z1590⟩,Z2197,(R u124 Z2687 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2752 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z942,Z3568,Z942,Z942⟩,⟨(R Z1639 u128 128),Z4164,(R Z1639 u128 128),(R Z1639 u128 128)⟩,Z2230⟩,⟨⟨Z477,Z2839,Z477,Z477⟩,⟨(R u7 Z1129 7),Z3758,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1796 u67 67),Z2358⟩,⟨⟨(R u6 Z635 6),(R u57 Z2955 57),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1300,Z4021,Z1300,Z1300⟩,(R u70 Z1935 70),Z2453⟩,⟨⟨(R Z790 u72 72),Z3319,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1494,Z4090,Z1494,Z1494⟩,(R u121 Z2093 121),Z2595⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2770,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3613,Z982,Z982⟩,Z1693,Z2262⟩,⟨⟨Z512,Z2859,Z512,Z512⟩,⟨Z1172,Z3789,Z1172,Z1172⟩,Z1826,Z2378⟩,⟨⟨(R u70 Z676 70),(R u57 Z3110 57),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1347,Z4038,Z1347,Z1347⟩,(R u7 Z1971 7),Z2483⟩,⟨⟨(R u65 Z835 65),Z3373,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1529 u93 93),Z4107,(R Z1529 u93 93),(R Z1529 u93 93)⟩,Z2141,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2794,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1037,Z3651,Z1037,Z1037⟩,Z1725,Z2304⟩,⟨⟨Z551,Z2901,Z551,Z551⟩,⟨Z1207,Z3832,Z1207,Z1207⟩,Z1848,Z2396⟩,⟨⟨(R u71 Z717 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1376,Z4055,Z1376,Z1376⟩,Z2005,(R u121 Z2519 121)⟩,⟨⟨Z876,Z3427,Z876,Z876⟩,⟨Z1567,Z4125,Z1567,Z1567⟩,Z2170,Z2674⟩⟩,⟨⟨⟨(R Z447 u2 2),Z2814,(R Z447 u2 2),(R Z447 u2 2)⟩,⟨(R u70 Z1091 70),Z3710,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2333⟩,⟨⟨Z574,(R u57 Z2922 57),Z574,Z574⟩,⟨(R u121 Z1258 121),Z3877,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1890,Z2422⟩,⟨⟨Z755,(R (R (R Z3259 u123 123) u125 125) u128 128),Z755,Z755⟩,⟨Z1409,Z4072,Z1409,Z1409⟩,Z2051,Z2566⟩,⟨⟨Z905,Z3491,Z905,Z905⟩,⟨Z1610,Z4143,Z1610,Z1610⟩,Z2203,(R u124 Z2691 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2756,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z949 u67 67),Z3574,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u1 Z1656 1),Z2238⟩,⟨⟨Z484,Z2844,Z484,Z484⟩,⟨(R u71 Z1144 71),Z3762,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2362⟩,⟨⟨(R u6 Z647 6),(R u57 Z3012 57),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4025,Z1309,Z1309⟩,(R u70 Z1944 70),Z2459⟩,⟨⟨(R u1 Z798 1),Z3327,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1500,Z4094,Z1500,Z1500⟩,(R u121 Z2102 121),Z2616⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2781,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z3617,Z992,Z992⟩,Z1699,(R u124 Z2266 124)⟩,⟨⟨(R Z521 u67 67),Z2881,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1181,Z3803,Z1181,Z1181⟩,Z1830,Z2382⟩,⟨⟨Z686,(R u57 Z3122 57),Z686,Z686⟩,⟨Z1351,Z4042,Z1351,Z1351⟩,(R u7 Z1977 7),(R Z2487 u128 128)⟩,⟨⟨Z847,Z3380,Z847,Z847⟩,⟨Z1534,Z4112,Z1534,Z1534⟩,Z2148,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2801,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R (R Z1055 u69 69) u93 93),Z3656,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,Z1733,Z2317⟩,⟨⟨Z556,Z2908,Z556,Z556⟩,⟨(R Z1214 u72 72),Z3839,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1852,Z2409⟩,⟨⟨(R u71 Z726 71),(R (R Z3210 u122 122) u128 128),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1381,Z4059,Z1381,Z1381⟩,Z2022,(R u121 Z2528 121)⟩,⟨⟨Z884,Z3434,Z884,Z884⟩,⟨Z1579,Z4130,Z1579,Z1579⟩,Z2181,(R u124 Z2678 124)⟩⟩,⟨⟨⟨Z454,Z2819,Z454,Z454⟩,⟨(R u70 Z1099 70),Z3716,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u3 3),Z2339⟩,⟨⟨Z579,(R u57 Z2926 57),Z579,Z579⟩,⟨Z1274,Z3881,Z1274,Z1274⟩,(R Z1901 u69 69),Z2429⟩,⟨⟨Z768,Z3266,Z768,Z768⟩,⟨Z1413,(R (R Z4077 u29 29) u93 93),Z1413,Z1413⟩,(R Z2061 u72 72),Z2571⟩,⟨⟨Z916,Z3509,Z916,Z916⟩,⟨Z1615,Z4148,Z1615,Z1615⟩,Z2211,Z2703⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2760,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z954,Z3579,Z954,Z954⟩,(R u65 Z1675 65),(R u124 Z2252 124)⟩,⟨⟨(R Z495 u3 3),Z2849,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1152 71),Z3776,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1810,Z2367⟩,⟨⟨(R u6 Z653 6),(R u124 Z3098 124),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z4030,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),Z2465⟩,⟨⟨Z814,Z3335,Z814,Z814⟩,⟨Z1518,Z4098,Z1518,Z1518⟩,(R u121 Z2109 121),Z2621⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2785,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z3623,Z1000,Z1000⟩,Z1707,Z2271⟩,⟨⟨(R Z526 u67 67),Z2886,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1191,Z3823,Z1191,Z1191⟩,Z1836,Z2386⟩,⟨⟨(R u7 Z695 7),Z3178,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1360,Z4047,Z1360,Z1360⟩,(R u71 Z1993 71),(R u57 Z2496 57)⟩,⟨⟨Z858,Z3386,Z858,Z858⟩,⟨Z1543,Z4116,Z1543,Z1543⟩,Z2156,Z2651⟩⟩,⟨⟨⟨Z424,Z2805,Z424,Z424⟩,⟨(R u6 Z1069 6),Z3665,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1743 u66 66),(R Z2325 u125 125)⟩,⟨⟨Z561,(R u57 Z2914 57),Z561,Z561⟩,⟨(R u57 Z1225 57),Z3861,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2413⟩,⟨⟨(R u71 Z732 71),Z3232,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,Z4064,Z1389,Z1389⟩,(R Z2033 u8 8),Z2537⟩,⟨⟨(R Z894 u66 66),Z3441,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨(R Z1584 u93 93),Z4134,(R Z1584 u93 93),(R Z1584 u93 93)⟩,Z2193,(R u124 Z2682 124)⟩⟩,⟨⟨⟨Z463,Z2824,Z463,Z463⟩,⟨Z1105,Z3722,Z1105,Z1105⟩,Z1778,Z2343⟩,⟨⟨(R (R Z604 u5 5) u29 29),(R u121 Z2942 121),(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨Z1291,Z3885,Z1291,Z1291⟩,(R u6 Z1912 6),Z2433⟩,⟨⟨Z775,Z3273,Z775,Z775⟩,⟨(R u124 Z1417 124),(R (R Z4081 u29 29) u93 93),(R u124 Z1417 124),(R u124 Z1417 124)⟩,(R u57 Z2070 57),Z2583⟩,⟨⟨Z926,Z3515,Z926,Z926⟩,⟨Z1624,Z4153,Z1624,Z1624⟩,(R Z2220 u123 123),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z2748 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3563,Z935,Z935⟩,⟨(R Z1636 u128 128),Z4160,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2225⟩,⟨⟨(R Z472 u66 66),Z2836,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1120 7),Z3746,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2353⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R u57 Z2952 57),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,⟨Z1296,(R (R Z4018 u29 29) u93 93),Z1296,Z1296⟩,(R u6 Z1923 6),Z2446⟩,⟨⟨(R Z786 u72 72),Z3284,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1481,(R (R Z4086 u29 29) u93 93),Z1481,Z1481⟩,(R u57 Z2080 57),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2766,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3606,Z977,Z977⟩,(R u65 Z1684 65),(R u124 Z2259 124)⟩,⟨⟨Z506,Z2856,Z506,Z506⟩,⟨Z1163,Z3784,Z1163,Z1163⟩,Z1823,Z2374⟩,⟨⟨(R u70 Z670 70),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1344,Z4035,Z1344,Z1344⟩,(R u7 Z1965 7),Z2474⟩,⟨⟨(R u65 Z830 65),Z3352,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1525,Z4104,Z1525,Z1525⟩,Z2138,Z2632⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2791,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3642,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1721,Z2299⟩,⟨⟨Z548,Z2895,Z548,Z548⟩,⟨Z1200,Z3829,Z1200,Z1200⟩,Z1842,Z2392⟩,⟨⟨(R u7 Z704 7),Z3183,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1373 u123 123),Z4052,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2002 71),(R u57 Z2505 57)⟩,⟨⟨Z872,Z3415,Z872,Z872⟩,⟨(R Z1558 u29 29),Z4122,(R Z1558 u29 29),(R Z1558 u29 29)⟩,(R Z2167 u122 122),Z2660⟩⟩,⟨⟨⟨Z437,Z2811,Z437,Z437⟩,⟨(R u6 Z1077 6),Z3696,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,Z2330⟩,⟨⟨Z569,(R u57 Z2919 57),Z569,Z569⟩,⟨(R u121 Z1251 121),Z3874,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,Z2419⟩,⟨⟨Z749,Z3237,Z749,Z749⟩,⟨(R u124 Z1405 124),Z4069,(R u124 Z1405 124),(R u124 Z1405 124)⟩,Z2045,Z2563⟩,⟨⟨Z900,Z3481,Z900,Z900⟩,⟨Z1595,Z4140,Z1595,Z1595⟩,Z2198,(R u124 Z2688 124)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2753,Z141,Z141⟩,⟨(R Z945 u67 67),Z3569,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨Z1640,Z4167,Z1640,Z1640⟩,Z2232⟩,⟨⟨Z478,Z2840,Z478,Z478⟩,⟨(R u7 Z1130 7),Z3759,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1797 u67 67),Z2359⟩,⟨⟨(R u6 Z638 6),(R u57 Z2956 57),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1301,Z4022,Z1301,Z1301⟩,(R u70 Z1938 70),Z2456⟩,⟨⟨(R Z791 u72 72),Z3320,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1496,Z4091,Z1496,Z1496⟩,(R u121 Z2096 121),Z2607⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2771,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z987,Z3614,Z987,Z987⟩,Z1695,(R u124 Z2263 124)⟩,⟨⟨Z513,Z2868,Z513,Z513⟩,⟨Z1174,Z3791,Z1174,Z1174⟩,Z1827,Z2379⟩,⟨⟨(R u70 Z677 70),(R u57 Z3111 57),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1348,Z4039,Z1348,Z1348⟩,(R u7 Z1973 7),(R Z2484 u128 128)⟩,⟨⟨(R u65 Z837 65),Z3375,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1530 u93 93),Z4108,(R Z1530 u93 93),(R Z1530 u93 93)⟩,Z2142,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2796,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3652,Z1043,Z1043⟩,Z1727,Z2306⟩,⟨⟨Z552,Z2904,Z552,Z552⟩,⟨(R Z1210 u72 72),Z3833,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1849,Z2398⟩,⟨⟨(R u71 Z720 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1377,Z4056,Z1377,Z1377⟩,Z2011,(R u121 Z2522 121)⟩,⟨⟨Z878,Z3430,Z878,Z878⟩,⟨Z1569,Z4126,Z1569,Z1569⟩,Z2172,(R u124 Z2675 124)⟩⟩,⟨⟨⟨Z450,Z2815,Z450,Z450⟩,⟨(R u70 Z1093 70),Z3712,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2334⟩,⟨⟨Z575,(R u57 Z2923 57),Z575,Z575⟩,⟨(R Z1263 u93 93),Z3878,(R Z1263 u93 93),(R Z1263 u93 93)⟩,Z1892,Z2424⟩,⟨⟨Z758,(R (R (R Z3260 u123 123) u125 125) u128 128),Z758,Z758⟩,⟨(R u124 Z1410 124),Z4073,(R u124 Z1410 124),(R u124 Z1410 124)⟩,Z2054,Z2567⟩,⟨⟨Z907,Z3495,Z907,Z907⟩,⟨Z1612,Z4145,Z1612,Z1612⟩,Z2205,(R u124 Z2693 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2757,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z950 u67 67),Z3575,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1661,Z2241⟩,⟨⟨Z487,Z2845,Z487,Z487⟩,⟨(R u71 Z1146 71),Z3763,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1801,Z2363⟩,⟨⟨(R u6 Z648 6),(R u57 Z3013 57),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4026,Z1312,Z1312⟩,(R u70 Z1946 70),Z2460⟩,⟨⟨(R u1 Z800 1),Z3328,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1502 u29 29),Z4095,(R Z1502 u29 29),(R Z1502 u29 29)⟩,(R u121 Z2104 121),Z2618⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2782,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z994,Z3618,Z994,Z994⟩,Z1701,Z2267⟩,⟨⟨(R Z522 u67 67),Z2883,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R Z1184 u8 8),Z3805,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1831,Z2383⟩,⟨⟨(R u7 Z688 7),(R Z3129 u29 29),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1353,Z4043,Z1353,Z1353⟩,(R u7 Z1978 7),Z2488⟩,⟨⟨Z849,Z3382,Z849,Z849⟩,⟨Z1539,Z4113,Z1539,Z1539⟩,Z2150,Z2647⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2802,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1056 u69 69) u93 93),Z3658,(R (R Z1056 u69 69) u93 93),(R (R Z1056 u69 69) u93 93)⟩,Z1736,Z2320⟩,⟨⟨Z557,(R Z2909 u128 128),Z557,Z557⟩,⟨(R Z1215 u72 72),Z3840,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1857,Z2410⟩,⟨⟨(R u71 Z727 71),Z3211,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1383,Z4061,Z1383,Z1383⟩,Z2023,(R u121 Z2529 121)⟩,⟨⟨Z886,Z3436,Z886,Z886⟩,⟨(R Z1581 u93 93),Z4131,(R Z1581 u93 93),(R Z1581 u93 93)⟩,Z2185,Z2679⟩⟩,⟨⟨⟨Z457,Z2820,Z457,Z457⟩,⟨(R u70 Z1100 70),Z3718,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1772 u3 3),Z2340⟩,⟨⟨Z584,(R u57 Z2927 57),Z584,Z584⟩,⟨Z1277,Z3882,Z1277,Z1277⟩,(R Z1902 u69 69),Z2430⟩,⟨⟨Z769,Z3267,Z769,Z769⟩,⟨(R u124 Z1414 124),(R (R Z4078 u29 29) u93 93),(R u124 Z1414 124),(R u124 Z1414 124)⟩,(R Z2062 u72 72),Z2573⟩,⟨⟨(R Z919 u3 3),Z3510,(R Z919 u3 3),(R Z919 u3 3)⟩,⟨Z1616,Z4149,Z1616,Z1616⟩,Z2214,Z2721⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2761,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z959,Z3598,Z959,Z959⟩,(R u65 Z1676 65),Z2253⟩,⟨⟨(R Z496 u3 3),Z2850,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1153 71),Z3778,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,Z2368⟩,⟨⟨(R u70 Z661 70),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4031,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),Z2466⟩,⟨⟨(R u65 Z821 65),Z3337,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1519,Z4100,Z1519,Z1519⟩,Z2112,Z2623⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2786,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z3632,Z1001,Z1001⟩,Z1710,Z2276⟩,⟨⟨Z527,Z2888,Z527,Z527⟩,⟨Z1193,Z3825,Z1193,Z1193⟩,Z1837,Z2387⟩,⟨⟨(R u7 Z697 7),Z3179,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1365,Z4048,Z1365,Z1365⟩,(R u71 Z1994 71),(R u57 Z2497 57)⟩,⟨⟨Z860,Z3388,Z860,Z860⟩,⟨Z1544,Z4117,Z1544,Z1544⟩,Z2158,Z2653⟩⟩,⟨⟨⟨Z425,Z2806,Z425,Z425⟩,⟨(R u6 Z1071 6),Z3670,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u66 66),(R Z2326 u125 125)⟩,⟨⟨Z563,(R u57 Z2915 57),Z563,Z563⟩,⟨(R u57 Z1226 57),Z3866,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),Z2414⟩,⟨⟨Z735,Z3233,Z735,Z735⟩,⟨Z1392,Z4065,Z1392,Z1392⟩,(R Z2034 u8 8),Z2541⟩,⟨⟨(R Z895 u66 66),Z3443,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨(R Z1586 u93 93),Z4135,(R Z1586 u93 93),(R Z1586 u93 93)⟩,Z2194,Z2683⟩⟩,⟨⟨⟨Z466,Z2832,Z466,Z466⟩,⟨Z1110,Z3724,Z1110,Z1110⟩,Z1780,Z2345⟩,⟨⟨Z607,(R u121 Z2943 121),Z607,Z607⟩,⟨Z1292,Z3886,Z1292,Z1292⟩,(R u6 Z1915 6),Z2435⟩,⟨⟨Z777,Z3274,Z777,Z777⟩,⟨(R u124 Z1419 124),(R (R Z4082 u29 29) u93 93),(R u124 Z1419 124),(R u124 Z1419 124)⟩,(R u57 Z2072 57),Z2586⟩,⟨⟨Z928,Z3519,Z928,Z928⟩,⟨Z1625,Z4154,Z1625,Z1625⟩,(R Z2221 u123 123),Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z2750 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3564,Z937,Z937⟩,⟨(R Z1637 u128 128),Z4161,(R Z1637 u128 128),(R Z1637 u128 128)⟩,Z2227⟩,⟨⟨(R Z473 u66 66),Z2837,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1122 7),Z3749,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1794 u67 67),Z2356⟩,⟨⟨(R (R Z632 u69 69) u93 93),(R u57 Z2953 57),(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,⟨Z1297,Z4019,Z1297,Z1297⟩,(R u6 Z1924 6),Z2448⟩,⟨⟨(R Z787 u72 72),Z3317,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1492,(R (R Z4088 u29 29) u93 93),Z1492,Z1492⟩,(R u57 Z2081 57),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2767,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3609,Z978,Z978⟩,(R u65 Z1685 65),Z2260⟩,⟨⟨Z507,Z2857,Z507,Z507⟩,⟨Z1168,Z3786,Z1168,Z1168⟩,Z1824,Z2376⟩,⟨⟨(R u70 Z673 70),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1345,Z4036,Z1345,Z1345⟩,(R u7 Z1967 7),Z2479⟩,⟨⟨(R u65 Z832 65),Z3353,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1526,Z4105,Z1526,Z1526⟩,Z2139,Z2636⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2792,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1031,Z3644,Z1031,Z1031⟩,Z1722,Z2301⟩,⟨⟨Z549,Z2897,Z549,Z549⟩,⟨Z1202,Z3830,Z1202,Z1202⟩,Z1846,Z2393⟩,⟨⟨(R u7 Z706 7),Z3184,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1374 u123 123),Z4053,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2003 71),(R u57 Z2506 57)⟩,⟨⟨Z873,Z3424,Z873,Z873⟩,⟨Z1565,Z4123,Z1565,Z1565⟩,(R Z2168 u122 122),Z2663⟩⟩,⟨⟨⟨Z440,Z2812,Z440,Z440⟩,⟨(R u70 Z1086 70),Z3707,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2331⟩,⟨⟨Z570,(R u57 Z2920 57),Z570,Z570⟩,⟨(R u121 Z1252 121),Z3875,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,Z2420⟩,⟨⟨Z751,Z3257,Z751,Z751⟩,⟨Z1406,Z4070,Z1406,Z1406⟩,Z2048,Z2564⟩,⟨⟨Z902,Z3486,Z902,Z902⟩,⟨Z1607,Z4141,Z1607,Z1607⟩,Z2200,Z2689⟩⟩⟩,⟨⟨⟨⟨Z161,Z2754,Z161,Z161⟩,⟨(R Z947 u67 67),Z3570,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u1 Z1644 1),Z2234⟩,⟨⟨Z480,Z2841,Z480,Z480⟩,⟨(R u71 Z1139 71),Z3760,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1798 u67 67),Z2360⟩,⟨⟨(R u6 Z641 6),(R u57 Z3010 57),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,Z4023,Z1306,Z1306⟩,(R u70 Z1940 70),Z2457⟩,⟨⟨Z792,Z3321,Z792,Z792⟩,⟨Z1497,Z4092,Z1497,Z1497⟩,(R u121 Z2098 121),Z2613⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2776,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3615,Z988,Z988⟩,Z1696,Z2264⟩,⟨⟨Z516,Z2875,Z516,Z516⟩,⟨Z1176,Z3792,Z1176,Z1176⟩,Z1828,Z2380⟩,⟨⟨(R u70 Z679 70),(R u57 Z3116 57),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1349,Z4040,Z1349,Z1349⟩,(R u7 Z1974 7),(R Z2485 u128 128)⟩,⟨⟨Z840,Z3376,Z840,Z840⟩,⟨(R Z1531 u93 93),Z4109,(R Z1531 u93 93),(R Z1531 u93 93)⟩,Z2143,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2797,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R (R Z1051 u69 69) u93 93),Z3653,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1730,Z2307⟩,⟨⟨Z553,(R Z2906 u128 128),Z553,Z553⟩,⟨(R Z1212 u72 72),Z3835,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1850,Z2399⟩,⟨⟨(R u71 Z721 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1378,Z4057,Z1378,Z1378⟩,Z2016,(R u121 Z2523 121)⟩,⟨⟨Z880,Z3432,Z880,Z880⟩,⟨Z1570,Z4127,Z1570,Z1570⟩,Z2175,Z2676⟩⟩,⟨⟨⟨Z451,Z2817,Z451,Z451⟩,⟨(R u70 Z1095 70),Z3713,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2335⟩,⟨⟨Z577,(R u57 Z2924 57),Z577,Z577⟩,⟨Z1269,Z3879,Z1269,Z1269⟩,Z1895,Z2425⟩,⟨⟨(R Z760 u8 8),(R (R Z3262 u123 123) u128 128),(R Z760 u8 8),(R Z760 u8 8)⟩,⟨(R u124 Z1411 124),Z4075,(R u124 Z1411 124),(R u124 Z1411 124)⟩,(R Z2059 u72 72),Z2568⟩,⟨⟨Z909,Z3501,Z909,Z909⟩,⟨Z1613,Z4146,Z1613,Z1613⟩,Z2207,Z2696⟩⟩⟩,⟨⟨⟨⟨Z187,Z2758,Z187,Z187⟩,⟨Z951,Z3577,Z951,Z951⟩,(R u65 Z1670 65),Z2250⟩,⟨⟨Z490,Z2846,Z490,Z490⟩,⟨(R u71 Z1148 71),Z3764,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,Z2365⟩,⟨⟨(R u6 Z650 6),(R u57 Z3014 57),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1317 u122 122),Z4027,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2461⟩,⟨⟨(R u1 Z804 1),Z3331,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1505 u29 29),Z4096,(R Z1505 u29 29),(R Z1505 u29 29)⟩,(R u121 Z2106 121),Z2619⟩⟩,⟨⟨⟨Z368,Z2783,Z368,Z368⟩,⟨Z998,Z3619,Z998,Z998⟩,Z1704,(R u124 Z2268 124)⟩,⟨⟨(R Z524 u67 67),Z2884,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R Z1187 u8 8),Z3806,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1833,Z2384⟩,⟨⟨(R u7 Z691 7),Z3158,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1354,Z4044,Z1354,Z1354⟩,(R u71 Z1988 71),(R u57 Z2490 57)⟩,⟨⟨Z854,Z3384,Z854,Z854⟩,⟨Z1540,Z4114,Z1540,Z1540⟩,Z2152,Z2648⟩⟩,⟨⟨⟨Z417,Z2803,Z417,Z417⟩,⟨Z1057,Z3660,Z1057,Z1057⟩,(R Z1741 u66 66),(R Z2323 u125 125)⟩,⟨⟨Z559,(R Z2910 u128 128),Z559,Z559⟩,⟨Z1216,Z3841,Z1216,Z1216⟩,Z1860,Z2411⟩,⟨⟨(R u71 Z729 71),Z3219,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1386,Z4062,Z1386,Z1386⟩,Z2025,(R u121 Z2531 121)⟩,⟨⟨Z889,Z3437,Z889,Z889⟩,⟨(R Z1582 u93 93),Z4132,(R Z1582 u93 93),(R Z1582 u93 93)⟩,Z2188,Z2680⟩⟩,⟨⟨⟨Z459,Z2821,Z459,Z459⟩,⟨(R u70 Z1102 70),Z3719,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,Z2341⟩,⟨⟨Z587,(R u57 Z2928 57),Z587,Z587⟩,⟨Z1286,Z3883,Z1286,Z1286⟩,(R Z1903 u69 69),Z2431⟩,⟨⟨Z771,Z3268,Z771,Z771⟩,⟨Z1415,(R (R Z4079 u29 29) u93 93),Z1415,Z1415⟩,Z2064,Z2579⟩,⟨⟨(R Z921 u3 3),Z3512,(R Z921 u3 3),(R Z921 u3 3)⟩,⟨Z1618,Z4151,Z1618,Z1618⟩,(R Z2217 u123 123),Z2722⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2762,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3601,Z973,Z973⟩,(R u65 Z1679 65),Z2254⟩,⟨⟨(R Z500 u3 3),Z2853,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1155 71),Z3780,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1814,Z2369⟩,⟨⟨(R u70 Z664 70),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4032,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2468⟩,⟨⟨(R u65 Z824 65),Z3339,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1520,Z4101,Z1520,Z1520⟩,Z2117,Z2624⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2787,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1002,Z3633,Z1002,Z1002⟩,(R Z1715 u2 2),Z2277⟩,⟨⟨Z528,Z2889,Z528,Z528⟩,⟨Z1194,Z3826,Z1194,Z1194⟩,Z1839,Z2388⟩,⟨⟨(R u7 Z700 7),Z3180,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1370 u123 123),(R (R Z4049 u29 29) u93 93),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1997 71),(R u57 Z2499 57)⟩,⟨⟨Z863,Z3390,Z863,Z863⟩,⟨Z1552,Z4118,Z1552,Z1552⟩,Z2161,Z2654⟩⟩,⟨⟨⟨Z431,Z2807,Z431,Z431⟩,⟨(R u6 Z1073 6),Z3689,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1745 u66 66),(R Z2327 u125 125)⟩,⟨⟨Z565,(R u57 Z2916 57),Z565,Z565⟩,⟨(R u57 Z1231 57),Z3867,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1875 u5 5),Z2415⟩,⟨⟨Z739,Z3234,Z739,Z739⟩,⟨Z1402,Z4066,Z1402,Z1402⟩,(R Z2035 u8 8),Z2547⟩,⟨⟨(R Z896 u66 66),Z3445,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨Z1587,Z4136,Z1587,Z1587⟩,Z2195,(R u124 Z2684 124)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z2833,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1113 7),Z3733,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,Z2346⟩,⟨⟨Z610,(R u121 Z2944 121),Z610,Z610⟩,⟨Z1293,Z4015,Z1293,Z1293⟩,(R u6 Z1918 6),Z2437⟩,⟨⟨Z778,Z3278,Z778,Z778⟩,⟨(R u124 Z1420 124),(R (R Z4083 u29 29) u93 93),(R u124 Z1420 124),(R u124 Z1420 124)⟩,(R u57 Z2074 57),(R Z2588 u122 122)⟩,⟨⟨Z929,Z3521,Z929,Z929⟩,⟨Z1630,Z4156,Z1630,Z1630⟩,(R Z2222 u123 123),Z2738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1217555 ok1217555)
