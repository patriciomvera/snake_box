import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1866901 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430763) (lf 129206509478091) (lf 136904835915945)) (node (node (lf 29138736029715) (lf 13422878792) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 102762974726248130400632900) (lf 7584211053)) (node (node (lf 837756402579759250) (lf 138549740404776) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 50033349713947) (lf 16980476092)) (node (node (lf 125905692565667) (lf 139651399532616) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 6913024035) (lf 3408169))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (lf 7449485359) (lf 15906513101) (lf 130307900334251)) (node (node (lf 117110136348821) (lf 17046757502) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552530070) (lf 103367511432038939215151174) (lf 1007699)) (node (node (lf 14832345237) (lf 139650057355316) (lf 14832345237) (lf 14832345237)) (lf 139100906021045) (lf 53332555817045) (lf 8523817073)) (node (node (lf 56628003282983) (lf 14362214486) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 107598382910851810972958756) (lf 3359035))) (node (node (node (lf 1417373) (lf 12214902838) (lf 1417373) (lf 1417373)) (lf 97318457409680) (lf 14966972615) (lf 59930565189677)) (node (node (lf 118209782161559) (lf 16912449553) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119913) (lf 1777753) (lf 7852433461)) (node (node (lf 35736342749209) (lf 109963645616186) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309487) (lf 1135028616763703500) (lf 3195139)) (node (node (lf 8486285992611741450374) (lf 16643981408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118211393167559) (lf 65427854647335) (lf 3162443))) (node (node (node (lf 1319057) (lf 917509) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 5839151171) (lf 69826572574827)) (node (node (lf 6789122479188201341064) (lf 138548666662936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 119311441764553) (lf 16711876792)) (node (node (lf 12013854883) (lf 15301640256) (lf 12013854883) (lf 12013854883)) (lf 4362575905) (lf 140202699612319) (lf 3162383)) (node (node (lf 8560118005452542083208) (lf 138554169589866) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668906183) (lf 66527500755045) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 46731190542357) (lf 786439) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 119311307530389) (lf 7584194641)) (node (node (lf 1286173) (lf 12080119860) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 122610379350219) (lf 2089087)) (node (node (lf 125906229469349) (lf 125358553464916) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 15772459235) (lf 3375413))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 7822230220957885309060) (lf 12214255633) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 122610110882003) (lf 111830139851395718072385586)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 51133398294557) (lf 8523620417)) (node (node (lf 56628540203047) (lf 14630518874) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 128108474425541) (lf 3178813))) (node (node (node (lf 9961593105864873607174) (lf 13422362629) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 53331750412361) (lf 110016824881924623630434348)) (node (node (lf 7895918115861830975622) (lf 102264782405656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974297) (lf 48934106603545) (lf 8121147447)) (node (node (lf 88521290514576) (lf 12483035194) (lf 88521290514576) (lf 88521290514576)) (lf 140200551866527) (lf 1135028616360984732) (lf 3416479)) (node (node (lf 89464347826477860678582308) (lf 128658162139236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007486173379) (lf 108203214782563847118569510) (lf 3375445))) (node (node (node (lf 1812111379) (lf 16912523388) (lf 1812111379) (lf 1812111379)) (lf 93089501971846011145191444) (lf 14698586323) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 102265856147496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178115550791936065562) (lf 119311441666201) (lf 8389615723)) (node (node (lf 29139809902627) (lf 16643981376) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 1144036915530023070) (lf 3375385)) (node (node (lf 58827831894059) (lf 17046683760) (lf 58827831894059) (lf 58827831894059)) (lf 7969930299079227113608) (lf 62129454243913) (lf 3342685)))) (node (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (lf 12685025453) (lf 1053955576194228418) (lf 1049465172316979368)) (node (node (lf 99516071190675) (lf 15436144742) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091763) (lf 121510330671253) (lf 958563)) (node (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 122610245066955) (lf 17114710206)) (node (node (lf 8412526037914533249156) (lf 136353669906516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907571876035) (lf 15504007363) (lf 3506485))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 100949364644900102929465414) (lf 1071985919098699946)) (node (node (lf 30238650343447) (lf 13422362641) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 122609976631495) (lf 15168323762)) (node (node (lf 12819112095) (lf 125356540198966) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 105181121531399715726917660) (lf 8389533761)) (node (node (lf 100617059377319) (lf 14630649946) (lf 100617059377319) (lf 100617059377319)) (lf 56630151028807) (lf 128108474179749) (lf 3547567))) (node (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 114912858317001) (lf 139104127639757)) (node (node (lf 84628054252200188107210772) (lf 117657945423896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297241) (lf 48934106505241) (lf 7986798679)) (node (node (lf 3422871587) (lf 136351925076026) (lf 3422871587) (lf 3422871587)) (lf 1144019321196298414) (lf 69825498701911) (lf 3383707)) (node (node (lf 101716168335525) (lf 139653278580836) (lf 101716168335525) (lf 101716168335525)) (lf 8486430125394151096454) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 14161191059) (lf 11274616839) (lf 14161191059) (lf 14161191059)) (lf 93091568025198314593222676) (lf 14430134467) (lf 131407411994799)) (node (node (lf 50031738740763) (lf 117659019165736) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648939) (lf 136903762026649) (lf 8523833435)) (node (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (lf 14161600707) (lf 6510321745) (lf 3522841)) (node (lf 102815948431523) (lf 8560262142083443753096) (lf 62129454227529) (lf 3375461)))) (node (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 14832738507) (lf 109412288176133265261609034)) (node (node (lf 117110136283283) (lf 16643981319) (lf 117110136283283) (lf 117110136283283)) (lf 105015642841255) (lf 990909030104334484) (lf 974947)) (node (node (lf 10805813397) (lf 128654940913716) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 999920078253801626) (lf 140203706269886)) (node (node (lf 25841275035683) (lf 14362083414) (lf 25841275035683) (lf 25841275035683)) (lf 125907840344261) (lf 8634112179769926238370) (lf 3424567))) (node (node (node (lf 6198790635083801870468) (lf 1187973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688745) (lf 16040730831) (lf 62129722712141)) (node (node (lf 47832447049751) (lf 15301640209) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542185) (lf 999917878962176150) (lf 8389566565)) (node (node (lf 14966579355) (lf 136351656640566) (lf 14966579355) (lf 14966579355)) (lf 69823350956087) (lf 139103053766861) (lf 8120967233)) (node (node (lf 127005338427555) (lf 15301640288) (lf 127005338427555) (lf 127005338427555)) (lf 98530627489893313900199942) (lf 1044961022799544484) (lf 3408201))) (node (node (node (lf 139273) (lf 15301910628) (lf 139273) (lf 139273)) (lf 12148170899) (lf 6107603027) (lf 1067481769849749676)) (node (node (lf 101715094462613) (lf 126454038577176) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 53332287332377) (lf 113643491687329514818043960)) (node (node (lf 11476967587) (lf 14227767360) (lf 11476967587) (lf 11476967587)) (lf 35738356260913) (lf 52232909938719) (lf 3195149)) (node (node (lf 128105521160359) (lf 138553901154406) (lf 128105521160359) (lf 128105521160359)) (lf 99135754527523827993837576) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 12013756563) (lf 12483354682) (lf 12013756563) (lf 12013756563)) (lf 103915996995733) (lf 8043744303020015894674) (lf 140203773452463)) (node (node (lf 102815008776339) (lf 126455112319016) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 1117012018828214424) (lf 8255135803)) (node (node (lf 95119098552483) (lf 126457259802696) (lf 95119098552483) (lf 95119098552483)) (lf 8338874188302428700867) (lf 6913040483) (lf 3227941)) (node (lf 129205167055019) (lf 58829979607107) (lf 136904835916005) (lf 3506533))))) (node (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 46730922074131) (lf 14228185172) (lf 46730922074131) (lf 46730922074131)) (lf 828761849185206420) (lf 102762974726248130400632852) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 139649252048936) (lf 981871590655615122) (lf 981871590655615122)) (lf 846779546229620890) (lf 104576584825608357357961290) (lf 16980345020)) (node (node (lf 125906229436579) (lf 117661971955796) (lf 125906229436579) (lf 125906229436579)) (lf 46734412161093) (lf 7181459523) (lf 3424553))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (lf 4228243495) (lf 14832738501) (lf 130307900137643)) (node (node (lf 6641530511650192507012) (lf 10200743953) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828762948696850582) (lf 103367511432038939215151126) (lf 1007667)) (node (node (lf 14832607389) (lf 102266795671606) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 53332555816989) (lf 8523817025)) (node (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (lf 8412670170696942895236) (lf 107598678058756990325784612) (lf 3391803))) (node (node (node (lf 1679517) (lf 12483338298) (lf 1679517) (lf 1679517)) (lf 97318457376912) (lf 16040714439) (lf 68727060930661)) (node (node (lf 118209782145171) (lf 92369177608216) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 53332287348821) (lf 8523817079)) (node (node (lf 53328528793625) (lf 116560715481146) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309471) (lf 995415378645057692) (lf 3219847)) (node (node (lf 8486322024707362447494) (lf 16912449632) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 127007486189767) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 1450129) (lf 1089648) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 6107586627) (lf 62129856929871)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399019) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 12013887651) (lf 15435874368) (lf 12013887651) (lf 12013887651)) (lf 1597507) (lf 140202699579599) (lf 3211535)) (node (node (lf 8560118009301034123400) (lf 139653681234026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107132035269) (lf 57731273498697) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 129207314800843) (lf 136904835670185)) (node (node (lf 46732801155093) (lf 1106016) (lf 46732801155093) (lf 46732801155093)) (lf 93696104730989123407855654) (lf 121510330785941) (lf 111225344864161882050265136)) (node (node (lf 1946378261) (lf 109963242962996) (lf 1946378261) (lf 1946378261)) (lf 35738222026797) (lf 122610379350171) (lf 115457101795695841518534718)) (node (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 15369789635) (lf 3391797))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 1237015) (lf 12215001142) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 119311441748167) (lf 1859795)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 851282596235411612) (lf 53332555767885) (lf 8389599345)) (node (node (lf 88859811084653856798556166) (lf 125358956118106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47833655337027) (lf 128108474425509) (lf 3277117))) (node (node (node (lf 1302663) (lf 13422862408) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 62127843434569) (lf 139104127639781)) (node (node (lf 7896026205551489900678) (lf 10201071640) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297269) (lf 53332287348809) (lf 8523800679)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 1826911) (lf 3482023)) (node (node (lf 89464347826474012186542088) (lf 15301738596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023044291) (lf 128108608643271) (lf 3391829))) (node (node (node (lf 10134659219) (lf 17046741118) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337380) (lf 14295916739) (lf 61030076833871)) (node (node (lf 7969822190145161560200) (lf 11274813480) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559987) (lf 136903762043033) (lf 8389615707)) (node (node (lf 55528088969251) (lf 16912449600) (lf 55528088969251) (lf 55528088969251)) (lf 14161584323) (lf 1144036915261587614) (lf 3408153)) (node (node (lf 58827831861283) (lf 138555109113976) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 62129454243881) (lf 3162463)))) (node (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (lf 15906250925) (lf 1679437) (lf 1117020816129196200)) (node (node (lf 117108257235091) (lf 15704580202) (lf 117108257235091) (lf 117108257235091)) (lf 101717107957927) (lf 990910679573217476) (lf 958547)) (node (node (lf 10537361557) (lf 12080382004) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 122610245066907) (lf 17114579134)) (node (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747289283) (lf 15504007331) (lf 3522869))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 14027448523) (lf 1941613)) (node (node (lf 47830836387863) (lf 14362001425) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 122609976631447) (lf 8121131109)) (node (node (lf 14966595743) (lf 126456051843126) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 121510733455565) (lf 8389402689)) (node (node (lf 127005338443943) (lf 136354072559706) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 1695903) (lf 786437) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 114912791199888) (lf 139104127639725)) (node (node (lf 84628054252196339615170568) (lf 119856968712216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101716973658265) (lf 66526426882073) (lf 7986798647)) (node (node (lf 6644097059) (lf 138550948364346) (lf 6644097059) (lf 6644097059)) (lf 1144019321196298398) (lf 53332690001951) (lf 3211529)) (node (node (lf 92919941079177) (lf 128658296356966) (lf 92919941079177) (lf 92919941079177)) (lf 8486466157489704943750) (lf 1071984270166999238) (lf 3539285))) (node (node (node (lf 10403111059) (lf 11275395112) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 14430134419) (lf 140203773485263)) (node (node (lf 50031738707987) (lf 119858042454056) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648923) (lf 136903761928345) (lf 8523833403)) (node (node (lf 55528894308389) (lf 119860189937736) (lf 55528894308389) (lf 55528894308389)) (lf 15235342531) (lf 53332555735073) (lf 3408159)) (node (lf 129204227498147) (lf 1663051) (lf 62129454227497) (lf 3391845)))) (node (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (lf 8707709976289488486564) (lf 15906480331) (lf 109412288176133265261609002)) (node (node (lf 99516339658901) (lf 16644104312) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841239) (lf 990910679573102740) (lf 974931)) (node (node (lf 12684894365) (lf 12080513076) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899919622172) (lf 990912328639266970) (lf 8523849849)) (node (node (lf 30239321546787) (lf 125358687682646) (lf 30239321546787) (lf 30239321546787)) (lf 125908377215173) (lf 1876069) (lf 3473719))) (node (node (node (lf 7379382255801213173892) (lf 11274616837) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416605737) (lf 13893198023) (lf 62129722712109)) (node (node (lf 100615582834835) (lf 15435874321) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 972895731106496662) (lf 8389566549)) (node (node (lf 12819095703) (lf 138550679928886) (lf 12819095703) (lf 12819095703)) (lf 34638576148527) (lf 139103053766813) (lf 7584096321)) (node (node (lf 127005875298467) (lf 15435874400) (lf 127005875298467) (lf 127005875298467)) (lf 113812943986883) (lf 1062975421309026468) (lf 3424585))) (node (node (node (lf 401425) (lf 15435874309) (lf 401425) (lf 401425)) (lf 12550856883) (lf 5704933443) (lf 1135037413930401964)) (node (node (lf 101715094462601) (lf 128653061865496) (lf 101715094462601) (lf 101715094462601)) (lf 833265998702641304) (lf 48933972287513) (lf 136904835801273)) (node (node (lf 12013838499) (lf 14362001472) (lf 12013838499) (lf 12013838499)) (lf 4362592305) (lf 105785658228184424664121374) (lf 3244301)) (node (node (lf 128105521160357) (lf 139653412798566) (lf 128105521160357) (lf 128105521160357)) (lf 99135754527527676485877768) (lf 1071983720075411622) (lf 3473751))) (node (node (node (lf 14161240211) (lf 524295) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 1744981) (lf 1076488969238724782)) (node (node (lf 120407194820755) (lf 128654135607336) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 1794139) (lf 2072701)) (node (node (lf 99517145063587) (lf 128656283091016) (lf 99517145063587) (lf 99517145063587)) (lf 1613893) (lf 7181475939) (lf 3211559)) (node (lf 129205167022243) (lf 12175256455500821782594) (lf 128108608659657) (lf 3539301))))) (node (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 129207314784459) (lf 136904835899593)) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (lf 846776247694688404) (lf 102762974708232082422267924) (lf 7584211025)) (node (node (lf 981886983952629915) (lf 100067638165556) (lf 981886983952629915) (lf 981886983952629915)) (lf 855786745484361882) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 99517413531813) (lf 119860995244116) (lf 99517413531813) (lf 99517413531813)) (lf 55530505183301) (lf 7181459491) (lf 3457321))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 7449468967) (lf 15906480325) (lf 131407411962059)) (node (node (lf 7822122132367603810436) (lf 11274616849) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552431766) (lf 103367511405016791359471638) (lf 811091)) (node (node (lf 1302559) (lf 12214337590) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 51133398294605) (lf 8523751521)) (node (node (lf 56628003266595) (lf 138552827412566) (lf 56628003266595) (lf 56628003266595)) (lf 8412670172895966150788) (lf 107598678076773038304034852) (lf 3440955))) (node (node (node (lf 1679533) (lf 524293) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 16040845519) (lf 62129722662989)) (node (node (lf 118209782210711) (lf 98966247473176) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023593) (lf 48934106603593) (lf 8121147495)) (node (node (lf 53330676293663) (lf 117660227125306) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866551) (lf 1135028616763703452) (lf 3227907)) (node (node (lf 8486322024707295297670) (lf 17046683744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023060679) (lf 108203214782563847118798886) (lf 3539279))) (node (node (node (lf 1712273) (lf 16643981317) (lf 1712273) (lf 1712273)) (lf 6863008549520194945170) (lf 6107586579) (lf 62129856929839)) (node (node (lf 7969822190145161576596) (lf 98967321215016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550665770) (lf 119311441764505) (lf 136904768684216)) (node (node (lf 8338730055520019054755) (lf 15704342592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5033730115) (lf 140202699579551) (lf 3244303)) (node (node (lf 8560118009301034107016) (lf 16643981424) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668906181) (lf 57731273498665) (lf 3440987)))) (node (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 129207314768067) (lf 1117020816129425608)) (node (node (lf 46732801187861) (lf 15301927012) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730989123407855638) (lf 121510599237829) (lf 974965)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 121510733439131) (lf 140203773386943)) (node (node (lf 6641602578041397330052) (lf 128657088397396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 112713432342723) (lf 15369789603) (lf 3424565))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 30238247673875) (lf 524305) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813353) (lf 119311441748119) (lf 1859763)) (node (node (lf 86441664369572614550798358) (lf 119858981978166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135011022429913260) (lf 68725987057749) (lf 8389599297)) (node (node (lf 100616656707747) (lf 126458467762266) (lf 100616656707747) (lf 100616656707747)) (lf 56629748359235) (lf 130307766132933) (lf 3244351))) (node (node (node (lf 1433735) (lf 14228168788) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 7896026205551422750854) (lf 109961363914776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 66526963769431) (lf 8523800663)) (node (node (lf 2617548835) (lf 128655343566906) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 53332690034775) (lf 3514795)) (node (node (lf 89464347826477860678582280) (lf 136354743648356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023109831) (lf 131407277777095) (lf 3424597))) (node (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593337364) (lf 14295916691) (lf 61030076833839)) (node (node (lf 1269787) (lf 109962437656616) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 136903762026697) (lf 8389615675)) (node (node (lf 55528894275619) (lf 17046683712) (lf 55528894275619) (lf 55528894275619)) (lf 15235326147) (lf 6510338129) (lf 3424537)) (node (node (lf 102816082665643) (lf 139654620758136) (lf 102816082665643) (lf 102816082665643)) (lf 8560262138234951729288) (lf 57731273269289) (lf 3440993)))) (node (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (lf 12684992677) (lf 5436448843) (lf 1117020815994978472)) (node (node (lf 99516339626131) (lf 917511) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 990910679573217428) (lf 958515)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 999920078253867210) (lf 140203706269886)) (node (node (lf 8412526040113757855876) (lf 139652204838996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125907840311491) (lf 15772442819) (lf 3359031))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 14027448519) (lf 62129722712165)) (node (node (lf 47832447000599) (lf 786449) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 122609976533143) (lf 8121131093)) (node (node (lf 10671579287) (lf 128655075131446) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 139103053766869) (lf 8121098337)) (node (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (lf 56630687883331) (lf 1062977070778040516) (lf 3211591))) (node (node (node (lf 1695919) (lf 1089632) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 1728595) (lf 139104127590605)) (node (node (lf 84628054252200188107210760) (lf 10201333784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280873) (lf 53332287332425) (lf 7986667575)) (node (node (lf 87650737709102135901454371) (lf 139650460008506) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196232862) (lf 52232909938767) (lf 3227913)) (node (node (lf 128104447402149) (lf 15435956326) (lf 128104447402149) (lf 128104447402149)) (lf 1646665) (lf 1071984270166999206) (lf 3359063))) (node (node (node (lf 12013723795) (lf 12214255623) (lf 12013723795) (lf 12013723795)) (lf 101716973740181) (lf 14698569923) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 11275075624) (lf 102814874558611) (lf 102814874558611)) (lf 103916399583387) (lf 977398781112287384) (lf 8255266907)) (node (node (lf 55528894341157) (lf 13422559304) (lf 55528894341157) (lf 55528894341157)) (lf 14161633475) (lf 106389051217826615441096736) (lf 3359011)) (node (lf 129205167038635) (lf 58829979623499) (lf 57731139051561) (lf 3424613)))) (node (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 14027432133) (lf 131407546245323)) (node (node (lf 117108525703317) (lf 16912449543) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 1761367) (lf 974899)) (node (node (lf 14832378013) (lf 136351522422836) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 999919527894007962) (lf 8523849841)) (node (node (lf 56627600613411) (lf 126458199326806) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 107598678076773038304280644) (lf 3506487))) (node (node (node (lf 7379454313395251101828) (lf 11275378728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 14966972619) (lf 68726792478821)) (node (node (lf 118207768879251) (lf 917521) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 999917878962077846) (lf 7852564565)) (node (node (lf 14966579351) (lf 139650191573046) (lf 14966579351) (lf 14966579351)) (lf 34638576148511) (lf 139103053717709) (lf 3162371)) (node (node (lf 127005875364007) (lf 15704342624) (lf 127005875364007) (lf 127005875364007)) (lf 118210990497987) (lf 1062977070777794724) (lf 3457353))) (node (node (node (lf 663569) (lf 15436128358) (lf 663569) (lf 663569)) (lf 12282388643) (lf 5704933395) (lf 1957999)) (node (node (lf 119309428007063) (lf 10201464856) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424628641944) (lf 53332287234073) (lf 16712007896)) (node (node (lf 15235063971) (lf 14630469696) (lf 15235063971) (lf 15235063971)) (lf 4362592289) (lf 140202699612375) (lf 3260685)) (node (node (lf 6789194545579406164104) (lf 15704391786) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485861384) (lf 1908841) (lf 3490135))) (node (node (node (lf 7748434236364146507923) (lf 1105984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 51132995510293) (lf 1144045712696787118)) (node (node (lf 120409073901723) (lf 11275206696) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221098) (lf 51133398212635) (lf 139104127525053)) (node (node (lf 125905424130211) (lf 13422690376) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692867) (lf 7181492323) (lf 3227943)) (node (lf 837765199746654370) (lf 12175328513094859710530) (lf 128108608659625) (lf 3359079))))) (node (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 29139004497941) (lf 14630838362) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 119311307530437) (lf 7584210993)) (node (node (lf 981886983818403986) (lf 102266661453876) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 122610379350227) (lf 139104060407996)) (node (node (lf 125905692598437) (lf 14227865684) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 15504023779) (lf 3522857))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (lf 11879702695) (lf 15906611405) (lf 131407411962027)) (node (node (lf 7822230220957683957892) (lf 12080021521) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 103367511432038939215052822) (lf 811059)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 68725718605909) (lf 8523751489)) (node (node (lf 56628540137507) (lf 139652339056726) (lf 56628540137507) (lf 56628540137507)) (lf 8412670172896167501956) (lf 130307766132963) (lf 3506491))) (node (node (node (lf 918828892453732484) (lf 1089600) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691421747) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 66526426882133) (lf 8121147479)) (node (node (lf 53330676293657) (lf 119859250413626) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 1135028616763637916) (lf 3326211)) (node (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (lf 118211393151171) (lf 108203214755541699262988326) (lf 3211601))) (node (node (node (lf 1204243) (lf 16644087928) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14430150867) (lf 69826572574823)) (node (node (lf 7969822186296669536392) (lf 100066832859176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 8523849851)) (node (node (lf 1351717) (lf 917568) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 1004422578034032798) (lf 3178773)) (node (node (lf 58827831877675) (lf 16912449648) (lf 58827831877675) (lf 58827831877675)) (lf 128106595131529) (lf 66528037642343) (lf 3490139)))) (node (node (node (node (lf 873787397950718084) (lf 3457387) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 981897982156300482) (lf 1117020816129425576)) (node (node (lf 83417800140907063963435012) (lf 15435874311) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 93696104703966975552176150) (lf 121510599237781) (lf 1007733)) (node (node (lf 6241361941) (lf 117659824472116) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 121510733373595) (lf 17114710238)) (node (node (lf 8412490009117514285188) (lf 14227996756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111478853827) (lf 15772475619) (lf 3473717))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 47830433718291) (lf 1187904) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 122610110881991) (lf 1728691)) (node (node (lf 10805829783) (lf 12214599734) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913244) (lf 53332555767837) (lf 8389533793)) (node (node (lf 127004935774371) (lf 128657491050586) (lf 127004935774371) (lf 127004935774371)) (lf 47834058006599) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 1695879) (lf 14362386518) (lf 1695879) (lf 1695879)) (lf 3959873587) (lf 101553901283135817486237712) (lf 130307900350637)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 53332287348761) (lf 8523800631)) (node (node (lf 2885984291) (lf 12483166266) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 69825498701915) (lf 3547567)) (node (node (lf 89464347826477860678565896) (lf 138553766936676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7896134315035445444742) (lf 131407277777063) (lf 3473749))) (node (node (node (lf 12013707411) (lf 10200743943) (lf 12013707411) (lf 12013707411)) (lf 93091568007182266614972436) (lf 14698602707) (lf 140203773485287)) (node (node (lf 50031738724379) (lf 116559507521576) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 119311307448473) (lf 8523833451)) (node (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (lf 13624729795) (lf 6510338081) (lf 3490073)) (node (node (lf 129204361732267) (lf 139654889193596) (lf 129204361732267) (lf 129204361732267)) (lf 8560262142083443769480) (lf 66528037642341) (lf 3514795)))) (node (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (lf 15906218149) (lf 13758980293) (lf 1925227)) (node (node (lf 117108525670547) (lf 1106032) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091735) (lf 972894631594852500) (lf 1007735)) (node (node (lf 14832345243) (lf 126455917625396) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 999920078253867162) (lf 140203706269886)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 15772442787) (lf 3408183))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 14966989007) (lf 68727060930667)) (node (node (lf 47832446984211) (lf 1187936) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 999917878962176198) (lf 8121131061)) (node (node (lf 12819095707) (lf 12214730806) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 121510733455517) (lf 8121098305)) (node (node (lf 100617059360931) (lf 139652607492186) (lf 100617059360931) (lf 100617059360931)) (lf 56630687948871) (lf 1062977070778040484) (lf 3375433))) (node (node (node (lf 927837191354318982) (lf 15301640197) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 5839167571) (lf 139104127590573)) (node (node (lf 84628054252200188107194376) (lf 125354526933016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280857) (lf 66526963769429) (lf 2039929)) (node (node (lf 11208532131) (lf 13422362688) (lf 11208532131) (lf 11208532131)) (lf 1144019320927797406) (lf 69825364451415) (lf 3178765)) (node (node (lf 101716168335497) (lf 136354877866086) (lf 101716168335497) (lf 101716168335497)) (lf 99135754527527676485877828) (lf 1044962122311188646) (lf 3408215))) (node (node (node (lf 14161207443) (lf 12214919222) (lf 14161207443) (lf 14161207443)) (lf 103915996995749) (lf 14698569875) (lf 140203773452495)) (node (node (lf 120409073885339) (lf 125355600674856) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 1117012018962432152) (lf 8255266875)) (node (node (lf 88255274378863047984037892) (lf 125357748158536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15235375299) (lf 1859683) (lf 3457315)) (node (lf 102816082649251) (lf 58829979639883) (lf 62129453998121) (lf 3457381)))) (node (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (lf 3288719403) (lf 14832771277) (lf 131407546245291)) (node (node (lf 117110136316053) (lf 16912539772) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552530086) (lf 65426780905495) (lf 1007715)) (node (node (lf 12684861589) (lf 138550545711156) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 1810525) (lf 8523849793)) (node (node (lf 30239724216359) (lf 128657222615126) (lf 30239724216359) (lf 30239724216359)) (lf 7822338331541218279556) (lf 107598678076773038304280612) (lf 3522871))) (node (node (node (lf 9887797121271134814212) (lf 12080021509) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 16040714443) (lf 59930565189709)) (node (node (lf 100615985504407) (lf 1187952) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 999917328870719638) (lf 7852564533)) (node (node (lf 14966841503) (lf 12482773050) (lf 14966841503) (lf 14966841503)) (lf 96114251527134608856825886) (lf 139103053717661) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 917600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007083520195) (lf 1892455) (lf 3490121))) (node (node (node (lf 1187977) (lf 15704563818) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 6107619411) (lf 62129856929895)) (node (node (lf 101715094446217) (lf 136349643374616) (lf 101715094446217) (lf 101715094446217)) (lf 1116994424494424216) (lf 66526963769369) (lf 16712007864)) (node (node (lf 11476983971) (lf 786496) (lf 11476983971) (lf 11476983971)) (lf 4362575921) (lf 140202699612367) (lf 3326221)) (node (node (lf 8560081976655523119240) (lf 136355146301546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595147973) (lf 62129454243941) (lf 3539287))) (node (node (node (lf 1220629) (lf 13422362631) (lf 1220629) (lf 1220629)) (lf 846777897163571364) (lf 64327135043605) (lf 1144045712428351662)) (node (node (lf 120409073868947) (lf 136350717116456) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221082) (lf 52232909840411) (lf 16980476124)) (node (node (lf 99517413499043) (lf 138551887888456) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715075) (lf 6913024067) (lf 3375401)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 136904835915977) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p1866901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c15a8a32829b0ccc37589c30de227140a682b58a3e1c0a0a6c633130e10ac4dc89990d3e1a5c347870f0a9611042f78a1d1382131c0a682b50db20e04416859d14631d2c3fb4a1d93721a7c3478855143a28c4305859f11ea063c0b98285122528de215833313321abc355869f0d1e0d8c2358371130e1c0c387851f0242152c0a685ef143a28c42ce859f070e059c4ba82850c16244c0b988f494631a8c34b87f10fee1d443a587950f9e28cc4ba860b146223d446a82b1146b02d41464a338d421a3c1c384c5090128c6351869709e617fc30586e1137623d41548a2d83460a2a50ec6a30d421a5c2e986dd0dbe26ec26082a9143a1fc43a887950faa0a3425080b5076623542798974943b1304350869f0d2e1a3c2ce859f070e059c4ba828509e6244c46a80b50116128c2418827945a1f522f7c5dd0bbe174c4dd414d93321a8c34f86970d1e22d444488531382131c2f782b50db2209c41487510e921e543f9828d0516167c05b80b9032e053400085db0e8228744dd4a1990aa222c20081fb0812100c4d48a0d0de2271417d8710941b2154445840103f6102420189a90dd6270c1788a32881310040fc81f5116e222c42a84091432271437386f1138626a407e80ff01ee015c5068a05008e18a429c84450a292866204840103f207d445b888b10aa28c44e186eb135203f407f80f70e7a286450680470a2a109c3144a3185e21c0c20488b710aa045c50282f10e0128be1d98974881328bc204851d13521bc438789c4945f100417884090a3a26a43758a3313851026178840103f207ec0fa840913521bc437589c5138628c45178a338c3e1c02518c6210e0128be3888a0f85ee1ac2204c8b71116215428d873d138a1b9c4e184090a76011a178c40103f207ec45b888b10aa0bd450789c505e2270c37589a90806147439ec5610abe015a178ca0f138a100417682f1060e07ec0fa88b710aa0c941908a29008e257c39e86b10c4e1c4250fc58f0d611cf62098913116e222c42a86ab13e218a44cc865d143219bc09289bf13761bfc389851f0a7a108c2a5813d130e28c439e87638e6e270239eca1f12261a8434f86970d1e21544448853145626e451789750ec61e243c887510e9a1ff43a187d10b8a0ed40cb82a7125e069c0d481a30e7a23d4000860b010a1b74260848294630aa415582a1125d28be350868f07660e1c2628743090228b63a887c8945716ec2da86070319287e2ee85df0b6a26e23b1c6a30d1e09ac1368167011616ec46a89b909e605cc37082d911e91d0e350869f0d2e28aa39ec6a30d421a7c34b868f116a222439e87410e7e1d0c3ab876300920edc50f826b0f121d44515c7d50ffa12842e184c1144f177436e4a1f8d461a7c34b868f116a214c0b385bb1372177c0ba85c3007e1ff404687510f1209b250ec743035227d2504c00102ea2822507c40105ea07ec0fa88b71116215437386f1138626a41928047081314e428d840388ee11d40074401916e215450784030d561ab418184010812271437386f1138626a419283230a36285629c80468813100450784030d5a0c0c18286ab116e222c42a8349068e286402b862d1452270c37589a90abe1472200ca0f08061ab41818305116e222c42a8a1d138a0d241a380570802102c5134403941e22dc4458855142a27145158a190c62100c181830104c2098c204800e8807222c45b8a15138a28ac50c86310c56283c42a8a290806270c37589a90816015c1a38a1f060928ae50a89c5141e22dc445885506920c0418286af04c2098c00784030c5e28a44e186eb1352158428e4a29864a2812201c8b710aa10342018a2793521bac4e183250646011a50aca0f116e222c42a86e70de2270c4d48a15081a28741818a1f84c2098c0074a1d8dce270c1928a1e942b18bc50283250a760c0c357851a941f22dc4458855141e045450a80fd01fe28345108a19138a1b9c50f89c3140a2872510c62b0c62086420d8046942b283c08a88b710aa26a451086eb1429283e45b8855141e03fc07a89a90dd6270c512ca050e01288e4af8737137d283e42a888b141a288c13082f9001e283c4d48a250de204e450dc7131389283e45b888b10aa03f407b8a0f081a281431889c30dce286a511c8551116283445b82fd026e288c3158631083610240078a2501ee102c0238057042e08cc0b24a259352040c37581170e06270a204c8b71116103420489a900ae1bc41a389c4944704dc45b888b10aa08dc02b8673087e271450e86e70de2270c4d480f7140928864d486eb1386287445b8855022a0c8c023841913521bac37f89c2943f22dc42a86e70de2270c4d48323080a011a50ec8b711162154317862d0b2a165c00780ff01f226a43788a1b938a286633a867300ad285e3b18759807e1d0c3ac4a15940a270a509c65f0b89284639e8000941f1654206862e941b16542cb800e94170004504c03f0e7a20bc3ab4a07906a1e52502c6530ca2011a501c40b0abe1452500c6ad0bc127fe1e284b693fb0e1c4ba49fb8da2170a4fcc27f122527de024874110621d8a4fac763009127ce1b683690c5127c62388473001d179e06084ba8bc306d42eb44d789ae27344eb85df13c9135e26b89c70bce272a26bc5e10bde2752263c9f1098e260c2668986898f135c263899893e326444d184c31381) (q (ReplayFast.packedGroup 6 0x2b061c38abf8b3a2af63fb84809577079c0f585050a0603bc07983f907ea282a55cc7a10b3d1f0641787c0865f0da420b83a4865b0cbc020832c956f11a428b4ab5836a078a559c421083a16d2558c809081d2abe211839e955b108c1d24aa5954a2aac47685f312ed2aae2fb85f111ed2a9655289ca9553161c2dc4aa7857e00cc06b4aa592fa17d447e4a158a76285254dc3c30ba51e2e54d878a94c713945314aa3835a0a8a3dec8170f792a860dd82a290531f2c4144a9f842a011a54ec2d70dbd2a6e4198780953320d43f847d990561f6254bc82709411f5641a87d4952b0b5c3704a9389d61b82548c23f039d2a3e51c87f0951b0ecc2e14a8b8b121ac23f5c82f0fd51ff63fe88350f6d2a2615486e0950f0d9c1e8478781fe0c123a7c74f0f0d1e0e4158782950b294c50d4a838af2170a2d2c5790b8d16862d086910b49216e12d834505fd20fe00b801500221b8453286dd059e20fc2ee85ff0c0a20ec422886110b6215c11f86bf0af2073c2d18a818fe61e0253fc563143929f61e285d294f729dc3b54a798466015a539ca7310891ea63d4831a94ef20cc3c54a758f721fce41987f28eff281c3bf476f8fde1dba524c60b149129ce429873b10c129be00b801314dd29c61ce804694df115c242478584a60b2c150474b8e961e12536c6a90f1220d440c4a6b8cae011a534c4e30dc5299e27186e094cb0b2c3704a6388ce12ea530c4e70db9297e3008a5a94bb281c3c44a5b85aa1b7a3a4c7490ffd296616786de94af09bc3c9c74f0f25295612982c705451d363a687d094a712143fbc7f7102e1f3a528c26f149f1f44526c7ef0f21292e3dc87cb90661f2a524c2d50dc51e86518878e8efb157425f4271904a1df2134c2690d2a09c23a8c7510f41291e2fc86dc8f7f1d343df4a458c961c02217c3b7094210bc2e14a43878a175a520c4ed147f181436e44e188ce138425d4a3d84a60b2c1514a3b848e0ab40d1826f0b8e1e2451cc8350ff928be211804694371af41c385a2941b15e42cf49f18dea11643544809883227c23b1c46709c612e23a1c5b90b6e10941cf42f388860bca39ec6790886015a38ac1fb0c611a862bd86350c3510260d786010bad100e41a880885e708dc02b414d829a26f437489c308061c0c35082f3080605344de86ef138a1ba44e186f5135222dc4458855064a0c8c02387150a320ffc20487188e2b05344de86a105e61bbc4e282ef0e291a860a689bd0dea26a437789c5111622dc39e834705e61c42289c65f13750bce201814d137a1ba44e186f5135222dc42a8703064a0c8c02386ff0836144c35782f30a35144e0a689bd0dde271444588b70dea26a43b1873d0cf226ec4df86e91386100c38682310e060c9442a8323008e1bfc32a89b90bbe109431983211226257c183855d133208d42b0854b0cba0c1407f85131446270450d892f055628dc47a8a0d0ea21f543a186a1145d2836351869f0d1e1e243f8826d0b3a01fc24c898708fa283251bc2ab0bbe1a7c34b823f034605cc2e281c914671ff441a877e94370a9c14f82d101911a8635086970c161b7436f84c109e60b3c25188d5016a24ba3b1c403029a26f437789c50dd2270c37a89a9116e222c3b18409087e1464177870293e3106c37f4763829a26f43778a1a880705344de86ef138a1ba44e186f5135222dc44588550a7214ec023832308061024389873d0a1614360f6830088130d241a380568807100c131888b10aa098400786af029a26f437a89a90dde27142af84070a3a0be43894403829a26f437489c30dea26a429c88b710aa14ec02383230806100417e4403881205344de86e913861bd44d48539116e215429d804706461bbc4e2888b06920d141a3895f00ae24bc39e84030606143407f83330dde2714445885513e2003c3b189bb143b19dc387476393f226e44df85df0ec527e62c686b08ec726fc31a842b0dd2270c37a89a90a7222dc42a853b008e14d44c3851f0dde2714351869f0d2e1a3c387865d088626fc3808763042e0e044fc859d0fe21d443ca87fd051a170c05583b5097e26624f8c42b06661ba44e186f5135214e445b88550a76011c29a89870a3e1bbc4e283630e1e197433b8443137626fc3b1c7010c66195c10b89b90bbe27e44f8876293f30aa415589f893e31a8c34b88b51112214c4f881a311ea28343a88795051a02ac25f8999143302e405b81a6941b1a8434f868f0f921fc42ce838712ea182c36e86df098213cc16a848313ef2354045891293e31a8c34f869710070a2c2e286238f3617be40b8802834f069c0d4850f93ee0002201c1f105f6100c28e4409829a26f437489c30dea26a429c88b710aa14ec02383230a1e0c0c200c20d0e010bc621f870e829b0bc44e18401029a188c0fa88b710aa1024192804708321bfa204c401029a188c178870113850bc60a6840103f207ec0fa88b71116215437386eb138a26a4206840b080a100c0078057008e0bc407f82630692048c17f42f1829a10040fc81fb116e222c42a86e70dd627144d4840d0e7a003c15ac0ff0a2d053620081f903f607d434f868f116e222c42a82f108121aac35789f1080626644d486f10dd627144e18a0d0c5218cc502864b137226fc50c82ff06920d1402b892f12be28dc007807108da261c0a68975070e17c42ce87f70e96) (ReplayFast.packedGroup 6 0x209642688349047211c4194821908220aa40fc8691049207642a88229037219c410481990d6207a40bc85f1039204e425881a8fdf217440c47e790b2205a3d7c83d1025015e42187ee807b21443f3402990721eba00cc019005100ee00c803c8073006401c4037803200ea010c059004100d602c80368043008401a4037804200da003c00700ad001600280568007000c02b400f912e003a436c885001d20d6441800e906721f4007482b90ee003a412c89f001d208e445800e9043226c007481f9142003a40ec893001d206e440800e903322440074817911a003a409c873001d1fbe43c800e8fcf221c00747af90da003a026c04d001d012e025800e805f00bc007402d805a003a014c029001d013e027800e805700ac007403f8f5e00fa000c7af00011d1e40987468e8b20943a24779904a1de23aac8250ea91dd641587748fc720cc40d47e190661f8a3d1c8330f451dce41a87728ebb20d43ae47b1906a1f823b8c7b10ee11f763f787e68f8b1fbc3ee4155902e0552354c8230d511dde41086a88eeb2074354477390321aa23afc81f0d5110c63e2843082ab1ddc0aa475d8eea0552096c773025900fe3af803e8eb71d6c01f47478eba00fa000c74700011d163a280008e2b165c38a4a198da6286255dc6f71575292e35e8a4a93e315ec4f84a3b8da628ea57ac5f515f92b0635f8b4a955f1af45a14a8f8af22a3a556c5e3158110be368842e834f00940d3407b80f201ea54cc00716692a1e35e8af48e7b09745b9463f8bca2a62229c6bd0c7d113e017873c82ef00540bb41ab804a06aa1dcc02707710e2e00b838a8813164c2044035802200d21e9c05d089d00de0088036811f004c04743d18c0a2df21e7c02f150d007e00f8aae8747007c556439f805e0f4a179c02f079d090e01783d08147007c1d1403d805200f2032c06508a5006e00d80a2814b006c05240a78036029a031c063048500e60148038807700a401d4241805e0bca063c02b018d032601580c8819700ac06541c3805a070a0dfc02d037d033601580cc832b007c1cf40a9803602a20a4c0630481007600e819480c301840a441c5805a07120e0c02d03810e9600f83a48743007c1d043a7803e0e9a0c9c01d0325063e00e818e832300740c8418d803a06325a4c41716910cbe00f832e972b181c3714b9384b62dd25c8c40b0a292e3e205862e971b0f342ed44478816111a407c817101d1e36415878c901720cc4054b8b822e0bfa3b0c13905fd01263b08048971308340ff4b1387662c4a5c3c2470daa02d4157828f15f6129a3a0c74100012e160ff82fc9707182c5be4b8183f60bf25bfc3bd09752df627386e296f711bc3584b798c0e1b7a5bbc45f13092c2e1cc85b494430c1417e8115144101ee03d8b0a96eb06d414f4b7383760a9a5b8c043008219625b7c4690a6a1c0c55b8b258a2a086408a8809008d0d4e34a86930d1a02d45928b6e86a30d4c028835095b7164c56d4b6f816a13442524b6d8a7e14f40234b6b808601141954b69898622fa5b3c28304fe047c05247438e86007c2dc4ac18af22b025b2c2b116c7093c19a828a957f116426a8abe9037206c35448038afa200a53cc02d14f12bb626a845915d92d861a6871296bf0924123892296bb1b0435f898896b7119c271849493e30e1c4f8859d1462207a5acc34d0aca1c4a5a5c17316962a625abc89b00ad2d5609d84be96a7002c0068b2a96a3145c28c837508212d3e2bc857b13a52d3608a851a905f2a040e547498d521d242e14761905e1d825a5c7a104d52d261b48410951f170c547859c95ef1aa457b84a0968f006c00f8498968b09241354b4389021fdc2d14b2f8da22cba525c5df070e0f5c52584809683091c51a4b3f8bbe16723e6c82b0f992cf612d86b08feb20ac3fa476d90561db23ddc82b0f752cee04c82808f3f1ec43cf4b3980f2040259bc58716612cd600583cb018e12fa599c66f0e1d2cc612986b0965f12842e18b2d8bde1f6a595c2650d612ca62fc85d4964f119c25b4a4d8b0e06242fe85b88fa31f44526826c963b18d458e4b2595f60a32591c009001a11e2590ca070f912c7e1838700963b15ec2cf4a19851a286414547658eca012258dc25505fd2c6604f80ea962f0b440744b158cbe2c4e2be85c29623091c1354b0d80fe2c32587c3330cba1c42586c37b092d2c2e57c86b095331afc0b98a0c8f2b2a643ca4b0989d62a52583c5f90cfd2c1651c87c89607022c1374b018346171257fc1a30d5217143a4c74910351e664158798900320ac4004afd8d7a05cc13587a114352bee3ee87ef0f392be6004800b0b312bde3eb883310352bd6368845707660e1c250882709012a5e54b8ade95df1b545774af3847e0732418c831116d2bc63608aca95df02d42514ae795ce09b2576c38709012bae183826a917f115c2404831906222fa574c2cf15692b9e3ea878895cb11dc0804ae38cba1c3a570c2cf05452b7e22b848295bb06ec2ed4adb8376175a56cc5990d612b5e127828c95ab0b2c129827e8cd319a42e243d986fe0eac1ec4ad3866a0a32568c1a30b8d18fe2bd863f07121672567c795106a1da2418c73b115d1d064188740942f285c0244acd810e09b23abc757007d2b2e22b8ac98116120a563c3870b392846529859c8e7f1cfc5084ac587661282561c08b04d9))) (q (q (ReplayFast.packedGroup 6 0x2b9c5774c718daa28d2637c0eb01ce04bc0304c6d87da30541f84855870e05cc55747af83461eba14cc2990bb5211e42a884698d7182c3714c6987120e045054c678986115c5778827115d31962be8b2e98c710f428d4c61826e0d3a431c73b001d215642a873b10c504ce0998060958b1b4456249fb8cbe27ea62fc64f0c9a011a62ecb2d0b8d1ff63fe83da98b70dc421a839e98b30c9c1948046945f1c0437f8327065228ba54fc7010dfe16dc0918a9e98af1e7c3544c55968e14d438186ff06460c94212804698a7115c264808b0fa21212628c1170605313e17f820b06093136398896c97132c6c181822f17112c760c485b691731afc2bd88b91639312e1a282fc9893053437c8948988f1af41c38459188b22e42ce48b7916e0014001881c941305b45044c4385960a7a620c26d187f293c2414461826a031a111c28d04460a3a1d5c4610756129261ec1b5059e078261dc081049a09b2538c495092e048c5384a138afa284a560c6ad158130e60028007005530de25d8441079d30d63d08bfa986711642824c318ee21f7a617c74d0eed2b0e15d8ac2865708641954c2d87be0d9c1d04c2b8be62c760b98b1c94d7293c24248b994621d7a02dc65514d5009e02d81731171008e0138023094930a62be87e29803161c6004c0384ba300a613c39b0b6906762c0819d0b8930961b48c23882e0e8260bc7550eb50f5e60b83d6984311a429a8494983f13cc4264c1d882e146a60dc5b70b7618140ca4c19857e2b0a60bc7d50f6d1ed622b84a087731ed41dc485989e6216258bc0c109d62c5a4ffc4e713fd305621a80649827228428d4c1189da2fca607c5bb181b210c3174c0788ee097c35845238a46301a605c25d1813165c3584c0781de1412602c13900f9300e0db829e980317ec53e4bff8c961c12566c24906222b32224c449075e0f6a5fec0c105412fee2bc85e50b452fe600287ae97ef001440d4bf5873616f25f9c39b09252fc61cb849288bb1174042848297df17bc3af4bc98a3e0c1c38146618e061c0432b8a148ae726fc33089bc88b72f24457845b08ba1d02112c7910ede1d343c787bd1462022c26c8033070e0894553857307b92fb62c485b697d7057c0fe4be98eaa067401081ca947f13cc51f4be788ae269a5f2c7d115bd2f8e3b987f10b3d2f862758ba897bf13a41e284ba97bb06ec1e68bcc80b7016402d81ce844b0e1c2fa84810d4a286a110c221044a07225edc4e70f652f662bd899e97af0c3c0b78b4497ab13cc3d94bd389ce0fc25e8c45709452f3e046826c979b001c001802c9797162432785ba96df00cc1ee44f7879613da5a6c1730b412c9638186ff164a145a5a3c5350e061bfc10c8469168e2dbc5a6864b0caa011c08a811f0a36126421e8b48969b14d438186ff043211a45a38b6f169a047c02388090a3601b44504b4d843211a429a8b47092a126427684250742011c1b48b4c8ccf17e44dd8667137d2f26297852b0eb129460458a51115d2f1e22d845d0e7d2b264b085f912c522be26c8ac89023211c45789650e021c0c29f8a048c93192401f8810978b138c36e4b0d8fe629dc2d18b0d04dd2f0e06084b8978306840ce850e977f16e42da821703191f9632587e516da1bfa334c1a30cd12ef64ee844d12f51f9632b85890e02085410585bb0c5618bc1cb843f15611e963d287e515760b925ddc5890c961bfc38085b508462ee60918542976f00340ab8742976b2ed44c384c512e92ed626184cb12dd2ece1d98b2e9763110c1794baf8b0e17e42e94bad88d60e5c1bc4bab89e22ea616886e0974f03cc50547b38bfe1b721c5c9b9133615344d54001871600043d94ba58f62100c5d1cabb0c352e8616886de973f20241bc842508461bfa5cec51f173718cc37f49858a560e2424047c38e8a1f0a162c9110a9a243a160c987130a15344c142bd85820b1415e88e4858323ac160890890a30c24428455797362e744d4855713312e762a78551132d2e6e4e289a70a9a26da5ccc24f051507be0f7862c972f158c2b2800696fb23ac2f98966944307ec5104b7390361cb44114b4b873a16ea5a1c231046a059259ac1b90bb52bf602a843d158318c442581fc955b1bb4374894c953300bc01584ba950f04f406546698afa1b2c334489f913e278c31e89d093e3197c30c48a18272040244fc9e31126274244dcb4f0c7a167244bc8170fce224e2bd859c8c6f18dc4ee863d13952246226803307b522362cb888b84ae1ac2443c6ed0dce2552442c46b0b2a1ac2441c13d0191220657d828e90ef0e3c1f444cd899a21da289c5910ba5017e28989bc8077017c01d4155849e15ec0cd816b03d60a3c0aa879a8c87190c47382b31185190e16182b1118d18de31b86431391134e46980b512591336266899909a623520b1c00d02c6103c318487d892e0484249487984b211b435846eb81860a8226fc6eb0dda251a266c4cd09be234242fc00904b2217a43bc9c11346133c46f487380860402436c02f005a176a435c9391036057c14f484382b2210a434c8c505a22412433c5df11f1217e04c885d85060a0410a818e90b317fc371485184920ae40b9826a909f13b4426c6050dc5212e314820d0c61210e104818c90831af44f8483d8bca2b0241cc6bd155920d62388a9890671314543400f90c6003a415c84f10d9) (ReplayFast.packedGroup 6 0x28626a7c34b1a9d35462b186730e1d353e33a871087af130c22b85df07660e1c22683d7158935366a689c2959f08dc33d40d18556130c12380b50116051c6388acf01a1353639d896a990f321c6384d4b906200140038003103d35261f683ef083a0e926a3c73112b1351609d82409a87158c3894d41857220f2640c23516cf20c45b34c2b8e5e1cc44af4b458bd62d12112c2bf04492b9e1238ae69137185c44d4b41855e2d02375c6bf1855151612f86ea8a8315040218544961b1afc5864b458da63202504c6bf168908962fa8224802b00545044a518d8229425e0c025178133e632f8cf88fa31b043e84c538d82314a633c6c118cd2b9e1578ae682c71ab40b1489b8d72226a671c57b19c52c0e3608b0286731b3c19c4b418daa2d02656c2b9195905be15c816e915f1b0445745238df2148a224c4cb089130663608c1895fb111457e4c738bd231ca563c57b158d1176360845c966b164c59a48518d7e214266ec59719b900f6337803c9897096c6254bad8b162eb25f5c22d17d5340e21d8d029037056440d446180e6118269fc4450e251fbe41880050006001c3f7482390620014001800710452a6e54d886c9a7b20c433b844f14f2175a529c07314a521b64188003000e00144364a79906229e25b3c00516cd34ee3b887d29a730b4460f4d378736126269ac009030628a2588c2ab162134ce13086b09a63119c3584d2f89561b72696c0330586073a695c25b068a0a7a694c25301820b241514d278012006a692c253145233dc0048ca29a47022c157826c9a43027c1698282968b0ab40b98b4d0f422d1268fc159031d347619087049a3713bc24a4d1983f618aa3bec46f0ef9345e0d6829e95af0cd456b4d158012055c5144d1385961b7a688c247051d343e24d849508d60e82686c28f0efe072a685c00b003534262bc85c49a0f00740b24c4384a6310a682c157031d340e1b782429a0311cc3584cff8bf21b7a15ac477056933f62fb8a9180660b0c5484cfb881a14522f0c5fd0bc133e62f4857d19b533de141806b14510dce1b9824299eb0dcc1cf41d9854e07641504cf3832e077a678c0ff060533be22b8bb299db0db41d24ac78d7a17c45634ceb81fe146a674c36d074128d63f187971469339e04f8494957317d40b98ab910a13396190825505f9338e31a861895a31a7c34b8ad0984727cc6114ca38546328c1504ce18016029266ec1fb0c5d0c7e141827f023e337218ec31d063e011a66fc2570b1a0a0c13f85b70b72047c2128cdd8432011a578c4c915e1336e2688bb2958f18d45634cd788ce335a66cc58d0b75335e271849299ab109c091804699a709542d04cd186461c02667c45b06521c0a31cc6910d1e18e41fa8618974b06cc2ea48ab8dea2e92410c8ab000a000c0038820999b1c6c4b5872313dd1c6e38d872d12d9168604f8280802f005c00a85a098c711a46318ab6910701dc4414ccb848e0aac1454cc98d5e0a7c151813b0191316e1f88c5b07d9331e08f801a998b197c48c4cc38e26220c1534cc19236317e484873b122531661f2801e945f0a0c0388a28908f211c5174c55908e315261cc84718b12f764238c3880b7211c02d4bcd908e317a512c84714492a7e4238a9e94e3211c5384b25908e2c92330c8470cc12db64238bdc96cf211c5e647e5908e1f92510c84714410136423804c8097211c025402b908e00aa027c847009d00b6423802c9533211c54c402f908e00ba436c84710d928ae4238b6c9453211c5b34a15908e2852502c8471455011e423804688b7211c5024315908e28a20b6c08b028e05b418a80d708b61d4c01a4cbf8246045c1804cb3884a0e8240ec81d1966003a558c8470d5e2ac265ec417081d32e610881489563138c54c481b841207f23d7c57b155d015e08b8102807b163c2ed40299036211c0148a050652003c32587e70ca2194c319802d005600bc0268019009e28f44108cb90e0614fc50a8121104a0e94032803d15621af422c8cbb048a095456080570cba19bc37c87ef0da615e42ef8c470fc6204c3ff83eb0b8a182c3d74cbb85020a1416a818e9973003c40c8727104528261c48381141108860d082210b8905b60b6824b04dd32de05a80d0996b1ce441146a581161a92659c73b104532c6337871094a704d406446a58d7e17d41c38a530d490c5618a817504d132be22f854d094108ee12184be82e308ec0b881c8995b0c24124883c995703141534c99838208d464c46a582e61a943538a1a9953051c0684ca788be15342514c3d8c0230f25b9cb73103d3296007881f0e62208a651c2330381328611a81c0993f0c841424c9d89922bba0b7c31502de09aa64dc1f906093266116862a979f1cdc00743178d820c5c5e74c9786661c4a64ac731001d324e09780cc992318043714c8f8dea2b2e2be87768fa3022c26487d11595323637086dd0c0e0b6a112c08b0d820892645c0d3159e0a3a5c3c1a307662e1a352c1730bea1a92644c4690931321e52e826c990b065c4404c838172128a45cc5f31171206e40d800f0e6e208a640c65f18ff15f457f4c7d82da1d1219cc339051508960b9822504dd29ae0f081e5044e0522352c3870d82286c13786a514d531ee2758c7985b21b8263bc71d001d30c661880d298eb28c45a64c73876627ee2be89fa95cf1b0422b84c90116)) (q (ReplayFast.packedGroup 6 0x15f46aa4c9f84aa327a508c6bd1421318e2348c631692146a6fac53508d2198437f864b00b6045408f8c630a362d2424c471b8e3625a438f89ec9be722fc2408459132d094612887729bcf1ac412b8259005d36ae3568282996b161c2e985db0bfa06fa0bec5870bfa05f43a14bdd830a0a1a364c09f1b391b0e36486c3126e1cdc4924bcf8b0e17f42ea4ba781de2e9a363c5650ac62d9a361c6c70d8637225c6c5871b551b1612f825d103904a609c825b060a04a410581fe8d871b1436186c717192e5e38b8deb054e17445b641bd8aca158c5cb81bd179e1ab412e8ded0bb52f3e0de82a71bce12d459a4b9784be000c0de8d78971b37cc2b18565171a030c12f8003069635fa5c6cdf30ac615945c6871106962f7465a4b8d9be6158c2b28679172e2e345e74df394fe1c4c6e3834b069a2e340018bce9be309740254def8a4222ba6e3c34b069a001a00dc49710fa006a500c603077e28021e1c60307850f1e00383c71b8d0f0e33b83c2979f2f3c4114ded879600ba6f5c0c51b95379e65582a71af2372c6ea8deb005532ae1a68caa859b0b3401d80e29bcb37946f345e18b0e17826f5c3cb0bb537a60618dd48d871b0c6f04de7827e111411b8003000e20626f2c445027e08dc0024de3818611cc25f4de192da1cdc4f445d18aca03141a680510e7a17446e384bf08e6012a5c6c1bb0b26001433b8b8c9bbf001c00180051055377612982c71b8932d66e48ddd0e1e158c5cb8cb49bbb090433b8dc7196b22dc0018005196937266e4895a96db06f45b684be9bb3048405246c58d8a37644ea4ddb83c6078410781489bb31cdc4b14dd784a60b1c0d84dd58b2616440154dd3945202946e8c041031d373e0c182829b9b06f41a5829e9b9719dc33c8d5a9b931ce44cc4dc7972e11c425f4dc5836a0a8a6e1cb5b19ae047c21280469b832a7454a84f30c2136fe16882cf00712c9e2718b269b7b182c27682cf0dc536ee4f289690e7627026dcc6f70dea251a6dbc7010dfe36d629e8c388403082c1004db382fa16e26d8c8510d7e15e45364bb18baa2ec42eb4b4b8cf21c42309c1bb035a184a245c48b064e0ca45a5448b8d5e0a146d6848b00b61c126d7c303026e040a6d6c6af01420a126d5c5fb153536a61928323008d369e38186ff064a016a6d2c3f5142d2d2e355804700b62d2a6d1c3231455346e0818047026e0c8c0f882fc99ab024c68d48319062335266fc83119bd211e418884698ab20c462a4c39906230e25eec83117b9016e418805a979b20c45e64a259062289254fc831153d29c64188a70964b20c45924661906219825a3c831168d2db64188b6c8fcb20c43f24a2190622882002c8310009000e4188002800f20c40034b9790622e5a515c831145528564188a14889f20c42274039906200e201bc831006d09064188240808f20c4023445b9062116a18ac8310629015e18182fd026e015a1e1c3c30bb136864188b670006001c002802f0bb114ce41885370a66011a6cfc45f0a9a2b126cec46709ca125a6cdc09f023604742d086af0929366608a810298770aec61d4d95906230e4380821705092fde418800717ed2d5e418855f0ac22d5a6c9c54b0e25361e3a08759049605ba6bfc71119020a9a6b0c8311456196a6a2c6ab084a109c24c431f9062062458e85b9084a0c7a5fcc92f034626ea18ec831063920b610c8217050d1ea6418800717f11d8641882a30bae35142ea474f887e11bc28e877d0a2a10b608b8d6086b308844e0872f13c90886395872d12cd081e03580c6825304fc3b0410d855a068c36985e50af21afc0b985a30fe21fec51c8a070e9e1e4c68485c705160a3c11081c904d609bc2168129040e0d6408680490f511bc635685d70a261b6611a81be8d47279c4f7869f8e4e25aa26bc5330a3500a64188ccf1b02365432586fd08b6194c08b81210a7e361c12a8d7f16360c0c0a682850552188430f822f03f6059c0c78cbb058e0b4c0e881db0052135c39a89e90de226c226bc9b30de227b2014c333029a192c319834900521a7c2ea84d68d3f1a7c3478d510d46167c4e6873912c100a64188003000e00a2351ca31105a1fc450386a30d2e1a3c26386d91272268c63888de9b0f361c6c94d978e7624fa0fec62f0c5208c40fe4d959b0e1c041908d93999e36044a4893f0e76360a6c8c95d1b1f36344d44d8b8c52362c3164d8d8e7626c26c5c5971b1308bc0fe4d878df2333c6c082e11b0626a46c2c73b12b9360e4a786f91361360641885390a7630e45124ccf9062333c37f4d7f90620c84512870302420a02666cccd13d52fce418839b17e616d42dc887d084e085c0234d7d834617b42e34b2d876613443688c73094f2cb42534c058d5a1aac09e8c049af710ec1b7840e9487180c5214d7981860a9a6bbc17d168535d600580c88e3319e438c4d61826a35826b9c5fb0ba935c648d8737121120a641486d89adf10341794d6d870e0ecc2f18a8e9ad7115c26288389ad3246c3988908920f241c12789049acf10642084ad385562b4a6b2c2ab0572239a6b1c13b069d358603981009abf20c43898d450e1d35762f185df12f9356e418800317b935662bc8b3e998b246c66289169aaf1bd46aacbef162906c60d8829e9953022c15d8ca89aa70b3c182815f0381286622b84c315ee1aa41db83b50f3e) (ReplayFast.packedGroup 6 0x227c351834713b321cc00389d79a9625fe64a88229277138c54c491f96920da402743138dfe0c4a480c2530505238653a8b6e8c1f0ecc547431386261a8a306c3df0c070d9c17943138c6e11a40fb8c63026e044c301854b0abe1c342ae8a790626001c001860f02010c4e09b811306960c4c1b3838f07260db42ed860d1a1e13c444bc8e1104b30ac410c9670e6626fa189c37b0bba013403c83590d62125403d857707ca1b6c300885d0626254c4e789e112d6247c480882113cd0c4e6b48c2b062520864bf86bf0c6a2ae240cc2d30501180e31b8c63026e044c2348515082e0da430146378dfe18da31ec457165d18de412863703ee18f4351481789aa26623d4c81f18ee206231ece05065e38241ff837b0bba0d1443988211046001c0018d5b1a96028c40b87e70efa18f46ef88970daa1fc451c872d17ee17fc305800f0f521fbc44dc1a31425209631b832f03ee0d1c377893b0a3518de0fb86370dfe0cbc70483ff0bba0d54197887306f61cc441248738abe1454415c47508ee013a412ce05199a146c28c8007000629e46a586ab08aa11bc3868825105622dc40b87e70bb6130c2968abd11351cc6003800310e60e9231bc6ff0c6d1ba636189d70d9627b231bc1f70c6d044e03681128c6f0cbc377851b0a2a1a8c5048e0500a21ba41f383e50dde0ccc2ee834b0aba0d642ff8d4d00a20dec31b873100f627644958b4f1bfa01ec37086b10202044c15482450222038c55647319c461cc46a34aad8d5231143cf8931133631c446b47319c46115c398895a94132ab44a986f713c127ae22b8b4493b30db402646ef88ea11dc02646e981460e9c005887287ff0f7c1b380a283ef0ffc0fb889f000a1bbc37483ff03ee227c002834718c624ee17787050d451c7e715893d0da6276a374c3ff03ee227c002822f046e29e4234800d0dd216342d8839b0c56059438f8b4904ae09746318515098237fc08a854b0e0a27ac59a83590c0e13c427188e1198230ac59648e192fe27844ec89a513ce2384504893a965b275447e897d126e23745c389a0941302d459649eb895e0bca44fc13f026e2ada14bc2970dc11c7e2348009092a044c631471d8c6e38544e746e98dd21bbe2cb8e2c8dd301440fb8469001a002463181010226183e021860394120e820fbc3ff001a183c301858d0b621a7c0fb800501fa04fc28c8b49080a07ec0ca862b0bf619fa0fbc261046607dc0b2469f868e0d2400246038c1e09841ff800d06f617741d2832f0146011466e889f027e001453c81f7068e0d0430189eb0c161a7c68e8c131a0d1a7e70286e90dde1c7434f89e68e3b1c7470646e98dd238a438f4e1593c218d44f349eb827e00141a3871b0ad611bc4f54c138d5627ae38282ef0a35180e0fb82610bfe164c3018165003a347438d489f93d6146407e8005068e1a8a377c90313de276c4f189e9127a227c0d187f11472284a374c6e90ddd183e00680090c1e1aac2d483a5065e010c60985148c1f0ffc70a860f0c0a381a716c237045e18aa307c3ff1c2a0f7c1f2800d06f60e941978e09008637fc0228005046e18a43078e2d0c16007453283509c5b1bfc38d46ef8dde27ba714ce291c571b2c36789329c531a7434d890313b6278c5a2893c8c1f00240808519000a08dc626855d0a362cd422a86ff0c1e0074700c60b06b1183e7028b4f1256059c2ee817b0c1e37047018e011c51381670289cf0d7a264a714c953139e279c4f086f70c6a389e622824f124a386e39d892e9c2b003405181950b1a16c402184171bff37fc704c13f026e14626ffc009000a29e4080822f0a361abc0b24c4d869a0d2c0024113822604021ffc0531bfe01541ff83548d47313435143ff87fe11a42af8e0894130f9424a431393ba253c4e589e711fa24dc31e831314110ffe0068e150b1a16c470d83ff1836381a074c0e701d204640534e258afa171270bc6c31c2e268a711c98f08ae2682710c98d0afa262a5fccbf911e9387e23784b69c3737fc02a80531c360d5270ec3e507be12da70dce150b6216346ff8053001a00246668101008604543828e1998360d6270bc6c30da2275a70acdff00aa014c0068009074a0cbc021810106aa33362af85188ddf1b9c37789e08e371c6c66648c185aa09fa44ec9cf113a23044ec89011276247c086c24702191c7e4f4871f13cd384e4f489a10aa226fa708c5930d61383e4ea83b312f937fe6ff8c4d0dfe1a8a5a7cb4f139215f44e34c4d9c1a1c746264e0d93d21c7e38f89668dd31b9c37489e29c17268c2a889c09c0f1bfc1ac4dff84c2015400683450abe37fc1ac8e070b1a18142d885f90c0e1ac40e1846902ca065417d84170a31381e2af8e0708d2382617885149c0f00342af8dff06b20d14130805506f617741d2832f0146011428a85190bfe182c355845508de0bec0e1816502ce00746e08e071a9b35344f34e079c0638066158e009c0b1ae435d89889c07380c70288cf099e261a702c4c309922352701c999130613644684e0193aa272c4c789bf0af214b4557492b92561b54369899c925724ac36889329bff27ac1ff8da90e0927ae28c82ef0e090d661ac89e713d61cd44e141a7834e0a2a6fec13500e603326fdc1730572072a67dc47519f537e619d833d13e937de3558587097612e422083728343068433685c49aab)))) (q (q (ReplayFast.packedGroup 6 0x15240908123050e225c1ac429180f20a6c29a86a300f20a6c29a848d092214dc051839b05e2141c2d4855d06b2181c370803b0d620a4409f813307fe0d3a14dc2f100f2141c05185b10b52108c28f85dd003e316460d83df0bf61824385871b06a20a6c374470b8a3e157415ece17057a0d62178c07905e2002c23a836905d90cbe090812305090bc603c832f05e21c2a40fc2c712010bc603c832f0a6e028c23485a9056a1ac459c851d05e22d22396c2370e1d0cbe05185b10b5201e42ee801f18b20f7c2fd8609065d1ba637482bc865f108c60d851f1c3e385c19782bd898e0dec42387ef1b76372415e872c8fdf263c3d4c9870e631cec4ac472d8d6a20a445f432f88463862110c24f168907be110896b0e6e279a07bc2c91201028e03c81ef014604fc28480f7065e27cc38ec445000d0cbe0f780790146142407b813f065e14cc1f383550a6a04fc2af800313ad0cbe21183a319da003457e8006814701e4197853501461a8a1f3c1f3000a165c5c740a380f207bc051832f071e12441f383e50a6a11a438e872b0c161c3c11b834f1ac61b84098813701c60b6c28e888d0c4a21e4025472b8a6a0d6238ec34d06961c3c33986ee865f0cbc1d1800b08ea0bb2051c423074e30941d084690a6e147400580a28e1714d435141ef80f207bc373c5350a2320946a643ff8d62144443c807507fd144602680cd04ae0ffe07182da865b15dc2ed8b4e85f3097412f804e85db064428e42b580a604dc5a4851c83df01e4211832f07fe0e8c67683a7001611d41f2819103de147415a813f08ea0d5409f80550ad60d4414dcb7b053612ea15ac475001a002c2af8dc70e0207de61c8b2a83df01e41d1842307fe0cbc1bd8ced0d462824702800b032211d42ee851d027e1c342ae855f14f2371c2ed892b169e1c744128953139e279c4c989a508ae389a0c8c117014704dc080407983ee01e40c880a30b5238b415a81ef072e11a444f82f905da247c027871b0bf219fc373862a85f311a4176870d141e18aa176c469156e0be454542b597fe0c8c19282ed008e105c31741ef81460ad40f786050e3507be0f7819100f2028c2d48e2d056a2ab41968445160e1c6a0f7c2b500f2028c2d485b1032233ec0f7840518361c6a15ac0a30b52064403c82b50e1a0cb431585110dcf0bdc54542b583220d2403c80a30b5238b42d881f719f60ad40f7804f103e101460d822117ed0c4e18e828481470644051846906261c14191832505de307402343138e5a028c44f81910e560c4c48f807903ee1774373838f0f511b9e44f891f0a9611a41998c25065a146c32e84451bca0bec0038d4b0dce18bc409871b0aee163c3f786cb0e1620dc4008a8d1276377a396c0a3113e06443958313123e01e40fb870d0abe208c4f98863116d0c4e39580a3113e11a40c8807903ee015411b834706820c4c1968c2507ca0f7c66a8495040e13842b5472b814607dc03c8191056a33ec026804f113e2adc17787050ddf20946a540a3832201e40fb832f1c1221cc0f78313065a1c3422280070146304c31782ed0e09028e051804f0e3617fc33f432d8c5218b435582fb0a350c4e11b89f3009907be28a85190d560bec31741918dfe06440f7839703ee227c03c85a91c5a0c4c57e8003103e07bc44f8079032216a471681f7072e0c4c57e832c862711a47168ab70dde040408a8705103e1bbc28a840b12fd07be03c81910b5238b40fb8313027e2bf4003800303de1814007872b0dfe352a395c13f00061cac5fb431380f206442d48e2d03ee33ec0f7860506261bbc37f8b728ddf11dc5c88002862704dc02584770a2d07be55681ef0329064637f819103ee01e4189889f06aa06440fb80790626227c2348a031a9607dc03c8313113e06442348a03000e0cb6001897e832307dc03c831308d208dc07b89f31846101402683e5092a0264114822f0dfe0cb4700819086270cbc70480f7062620ac28a8afd088a33b40228d8a86270cbc39880070a360e9435581ef808a07f207bc23703de362a03cc6ff062601e42d480f708d2318c1abc2f90d6103de0fb83130b6201e407b89e10b521bbc3028aad10e61cb41ab825b0d6211d4652472d90e62762377c1f70e5a01e207bc055045e08a43778b4910e6146c02682ef01ee0e54450472d8e5a1c6a48fc003087a21ce23b8cea8e5b27841a388730abe2d5c411872d1a9521ce1a389e1056a247c43988231a961cb45fb4461897e12dc27584608c1b18344ca4aad882e0da40ca4a75937e26ec4de892f113623d203cc6ff00f10cb604c8097065a228610d804680f301e4351460d930213144d3411193c626044f489a713b60ecc22b857d0cbe2cba03cc3130b5207dc088839708d2318c6fa86b100f23292088c9e1062616c42d481f70222152c2af870d0aba1bfc5a48a790c1a176c703860514ea1ac428d80790226228402181151836371c1328287112f0b5c44b4a8f92b6255c4b18c7312cd29d623a8477194927860298b491c1118de124830905cd04460fb81110c6e11d423b86ef00960d3a31bc5170a2a04dc5a482df80aa0d3a088c3130b6216a40fb834d0c6e1abc23a8477005a0064015891f05461464089810100860454088819518360a141f2860901c60b7a31bc6b10a2e145403c891e862718dc18981f718c603fc48f82ef0e0a) (q (ReplayFast.packedGroup 6 0x110c3a749f18d5a16ac13f47238afa27c20ecc5790ee504ae389823708de27ac09582410e9e356a05fc723017e094c0ec4b499c462d2449b4b5f87662d5e41486231af92d362c48e2d0c56206c2dd4a8f8dee2a3a5a4c24f0fc5016645d805911612ce61a5871093d7157409d81370a3a04ac283404d868e27ac0264b1b8aba1c3a3e1c08500290fee3e183fa822714d423487030dfe0c8461c84250836044c64447538af21d4a3f5c45b0a761fa618a87028ea7283400a859c8ab7202c67145319b02333a093c7570eb21fac3a9855b006a049a01fc03f0fd214c20b2c1fb02c9046e08c811b050109465e382510e7d2b9613083028b47168c3d08b10951f09243b94a238a2a2b9428c41ed83da0bf245bc007116d288600480a4940711a424948b392920924489405d84ba345a02cc05d00b222cc1d983da93d7165c1308a20923f30e438249078412347a373c0c3077a00ba202c405031628545ff4405842a192c2c48183187210140fe40bb817600aa2bfc2530b760a0c2c5858d120d0f862bf85c2825712fc1f084b8824f04ac09380d48cd316b400f45b186860d04002450d834619a412386230671142e1318cf08a0f340c25f423b800e356c11d44a79bc607dc25f43e596360c0c11781fe83ef162c2c6802a803f07dc00f87130dd10e9e026867a874b261c226896e863b261c47a89bd13d624ba10dc21b04aa082418e42cd8af22a320fbca0308461ce437382a50dd215740fb42a58bf217fc1d341f79406108c39c86e70a16141c28f801f06f61774374855f0ac21c441528ced074e0e941f2860b0016003400385110cea28544238701169e1ac4370850d0fde0c1c0fb824505520b445478b2d10e61cec4658c5312110a96374855f0ac2007c50187390e22320432e84230dce142c283854b06f617742d485b10c0a247c60d8817048a002c00680070cea144450a853b108e1c0428681330fde029c18381f714462c1c15280ab094e1cec4ad8957059a258a253c99912ea26ec166c6d1094d0a9615282a90db60b34596873b12b6255c465896308ae33e2596c9991226314c46a4b07937a2b4e39d89649447288c4d046e78dce280a55ec20b0c5d2ade38f89db1206278c4b6893d12aa226c3118828951f267c4d0899b11e226744878635107921ce47e898f139626fc439891a894f2c4c1d984a6944727744ea8e231c1e3192507cb5d121a1af448a4a098abe15845a580068e7336ec39aca230e721cd44b3450d86461432501c6ff0a2127ce222867c93db095435849e1951e25924ecc98f134224dc57388dc91272764449891893b3224c5a688fa80c7018c4a542f185e227b214dc29b1bc118f61d984c50c79275e486817311dd0c7618e82fc8c1b115c56241118c1a04424e7c935133e2b9c46d49a584c22e0249dc261127503f607e83049327110422285da92ff091c5a2493b83f60c1248fc5a90d61241e28d8ca29203068c56988ea822304444ca48a191ca2c04482489f8db60a1a44ec173186a214244bc25305962404358815d10b921ce0b9885f88ae130c5574817976a25c440b89828a5b279c29689be906f0a1413f82d7014920a60d18b648e571b14358472396ce356c15247218882090a38ec07300551c2e70589ec8ddf2f9c4ca42c784a60b1c13f46a393762a344ba433d8d5e0a9c5b386a300590ba617382e9066a0cec19e81eb108a21ec28746a38d5e06dc153453392ce0cd449b451b80d600aa223c629046218ba0bcc17902c90f8e028867e81f703ec025435784be37c217dc9cd0d7e247217cc4bb00d62a62176c59703e618ba15ac4bb0d62030c2cb802a82271454089851a85232d7c48341138272044a0fac3b50941028e075885f1926039a03cc5350745018e19a8960803f007c03182fb08ea0ad41b6836900f2028c0fa8cd10d4507d650a86a2814711d417c82ec80c70d5c00f80790846028c14885a90b6217e43038c1b08d214cc03181f48523028c03c8423003e30b41d283a10a6a14cc1f186a3068e0d2414883e70817000c1efc8b710c6208a051c07908460d5c00f83df0b5216c43038c1b08d214d429986a300c70d1c03180a30d610f7e03c842306ae007c170837b074a0e8423484910a6a14cc30585ff07be1a8c1a2882511390f7e12a821b02fe2b6217dc36d06d211d43178e2d13e60bec28e813f0e390d5e03c801f06b20c4e6688a1485f30d1c2af800685db0d5c28e42b5827e0ad2175cbd913350a462af8673088d086e12a831283eb38b40fa862b0c5e102c33f40a385ee0bac10d401f803e1ba200cc01903b9007e14880a30b5238b42d8807908460bb415e801f0c0e181460d803b08d2124424685350d620be41ef834f1ac604c40718c8c8a1325246cb894e87bf1c2c1a742f9869a0be437742ed8a121c34314401f80f20a4415e872b003d0af623a82ec803f0f7c05180790bba007c2fd86090a3e0af2385c6b1111a096402543df8522028c2d48e2d00f211bc35882ed07be123429984b9027601d41f3802a85db002c20682ec87bf007c62c83df1c3d0a4614886e987fe152629b89bf0e4e257a29bc7250e52259a1ffc9c513d20d4639d896c85e3279439289c085371c8c39089668523028c148839707220d9c006800b05e204fc03c85070a9616c42d484230aba1c342af86b11b8e29e413285db108e) (ReplayFast.packedGroup 6 0x1962080c4e709721b9c25b40fb89d61b8a03cc9cb123623744be822511f90066374851100321b7c03c85310596316203cc0790d4a1444389870f00f20d3412080190dbe36fc1678ba10dba08ec56784f508720fac1bd80fb0cc2043c0bc86fd0a3e2a7c68e85770256352c36e84c10fde2c1c6608d4708ae1bdc12486c10da2329207dc70f087e288c29d810080f3144400c86dd0476130436f82a90e1e1c4c11b83330cba1bec27d892b18b20d3c09b8bb50a3e14e429d8a15057a289422d8307041603ec3128a9f141e2c1416c84f3192a01e455281911a8d01ee4b0807b12bd2c1650782910fde3304632812b160a1f444634b058fde25144658c65128a1cec46a442d951e1e2203cc92b00f2262a11dc70f085a1c4c6a886750475292e52585ed0bd223f2525c97d0bd623b251bc41b0b6928ce0c18cde928b022c1578c86926715f43b9491788220acc46248e983061d0a434caad088f111c40d862e8d4b343c387460f91960cd44634507849e0acc5c74477857e1a92208c2ab055e232a11dc46f09ce08ec09b813b0a0e1472200c215008d0f76129847708ea33246158a28874f0b6437142c78af20e1c6524079928626244c1857916bd006639c8511168e1444374801900f205e608786610e261c3c59286ff08ea192c02d8411159e045466640798e72006430286e90c1e205c2888661060e33b430386690e261c3c32e85dd0a3e285437e8215179633642dd8acf18b20e9c2bb86ad087e0a242008ca305520b4468e81791a8e04ac368807882570e944cc4079902e01e40958949058e2662095c12b058e0e9639d895a858f092436084570fa2233446d86f717dd04ae4a288e9128204ac4644079902e25bc4778983074a233c1d9807882f3245c472890f1216244c43486d102570ecc226807980661ff200cc2c70a221ce4374870f0e2608dc199865d0df6177427d80790c16183c40b8019052231641a78d63026204dc5da851f0a762894183812b16ba05e44ea898b138e24cc4dd899d12f2258c06882ab17ca0e1c22688d900fe2da416c8d070f9e00c43de83dc82f32d74495881702f21fbc0c8c19107cf25841cfc73b13710646675873b00f7255c03d895a82f326fc4d0897d131e272c1c382cd160a2da2095c817122e246c4868915121e242c489807b88ae0ecc2268a4a8033144438780190dfe1c0c5b582191722196200cc739059e1444389834d0e1e08dc29c8a1500322b3c03d843f0322147435586af02f20e9a00cca150a7608dc33982bd08b628941f38b67000632e410a801880f30b1c28887390dd21c3c38982370c2204ac6a68291125631641a78137192a2ed428f853b144a0c1c03c8cc109e60e7c321873b0fde26643e888d4873f25844ad892512b223ac4af88cb02e6115c1568a5080f3144439c86e91a9a3164389870f046e0d3c09b8bb5057a01e4308812b05be0e7c29c8065058e24ac64a82910cba177437082a90fde317c6a383e916ba00c4519873b1372252447a8999125e15e451b885108ae29b25dacbb50e1d03ee07d86ab0c5d28ce4b0892511d615e40d18173039628cc5804c9591fa253c4ea89cb1236259c64a8be69a9b1ba428887390e1e184409582c70e2633546878acf087e288c28f853900f6064428e84551a3a34d65838c5f1a8e34d46a5cd971291351e4dd8d418e76258a69ac2491a3e1cec18489b911ea18d46a04d1f84921bdc4b0895b11d61b4445c4d1d91fa253c48d896717020ae41248c649a2f245431a891880f701ec6814d0f8e26102e1a682370ce6371c626840a82030e8c23a81009a0f1b8407084f49a07002c23b84110a390b1e37485110e261c3c2988acf087e288c29c8cfb1872340c1638c589a07144439c86e90a621c3c3898acf087e288c67d8dc118b20b2c6924a238e261bfc5b88a2299f714e450a8c39042e1c02678c0c3194533b6330810f187133ae42988b512ea00fc4cc4cd589e62ea2652cc2f0901288e7048a22905b085c416827f00de02925f7cbef1519183e237860e992b29744284c938da235b2644c9a1131e272c6b5897c98ef08cc0e243e380a60f8a632c9a1131e1f4446e488b8b1a222a62ccc590e2515fe2d585a70afd318e2768a6498b31c3c16f8ace8ffb1ff42e149eb8156328a322c2571a69183e389842d0e1e27ac6a88237047500fe22b86d1070e1314166860f0ffe191c322803e969323f449b8b4912ce1e5c41440a3813e0b5c27880a298a70ae41248af4986b1f143bb4a85870e0a0413f807f02ce2a12615c15700593096165888d04a6225c3588ca30b2a146a01fc7cb007e22fa611c00b018d00fe01f848496bf25644b7892916be23ba60ec4690a6a2c92216c70f085a1c4a087c6550a721bfa01fc10f007d10b63a78ace88031454216851c840309243608d5482f306b40bc820108011f0e04687c28303195c0c085ba96cb275471189dd16ca246a609c95912122c0c4654411887e10425fbc9d517cf259c49b882911f92f664e98965126a20a447d482b8312207a1d3c47708ea20ac1d34407933a197c4d042df80a60b7a080c0530016101c080851c978f197c6714bb58a32187437f4b918dfe116c30e8519022a1c0a5c7c33518e12e1e45480149703259c184891a809f110c21f8379009d2dce02980510cf503ee28e82ed01f52d962be8a8e8e9f))) (q (q (ReplayFast.packedGroup 6 0x2d3c3fa87cd0eda1e343dd87d9100229bc2f18015111e22ec4e986eb158e23e44bc816d074e236200ac4c308ae14bc53786d10c7e2cfc2ef8023070e167c00a851f08fa1c0c1838059116225ec476875302da284c12688cd032e09b416c82ab1a56249a02cc3870c7e0164452875302da0934461826d19aa359202cc60b14b21b7c154826d049a091c5c3401595e2117400a8059114a0e9c45145e38986115c3e6852f14de1e343b687f513aa225445e863f11fa2d2428f8703060e2fbc2f18d5d02da27ba5f7c63f11fa22f444a859d0ea60e1c61d89ef12f92d265788c8913df0e9c46e431386261bfa411c3470692208a3e1c937117a1f0c58847e784b60a846a982a68ddb1f0c13546e58dda1bcc4f7431d831228cc15ec1e503c2089c0e240a59b76029415e831c87bb13cc372431d998214442988ced169d02964098509057a1fbc05286e8817f23ac44d8924814b00642a584fb0abe158428886fb063a029405f8cc0814b243c6ef80a50696375a05fc53119da029452c80bf12ea21bc42988b500be00fc4dc40a599da14c412982cb1b8234941ee8cfb0d62225c3818af9023e029205fcd1314b2316443780bf06961f9a18ec4fb198214c467689cf0df62d2442988b5125e0c744df4b4988ae24ac2618bef195237045a4873b160e24944b088cb0dee1af45684b4993961af45a44bef90de1cec5f7486f93961af4437431d849e26f402f89b90dee00fc35e831d12ea32a616a860b0dbd324e46b8b4d12612d264ee86f716912fbe4ab83d712c12d365778afb0a0d2b461278c3515dd286611a8710857b0af46dd48638c161b72216c9611586235a15ec2bd085a218c40948b795f62d02431c6e90ac2157c28885770af215f44318b4d116d218e2be85790aee218c5688bef1432306658389dc97df15e45b2c73b1395218e4118003000e00144314b4d937228644de4ad192ca258450cc64b0cea38b4388442d885a204e6a389d48fcf000c003800510260f5c3f3442d885a1b444e7c9990d07256c334c73b134110b628482bd104a152c13384fb04921fbc36085110dd2157c2b0842d0cd204ac37486c10492115c3418a3f190e205c52589cf1046255c47583b3098a2cbc57b87db0cba17bc3888ad1069624924e7c73b116e25d447a83b3165e2d5c02f8d4f125d1a0e36086830e7628644dc8cd5139d1a0e4af868310452866360873b137224bc4e783a711ea214452e8828939f177c4ba8ceb098a0e1c34087d70fe62cfa334c9a112ce26fc71184c3139e28fc6438a4b17de2d343348ba0939f21bc1d38cd5192921be4e58d5d16c910b628882bd0fde152c4e7812b057a152c3f785110dd2273c2b0855f0d82092422b8c190cc2043c1838a1908ae1ba428886c104921cec43788d5116e353c561842d1379306622b82671926257c4658823179230644924c9388ae099c39d88d5116e324c60ccd4f18b234d24e7c26712ce2e044ec8c59139e32a2341c45712c20f5c2ef895709e633541d386e1124a23ac68f82a902e6068c4b286750e220ccc5cc87970f361fcc3a585ef0c7e07243418d08969b383c5978af70cba1bdc38889dd0c962d325f7c93711fa25f47078b569027000c003800510252d964e5897d070e13144198bef0fad28664af88cb10462f244928c591a9e23ac4b2842d1831273e360824904ce237468e8ac30a3e1e2437f864b16c921be360824904ce276464684f50c0a1b7c1548a7319262354451886f0c1e231c50c86f7139e192c2c48a9e97932b9c5e48c669953099c4e588fd1a3a2e746564c9386122b9c70d4c8785b22de2632c65f131931661678a5909ea1b8252cc60b14b12fbe3f98b9d0b392fb61848249158621444614be588ba1d4a5e5c00b001a0992210c42100c92e263608d228c8f338c407875e8a5f1b04046852f090505d63238175141905b6360816c807f1af401f42e98dee0ba2480c249120102fe6eb80be820f00240834945848e25121eec46f07b916a60048b888aff16a42bf41bd869606f2094c13f02510b362f182cc913717ac44d4ab78c4a2ada5ddc25f1af11f966fa87e4963719bc58d858f196229fc387856517750e9e30584f3074d2eee53c85db10da08bc3188e2d083635ea0d3c6d1051a02e405b81a682db0aec0b64a198daa286201fc5f1007d1e9637a87a485d3093c17447538d7e1d4a5dac6d117dd24063698900972315f46ab45a38d7e168a5c7c6c117c902fe16980be820f346c08349458d8225125c4c25f19e12d5e3698b568aff161c2bf450d857214321f2c25507c906f633c81bc825301440944b5f808a365255cc6bf15712d7612a8b8895871b045614b258d7a324a589c6d116250b3636882cc96031b4c58049858d7a261210dc0450435226e369889a88ef136c23b417d801a05f20d0c57d03412a363688a8c960b1b4c6be4add89b232a2378c00d0de118363f28bba898b1314306404d8cea0132253c6ab094d20a63698828956f08646e14a2388b237ba501c59315b9276e2c38d729107109c6b048698b1a35da418c4cb1b3d135e23484d6830316340c046fd8a6a280a373c2571b9d12ce25988828d4b0da465e4625843220c2202c64b17d906960d285c4857b00646dd41a98cda06a4712423b8b12192c2da88690b6d082e2c4864b080a16da0c8c9db156e17ac48141798836) (ReplayFast.packedGroup 6 0x1bfa453c9bb130e25d426289988a6314c44c3436f86de14720dbc34b036e09741534027914e009c4524c2d94f200bc61685da887718246d9442f8bf6161c437436f88760dbc21741ed868e07b262ac147056632da627c5870d6130ee1df8378983b15dc3584c0993320b344dc4c07807603825b3c05b008e1c1410a85b686572dc41954179843205e2189c3130e71012e2c88593009506ce33c81b30baa208641085d8968f24bc5b1895e90db157c2b0886c967f161c1cb87c7167e1ac21b6c59106d92cfe131802c919306cc5e7460f8c1e23223d0c8510f421baa595c7631abe2c9a132c06f04c9221633c870e9043164417943df9042279a189cb47165615842af831316ce11a41898bf7167e15842af888507bd2fde1308e1097df180436f4ba586962d2a5cac25d1c212e4e0da8dda971315ec55c4b878572230a4fcc25d13f122162af8561000d11862788460823b052c505411980c2046408e84948a2f002c006826511090ede28b8c81076d2dfe04984968f0f13b452443138f0e2d1c189851096eb13c463c47878f0e157c595cc1d0a211e1e3c3867b0e1e1584386c007000b000c00283de86ef0d3c38681370a3a10bc005800d06ee2caa3c3c7870e220d1c5a347878f0e13c42888b4998aa1bf23c3c23704621e1c28884690a6a044c3818c55198e12623c3c787168d218e2768862968f2d1c2884b258abe28720a2c4cf0bd605123b0c2590d6119c63388ba4832b1d0c5df818d008a0652152c1b5059e1d845ba401f802a0a9400f41279ba6217207ec6e9024e1ba400a8b250aba157c07e85ff1692003400282f30cf22cd207ec6e9164a157c00a80fd16932d245b3cb3f00052d4616b885881fb164c13080050d3e19e407e4b498dd22c942af801516922cfe1a38b4a964b1ba400a8719164a2874002411b82360182592cb3f002a1ba438c8b251693001c1ef4b3f802a1ba438c8a1d00051c661a38718964b005450e86e89623107c032436d8cee0f242e940db8b0e1aac1e284e706da12ec37180db00712be657388d495bb0144025826304992a8e22084450ba50a9621282a4849b09341824a978456089c2ea4a6f9236263c71189cb11ba23f423b897c83e307c4181402f940a29e412085d4805b00b401785d68feb001c00287f4946f175c2e982350cf91bc630081b30bad15ce1df86f0837301e44df415f8ae6271207ec5d50372057c07e8da0844b08944af4a13859e2e4a3d7c3870f5d28162eb8c810ba527ee30082f3081227ea28cc5d50886175a20bc51916a2105c51b49fb85e600b42eb41b1859e06c24f7c57d0c35274e22b8c9c8f0f098c3c3496f842e064a45dc00d177d228e30886dc91231e24588488f808a106c5024873848e2e22437c5b9042e16d2230c2d91729006630580fa802b0054374855d003214442ae870f06261c4c0938345159e090421f84608feb00bc01584be8fdb0abc581433981820b4419c8bfc8fd725244af892f105223d23e3c58d1a6508964928957119623ac4b08909048e08923ddc0c51ab51da654c80c716fd118623784610a391d4e1308c08883b10744b784d91199107626a84dd119d03ee16c80fa87df0fbc1f6841d00c91bee5fb894e8daf2584498882911ed178e16b80fa8aeb25244c3895f11aa244c1848ac2863b181c16a831c8a6326e44df8975158e26f228bcb671bb5142e1678c6a88fb292c4ea88f90bee25e222ec121015110e61678b78885f14746b3851686db0fb41b68d48882b1cec4ee41b184b60d040d843fb85560ac447243e19a2e246a1e9c931126a18d449b43b78456078a1dac0c115450c4e3f58312867329e415140a5985e22ba02cc91b126e2f2446e401580b20ce436b80a5002a144412a83210e021c0c5b88a1519f6083428588368703115c54b4339802a14c42884269902e34e4701424d989e07fa125c2db0dbd068612d829e82eb1a9c19c416d8da20ed41f04015802a016636b80a500b214420a2c3b31121049e2b083490e2503464ac873b131d0166330810f1b5100563748015007f2584011cb651371005666085110dae029418987eb169e18cc27d87ef002a258c4ad895f12ce259436885df0cbe2c944ab802311d61bac3f88a391a1202fc0cb825b068a33546618af9180d008e4b1896712ca197c59289570986115c2ef86d10c1629641d386df124a232c1548247016a022c5e48a110a960dec387871316e609041998acf051a10e43ce83eb0ede00c406940158fde2d3c38486fb141e00544dd8999029a214c44488b5137e017c4de86d10bbe115c01f8ceb004623d411f86eb11721fc43f9824b049a28e4201881513f61c8c34583b7076a10541fd40239332115c2ef86d1116a214c0e3860b14b20e9c36f892f11aa380c1548247016a1dcc3f18c451aaa1fc43c487690fae0e241db8175062e049c5e840158cd21fbc50780150fda1cec5a789d513ba008c28f8703060e034402c88fd057205cc31f883d0ff6091c3c9893704d2335404588dc81a321bc4be854b15c62c9202cca59074e24dc46e89d901a2152c64b40238986115c6b5802311fa18fc3f887f90ff628e43ea874d0f2614bc22e85e511fa1b4445e889510c2130c22b8a0f10e60e241c0842f0342361c4fa87c7028a154c1e98574804732245a48a59074e1f4c49b88dd0ee202d456e40158986)) (q (ReplayFast.packedGroup 6 0xc843808703148a016c32b8117065e060c1f24a8597620dc42eb4a51864e1c02504c9770c6a25ea502c6f5185127ee3258589181d17f62fe85870bad1a1e02d86570c960c945c2455988b61c1219bc52108b229420a0c7810ffe07243438d08825b1be40788141066e1564059877d025927b61248db093a305cc58649a795f634424cbc45f1171260624b842316b50c7e129831e92ab12d409e8a0492071cec4b0486996e20dda392ca5f10d21c944e848699612240c434872511c5240e5ed8725130123860dd812690d3136429086bd08b22aac1c3844d09021f3c3de8b6f0e4a240a098c3870bea136422688e1158d046e16b8253162e2ff4098811a854b18041298ddd1bd20a923ddc587175e1b6636c85d6805b17841e581b50bfa161c28c8bcf177600b412e873d10d21eea43cc423050a0cbc248854290db24f44d3899511c625b44aa84c91699217e1fb866b0c3120de31281230b2a16ec2118369157a011a406c46b072e126431285ba845f119c43c888b0d6227b454c839703fa08ba296c52d0289151e02085468f87157446b430d83d20b92185c30d06151dd64af892f11aa141c4a4412790ba01ac0934721930e27f428e84808ddf1bbc00183198e420c644c1474f870e2842390c31916ed198669d80d68ad7119c25d84b7027a15aa0f8c26103e1191e35f826c8b3b138c233859c879f138c2338863178a1b845ba86070c020b541678567079e167661b8762879f138c233856b00a604f41e78b268ad7081c0638495001614f41d0456788ce125c00d806b001615863b187210975157605a86d5099e329a29dc4f108da2dfa29cc0c101d114b63db87d510610eb61d683b10a1d149e4c489ab0a4226e228ec41d12ea136c46a416b87be05ac54a437580fe21720b5c51d02d6277412982d10a9a127427d859b09e613c44be898f0a4220cc4ea858f0d622c8c42e8091013611e422d83750c5219bc374451d82d62774129854d074e25f454a84f1131e148441989d50b1e114e30082a482d712740b587cb08ea2a520b5c6f50af6094c168845f0a9a12744308895117a1f5c2888ba919aa2a745d584c108ea25f42ee898f0f921f3c41886bd0a420e1c2298a850f6228c44ea885f0642140c282859d0c02253c1fc864111fa05ac5d3447589f6130427984f112fa263c1c386bd0a4237ca22bc13d08a10eee1df839107d50e36023805b16150c4e35686af06f1001e1c6800707760c4a228c567000615aa1bbc4270a850c6622c8457132d0c4e22883ea81d7028416b84f11b3603aa14dc459136d08be3578bf082c70aec18c85270fa100ae25b84bb0ac6159403a802b1ab619d40b141fd8b122f342dd818b030607f420c804682f337b425f413780060bc4001829a821f062c2db40598bfa2c72002c3450e25000e18980030e720054658866f0b1e1c3c117886c80070c4c002846f0aba1c3c3898237026e000c330874e800b1444189800500b21ce400a8b25174a1c3202cc56116c100161898739002a2c9466687ef000a1c4c387865d0cf20d3c630810f02f2147c50a853b0a722824681852d00b233ec1938701106e18cc35782450a3a0fcc1bb8b070e76256c49f896108ae1bdc35e857b0c8d0dde711894f13ba272c37b86bd0af61dd4406861880b30c4c00a87ef141214b433c834f0096314c5928cc1141e0ddc22a847500b114b60d9873b199106ce5cd89a080b30a4402c895b12ca24fc4b08967192e1bdc2bd89fb074e0294465405985221cec4d0894f13ba225449b89cb17021bdc155857b171e1aa465287930f8500161898739002a314c5928ccd0a961584002834f191201640d9852d1993256c36a892498a713043d988168a5b1fbc0d9895b12ca24fc492896112ce1af44b0857b049e1bdc22b877315a21fc44658b51190506ce3f781b30e762684711894f13ba24dc4e58b4d0dee15ec46e8b510a5906ce4cc8949125e26f44dc84570dee093c36a86bd0af6331c3b98b510fe214c202cc7ef0656330428f8a0900b22c1c39d895b124a2f2422b88cb192e2f540d940598656147c50489a11c46253c4ee89cb00b21bdc2bd8bd50a5b314c2964a0993322524664845717aa331a002c561164a2d2c5048004999b0c4c330c0fd0e71105e1978836821f17e42c38661021e105c3128a9e999324bc1278817133224bc4de89b913fa115c36a86f70af61af465241798dfe1c0c0bc8e08998f266449789bd12be23544dc86d5049e1bdc28386bd0af6315a3f5c7c509491df63d1863686df1fac4dd413788de04ec09b836f0ef91fd612b8b7a8007000c3fa46ed8f9629dc37684809057024441549858b262172229c9850fee114a5e7c1b5179d018e03189309987320c4b24cbd8b2606bc28c49fd930e27f44dc4cb7929224bc19a895e9907255c56389608aa7154c641430b86161d62338c6f70af62bda2afc58f0c0219c2117c313002a163c33a85610abe1574119822f005e00f431885ff1add2a3e49f8a8f12112df65be896098a706cc5524b9b8daa24da296c6bd137e2684261897d03660e1c47e8c5318d624dc12786d5194a311428f8b9b0a59314e4b38b8118a6246a656c6eb12c1325e148893f121223ac4b089250dee1b5445c4c89862600542b0855f0bf2161c0178b4a98d70b2c1298dcc836718040d94c59968e2522195c7030656) (ReplayFast.packedGroup 6 0xf943258ccf148a211c09181fc821f195c08741958b0e2efc36f82db17aa1eec0ca83c90c052fa659187c687df161c269847111d2139c60083c50cee0fba5f2c7130e222dcc5e8c44508a12f3e3038a5a979b15345a648378b12192c52286ff0246011c10a88371835210e2c4862f088e210c6d4805d17fd2f262c785f90476101432580411b5216d43828aad00ba30325dac60101f5194632886ff1012108c4fd438d8c0a0e323d3c7dd0f4d098e131881c973f110409e870c973700342c98bb0971f2cfc5df48bb8a32175c5d8860311752e162f2875b17d231a25b2c4d3189d1e5615682470c7e1e545164a518c462c024c4c24f18ae2e62416c6ab0c5610fc31747d58d5611c4237841b8c5618c420d840e89a711cc238881c89431284252854d09a508fe1a08c9a839308fc2f981c881cf13c416b809f01cd0b1e35e824f058d15064168a508993098c680436d970600da0ebc97d15da272a0d8c95b1212249463388ca80bb075c02e81b1059e10920d8c05d06da075c3748425036200143638d2a80bb03f42a0836d0fde132415881d70082147c4d48913125e116416784390cce1b843e78a310a620174240c3450dd10db60eb87ef0902147c1b6892f13322964167843912ea2fbc4dc883313750db60eb87d506da18045f786dd05b213d23eaca59084b24dc1ebc73b12490db6409881701fa0c640eb87ef0902150428f8adf0d0620cc1b68827087224da1b6cac507ae1f6c413873b0bde181c4c489e083af1fbc24080fd0a82010428f81d706da0e9c63d8817063233041d38c7b084a0b643ea8adf92fa1cec4ab4a9b8d821f2c2af8a9b15bd1f563608b79104e0e1c6f987c90faa1a0c5628b4b9a822752413cb6512c11096144892b1352244c4dd89bf133225d43608247076620cc2f48b911372209c4de436d83ae1fbc07e85410082147c1b682b1099210944d48c49122626ec4ba84590d82091c36982c70cce26e43e486070ee626242be89bc884b2bc46608289048e109422c8b1f9b1a2572212c6c1115e1f4c3a68793084a0c1c3808633163e25f44ea8b25107229144e54b1f9a8e1cec4ab8b5d107229144b04af18f062352413c6070c190db63f7848101fa1504020851f0632209c1b68782953718cc58f86ec83eb1e5c3eb81f5034d157e3f987cb17c90db63418bc91981075e14480fd0c022fbc36e82d916fe13d4374855f06da1c443898b4b0cee114409c81d7086f09841f5cb231c21075e2a08add049a16441df86af0bae2e7c0eb85431b5201941dd83c396e21c021b6c349068e1c3433b8cbd07862874220843706da32d40eb83a307d5157e300866f1666157c2c78cb1027e2a6a413c91313322354578882719392dfe3748b7794fe1fb4548c349068e1c323f6ca7f0e262d2c2b2870c8ebf1cec4c3405d84b601741508545095a20742ca8b3c89031fbc2a580fd0a82010428f86e90e1e0014389823706660d2438686770ce61fb418c892b090226a46248913125e26ec4df89bd13321b04123857d0d521d7c3cf85ef168231cc46a83a712e9120618c82c50d822ddc548848111a61534468448186320e9c6438817071612041c389730a9a25c2548c6c106321f243a68a39164a2a441d3873b13c12dde36088af16ba1d345b0c73b16491fb615884c918f61fb4565c4591b211fb63f6874d19821b045928a9116c226a4624892f137626f412386d315952a4646988c711b22a4446d4b618e762d76360896312ba24944b286d316ab15f412386f501492c964d8893713aa2774548c2470da6323a3f6ccc10cce22bc3c1c8cb0ec71cec46e46678d82120c240808b13fa321c46a44c98562130463c851c8563182c5304097812e20720e1c2470fd901ae3b18e1d092e01ac00d4175899230c45e8404d8bee071c3c185f9009a1b6c27584e311aa00cc4af82c315222bcc0b38d2517f1013602689c50cce17e44dd85f7038e20043cc895f14ca24bc5fc82b102ea2c02026c5f90bee257c11f804d14ca24ba026c95f1376071c40087990f060a2436981a305620dbc53a81c904aa1624545816708e211cc026881d03860592572c1fb15c90ede6ed8051076d28be236846b103a1aac21dc39b0875255625d8955096d264e38681bf1325215e10b818e836b1abc517403d8b1e19bc0da803c8c3b163c20d8d7b0c39005e00b8856963b174c0ea85da946f37b42e9804f146d2c5e6f685db14f204fc5aa461d8c3a174a585c6bd058d2af61648bfc953f055c0df46f38de61be41abc96d000625720dacbeb0c6100b65e7802d036a1784120813b05460f2c1ab464f8006193c31586291b1201146bd464f800619343278d7b1b1218c23a4c4bd09720ea422a8748953315942b1870c941f1b4465749d788be2ed24c4c5890c961bfc2da842d88462a7a213c97d11ba0e9c47e4425958621cc4924417869a1c32106c267141e0c24135820d17da275a106c42d13110826632898e8243266c4b08c931295026e16f8d3f0e21015e51580470e0a109424940418082015c036c0030dd1010619087010e06109c1f2825500120104512804716ba01b45af40418082048465d405786421c04381842707ca095402b820d1456011c20b812102b232ea048c25506420b5c669827f050203f404d8091153208240238701084e1c0a54cc255064236bc67243e584aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c31b44a1919e1164469447f896e12ec2b5813d040e125a23bc52f0c9102161c4817302de0c5c1378a9b010a1e045c2442d9222116448643c39196242423b895880fb01f440e404b980a012a162c90f12260b144848b4d11890ec627f8636873f1c4409f870e871b26f44d489751082261a1bbc4e7137a244c47a89751372257c5c4894886e736e44a686f9135d0a6e14d899486bf301c27a433b885a1bfa197c0251286260c4948e2115a109e627385ff078a27fc222895484ef23f4139c8f50e7623aa027c81d0e1a2e341c8804e82a316043f181510b8d082e36c85d2804b009439c41918e060ddc380417986520f0a012c0250fde1af44b0802504161fbc35e839e822335446a78b590e1900963f786c1004a330202cc651106d009601285108087161c16a818900b207941098178804b00940888b090085044668980250bc6044436f4179831229aa088c2d505520094021804104161a4c348868d19da07f436e84c109ce04442c3847d021e1ba404a854b160e351c39d8adf0cbe232c492884510f622b449f88eb12ba02fc226803303461ffc40387fd0fc2202c3cf83b10a460f2431c8b990eb237e2088c02500861b74273804d09a6044413986b08223009402186dd09ce013426081fd19da0b54020820b0d261a4434685b70e8616e4319865506f60d9c61c87bb08fa043c381851f0a92064404a854b160e351c39d8adf0cbe232c422887b115a24fc475895d089a22ac3db8b6e812b07f402081790e1d0136006858d11d1010e021858d04ae060c197832900b6211c2dd40438bf2005430386050bba010410587ef0d1a010c15482cb03fa14743748b071a8e197c087873b15be232c492893f11d6257405f804d089a0cec3ff88050666202c3df8d930c722dbc23f8094821f0dbc3118a74809b082c3f786bd0d2a1a344b28ac911d6291405f4043804a134c2fc80150c0e18142ee804104161fbc34a86930a3a010c2c4858b0b4e16ac2bf89f11b56146c1838c3900fe104c37f851f0a92064404d8373097e152c2b2870d043a2c1c6a3809510a622d44448cb7129225d447a89a9009a1e9204ac65f0d2a1a4c348868d0e762b7c4658925108a21ec456893f11d6257405f844d00660adc0d187ff0ffa322c3f0880b076202c429183c9142d010e01284d30d62096440e8259012a010c13c8dd90e05010e14380430652016c37f40958b5e09dc3804043850e30e431283950b7500962a4802513320e941054025822217e468981110bf201043498ced153a00942ab886c804b161c2fc810f148e2a7427a838d0652010c36f82a914be314c0fe8ced0082082c5dc87030c66147c1ff87bb0752025426280250cba17543888233153d0096346869309421f7c539879f0fae202c3f0835f06661c4c2a58515004a183a28ac6930d221a3c43a88a9124624b45d18934804b1a5434986910d1a1a3c05a828f004a1cec456893f12ca2e8c4ae44c58d261a3446a8775125e1e7405a87ea86bf1a54349868d09421f7c3cf873b06bd0ffe591888a86bf232c63889248223010408881fd07fe09a65f2809b046f2b3c387813f08a1044621c826904a60b2c00a8041041607f468985dd0c0a15fc0888be516620cbc1998b23060e0ca4651805b01561bfc28f82370d2a1a4c3468849116221fc4a0897512e625ec2a68ca70fb21e9211bc6930d1a351c1d984a50fb617bc6398b068223155c088420b937e1fbc35d89e70d7a272c360891b0d6a27941af820b1362153411b8b091341082e2a580410006005470985870bf22dec23787f5021e082c12c89ff142a28dc5568514846f152c020854f0a9a27a44d0870f03fa2f3c0bcc713046e00e426282cb0136358c33d85870bf20fbc445876102f1131611b86450dbe134c2fc8b7317820d3a1afc4c50fde1af44e586c112361ad44f286bb13ce237433585f9002a26c429087990c8a18144be860711fa00cc4ea85dd0082253c4b382c30dc207f427a89dd09a60d7c5e0c57f16610d7e4b388fd112a22f443086950d261a3449b853306be2f9a3ccc60512fa181c47e80330bf227542ee8041129e225445e88610d2a1a4c34682a9059607f44b389370a662f9c4ee835f83460d7a335c7ef098a237435d89e70d82246c35a89e50082253c44a88bd10c21af44e586950d261a34335897d047627745e089d5002a26c429086df05520b2c16a8967126e14cc47e847d17ce068c019835f8f361e643a587a506be07325e0c7ef0d6a279436f87ef0d7a272c2c386b513ca1314335803711ba136435d89e70d82246c020894f0d260b2c16a8967126e2d344d086e907de222c3b08ded0f7519ae3f786b513ca1b0448d86bb13ce131446e84d90082253c34986dd1a26139c49b8967169a2682262c7ef0d82246c35a89e505ae1aec4f38041129e22f443086bd13961a4c348868d0d1e33b40fe8b09183e26c44ee8817134225f42908b79153a23f42ee85f913aa383c2628cef0fae1f6c33587e10bde30cc28185c701e203cc1fc8bc0910302d4440855c97731bfc5dc870097db16340c64beb8c463892522c6231459180e07982e688f3095c12c881c87cb07ac1d643c98d221a3c31d81e70c350cbe380870300b616bc197403180620fa204ac0030b0e16dc554865500b60d9c61c87431bce02541e28478812b096404a828483fb) (q (ReplayFast.packedGroup 6 0x18cc11d892f048e0a6a11dcb4f15be08ec39d88cb12ba14845ae423b936224dc4e586d3048e357462341e38fde204c01282910a3618cc14d8adf03c61cec4d8893713961b4c6ae823a83c725842bc81e2853726a44ba892f137e26e42f486d3047715e462342258a22070c07d84670fde147403c846f1026115426981db0472354434f8d830a3618cc11286f30df205da11ccc1906e608ec37a8d850299070e2888cc108ce01e4237881308aa076c19982db0dc21b7c25486110e1e053c11c80950cba0b7c0e1814d0e7608ea0e1c025040a1cec49b8247038508ee4d886f513b908e603c81db029e323456784a90e1d08964a3894912962504290883883c7257c227892483b7350c38981e309a61abc35584a90aca1c3438886dd0dc22d0c0ed82da840b24bc47a89bd12fe26fa0f1c47308e21c4c2b2856309660cf203cc0790fd9071662683cd140501e62698a7f189a071416d86e10dbe17e458d8b7700f20ddc4dc89bd0c6a26fa03cc1c508ce0b6c36f85f905221fbc03c873b0449073619588690a35071626986011a5e10220e1c6d3004a11f40e181c50afa23ec46d89af12320afc5118b211459071636987e30ee61ffc3e48b011142230c51188f2838700944c788ef131a262c5a28928829f03ec3f2814383fa016207dc3cf0c0e03ec0a181c50b16070c01b814f039a192c20285b5072a0da442141c388e200340058b8309ce0ef416784b7097604f43b4414f879e1fbc1e78143002a2b2c0a741778e7626a20a7c60701f60f3c0a18015038a162c01b81cd029e05dc6608af1144625745118d8c82ef053c1e7860701f6050c00a81c50b1600dc0e68813183215f428e8471004a26fc46a895f1352017c4ba891301160aec62485e9090a0dec2dc85b502ce18cc0e1878f0bde203c30c83f306f20ea458a86d3087224ba0a7c3cf0c0e03ec0a18015038a162c01b81cd102630642be8471038e166c3e487d308061e4c0f189bf11aa257c42988b51352017c48982bb1892070c0b385b70c66016c4f78619040a053c0bb877902120fd43ad41c39226070c581892f167a22ca0f1c3cf0286005458f860701f61e0c0a181c50b16181c07d8037039a1484660874d079e0054012843916c22d720e6c607063a0b5418f41c58286078c0e681c51695074639d89d4839b073430383cf0b1210140e88c2b1706132411d41c5838a14dc0f141c5828610e41b681e3039a0f3c00a860701f60ac411c86df03a21d0c2c681c518ee286211cc0250e3e24f44ca89b711c60a6c4f189210a422d520f1c4390c0e0f3c0a189bb039a065c07d836d125e1b4c0be892f1226091c208857514ba31620e6c3cf0286005430380fb004a07340f1836d04720a444dd89490aea261c4d4892f0da61e2422c86f90ee60ac42be823b1379078e07d82cf170600dc0f18ddb0452300c5dd881c8473109430380fb02860db420881cd04720a441e78015004a0ac411d83730852059c3a18577089e330401287631b1a0dcc22c8521144602943a686d31a8e2c92227c8cb121225744b18a2308b21b4c6174411922e10444844429852210a44658909066e2572214c2910e760ede4d888dd066e246a1b6c60701f60c7416a836c84730f3c3f741cd879e05f602e8da682870f3c2c381cd0992050c40e817d035e290a0a1c1cd16ee01041e7860700ba161c07d800d08e20f2c2898279167a175c37881430b0e2f2432583951566223c2144143828619f40298834839b161c30380fb079e08e42eb8baf0bc210242698279006e010c5a981cc847308e430383cd0b0e2ca407d83c5006e0edc16783cf07961d0c0c4823b05221fbc227851d11aa257c4a48575196e244c4de808b0f121e4418486f70ea21d3417282e703ce07ac3748975111222d44298025000626a422c8667090a14941be8ba6889f0f3c30380fb078a161c1e5874302ce062411c83cd165200dc1db82a9059e1fbc14886e919821b74001844f0aca025439d89b1066e237211cc3c5079e161c30383cb039b1d0c0e88bee82871b1c4f940958b36257c27588cb09c62564273896700061c3c4ae8713012a242451187cf0fa628c43c9814312c62b242d38b771a7a1b7c49f813b069a0aa412482db182605f40b384d30e860f2c25f414389c60254389870f0b561ee43c0876b12be13ac46584e712ae256401284c112ce16fc0a18acf10460164303823a828717a42df800312ba242451187d30f261f24045852108b21134456887b108a10ac6a8896516ba15f421c8005151e23ac49f803316de0afc5538bd707b60e0c56681430eae17040248239039916ae4b3895f09d6232c27389570982256401288ad10f621143e587e1101616ac00a896312ba116451185211212120c57680410112258449f86f30dd202540fe854b0aca158c4b285030a0a2aec386865f01e227bc10e863b0b0102562758bcf012916ae3e587f312be139c4ab896709d6232c4ac80250b7e169c2d5806d12ba288c290890915da2584564804d09a61ac42d7c25304b237b410545ab89ce1f2c4af84eb006e232c4ab85ab00da25722d5c60112b20094511852112122bb402189608b4f161c2c78cc28b030fdc6d2456b92da1b344ad454f8b1e32c43378b33027e114404d8afd0882280a2a4c3b318ba2b12297c4e308fd146e3808b6b1771145619a8988898b) (ReplayFast.packedGroup 6 0x2c64073812f010a2c2406680a304b20e742d084010505021607382d709e22c64097853b0d920332018c2470af20ab42f289d080431414281810b06ca282a00cc825010a268400c8b091235006604289a1003223f44b382b904ce006c279809113aa033c45e889519aa1b8436e8a3f126e17744e58c95048e068c35f857902e60b84086806d06f626c4010836908aa11644c78b0d1b3a1ffc06c85a50752298a010c247034605bc45e889505c204341bd89e702e615e435f82b907aa185c0b5898f071200840848317011a289422d878f147636a437f874b0752107c0188dfa804322f4430875b0c921d545068021105d05be35f82b902de1e2c0b8408593ce259c00d84f307aa02444ea80cf117a2254430849d06760edc48d825f004a263c711801513620e9c2138cd51aca24dc12381a30dba28fc2ee89cb192a0da41708617137e04342908389010a1e3c3c88a310e961d3431f817108ed0cee19d891b076f13cc54a433b84be263c26189be84bf2eac51f89cb0d7e099c00d84f307aa02444ea80cf126e0e9c2138b49192a17944d8845f06d205ae05e8323062a28ac37f40bd8e0614fc51240918dd20ddc00180bd0122360c11c8cb1068a09e2048c0bd104a279c1bb8bd50076097412f89cb12ce23f44d080031362117c45e889510c20cec31986ff0e02147c183816b036624dc13c89dd0af60de448d8a95012226fc4a7854d08ea14cc12787cd0f490de612381730ee622420b5c82513ce1c0405e825d1396000c4d889a105a22eac5d089bf177205ac5b58d2b068a173c388433b97aa0ddc05e825d154a272c4be88fd000626c44d0833b17562ea44df898f08ea05ac1c387cf18ea246a19dc0bd06ee2f5401d825d04be2a944e5897d11fa268400189b108be06cc49b827913ba15ec19c891b014626fc214898e8673091c0b98be284f3163c3378cb11666153c1cf83471326114421e871484bf272c01286bf1756028c48d425d8bf22e845238c870bf2161c51f84f1153a06560ca8bb71175058e27886e0817b090430088fd0bf2272c2758163044a177405e86e9000626c44be806b126e22f444a886116ee2a5458d86b10fda253c1488d830dc2246c4ee8bcb06662e04154896702e615ec42885a315ea2ae43c4837b070a0dfc4c786410ea214ec558863702962e9a120c4eb0db902f62ff8bdf04f202f46ea422586f2172c05e84ba82c713ac5da8a9305ae291c48d88fd08ce263c23789b108aa16fc4e5817302c62f6c4be8225154a0e1c29084d516362abc2bd89dc82c7259c2df89e917b61ca4112406b85a2030403586af1542134a035c2d109d62f0c2f383cd00d604fc0b186ad067101ae2a2806a82c713ac2f383cd178604fc19c824104ba097c58b406b9bda12d439e402f827e00ba00dc6c313ca006c4f486cb0d9a1b3c4ea89a1126e17fc27383c5089e138423380c306f209e200dc6c313ca058c4ea86d10da6268449b84e70036114c532891a8037058c4ea86d11342119c36189e50da624dc273850b11fa000c34689bf178a2eac5208a6500d6272c48d89670ac615940b9870d0696353c39989e700e62ce44a78c8110a22eec3c7801b14620dec5fd41638d8627945ed81630d86279452c81b282c71b0c4f2816309da13220b1c8fd0d8627942ff800313621a744c784b7134206cc4b384c909e623744df82c30a42344c48d83b71a3a058c0b989e70676272a264c6c30f66279225bc6c317b62792227c6c313ca1b3c227850b126d114e4c7800313621b0c4f284e70d3a2f6c4ea86d30dba1b8415889370c0a0aa447e8be1139623740b98337137d0f7616883dc889f1b0c4f286cb0d9a1b3c4ea89a1126e17fc06dc3c501b62b6c2698278885314841c385f5157d104604f8c6e84571ab459d83788293052402a822b10422a5a0c9c601059e064a204c411118e241415d892487f713c416c8c9084f309e453e420f8c020b3c5c18b95006e064e61e8ab5041e064a1dec2cf19210ed619386db0a810e5612b85ae86f316442c9881c847301b411c437785b22fba1b9c713143a22141a4870c86772ddc02085f906da161c5f48195177e096c5d283450d0e0cea1b6cda71456195c668407384b60d140028711088a2dcc33d8d7f0462312c182832500e6040a1b4c6d312ce246c4d888fd13ba0fec1238a05034614342be87970ffe27a45168b0f0b890cf6484824706790a5e03c84d30d5e0b4414b83b500750cf64758b4512c90afe36e80590c21089603c84eb18f2089214bc4eb08ce11cc1688538844b26ec03c88f5044a0b4448984eb148e257c4df89750bee24bc23389fd137205cc14b85a30af626f43938b1b13890a5e4df895f061225245bb872713890896549807980f21ba20f1c3051b320bf20edc6af0d56114a0e1c09511962e1c4624095812a0afc15d88ea812b242416188e480f31154269846f08ce01e40ed83330a22204c0e18c4d068a04442b1851b0e1e18cc32e844303c60a5c04a8373004a1fbc660851d053626a44de8949116608942be85750f1e1e2440787510c320c7e27e863685371cec14d8249129d0a5e14b84bc85371cec4d888dd129e2e0411dca23149e2b0a112c95f11aa25244598309011630fc56141e390d20caa0e1c46700f211bc288881308aa134c0ed87ef1982070c07d822503c61a7c02e8d510dfe))) (q (q (ReplayFast.packedGroup 6 0x7ac3f8875d0f62066428280f1009103fe34d86970f1e1e2451887b10dd60ff428140d389a21a74346826f0f1e1e443de876f07b6127c06940798d8625a434d83c31196255c019859b038e2df44b3890902e6025434e869900f2138c586895f0f7213742268b6f07b60dec1d4887d01fe125a1f7c5f908ce0fba237c059189d11b6356880d08f10ca6194845394560c9c2294329857e11b402d80a1065212642d9839705d911b6237846d04fb0c5c2dd827d0e0d0c5e2c6831688df0afc24c846d873a247a229c53f1456016c0c58453050a1ab423c83970b75114e515818b0a7e016c24885bb03020c5a1a3c70f0e220d1c54c444f92121cec48d444b8c4605c2218c9b1021a288c48d40ff9a16349c07f442987960d32103c20718460e8424b43af8896198c1d783f70aaa10c2213c45f07a1108e22f830d004a0f4220fc579131110064b388fd003627b44ea43c38786255a1f5c2df069e29e433c85da80e31ac442e81b500e2374467043e584ae0faa1e8c6d514690f1e0d18514878b13f417343b7884633a21c4c4e305a20b2c2b343838da6091c53688728703280c061829d0b22176a14cc6ad053104d653c85d880170f2c3624009801604d4004400b8e3a04d400542a585a22162107c2a5041d00b6167802c86fb2c6c2a740bd860e02f214fc2cb04a60a7c51e813b1ae90da6165825303760da21bcc253172a1ac42c8809886d30a7c51e813b00c10d9627687b2831b055c0c6434d88f21ac219dc47b004a121469d80d2867305c43538b00819b13ac066432f81861672032c39b0842019461385bd008a2fb218bc58b01310c3605e8db5199d0be627886e2811f254c047800309bd0bb623c8284857f122c0c180c08577093c3a287410eca37e418642b789c6114215ac0c10d610a86330848283eb1b4c0fa427f8d7a1bb2136c92b065d033603580cc84c7000c6c2425f8d7e0de212cc6bf067101ce001807284031bdc100402b800600aa0a0c5df0281029636080a4847f1b54568423b8da215220fbc0250e4107ce36282b483c71af421441b7916615d2010c66f004106b63698794835315f442f41718da628b20b7c6bd15d905462678c5482371b542a9410398a6131a080c0c715b903fe26982f881f3134c08040f584b608fa072ca010d89030623580c08133026440e40c981ea2072063c0f91039030e061881c8127024c40e40c581fe2072037c06f103901d603a881c80e301c440e40c188da207203bc0771039019e033881c8017002c08140098012040a053c009018d018600480c8809f094c030804f0aca158c53c82a10a8a07dc598404f84a6013c05382a1018a320438b40a7869a29e2027c0a70c8a094c030805300aa03041e084a71bc6013c51481890381030602a80a70c8a094c03080c119ee0a740c48b970381030605380530c8a094c03084b916da328c5bc84f8814f094c0308abd018234a41a6834b078e29e436384b9014e2db427580e5038220ac40e40e58c2628ca030c6ab0d5e119c23984d308e2054415182a1036e06b46158c4d0d8e01840da80a70076046c0b840a7878213a425e406189a61abc0a882a3054206a41a68473068a06b4233816f014e01840f180e101ca13a401d41e380061cd44d98991123a25a44a889c111be0c24124823a83531abc0a88473054611c461581e304fe06a20f1c6af02a20a8c23984711856047c14181a982de1ce20b8c6130e8505be1e8829682a31cd425684d308ce03043228151018a009423884730d5e237c4c8891d02e225440b7896882e3000c144834510d6078a0b7c2bb0116000c4d98309049209b43c8874d144627020a8c84d052d04be24386dc821b003c46e410b92ba11644ac40e7883a14744c340d98c86232c47582b71249028e4a4892f12be23545a689988123192c288408f8dca221c4a94069951601661308262807b12742a680a31c2500862c7884b0079006629f805a801f003c4c7801912fa039c4df84eb134200940488015136214844ea83b30982283c3eb87cb16d20e0c1be837b0a9a20cc4e587df0f3e1f6c2f787e114ee1b441c08459019e22f444a886112ce14dc4f48c87149623f428880591866140c0a8810b00d20fcc39f80210ece023c13380d9057227ec49b8bd700e6253a02cc23900520162074c5791395039e1ef800f131e024400a89b108b2009400c89d50dba2ea463c8a950bba24dc15f836881b3259c47e89d50346332c58785c8819b0304168803b0b52046c074400f801e01b44d8400f801e023627886dc801f177427d8967001e2eac49b808d1236091c04889d50da613c400c897d117a22544308b7511fa18442d68511019a0db43f287010f2e1e6c4a78d8313ba0c1c3d185ef0a6615f431b82e5160a06a407880f307c9003e27886e1104a279c5ba88fd175624dc278801912fa02444ea80cd0f2e1e6c53b85ef001e1a4458283a91c1e26842338d9d01b212ea066c93713aa1b4c37d836d1145003e41289e7011a246c5d5893716ea23f4156824709e2003c24b807f04da09bc5c08173129e0db44e5400f89e220944f386fd011a246c5d5893716ea23f4156801901222754525853b048e11542358369001e033424d807f013a09b41838558819b11ac29e8a2b0ca60bb40f9882d081d028e00189b0811b0b5c0b14085813e0b5c278803b01d6) (ReplayFast.packedGroup 6 0x4660498199169e286c3fc874d00be26c44df81058a42075a02fc73b00bd024e08e897c802717fc009802795be25d2009c5110cba1ba4388870f00c22a6411983470a1217fc2fc8601004601b40138b0901262cd419684d30a5e03fc6c78013049e0f4c4738931125e078c49440ff92c2259c475896512be232c09889588027144432e86e90e221c3c0308a99068e008c1cf802701260fac2c886ad166a134c11985f9065a01b40bc81050c022c2406c85090bfe0ccc2a585dd1b1e03fc009807f10ba2d7c03e86db197602ac23f830701ce046444a88bd021a277447e89bf131e00cc0a384590a4203543b687a482332c2413383e7093a306431a827701ce046446a81e30315046639d89fd0a621fe43df868516dd03fe32e86e90e221c3c0308a99068e008c1cf802701260fac2c886ad0bf22cd43008b0901b214242ff85dd0232261404c80e7044a03fc22c875e81ff2c24073873b01fd0466288865d0dd21c4438780611532008c0138093166a134c11985f9065a180458480d90bfe177436d847f097602ac08c4225804a043447e89bf131e00cc0a3852108b20a8208ccb0901ce09dc3f78459023204344e58033070e0cea08ccb0901ce1cec34083e713fa2842049c3cb0962172c1a640278a22197437487110e1e018454c8233068e158c2ff8601007617e4011839f05220cac08c828108ce138c29e86e105520b6c11285db185a0f2c25a8497012601fc0a58c5f0a220cac1408a2b0406142432e8711066601b42ee823904de1cec4b0895d12ca18d4013426f91ea26f44dc87a112bd009e48186bf04de1e3c3c48a310e961d4400b8893004e0dfc1c2828710e2131447542878dd62b4a137c6bf0c8e09bc184817311d50a0603681cc8233003c0dc82db131e0adc37040618bfe17e430080230a221974374871106660e7c387806d0bba08e4228806102360464131c10d136226fc4d0891b039324dc45b855c823725f44b9897b11da25dc4b88a09124e242c22f828082331ba432e8511073e1c3c228802300c2177437480230c0217e44e7806d04720a0c13182390bba01b401186010bf2273c14183d70bba008c30085f9139e08e403682830236240a049c4f10232024c071411b8bba1ba432e8711073e1c3c01186010bf2114421589cf0daa117c11c806d05061104199811b11f624641568173048e0a1c196819705161e6c3a581c912c90a1e36a85dd04721a0412c411b8daa117c265865d0e1e152c33286350af60a1c41d88a510e2239435f82470eee1dcc62287c50fe20dfc08d84a30b3e1d9405b8c7c850f15ec31a86d508be096462f4283935223d44de89b9125e244c22f8635050315ec36a8258847b1afc22f82af048e0f4211dc911118a24142ae8afb18e10186020809a80471974374839f0e221c3c03685dd16720d1454c870d0a1211040118cd5001e0b445d588170dde073c30085f914060a6407f8d850bba205c0e786010bf203fc0308ade81ff23d44de89b912be261c4fe86350af61e845088375122501860e785f90c022c1c340873b0fde2584475857b03c5008e32e839f16721c3c54c854b00da1774011843914b218041678b4f0dc2130411d8061032e08f408e8d470cbe26bc07f899e847b25f44ea89b101fe2682030c25315c20a7c25980610b322cc211dc1990cba1c441a2870f16722a64284854b00da331412486bf039e27744ea89b11342383c22f86d10ce1073e40980498cbe2c1a011c5110cba1c441a285090e1e2ce454c83330a9601b42ee8049039e08ec0118cc5049208f444a8861117a04344ee897d13aa23f44d889bf13422e04707803309a2117c418826b8fb61f643de87a50ae20f6a11ec11d00be351c32f88fb135e267c29688da804716fc2fc8023159108ee387839f16721c342208a990596299427a820f0c22034c50180c0841f15fc15f8b30839f17fc3028199938e272432f89ca8093144432e8711068a14243878b3915320e7c03682390b3601242ff8199059629940bc84ed076a34940c78d0500c228f20ccccc51832101c0cc865f11f21e844b141999362117c20040498b361c3c1cf8b390e1a110438883450a122a64199854b00da08e43088a0303320304069832b0a3e3064024897d11da255c3d0890a8093306413b859b009218d41f0889510c222f44d8896713422e04428824908be1e343d240498af601244b38ab9123501260e7895d12b624240248249132d073e39d87a11225066603684f514ca07320c5c90d119e2c244c140eb85ae13c40758410823b25e432f897a81ff117c11d40d386f2225a05fc43d0c61007e2c78b7b08f20e5420683cb003e0c4a016c02d041d02f61678bee812b166c5648607017d021e043818b14e2125c140839708f1021e141846d050d01e62a6855106ad01961cd860509da0fc41f6843500c901262cd81c716fa259c48481731196025434d887b108a22b44ab83c3006601e44ad856b09a2000c4ae895f089a034c0408087017a1e043dc81cf16de0f64024823d070a047406040bd82e61a7434687f314ee1bac397826b12ca02f44b540499212071c04a81730b362df40198967089a034c043808100fe1534268869d0d361a64346869710f621144568b6f07b211241bd83850932147c397896b1456080c3ab87470f821cfc3d580ff04d60c1c18d88110dd6)) (q (ReplayFast.packedGroup 6 0x40219cc9c113461c2c2a68003136500c6018879681d303a44ea42958c1a181c0a142339472281c19c417f82fe0572112c2330449029e14a8233014d0aee14a823305750cee11982950b010c2e119830a86370a54119855e83eb08cc0fa427f84660a5413f41a78466069a000c2950001094614a825085d308cc17442f3852a08cc5d342b7852a08cc455429b852a1d0213dc233052a1e920f1c2950e8905fe14a873e82f70a5411989f482cf0a54119876482bb08cc3ab413f852a08cc55d407992be01e44ad408f8982131c67384cc80c3337420c813e802f1444047881304ae1ce4374815d0d621154001818302f6059c0f185dd0bfe009c00b8b230fde2c2413b8b1b01ce03fc03089b1137e272c4ee85210f5d018639d829b150214c200bc7390dd2095c0ae86b103c617fc013817b0076177422a8003008200a4284870902fe055c0c18167001a34c40758a2b061a36dc030836901b21c0c319809b055e09ec179824f0dc2176c26086790e1a049415b895f12ce25744b088eb12ca232c4ad857b0066157405a86d500f21f5c68687e11016067c29186190fe60a54119857b002e167c1e48580856f0abc28486e900060adc176c2a113610ade39d88f513320a6c3bf8774854304344d08bcd137d0a6e39d8cfd11a9078e001815d02ae00342eb86dd0a3212ac17983651645023e39c808f02b30104288408f8e7216fc0bf818302f60a6c12b87390dd20574358800302ae060c0ac817b001a2c8c0478a3d095a2992047c6e9000600a4284809b05420abc15b83330da6078a014c2390052023a15bc579007d0abe212892e85431ba400187130e222a6425486750dc214440bc827b0321078e2888b0901b200e401284550b7e1ba400181670fde0a6413d87030e0206441d1863308422dc43ea865d0cea2a64386871302760a8455281e3049e26243b981a30fe2167c47b41e3925a24c449788e703c6249a150c4e717a60fa42ee83a90e92170c12787ff12621fcc2cf429b8a2228ac381827b0dbe1b84276861085331b7c37084e70c210a1e318843d0835023e143808e852b222444a873b10f5061e5fa8187145502ce059891280e30b2c35786ab00e2049c651428789be1be44da411d8c0200d62c7866f005f174c08e802e802308cc0088c1700690a063558a8484df114c24c839d072e30e4176426b9a4205ec060423d807603aa11dc08b09b62a9a119c8bd115a1cec45a4229802a180436e422591322194287421d872e121c39542178da2258a104c38f1a16125a062c0c50605081e3f486fe827f00342cb813e840b14d438241dd842a047c02341d78c0a298202ac589080a192c22385b50d4a0e641c88055103604fa0e7c2530ae611e2043c09f010d072e0b38aae8333138c523418b88ce138c59384bb027a081a0a5c0310ffd01c6165825306d201c209fc62b0c5e10fc20740b3840a26ea057c605073629a406f8d9c814f02cc057850e810b2d44042405780aa0144228871880931ed43eb87cb117d00be387802f0e21004e02b8049014e004c32e86e90296144400182390e1e1c44199813f0dbe1144154805508822a8c04d85d9175e15dc2c98041032e06fc1bb815f0316361422f83a48317057c0cc8695039208ec35f89ab0316235a0e4c99b0d7e243a0ccc15f074a06640c58d848333232c46388c50daa091c62b8cca8317317c0c587df0aba0f5a0c5c79f16820f5a0afc999125e26a44dc8913047a23520a5c6e90092004c32e81478e1e1c441a5813f0dbe1c3414a84410bb104d616882f8826316e40ab8bbe823b110438741198d5a164c2c880991309035e23384e316b60edc24b40578092029c02b80130cba035c1a8815e81af1b743878711073e29fc25781348093035c02480a681af351c053c05713d208e432e801313ba029c1ef40b18fba1e72053c00313621c3c388839f0dba1b7c15480a70082344c16a89670a120d3c04d893711fa08cc2288bc5095e00944c785d908b227542be86d3078d029e36e84c10e220ccc387854b0dbe0e7c4df80031362043400788bd10c2225448d80a71342114402f845f08820d1414a82cf12ce14242ec88fd061209244ea80ad09da25f4707847d106200cc13540ad931e148468e40a7923626fc001800f068e2f144c7829b12cd024e3bf8af280eb16442c980988027004c02bc7090a6e057a009c6e90cba14441cf870f00ae114400980230e220ccc03682df008233140e7805f821a26c44df81c91341015e00980230a221974374871106661c3c2ee8239068e2a64284821d00ea015c07d86050126029c02f889510c222f4007810d13ba23f44df893701b200cc26e81470afa20a41278b5703461e5c3cd879d07521e8c3a5876f0396035406b8167015602c4056807f075a052c0f5816909a60b9448d84bb060e227a053c0131025015e009807500ae017c007407592ce259432f896280af004c0cc8b4f0dd2144432e870f068e14242b18023073e01b42ee82390232182c27380390dc20b6c0bc811d1b6e119c2108ab70e06015c10b881300be006c47e89370df6068c3cd85ef0b4a0ea41f484e110ee21e40538074823b0364012811d1026017c00d88fd136224dc22c83c68233144432e86e90e221c3c54c822904660d1c009806d0bba00dc30883cf004a0a0416a81dd02ce046408ec2091315) (ReplayFast.packedGroup 6 0x27c1788047011e1abc12a847905f612641b38c39123e00840aa8658811f009413586b0808f09bc012813b09ca13c4047804682af09bc012809f0a7a28ac61c861502ab0b4c5ee413b82761ce2043c09f010e1b9c060413b82761b820a4c0d306d2030209dc08d0c0217fc2fc802505520b2c16b85110082044c186811908ce11fc09d84288233004c2848693055e009c374809b06f204940808119137e259c26e80c48233009c05086950d261a343478b07023223d44af89a90126214c4cc8775196e0fd41fb819f09a22d343cb817b09fe1e8c18582e682331a54349868d0e762574422807912b6157405a87d70fbe1f84405879f0a460f24111833a8203235405bc8cb0e760432046c08d0a21025e0f78024811b089404b8101016e023405840bb92361afc4e540b1804a032c5e281c90dbe0d9401b8119055202ec16d81af12de055438182190292065c03680b0829305240ef41558176009429a8a2b0162084c6794119855202ec01286ff0e0214d451580b1042a084467982da811b00940468224816f089401280b705ae0be205bc225004a0d9408c80b7012e04ec3588395016e089404b811902761ac423c810104ae082c1b3802502aa126413a86de82ab02dc112809702761ac4012815504ea123c3714155804a089405b806d012e046409d86b108f2040412b820b06ce0ea424b84c10a3e03640208509014200943498691061a36dc0098633004e0abc0aa80a318320314465884512ce257447582b7089a00cc3db83da82ab01e419a81550e7600f20aac99906a6235201ec03d134104ee01286ad0b26164404c8313004a126465986fe8233296c1124101816e025c11280250202296c0694101812e037606e8cc081db064c6de803681bb032c35f8826816f009411280b706ca02e2065c9b90d7e244a05dc9310d7e2412058c6950d1a02c435f891111022312058c91511ae02c405a89a6816f00942338225016e13b41a884f1049600942338225016e13b41a884f101b20a040cb84c108d20284349868d0082142404984250176031639d82ec8177009423384690d2a1a34465895d1102256a049c0d9137e25d45a388d512be23d40198092816f1b7411240b193561f0c4984097844a009405b812f044a025c0468024812f009405b8225012e123436e4097804a161c05b839b072e02c41378225012e0f3c16d8a68812f09bc0128587016e0e6c1cb80b108120e745b38225167e1424358806d0d261a345d88375032e058404b849509820b1415780bb01461cec1d288cb12ba02d44d3855c81771a3434780790e760cd45b1837f135102de1128587004a16d443785b90caa28ac66b80b70b0e0304235815706ca2ec205bc49903ba1c0a058c0b90e55023e2c885930d5a0b2405d8dc50231011e0f489691346163c4ef8593004a164404c86ad04de1a4c3478939008e0ce404789510642334c64f8819055223fc0c7890710ae086c18180c50e0a0ccc07680b0811f07a401283391272268c2c789df0b26164404c86ad04de1a4c3478335011e03b4065822b050a206415488ff10ae1c1410280b18a3e26cc1fc83f70a0a02c405b40cb804a30e46a28db6811f0cd40f480250d560ce44d1858f13be164c2c880990d5a0fcc13788650d2a1a4c346868f00fa02ac0658307187214f426b808f1366128c3eb87d90f460f1413d40cb815607a42c789df0b2600942c880990d5a1aac4e688650d261a34347822b050a206415480dd11fe063c56b84951842055410187970a3e26cc3f083f907ea0bcc282404783d225a42c78593004a164404c86ad0d56011c03e80cb027604041c28950808f07a44b48593004a164404c838512a20c840648c9f04560b740c28a2b008e3514382438583d2237c49c89a30d26141c3ce87c506721334577431396be28aa17dc4790d5e0fcc012853d0726126424983131876027c27b422583d236ea050c1e91b7608942888025014208940128a4105f61ba21abc58715d22a5c5c942fb8a22089417d8357004a11841e785dd0d261a3434780030dba1f9436f843906da1304154850901360dd4162837900a20e7c33d858706a21ac45e58bb1032e1cec62c8cb71352028c1bfc79709fe1df21bcc4510e1a1cb438942c5858a24121bac91b0a66017a1abc02508c20f3c2ee86950d261a34465895f12ce256c03c895709ba17a44b1858706a21ac436f843906da2f2c1548925176202d46428aee85f700942ee822505f600e4032847d19fe161c012803900ca0b6c05c86dd09c622ec14986b085f700942ee808c8303126c24b8a2b03020302057c0af00c908960f4822505f600fc01285dd0d7e246c2f8890b09da1b72112c2250e710a2e14585f310cd0a2e47e85e513a908962ee8025144e13b452d8aa48173030423381bb050102de34a868d05160a340cd819f016e02e41124351835e030218bc31712e90d3e06f8038869725d447a85f7137d0c5e2f689ba835f06bc5cd41ef89da07ba13ec34b082d07be012839b03de125c18b8bf283df009435580c1030616e20f4c1ef03d2009405086b71ae109be01280a184de009422980a10e0d09be61c839d0caa09f2050c05b004a0afc050826e83d31acc4b087371395029e0f481eb014d09f601282bf08a609f424c426f84de16cc24c426f9b5a0284137434d945e34da034c7c700d2)))) (q (q (q (ReplayFast.packedGroup 6 0x8c411a80f505fa0454153406984c2059202dc5fb0b0e309c1cd8aa900b62fcc276817b0446037c325818100d21c6c337846f0c9e2c72034c5fb0b0e309c06f864b00b62fcc276871b0bf6161c61380df00b62fcc276813702f6088c50f866f0c3a23245c680e500d22b0206fc05b01be11bc0c0c5fb073605ec55483bf0302074c2fe40e582f617ec1cd8aa9077e06040e985d881bf05ec1cd8a4d044617ec2c38c27085e220c1a680df01ca09920bdc5fb0b0e016c0bd81cf0d61060602d839b0bf6161c61383bb187610cc210417b8bf6161c1cd8aa9177e056c06fc5870d62016e1cd842f0bf62aa42c38c27145e060c0c689db00b6037c0c0849b1482220c337871a81bf13b439c405b891228bc1cd85fb0b0e309c06f805b0caa00e463640df891228bc2fd839b0b0e05ec01c80df183e0d620c1c39b0182060c55442238b1a10ea10fc6f90be615ec31a86bf0dd61fc43fd87f308061ec415b8793102a1a8467185230ae22f5c345821f0675086e70d8936842f15f431e41db8cea2a6204ec2470445016e02d809d0301069e1fa85250a0500ae1ce83970736119c00180910b121ac40d3802a832b161c2fc8194837b06f454c400b8cee19e46f5827d0e1a1cf42e884d31956002c25f404f98d62a64027827d0cee0712027c2cb04a600b43c28c43009e23820e2c27d038a0f342698381097d01ae10b895a805b076c035802c830b17d40c241f78a621fdc0fb421993fa121210ac47b01ce1cec159847b004a144412786f90a4211644be82a101f6272c10889d514be246c5c0808b188108463698b0a83b31be407382e105220764489890b121a10b4108891483b31be4170829103b2084e07388cd119e235c25088d50423148458541d98612102437c82e10522039c3f7802508b2022c5618c410f12076429342058e76040466087ef004e0d740db88f514f608ea0f8c61106fa0caa0bfc3f907ea07ac0f3817e833b18d437588b90fe2117c23184651472100c541819d035207c2101c57915fd06d63f18140823f094c167881f15aa047c0da8a2119c22b620a5c57902962c02018c247006205c209dc4ed027507c614d83b883df1b4c16341e98cf22f1454c85cd164d07960288349049907865fb85870bf22e3a01ec03d137d045608a800883bf26f44cf81dd8a9a075637480031b2107261b98556835f25d460489ba834f35ec12184430c51041e29e8a2b0a6a36a408381f0834b117c62487e282db05b40d3419399aa18445d04189866604aa0c3c70116e206420c2c4d510a903b60ed8b9501d905ee43785b507e205ec559865a82f716d41f883ed0c9a3052021c1890c0e0b540f081e5044e010c65c8ad5057903766a7870f01ba1c4a0bbc7e505290586591888c82ab270c35c89b8821f0f3c28840dd8816043a04bc39b07da0fc421a8cf518b62fca032c0250c0a025c032401980321442047c73b001d021e27882d7010d0086047896080330094010830d00320372095c65d02271c44374410f87c60d52050c44b1135008601087390dd2043c077801917ca0ccc036801301420094349869101ba010428482df14ca344c26084ed0c22058408989bf021a268401e815513a9044e012873909da130400980210256044c03c817b02ee26b42a689ba82f725cc2a6897482ef094c34a86930d1a1a3c1d982cd0ffe20143d187c5094a02ac52a81d511820c1c17384ff02ed044e6a380a10226009a0b0c9c713360e2c0898976821f006408780dc827f368c37f410f8dd2009439c8b2b00420f3c2a584e300da004c050868d008236dc53285090c662adc08787030a3e04fc39d86910d1a275449b88fd14a22f9a09fc0250d261a44347895d108a2494408896311d62c043ff87e1101604fc4f741578f0e370209dc39b109e30443028c5b093628bc1a7401980321ba2057c3cf00ca02bc01c4095804a0f3c04a884f1b7e019204ac02509c603c437040198e7201b41378021014200943468a4106da1f9400c8913135225d404a83cf14ce043c078c13b072e0e2204ac739004226ec4af80130a12028401286930d221a3c5f280ef13320ccc04d8a8d17561ffc46a87a30762336a00cc739003200943f28013148201b40108095156e055c01e80f1135a15344ce41578e72004c01080a10d261a4440980f1021a26840aaccdb12f903c601380f1074903be11b8be4812b00845a580210e72009452087e506da006437f8c191456085413780ef079e138c04a859d1bee16ea04ac0250e722cac53382a909c62f142848a4100420fcc05584b5175a04ec6608c8d001e10940aa879b0bde1cec04a41558d2a1a34480828e8277119c1c489f9065d03be34180210e7201b40128a410fca0db42848019060e147c60c8a2b0406004c13786950d261a3c24e8be5066603c44b9890b1092255c2a6827b100203bc28287a70c6d03c624e80a10d261a441d984cb165e00f439d80788033009438080190e0503be1fa83f901421a4434680f105e603bc19d866d03490466304853f00b6061a022c0450a8d044e3498691176500860108224813f2b24047c6bf1211023639d8908804302342fc80dd004a1ce404685f90c02008409d84e3029217fc0ac802509c6144406c802502260c3408c404784ae3842010c13b004a13c41ac808d03d204ec01284f109de0fcc13781570c2a) (ReplayFast.packedGroup 6 0x52c139407780ba015c016800500ee144402082db053101de28887ef0082003c07e8d91004a017401680070472001415784590166204c039c73b0679017608787ef005a204c288805d008203f4016800700ae2d3c11c8005055e0ac463d8703060e33043698d9108b2009412383830425015e02d81d700ae03f46c88025005a001c11c8005055e004c23e85110082330440982470da601cc4c789dd11fa116463f4073804a1ea422c80590679016e07d851080b3016422c87a880b3009439d80b280af0db4288402f89c6119c2b0402d805a00bc31987010a2100b60178633005a04fc288402f80ae17e4016805b0b0e056401781e108ce0a04097813080af01b45bf802f005a0d94552800702b208e400282af1b22330402b80590151015e4ee89a10366272c02b88fc80b3091c39d8b0707ce23ac4ad86d5132d015e22f857b04b1012e4758cad12c900be3008a5b005d012627184670012125c1d08367031500be288806d005a0f3c1fd8005081218041b683650dba02c4260804900961ba41b98683198200b41fd8005055e091c5398709079e18041a8800700da36440e385bf04720b8436a8101016a157402287df0aee30743b8879f005e0164146809d1a222f441b18153024a06ac3bd827105361eb40408151067d012e2a581c8809336440038239000a0abc4de89131372266446a82470af61b5405a815f008a0ccc2a587130aad00b600282af0fde144402086e916ee0dcc2a5802d00ba0ddc38183070092244c57c89988093144402080fd1b22001429081b119821cec039402d8dd21fbc28883730a962ddc081802d00ae001c02080fd1b2211640128239000a0abc0df8061030e0c940998077001e2f54552803b023602a4290807d00fe023407180e10db602fc36a80490752082c2ec804b17a101262908049070e240a05fc90f133623c41758184811b14842a5845901562e7c09e8dcb065a0234487899b030a23c2046c6d5008a091c04640a98506266203ec4590a42120c3e78a3112062b1c583407782660b6c54380a90dbe1b842ff835e80c3097416d8cfe800f144400386e9068e01f40ed8712800f001c28f820680a32564290895e800f001c07e831900a201040128005055e1fbc3748cc102ee081c380805d060e09e4495881300c201ce01e807280c301841f34073801e2762030c579048e01844ad895f11d6130c0d182ad02e6310413f814080c31cec0a6825f11e901460308041000e03f400282af0c660c5422d864b021201cc103851f00ba045c03b86b100a20c0c22a84d30666187c13186e90e1e2a4413c854b0856007462f8d4707ce06b441d8247035a23d40d688ef11e223ac26182ab063607d203bc07708b6081c08b83150c3e0c04374807d8ce62a4203bc45b00c20c5403986e90e221c3c17b80bf152101ce35680c880c3018418a845b15ca045c1034061800e03f40fd80610dfd011622f8c35094500262718980800f05ac288400580da14443748345000a284c003816b00e500163748345000e096c03b80c300121c440028a2b02d6111407a832303da1c32004c0070186030403b86e9068a096c02280c7024601f4621878500120c1411681c1143e0932063c34504b6312c42d811700120a9c11681c1143e07fa061c077000e096c083851080fb048c19840778dd214441a280070e22001406d816b03d219dc5e884570e7a04a2034c3fb01d9014e4de89bb133215f4351401d8516272c4e385eb11ed001e2888007039e001c00e825b005a1ba41a28711000a03d45e8402d81fa10da003c0070902044a003c0fd003a01a4029802d031a01dc0e080070902068416884f50db9001e07e800700ef0d0406f4007831a007407e806900a60704240825b000e0a9a034cb231815001e07e80df031a00b41ee803900a6007412d8a5301ca24ec17f86271b521ac403b84b3000e00141f14053805a00d4374402d805a120465886e880a32e2c0c8402d8902081c07e818d00a21aac2cb8595008200b40c9845d00a6096c07286270225014e103825b00fa045c22d8a250a860bbc17a8809054e18b406f81c080a3063407e801d04b61ac45918051040e120412d82a71932070422d81f9197d014607e801d164600b40c6861100ee0dc41b5806900a20b4436d8dbf1aea0fa41038053162101a607e801d164601dc016818d0686064c6ba4051831a03f412d80e5034207e40e0402d81fa05da00ec01d029e074a00ec0cd005a073c06684e7005a01040c680fd003a01a459e87530b2a03e406181f3078204540288343018e1f9a08ac70d1a9e15a2034c13709a607ec09c85b100c2037c06d867e803b194c18a801d03061aac269847103f601a44d285b118960a741e084bd022a0a1a0c1c31508b6096c59e87530193165431080c9060503360e981830199074e5bf81cf80e61ba2066c041052e2cf40c680cd01fa096c50f87530b2a030c3808bb9064a2024054807d05de0bd41538ca10c59060e0208297167a03f412d81830c4a061c0c8862118a1060e5bf8182831b144402e80bd03071ba406dc20700e500b62ff802d01b506066938d0b0b320ad20bdcb4f047226e44dd815f1332177c5ba828282cb094c1518d15194504e62cb8d18826f134c0fd882c820f14fc0834115888a0f8c2b440f582720792072c2fd060a0c9400440df84b6)) (q (ReplayFast.packedGroup 6 0x8c04380cf12be1844050820f0101014e37480031b22117c22c80891331008e0118053011a020c374408d804a0f3c0aa40838006364404680530046021c4af8511079e020c22c89868113299c4c34083800a14240018d910df226e40678853079e0ac44df898717de1b7c4ba80e713fa26ec2ee8579013a1d3c41c8d5913ee020c044851f0fe2333c20189bd0026186c0bf8722813b0ac44ba83cf130e26fc00285090006364437c86330c6a1bfc4de851f022207bc10d408d80a6008c04380cf000a0b540658511079e261c0db89f70f221d3437480031b220ac422c80e70431014e02d8023933202344dd86d1010e033c002850901460b3c37480031b221be422f85110872296436f86e1137225d427a85dd098215e41d980231166032c4eb809d15ed008e4cc89bb12ea0ecc2ee80031b22117c00285090df21c244df86d110a60c346db8023137a03bc029863308561ffc402880b0f8a1a8439184a507f2029a051c6e9011a1444050c0050a12000c6c886f912be021c15782b3049e32dc4dd8999019e00bc0bb89b90af2108c0af408d9332021c067895f10a6001428486010dd2000c6c8811d0df2117c4de86dd017a297c26082af196e1dd44598913014602d436a87970f3a0c2409689450aaa1e8c3e2898705ca0b9c43181eb01e625d41d582ba810f23540438377014214444dd808d0dd102860438c7b11a9021e28888d512be001428488f5010e00944c380a91166244c18482b90dd2000c6c8806f0df2116431980b1017e13ac05089bb016620f40bb89b8817f02c400285090dd2000c6c886f90a2202a4043810d11aa266404689bb06fa2f540ca834b050502c605880a9010e1444374800300de18cc00288b311aa0b445d08be119aa177404689bb06fa33fc1c689b8816302a446a869901620abc36986d51376266427580a08163144437488f512be02a448982b9000a142418488b3010e261c46a82d117c23354046897513762bd467f89b881531ba428888d501522d441a5897505ae021c4c38025021a214c00285090006364437c845906fa2c2467f80130a6226f44cc810307ca26e44fe81870fe21fe431a857b18720c9c201874d0e9e104c0c786190c3622fc03f83f903ce07ac29480f702ba0abc36a82508153144446a89bb0dd22c24046408791aa02a411e808716a2055a054c8d509e223d4288895f000a244c15c80a913761ba40468bab093a119c1578cb7006200ac52089b88153235427880a191ea04340508a47137102864af8913000a14243d089bd012f0df4374408d91aa16fc002810d012e1e5c3eb87ff014202341b740a196ea321c1d388a7035e02762a58ae2812f26643f987cb14ee025c5ba8c87074e009440b898713fa26e46ac8b9d117d025e2df895f0006001428488f5011a00bc0bb8dc113722144489408d91ea17ac4cc86d10b7e000c6c8845f000a142466a82d11756064c4ba8025102e261c0a183b3002626f402982011722201448982450f8a0ffc4f584a48103001428480031b221be40408999137623d44ba88b31226235422f86d1062e00cc1d984d113da26e44df808d0a96037457181df00a615f45c887ff0ffa006440586890e4502360018d9108be33e44de81770a2102060e886690e7625f408680031b2220c43ed85ef0f7a0ecc26586d108be001428486f90a2211f447e891b13da00cc4e583db02ee2ef40098b1280fb000c6c8895f11d6258c4ab895b10621f6c3de8967175605144654059893a204c0158059055d01be002851a80bf000c6c88813000a14242888027198209245f081110386040400984dd00b200943f78a7308b2288c04585210f921f4c6208771060e0c245c08b070e0223ac2be8633047615bc15b405994ce2f14078861080af0b2c53386e11a260a640b284ad1781011608682c311f900ae01589cf0a220f3c13b40418e7623f2017c00504d100b636988028057071c144802d139e001423384e3005e1624048802b1a6221f424b85bb02b608bc28b806e805f138c451402d851200142888269038e11f400981a30da60a240028509005a2f9c5f589dc805b138c5448013000a1424127800715a6071c5e2861109c62a24233847d03461b4c0028509049e0a2471288070f3e0ca414780ab005e37dc5a94007851226f465b80a0800b011400282af0082091c02c8057005a001c4b2896311d60ab44b380a106662f943744045800a0abc020824704ce016401680571256001c022802501fa0c646c8807912ca258c4af895900a228140d887ff074e2782022c04509da13c402c8057005a001c0368d9100bb256c03c896512c6259c465895708be33e2022c005055e0104123826700b200b402b892b000e08e4288806d1b22256c03c896512c6257c4b3845f0afa1b8416c88cb099e02d467c804512ae0174010405980b2010628880411981016613386e90006015c0168007000a14445f2833300be1cec02c87ef06da05ea02cc6e90006015c002802d000e2f94199805f0e76214c4cc8813160e15f4077842b00260abc15582471b2224ac23d86c100b206944dc87970ffe177c0b6407789da181404b40598a22010400280570006001c0168be50666098c6c8823902fa016202ec1190275015e02e8057005a001c00282af002601dc23384e30a22299c0208813003a0b6c660800f07ce) (ReplayFast.packedGroup 6 0x1bec39d80668033006463187ee803313ec01982390002001400c82d50f0e29245c188cf09820c64160826c8033001c00c804111d500660248019055e00040198047055e1b4c01982390002001428487ff100e202c3cf8bd90df62f1c36b4049855e068c36980050a12093c01982390002012419a806312ca0a2c00985331a12019c31a87ff08c611943d1880b19c61a840d4850105c60ba2024c0d9000a1424157824f006600040b8879b0bde011e5a78013003a2c02019c007008e03440008047002a364422c803300aa0124288804d000a1424157824f0df200940038ca9003a204c369806512c223ac0338579034604ac199898880cb1b4c00280650a11019e3698961040623aa019c0550066012465480d880ab00142848049055e093c0008047002a364437c8033000e107402a852108b201ec03880750566019a03dc033006e011c00080490a220c740a140678002011c00a8d9100aa116400385210066107402480050a120abc12786f9004a01c4033807592c6255c108896080e3364446c86d30425019e15780050a12116400386f9042a204c36980658e7603a41e388fc80ab011c3f7404980920b2c02380330dd2013e370811109e901260008047002a00cc2888049009a296400a816100e23092026c0050c0a0152024c03300020b2c5c18056808f0c34288403385ae058c16b80010066307c1d38dc080671ba40018001000e14440078b0902ee333c40b851f0f52007e39d807b1a8d00060008511003e03ec2fc8587072a2f6c0cc804d16c9007e0008511003e003c019846709c60f3c5ed804701a6012423f83cb013100ce00f8a5f0a22272c000800f17b625f44c78387004a043400384dd10c200142848aa511fa01b46c8852108b204143e787cd0dd21ef40278b1b16de061c157853313ba15b4183824f04f5007e0008b09006600040038bdb003e297c029c0270e7603fa00fca5f0066000400f8d91000e2c6c3928730806700040198bdb08ce138c5338a6500e90006000802992b619a40034001893a00a403683191b22001c002850900a6380c3748a5f06fa000427a8027148e299407f82af0e760a82000c6e9000a0df4009806d005212741f28d91000e1fbc2908a5f00a6040470185090df20c6401281dd07aa17fc68982af018a008c11f89d3108a25944b085830fae16143dd87cb0fc20efc6f981a700ce0002029c00f16a201b46c88029093a001c002825d0dd2009c3f7873b07ce14841be816f12ca1f3c5188c82805301b40148005012d00a601980290daa0abc1658cff006612741b480c1017a034a019cbab07f60212014c0070052133c05b402388be15745a687d712ca259c40580228053127401480ab00660da46ee80c1166e0522019c029055e02d4080402994be1274014825302920da42c382b4805336440038ca70fbe1e7c3eb880b03ba001428482af01b22b5c4b288cb12ce004c011896106521442011c45f0df215ec6718019047d001e002850910a6257c04380cf004623d41618053137e001c4cc802905960abc65b8775049e1b5405a87970f3a1e7c3d1876f0f8a144437480031b22028437c809b06fa0de44de812500ca0d944ba834b012600cc26883ab075e066c0cf80d502ce0d8430181e280cb1ba402980290596001c15780050a12008c04380cf13321dd428880a106fa000c6c8845f0f3a1f1405a86d5130e380c1f28cc7094a17e41d487ba80531ba44af802311ea001428480031b221be4003899908be244c2888029137a0df40bb89bb13721b444f6402992be008c47a89bf000a14240018d910df2001c4cc845f12260c240298087019e0b6c45982c300721e844dc802900ca29043028987036e2cb43c4837b010626ec36889328107161c5df8b23172900a64af802300a6021c06782db000e02040418a470b0e0a4c0dd82b509e9001e4df8053010e257c01188f50586033c0028509000e22cc48982db061200a44dd86e90006364437c8511022226f43d089b903ae03c404a8987036e039c037820508b227dc04640298dd2014c0118087019e001c16d800b837a002c0e28716800f26fc0298087019e008c01c80050a120b2c1578cb7049e1ba428880031b2200a40038bdb06fa02244de801302f226e404e8191130e14c418384590fe207dc20187510145001e002850900a60b2c157824f196e26fc043895f004623d416189bb17f21b4c003830d03fa00944c389b908b2107a04ec467059601d6024827500ea1ac2044c5f90b0e0fbc1ca8c4e80a7014c37440838bf2161c5d8829f1175014e00285090006364437c8053010e033c04185110dbe1b844df84c10112139c04e8cff163629fc3f689b9137a004c29881f7030e0ccc13e87f1060e0abc2018751049e028e1e28ce2813b261c28889bf004a001428480031b221be4043895f004623d416180cf137618440a789bd04420abc02b88b3122601bc0db89f7040a0c24046c6330f1e1e24620880f0ea20c7c39140898106144437086df000a14240018d910df2014c01188f5010e033c4af899909ea18142ff89b91376028436889ed12263494129801782ca005c09340838dc213b453389990dbe001428480031b221be4043895f004623d416180cf137e14440418cff06fa26e44de80130af61e844898149055e32dc3ba824f084e1e5c00c855a8107))) (q (q (ReplayFast.packedGroup 6 0x107400789590216014403a400f800200140058509001200342df80151b220abc00b86d303b10036409800d09d6002400080050dd2144458d8a4700060732006c00d0012005c000800500160a4400382db0dd21fbc58d8cff00a606e2006c6e9023a144400180090002001407d81cc8013043c374800b055e0004007890911d60ab4006896312ce138c00282910dba291c58d809f1592012c0b980090ff601fc52b400d802e127400582af0b7e00ac374400988ce138c00b800b0002001406b8009092e0e840068bcb0569003e003800f0e76043c47e400f801600040e38019001e0b6c53340178002002c00382b100360d9400e801714cd007600582af056223ac0008909055a259c00d846709ce258c2f58511015e258401881890295006e15880050a121ba40018d910df2139c00582af0002006c484810b11d6144436e8bdb03ae01bc2ee896312c218cc369857904b1006e15884e70016000400386e1002f023c16d400b8016001c23d801d002a364429084590a22005c00086e910262f84080806f09b218cc00d802700be20e407d803e8037002c0008cc108f6007400a8d91000e005c5f0810114461f4c3c987cf14621ba408880050a120924273850b03ae070c106804b12cd002e00b86e90016007c00d8d46803f006c4ea801d8dd2002c00b401b802e006c00e810f131d007600d801d0032256200ec10f002d006e374801b07aa16fc00b800100be001a00dc0170002001c0028509003a1a6434d86e90006364400f8027003614443f78cc10e76075c4228961165604442a580130656012c4b2851f008e1fc200fc017059e2e0c013401d8fde14442df801700020f3c00e80af00b21ba200ec017079e138c2df86e90dba184400b83cf0b7e007423384e30002001c00285090006364437c8bab0222070c009832b107e14fc10486c50302125c1bd801f19821cec1f38b0704920674475401f800200142848967123623f44e580bb1139005e019800f05a2005c01680150632364400285090052092401280070a221fbc6a3873b0a42256c03586df19aa130c2ee8957003e0ecc0bb8b91160d00ce0028509002e00b400a8d910df20c640148249000e1fbc08088130a4200cc05286d10cd201aa019c02d10261ba400b857d0af200cc167843914b2013c4e440338a22204c2bc857d002a00040378d91000e00140568b0701220f9a016c0170fde005c0168029006a0b4400788170b7e001c00286e9004e14dc019873b0dbe09740018d9106fa2aac3778051159223ac4b2857b10a900d601680170002001c00284f5077a1ba4523837d00a629ba016c1d5002e001c02b80170fde0a9400b85111c0613ec18c80050a121be42ff802904920094000800714b2070c0568a73005a077437481010e7600d445787d1066e23ac037801312ca1f2418781690c660adc3d885830a0a069c179402d849223444ad808b0612310200bc017005300046604017806e005c0148dbd0002001c00285090492009c5ba806d0872364401686f900761cec1f3895b00d601e40108579076600e201dc0050a121be400089a1007a383c07480bb0da200e622f8af6806f005c40980299b7a0fec01b802880672fbc6a34029859e0004300835700d1005e5d58017000200142848039038600a401986f312c62424475896700d6092428886e90006364403e845f00ee00844b08579117205cc35488110f262baa019c0011982001c37480410052000401c8017000a14240018d9101021be422f8077003227544e5801b13d9006639d8006802f1ba41b28bab002e17e42df800506fa001c0018d910002001428480130a2207c428f868303ba117c00c884512122b244b389650af618d402582b70fe100b6016804d11a100b6265802c802f000409a81c30172000c6c88007000a142401a86dd002614440a38b95174a19dc13e870d1b26049400b832b0d06147c22f8019108a2424475896712c2087c4b240198002001c22780050a120c241248aa5000e009c080873b10c2277447e89cb10a205cc3c7878d0e9609ec1ad8d2c802f161c10e8bbe8003005c0008019074e0b5c60f8dc08033005c54e80270bba00640198013002e003c00080070fde1cec4098b071612256c03c82168033005c0758b750075005e00c8049021e001c019804300da000400b841d00aa36444b1895712b2042c028896512c2259c31a883880ab01b40038d9100aa015e29087ee80ab00640008017008600cc0368007083a296c2ee8d91169e001428487ef08b2009c080873b042a272c15783870396047a021c01905aa005c01b86071466010a026c4dd12e1012600c82d5002e00cc00080070dd22de452d80031b222d3c00980270202177402e88130e76268401e845f19b5006600c8510805b133c4664019802e00cc11c8001000e0014284806d08fa006415780d9049e1ba4017849d102600ac012802d021625944758b4512cd00b60028509049e004c19a8041034600b420a40198032094c16580170002344c308857f057e1ac200cc0170002299402b84f4802f005c3028d13002e00cc00086e903ae00ba00bc0170031011e31a82b6803300044094017800201b46c8801908f6011c165825314b2005c6924047995201b46c8801908b211ec012803304720abc3698001169e0014284824f0d521e7c0098007003a) (ReplayFast.packedGroup 4 0x2c000800900f2256c484800f055e001c1ea800d12b213d4633852104523642006c3d50012004c4ad80070006232c267800b055e02d436a8079000a1ba4288806d1b22117c653809b0fb60de42f7839f0cba00544b1800d059a048200ac00100262424005800308120abc004895b0daa232c05a8007099e329c3ef879f1a22065c03c800f000a1424300811d06a2008c4b0858716a62ec2001c6e9001e004c00183a712ad000e0018d910012004c4ad800f000214441bb8b75190e01bc4b1895900a225843198d6a8027001c0008009000a142400586e900061cec1ba400f8dd200240058001001e018400780050a12000c6c886f900020024005837505220abc009890912b623ac4b086d508be22e413c89648027000400480050a12002c001801906e9003e409800b055e1b4c2df80050a12000c6c886f9000200241ba8291000e1444660873b001a256c47589610042117c0d182ad0af205cc0da400d800600240058177005d0026004805b001d00260078009001a16fc00a8d91002e0004002800b055e001c284847d0a2205dc009801b12ce263c47e8045086214cc11987c880371be401287a908b201ca007c00d0b7e005c0058001001e0a64308824105b5003e63d80050a12002400685bf002a364437c80170002002c14882af000e)) (q (ReplayFast.packedGroup 1 0x2c1578009001e071c009890912b601e40018409119600344ab801110c62562008c0b50daa2b9c633808b0a560c3c188801102e9003600980031196) (ReplayFast.packedGroup 0 0xe72001428480070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866901 : (runProg 6 (evenMask 217) (s1866901,get4 s1866901 0) p1866901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  intro h64 h96 h112 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866901 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1054 u69 69),Z1881,Z2682⟩,⟨⟨Z424,Z3956,Z424,Z424⟩,(R Z1318 u122 122),Z2138,(R u64 Z2861 64)⟩,⟨⟨(R Z627 u69 69),Z4046,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),Z2294,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z878,Z4112,Z878,Z878⟩,Z1701,(R u57 Z2503 57),Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2733⟩,⟨⟨Z466,Z3978,Z466,Z466⟩,(R Z1371 u123 123),Z2191,(R u57 Z2924 57)⟩,⟨⟨(R u70 Z677 70),Z4062,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1514,Z2330,(R u64 Z3269 64)⟩,⟨⟨Z905,(R Z4128 u120 120),Z905,Z905⟩,Z1742,Z2564,Z3589⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3910,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z2002 71),Z2760⟩,⟨⟨Z510,Z4011,Z510,Z510⟩,Z1390,Z2223,(R u57 Z2956 57)⟩,⟨⟨Z745,Z4078,Z745,Z745⟩,Z1571,(R Z2376 u112 112),Z3319⟩,⟨⟨Z947,(R Z4144 u112 112),Z947,Z947⟩,Z1777,Z2614,Z3661⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3931 u120 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),(R u57 Z2078 57),Z2808⟩,⟨⟨Z574,Z4030,Z574,Z574⟩,Z1428,Z2251,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z832 65),(R Z4095 u96 96),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u64 Z1603 64),Z2424,Z3382⟩,⟨⟨Z1001,Z4160,Z1001,Z1001⟩,Z1833,Z2649,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z1890,Z2689⟩,⟨⟨Z434,(R Z3963 u112 112),Z434,Z434⟩,Z1322,Z2147,(R u64 Z2873 64)⟩,⟨⟨Z633,(R Z4050 u96 96),Z633,Z633⟩,Z1482,Z2304,Z3211⟩,⟨⟨Z886,Z4116,Z886,Z886⟩,Z1710,(R u121 Z2519 121),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),Z1952,(R Z2747 u125 125)⟩,⟨⟨Z473,Z3985,Z473,Z473⟩,Z1375,Z2197,(R u57 Z2929 57)⟩,⟨⟨(R u7 Z703 7),Z4066,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2336,(R u64 Z3274 64)⟩,⟨⟨Z916,(R Z4132 u112 112),Z916,Z916⟩,Z1746,Z2570,Z3598⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3915,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1223 57),Z2016,Z2777⟩,⟨⟨Z522,Z4018,Z522,Z522⟩,Z1404,Z2227,(R u57 Z3003 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4082 u112 112),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1576,(R Z2381 u112 112),Z3331⟩,⟨⟨Z973,Z4148,Z973,Z973⟩,Z1784,Z2619,Z3707⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3936,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1290,(R u121 Z2096 121),Z2817⟩,⟨⟨Z578,Z4034,Z578,Z578⟩,Z1453,Z2258,(R u57 Z3110 57)⟩,⟨⟨Z847,(R Z4099 u96 96),Z847,Z847⟩,(R u65 Z1673 65),(R Z2432 u112 112),Z3432⟩,⟨⟨Z1019,(R Z4164 u120 120),Z1019,Z1019⟩,Z1847,Z2653,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),(R Z1901 u69 69),(R Z2696 u120 120)⟩,⟨⟨Z450,Z3968,Z450,Z450⟩,Z1349,Z2161,(R u57 Z2916 57)⟩,⟨⟨(R u70 Z661 70),Z4054,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2313,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z895,Z4120,Z895,Z895⟩,Z1722,(R u121 Z2528 121),Z3569⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R u71 Z1152 71),Z1979,(R Z2752 u125 125)⟩,⟨⟨Z480,Z3991,Z480,Z480⟩,Z1380,Z2207,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4070,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),Z2353,(R u64 Z3279 64)⟩,⟨⟨Z929,(R Z4136 u120 120),Z929,Z929⟩,Z1752,Z2583,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1235 57),Z2038,Z2787⟩,⟨⟨Z550,Z4022,Z550,Z550⟩,Z1411,Z2232,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z806 1),Z4087,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1582 u96 96),Z2388,Z3341⟩,⟨⟨Z979,Z4152,Z979,Z979⟩,Z1795,Z2639,Z3713⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3945,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1295,(R u121 Z2104 121),Z2845⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,Z1459,Z2265,(R u57 Z3117 57)⟩,⟨⟨Z858,Z4103,Z858,Z858⟩,(R u65 Z1681 65),(R u64 Z2449 64),Z3439⟩,⟨Z1035,Z1851,Z2659,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2721⟩,⟨⟨Z457,Z3973,Z457,Z457⟩,Z1359,(R Z2168 u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u70 Z670 70),Z4058,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,(R Z2326 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z899,(R Z4124 u112 112),Z899,Z899⟩,Z1731,Z2537,Z3575⟩⟩,⟨⟨⟨Z188,Z3902,Z188,Z188⟩,Z1170,(R u71 Z1994 71),Z2756⟩,⟨⟨Z493,Z4001,Z493,Z493⟩,Z1386,(R Z2219 u123 123),(R u57 Z2951 57)⟩,⟨⟨(R u71 Z727 71),Z4074,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1541,Z2363,(R u64 Z3283 64)⟩,⟨⟨Z937,(R Z4140 u112 112),Z937,Z937⟩,Z1768,(R Z2591 u122 122),Z3653⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3926,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),(R u57 Z2070 57),(R Z2802 u120 120)⟩,⟨⟨Z556,Z4026,Z556,Z556⟩,Z1421,Z2236,Z3076⟩,⟨⟨(R u65 Z824 65),(R Z4091 u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1589,Z2395,Z3373⟩,⟨⟨Z986,Z4156,Z986,Z986⟩,Z1823,(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3952,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1301,Z2112,Z2850⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,Z1466,(R Z2275 u112 112),(R u57 Z3124 57)⟩,⟨⟨Z872,Z4107,Z872,Z872⟩,Z1687,(R u57 Z2490 57),Z3491⟩,⟨Z1045,Z1869,Z2675,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z1884,Z2683⟩,⟨⟨Z425,Z3958,Z425,Z425⟩,(R Z1319 u122 122),Z2140,Z2863⟩,⟨⟨(R Z628 u69 69),Z4047,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1479 u125 125),Z2297,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z880,Z4113,Z880,Z880⟩,Z1704,(R u57 Z2505 57),Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2736⟩,⟨⟨Z468,Z3979,Z468,Z468⟩,(R Z1372 u123 123),Z2193,(R u57 Z2925 57)⟩,⟨⟨(R u70 Z679 70),Z4063,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2333,(R u64 Z3271 64)⟩,⟨⟨Z907,Z4129,Z907,Z907⟩,Z1743,Z2565,Z3591⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3912,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z2003 71),Z2764⟩,⟨⟨Z516,Z4015,Z516,Z516⟩,Z1392,Z2224,(R u57 Z3000 57)⟩,⟨⟨Z746,Z4079,Z746,Z746⟩,Z1572,(R Z2377 u112 112),Z3320⟩,⟨⟨Z949,(R Z4145 u112 112),Z949,Z949⟩,Z1778,Z2615,Z3665⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3932 u120 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),(R u57 Z2081 57),Z2809⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,Z1430,Z2252,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z835 65),(R Z4096 u96 96),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1640,Z2425,Z3384⟩,⟨⟨Z1002,Z4161,Z1002,Z1002⟩,Z1837,Z2650,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z1892,Z2693⟩,⟨⟨Z437,(R Z3964 u112 112),Z437,Z437⟩,Z1344,Z2150,Z2882⟩,⟨⟨(R u6 Z638 6),Z4051,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1483,Z2306,Z3237⟩,⟨⟨Z889,Z4117,Z889,Z889⟩,Z1716,(R u121 Z2522 121),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),Z1958,(R Z2748 u125 125)⟩,⟨⟨Z474,Z3986,Z474,Z474⟩,Z1376,Z2198,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z704 7),Z4067,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1528 u96 96),Z2340,(R u64 Z3275 64)⟩,⟨⟨Z921,Z4133,Z921,Z921⟩,Z1748,Z2571,Z3602⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3916,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1225 57),Z2017,Z2784⟩,⟨⟨Z525,(R Z4019 u96 96),Z525,Z525⟩,Z1405,Z2228,(R u57 Z3010 57)⟩,⟨⟨Z792,Z4083,Z792,Z792⟩,Z1578,Z2382,Z3335⟩,⟨⟨Z975,(R Z4149 u120 120),Z975,Z975⟩,Z1786,Z2623,Z3708⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3938,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1291,(R u121 Z2098 121),Z2818⟩,⟨⟨Z579,(R Z4035 u96 96),Z579,Z579⟩,Z1455,Z2259,(R u57 Z3111 57)⟩,⟨⟨Z849,(R Z4100 u96 96),Z849,Z849⟩,(R u65 Z1675 65),(R Z2433 u112 112),Z3433⟩,⟨⟨Z1022,Z4165,Z1022,Z1022⟩,Z1848,Z2654,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3823,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1099 70),Z1905,(R Z2698 u120 120)⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,Z1350,(R Z2164 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u70 Z664 70),(R Z4055 u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2315,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z896,Z4121,Z896,Z896⟩,Z1724,(R u121 Z2529 121),Z3570⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,(R u71 Z1153 71),(R u71 Z1988 71),Z2753⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,Z1381,Z2209,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z721 71),Z4071,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2360,(R u64 Z3280 64)⟩,⟨⟨Z931,Z4137,Z931,Z931⟩,Z1754,Z2586,Z3641⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3923 u112 112),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1246 121),(R (R Z2061 u112 112) u120 120),Z2788⟩,⟨⟨Z551,Z4023,Z551,Z551⟩,Z1415,Z2233,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z808 1),Z4088,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1583 u96 96),Z2389,Z3352⟩,⟨⟨Z980,Z4153,Z980,Z980⟩,Z1798,(R Z2641 u123 123),Z3715⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3946,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1297,(R u121 Z2106 121),Z2846⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,Z1460,Z2269,(R u57 Z3118 57)⟩,⟨⟨Z860,Z4104,Z860,Z860⟩,(R u65 Z1682 65),Z2450,Z3462⟩,⟨Z1037,Z1852,Z2660,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3835,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1105,(R u70 Z1941 70),Z2722⟩,⟨⟨Z459,Z3974,Z459,Z459⟩,Z1360,(R Z2169 u122 122),(R u57 Z2921 57)⟩,⟨⟨(R u70 Z673 70),(R Z4059 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1505,(R Z2327 u125 125),(R u64 Z3265 64)⟩,⟨⟨Z900,Z4125,Z900,Z900⟩,Z1733,Z2541,Z3577⟩⟩,⟨⟨⟨Z189,Z3905,Z189,Z189⟩,Z1174,(R u71 Z1997 71),Z2757⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,Z1387,(R Z2220 u123 123),(R u57 Z2952 57)⟩,⟨⟨(R u71 Z729 71),Z4075,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1545,Z2365,(R u64 Z3284 64)⟩,⟨⟨Z939,(R Z4141 u112 112),Z939,Z939⟩,Z1773,(R Z2592 u122 122),Z3654⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3927,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1255 121),(R u57 Z2072 57),(R Z2803 u120 120)⟩,⟨⟨Z561,Z4027,Z561,Z561⟩,(R Z1422 u96 96),Z2238,Z3098⟩,⟨⟨(R u65 Z826 65),(R Z4092 u96 96),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u64 Z1596 64),Z2406,Z3375⟩,⟨⟨Z992,Z4157,Z992,Z992⟩,Z1824,(R Z2646 u123 123),Z3721⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z3953 u96 96),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1306,Z2117,(R Z2855 u120 120)⟩,⟨⟨Z619,Z4043,Z619,Z619⟩,Z1468,Z2276,Z3158⟩,⟨⟨Z873,Z4108,Z873,Z873⟩,Z1693,(R u57 Z2493 57),Z3500⟩,⟨Z1048,(R Z1874 u5 5),Z2676,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),Z1886,Z2687⟩,⟨⟨Z431,Z3960,Z431,Z431⟩,(R Z1320 u122 122),Z2141,(R u64 Z2867 64)⟩,⟨⟨(R Z630 u69 69),Z4048,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1480 u125 125),Z2299,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z882,Z4114,Z882,Z882⟩,Z1705,(R u57 Z2506 57),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2738⟩,⟨⟨Z469,Z3981,Z469,Z469⟩,(R Z1373 u123 123),Z2194,(R u57 Z2926 57)⟩,⟨⟨Z686,(R Z4064 u96 96),Z686,Z686⟩,Z1517,Z2334,(R u64 Z3272 64)⟩,⟨⟨Z911,Z4130,Z911,Z911⟩,Z1744,Z2567,Z3593⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3913 u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,(R u71 Z2004 71),Z2765⟩,⟨⟨Z519,Z4016,Z519,Z519⟩,Z1393,Z2225,(R u57 Z3001 57)⟩,⟨⟨Z749,Z4080,Z749,Z749⟩,Z1573,(R Z2378 u112 112),Z3321⟩,⟨⟨Z950,(R Z4146 u112 112),Z950,Z950⟩,Z1780,Z2616,Z3688⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3933,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1263,(R u57 Z2083 57),Z2810⟩,⟨⟨Z576,Z4032,Z576,Z576⟩,Z1450,Z2253,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z840,(R Z4097 u96 96),Z840,Z840⟩,(R u1 Z1647 1),Z2427,Z3385⟩,⟨⟨Z1003,(R Z4162 u120 120),Z1003,Z1003⟩,Z1839,Z2651,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),Z1895,(R Z2694 u120 120)⟩,⟨⟨Z440,Z3966,Z440,Z440⟩,Z1345,Z2154,(R u57 Z2914 57)⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,Z2309,Z3257⟩,⟨⟨Z892,Z4118,Z892,Z892⟩,Z1720,(R u121 Z2523 121),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨Z477,(R Z3989 u96 96),Z477,Z477⟩,Z1377,Z2200,(R u121 Z2943 121)⟩,⟨⟨Z709,Z4068,Z709,Z709⟩,(R Z1529 u96 96),Z2341,(R u64 Z3277 64)⟩,⟨⟨Z926,Z4134,Z926,Z926⟩,Z1749,Z2579,Z3609⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3918,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1226 57),Z2028,Z2785⟩,⟨⟨Z526,Z4020,Z526,Z526⟩,Z1409,Z2229,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z795 1),Z4085,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,Z2383,Z3337⟩,⟨⟨Z976,Z4150,Z976,Z976⟩,Z1789,Z2626,Z3710⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1292,(R u121 Z2100 121),Z2819⟩,⟨⟨Z580,Z4036,Z580,Z580⟩,Z1456,Z2263,(R u57 Z3112 57)⟩,⟨⟨Z854,(R Z4101 u96 96),Z854,Z854⟩,(R u65 Z1676 65),(R u64 Z2443 64),Z3434⟩,⟨⟨Z1032,Z4166,Z1032,Z1032⟩,Z1849,Z2657,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3827,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),(R u6 Z1909 6),(R Z2699 u120 120)⟩,⟨⟨Z453,(R Z3971 u120 120),Z453,Z453⟩,Z1353,(R Z2166 u122 122),(R u57 Z2918 57)⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,(R Z2323 u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z897,Z4122,Z897,Z897⟩,Z1725,(R u121 Z2531 121),Z3572⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z2754⟩,⟨⟨Z484,(R Z3999 u112 112),Z484,Z484⟩,Z1382,Z2214,(R u57 Z2949 57)⟩,⟨⟨(R u71 Z723 71),Z4072,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1535,Z2361,(R u64 Z3281 64)⟩,⟨⟨Z933,Z4138,Z933,Z933⟩,Z1760,(R Z2588 u122 122),Z3644⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3924 u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),Z2064,Z2796⟩,⟨⟨Z552,(R Z4024 u112 112),Z552,Z552⟩,Z1416,Z2234,(R u57 Z3015 57)⟩,⟨⟨Z814,Z4089,Z814,Z814⟩,(R Z1584 u96 96),Z2393,Z3353⟩,⟨⟨Z981,(R Z4154 u120 120),Z981,Z981⟩,Z1799,(R Z2642 u123 123),Z3716⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3949,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1298,(R u121 Z2107 121),Z2847⟩,⟨⟨Z612,(R Z4040 u112 112),Z612,Z612⟩,Z1462,(R Z2271 u112 112),(R u57 Z3122 57)⟩,⟨⟨Z863,(R Z4105 u112 112),Z863,Z863⟩,(R u65 Z1684 65),Z2457,Z3477⟩,⟨Z1039,Z1860,Z2663,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,(R u70 Z1944 70),Z2729⟩,⟨⟨Z460,Z3975,Z460,Z460⟩,Z1365,Z2170,(R u57 Z2922 57)⟩,⟨⟨(R u70 Z674 70),Z4060,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,(R Z2328 u125 125),(R u64 Z3266 64)⟩,⟨⟨Z902,Z4126,Z902,Z902⟩,Z1736,Z2562,Z3578⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,Z1176,(R u71 Z1999 71),Z2758⟩,⟨⟨Z504,(R Z4007 u120 120),Z504,Z504⟩,Z1388,(R Z2221 u123 123),(R u57 Z2954 57)⟩,⟨⟨(R u71 Z730 71),Z4076,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1546,Z2372,Z3317⟩,⟨⟨Z942,(R Z4142 u112 112),Z942,Z942⟩,Z1774,(R Z2593 u122 122),Z3656⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3928,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1257 121),(R u57 Z2074 57),Z2806⟩,⟨⟨Z563,(R Z4028 u120 120),Z563,Z563⟩,(R Z1426 u96 96),Z2241,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z828 65),(R Z4093 u96 96),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u64 Z1597 64),Z2420,Z3376⟩,⟨⟨Z998,(R Z4158 u120 120),Z998,Z998⟩,Z1825,Z2647,Z3722⟩⟩,⟨⟨⟨Z417,(R Z3954 u96 96),Z417,Z417⟩,Z1312,Z2135,(R Z2856 u120 120)⟩,⟨⟨Z622,(R Z4044 u120 120),Z622,Z622⟩,(R Z1476 u125 125),Z2285,Z3204⟩,⟨⟨Z875,(R Z4109 u120 120),Z875,Z875⟩,Z1695,(R u57 Z2499 57),Z3501⟩,⟨(R Z1051 u69 69),(R Z1875 u5 5),Z2677,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1071 6),Z1889,Z2688⟩,⟨⟨Z433,Z3962,Z433,Z433⟩,(R Z1321 u122 122),Z2145,(R u64 Z2868 64)⟩,⟨⟨(R Z631 u69 69),Z4049,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1481,Z2303,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z884,(R Z4115 u112 112),Z884,Z884⟩,Z1707,(R u121 Z2516 121),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),(R u70 Z1951 70),Z2739⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,(R Z1374 u123 123),Z2195,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z695 7),Z4065,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,Z2335,(R u64 Z3273 64)⟩,⟨⟨Z913,Z4131,Z913,Z913⟩,Z1745,Z2568,Z3595⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3914 u96 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1220 57),Z2005,Z2766⟩,⟨⟨Z521,Z4017,Z521,Z521⟩,Z1403,Z2226,(R u57 Z3002 57)⟩,⟨⟨Z758,Z4081,Z758,Z758⟩,Z1575,(R Z2379 u112 112),Z3327⟩,⟨⟨Z951,Z4147,Z951,Z951⟩,Z1783,Z2618,Z3690⟩⟩,⟨⟨⟨Z368,Z3934,Z368,Z368⟩,Z1269,(R u121 Z2093 121),Z2811⟩,⟨⟨Z577,Z4033,Z577,Z577⟩,Z1451,Z2257,(R u57 Z3106 57)⟩,⟨⟨Z845,(R (R Z4098 u96 96) u120 120),Z845,Z845⟩,(R u65 Z1670 65),(R Z2430 u112 112),Z3412⟩,⟨⟨Z1013,(R Z4163 u120 120),Z1013,Z1013⟩,Z1841,Z2652,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R Z2695 u120 120)⟩,⟨⟨Z442,Z3967,Z442,Z442⟩,Z1346,Z2156,(R u57 Z2915 57)⟩,⟨⟨(R u6 Z651 6),Z4053,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,Z2311,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z894,(R Z4119 u120 120),Z894,Z894⟩,Z1721,(R u121 Z2525 121),Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨Z478,(R Z3990 u96 96),Z478,Z478⟩,Z1378,Z2201,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z717 71),(R Z4069 u112 112),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1530 u96 96),Z2342,(R u64 Z3278 64)⟩,⟨⟨Z928,Z4135,Z928,Z928⟩,Z1751,Z2580,Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3920,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1229 57),Z2034,Z2786⟩,⟨⟨Z527,Z4021,Z527,Z527⟩,Z1410,Z2230,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z798 1),(R Z4086 u120 120),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1581 u96 96),Z2385,Z3339⟩,⟨⟨Z977,Z4151,Z977,Z977⟩,Z1794,Z2627,Z3712⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3943,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1293,(R u121 Z2102 121),Z2843⟩,⟨⟨Z590,Z4037,Z590,Z590⟩,Z1457,Z2264,(R u57 Z3116 57)⟩,⟨⟨Z856,Z4102,Z856,Z856⟩,(R u65 Z1679 65),(R u64 Z2445 64),Z3437⟩,⟨⟨Z1034,Z4167,Z1034,Z1034⟩,Z1850,Z2658,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3830,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2700⟩,⟨⟨Z454,(R Z3972 u120 120),Z454,Z454⟩,Z1354,(R Z2167 u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u70 Z668 70),Z4057,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,(R Z2325 u125 125),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z898,Z4123,Z898,Z898⟩,Z1727,(R u121 Z2532 121),Z3574⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2755⟩,⟨⟨Z490,(R Z4000 u112 112),Z490,Z490⟩,Z1383,(R Z2217 u123 123),(R u57 Z2950 57)⟩,⟨⟨(R u71 Z726 71),(R Z4073 u120 120),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1537,Z2362,(R u64 Z3282 64)⟩,⟨⟨Z935,Z4139,Z935,Z935⟩,Z1763,(R Z2589 u122 122),Z3652⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3925,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1251 121),(R u57 Z2067 57),Z2797⟩,⟨⟨Z553,Z4025,Z553,Z553⟩,Z1417,Z2235,Z3052⟩,⟨⟨(R u65 Z821 65),(R Z4090 u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u96 96),Z2394,Z3372⟩,⟨⟨Z985,Z4155,Z985,Z985⟩,Z1820,(R Z2644 u123 123),Z3718⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3950,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1300,(R u121 Z2109 121),Z2849⟩,⟨⟨Z616,Z4041,Z616,Z616⟩,Z1465,(R Z2274 u112 112),(R u57 Z3123 57)⟩,⟨⟨Z868,Z4106,Z868,Z868⟩,(R u65 Z1685 65),Z2488,Z3483⟩,⟨Z1041,Z1866,Z2666,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1113 7),(R u70 Z1946 70),Z2730⟩,⟨⟨Z463,Z3976,Z463,Z463⟩,(R Z1370 u123 123),Z2190,(R u57 Z2923 57)⟩,⟨⟨(R u70 Z676 70),Z4061,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,Z2329,(R u64 Z3268 64)⟩,⟨⟨Z903,Z4127,Z903,Z903⟩,Z1741,Z2563,Z3579⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3907,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R u71 Z2000 71),Z2759⟩,⟨⟨Z506,(R Z4008 u120 120),Z506,Z506⟩,Z1389,(R Z2222 u123 123),(R u57 Z2955 57)⟩,⟨⟨(R u71 Z732 71),(R Z4077 u96 96),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1558,Z2374,Z3318⟩,⟨⟨Z945,(R (R Z4143 u112 112) u120 120),Z945,Z945⟩,Z1775,Z2594,Z3658⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3930,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),(R u57 Z2076 57),Z2807⟩,⟨⟨Z567,Z4029,Z567,Z567⟩,(R Z1427 u96 96),Z2242,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z830 65),(R (R Z4094 u96 96) u112 112),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u64 Z1602 64),Z2422,Z3380⟩,⟨⟨Z1000,Z4159,Z1000,Z1000⟩,Z1828,Z2648,Z3724⟩⟩,⟨⟨⟨Z421,Z3955,Z421,Z421⟩,(R Z1317 u122 122),Z2137,(R Z2857 u120 120)⟩,⟨⟨Z625,Z4045,Z625,Z625⟩,(R Z1477 u125 125),Z2291,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z876,Z4111,Z876,Z876⟩,Z1696,(R u57 Z2502 57),Z3508⟩,⟨(R Z1053 u69 69),Z1880,Z2681,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866901 ok1866901)
