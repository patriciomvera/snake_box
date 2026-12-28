import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2368195 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 15906480325) (lf 69826572574799)) (node (node (lf 1187857) (lf 983047) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 12544200348022960848916) (lf 141304224653533)) (node (node (lf 119307280507017) (lf 15033172022) (lf 119307280507017) (lf 119307280507017)) (lf 12685107357) (lf 139103322218709) (lf 3522841)) (node (lf 14966841503) (lf 47833655337027) (lf 1933476) (lf 3211601))) (node (node (node (lf 1122437) (lf 12080021509) (lf 1122437) (lf 1122437)) (lf 4094042157) (lf 16040730831) (lf 62129856913489)) (node (node (lf 5570256915) (lf 14227767313) (lf 5570256915) (lf 5570256915)) (lf 101167217803412) (lf 1540282755446259734) (lf 14093884496544365527102)) (node (node (lf 102814874558611) (lf 116561655005256) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672815) (lf 69825498701911) (lf 3309863)) (node (lf 1335331) (lf 12101532530700077006856) (lf 59930565173291) (lf 3178845))) (node (node (node (lf 13490135177) (lf 16107044869) (lf 13490135177) (lf 13490135177)) (lf 4228259887) (lf 101553901283135817486237712) (lf 1153054011731607728)) (node (node (lf 117108257235091) (lf 1032209) (lf 117108257235091) (lf 117108257235091)) (lf 12416622745) (lf 122060556427466) (lf 3416479)) (node (node (lf 4093878293) (lf 14228111444) (lf 4093878293) (lf 4093878293)) (lf 17248526497) (lf 1843297) (lf 3506487)) (node (lf 11611185315) (lf 120410416455883) (lf 129758144315562) (lf 3178857))) (node (node (node (lf 647185) (lf 1105974) (lf 647185) (lf 647185)) (lf 1450033) (lf 5839167571) (lf 8389615707)) (node (node (lf 84023517438318590189256710) (lf 102266661453876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366643761306) (lf 68725987057741) (lf 3244303)) (node (node (lf 6375612447) (lf 15033368672) (lf 6375612447) (lf 6375612447)) (lf 13624713411) (lf 141302345474209) (lf 3350935)) (node (lf 11879620745) (lf 6241755211) (lf 15906726093) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 5436465223) (lf 13503521126143666798638)) (node (node (lf 663569) (lf 1032199) (lf 663569) (lf 663569)) (lf 33538661834789) (lf 119311307415701) (lf 140754468831420)) (node (node (lf 7969822190145161576596) (lf 16912449590) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685058221) (lf 139103053717709) (lf 3277083)) (node (lf 53328528777241) (lf 13490512067) (lf 1958087) (lf 3424597))) (node (node (node (lf 1105927) (lf 12482723845) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 14966972615) (lf 13577312605488242360368)) (node (node (lf 10403111059) (lf 14630469649) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947558) (lf 123709622395033) (lf 17248952545)) (node (node (lf 120407194820755) (lf 128656283091016) (lf 120407194820755) (lf 120407194820755)) (lf 12819325087) (lf 52232909938767) (lf 3309867)) (node (lf 6644080675) (lf 119311039013061) (lf 109412288176133265261609034) (lf 3162463))) (node (node (node (lf 630801) (lf 16912449541) (lf 630801) (lf 630801)) (lf 4228243495) (lf 123709085573321) (lf 1007667)) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (lf 34638576115739) (lf 122060489179290) (lf 3383707)) (node (node (lf 10537361557) (lf 16107044950) (lf 10537361557) (lf 10537361557)) (lf 1153025970829459616) (lf 1585320401457348640) (lf 3391803)) (node (lf 12148121765) (lf 129207314784459) (lf 62129722712141) (lf 3285391))) (node (node (node (lf 647215) (lf 14227767303) (lf 647215) (lf 647215)) (lf 11879702701) (lf 6107619411) (lf 8523833403)) (node (node (lf 86871620378758) (lf 119858847760436) (lf 86871620378758) (lf 86871620378758)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 3358995)) (node (node (lf 4228112407) (lf 15704457322) (lf 4228112407) (lf 4228112407)) (lf 46734143692867) (lf 141302345375905) (lf 3227973)) (node (lf 96768164659336) (lf 7315529805) (lf 16980517101) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 57349) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 6375989323) (lf 16175194319)) (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 118761551593620) (lf 1153060608667254972)) (node (node (lf 50031738724379) (lf 12482953274) (lf 50031738724379) (lf 50031738724379)) (lf 16980091037) (lf 9298154428528259072156) (lf 3277089)) (node (lf 10805829785) (lf 44535120453701) (lf 66528037642313) (lf 3408215))) (node (node (node (lf 581639) (lf 704517) (lf 581639) (lf 581639)) (lf 11879686309) (lf 1712209) (lf 132507192107185)) (node (node (lf 46732801122323) (lf 15704342545) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579116744491030) (lf 1794139) (lf 3195139)) (node (node (lf 981871590655615122) (lf 13422805064) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308721) (lf 69825364451359) (lf 3375413)) (node (lf 11208532131) (lf 972891882211819656) (lf 109412288167125515646877738) (lf 3375457))) (node (node (node (lf 1417361) (lf 1187847) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 132505178579145) (lf 1666398938913718322)) (node (node (lf 7822230220957683957892) (lf 119856968712216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 94905178124557991190806554) (lf 51133398294605) (lf 3178765)) (node (node (lf 14832378013) (lf 123159932829786) (lf 14832378013) (lf 14832378013)) (lf 4765294659) (lf 123710025212121) (lf 3178813)) (node (lf 1433767) (lf 129207314768067) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 1695889) (lf 14630469639) (lf 1695889) (lf 1695889)) (lf 1450157) (lf 6107586579) (lf 2072701)) (node (node (lf 13745439023113) (lf 12080578612) (lf 13745439023113) (lf 13745439023113)) (lf 68723570810925) (lf 139103322218715) (lf 3227925)) (node (node (lf 10805829783) (lf 138554572243056) (lf 10805829783) (lf 10805829783)) (lf 13490495683) (lf 9445746397716005126304) (lf 3342663)) (node (lf 1400875) (lf 14027432139) (lf 139104396091565) (lf 3539321)))) (node (node (node (node (lf 73733) (lf 1089553) (lf 73733) (lf 73733)) (lf 3020251173) (lf 7449862223) (lf 1080995317913600174)) (node (node (lf 3422724115) (lf 12482723857) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608667668) (lf 52232641372183) (lf 1720444884832075870)) (node (node (lf 10404369013426501156891) (lf 131953878499386) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638576148511) (lf 53332690034767) (lf 3227941)) (node (lf 123705863938201) (lf 12101532530700077023300) (lf 61030211084387) (lf 3359067))) (node (node (node (lf 1630343) (lf 15033171973) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 62127843418185) (lf 1153054011731837136)) (node (node (lf 83417800140907063963435012) (lf 983057) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279136281) (lf 104576584825608357357895706) (lf 3260675)) (node (node (lf 6241361947) (lf 128657088397396) (lf 6241361947) (lf 6241361947)) (lf 12685090977) (lf 123710025195727) (lf 3522869)) (node (lf 1351717) (lf 58829979607107) (lf 130307900137643) (lf 3490145))) (node (node (node (lf 1679533) (lf 10201653272) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 8855378520966094717072) (lf 206716307046456)) (node (node (lf 47832447000599) (lf 10201530392) (lf 47832447000599) (lf 47832447000599)) (lf 855787295844155546) (lf 68725718605853) (lf 3293453)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5033746499) (lf 141302345490593) (lf 3162431)) (node (lf 11208532105) (lf 1053962173398212802) (lf 139104396091627) (lf 3359091))) (node (node (node (lf 1433759) (lf 15704342535) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 51132995510293) (lf 1711436586065690684)) (node (node (lf 10330428900450345598996) (lf 13422362678) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11658900734477227950108) (lf 121510733455517) (lf 3227927)) (node (node (lf 12819095707) (lf 16912466044) (lf 12819095707) (lf 12819095707)) (lf 14295834821) (lf 7181459491) (lf 3162443)) (node (lf 10994520702001000833058) (lf 14027432133) (lf 1957999) (lf 3391869))))) (node (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 15906611405) (lf 69826572574767)) (node (node (lf 139273) (lf 1106040) (lf 139273) (lf 139273)) (lf 3691405347) (lf 1531274456545656852) (lf 141304224653501)) (node (node (lf 119309428007063) (lf 15704342582) (lf 119309428007063) (lf 119309428007063)) (lf 16980091067) (lf 123709890928797) (lf 3162395)) (node (lf 8191210140627843104918) (lf 47834058006599) (lf 15839297700) (lf 3342673))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (lf 7315267629) (lf 13893198023) (lf 13577312605488510992464)) (node (node (lf 82814444134824463330082835) (lf 14228267092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366241058964) (lf 123709622493385) (lf 141304224686305)) (node (node (lf 120407060603027) (lf 13422477384) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672799) (lf 53332690001951) (lf 3162411)) (node (lf 2617548835) (lf 114912455614661) (lf 59930564976683) (lf 3195229))) (node (node (node (lf 7379382255801213173892) (lf 16107217008) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 114912858317001) (lf 1153054011597390000)) (node (node (lf 99516339626131) (lf 1187966) (lf 99516339626131) (lf 99516339626131)) (lf 12416622745) (lf 999920078253801626) (lf 3449251)) (node (node (lf 6241361941) (lf 14630469718) (lf 6241361941) (lf 6241361941)) (lf 17248428193) (lf 53332690051153) (lf 3522871)) (node (lf 12148121765) (lf 129206509478091) (lf 130857655943338) (lf 3391851))) (node (node (node (lf 253959) (lf 12482723847) (lf 253959) (lf 253959)) (lf 62125695688749) (lf 6107603027) (lf 8389615675)) (node (node (lf 87421443301523) (lf 109963242962996) (lf 87421443301523) (lf 87421443301523)) (lf 104466155389082) (lf 68725987057693) (lf 3260687)) (node (node (lf 2080595991) (lf 138553498501216) (lf 2080595991) (lf 2080595991)) (lf 13624729795) (lf 141302345441489) (lf 3547567)) (node (lf 12416491657) (lf 7315497035) (lf 15906726061) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 6376005711) (lf 16175194347)) (node (node (lf 1187977) (lf 1106046) (lf 1187977) (lf 1187977)) (lf 33538661834773) (lf 121510330671253) (lf 140754468700348)) (node (node (lf 7969822190145161576584) (lf 1032246) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058205) (lf 139103053717661) (lf 3178785)) (node (lf 10625473221738958618640) (lf 13893181639) (lf 1958055) (lf 3490133))) (node (node (node (lf 73735) (lf 12483338298) (lf 73735) (lf 73735)) (lf 11611234469) (lf 16040714439) (lf 13577312604388730732592)) (node (node (lf 84672462880915) (lf 14630920282) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579666835947542) (lf 123159866671304) (lf 141304157569248)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 105015844126878) (lf 69825364451415) (lf 3178801)) (node (lf 2886000675) (lf 972891882211819716) (lf 109412288176133265261609002) (lf 3211615))) (node (node (node (lf 368669) (lf 16912523388) (lf 368669) (lf 368669)) (lf 7449468967) (lf 132505178595529) (lf 811091)) (node (node (lf 117110136316053) (lf 109961363914776) (lf 117110136316053) (lf 117110136316053)) (lf 94905178124558541550665770) (lf 1810525) (lf 3178761)) (node (node (lf 12684861595) (lf 983126) (lf 12684861595) (lf 12684861595)) (lf 1153025970829394080) (lf 12986944728738600452128) (lf 3440955)) (node (lf 1368103) (lf 120410416439491) (lf 68726792478797) (lf 3309935))) (node (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450159) (lf 5839151171) (lf 8255266907)) (node (node (lf 86871553228934) (lf 123157382692916) (lf 86871553228934) (lf 86871553228934)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3490067)) (node (node (lf 6375596055) (lf 138554169589866) (lf 6375596055) (lf 6375596055)) (lf 46734412161093) (lf 9445746397716005191888) (lf 3342661)) (node (lf 101166211170440) (lf 6241755205) (lf 16175177933) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 1105925) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 7449731147) (lf 16175194287)) (node (node (lf 1204243) (lf 12080783412) (lf 1204243) (lf 1204243)) (lf 11363464596172608782356) (lf 120960574849172) (lf 69827243663455)) (node (node (lf 50031738707987) (lf 119859250413626) (lf 50031738707987) (lf 50031738707987)) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3293473)) (node (lf 123705863954585) (lf 57729259987013) (lf 197919610052680) (lf 3424599))) (node (node (node (lf 1122439) (lf 1089622) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 62127843434569) (lf 132507191877809)) (node (node (lf 29139004497941) (lf 15704662122) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 51133398278171) (lf 3219847)) (node (node (lf 1286173) (lf 14227783764) (lf 1286173) (lf 1286173)) (lf 17248542905) (lf 69825364418639) (lf 3391797)) (node (lf 11476967587) (lf 972891882211803272) (lf 109412288176132714901618730) (lf 3408225))) (node (node (node (lf 1679505) (lf 1105937) (lf 1679505) (lf 1679505)) (lf 11745452199) (lf 132506252353741) (lf 25233924200)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 68725718605909) (lf 3195149)) (node (node (lf 12684861589) (lf 128657491050586) (lf 12684861589) (lf 12684861589)) (lf 5033730115) (lf 123710025179345) (lf 3195197)) (node (lf 11745419427) (lf 981897982156300482) (lf 13429734148749316948012) (lf 3441009))) (node (node (node (lf 1302663) (lf 14630838362) (lf 1302663) (lf 1302663)) (lf 16174686381) (lf 1744981) (lf 68727731888189)) (node (node (lf 31337759301653) (lf 138550545711156) (lf 31337759301653) (lf 31337759301653)) (lf 68723570810909) (lf 123709890977949) (lf 3277077)) (node (node (lf 12819112095) (lf 16107159664) (lf 12819112095) (lf 12819112095)) (lf 13758931139) (lf 9445746397715736690848) (lf 3375433)) (node (lf 58827831877675) (lf 13758980293) (lf 16980484301) (lf 3187075)))) (node (node (node (node (lf 172037) (lf 1187973) (lf 172037) (lf 172037)) (lf 4094009387) (lf 14027448523) (lf 1974385)) (node (node (lf 5570207763) (lf 12483436602) (lf 5570207763) (lf 5570207763)) (lf 846777897163456660) (lf 1540282755446358086) (lf 1720444884832075838)) (node (node (lf 87421711769747) (lf 12483231802) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705591) (lf 69825498701915) (lf 3309861)) (node (lf 15100813469) (lf 12101424440460528091144) (lf 61030211084363) (lf 3391835))) (node (node (node (lf 1122313) (lf 15033475168) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 62128917192781) (lf 1153054011731837104)) (node (node (lf 83418980732527781374738436) (lf 1187960) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279119897) (lf 104576584816600607743361050) (lf 3293443)) (node (node (lf 2214830101) (lf 131955623329876) (lf 2214830101) (lf 2214830101)) (lf 17248526521) (lf 123710025195679) (lf 3359031)) (node (lf 1315075282931302404) (lf 12175256455500821782594) (lf 131407411765419) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 12080021511) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 8855446076609906966672) (lf 206716307046456)) (node (node (lf 47832446984211) (lf 138548666662936) (lf 47832446984211) (lf 47832446984211)) (lf 104466222637226) (lf 53332555767885) (lf 3326221)) (node (node (lf 1302559) (lf 14630764634) (lf 1302559) (lf 1302559)) (lf 6644359235) (lf 141302345474265) (lf 3211583)) (node (lf 12416589991) (lf 1679437) (lf 132507057873101) (lf 3391859))) (node (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 1531274456545771588) (lf 1711436586065559612)) (node (node (lf 10330428896601853558792) (lf 14227767350) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11658900734477227884572) (lf 139103053766861) (lf 3277079)) (node (lf 14966579355) (lf 14295867589) (lf 1594332548849745954) (lf 3195211)) (node (lf 10994736874783114616866) (lf 14832771277) (lf 69826572574827) (lf 3416479))))) (node (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 8707854109071898132676) (lf 69826438324303)) (node (node (lf 270353) (lf 16912449543) (lf 270353) (lf 270353)) (lf 3691405331) (lf 121510599237829) (lf 141304224522429)) (node (node (lf 6789122479188201341064) (lf 16107044918) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021037) (lf 139103322218701) (lf 3195163)) (node (lf 1318945) (lf 47834057990211) (lf 1605796) (lf 3375445))) (node (node (node (lf 1351813) (lf 442373) (lf 1351813) (lf 1351813)) (lf 4094009381) (lf 14966972619) (lf 13577312605488510992432)) (node (node (lf 10134659219) (lf 704529) (lf 10134659219) (lf 10134659219)) (lf 31339772796951) (lf 123709622493337) (lf 17249050865)) (node (node (lf 120409073885339) (lf 119860189937736) (lf 120409073885339) (lf 120409073885339)) (lf 11732412989545260630046) (lf 69825498701903) (lf 3195179)) (node (lf 2885984291) (lf 119310502125765) (lf 61030076801099) (lf 3277149))) (node (node (node (lf 237585) (lf 983045) (lf 237585) (lf 237585)) (lf 3154468903) (lf 123709085573325) (lf 1007715)) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (lf 1515673) (lf 122060556427418) (lf 3514795)) (node (node (lf 6241624093) (lf 15033172054) (lf 6241624093) (lf 6241624093)) (lf 855787295642878112) (lf 53332555735073) (lf 3227961)) (node (lf 1417381) (lf 120410282221763) (lf 1941613) (lf 3457387))) (node (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (lf 1369121227842879504) (lf 5704933443) (lf 8523833451)) (node (node (lf 711652314142883974) (lf 116560312827956) (lf 711652314142883974) (lf 711652314142883974)) (lf 1548349) (lf 68725718556749) (lf 3293455)) (node (node (lf 4228112411) (lf 15033417824) (lf 4228112411) (lf 4228112411)) (lf 111063963566275) (lf 123709622460577) (lf 3178821)) (node (lf 828759099600830600) (lf 5436448837) (lf 139104127639757) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 837765199746654370) (lf 7449747535) (lf 132507192090831)) (node (node (lf 1319057) (lf 10200743953) (lf 1319057) (lf 1319057)) (lf 29140480991253) (lf 120960776315076) (lf 1153060608667254972)) (node (node (lf 7969822190145161560200) (lf 109963645616186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091061) (lf 8265136760400524181660) (lf 3211553)) (node (lf 10625756950164884652048) (lf 927851487757353094) (lf 16040648871) (lf 3539285))) (node (node (node (lf 188423) (lf 14227767301) (lf 188423) (lf 188423)) (lf 12684992683) (lf 16040845519) (lf 141303419363565)) (node (node (lf 1220629) (lf 15033171985) (lf 1220629) (lf 1220629)) (lf 11437233557518980268054) (lf 119311240331416) (lf 3162371)) (node (node (lf 120409073868947) (lf 13422755912) (lf 120409073868947) (lf 120409073868947)) (lf 12819341497) (lf 52232909938719) (lf 3211569)) (node (lf 6644097059) (lf 936859236700815496) (lf 109411845445267746617638954) (lf 3318163))) (node (node (node (lf 9887797121271134814212) (lf 1032197) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 132506252353743) (lf 811059)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 3211529)) (node (node (lf 14832345243) (lf 16912449622) (lf 14832345243) (lf 14832345243)) (lf 1153025970560958624) (lf 1585320401457250336) (lf 3506491)) (node (lf 1324083581831888902) (lf 129206509461699) (lf 68726792478765) (lf 3342703))) (node (node (node (lf 1302673) (lf 704519) (lf 1302673) (lf 1302673)) (lf 16174686383) (lf 5839151123) (lf 8255266875)) (node (node (lf 1253401) (lf 128654940913716) (lf 1253401) (lf 1253401)) (lf 68723570860077) (lf 123709890978005) (lf 3522835)) (node (node (lf 6375858207) (lf 15704506474) (lf 6375858207) (lf 6375858207)) (lf 11953832472922519257092) (lf 8302034753247350751392) (lf 3162439)) (node (lf 101166882275464) (lf 7315497029) (lf 16175177901) (lf 3473785)))) (node (node (node (node (lf 873787397950718084) (lf 1089543) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 6375989319) (lf 16040943823)) (node (node (lf 1543675923) (lf 442385) (lf 1543675923) (lf 1543675923)) (lf 11363446580124630417428) (lf 52232641470487) (lf 69827243532351)) (node (node (lf 10404224882845128286226) (lf 123157785346106) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564735) (lf 1826911) (lf 3178789)) (node (lf 15100813471) (lf 57729796874311) (lf 197920146923592) (lf 3490135))) (node (node (node (lf 1237127) (lf 14630469637) (lf 1237127) (lf 1237127)) (lf 15906218149) (lf 62128917192783) (lf 141303419347153)) (node (node (lf 46732801155093) (lf 16107044881) (lf 46732801155093) (lf 46732801155093)) (lf 31339772813337) (lf 104576584825608357357961290) (lf 3227907)) (node (node (lf 1946378261) (lf 119860995244116) (lf 1946378261) (lf 1946378261)) (lf 12819243169) (lf 69825364418591) (lf 3424565)) (node (lf 11476983971) (lf 1663051) (lf 131407546245323) (lf 3440993))) (node (node (node (lf 1417373) (lf 1187975) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 132506252353737) (lf 206716307046456)) (node (node (lf 30238650343447) (lf 128653061865496) (lf 30238650343447) (lf 30238650343447)) (lf 103916399583387) (lf 51133398294557) (lf 3244301)) (node (node (lf 14832345237) (lf 131956025983066) (lf 14832345237) (lf 14832345237)) (lf 5570601027) (lf 141302345490649) (lf 3277117)) (node (lf 11879637157) (lf 1053955576194228418) (lf 13429788193594314162220) (lf 3457393))) (node (node (node (lf 1433735) (lf 15033171975) (lf 1433735) (lf 1433735)) (lf 16174686381) (lf 51132995625029) (lf 68726792364093)) (node (node (lf 18143619768329) (lf 12080627764) (lf 18143619768329) (lf 18143619768329)) (lf 11658617006051033448476) (lf 121510733455565) (lf 3162391)) (node (node (lf 14966595743) (lf 16912449656) (lf 14966595743) (lf 14966595743)) (lf 14295802051) (lf 9445746396616225063072) (lf 3424585)) (node (lf 58827831894059) (lf 14832738507) (lf 16980484269) (lf 3219847)))) (node (node (node (node (lf 303109) (lf 10200743941) (lf 303109) (lf 303109)) (lf 7315234859) (lf 14027448519) (lf 62129856946281)) (node (node (lf 1812127763) (lf 13422362641) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 1540282755446358038) (lf 1720444884831944766)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705583) (lf 53332690034719) (lf 3211559)) (node (lf 15100813465) (lf 12101532526851584983048) (lf 61030211084331) (lf 3440987))) (node (node (node (lf 9739988966106397196292) (lf 15704342533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719403) (lf 62128917192777) (lf 1085498367919390896)) (node (node (lf 86321931657363) (lf 16912449553) (lf 86321931657363) (lf 86321931657363)) (lf 1405189058262908952) (lf 104576584825607806998102042) (lf 3326211)) (node (node (lf 4093911069) (lf 14228062292) (lf 4093911069) (lf 4093911069)) (lf 12685025441) (lf 123160269275294) (lf 3408183)) (node (lf 12148056227) (lf 12175328513094859710530) (lf 130857723322570) (lf 3228003))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 16040583343) (lf 8855446076609906933904) (lf 8523849851)) (node (node (lf 47832447049751) (lf 10201579544) (lf 47832447049751) (lf 47832447049751)) (lf 104466222637210) (lf 68725987057749) (lf 3162383)) (node (node (lf 2214846487) (lf 128657893703776) (lf 2214846487) (lf 2214846487)) (lf 6644392003) (lf 141302345474257) (lf 3277119)) (node (lf 11879637129) (lf 5436448843) (lf 132507057873069) (lf 3424627))) (node (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 10330428900450345598984) (lf 704566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12685107381) (lf 139103053766813) (lf 3424537)) (node (lf 12819095703) (lf 7822338331541218279556) (lf 15906414757) (lf 3342667)) (node (lf 102816082665643) (lf 15906513101) (lf 62129856929871) (lf 3441021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 1695823) (lf 69826438324271)) (node (node (lf 401425) (lf 16912539772) (lf 401425) (lf 401425)) (lf 1482805) (lf 121510599237781) (lf 140754468831452)) (node (node (lf 7969714099905612644488) (lf 983094) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021021) (lf 139103322218653) (lf 3244315)) (node (lf 53328528793625) (lf 12027628456416746422278) (lf 15839297700) (lf 3391829))) (node (node (node (lf 1613957) (lf 1089590) (lf 1613957) (lf 1613957)) (lf 7315234853) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 10403094675) (lf 1187926) (lf 10403094675) (lf 10403094675)) (lf 34638441930775) (lf 119311307448473) (lf 17249050849)) (node (node (lf 102815008776339) (lf 123158724870216) (lf 102815008776339) (lf 102815008776339)) (lf 12819325103) (lf 69825498701855) (lf 3244331)) (node (lf 3422855203) (lf 114912455614601) (lf 61030076801067) (lf 3342685))) (node (node (node (lf 368657) (lf 1089656) (lf 368657) (lf 368657)) (lf 4228243499) (lf 132505178595533) (lf 1007699)) (node (node (lf 99516339658901) (lf 10200989720) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 120960977551514) (lf 3547567)) (node (node (lf 10805813403) (lf 15704342614) (lf 10805813403) (lf 10805813403)) (lf 1153025970829459632) (lf 1585320401457348688) (lf 3359035)) (node (lf 1482917) (lf 129206375243971) (lf 68727060930667) (lf 3342701))) (node (node (node (lf 647199) (lf 13422362631) (lf 647199) (lf 647199)) (lf 1369155862660481040) (lf 5704933395) (lf 8523833435)) (node (node (lf 83573018345606) (lf 12080300084) (lf 83573018345606) (lf 83573018345606)) (lf 33539064504365) (lf 68725718556701) (lf 3326223)) (node (node (lf 6375596059) (lf 131957099724906) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 141302345441441) (lf 3195205)) (node (lf 101166882275492) (lf 6241787981) (lf 139104127639725) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 5302214727) (lf 132507192090799)) (node (node (lf 1450129) (lf 10201735192) (lf 1450129) (lf 1450129)) (lf 33538930286613) (lf 120960776315028) (lf 139104060407996)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 16980091053) (lf 9298167940976811278492) (lf 3244321)) (node (lf 10805829789) (lf 1646665) (lf 15973531814) (lf 3359063))) (node (node (node (lf 319495) (lf 14228168788) (lf 319495) (lf 319495)) (lf 15906218155) (lf 8781650092566125297862) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 15033573472) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835849238) (lf 123159866572952) (lf 3187075)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341489) (lf 69825364451407) (lf 3309873)) (node (lf 6644129827) (lf 972888033719779464) (lf 109412288176133265261412394) (lf 3342687))) (node (node (node (lf 1286289) (lf 1089662) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 123709085556937) (lf 679987)) (node (node (lf 6641530511650192507012) (lf 10201251864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 3227913)) (node (node (lf 10805813397) (lf 1032278) (lf 10805813397) (lf 10805813397)) (lf 1153024871049330848) (lf 1585320401323032608) (lf 3522875)) (node (lf 1368227) (lf 129207314800843) (lf 68727060930637) (lf 3375473))) (node (node (node (lf 1433745) (lf 1106006) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 6107586627) (lf 8255135803)) (node (node (lf 18143619768341) (lf 131953475846196) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860061) (lf 123709890977997) (lf 3178773)) (node (node (lf 10805829787) (lf 16107110512) (lf 10805829787) (lf 10805829787)) (lf 11953868503918561476612) (lf 9445746397716005191840) (lf 3227975)) (node (lf 101166882259080) (lf 7315628109) (lf 139104396091597) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 1187845) (lf 1089541) (lf 1089541)) (lf 3288703019) (lf 7449731143) (lf 16040943791)) (node (node (lf 1812111379) (lf 1187894) (lf 1812111379) (lf 1812111379)) (lf 11363464594523139899412) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 10404368998033204142098) (lf 128655343566906) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576148527) (lf 53332690034775) (lf 3195173)) (node (lf 10805813401) (lf 57729259986953) (lf 1925227) (lf 3539287))) (node (node (node (lf 1368199) (lf 14630821978) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 53331750395977) (lf 141303419347121)) (node (node (lf 46732801187861) (lf 16107315312) (lf 46732801187861) (lf 46732801187861)) (lf 66524279136309) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 4093878299) (lf 123159530176596) (lf 4093878299) (lf 4093878299)) (lf 17248542897) (lf 105784551419033653416149022) (lf 3506485)) (node (lf 93469629776035) (lf 58829979623499) (lf 131407546245291) (lf 3473761))) (node (node (node (lf 1679517) (lf 10200743943) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 8265082710607389065360) (lf 25233924152)) (node (node (lf 47830836387863) (lf 131951596797976) (lf 47830836387863) (lf 47830836387863)) (lf 105015911211163) (lf 68725718605901) (lf 3260685)) (node (node (lf 14832607389) (lf 14630715482) (lf 14832607389) (lf 14832607389)) (lf 6644342851) (lf 123710025179297) (lf 3309885)) (node (lf 12416508069) (lf 1053962173398221003) (lf 16175177963) (lf 3482023))) (node (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (lf 1974449) (lf 51132995624981) (lf 1711436586065690716)) (node (node (lf 18143619751945) (lf 12482723894) (lf 18143619751945) (lf 18143619751945)) (lf 11658900734477227950124) (lf 139103053766869) (lf 3211543)) (node (node (lf 10671579287) (lf 1032312) (lf 10671579287) (lf 10671579287)) (lf 13758963909) (lf 7181459523) (lf 3457353)) (node (lf 58827831861283) (lf 15906480331) (lf 9298240007368015970476) (lf 3375485)))) (node (node (node (node (lf 565253) (lf 10201636888) (lf 565253) (lf 565253)) (lf 3288703013) (lf 14966989007) (lf 62129856946257)) (node (node (lf 5570224147) (lf 13422960712) (lf 5570224147) (lf 5570224147)) (lf 103366442524820) (lf 1540278906820018198) (lf 1720444884026638398)) (node (node (lf 120407194837147) (lf 12483280954) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 53332690001999) (lf 3227943)) (node (lf 8264866511433774596240) (lf 12101532530700077023240) (lf 59930565173323) (lf 3490139))) (node (node (node (lf 9740205138888510980100) (lf 15704563818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288719399) (lf 101553310987325458780586000) (lf 9445818464107209818288)) (node (node (lf 99516071190675) (lf 16912621692) (lf 99516071190675) (lf 99516071190675)) (lf 1515701) (lf 121510733373595) (lf 3350935)) (node (node (lf 6241394717) (lf 138552693194836) (lf 6241394717) (lf 6241394717)) (lf 17248526513) (lf 122610177917086) (lf 3424567)) (node (lf 1351843) (lf 113813212455107) (lf 130857723322538) (lf 3342691))) (node (node (node (lf 385041) (lf 442375) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 8855446076609772716176) (lf 8389615723)) (node (node (lf 84022336846697872777953286) (lf 12080037940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855787295844155546) (lf 53332555767837) (lf 3211535)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 13356277955) (lf 123709890896033) (lf 3309887)) (node (lf 12416589989) (lf 5167996997) (lf 16980484331) (lf 3506547))) (node (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 1531270608053633044) (lf 1711436585126035516)) (node (node (lf 10330428900450345582600) (lf 14630469686) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12685107373) (lf 123709890928845) (lf 3490073)) (node (lf 14966579351) (lf 1630279) (lf 1933508) (lf 3178833)) (node (lf 129204361732267) (lf 14832738501) (lf 62129856929839) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p2368195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x298434c4a8d8cba023c0468a8d0fee1b244028ae58d3a2b8e18a834c951b023c0468a8d0cf52b862a4867b15bf280c3d94add8122023c32086810c792b6e048808f0bd22b66352864295af0b7444d4abb8cca2aea56ac3670bbe15fa569c591159a28bc3294ad1816a0a52566c43d0a8d2b1e154880b0e7f1fac39f49fb93f611f24d7c6670f321f6440284b50ca21a641da85a50bf216f4459455180e201b429e85511146229c45d89af0a2a2b1c4478acd159f2ad432b4acd88c22b2e3f28ac98d921e3c5618896958f023404582c5021528be51787e894b7296c55c49af81a6228c4538515099602340458ac7112626bc05680b5111e0b140864ac7958e0234045806d10aa03a4161810c958f01b442a80a501d526be23089ae958b29643f24ac381b21272560c78501b21b243c7849c957f132c2b84abd88c211ea55dc5fb0d312ae6230847c956f061c2a64ab58572225a243c053009e121c2864ab387aa1322558c5210d312abe06c888e955b10f43154aab887a188a4c9c99305551ac63fa86b09337266c0354aa984f20aaa553c5b30b560f8c1dd4a0d816a2832552c6d100992a8e28a8570954317e431e4a9f856e225a54ec461153702d423e498393061b4a54cc2bb0cad1abe1bf836707591ab635786ac952f0c54172834a952b194c05a87ef0d8a11f2361c7fd0d861fa432b4a9380d6182437287ad0f951de63f9877894131a9454989e90bde2822549c68b0d12142c51c4a918cba19ec3fb86c9100a261a547c295052e0acc546c2e5069d28ee2298a3a93d30c444f44a8b87fa2a261fc857e950b2a14543c5050be61a1a542c98f0d0e1a2428389e895072a0c2f985f5150917c654185f10bde2a164d4805b06221a2a541c6870d120c3c4d4c4fd13512a06213841b0c8129be1628a6e94ff12a42b949bb8c2626ea53ec2770c8529ee06584a50211289e0a88403144d29e618689d694ef0ddc4bd4a75838e07ba539c80b143e194a538c7d70eed29be0ce810a94db007400d89fd84f227f2535c5c50afd29a618d8a3494cf27843f34a658d921e3c24d4a638cee29864ec87f694bf271c24d4a5d8fd61e4a52dc9ab09352966403878e94af20c406c882494ab177c347475d80d60c9437187c90eb9294e0e385808ea71fd43a94a2b881628aa4fac2bf13e91ea63f987a88f5f0bf414e46e78f5e1afe03586bf0dcd294617582cc949f10f42a64a4d8f0e1fec3d94a4b8c9e11fa524c2790529291e2f5805a948b175c31e4a4392fe19ea520c5250d3d28fe1bc857e947b17bc3214a3b8bd6190a51cc5ef144d25fe4bf8734946f25fc3c44a358a421a72519c699146327643d8425984b201fa517c6c30f6926b64d68804945b14942a68a2b881a1a62514c7fb0e65289e2f8805a944b03fc511c7ef14431eec37f4a1f8d861fa2381c7f30e05287634e84190d35286e3fa87049433195c4ed869c942f126c20b8698942b180434c4a1384ee0d32508c01f00362832507c37b00b52836230847e94170c0c16e4a098a121a1a503c67b140b1f9c501c7fb0ff128064c8873093ff146c34e49fd852a27e64fc873293f71e1c4fcc6c113ef1f9c32b49f584ee0d3a4f9c2bf053927c61e884c893df13b426246c78d8e1ce24f6c27703d927ae36488050d3527a6187805a93cf276c32b46c58d8a1e2a4f2c78b13c71eec39b49e18ff61e1a4efc2bf038e079a4eec69b13b71f944ecc8071009275e0e3829c8e3f0dc400a46b78d6e1c7c0e649d58fd21fac3e949d3899e19ea4e8c7770fae1fb24e7c7e30e3d1d1e3648746939b09ec00e801b0529272e1bc83b29393177c34449c78f261fac405476f8fc61dba4d1c9a30e65271613d82eb0521270e2e785d100990a8e1bd848905460c2c184805a938316142c084010bda016a4dfc5850b0210041be49b7885626da4dec20b0b8526ee308807e937326e41b18423071a01fc1ea845104a20fdc31e49b9884e26de12e807e83fb0494096812b03fa0054100820500b60f0403f41fd824a04ac1e283cb00b607f403f49a587ee08bc02d499d933a2574332896493471fec3f34985930a001a4d0c11d05b926764b289a512c6268c4d082090416080c45788771076199c4ce895107a20f3c1e4801500fe016c09684fd136b0b740c084c4936704b426249b181b20aaa4d7c49d08fa26ae4d6878e934726841048203115e21dc41d89a312ca1974333896312a204ac092807f1316016c2de84fb085a13024d1c9a10406268c457883b098e259432e8963135613f402d49ad8d921e124d5c4fb098d26a627d805a934325944d088af107619744b189a905c2267632e8963060e26724d4c5c113160c1c17049a1915e20ec4d0814b12ca19744ce8963131617024d3c5bf0b8608dc1fb805a934322bc41d89a3024a0b6c4d085bf1316258c4d2c65d12c9268e4a8866712c926860bc88af10ee20ec12e807f084e25942e0865d0cce258c4a8899f824a262a4cec8af10761974333896312a20c141e4805a93371b7c4ccc04d0d671acc369425f83a2097a356c6ad000d265e1e885c0932b001c02686ad0fe61b424c9c7e51323201c39d498d931a1b724c7c5f500b526363f9877e9317179c2f2805a93130bf416e498786361a6a4c2c06b0d621fd436f49838d66260636f806a92ff1b0c3fe497d86c216f24bdc1c70b09) (ReplayFast.packedGroup 6 0x2d5401d8b77830a0d125bac04103de07b40dc81bf038a0a5414880ad05ca041416d819704a6083c5b9c05b0bc22cea4c6c6250c52173c4c64b71836a0b6a5b7c6c90c492dae33084cf0ced2da613c81ef03da06e40e5829114020ab25b3c9c7158500ee01d8041119a036415c80fc8d0b21ac5b4833f0d0a2d9a5b4c8fb0f5e239413c886b114620bc5b5893f16d20b9418082ff00b62db61bb857f0b0a17142f081b91272197c33c87fd0fd61cd414882b712792d360528b4c96d70c0c5b4c3450d0a05c40754b6781d605dc16e4b65927a24dc2908b6395ea194a5b0c1cb05592d7e451882f05ca0c0c18082ff052224fc02d81b90cba0ddc33c8b5d8b8a160a4c6c941114221a449f86ab0cba150434c869b145610fc0b6832113192d6e227856c833f067c16e498d931a01aa5acc20b05b52d5e16e819f06892d56172833f16a91ebe0e387ae96ab0a440dc81e6833f05bc0a3819e96a706142a64b5180820674254810a8e3f06fc38f4b4f85ca19e25a6c2fd060203425a5c46912692d2635484550c812d1e451882f069a0d1435282e506020bfc49f867900b61714228863c95eb1f94403878f0fd21fac4058af50d312d161e183cd00b600541808b4382420b725a0c625167f19e459eca030fa12cee1bb857e96730b8c16d814b134d2cde15982b711ca0bf41a24a478bda291a3b6c7f30ed92cd6140831b05992cce36b87c90e221b443f986dd10161a7434c824d0f6a0c8c0358a2d082e062c15c80d90cae2b142504b318ffa1ed4271867b027a1522597c3230a6a1a72596c38d083a10ac31e4b2b84ae083a594c649164f195c592c9a305211426285850900b52c8e282850700b52c860f183b2963f147c2a68b1d8812126a4dfc9bf1637009c2c247db8fb6194258cc1bf0b01096601b8258962f09ec13c88f6962b1fcc36e4b1386c20f52588c06b01be1b8c3e486fa961f09ec1484b0584f226c2558c65d15612bee32e8676948b0244047860b14891e263f587888dfb1fac37e4aef8122023c5774ad7862a2bea3a1c7630e8529d6332869a81cb0c5444b808f011a0c6c44d8303068a040c07249af816a120a402c1bf036d1ee616283448d831fec40240e580da2154072868581520b72287c9db0d31041e083888e87bb023c04582bf14e90b2646188bb07ba1a14029804f0aa20244046850f0ae61aa445383dd0d0a014c0278511115622fc2a88091011a143c2b9852b099622dc3dc86530d820cec453855101220f74046804f00a61a1428785730a2222fc45584cb0d5222dc45d87b90ca619843f382c90ff61714402c7f90ced1ee62c889cb113d1a1640286a70d090b2629584690fce1fa43f287fb0fd6201c3cd880b05911a16342889f07ba013c02989cb0a191a1640286851156132c3dc86a7115d0b2633389af096e1a74087831505922b5a3dcc8c30cce22ec28d87b8900b22ec40283dd11561544048808d009e014c2658573115e143458288b71396227c461851b15a5272e048808b13952c16048808f16092c2e3eb87d4900b2b6c0378071100a177c30c4ae9821a223a402cadb116e17e41ee88ab0aa20244046804f00a6230c402850d0d4e15ca572c59115bb194c56cca6708f5201633384cb0a0222bc28d8699100a201c3d88acd151b28fc44f4a5f837216024f1c091011e2b621eec3dd114d1e2e3c589e305251e4e1b3847a8f0f297c34c43dd917622ac1ee852b11851c16370806a890f164457f8a050ca50f761ee88ab08d2156c4288081102e132c4618667090e195c3f387e90fca1fec3f588070f0e1fe43cd87db10161e3c25a84b70d321a7424d849d049a105c0b48359013a01ac36f87f50e0a1b4c3bd87931146140445f8ae90cee19ec45b813713851e4e55c847b026a0f7c08a83bd05921694328448791860f742ad88ab0996121c28088a3156a223c254889f0566199c234808f011a1e4c3f5880b15c91e4e3c487930fd211ec24d83930ca5121e15983dd0ab6132c54688be87bb22ac046808b009e014c457850d0a1e121c58583dd020a0acc46188bb114e145c253889f09962b7445b8b038b222c0c5664add8cce132c2348517161e2b7434c4b0f901620143f588070f261fa43d8849b0cb62c361ca854687bb22ec4618485099622bc28d888f114e12bc234838f161a1fac3da880b07b92c36048808b0f26126c1bf83ac87bb199c51a851b0d3209342348851010215242a38187145601ac36f86dd0fea1fcc3bd877f161a1f9c3f287fb100e1e6c3c784b509360f741ac844115760ef2586c547146a0c5434c808f011a2a644498897061a0ae41a5865b0d4a188445b4b0b80da215406988c301d2199c28d84cb094e229c44f8469093a1e3c3ca88070f761ec44078acd0d3222dc56ec5f915b91ee6047808d0d4a22dc2c88acd0f6a1ee43f587bb0fd2203c32d869d05662c2618a8344960f28c42a44b058bd218fa581ca2f0cb52c063dd87b895ff197c2e38676956700440968ab295fb0acc1a24afb81a60aaa57cc3750afd2bde2348ac295eb191c24e4af38cc60bac33d4af194b21ec2577c5c50c8515462a8807100da14f4276853e95d31974048808f15d11f3e31186c9900a201c3e746c18cba023c04687e50fce1b2436088050ff21a7433d831515db0b941a24aeb94c219ea574c6430c8217142fc8ae78cee)) (q (ReplayFast.packedGroup 6 0x1f94403873b0f6a1fb43eb87770e6622844168869081a1a6c34c83210a4a01ac36f87f50da61c5c5dc867b05e201341f483ed0a9e0e8407a80f7055a0a540d181ba881b09e432e86530fd21fac405899f0fca201c39d87b50fda1f5c3bb87e70ff61ccc3fc893b01e22eec292840d082e151c1cf867501ee0a4a5ddc279049619745db88a1105a21a403586df0dca1fd43d686d30f962ee433d82f1009a172c304454591f624f4359893b12821aa449b86a5127e197432987e90fd6202c4cf87b50fce1fec39987f904ee228441688690a8a1a6c34c83210a4a01ac36f87f50da61ebc4728279056e2edc5d78bb90cf60bc402682e507d20d140c2854e9773138433a804d0da3089c148454591f624f4359893b12821aa449b86a5127e197401d89210ca61fa43f5880b133e1f94403873b0fda1f5c3bb87e70ff61ccc3fc8277114220b443487af11ca09e415b824b176e03c40c2834505ca19e433d8293052213842a28227009a1b4436b87f30f921b74388806b0316105c07b839e81e3197432987e70ff61fe43f288070e7609e415b824b0bf21fa43f5880b133e1ed43f687d70eee1ccc450882d10d228b403586df0dba1fd43f986d30ece1b2c5d785c50c7a10c42a6854f0d2e138433a836f05560a4c078803c86df0e7c1d0835106dd2ede2718bb585e619ea5d7c6790cee0bcc17884e10099092e126824b0551267e19186b78a4e1a72359c8fb127a00ec49088a1105a21a435b82b3058a0afc19d88cd11ca09e454c87e70fda1fa43f287fb0fae1fac40387f90e661f54405873b0f1e250449980d905560ab419083230396267c353893f0cba02cc5b286990d6614cc4c1c98313852d9606c8b7a933f036449e861b114620bc49b86ab16ca14842fd8ad3158624e42658469126a1a3c4cf82dc97531a6c19083230d66174405989c30da21b4c3f987f50dba1cb40358265086618a2059c0b305e60a4a5bbc32113351ade47d893d00762484450882d10d2250449986530fce1fb43f487fb0fae1fac3fc87330faa1ed440586b716ee1a9c49f865d165e1a6c34c83210a6601ac36f86dd0fea1fcc369872b1752270c3d788e504f20adc5ccc2f3176219ea5bbc9410c3624dc355843d0a420c0c314854d04c22dda35bc8fb127a00ec49089330ca61fa43f5880b0fda1f5c3ea87e70ff61ccc3fc8941114220b443488a3105e17e430186010bf624e45d786a7127e1974597806b0dbe1fd436986b704c209c45cc85c5138616f409987af00b623941f98279056e0bcc5d9cb510b052e6632e88a1105a19e43158677028a10e402682f117311ade450860110d2180c47d893d0076194c3f487eb10161974597806b0dbe1fd436987e5100e1e3c39d87e70ff61ccc3fc882d0d6e06741a28b3705ca0bf433c867b11ca270c13c8bb182860a4a35bc86b114221a4451882f119a010c06c82b903da1adc0e58ac30c9e0ab25d7c941127a00ec49089330ca61fa43f587b50fda1f5c3ea861b126e1aac21e852106062b4c2a684cb030a0d14130862b0b8a1a3a5d0cba100fd2eb6260893497570adc5cc4ba197420b725cbc86b114620bc2a6854f0a2a146c2658935098213140fe8b388d6719e43118b9705e60bc421c86b28db301343d686d8975319e4312822104c92e9e2958ba588d2126a5d1c1550ad92e860938014973f197c2e38678973b133c49a4b9b8c760ff43204b998f5e23925cbc6250cf20bc41324b95887a1f3c55847b78faa1f5c3db4b9394061e423bac7eb0eea0e7a59fcb3f0c452e4655d8a6115fd2e3e06982ac971b138433b403b807624f416288cd057e239447d8279071e0acc4a0893301b219643f288070f1e1cec15582ad039621a441688a10fde1eec37f832106462e2c5bd8b6297171484299806b0dc61b743e487f30e221b2c01f80fb01fa02cc0c64b89860628e45c3c19b06952e1632e86788d631ac4003419f833e0d2a5c1c1cb16f625025c0c2650d670134359872c8ed31f8c3b44b69848208fc1544a2384120b6a01dc8fb114620bc3d788e504f22e0446682b5144609c449e86590fce1fec399803b05ca0c04148805b03720d0e1bb8584807723ec4998b81119a03643d788e5056a09e41a18a2304e224f432c87e5100e1cec15681cb04d6228c417834905ba0b6c0c281470076016c0f58377037e15fc2f0820e944723ec3d788e51702233415a893301b20d0c1a3834d05ca06145b4893d00771964511803a970323ec3d788e504f20d0c451882f008224f415b86590fce1fec3998b5504d609c45c0805b06ee15fc2c285e1037206fc107829105ca0b6a5c0c301032e0d22221c44316fb0e2c1d64b55868e07bc1728b5183720a42370cb230d151ade29a869700d60abc15586e105061ada5a6c7f50ecd1a16020868516a126361818b230d191a16254819d021a2d341a4434391f624cc1c7882f0d0a24f432987ed0fd21f943eb87eb100e1f54405873b0f1e2d54130827706860cfc49d82dd0f5e239413c82b716fe2dd446680d905560ab40e5894116fa1a9c49f898d16f717e434b8b7a96ff029c0a480d096fb24f432987e5100e1e3c49b8b650a4217e45bdc4a116f30dfc2c74b75808204125aac8fb126624f434286530fde1eec37f87e5100e1cec3f387fb0e66228c41787af11ca09e415b8b75119a036415681cb03da) (ReplayFast.packedGroup 6 0x195c47287e70fd21f9413c87fb0fd6201c3fc880b0e76267c12586d316ee24e2369c65d176e181403586df0fea1b4c5b28bae96ef175c2de863d08360fc422b47cb8c3e24ec49e86a9126e2504352893f0cba23ec13b88a1105a21a41a287af030a239413c82b70cae1f9c3f487e50ff61fac40387f90f6a202c39d8bb7133e28b4125806b0dbe1b943fa87ad0da61f2c5d7860916cb17342e5804c96c3248430f893b0d5224dc352893f127a250413b85f9007623ec43588a316c224e430386050b260e9c31e86dd16e2074438b82da8dbb07b40208b56874f09dc22583a68b27197445088690566195c3f487eb1016267c03586dd0fe61f042c943a7868a05bc0e8858f074e07b25b0c61f12762504352893f0cba24f4354893704ee17e443588a3105e2d842e285dd16ca0acc32b87e70ff61fe433b84cf126a049416e4b65868a065c5ab4b618c7a0b6c228844b0406082402d89a100fd187e2fc803b10d6228c417861f04d609c419f89410bf624e449e859112422d560ea85e100b60b7416d8121041616e400a87d506e20d92513c5df03ab0b6c2c0820b03aa163c3eac38b07122e8230fc03b0c3a23ec451882f0c3e0b9417e830306020d0417f88e5127e016c13c89410bf6197449c86790ffa1fac39a893d0b222cdc1488921037217841bb85828f1f17842de83f30afd187e47d8933127a1e3c15982c5057e23344728a9901b209e430f478f8bf225042fd8939067224f449988fb068a1ebc0ce88e5119a09e415b8a9901b2187e3f288070e761e3c1568b8305550ce630d88a3105e1aac2ef868f05b616f41fa820300b6097e0a682dc83470e2c0b7c07f02de0b72078c469126500ee0d188a3105e03c4162803b127609dc12f893f06060d2c0cf8b89032a1f5431d425f8c3e00ec49d893d01e20b1446682bf11ca2a643f487eb10161f9c3fd87f91282068c451882f0cba1a6428a8777126e097c172830106720bfc33d805b09962636229857084bf24f44a080f1058a233415f88e5007624ec13b861f0eee24dc0d1886b114620bc1a5819b032a097c3eac86b114626ea3bbca990d671fa43f5880b156224ca346c689144e1a2a12fc641173618ec226805b00fe08bc12f45dd8bb6177402d403b927a00ec49080f1058a233415f88e511f62a643f288070e761fa43f5880b0fda1f5c3ea87e70ff61ccc1598941034622844168869114620bc30f8777127e0c0c359893716aa24e44c6819b0a0e0d2c34682610b8a18925aac8a110d22aec53a816d16aa17143444b5584f218943118b69086601ac36e87f30e5609944e1c221043e0a424c6c98b0d1a2c8c4c1c20305b51dde54c87e90fd6202c3f687d70faa1f9c3fd87330ff209e432e8ba88c3f250449e80f1058a151646682bf11ca23ec54c87e5100e1e3c39d8279056624cc06c82ab055a072c5b240f1834623ec49e803b10d6228c41780f1126e151449d8277068e0d3417e819d11ca010c13c82b70caa1f9c3fd873316a915160788937127a25040d188fb00762484450882d10d2228c41787af11ca0adc32a87e70fda1fa43fd87d70fd61fe439987d51016151430f826104e218a431284330b8a1ddc4c6893e8eef0adc13c865d0d360c84191806b0dbe1fd43698b9913851d9e0a1867a8c3f23ec49e87af11ca0adc32a87e70ff61ccc13c80f1126e068c01d886b114620bc1a6819d00862d522a2c7af11ca03c449b89410346228c41785fb1272260c1388545127e0c0c59183490d1a066c4c5454581e224dc3d788e5130609c413589410c02180c47d893d056e19543f487eb10161fb43eb87770fce1fec39987f904f2068c01d8921114220b4434865d16c2187c2e78933165e01ac36f86dd0fea1fcc36987670d96151401e836e96c319742fd89390bf221ac451882f0cf20b941a4819b032a016c03f83c30bc216f24c1c8fb127a0adc32a87e5100e1cec3f387fb0e66068c01d840d126503c649e8941034623ec01d8921114220b443488a3105e194c3f387e90ff61fac3fc87330f6a202c4c1893b04ee0d1c1a682e505fa0c0c18082ff030a239449f805b04f20adc07882910cba19e41ed8227133e2edc34d8a2d16ed2c5658a806a930723ec49e803b1242194c3f288070e761fa43f5880b0f6a1fb43eb87d50fce1fec3fc8941034622844168869087a2d844728279056e2e5c311862904c22da41a3834d0606061449f854d0a4a260a5cbc8fb127a00ec49086530fda1f5c3ea843d16c223943f487eb10161ed43f387fb0ff215044a081a3114220b443488a3105e17e430186010bf624e45cb826104e218ac2e285bd130624fc181868d069205441fa89a90a19260e32e899f176e260a5cbc34d030a2e5a5b0c941034621ac451882f05fa0d1c1a4826104d609c4314862b131217e42fd85c502de051c49c807f00b60f0c2de4b33868e0b140cf4717845e083a359c54104f22334450882d114610f4311862904c2088c5b482650e5a1fd43698545127e0c0c0cf45458166270a206c27910d6228c4178347069a0b940ce8291119a010c0dc80d916c207920d1c8fb127a00ec49088a1105a21a4359893b04ee1a943548941127e24dc32e86530fce1fa43fd87eb0ff2151415982c5057e23344728bb703462ebc49985211665068e32e86530fce1fec3fc8bb704f21fa43f5880b133e))) (q (q (ReplayFast.packedGroup 6 0x145429585fb126a24e41e784c08aaf24f401d8333127623ec4a0886b11460c9c194807f062a20bc2a086ab126614843d788e5056e0b5e32b87e90fd6202c51a85571576199c2fc893905ae24d22b4c3030d1a0d3a2b3c65d146a20243fd87f90cee132c2678bac8ab315c42b5819d0959155e18a88a3105e1a6c53a8667127224d430a82d7879e16f42e1898b05ae13f4263440d8d921a6a1ecc935079e16f21a1c197069d0d06216841f0c81076e31d84210c85067e1e7816f8c2a16f2073c041076100ee01d819f1242039c13b8b511275039e0cf892102de076c01d88fb10d6228c2c58941127a24cc2c8893b0c22182c4dd833b13be24e447286650cae1f9c3f487e50ff61fac403873310161cec34c85150a4214ac49b89350d5228ec0ca840d02562acc16280e703050ce6518854c83471f5c3e2419f833e0bfc451882f0602016c0b78377034616242c28a8b03c60eb20d1c941033e0bf447288fb127a0adc181893f03b60d0c0cf8303127e250432e82fd11ca23ec49e82b7105e068c0ed86850671067e0d1816f10d6228c41783410aae09dc135827103be067c37083d8833f20bc451886b02de068c1a0855704ee077c138826b033e0f6416e85f30d162a0c0a6850c8aaf228c0d18341105e0d2c2ab819b12822a142b3865d127d155e0d188a316650d0645181a3127a05bc0ed88fb10d620bc1a3834904d60cec3d788e512820d04342819500fe185449c866506710d060d18349128223ec49e833b03b60d041a1893e8683228c41786890d162a0c2f981510a19068e0d1833f11f624f41a08b3705fa239413c89410aae1d8c39c86c316bd155e3f8865683470e3c0ed803b11f624f40d1861b0d4a1aa44a0893f126e19742ab82b30cae1fa43f5880b0d361a6419085250b25155e49e88a310d605bc4dd827711f6076c1a28191119a0ae41a14339919a155c47d41a382de21ac451882f03461a9c4a0893f0cba159c2ac826b04e2067c1ec82db067206fc38b43d9833e0ce41ec4567928223ec49e833b03b60b1415f88cd0aae239219cc5e30b6e178430a833905bd15664a086a7127e197449e88fb0676076c3d7834511ca06744668557927a0e3c450882d10d224cc06c86570fd21fbc57a87eb0f7614d440586ff17161016190869a87b3067c2028584834724dc47d893d12760cec43588a3105e195c3f487eb10162504355819f0bbe24e40d18aba874f0104086419f8afe16042ac8377038a016a0b7c1db007623ec451882f02de067c4908941127a164449d82770c760cec2f48a47127e0c041a5819b0685067e0cf8303127e0bf447288fb04f20bfc451882f0602016c1728b6c868724dc1d3893c83ab279c558419f82de21ac451882f033e09ac13882dd05b6075410781cf037e163c2c2838b06ee0ce603f811d00b5067e0b781db11f6228c417834706960acc162893d119a25040cf819b0672016c1bb8a8b126615fc2c280d907ee100c59086570aae2bd426083d882df00ec0b7827712760d0c5b0440586ee17da1a1c8fb127a05bc13b833b105e21ac19f827104d6228c16e82db0ace1a9c5aa820f080a06fc1a14567926624f44a0893b10d6228c41789370d561484513865712721f944ec8aba8ab315fc2c08371037e2d0c00a416f83b600ec47d893d02de24842c8893b0d4a1aa44a0893f126e0cec1d3c6b30cad0cee1598baa82df23ec49e88a3105e25040b7830306020cec1a082ff127e2cdc02d865d0ab20e9a2b0c7eb0e6915663e5893c874f24f44a0893f0cba0b9449d878f127208162e381fd8d8619e20b7c941127a05bc35286a9127e24dc0ed886b114620bc0fe82c5057e23343bb88e483fb0b6c16e83450dba0e9c0a381d1039e18f42ee871682df24f40b782c5119a0acc417886b128223ec0ed88a305ba0b6c0fe86a7040a0ce449980d9080a195c57a805706ee1454295857f126a100c4d284c0880b016c2fb81210afe1c7c2c0433985b608bc217420585b60b74105820904061f542c781d70f1e161402d8371024200520fec93d127625040ed8937067224e432b86650fd21fac405869903471484499416f927a23ec49d87af11ca0adc1a2882f10d625040ed88a305ba0b6c0a3861f0d4e15642b385610ad20674466816f03fa08bc2fb83770756068c1c482051266005406c8657025a2bd41ecc52b126907f616d82dd085e016c1bb84050756108c0fe838907b110be0e2858082df0b6c105820904061f540b78b45085d187e16d88a306722d5c36e804103a2073c0f781c5041d15163fd87c283b700ec43588a3105e17e430f854504ee09c449d893d0b2224844a085fb127207541808b7283ab2ce4105827104d61f5416e81d50b1e17840ed805b168f051c1a445458c3e17e401d88a3105e151418082ff00b62e6c49d8b4716c324845a8c59112792d1e01d861f0bf2151418088a3105e0bfc02d8b9b1276187417e88e5060624fc47d827905ca24f415b8377128219742fd867912721ff42f087eb0b061cd45a845458c3e0d1c49e82c50a8a250236fc1cb16f5187e2fc88fb114620bc30f893b04ee24f436f82e505fa0c041a082ff11ca2cdc02d82790cae291c3f3863d0ff60fe43998bb28f971b0c5a346df8c3e24ec4a086a5127e197449e88fb0d5224dc13b85f9114220b443488a316c20e3c3e582b3057e) (ReplayFast.packedGroup 6 0x295e26e8b9c82c7058c04e81168f4b13a430f87a48e9f002c3a745698ad22092518c8011602152221bc4e1086d28ae250849b013e037a04ac09508da1272513c9991302149443b8a2b09c21fec2a64a198b4207ea50bc01b0032295c07d49df891e24f24ddc379091926e61ba848c936f057c2a449a58b4e07ea4cac0b7052d264e23380b108f9261e2998a16919b105c24d48778a4a21da455c8ed0bf623ba445c52110dd221e4af85fb12b9119623284670d6106d60da820c910711844a7487f8f162ae21abc3570dd521ee23380b113f5204e155824b1026038243bca2b0a8d21ce23285770d7921be230849c82eb05d41a5486b801a002401b48658b560f8c2d94861812e045a42ec5d70b0121662f1858690ab109416b48538bf6159a427c4df09b62662238c4710bb9212e2bb846f0dd5143e2878654886f10dc2a348479516115a421c967087a24a23b2c4611016203c3c48a5d0eca1af241fca650fc920ee23f829506ce06e42c24837938e1a62419c31b055520be56189049057107422b4827863e0c744cd411382262652411c43d073d207e04480850a99206e4f48688903322ac006800900161cca3b2cb0109360e442a3400786da001c3b5439186b6102423d839107ca1d923fcc7f902292056334866f12b51d961b687650edb1db41c348138df21c12403c6eb10111fee0c5861f0e21103e018840f070e001c3b847f9943626023fac71f07791fce234849c8fd719a433389128fd31fa43f589510a5625123f5c51b0a42250a3f4c965129e145c4ad47e385020aa23f0c961099e255a3efc41f08520ec23eec20b16711f6e21d843513351f66066830b053d1f5e06c84a08fab2594267895a8f97095c12d81b68f93198c32f89168f8b05fc07447c38cc2197c4a947bf8f76241455d89028f7b009458d47bb86361a723dbc6630cba247a3d6c8d101b223fa3cdc7a30f361eb433b47af8922055424647ad8cf20bac47584cf11d11e8e33086631225125e24b82ac8f371e6c48986610ced1e7e2de822f0b851e6e48a84cf12251e662a587b70c551e563538a84802b210c00a477b90661e6a3bbc82f0f311d8e41387948ec3212c3bd475990761dda3a7c8470ec51d2642787608e8b20fc3ac473b90461d3a39cc81f0e911cd641587448e6720dc39d407f90361ce2019c8190e6900860108032805320540144017802e1cca021c021008500f6041803c807f020c01f403d805600f201fc02b007d0036006807e8017002c03f4009801201fa00ac87f00291e6e43780148f3321ac00a479590c200523bdc88700291dde43b80148ec7220c00a4761911600523acc87b00291d3e42e80148e93216400a474590ca005239dc87300291ce642a80148e6b214c00a407580ea0052039c073002900e601c8014806f00dc00a403380660052014c02900291cce409801480ef01dc00a4035806a0052026c7610099001e3b0800680d71eb403545f18f5a17c2389c7ad0e251a363e4868c8c3f1f2430f45e78f92179a35cc7e30d7117763f185dc8e4b1f8c3a247198fc61c6237cc7e30df11bc63f186f08d9f1f8c36747238fea1e8a38fc7f50ef51c063fa87248dff1fcc3ac46f58fe61c8a376c7f30de91af63f586bc8dd71fec3ed46e98ff61e6a372c7fb0e911aee40386ba8d67201c35946e3900e1e62051c76301451b863b1874e8dbb1d8c38046b58f761ad236dc7bb0f3d1b5e3dd87948ca31f8432846d58fbe194235ec7dd0ca11aee3ec86508af71efc2bd46b98f7a15ea051c6ed01451ad637580a28d671ba4051406b8dca01aa346c6e300d5013636d804c8d0b1b54026461f8dae0132003c6bd000d17c635d80068bcf1ae400345dd8d6a001a151c027054516de01c89b88b27195c4b0458b80722cb22c4c6a50be115ae3348a688ad30adc53640e1805a0382133c08704cd062e042818a831b02140c640bb803602ea2b3c669130d09960438264837700740dd40df805a037a0e6c02f03990e1e018838686db007c1b6443f811210fa01ec019007911060448440807f006401f40b9803602e222fc65d0d35117615f87ae88b7024422e438d80720e3222cc09108bd115e048845686fb024422d40cf81221162011c023019d034601180d0808700cc021433b807226da074c03501d103ae01a80ea8667009c1be432d80462dfa16bc3f3162500ee01d8941062a228c417893d05ae159c1598333065a0cec49f868b0be21a2449a8a390cce141c49b851b1431159e16b8277114620bc19d893f0aaf1a942b4433b85ae09dc01d894110d6228c193832900fe0c544dd8933067618ec3208a81068217142268567126d0cee499803b1282197449e82d711f60c543548937146a0cec40543d98082042a16bc93d007623ec18a82d705660b1415f88cd11ca09e449980d91326195a16bc557127624f401d88fb128221ac4518327065201fc18a882f07b224fc18187af0d161a2447282b712660b5c49b8b230cae179c3f489390fd617ec4058a7485af0c54451882f0a420b5a1ecc93d127600ec47d894110d6228c193832900fe0c541ec433b8fd61fa419d86568aaf24ec49e803b11f6250443588a3064e0ca403f83150aae24dc353893f07b31974499833b0cae1fa43f5880b0ad61a7434d85c50b8e14ac2fc83d9127115ae32e87fd101619dc34e869b0996)) (q (ReplayFast.packedGroup 6 0x1bc036881700e21f9c3f28af513c2280c4ec8a590a561484640849f103222bc26584f108f622fc1b5865d0cee19ec22f82290f0e2f9c19088968d27125c451808d011601b43498c7d0cad1a4e230806f00da01c43f387e513c2280c52c849d187e222c6408693103222bc26584f108f622fc63fc36714d619da24bcae9113e0244047849709960b2427684f7190622bc45f88b70a42197464287e715ea280c2fc867715db171431e449799022bb424e84a10c8e32143f28af513b2264434e8c7f16f6072c24b8896990b31fc32b4aed95d2227c048808f011a1e4452e86d71406202c3f786530b2222dc52288b30cca1a6434e85f9062a18f42e285e9117e195c33c82b315d9320e26582c909da22bc2908ad29903024404685150a4215b44574c7f811a022c0368c7d85662ad44478c7b8216043405280ea95d30244046808b13960ec41d988a306fe0d9c2308c790f221b5c4f087ef08fe195c05682b3156a2ba263cc46101220234045849b093e145429080d3115e15b4265847b13c21f9c32b8c778566042c55a888e8857073c0f443738bc20dcc2de842b06c931d613b863a892f193c24b4c7384161702638c2a1053a16042c28153080208dc02d4c6f84822e82636c6770cf6173c1778aa498d70c04092815898d30974195807b0c3111c6201815700b511be23784708ff312f425a816502721fe2633c4630cb1319617582f1064a1bfc5524c63912e002c004800d0ec529f63528a7c98c3032c14f4c5f88aa1aa42ba4c5d809a1f1c2e94bf797ee131239cc88f00160034004873897bb10ec26d8c4e96ab0d445aa47bd8f7a2f724c7c7bd131d2fd63de8bf497db1ef45f6481b8f7a206a507c7bd141d21ae3de886a8fbb1ef43ee40758f7a01d2039c7bd00e500d63de803480ef1ef403b40378f7a00da01cc7bd0071155e3de85568a131ef42844a478f7a291a591c7bd16452ce63de8b3894731ef451c4a098f7a28223cac7bd0f2927a63de89e88b131ef42c449a98f7a26a24e0c7bd1381016e3de805a934f1ef44d3498b8f7a262a5d7cbaf0fd9316e333852b0d3131661f983d298af08ac1064a79857e29e232cc6eb0fce196262ac2bf068d314e0a7834a964b0adc13c8b250ca92f8e2058be298a306ac0e64c4f8a42151a626c60b0b1d105624f841509392a8e24e8aa301f1312e06c80f89893299c23f497f92fe2712623c61717f531162958aba988718bc2b84c3f88d230fa620c431075930fe295849c987b113431c4c3b8c9e2a6a61cc6670a561a7261bc4690a2e127261ac4dd157930ce230849e98631304617c42d0b7930b60c68c2b82be058434e4aa3830a2a8a614c4d30cc219ea613c46309a611f2051c0b10145309650e881298471c640dd4c218a660e0c24d4c1f8bf629d260ec69d143a1b9a3c5c0b50f162a72560c463153a14ac5604c1b96ae19e260cc6051629305e19182ab02d61a725bfc2f116fd035619180d50555305632b8c13958a127a608cb5d0ced303e28d86670d3a12dc18a810f05b9303617d861f0ea9302e272867698130aac500ca010525301e15f829a940b0adc502435386a60eea4f2c46313c926de29189b6980b037424e4c038c3e1d5417a4b978cc62e5a4f2c0b513c9300635d87e48d6f19a418f86b6948318045204787828a050455c40fb8a661e1a013c0fb004e03fa5ffc2eb03f92ff6190824b0d352fee10485be97f31aec3fb49ab88c22b0c4d58a9a97ef10942634bf58bc6178402d4bf3829a0b825f8c2dd045a0b8a122c245035607e25f7c64d05212fb60e385e30bc20a74150815300b52fae4ce891497d322bc00580090eb12f9e018899917c9279617584d30526279423e4be5882a2f8e0b6898084930aac12482ac870311ac1c0849e97c302bc13f8292941f123c2488157141d2f7e02083ae97bb002c006803497b70dec2bf4bd98112020c1d0889c97af114c2ba4bd588c612da5e9c0a500452f4613a863e979f06741a44bcd816a2a644d1c9a305252f2e0d2821903f51e1e30083830f0d2f260d481ba978f02d407d4bc589ae13644134bc38fee1b8c25a4bc18dc2200a5dfc6c50da92ef60ce856e977713b424746e78dce14da211c36308460e325dcc5070d152ece056847e975f2c2c3114bab8cd20c745d0c6030d35263e2f9898e804f05740c640259742177c01280270b0d15465d5808d012215442ba4bad86f6033a5d5c08d012215ca5d4c031005a127a4cac27b05d226525d0c9c906221e525cec71103192e6631482e504c20d125cbcb8317122a945c5c4e10b9e19da5c4c4e305de19ea5a1c43d159a10dc2a684e316852e0e1768b7f8ba219e25bbc36715792dce113867895e72b7c2a54a3194622bca5b6c6cf0d092d964be833296c315dc2ee4b5f87022d5250cc4f7091d06be0d78a1892ff25fc5794b5792fe0a4a5aac46b09352d461ae83bc8fb702243ed4b4588c2126a1adc35b070d2d0e0c3899a87ab108c1ea4b219642130259bc5d70afd281626e8657140a2bca599c43d159a04fc2a64b2d887217243114b2182f6131a58dc18b0d1a1c42589c149014e008a411c0310056208c4334a858d4a2412541c5df0b0d2a061768679043a0b2a536c31f063a2602419c281106529a634e831d063e19ec33b854710ee0bb41f4899a94cb0fc422b473b91260024006800b0e75) (ReplayFast.packedGroup 6 0x15044288081062a1a5c3af889b0982131444b80d9057232741c089810e4601fc45984870b8e2cb433c814509d101fe096885100de01b440b807107a201fc0d0820b0d620b6c17282fd17c21cea3afcac91185013e36088a30aa2230c45d8107094a223c2aa86a9116e322445f8c950fca29644ec87e714061974428808100de01b440b80710d321a7424b8603009e20642348c9915862c54035875f064a2e0c5e28c6c809f154446186a9116e322445f865d0fca276455d88b30d3a1f9c50182c9098a130402785c5169e2b2a027cabb11661a642fc806f00da014402785bf15d20834007812e95d304b46404acb862a230c2dc82db11362b2618d88968aa30b2464488bf0122023c04685710a2a22ec461865d0aa222dc65687e70fca280c4ec86990d3a17e418a863f069617145a74551991222fc048808d059215c456488c30cba1b044518551114e22ec28a84a5111e2b3c3f289d90d3a0c543f78a210fce280c2588541011e020440b8ca9069a0d2c15982e50cf2173c2e887a5028604fc07c80d9112d2b2636088a30aa2229c45d84a5111e024404682c90ae21454037806d00e220642348acb159d0b2636088a309da0b22360c6c108c2229a360c8bb195a1f9c4f088c31176229c64488bf15d21b0426584e7159222dc5778896994f1a7463ec16909392bbe32e8cad0fca261c4ec87e7140621440408817165e32744c0899916fe2e0c63e4ac9991222fc5648ca7117612a44618cad0fca276432e84730122023c04686a90ab2145434e831506960d3457782e5056607f2656c08f011601bc03680710cae32ae15981ef112e071c15b873a8d83230c5648ca71176229c64488bf0122023c046808b00de01b40388053157211ec05686c1195a14cc29a852b103232bc45b86a9196232ac32b4cb18cba0244047808d0fce1f9450189d915f619ec2e282e50c7e0d2c2fc831508bd32be4618ac9117612a444f88a715d2322445f865d10a2020440b8c950fce1f9450189d915f619ec1148787154a2c5464e8896995b322445f847b0d822b2465384a9113e229c55c80ad118622ec574865d10a2020440b8cad116e325407d87e70fca280c4ec8a5915f619ec34c869d093a08a43c3860302d2266a656c8c3159222ec2548c89117e11cc048808f011a022c037806d00e2014c3548ca90ab2195c1648cab8566190c1a681050bae0cac55980ea8d83230c5648ca7117612a444f88a7191222fc32e8091011e14542aa8ca90ca632541c988b70c86126c2e286c10f2132a632e808f011a1f9c3f28a0313b219ec54b869c994f230c64388ba994b19743c289e10f1227643f387fd0d32194c30e8afa95d3322445f88c30cba139465286770ffa1e2445388c31592322445f84611942227c2548ae91175329664488bf0b9e172c45b8a451165328e273867a994313941b5847a993f0234045804f021a042c05280d0992712d433b83b50b8a16f2564c8c3111e229c2308c89117e22ec56787e50fce280c4f08c930122023456485150ae2132c57d8c97992e11ea649c8bb111e2ad464488bf1926139c26588a708c2223c2398091011a195c3f287ef13b229645108897158614542b684ad071e036420a8c89117e150442880810d5222dc4618c99193a1c1434686cf0e22063401f80fc993b180c64dc32108bd326606b85350939233620c88cc930f29644ec89869927322445f8c931932223c56788ba9933229c2308c89117e1f9c4f08a0318fe11ea64bc36714d5324e32e88c299031a6455d85f9116616fc1e88c809923102c20c862299131a9c6444c8b87a21302644cc89012202342a885710a2a322c45d88c319222ad444784a9113e324c64a85e9116d32562c8865299271f944ec85e90bbe22dc55d88b2992322ec4618c8b0122023464485710a2a17a42ef88b71166279c55d4c8f8c062602646c03f01fd322e3438c8989e20b22643c107114d32164ec89910d3a19244d84c81841601fa525c2bb179a02d45254c7989ee0b225b2c09101160de41d64b29825a0b823b3ca2914060bcc14c8b290ecd2abe09684c6900f11a44038c388d270c84301869e892f29644ec8c210c02191c34c410795d2227c24b80d30d26195c3f289d914b21f9c50188510102205c08388bf0cba31e4640869d0d320c540b485f9049a2abc2e281fd15f60b940a28b65114611842728c211302266417882ed18fb224c22e889a96cb26e46408071071a163c247889701b21eec447889b01822dc403f4aaf9902024404780710c7a22dc55d88b316ca15fc2c08375071a163c0d8807f091e225c0608aae96cb014c5b2857e98f3041c45f865d15d2227c24b80d30d26195c3f289d90fce280c4f088510122023c0408817099619dc33d85c5045231e434e869902d217e4126863d116e180464185cf1302228c3c3899898f3041c45f865d092e034c34986570fca1f9c50184cb0cee17141648a590a42126445784ed114631e463bc3670afd041e24b80d30d26195c3f289d900de01b403881070bbe17a445988b7157614ac2908c81103213c44574107892e034c34986570fce28a44f0806f00da01c42bf858106ce06e4529873b020e228c63b80ad09160a64172868e98ef2864164848e820f0234045846108fe02b405a81068d2702340458c76892f3214349849711461184574889f0102)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec31c827508a62c8c4f48690954705f40554a9f88362992546c8090acd2a0618d82810561295e0718072949719745734a45839e07aa513c6eb1403202435049e5885201c24f1c9d90dc61a7434c84b5049a104c54949cb91c20a0446f497d8a2e151a461c461117f2fe433b48bb899213040a6812e8f7b013c00487bc916f295c49b84d312a122ce20d83f106f922be02782091671229e13c846101b202d415a89b10e7a1d044f08a210dae11f42658aa2914728044d8489f809e002c00680090ec1225e02081ee911f096c037c04f00dd0e46325839090d70aec5e6484b856a2c1240cc04f0292016a40bc65d144d1f3e1798c648f7f198c54043bf8cd21efa1b9c3bf06e51eee13d89e48857021458d440f8cc62e221eec5eb17b50b263318b8284b30d6420742538cd6212a0dac663156906be0448be2820f00c45f240e58cd21eea047c6691669023610e81ae8117094c0da40818366315a038c04f04b101be005886a80db24fc4bc888b1299013e02788ba80a30c0c345404f80a2227c02788af00da228c4e584a70592229c4478b7716ca22dc4598acf0fca27645c988c280db01c4037806d07ba1cec54f804f115e041c45f8adb00e201bc03683dd0e76023c0458081102e10ac26584cd09b6137c40c86570fce1f944f08a2913b202340dc81ef0b0216141628b6506ce0b5c4478a4b016a089423f86d90c8e1d5c26088c305f614543df408d80e201bc03683dd0e76225c13c8051113e2b6c45b8473011a0a541488ad1015a0b944478a55058a327c4598b75118617ec0728a748857225c038806f00da0f7439d808f0116195c3f387e513c2264421581b903de16141628367135e223a215ca2900e201bc03683dd0e7609e4028889f011e023421582950522223c05682e5058a2dd456b8344820f013c4578051113e01c4037806d07ba1cec047808d0116041c26e85c5195a1f9c3f289e1145226443e7889704f225f444782c503de07b40dc81cb052a02b45c78b7492fb01c4037806d07ba1cec05a8ad1090606e4449c3670b051f3e038806f00da0f7454f873a885728a44f0807100de01b41ee873b18762b42164c051151902461bc849280a70c6c3f140518122224c45d87cf00a2014c46182c90afa2ddc5b288b7116617dc2c885fb061a2914159829c8593230c0488893085622dc164830d0d4a1a22164c8c3085622dc45d804f115e22fc65687e513b20b2455888a68593041c2fc82c890a3146c2678546885722ec02788af0122224c21e8c950fca1fbc50f89d9160210ac42888bf020e173c2e88b0d0a42229a428c30d14aa3202215c04f115e132c62788a6812322ec04888c3175e214445b842b192921464f188be88571f944ec88bf11862ebc3e7838f00de01440298c8110a217e42df897d066631e4347830308560832428c04f115e16443e783670fda29c421e83a10fde2c043f289d91616230c42880810c52229c290849715ea1a7c2a68b3301ea09040b48b1a9903013c45788b31726229a5d7c04f115e17145bb8b65116e22cc21e8591192a17ec5d74bff93c22af2522c04f115e17145bb88b7087a154631189d50cb5024602788af1176041c4288081102e230c32e8cad0fce1fb43f28a1f14062c2c4ec8bb7012222dc21e85cf0ba2164444d8b0d154a149c58a8c6f0aa1024602788af1176230c32e8cad0fce280c5db87e513b2197408385c5009e22bc4288091011e020440b863d0bf2291422f86991166225c19085250a4e17342e5899a8f9f229c02788af0afe2ddc45b843d16ca22cc2e288bb0b22230c2fd87cf1727148455d4b658b8a177c5b24b778b8a17a45b2c107117d2c3602788af1016197444d87b510a2020440b8b310a9a1a644cc8c2b191d226e2928a148d8713743618afa820f230c02788af1176226c45188a709ba02440458afb0d82041c3fe837f09561e245bb83ac95df198c5ff4aed8d8619da559c66305d6306a4fec0b5056a0a4a215c08f011606fc215489b918627f444d8ab311752ad617586789567023c045806f00da01c4655865d03fa2ffc1728893038e27ca4fec04f11862ad4047808d011601bc03680711566229c45d8107095e225c07582c503de04140dc81c7015a1cec15b89fc9567230c0278ab5113e01bc0368071114e14f45768ab3103211a445d804f115e229c290889f0cba19dc3fe880114ba287c5808653161a126a559c07100a626cc5598a451176320c45b4aed809e22bc037806d00e2132c26789b310312ad602788af010201bc036881700e2272c1bc8b651176129c2c2897b06fe229c44781b90e762ad454c87e70fca280c3b389d914b2230c32e852115f62ac451a81fd09421f5c270824d02d23192574c4a7091d2b2e10585be959309e415640238022008a3afcaeb0d351c8e26e8afa8d83148423084dd09362e4c57d45518c0618a2027c8bb0d82228c027889f0946321c46142c98122023c576404f809e229a03fc4d909ae2662027c5510d5222dc4618c89117e22ec64a87e514b226444ec86c1114621440408107094a223c02785330a6a01fc22f86031302225c428881701b20ae41c082ab05060a14358407f8d82228c036806f00e21544461804f0a56206429a85331176041c252888f0aaa1aa445b8c89117e32543f28a5913b21fb458587e71452280c2c8865d0592) (ReplayFast.packedGroup 6 0x173c2708afa9aeb1a94348834f032e28e20bac18102e935ce12a82dc9ae309ec35d4d6f88c223ea5f4c00d17d1070e15f81c303c935b66448d5a9ad709dc15f86a906160d1a6b4c8ed05d6245a693c677036a349a6b3c6a913e9359615b88ea9ac70b140ce834e99cf0f2463947598eee13743ac4aa399ce2a8c0044d6198e62d6455bc3c91911110602689990f0626042208ab69abf0c9c194874e9abb3194337477f962a15343bf84409ab70b7416d81251ab12fae3348bea9ab3080c02d4ca385e6328a6abc4e70f0e19ea1a9c41106a529fe354819d14fd1a8e35186909aab24642b389049aa7068c4064d5189ce13945524d4f91c60adc47c4d4d91ca0adc47d4d43819a350a6a5c2eb04f60b2a6a4c2eb152108be17f822f05b5351e63284c49a8b0b945924a6394c61a6a6a1cc650925339e09689b317e20b742648c6519f6055c1fa851299530b04654474f80121d3a5fdc60f17f5288e6738a2299f713bc67d4d41879e18342de4d37864e34da69fc55f069534f611685c085bf322416f4a4d949a2af269dc5390a76003269cc90109ba23ea69bc26f069534d649e8461129534ce06c8ac89a631ed42a44d2f964209a468c800c96df2aec2fd8b6e840308040db4b6196c21c122acc6a90ab134ae695893a9a5b082c1714c6185fa3182664cb1719920b5c053c07b014d34ae4b884dd12bd34a62e386249a470efc69189169a4f247448a84dd121d349666989769107220c4a04d2395762462618c0c9195d09a61e78c3083ff07fc1348238985f0f3c6174d21922a14844884d1f879e14e42604d1d8596059408b42238c52088c3114a0d926e25144758a0d11a507ee16782cd048e07ea685c6631a152d1e0a58b4698a7054c6294d1b903e22b2624cc4902862b724d1c281120d02964d18654806b029401a4d198b7a095c2e04d17856e0aec4634d15920a23bc15b82929a27253449f88f3141a236a688c9d90ad504a609480729a1f070c14e4d0d923e25e447a87b71a170bac1674c9f993e16fa58bc4c11a0e131a4e5cb171395342618d88fa9a0f05ec0534d05923a0c6c4844d0384061702680c94d11e6242442588da99ff240c2e3890499fb118456e4cfb89e6016a67cc93f08c22532675c07b19d533de48880d9119133d61858bb88c7f097431f4ceb80fa0caa660c91b12d225d44b78ceb11e1285e13d8cc09157247c4bc88f519e606d21f9c8ab11e90cce1f983610665207650b881c99e725b42e38972939b27344144cf192160adc47a4cef86be0e32676c3f908ad00560048014825f04bc3348665122d04be48f866d12d9029e053812e8f931f2448e866d12d533ae2e381b499bb335c66e4ce98f6e19a448e4ce784ba09542df4cdd99ba25e2097c149025d294613d8a50989331243294ce588c225144a588fd140a239a671c93b08c22522670c9e90d1d337e4888461121d337632e866512d531861608c6099b725e44a6852112c533664b989490a42257a66accd5129d335e32e865f12d933564b28c351281334e4a5852112c13346539869c999f0c0c3474ccd84f20aa2665c3f90665301e1f387a482ef100c2de40a982ee02a4075431980ae01641894317862e0c644c04bb9838e301a3cac6a717721e5265dc00b19752f5e3548bd699932fdc16b84c69953016c1858ca894ff115453f4cc788d2145c24d4cc589462cd2661c1bf137d044e088811299830bac0da8bc1059932fe2668a9a997b1fbc580854c8c7f094431f4cbb801200343a44cb9885a060412e800a996f185c30a87bc996b1c643424cb3801200e23bdc00d0012002c3bd4cb180b60dec2464caf894a2f342474b1b8a762c6a656c26d0c7932ae162819d021128ce519854a9833181c60c4c1388c2304c3294ca9818e0a7a5e2c4d309750c2e185830900b519be26284c1024a0f2402d407f8cde1f9c3f28a0313b22eac03f8bc50c0214bc34c4bc5863e0b243378bc5162a31b203fc7e513b22eac3f38a03059219bc34e8a1d0a622c544c0807f18d9327e103800a991f0c444c741c183821602644c30105fe016a183c307060a016a643c379037e1612549c69b143a2a4a4e9c6e5011d1e8e25887a313a511c64b084cd12ad013e0278470931f013c4c74bf5809e2fd2012c04f00492fb60278bec9037013c40d4a0f809e283a3eec04f0fb9002e027800a8013013c004400d809e00322abc04f0aad14260278508948f013c5234b23809e2c8a59cc04f167128e60278a389413013c5044795809e1e524f4c04f13d1162602785889353013c4d442a3809e0a8a2dbc04f0b6d270602789c08087013c021433b809e0cea02dc04f00b5269e02789a69317013c4c54c838452300a600c4611802195a640c6110716163a63cc959187225e2638c04f00de0024006800b0072163a632c04f09f213d402d474f809e00343a74c57809e14242fb4c43809e071c6384c3b93ce30e25fcc04f131616fa5f2c62d18852f8e59e8622979b013c27f850300b52ebe27a84c6971f2e244bc866112b52e2632e866712b12e0e2e085bd04ae08325bbc04f00160024006873496cb09541064b35809e0de44dd857f0b0a1ebc201823500b50f3600983cd041d2c6e02783c900b613cc08f84c4961b15bc31a856c960b134c57d4ae7840616fa56dc2b911bd2b5e13a834e959f06042b84ab5809e)) (q (ReplayFast.packedGroup 6 0x163419d81ed065209c4102c04113da11441628cf505860cac0c8817d030205e408280ad00e602f402d88bb06ee0eb41bf83770afe37445fa840309861fa410287e71012348c4bb847199e2195a102c7e913c2280c23888ab040a348c713880b126624d452e8cc68363114402082c519ea0cdc0f6889700de042c25486ab038a22ec07181b113db0e241b883ac9177016c4c78b3a88e324f42388e2b08f9114602082c519ea09dc4f6889700de07140208277058a27b444b84510322016c07181b107120dc41d68ddd11760d3c0be81530209377631a857e81c70b1405e80e288a3015c2288377148e37741d64e2f88061432716c197074d070e0e1805a958b2b144374e279c56389c23e4e2b88c611844a14cf583a209ac0f64a7794ee33d2714ca7706151c7626685170e39389e45b84cd12b1389603e807904d607b4038834481d7004407540e381c606445ba4c41857609fc05782948e3b1f9c3f287ef13c229645808abd198e151c1b38c408a3f073438e87210d6201ac235851f070a126a711c8f7036a237a233c91b08ce23c2710c2c311e5387e15f8c429773220c291894e818f031c5dc4e1d82be05741554e1b8572195a70cc1cb0b1d354619180dd1551005600680149a8713cc67d8c0b838a27023a2c00d0012002c3a24ab58b9e302a45dc1911a851f266c8805a8a270d9c24142058f9208144b1400f879e36142e188bb001e0832164c2c91aa22ad20bbc1770a25385e32b8dab0fcd385647e82b711cd081648a890112ba23ac4af82eb056e0812709c905056e23ba704c2b71c11384638d81ba9c0f1a1455285dd1c0e036c1244e0f8d5a1774552870703e60b9c706c117059d382e1408c009c1309e46004c33806200b4619886c9c0f2c5435680db0829381637587e70ca5380e16b8dd0980b27040e2805a8a47148c6024ba9879216f2077c4dd08c21f9c3f287ef143e278452c8b0116622ae45a2886f1752151c2a4840901dd38061bf8dec81df0574077842a9bff24dc43789449bfb09d431d4d33929a236c4798909057634ca45dc07b079e22ea6fbcd1715b623126bdc1c503cd0f6616283d88b5f35ec6fb45ad8b5a16ba0c3c1870fb50f961f583e50a8d37ee1c483649bf323b44778b9f11e537de2628b1309252e5e58a8b96977b12945de4aa188622a826facb811559032e065829a85870b0c62145ad8c8a16b26f9c1910f7137c664482da9bdf13dc2494ded83a2163a6f5c4cb091d37a658b848e9bcf244466f88f7158623226f2c6170b852bae32e8aeb0d31378e47e8d6f093536d66da82e29bc3253c47a890b1096237249cc939127536964a08da5129d377e49585fb125137762c6863c954735cc5514ddb84ba18626a9c6650b52354c53a49398bf624e2443c88712c919be6b6805909de19ba6ecc4611585375e22685390c8209d419a8cfb0ae12e1e5c38a469bab197434e8a6117091d7e32e875e97f7175c5fd4dd384062fd42e04dd1846a15fc1fb805a9adf35bc47e4a638cba298a4fec27913f908d62c282350afd373e05a829684b7096c2e14dcd907a21e4458899a9b97100c2fb4dc991e6242413c88f31212236c6e3c2b515a135ce6b982e09b8b02d407f4dc389fa26a44c7842e9b8308cc5114ac7958e1a6a5abcb570cf526b632e84dd0a421a744d68ab89b7f0f3c2634dbd8bf231d26ddc2850bb9296e2308a5a955f015c02a85f68e932abc3a44db984fa001a6dbcb55070d36d65f8820e9b67036c5644db184f21af20c4c4df031215226d7c69d0d320c542fc87dc9b5b198c33489789b5713744f08a0318fe30d26d4c80b14ba222a6d3c6a904de175c307863a9b4b2a7446e4da391ba2b0c4854da187fa0df26cfc271038a225a6cec2330b05366e1bb805a8817106420586269b3312a422a80e6947b114451e4d89816e137c23e4c6d9b1e25d2369c6070da52ad61648c6c900f199c40348a384f2228a543c4631569028e13f80a28f2b1a9c3ca8a69950e27a240fc81f14d1110640f844093c7199c4f14c6d8cc631b2551c12d1545125e2998496999314ec6c44cc3891633225e2c013198527fe33389fe956b19845e2497d899a25f2559c6a91569119e13d8ab28147119c05147a7894a1e9a0e1c2710385342e13d8d0a94a3198c5284cbf88c632fa62bc40318ad0f7e27b848c86a70f7c1a943cd80fa0f32012c6a7004931661b08c58809f08dc0274897858a225a6cbc0b709be2ae26cac5df0b0135062eb8d4083f7025c0fd4d8f8bbe15fc6c7858098830dfc620482f99c6252446b8cd9105d364e32181db08ad36461ff857e914702d415a88a29b1f0ccc68c80810b810eae1bf843107552efe5df847a93a7043c4e94d819b02236a00ac00b00292f8e5f186768dab1b5c36a41b1836200da684cd09121d363611882330695362e0e282389813036c0588c08918713744614d8783e2361a6c4cbf50b6a13cc08f84c290b3071442c4d87821e0b426c2c3cf0f3d042e0b9817d021505de1e481769b0709c41a24a178cc6285a6c0c93f129a2a744794b778e760bac5bb4d4b8cc6352a1e0c3c1098135c63368d709a870b141a64d2f87a234ba594c0551a85265e1018b29132e1d226bfcb17092535f647082bb11912ca61018b289af7129c24647a781922eea275c04d0f4e13aa554c2b7155135e610581b69aef) (ReplayFast.packedGroup 6 0x8be201804f045d28be64a8a2f149d2b5e56b8b22999717e43af4ad7861e2b5a661c19d095215d2351c5010d451b6e16886db0975061e2a481870a8d32c61868c9b8d4e1a4263cc68b1c5e1a22638c8e70a4223d2631cda917251d36061807287470e8c66546c98d922aea36dc6db0e99183e214817f00111836306860f0011313658d8b20984b1ff450f865497db16fc21385c097d306040044bc38192055c2474bbb862a22aa5cbc51b149508be16e822f029a016a5bbc0c500e52d9e18182da96b709e46e34b378a4e2e5a4d9cc8b136601ca51bcb05146e309a573c20b05c12b3e2678bc316d52b165e68cb082e305c42b64a8786f6016a532c2bf17d9284e30a8617001109565b2825513530ca4004450d80b614341388d62903301dc200897a8fb31a9c0ca8acf06911dc62fd896e80eb09dc0f3407380e601d203bc2bf0fb20c2c3b8407580ee01d4004474592ee23644ab89071236252c295846916ce03922edcb8f0fce1f9450189d90cee31e44a642af8bae20644d481cb04ee182c31e85db121625dc2de894f0836299422888dd0572036432b87e51322296415782ad0e8a0c54140895b1ada247a4d4c2770c1618f42ed8c4d083a115c1d18b368bb7182c2ed863d113f0fc42de48198d52182c2eb8c748f7b3224194834a8ef7067425483d88eef24f426989568ec7184c3088008895b15c42b7845509591d8635389e906911d664ba8aeb12ed1d3e4f380e48e8b253c61b89648e7727644c880e5092a20ca39cc463117d1cd661c89c7187d1cce267864b0c8a280c3748afb0b3e12d2236cc651afd0cf6016802f1592217a107c699049a1a720f2c2c5142502be4858c5b11f901be2ef86870afe0ffc40d4039891a123c2008818805317341788b848043139400bc5cb15f50036234852b0ff2126c1ac83bc80131d3c65d8009001a002c3b187e513b2318c00b80210e69005e22e874f0e8a00e45f48cbb0e9e195c6318017015e1dec06c852115e900860578566802f1cec3a7865718c609e4004800b001a1f9c51480210f7a01bc39c8017058a0b941488293037202b40f2833d0209005e005800d0012005c3b08739058a11b4399874f1976195c3f289d9004201bc01480af0ace1cd416d877713522954107403389962952014c31500722fa43a78cbb0cae1f944ec80af0d3e14843bd40178e9e32ec32b87e513b2197400b8315015e1a6a00bccbb0cba00e45f4874f0cae1f944c889d90fce1b94514873b001a002c00480330052318c13c8c17002e1cd45bb87590ace0c6c2b58293012e309200bc739058a00340058009004201bc16d8017041e1dde138822b03c91d66006800b00121cd45bb808e802f002c006800918c61cec2368733197600e416d8d5b07b60f241018be90e9e00340058009002e14f46ae401784f2195c3f289d91322197460b87e714062edc3f78b010066005c01487770eb21b0c33d85c505e216f440b85f9193520de4c5868e88db00e45f4846d19751ace43b866f88561522236c74f0cae1f944ec86670a361aca057c5f918e100e63bd8cbb0e9e002c0068009007201bc2368733106e1f944ec8795113e2a1c28a8c630b1e17e470f845f0ace1cec18a87350cde02ba543c65d13b21aca41bc7630e9d1ace005800d001200e4359446d8a56199c3a7800b001a002401c806f0ec61f944ec846c8fe330fc29588368ec7195c3a2c2b3001a002c004802100de07ac0e3873b056e1d8a359c06f08db1a642fc858e880b178c57340af8ef61d1433287e513b202bc2998698815f1dec3f289911aa227643a2866504f21f9c23582b70012002c0068033002e00a405782ad0552036c19089810d6215e437584950d3102be3bd87e5132235444ec87450cca09e43f3846b0fe20adc004800b001a00cc00b802908da192c2bc840513021ac406d8aa910660c5439a8db5021e1acc05180ad015e1ddc39c86990a5614843998be9094a2eea202c9d9080911b6332846b0dd611a423689810642092424a86a088d711ac2bb86ea88db1c7c2a286eb154e11b40d586b094332b1432b4a07894a26e23b5c4ff16b51d264a084dd12f10f7e4ad8a1919860f7a2e9ca070ca90cee027815707fe0d8469e805a865f013c2c041419a5e1d2204cca0313c219842318c290cee11ec114814107da2a9430f804d0de61dac3e380990ba602e4145832f06761baa2e9c00306d902664f0846308f60fb433086e906d2174c19780b90132025c375859f150d0cbe4f0847b07da264c19786ac9abf14844854d0f8a36199c34c4cc783ea0b2a3eac7d512f132ce69c89089697202c39f88329677251423089369623148451a89c7168922de45b8e2b126527263d68942916f38ac5a548ab860e0b7244bc6650cce254a3b8cd0f00b5163606c8c36874b22dc4ac8963099a24fa182c6890d0e0c14591433b8aee174a197c27d0ba6096e2bc86ea840b0e941c6408b8116096a0d8c17f0a79042e35f877108c221bc24d8b1100060e1a071cd9f1b35005602082c519ea038c25384a90029038e1d8810b071232ca01bc941110611fa00acd9f00820b1467a801518e20ca410240159b3e01044f681b108a20b1467a8ddb06760eb41b3837700b600dc0f6832f040a2724194803b1abe227c5f4877b002a32ec26e8c350a42329201bc06f01c600da19dc2c50082))) (q (q (ReplayFast.packedGroup 6 0x3c5fa81330b8a030c0648b9715d2031412781b719e238546a78095192a1f9c3f28a0313b215ac711424f92ee334c38941b78cae2bbc3f288f511ce344446f40c59052226448c891b123e238447b890d12220adc2c88c950a422e540fe87ed15a6180c1788b0b09c237d2061c5e3028e3194005813b018606fc0e78585036e0de42dc84af1bd1030e2f1813b028e030c632800b17ea01cc0628493091e0de4257420789ba2a6a0a3c1470bbe23c44ba89770b8a177c09d800f0016349c3fb89d9123634940728906828f177c2eb800b0276003c5fa81330b8a051c47788f511e623ac470885b11ca1c8c26e86c30ffa1fdc4008a1f13b22c043298bab0d6e226c56d88df0ace10ac310854e828f002c2ef813b028e074e48e897912120adc66d874e828f002c09d85c5028e247c48789150d860adc47b41478b8a051c68b8aee828f177c00581470b8a04ec0078d2710022c043fb89d917ea2bbc15b890b056e240469c8bab10ee1adc15b80ed0266217c2158d5f1461051e00585d712be24ec5028904824733ec62640ab905a284453386528117048c039400f9b5a1edc48e400b8116003c1e785b90156002c0e988048157003c2f18b1a801f022c2f18cfb027602ac0a382070a72003a103cb210015051e04586151992002a055c2071bc9022e2f1813b17ea022c3d380c300e6048c06289ef0f8a02aa061c3d106ea11b2045c5e319f604ec5fa80c300e6322c1e88d3b0a2a131c0458617021e052c0a3858f06be25ec1bf813b0bc60f446f28b650bbe171438989cb049e07c457e86570fce1f943728a591a1a378c3a787b91bcd1c4e3ab89748187178c67d8d1f17ea048c26385b50bbe04ec2f085c5024633ec262853b0012145438980c3015632a40744713802237b41bf838d0e2623cc4ba894d121224fc15b86928e2720fc38987570d262d141598cf10f22297467a8a031016010471180e51af91d5e478897712361d5c4834713921e23944a08d090e2520fe473894f11fa24443abc31b0e270bac6ea469388c220fc32b413b8eae04ec29d853917ea049400485e1191235ca09dc7570a2a17842e2813b0d261c4c4b08977127a1c8c32e87f713b225dc34e83151ad91c4e349813b0bbe175c22e87570a2a2fd42e2803b0e2624ac6ea899d0ffa287c238492b8a2a17144958cf10cba1a744048a0315f61c8c6b28cb29257049409982e50b8a24ac0c089b31b7e35cc00449b38a2a132c4d9471397ea049418a892b0e2526ce32b87e70fca1fbc4f08a0314b22c0457d897311ea2594485894f17722b4c4d584088e27175c22e87570a2a177c09d8693007617144ce87fd0fee200450f89d916021c4c47788f511d6197426e865313661a624cec679170a19fc3a4899c8e27175c5fa845d0eae177c09d8693007604cc2e2851508e22e143fe87f7100229744ec8b011532197434c820f0e2621f44af8d2b0a9221dc615842a8e27346c64a86010e26137432989b38c42151a389ca9910ea164c4a28dff056e1c4a495c2e505b91dfe6968cb913791a4e3ab8bf5024a178c349413b88ba177c2eb875717ea04942f1897112c625d409d893f0d2731942638bf70b720b8c0c0853c827722144bc88f310921454099877f12120adc32b87e70fca1fbc51489d913222c04349892b0996136c45e8849058e04cc09d8225181904ee4798909056e09e46e48295015a04ea495c2790a92151c70e84350fb608945ad842a8eff1454484888512f204cc13c82b710d6195c46d87e70fca1fbc51489d913222c041498693015a04ec26585490a8e387421a842a8eaf2fd409285e10eae3224573475797ea04944f885e30bbe26cc3ab8073009e0554551475793660f3c264814d025a016c1b980728ea311844c346d188c22b6432b4385833a12a42b6436d8c9e11f204ac095094e24ec3a887e514b21d5c4828ce30a461b4406987ef160226444ec87e713c20e3c2a080ed12e633645a282c311de09e46c4840909b60b14020876d0efe2c7c1c281850316041438680ad169a0db423f477f916a21f4215877e8edb0c84125869e88132d1455e85490a8e2d540c584090eda1c2a3abc88b12e51d464b786570da22412389c16902151b464b782b7058623ba077c7e501de276410740958a8212ac4828973012a15ac4058a1f1c5d025636889710a8233644b9847312de2464630830311de0adc13c8e2f0fce1f943f78a2913b2264452c8b011aa20254333866512aa259c27b8837019204ee0cb8c6a812b25bc47780ed116a21f410780951a2a0a54112813b05f61d443ab8b150e2624aa09dc13d028a152204ac20f012a28b40a1813b0a9128b605d86ef0de22c54387892b831628b2368c54119b225cc495896f01da22d443e88410cba38bc3f387e50fde287c51489d916022cc4597820f01ca10dc40b891918c223bc15b827905e21b440fe4e2f92de195c15b88ef1c5720645294b97819213e424749b7899e2e5a3e7c52109ba30d43c289e10f1227643d987fd0d3a083c21b867b136e1f3a337c5210f0a27843c489d9130e1ecc5988b2f041e19ba521ca430521389e3b1858e9abf24046af88fc9bbb23b433288f49b6b1f0c6da896a991f1a2c64786869b8f180c1114db58cd625626d4c50513d1342668489409b370c6c4d84d7f815601ca69ec37f1c31100e0ce86a9069d) (ReplayFast.packedGroup 6 0x2e7c1ab86e504f6187c36c87d50e121c6c39486eb0376270405081a51a3919fe501866319460bac33d81b50dca09ec23b80b10dd6045c0b2867e863b280c33182eb0cf606d41f78b7f173e0d5c3728a2904f60a1c58782970576006c0a1861f0db21c24379872903f611dc05886eb0cfe33c4046c31d063e0234706467f9a96294433f808c88df280c33182eb0cf606d41f78b7f173e0d5c3728a2904f612c461484d90eee20b4434861f0db21a14379872908de2c3c14b82bb03f511be501866305d619ec26c81b507de0d5c372827b08dd270633182eb04f60b346858247179526164408845130911be23787d50dd511be259846f034a342a3eac227196a2f223dbc2b51696039233fc065022d0d5e1ab88b886730ce45584589815a297c14b4357940606d42e283571452297c4e245198cc609ec3758a03036a017c02e80450dca14643838727022e023468545198cc609ec375804714520bac38c8bc9161e0d5e15b889486ab0d541ab436d80b20154288429d984a19da145cd8d0b0506ce0d98dc312ee0a2c26589790cae1f9c501829d14a506ce1b688f50b1206cc46e828b099614644a080b512f225dc32b89fb0fce191c4f08a0318fe120a28cc36d086b319427c8c0a86db23d40d988dd06da370c005436d8516132c2768977128202d444189fa865f311c004429d8b8a030c66e867683670a7427b8c6509f213b40d9429d92ee25041458dc312f20a746cf8cfb12ca002c32b82af0fce33746d5894e853b24c46e1897912ee2504145894f11060a741578cdd1a86385c4b2429d92ee132c4b9800b15ca33ec1b3823485170a2c12ac8f504aa25da145c1c705660cbc14e4255850e33c20d9c1c51382002a0b0c28b06d9031621a85190a8d002e00585c5018a28fc005897702c21f9c4bc85c513c215fc1b38cd482c3195c1598c4319e104f61938d19079235b207bc9e11406328c3238d88818b25dc4b2893112e632543f68a71087a1644005897914d60d9c1d087ef16021f9c4f085d10b9e1714460884d018a19d4569854f0a2a058409e861f0e22062c07b848312820dd41bd87e916ca1602062c00b0b8a1604005897312ee24c42c885c50372294c47a8b251215002e4b28255001625e44bb80c50fce280c5ca40c58cae25ec678400b818a095426587d5091a06cc49884a7147e002c33f83f7092638ac58984c68487194c115c9d50c5506ce12a87d512f2259427084e30d5625dc4b988c1109a164432987e70fda280c5858aad1636090c2fc81b30456002c5d441b392e625dc265867f001634bc0d9467f8afe08d42fb42558d5625dc4b989650cfe1f54062837506f60de449885910ca61fb45858b1b0bf216444bc86530fda2c2c55682430fce280c27084e3118221340d9822b99ba19e41108b80836716444bc86530fda2c2c55682610fde2c043f38a030996002c2c085bf04d206cc115825500b6314c04584c50a2a293c0c28c6b02b2003c5a7467f86ce25e44bb897312ca2e5c3fe8b6b0cee256c3238cd7018619fc4a0847b13c21f9c32b8a5319e119fe4bc897312ee2e5c3fe867719ae25945b5895b018619fc17287b70fa60dec1bc8d5b1262288c194859115a62c6c00485150bf236146ae4b9786ce287c5cb8379192a24c25cbc78919a92e565b5867712b6335c061857e96e708cc0a9805a96cb06fc0e2805b0116351a5b0ca6116092ca6227837707650eae55e83670a8e0eac5a24b21901e2c044058a5d0f122af45088bdd16aa264c6dc8764934f269c5734b1f8b7e170421383d2963725cc5558964962f2d145ff879095fb25542fd8952941f24044b288870acd26d638b8d73098a131c21280088e2f04ac4da42a185e22dcc5f7429f8e2e0b620e4c2a10392283c14f41fb817600040fd4ae98cce1804297850e93f327e414c4add91a202d449a4adb8ffa202c4cf86d2917f133c2348acf0b4a22fa248cb130921035e234852d01ae127204cc4d301312b66354827708aa190a551c4d91769196623486588c670654354863308a61ef254dc76300e2163a137c6a90ec630f43b1800904de18ea12dc28304b5299e2548c5e94cb14d46534a3184ea016a516c7fd0fee287c4ec86570d3a255c28d8960942b26cc2de4a05856e09e460b49ef84f20adc1798bb10ba526ce13b8c750c7a1aa454f499d833a1aa40f2492b8a66285241fc1b916b5207e36b886e900b1fac67484f7025e20146f78b170792030c27b8ce0900b13dc09780c30f8b1a3c1bd89e88f7329644ec85230c8e267a3d3ca3b0bd227a42c08691038a2c8a3abc6250c4e164421f47138cae1f9c50184e50da20fb457d46c38a4e30ac2a4409993c2026461345fd84fe02c414a45b1836a2f046a544d18b5a16c42ff85fd16c10c5e14085dd0d621c1418b8cc688db1294151c48f13720302127c66d1c1d074e32e881e825b09e460441218502366a039c12100e5046e08d8072824f049c03940bd817a01ca060c0c100e502fe05f807281a304b40394093812601ca008c01101a104c60088130836f118c268836b15b9051e6e4893e819b134c56040c394ca030a062c74912c9002e005896501862fd42ef84cb0e922ca4066857d0546123a061c5df001604ec061897503a623ca061c13b001617140618901122a23ac4b082b715dd030e2ef81470bc604ec63285d70016)) (q (ReplayFast.packedGroup 6 0x148444443c1871e32544e8882286130a3c33d42bd808a19842678b6b0cf612d425b822907c604dc62e422f850636ea115c08b1afd022663888ea810f082c1018127023a0f1c02d40858322295c1ec40838b0a0d7c4df4019808a00645b6803e8093011400c802b1335011645c822f116a011444e859108de021c32a87ed14e231dc5ec4045810e294c448846f0106021451f88a1008a223454c80b51449011644a808714a6224413c8045039611bc45280490bda22b43f28991055a034c3bd4087845e22d402281cb112a11bc184889104f2021c2c8889d0cae1f943f7899114420ab406988a500920af436c88ac810f171411788b508de021c044822b0ca90c262e28309045e22d4237808701060214044865704861fbc2c88a21113a03fc0568a76845f23041e0822f11421aa413b8a3b096622f402281cb112a11bc32e84ff0b8a291c0cd865703fa1f9417289911ace0d2c448831519991a8e3f387e5140627645c28a9708bd16262fc8be50a2a14664f3869889ff1aa413b8045039622542378c7503b6190c2fc888f0c662264140831b158d12ce2f489e90d4508be2378657078201140e5889508de020c04287e50fde264451082770d5228ec46080531132117464488911ac63714446419f84ee1e9a030c2771475017e27f8bd680bb0c544ce404989661622022c045113201243f285ec8093230444a88a50e0e202c2b588ad063630e423789910e7620cc06d85ed0fce387c3ca88910a3222f2023cc8108a10116030805f00ba01240228047045e0c541938329001223040cf889d0716163c38385f90c2a202c53a8dcc833f0c5446083270652002445287070fa6202c61c88a9033e22d438d83c1878222b20cfc087011216443158c1f0b8a067c458471b8ec61aa46eb471781a62aa2383ca1f0bd90f061e085888db31dec446422f845e288436c422f845e1b663f785ec8cff0b74331c07300b517b62378656845f08bc46042bd912a11bc0418085057908be5808085011208bc456854d078312cc452422f912a11bc2f688bd0cba195c3f38a03145208bc17282fd0cf222442e2827914be0a42117c5ed117a0b7416d86d90d5222d41e0822f029a198a1e0c5ed117a117416e867f058a06741a28d8304d61bd4450832d0e0e22a4635871700b6002429c83c08e0f11bc32b87e714061b142698463192e2c1237ac4a5195e1bce0648ac48db319fc345c2c5179d19fe44a846f0106021444680fd01b22292331c4cb08de195c3f38a0315fe22c410187c88bdb1a9c1818305045e1a2a2c4c46f010a022465e86568967148446044718cca1a72063c4b30616031c23844b380ae11c65238a5288df225415b82b911220c26161888c857b036407e429b8bae07fe30585be838f1a6c34c816d027a071c4c088a918b622920e3c87118b621b209ec5330a5e250a094cc6f04c9048e09e891f024623d408b82bc8247071c0d980c3024609a415f8d2f0ce20abc0058129197634641e4830b053607fc3a6805a8247030c0d98671055e06f400581231a3e11ba091c4710612048a238c1bd13e511be64f87cb197504a6094853b098905061608402827b030c0a08d6118e604f419483cf19750506338814108de002a0a0c4b308e233ec068814109d32adc4da44b385fe265a238c3d11a5e340c67d446f836635045fd814119760f241948d6c86af030c51f434184e2016a167c0b513f505066398140857b25dc3f3828708e107ee52385ed186104e62528d34822f280c0da85c514be026a079c19d080611340ed86410682013c5f2409b945209ec175829700362c3c04683570dca280c33181b50cf60fbc0a1809b01e6187c62e87090de607ec15d86eb0b420b2c1678165012e04e408b41fb86ae0234501866305d619ec0da83ef145209ec14b801b028603cc62e809b0dca25dc48386eb063616846a540f3945209ec17582971406198c33d8143036a2c3c372821d0f7e0b3c0b2809703f6134c6e781170e0e1c94079897706360af2079ca2904f60bac50186630cf61b943df81fb09ba0c540798b0f063b0adc18e41fb945209ec17582970cc61b9450181b5043a0b3c04b87bf02ca0c5433d814301e62c3c16381fb056e0aec05d86ef0e06045c3d1831d9202267468b41fb940609ec37287bf12ee0c6c483409b945209ec17582971406198c33d8143099606d41f785c5015a2c3c1ab86e508ee026c0fd821d0f7e0b3c0b284b3022e1c1c38186f10f4202ec27480ed0576150449e89df147e12ba0fdc09b08ee050c1f7801b0c3e1bcc05d82bb056a241a09ccc29017503ce04682eb14522c3c4b782b7120902361ab86e51452280c33182eb04f606d433d8b9f16fe17141f7808d08e604e426c831d161e0a5c00d89990c3e1b64379872903f60aec079888112ee28fc496894b08d203ec5368734863b280c0da85c514bd0b365e486ea827304e450181b50b8a198c175867b0996023423983ef16fe2e7c1ab86e5145209ec4228a3f0b0216240dc89df052e050c30f86d90f4a1bcc394854103f603b4257408d94060d5c18e8845127a0b2437a87030cc6328c4bb846f05d619ec0da86e5145209ec38d829708ee02c433f86eb011a0b3218ec46f0273280c3318b7f05d62e7c33d86e5063a1c6c09c8d0b1382069461187268e37007450181b50cc60bac33d83ef16fe) (q (ReplayFast.packedGroup 6 0x24d427384e5140620d437587cf0cf1069e27384e51452265c14a402792ae24d405a89e108fe0aec514847d0ce6139c2728207140620d45bf8a9907361fbc3868a21034e26641b48019004d069e4ab8935016a278423e84e7106a139450182bb145219cc5bf839d0e32069c00281ba834f02d44f0847d09ce139450182bb145219cc5bf839d0e320cf4144829317c2069c2454289816a0aec51489e108fa19cc14482cc93330aec05a8ad118820a6413e848b05e20cf24cbc1a905260bc4611839c8ce71924339829288eb28a449a80b512ae0aec32782950372191c50189e1132e0d9c23a8c10932f24d405a88b708fd26161f181c3940a23fa0b9c44d08a61aa46b5830b13ea05cc0cd80710385260608b82b713ed02363f3808d00fe23a206ac8d112260ae4090831b050203543d248c184f20922220c06b0e5d07563328a9905761f9c3f781fd03aa280c3b38b0105e2181c30285fb002e11021a1c2c506851b0e3f78b010fca276436148bd84ee358a31bc3450c6e0d2245cc6a904ee2e1c63a401789c2005a45ac9c7174d22c65b08c38915b061408448a9968a0e444be48a5901e2c0456689230f7e238a450c8e3016a232a3c9c7930afd04d604b8135022922764ec86e3181d226671489d6912b0ccc2bf48918a362c1c072483b8f0a1cc441d43ab90160eac4074127824e0b72447c20f08dd1e0e38d833c887f10fc0268782911b10ac2a648898bd63642442cb3d0cf52206380846e90fb02c405b87d481970b0406548799bee27e240ac8150fd6247a118c0c9058a38b20f6c1eb046207b243ac4e3045d21c6300846e87571e2452e83aa90db0c845d04869827a0f8a03cc07d00f214f2433c5df1b2a15fc0e2837b0a1227a452a48638bf21a6242fc9e91935216e28a84c30fd1215e3e4854c909f06044f247798ef20cf23e2c7c50afd209e2178508904703240ac48198afa124a0a2c1450d59205e4b488ed056e240a3b8c77112d1204e68b8b269023034426347fb8eca1a723fcc5cd0b960cf21d5cb010755063e3da818e8fb7177420c45e78bce1c223eac48b067908be1f1833c805700ac1174045808a26123e7c0450fa91f2602287fa8f7f00ac59047a7808a301a04cc02b008a02623d2c02b008a30723d1c02b008a2b6a18bc02b008a0c5a268c045005613423aec02b008a1d72337c02b0cdd1e8602287ce830f00ac0c347778056011459b400d808a00ac006410b80560114085451f8056011428f424f808a00ac127474d8056011470342c9808a0b22003c02b000d1cee0228b8089d701142754727808a300a220c02b08811b9e022802b0dcd1c96022802b1525044e015804502251c6e0158045183101fe022802b00fd1c1e0228c828e0b00ac02289e28db300ac02287f8835f00ac0d74107808a041a369c04517cd1afe01580451685119601584648d67011442746b1808a00ac41346ad808a1e92346c02b008a205a215c02b08551a1601587da83a700ac0e9461f8056011440945f1805617c22f3c02b0bcd17b601586b08bbb00ac2ee448b80561ab2237c02b008a260220cc02b008a1c121f1c04500562c521e3c02b008a1afa1e0c02b008a1a32035c02b008a01aa1cfc0450c3d0136022804c873b0114342439b808a266219ec0451549086e022802b0da50726216853e813f268c48d409d89962b4a047c04500561b94140856701ca0c6c4198bfd182e1064409806b013e027439486eb011e0b4410d89a4831f00ac1078b310d6503be0228a1101dd058e16582d1026e058a077c7871905026e23184cd13f5018e32e80ee805f30fc1538c38805b0674533402b910200ac017885f057200b2017c02b1102018c42d402d8586215a015c86d005621d419e818f0fc900ae015802f094600ac59a802e805700bc015802d1032216a016c02d0392026a19ec6571101026e4408657005b00b443e86d9110100c60cb8344805b219c016885b110216440188063856e217a018c88103921952016c02b103200ba015c867110200bc015802d0062026c1e0859110ea21b432987e70fda1f943f78a03145229c452c8a21073a0e7c24f83670872191c327846910e20cf4252885700c625ec42d4063808a17b444288810056018c016881116fe0aec05983e301f90cf61e08875005e13b424641c98fca264419e409b90fa219c01580310afe0d9c237887501361d8c063843107361dcc436818f94b20f1a063c2770c79026e0e4802f0afe0dd42c083dd013600bc0df81c500b6063c08d409b805e16040dc83dd0bda2214440830b1912216c431809b0fce195c54c80c688df0724017857f06ea16040dc83dd0bda2214440826f032a071402d81bf16ee046c657830b1912215c42d88631532026c3f3411b96ee046c0ac41c9805e15fc2458485039216040e28c6508de21c20e4c02f11020acc0e4885b0db30aec063c0c710ad11be237886c8bdb00bc3ca85ed147e1b6443e86a507ba27a46c9869104ea142236cc79510ea00bc2f68a3f0782219a2f6c79510ea17a42ef887d10f2222443683c7138e2e4a27fc591155511be440802d006211a460a402f805e21a43f28a59186500be43488811866195c3cb8743005e217a063c88110be0adc063885a805f2224440802f005a2a0415b886308ba216a1f1c61f17390f06440859107810f1e01680310942) (ReplayFast.packedGroup 6 0x1d841a3819b068109460a0835104a10a8635385010a0e2c8c282830f0a1909460a088e912ae1e544ac825105422554226838708f3244c1aac11713ed0a86128843112ae256c3ca8959171e0c540a088e90a8220d410887e70fda1f940468a7113b22644489845f183e1a7450e83870c0623fc2248279182e2aa449282a908321e9424c8591092a38141cc81ad06aa1ae2128c4790f2a2e3c4ad825112aa0a84108447992ae256c3ca8959171e0c540a088e90a821aa44aa82110fce1f944ec899108be1a7450e860311fe09e460b8aa9055210643d289cf092a1bac1b6c1ad03990a864ab8959062a050447485410fca27644c8845f0d3a2874301851511fe09e460b8aa90f4a1eb40ce8571054215cc252836c84a309443204435886a2552233c50507fa1a4221ac5e915650e1e19389a885fb164432a42518f2a256c4ab82fd04ee2554218825104c20c540a088e9106a25645c788ff070e1644492844900120ca44c08912870f09e432a87e70fda1f945018a29161627644c88b7f13de18ac64e8a1d182e0d5e2e7822e85fb0bf419ac79512b10bf64ab827712aa19c419a8251066e0c540a088e9106a256c5c7827105fa0ca4489808d0cad0bf64ab88ff0012101c4f382a184f2255c41a8c9d0d3a14542b88bcd0cae24d43f387e513c2280c4c88b7f19462aa460b82a08283256c0a088fe858324d41618957106a250c45b8c991aae069a0a0c2c312ae279c16089550d520d5c14481410bf21a6c2b3831512260bf413b8c5482e701cc16e41418582255413b82c112aa1aa43208b9b16920c2c0a0804302e50b06160838687af008c49242c191fe255c1ab895b05860f5c32a87e5132227643f38a030ce22e3c2a08835058e0c6c140883301aa287460b80d30582067453d82c91269063670e818c87af255c2c88925057f0afc44c438788ba244a1abca7912b10356489899113b2255c06a828117f90b265d583e305910b0e1a889570586234415c88fe86a30b6c4744331894a067402082310ed607b402d42db92ae0adc47f428d84ee100a13fc9350372255c13f8add04221f9c4f0847f06ce2d740fe427f92ae03b432b893512ae20d43f389e104fe11fc146820684ff139c27287e514b21f9c514847308f20a4c13e827f03fa089c166833d0dee122c1a88b55182a05ac06f42a188e60f8c23783c1067a0b3437d871315f621ec1f689af01c1084632b895683bf1f9452c87ed161623346488b1d0aa1075606e82ab02da286205cc47f189202e20d3c6570fca19744c38713045d054613c865d0cae1f944c889d917fa1f9c5148a030dd60a8465182ab02a2233c3898c150da628620a8c6570fce09e405a81a713f50016011838f1282220c002414f8dae1fbc32b4005921623744a780d911ea02d44bb82791bee20ec4c88a591bc20ab44608da3082a127c0b68419139e1dbc1c380050399053616280bd020905260e781bf13360cc40f44023947e0de42e28cc5166a129c4bd8c870046177c1ab8bf5029a2ddc0488149062a2e3c2ed4149829a28fc0118bf51346175c2ef8379198a16143558148829b28fc01185d706f237ec2da81de8293321c5bb809102a2053a011cc8706f225ec59a84a7198a16140dc8235147e17140a48c57012202b4589814d00462ddc6e888bb19ba216c00581d505ba0b940f1897510f223ca0f1c6790fee276434c87711bee07f20eacb3506f225ec11a8a3f0292315c0488c8700462ddc45d814d1ba22044662800b094e2c4c42d8cdd0b8a0c5434e880b10121cfc50f8a031a0219dc4d287e08047053459a84a706f225ec51f82350292315c0488b13190e37ec01181df13462cac2138ddb05b105360a6831506f225ec6438a3f046a052462b8091025e2cd42538b13198a16140dc85c5071e31a40ef8b7700b6374445d8baf10b607544df879b0b5d077e1bc8585071220a40ec858e83af195c233414f8692077c1a5414d825e2cd4253837912f628fc11a814918ae02445898c87198a16140dc85c5071e053c02d8dd111762ebc42d814c829f28fc1bc82350292315c0488c870b0a268c5bb814f1052078c0f083448293321c1bc897b166a129c6628585037208d451f85c5071e17a452389a319ba0f5c0eb87e902920b740a6c1d5042216ba0a4c14d02920242108c2110e8a37dc16d41d787ae28fc52389a306f2321c2c2843501222ddc0a783890c6e09dc1a581d70c5a163a2d7c90911e6253446d897901b21eda1ebca3f0bd2337452383dd190e0de44bd8b35094e331411a85850b8a0c542ed809116ee0e246fd897f15360f5c0c085ae92ff33ac1e6897e8bb7132c27c87e90bb61c6433b89bf8ffa1fdc39f89d90d3a37824d2cdf70cad268e0a9804f012125fe4bf8493009e2fca4bfcb1316e60b82414ccc506f228fc4f68dfb083636820eac91b123e238448e89171222232448a882903a90b6e16d87e111e225fc48d42db8cae07f43f382e514060b6c3cd499b837e29120b8c17f02e126663f78b010d8621dc3ae4997943e1b0c0c7482d8b8a291c57d8b6b1c4603240cb84cb18d623fa383c8cd0bfe11ba0e9c65d0f6a1ff44058b310a8e19dc33d81d307d21c1a38cc9751212386c46d45d9948e2f42169c5d90b7e0b4c3444673943604d2166c2cd09ae134c416839a859b20d449a84e507350a263388b8e840f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21621a6c8d10586255c49a8add153227ec23a87e685ab132c4ab814111d20b9433d87fd143e2a62160c1030996255c0a0808d04fa255406a8b8912b20b0c14485c712a617e406f82a1033a0b041728c890ba60fec2c8857309522492081c141011a09f44aa80d512b20a242e389530bf2037c150833502061a2c14c42c1858a0d2214cc957028223a4046827d12aa171c4a985f901be0a844688299153214143f3429982820a62150c615070d0a665ac82a105320dd458f82030cfd0a861bd829989262c4c16e4103828202342fc827d01aa25644aa82890b8e254c06f833511d2322418082110fce1fb43f28b0b13b2117c18a8299054210c421083f107f218a42e08d1904c20b5400481950ade0d340c1810317a623442498504854303544ac8141011a17e413e89550512037c64482110fce255c4748b8905ca280c33d85cf0ba20b0c19a8541106a15c40ce88d10a0a11cc1bd86ad0b0e06e43b3429981aa256413e8955066a050447489570b22249451f844f19860a6206fc8e91226045c40482c081ab0cd4353868712ae050447480d5033a234415d84cb0a0224d456e88b713f5035606f86a712ae02342fc814111d20354265850116460a8449a830f04e2234456e834b153227ec18a87e50c8e27aa06ac0df0d4e0cd413e895512ae02342fc85410d22217c2b883030862113c3f58657124a1fb43f285911616276406a86290d36098457143358b8a0a2419a4351862a307a160c56711fd0a2613e895512ae02342fc814111d2150441a82c30cba0a242c88925004623fc4a188b7126a09e414c8657033a12a4020877b058a31ec3f281fd01a6056c4c882f305e209240d34299926a22dc47f82c312ae20d44e48150851319741618957053a19543f387ed0fca280c58589d916fe19e417983d284fb256c046827d06a2256416084cb05120b0c4ab82990b110d4631786310d5217bc51c89e90a0e066c1a58571059b09740c0842d00110b0614482c304fa17145768956853309f40cd8a4684ff1aa44c6885e84fb1aa40468957028223a413b819f0ec6190c4ac8633058611e2128c6a9033d04c613c8bfc811b0944046895511720504474813112b202344aa827d08a6322448981170fce09444ab899d1532234213ec13112b20b0c046895512ae0504474827d0b8a291c1808aef122509f604689550d5218e2098c435011b023419a40df82820d4206ac95705660b1432a88ff01aa1f92046c14111d220d433882c112b62e3c10887e7011a280c514891302622dfc06f4131858604cc179867b0cf2328c0a185c5126a0a640dc8587080a2a1a06fc2c10ce204c4128814111d220d45c482110fce1fb43f2808d14062c2c4ec899114b2244c3ee82cd0b8a16f42df81c301be19ec17282dd010f0824101808700120f0c1e6866281bf20d42e7833d0f521bb41cd8a290ce22e24161814111d2150426586750d5a11cc2058069193a083c28a853708c2009c13f88d1052217f41c2827d0916037c1c08924881711bc30081c68387070c4ab42cd940619c45c48957028223a42a0867707a61804301840b09ca0f9c49a88ff140a01ac3978265059a18aa205c6711712255c0a088e9106a261419e43d38ce22e244ab88350d32117c1e9839b08161e040348c6f0ead0f4e4ab84e507ce0f4c49a42c192ae19c430d814111d220d44a98db50b8e256c1088afd0fce1fb43f28a030a8a2c2c4ec8b7f173e2bfc60f8abb05e60f5c123840b09ca0f9c49a86230b22249426584a30581102e0b6833d07360f8c396812908150f5e2d585ad0aee0f84208877907750b064a985c712ae04c430d814111d2150441a821115fa1f9c3f687e514062c2c4ec8aff157614542b6819d058211cc3d383d38c460b362c883d68583141446841318c36255c0a088e90862119c4ac895b171e08443f387ed0fca04c45018b0b13b2158c2ae8b7f0582254c57e85c7173e2bfc311862705e6164409489250e5a26ec16642c1828223a4233895912b6255c41a8211011a244c5c787e714062dfc3f28a5913b2094424c86790cee0b9417983d305821644492802312860b3445b88ff1256299464e846e87a70f4c4c1805a87a70ff444f42c18862255c0a088e908ce25644ad821104a220d404689130262158c2ae8499058615443018601171e1f9c501867905e60b9433b8b7f0fca26444ec80550582106c1e985bc8a0b11d401343d392ae23fc502846f05ba00e416642c1934222bc004421185860842098c467171e256c4ac84310c36050447487e70fda1f945018b0b13b22dfc098895315fa171c60f8abb0c4e05b4120812910d21caa098c95b08ce25640a08835011a244c3f38a03171e094424c867905ca0b040cd8195026211141fe832e8263016c3cf820308360f4c09882d88583255c2338959028223a45c787e7140619e41728b7f0fca29643f68b0b13c2256c218825106960d2413086270c56180c2c88925058a008c16088d08933171462385bd0b7e106c1f88203001232244d0805a88cf050447488ff12ae0adc128854112b612642828467060627a440a844f01aa24943f282fc88cf1a9c233834b0336157c02d85f50d21141635382711646323a24cc957028223a447f82b70d4e09440ce82c506820d2422783fd07e20c0c49289130b7a16444a9865513b6214a1a0c6a713d2) (ReplayFast.packedGroup 6 0x4e007817700230044009865d07a206cc2634011801e02fc00889b5024603a2008c123017e003c64483c9137a004205fc00f017e0f3c2dd838705c502fe264800f02ae10b43bf8811099633ec63281b11afe02fc091c65d0245055e10182e1046e1702061c00f018605dc06840c3897e003c10580c30b8103a6009800f01d2034425f89bc81d3003c00981c702ae055427c8ae701d208aa0e3c00f0022082c4d34013802600440078177825604941e8813b1ba6346402d83730011004600780110512071c074c93f01a6003c4ba8177070e0ca41e7890901d213244a6851514320adc7104177801e034c4ba89891ada23cc1fa84c90a2a253448482b7143100460078299038e05dc265801082ef0a644a6893f001e25d46bf83d113e214540bb838705ba262419d836506fe0a84349417793e2030c6174011801e055405f89f1002226241c382cd0a7205da05fc93f12ea25340568ab913c21f9c32389fb054202fc38c42a192ea23cc15b89088533003c144c4e9098d09f633384bc84bf2b0c4a5423990161e8c55841f9910207e2108c35d0bb9081e21684210ad9072623486d50939071e27a8c651912080c17041c394062daa0dec8b5187104f605d8296818f1504692409d83722a0a047c2730471023650e8281011e000430f402792b602744ac808d0f86387c47489570586195c3f2899113b2081c0138951013a25644ab82c30cae1f9c5018e1f11d202343e18bb7106a254c00b802907361f944ec81c7027a1494237408d837a25542eb8027013a25644ab82c30cae1f9c5018e1f11d2045c4898b8f12b6031c5c282e503920e9404681bd12aa182c2cb87e5132227642de85bf010e070c47f827917fa1c9418a82dc818f009c04e81c9074a06f44aa860b0b8a16f40118a9f018d07260e48e1f11d202744ac802712ae0b0c32b87e712a2280c5c78bb712b61fbc58087e51322276441a86c30cee19ec43b8229073611bc103c13111fd072604e8959004e255c16186570fce2e3c3f78b0114062544270867707d21fa42a341bd813a2e3c4ac802712ae0b0c32b87e7140625445c58027037a25444ad8527013a256470f88e912ae0b0c32b87e714062e3c5bf87e513b2226c5db883507360a6423741bd813a009c4ab82c30cae2e3c4a8895b0fca27640de81c7933e23fa0dec027013a25644ab8b8f0586195c3f289d912b6083c70f88e90fce280c5bf8951176e1fbc5808835037a1a141cd84e10a8d06f604e802712ae0b0c32b87e513b225444ad8b8f1136223a09ec7e70fca280c4ec821b0d3102764a1895b037a255c70f88e9004e254447f82b70e9e195c48987e513b20274352813d062a0ca451a876305a6225a04ece1f11d2255c15b86570fca27640de895b0e9e244c18189551576254c0e381bd12ae009c4a8802314aa027449241c7837a255c70f88e9056e195c3f289d912b62aec4a987ef1602250c01389510f7229643f389e10e9e244c18189351bb2365c52a84cb15a6102209ec95b004e255c70f88e9056e06f43a78913141204f20dec0270fd105066288162827b1a941818c7904be0142081c4e10856153a06fc5bd153e18f206ac5cd05da07f2065c71b0acd0236013895712b6023418a80cb171e0b0c32b87e513b21fa434e40cb9286255c013895112b6023418a80cb0cae1f944ec899114b223fc0d088350a421ee451a869f0c8e192424e824b0552036c28f40cb91fe032c4ab408d92b6255c47f808d12b20354065c2b9056e2344474830d037a032a06ac95b11fe02344ac80d51226255c32b87e5004e25444ec856b128503561058b66811b255c01389510b2e20d4161865d0cae02343f387e51226280c4ec87dd16b236bc4cf85f90c160b94292869b12aa2e1433d83210b9e174443a408d85020c6c1618957004e254441a874f145a195c29385250fca27644c88bfd0eee1c92013c08d004e0b344ab895b011a009c28a85f9028223a40e4817b01aa1a644058a1f05b6195a06ac81514162e3a013c95b04fa255404685f912ae05044748835066a03544ac8b8905860a242e385d10b9e254c06f8207038e185447f827902060e6c01389e708bd040e09982f300b6290c68181b918b2160a013c08d04fa03544ac89550512171c4a9895717120b0c19a8103004e185447f83210c2e00240ad846f04221644492877b147e034c49a8943027a2862108c08d0bf209f406a895912aa0a242e3895312ae2e24161861511fe0c8430b800902b611bc09e850e838f0cd406a895917120a240818027028223a4046827d12aa17e42e785d1106a0a4c49a82110fce1f9450189d91946117c1cd85f911fe0c840e34299993a23fa149c05900ae12945624207866a03544ac8b890512040c0138141011a17e413e89550b8e254c06f85cf0ba2150441a84cb040e11cc25286ad137204cc149805915890a4e6ac8b1e840f03544ac8b890512084449a8675028223a416187e714520a641498477028223a41618a29040e0a4214cc14111d209e447f402792ae0504474808d04fa25542e389530bf2037c15088d105820a641728c8917b624d454c886b0fce193c01342c191a202340a088e90996156c16a834d179a080c68182d9084e31642484103828223a4046827d12aa03544ac82890b8e254c2fc80df066a040c26582c1069a2f34681842718b2)) (q (ReplayFast.packedGroup 6 0x16c6fd814c86fb1504545837c86c725a44b789751a4a2e421b0c37b10bd0c2e1d283611b3a016a068c0d107a109d61a6836500b501863548060813f0e1c1a4408f8752023c04f879512ea095c2e2830b069a0d94644805b04ea1aa40ed8643070e34fa185c09f0752023c3ca897504ae171413782d782560de41e842d1889a0dcc2b842a1886a0022114c8f10d52241c15a827711b2076c1c3899c82eb15dc150409f813e25d43ca83a8826f34dc004411386420f8a04fc09f1295032e3548277032a28ec3de409f84ae25dc0ba8969075214ac04f89770a5624f426984630cd6241c2e28a5311e209e456088d9019612d42cf805d144d032e374880918b5027e0ba893d09a6118c4b4866b120e17142cc859b14a612d44788db10f39023e4bb808f12ea0b5c04f891b025e05d448383a912d21714114826f019615dc2bc85990b420c6c2b3893d108a171440588090f121b9416882cb026e19d42bf87f906ce122c04b84808197056c42286510d7a1b84405811306360b44165813701961fe2114c1751a69087615a88d882230d8c1ea408f8ce20ea416b86a90c36027c48d812f02ea24f44838969108a1714216897706360c2c04788d9033a087408883ef07da08a2089c6bd1016044a114c4630ace202c3c4847a843b171410a8229043a2c8c165827f0dca1454500408f9236241c1d489770636171416b86a90ce210b430d809f025e05d449e8969108a023c08882150452087459182cb19621d2c478856113f9023e2e283a905ae1aa41ed885f13d2023c591430b8bf22aca089c59d0acd0446231847909aa0444089874b0f3a0b442d184ba85af0ea412b879512e90a862bc82a08227118c43986bd0af216842cf81130db505d61d485c502ea095c4ba850117b6217a0bac5c50afe241c1d485c506f612cc4ba8175094a252c46c82d719120c2c48d88f1022e0ad439e812112ed0b5e25288d912961214483827701b21aa40ed863b0c860b5c2a9856506960d3c1c3825d056625dc48d8009024205e43a0813b0dae30fa0bac3a90b8a12641bd81750a0630120bac26f032a1aa42b7827702e912661d485c509320dec19d848f16e6160224cc97706f612cc4ba830b11e2322423bc91b022e202448380e508bb14ac4a543a9875225da1d5c66513b21aec2cc8698875317141d4825712ea25bc52988f108ba24f44b48665075625a41d4896f0b8a117412b8975093216042e48a5311e211dc4b4896f183e202c2b081b9127a265440486e50cca21cc4b08845120e252c136846118c6037406d84cd04b6093a251c371117605360cb814c893324f44b78a5311e225a4332890706360eae143891a8753117449e847712d2252c69284610b8a19944b0857f06ce0ea44ba84dd0eca12645df43a98afe108453e86a50bf2184442383a9085a1a6426683aa89331664558404384ee010c03a426d92c2252c69287fa8363184c0e8826d0b1e18f40d8857e860f014434483a3060d12465648b5b01c11176248897504ae117403bc91b12ea25841ee807711e2045c404894b0ad6241a22ec49112ea095c23b89610b8a091a0b9cc05163205ca123caf907ba32240118969108a252c483845d04ee301458c88f10b1601cc5bb823905ba35fc39f83150652034c71381cb056107e612381f8892317143e285090b8a10ba233c3c908cd11e602687c70ba90a1e1438d25129625844bb8ccf1576132c23c44778b8a11dc48d827b14a623c223bc477120d11e6452838f0f7d11de13c845d11e111d61da83d288cf0e8c02d443582560b72216c6890d0e0e8c4f444218d4a31d2139c3d31a0e009a053c85505ae029c1e8425792d2171c4b74213929a25d4349893e8383010438e88e6811f09cc0e0863b04260714047421384ae084a20dc4d308c6280c3748c928823110c004440b81b617b2204c99d1bed0fa652b800882f705ec00442db8c4a0fa4314419983320d942b642678a2e0b6a094c12904cd018e290806280272b2c00943f980aa374a1fac4b10a7d0fc62588510804f131c01343d38982009a1e8c4c5004d034606880268117022c01343cb8796009a1e7c4f9004d0f2627e8026878b12fc013411f823e009a092c125004d04ae0958026878713dc01343a5878a009a1d1c4fb004d0de629d802686e714e4013436589e6009a1afc4f1004d0d362778026867713b40134335879e009a18bc3d1004d0c361e4802685c719c40078bb685c319c4007867a801b199c00642db899a22a2127c27b049d0b66336831685ab19743d042398cbe08e2098c2b70261053e15a814e85a7198456742cd9a2a25ba06ac65f01a903ce35480f2840b0d7c10242c39a6625d2160c5c716dd0a8600d887c8533146c39942898d4e2b5a00fc6670fe1001e00f80068463129c1184269803a1f3a115c569108902ae055884483d338544a541c79a9e24b20d9cd4d127906c61af83a282ef0dc45ef4157992a2b4c51787e70fca1fbc27184e1140627645808b7f041e30ac346413b8986009a091c371017a2dd2074ca3f06f2129c3d78a46818719a434e40bf801e242469c8676808707a41628042810f23cc26788ea801f33740078b8e802716fc04385bc80230f1c3e6400f801e004400980d1041602fc2e18b39079e0e1a05fc011001e004c068812b024a030c09d8ce704d2016c0048dc10f95) (ReplayFast.packedGroup 6 0x3a405f87f713b2291c0cb8909001e09dc1598ab1146a0c7458440bf8b8a1504484882d017d0c764838293120a0ecc0748a470bae205c303860502661714484800f11be0aec17283010cf223dc3fe87f71002297450f89d91602194c35b842b08321be404281c7120e03a42a088df057607a46af854d072a28aa074c907076624240078293120a09dc46f8df70566240418e819d0d52100c0308315191203a44e588f7022e2024061845f0a2a17e45de8c750b8a175c6b78e230b62205c3fe83f18b4e1af21d9c293120a09dc042890711be37dc1598a850bd205740ed83b312020c740ce827f08050ece2a08846852702140e3890711be0aec14983b3120232543f289d904aa307c40b81031212177c1f88ad30186132c66788f687e30ecc6af4103920e32543f289d914821fbc58087e7140610f4412865d05820b8c5bf845f0a4e180c081868c8767242c1498085038e241c2c888df0766003c48483f1183e117c34e88170bf214541ff87e7022e23dc0f4852b080a1e3c13a805b082304941e843ff8ca6241a1f8c907010a071c2c88a728767241c1498085038e1644012881714e6307a149c2930f2a0a4c04281c7120e164446f82bb1202325421e87ed0fca1fbc53889d91602357c5698a4f027e057c0c5870f04aa1b3c55d803d102e2b541d04293810a071c483859111be0aec00789090526240464a843d0fda1f9458589d90582088c48542c1920e20940ab890a8527241c484800f062a02140e3859111be37dc159819d0526194c3f387e51406045c4ec8a5911ee0ecc6c1834504c209ac12a82c10d32083c40b86010eba056c0b4800907de30fc0f443ef84ea0fb619a837307a50ece4838909001e186c6fb82e5191219e42e28cff075e06cc614830d04aa218c2de43af894a0cfa149c907010a071c2c882930ca50cfe17f830115890a4e485800f1212237c3f38a0316fe1f944ec811702da0a4c6378129064a1bfc39542938d2e242446f87e7022e23dc3f68b0b140605b428a89071bee06740078315010a071c2c8861b0566189431485c519fe10cc3ae823b067e0d141728c890cf60a4c26581b318520c341e9433f8862242446f87e7022e23dc3f289d91406241c6fb819d001e0ebc172833f157e19ea1d7c3af0012185400982dc875f02bc21a42238a4e149434a86970c52088c637844102510a26092882284ff1aa44f48311060628e46d4845319d618fc5f4827e81d30b942658289009e2424665863a817317ec3124085920e37dc0428d5f03d202e417280e91c26240412a838f11be0aec6cf8023036605c40078909196632945758ae10f7e365c3018601185610aa0b8c311117502e64838df702e202e407489071bee02144808041056607a46cf80e31336008c02d844311760e943558015069102e64838df700820acc71283af120e37dc11881b301d2384c042890104aa0104159899b03d20e944f680bd029a02e40698a5718c6002440b8cb707630cd42de43af920e37dc02082b30b8a266c4838df7010a240411880e9008207a46af8d6f074a27b405e814d0172034c054849d02b21e441e48a03017d03a64838df700820acc13b81ef0612291c2be80e9068618d45be845081d3241c6fb808501d20acc18485e90b8a02fc3fe8a5d148e065c48481b302a60c045ba88f701a633940f48d5f09390c260f6827707da18f20f6c61108a105c60cb819100820acc6cf80e300b633d420840e79b3e22ea05cc0851202237c15983a716ea129c06981b303d2357c2668c3701721e44007890913c2280c1848ab8810b242c0b889070566039c22781e9010a01042548a6f033a31ec0bf80a901a604342c781ed0bf2016c00f815507a1021602084a90566067463d81eb037e0e24042417185660ec402084a9120e039c22481d10012073c1d783710109039e6fb82b302e2039c1d8c4a9033a01040e78389010a31ea0b8c4a9008206740868a6f19ea07b41d883b318f60fa43078171066205541ff83f104e90fa63538b230ae9039e25480e6808f37dc2048a7f1b32213c02340b98172241c6fb81b307d210c41d285470f6a297450f8b450ca60e4c0e383ed889611421f4c0b906ce241c6fb81b3056605747098ad3038e01041d6837f168a296c52e80ad0f6a15240c28b75071633d44cd89ed07d10576352827714fa17bc51c89e9068502e64838df7036633f455e8b170f0a27841bf8a590f6621bc2a380d308620e540e38041075a241c6fb80410566266c1d440ab9bee03b470981b30ca61fbc58080ab038e01043f28a59168a0dfc4ec8abb102e1f9c4f08063074a1184466860301721adc29188f7075a0d9c67e8909060600ca085c125004d02e65a2886f08c2042c20c82b701b61bc43b78db7017102ae5ee8521192a164421e8b33145e1fb43f280ab1616296424b886f02ba1f246e3842a87ab2bc461b43a58a8222cc21881b31c2637dc15983d507da107c1d284ab038e116464a83fb0fde2c044be813b04aa0cb429088ad145d0fb62a0845b074b06cc2a088b3086237dc02082b313360f541d483a487ab150406980a907da0adc6af83d487db02a40698c7107ab21bc52e87b512fa151c2658026875301041b8814d01c50e96020899b0a8222cc6cf8dfb029a2a2c02d437d8082266c6cf83670a8221bc5a280d306fe0eb4459837d0886))) (q (q (ReplayFast.packedGroup 6 0x153406380710a7a163c1bf8423174a0f4a063c315032e04cc0ad81790316208c385870d03661c0c359888b12fa085c0b140bf810a23c415a88d90082052400a407d84aa177c40b8665010a23c415a88d9131e065c3b883110be625bc13c88450b8a0acc1a0834512c2098403e843d125a008c0d98083101620244068a5d10e62c2c312894b111611842ca80db04b6122c3e040838cca031c34c407d8cca171431383ad0819001e05f808505660954041854101c625bc4788279056a236403e892d004606cc09185df131e205c0cb8665129634945c9846118c61efc405880904b6034c06d84db0f1221cc5ba80071765048e2a085c5001e25d435584dd0e461fdc4ec836317ea065c063869d01ca0c5448d8301069101f604280e311e20ad405f896f0106150412a85c5056601f45fa85df001e25d43558d25087a04cc20381230c06098c57d87f710022764580899f0856152a131c4cb099e0cd4085802719d62d1a091c9b714961a6419a84cb1012045c085891a80fb020c05f80e312de10f404288f1056a211412a85c50566205c3b8866500fa25d41c58b9109c6048c131438b8106038c06342638cca2aec5c88809101a13845018b0b16fe1cec3134123887a21142a0806506421a6c5318809101e13845018b0116fe349442b407d8cca25bc21e88d9108a101c03e807b0b8a263c2f983110266065c1c583ad0d36202c406880f14ba2c2c580862704c20d3c1a286810656031c091864b0af2252c1db8c4f0a46153424e82630f9208f406d83e109a10ede4a585231119048e1c581330cca211409183b50b56085c11e873b076e042a1d6c5f30b8a0a4c1308627018e1b221c5c1a30a8a20343e88c1f0c4e098414941238cca354c2d482930a8a09843e8862681c702fc04185c5010a0acc6fb82b71c26038c0cb8123038e0dcc2ef83f306a10dce21e85910a82003c47986ab192a090c3f3826114062d3c1a7412381c604cc05f8e13010a0ae415b8df70106095420385c5046206cc09185df001e23cc26e87230fee20044ec8b01193a267c2158c710a91048e0418df701c608c40d98041032e02fc7098085056e095415988170716266c4738c63074a034c09183ac81c702fc7098085056e37dc04185c517ea0fcc1a881c70082367c071844300b50d4664a89d509fd020e12a80bf010a0acc0418df7056e384c475819d06e6129402a8bf5102e008c0e38ac5192a09c411b87e5068a27641a8405580aa30c21b9c2b3010a020c15b88eb0f2a23cc6fb819d04aa02fc70985c503660dcc40b8bf5088a071c64a87e714062bec58284cb07d91116020844909520e9c3ef8ba2870b164464a87e70fda1f945018b0b13b219e455a84570c490dce0d9808501060adc475879511e637dc0ce8255017e384c41085970bf62abc1b9844b00b6372c1ed8445070a071c2c88c95090e1f9c3f687e509ce280c58589d9173e34a422bcc9d04421cea225c2550bf619946fb82b31b3e09c411b81c7068a325418a89dc810725840418255017e2fd43b88817131e25d4007808511e20ad446c819d04f225bc2e282b3089601641388d7b0526072c0e7869b14c6202c40484cb0e7e280c1588b9f05e611b404288f1108a09540d984e5080a252a225cbf5102e263c4ba80bf010a23c415a88d912de095402d8dcb07ee10040f081b306e610764b7894b063a0f4a202c46104f2036c153869b101620244398a0304b6122c5bf833c87ab118413c8abb1722202c40484e714ba21cc501825b10de2dfc06d87d4863b14ac18e43738a2a0dcc18ec4d317210786252848c8107258404288f1056a23640ce80bf04aa01ec2e282b300ae01541ea8795001e17dc4ba894b010631ec25281b30c2a0c7415383ef0a5630fc20d8790810701040f081dd0c2a163c37a808287ab021447882b511b20f54353831106850f5602b8055017e17142fb89750566021402b88f1056a23640ce825505260c721d9c6f512790c764a5805506390ce619a83d2863b021447882b511b20fbc37a88b1036502fe2e28085056609dc2f48a470bd6175c05f831d11e2258415a80f311b10c7613b8085056637dc15b80f311d502fe12a8817001e09dc04280bf1bee0adc479819704aa01f403d80850566239c16a880914062bec33c872309960b940d98823068a0cac0e1812485ab28d42b5831511c232241a240bf801e0acc478897504f20ad446c8197017e03a4149c31506360d14644891a81d31504692894b0d3a375440482e5051e0bac50189ad12362bec49e81250996208a05fc51b136e22fc4a5408592160a4c4828277010a03a42a080bf063a17e431e8847017e0a4c4828277063a17e431e841d083e111c03d80e90a82021454f8431038e241c1d989091bee209446f82b30b1e07a42bf8581180a0d9c0ec819705aa31ec47d848509120f4c082885101a60f5218ec0bf010a03a41d989090526241413b88df05660ce418e831508be20244078117160223dc1c383290ec618f44d981e90862107c627885109960f4a19cc9071bee06440c280bf010a03a42a08293120a0ce41ffc0090ec606c465683dd08ad0ce605f80e90a820ecc4848293120a09dc308863d03d2357c2188338863b1504484800f04ee237c1a28d5f05ca150434c8aeb101234e408b88f707ba322205fc1e9120e37dc14989050766) (ReplayFast.packedGroup 6 0xe1c4758cd111c2145403f8198806b01041d383d9133600d41c4817680fb021415b88f3001e37dc0cb8e1311ea0acc0e380cf06e6325447587e7140619e458282e503320d141bc826b001101d602a8085009e0adc47a8df7000e171415983f31bba09dc2f48a4711e6065c03a81b300fa027c1a28409017e0b94470831b0112375204fc19708a223d418a8387013e2a6c2db837f071a239c0de80eb02120554139409f82fa05e40c08109015a055451b83d080fb0acc0428007009e37dc15b805507e6377403a81b308a2205c03e8409095501f622885e904ee0e1c4e588e100fa100c255407d862a23cc47a85c505ca2e143fe87f70e8e239c165846107e101d652381970bd223cc22885eb04ee23d42e281fb019223ac47382d51012280c0e18679079e0b942498637104633bc08f8a9a80ab01f40d9805500e3008c0e3405580fa06cc042804f056e37dc1598071148e015447a85e911e6291c06482770b8a26dc1e78493091e15f41ba807503de073c080808b1afd01c61c78085009e0adc04f807d036637dc00385c50566384c038835111d501c60ce84a500e217d42f980cf07d101c6252819d155e2b1413882371af608d41a281cf06ea01c40be80c10211027e03e81b3010a013c15b8df70b8a175c5fa8e130462071c1a8805580aa23aa03ec085009e0adc41088f51bee001c2e282b300fa175c2f08bf50bbe384c0998197001e23cc1c281c70082239c04f8315054e0c6c00f88e119123894150409f91ce010447a8a631162132c26e88eb09521dec63d80a902fe0f4203ec085009e0adc41088f51bee171415988171bba028403e809f1c26193432782a505060a1460f8d531016297450f8c9504b2127c47340a1818e02840e340c7809e021415b88f5056637dc18a831b11c202fc7098321054e17142c88351192a239c5b18c1311d61f9c3f6810713c2280c58587950ea637e4312878704420bd205fca47032e0c0431b40a1809e37dc003845103d2013c6fb8d9f0082021415b88f5054e205c7098c6311d612a459487950bed027e042804f056e377440b88f51bee001c159807d1c26307c40587890e7e297450f8c95038e010404f864b19ea266c0048619032202840698a5705620e2470c40a191ce1dec5ba88eb011202b41be847e813f1af423081e880fb23d42e282770bd223cc22f8a631012137450188eb0cf20b94201404f800e021415988f104f20ad446c8255009e09dc2f48a470bd6175c0078975032e0a4c40b813311b221142e2807d070e246c08b82eb036a285c2d888091baa1ff40b381f303ee07d453a8a1d0ac20f8c23785a70dde1c5435e81bb08ca028409e407d832e09dc2e28345133a0b946928dd4809f095404288f1056a236400385c5056625bc03e804f0d56027c0c8819700122fd41358817017e1fdc4ec80e2817f25d4007867919820b941c38346813f01f402786ab12ea003c47880070b8a0acc05f88091406045c33c891b05ca027a05fc07d009e1aac4b08975001e25bc12a808511e209e400382b3133e031c1a480bf0636246c1808bf5102e038e6928aba818f171418a8387183e1a7434d8a1d123625a428d8603078211bc17581b5142e16c45fa87090e021ff45e581330ac2218414b40bf9a4a1a72027c07d12ea003c4b78255010a23c415a88d9000e1714159819d017e002413580e31012013c1a28315183e031c5fa8968809f0acc2e288f100fa003c4ba8085056a23640ce8007017e002413580e31012095411b804f12360c4c18d80c6809f01f412a85c512ea0b945c288010fee1ff402782b311e2003c04282b511b2067400380bf001209ac0718809047625bc13c830119122fd41fe83f7102e307c55d82a7064614542b684a5027206cc4a589870d7a21cc18e85790276011408780b10d69038e50181170cf2246c17283270689031e34e869b0a2a17e467a81d1129601042c7852b08460d941e940bf810a23c415a88d9033a01f44ba800f12de095413c80070b8a056c05f80c705ca2e143fe87f70e7e276407185e117ea32240a5891b063616c40618bab143a145420c8183139e034c62882b081c701f412a85c512ea031c1728b850fee276411b804f010a23c415a88d9033a25bc40b85f715760ff41fb85150ada129420e81b2818f021400388f1056a236412a896f00fa003c4ba80bf033a17141598d83018e2fd402d88171b96100407188091406330421a8b0503c224f2071c853123610d4622894a818f0214478800704aa25bc03e800f12ea02fc2e280e31012252c063856718b610d448d40e3810a23c415a88d9033a280c08b8afb1236132c08e843510462c140d940c78266056c42286030c0211bc06388091406045c5bf8afb12360e6c26b8434818f252c063831b1342246a063c69d187214541b2811f07a102fe0ad82790b8a0c541c3891b022e0bac0da8a170b6220246ea87fd183e28745d5856112d20f042378bf50e121c040998bcb12960a5c295886080fb021447882b511b2001c159898f0be60c4403e80bf0d4e141c6b1826b00121f640be877b019d02fe2ef800700fa376c18a8255102e199404288f1056a23644c78771062225bc2e289611b421a6c4058809101a203c52e86e516162c0405f892d087a189c13083430d0225841c3891b010a23c415a88d904f221144a58d25189e)) (q (ReplayFast.packedGroup 6 0x23ac03c845f01ca17e41f9851511ce01c461c874b06760f446c385be80f3202c038ca1f0e7e01f404282b7009e23ac252819d1c260a0447a831b056632540e380410ef631ec069817f0562072c198404f9c26013c4058a1f192a01c2027c085056e013c47a404b80260b9404282b711ea001c03e806f11d601e43f289d90122384c055804f11ea23ac33888e10096333c3aa83c30cce21b44cf889b078102ae0488085056e23d403e800700260b9403788eb00f21f9452c89d90366239c044886f021e02aa025c2f700960be2048c085056e01f4003801305ca0acc063407980fa001c00982e5010a0adc1598079018e23ba03cc01305ca001c3478079010f001c41340798c36021415b807d000e02f40d9406f8d4e358c34882711645011e186805a8027011c0098085056e208447a800700fa03b41598af9163203040378e1307e6180c4338023085e003c479857f038e32bc1bd88eb00b6325409981970fca1fbc1b989d91602173c2e8899f0d1901be03e8047000e2be458c80c100de004c2fc8085056e23d415982770c7618f435486a5086223ac00788f30ca61f9c3f287ef14062764580867b0996124c1bd88e701122d4c16a406f802617e40238085056e23d4003807d05662be458c80c1004610bc0e38caf0afe16042c888eb06f623bc02d82770c7a28244d98197108e20ac007841f0b1e239c0ec82d5021a0414405848501a6297461f83d28027011c04282b7000e01f41598013094a067457c8b1900de030447980bf091d004e0098047010a0adc003807d019e003c47980e7140619ec265808715f22c6406080910926071c1bd8591085e23bc02d8581032e022c1e88027104601e442a8c89010207fa08ecaf916320342073c085056e23d440480890d31033e00980471412033c28580e6819f001c504868f0622039a009c04700fa004c252819d0ca61f944ec87ed1616021415b88f5000e0acc2b388e1019e003c47986990d3602fc28a83150ada10242188e130c5209841d78344819f1a9c18240138ca61f944ec8047010a0adc47a800711d6159c470801311e60c0c3478d0f0785004e04282b70ca61f944ec88f511d6159c47087ed16161f9c5018821000e19c432e86790cf6117c34c899f0996021c27183210a2a14942a183e304461fe41e888ef102e04ac3068012817f23d45e6827109962f34548875f11c20c5417f834480df140425283610919011e04282b7000e01f40d980471c2602fc479806f017b32540e380cf0ca601f40208085056e23d400382b301ce367c4cd8171032e239c2bf8371075202f406980a9003e0f240ac40cf87e6239c3298621004a367c0b8857f11d602243478367099629342a3406f810a0adc05f88f3008e06cc03788eb019e043e04282b71c26001c03e859101ce071c18881c107921a3a073ce1300fa164407381c680df1f944ec8085056e02fc47988f5000e01f4159819d0d4e01bc2b3811d11c2199c181810e80df021415b80bf11e61a9c023806f07e5047634d8567062a23841818348819f1f9452c89d9010a0adc05f88f311ea011c0d9800711ce033c334866711c20c0c08788eb0112222c055c0ab054e1a7a087c6a706be1a42067c085056e1f944ec80bf11e6011c03e82b3021e067435380cf061e09c41a7410f810a0adc47388f511d602240558698819f1f944ec87e70dca021415b80bf11e623d40238e13000e1a9c591885f0d22015c18189cb11c20c6c42985670596205c2fc81f117f102fe0d980cf09ce139404282b7017e23ac47a865d008e384c41080eb0fce1f9450189d90cf232742e88107873607a4080c9d90ea22cbc23740eb80fa067470982b3192a071c071c4a90069033e03e8085056e02fc475819d11ea19740238e1303660acc33d87fd0f12287c64a81c709520e9c0568ab903d102fe04282b711ea19740238e13036601f4159854109ba19ec3fe878914ba287c64a81c711ce02241be8c34808f06cc04282b711ea001c03e82b304ee011c20188eb018e003c05f88f2818f09dc20188eb11ea1a946ba834f099606142ab842d11222382023c085056e011c47989e9000e01f4544815c808f06cc04282b7008e23ac47a8277000e197405fc4dd0cf61fdc40089d916020224051c6991542151a023c1b3010a0adc47a800700fa1024354819d062a09fc00788f3014630a433d84cb05a20e1c18c80470d52001c63a87630afe301408f8379066604ea051c7f713b236f422f40a18706128203ec0851bee0874478404581ba036c0224075887218aa02ac0a30bd9013e2b581e8802b04945738159017a0c5c01340078b8a0214159804f1bee0adc03a85d717ea177c2f18e13032e001c0648231038e0dcc65788ea800f021402782b711ea015403a85d71c2618042ef88f3001e37dc5fa81970bc2208400385c5056606cc03e8015013e071c1b98c9511d61f9c3f28a0313b2239c57d8679160a2cbc26582e505920d2447085550821027e02084a919ea266c6d0800913da295c0a640158b8a001c02780750bae17845fa85df010a0adc47a805500fa384c3008df705660c541c388e1013e071c02084a91336368400a409f91e6003c41088f50b22325466887e70fca280c4ec88e70a6a0b2203ec085056e23cc0078df7032e384c41088f5056600d40e380cf00fa16441b98c95062a) (ReplayFast.packedGroup 6 0x25bc04288f104f2211400382b3007a0bc45bf85d116821ff43fb8b3f043e158452e89d90862043c14b86990d36159c28a82a7123615b4252813903661af44a584d301620e0407485ed0af2205a01ec07d04aa004c4ba88f1000e0acc01e8809101a045c585891b0182188c04780e901d6134c1d940c1802625d44788255007a202408b891b101a2c2c2a2880b0e7e132c03e819d001e001c04282b3086210cc21c810d0236134c49e84a5140e15b4060808f01d61bd2060c515094a21141cf8709073a045c37482790c4a1cec0328321047e0ac44a580d308d2036c4038cab022a030413e81a10421046e0098845009a1df42a08975001e02144788279000e01f415980e90d5a205c04788731a520eec39d823d0b59043617984d90236043201ec4cb00fa06740098975001e23c44228007010a0acc43686990d36159c28a83151236049c01e8431021e15b41cd84a509ce06ca01ec315024e211407681230079049e0ce83db09ca322449e8d830de9048e17984d9167e046e074808e807b1cec369839b0c521b343e9803d0ee9043e4368699035e1a6a086c67916821fdc4ec886d0d3604a4191844080cf011c009892d021a004c4b7825512ea0214478800700fa0acc0878b9100ce25a2087c01312de0954087801308b9043e21c84330026021447889751a92246c03e819d0a82003c00382b301d2205c0478aff1722298c3fe87ff0a2a0a9c190832314ba2c2c0d183c700d61b9c3be872f021e34a413082650526085c1a684750b59043e1ca8381093e0eec32585a8821b004c04288f112ea09546a4891b00fa011c0ce896f000e0acc0338817011e2bfc5c88a630ffe145418a8b0b0c4e09841a282930602041422e834d020f0f4c18580d0820b06fc0e781e680cf25d46a4891b001e09e4422859701d2117434c87591496202c40482f105e6173c374839f009a1c2403340ef837e073c6bc40678efa11744a58469096a12dc35e835d077a15ec03380010229033e6a4891b033a21140768be3011e03a407580ef019e20244068a0316162e6433d40cf90da1a64298852f019d03be5f1808f1a92246c2e885cf04f2211418a83870d361d7c4058809101a0bcc39f86e916160e6c1cf86290dee1c2439d823f00ca0ac45f6820b02de0ed41e68093022a038425d8495097103ae13882ff0406362a074c19d01c60e1c07482ff1b0503a60ce827501ce0c34644801500b5039e68c800906f20f4a071c33507f20fba067cbe30ba2173c035846f0e5e0e6c13282f3110a18a2063c0690a6d011e12a801312ea003c04288f1000e01f44b08047129502f66238acb0b7a0cd418b830d070e002464481268177180c438407190da267c4388698809f013c2a58a330f661ec43018601140627645bf8afb133e0d5a027c2e309c62bca025c86d133e1a64300842a808f25bc496843d04f221140768521009e012c0388acd10a2153421b84dd030a011c49e87f70e622be45bf842f163216042bf8093073a1f240dc837b0de20c8c02d80bb01d219d414b40718a42013c3d987b11406276424b87b916fe21b4558846f0c3a2e341cd404b8a42013c21e804b0a9a1ecc3d88a0313b2125c3dc8b7f10da01ac237872f073604a42e784e10f31013e5998adf05c5012e290843d008e1fdc3d8877316fe2b3421b839b073a13743668769007a0dba023c9d9092e1ee4436842a802701f40768085056e23d4025800f11e601c40e3804711d6239c04480131c26164464a8ad3145e33443f284e306420c8c24b842a8027011c0388085056e013c470801305ca001c03e8277017a0e1c6f983fe817b09dc00982e5000e01f415986110c7a111c05e8345032e02fe217805a817b001c13b86110c7a111c21880711366021415b804711ce23ac02788e111ea012c479800f062a28d44078b01189e214460284cb021502ae30a83b080f314541e9404783d20acc03e801305ca0a3402381b3033a021415b804b001e23cc02788e100e2071c70980791b062f341a2826b11ea32543f289d914b200bc21a8009094a01ec1038c7b03ba163c1bf842308522e9c1e940798b2223d418a838711ce325466887e50a2a14ac4ec833b08be0f4c19a83f2808f01f40ce8071038e021415b804f009623cc0078013000e384c0f488f5192a1f9c5018ab513c2238417288210f0e03bc3938385160a08542fc83f304ea005402385bc80e3021415b807d056601c404888ea80e301c401181b280e3021415b807d11ce31c4003830911ea012c479800f104203b4159846109ba19bc0e98abd14ba0df2027c085056e23d402588f3001e01f4076831b009e06cc0388079038e01044738461015623ac26e83a5162219bc3578abc8157021415b807d00f2071c473804100e2384c02781b311ea012c479800f10420acc0ce84a901d631ec3f387e502b6280c4ec8751059102460ce80e280f301c4709804f0366004c04282b7009623cc17782ed11ea003c4108c950fce1f9450189d9156a32740834071810a01f407682b711ea012c00788f3009e06cc00982e5056609dc20180070612071c47584dd0636239c67280630ca62c4433783931579013e163801305ca001c03e82b3009e09dc20183dd00462be42bf8c051632065c064834519d60ffc0be811b090a0422027c08505020adc47a831b009623cc0078007009e)))) (q (q (q (ReplayFast.packedGroup 6 0x1da0c2ca0f122902461628090830724ec499893918b6202c50f8c950cae248415f800683030db4029417f91ca118447340f188c603c20bec0db187d05ee21183d282ef278409a89930bcd05be070851d1c3a1522070c6f708de038446041678a36118c33387e50d861c120b1c29b0362020209ac46313c21ba423e813517a90576115882082ab2844418405180a20c1c1e4898e82a704bc705891e829b17fc4668707083217b43b780db06b6127a0a5c3eb09d5052616d81488003165c1b38369150615ec0dc8001035a12420a4c43f0c5104f629a80dd1431004600886088277263c341812505b904e64f381068007000c1ac86d8824f073c2c74027824a009c249848d019212ba091c1530296009c249411d919e30e446e411b8cb61f9452c8ae91262253c1c185291749029e053848e820f316c34c851b1289009e013885507a1029e13980a7091903d628b851b129d03ce4ff8c391289028629980a080bf0674252805e810b05b463e407d8afe10bc1bd850919c101de4ff83c300ee27a418188050d3a28d428a83d3061a039203bc023010a1a74402807d13fe0f0c347847300ee03cc41b85e5024a22aa079c69d0c9211c434f85c51bbe259c41e88431482164464a8a2f15a6090c3f687e50fde061409f826114e2264458083450566240c2c886031c3a0aac05d842b01ea2d341d083e506dd02164ff8521010a039666c8c1f128d02161e18a5480fb27fc1e1868f07a21a74037880480ef0c544ff83c30a2a1a744028ccf070e1094085898e80df04944c7403d88c613343c9402f89a61ce2009c5f9017a1dc2003c03d000e01f4184803d00ee182c03b85f901ca004c0798d25005e095401e827711e2001c03e8085102e023c33287630d32202450185450b520ed408386a512ea015c33c891b05ca01ba083c19104ee190c6c981e507f606040bc813a80ef004c07280f304aa00f40038085020e205c332808f12c2252c4788279084225d4461893d048e01da083c03d000e2852072c03d000e01f41848107000e03cc009892d0c961914692896104aa252c01e88f1108a01f404285f90d32202c4048a5d140612745af80db0c16205c07285790052005c17187d4820f004c01e800718ea1a944ba80f304ee18f454f8107125a192c6928961005e09544a588f1108a02142de88170af215dc11c8a5d093a308402283d3004e08ec20f817a820f132c3258645002603cc4b0802f04aa252c01e8277000e01f407680850afe16044448367038a364c02d86a5079e25d40d9866f186903ce0178013129600f4003807d0566067456c828d133a0b9413f800f12ea03cc2658275067608cc11681b311262af43c487fd0cfa023c2e083330b0503ce01e80070d5231d4009803d056601f4146819d005e267413f897511e203cc644891b022e2024675800f062a1aa40038ad904aa17e412e86a1001214540bc8bbd112a04ea079c6a9069a0c641688386805f004c03e8007007a00bc072c9750d4a09dc63a857f02ba076c0f6819f19d900be01e861b010a004c03e80ed04aa039448d80f3023625844a5852b08d221140838a5d005e202450186e905320af208dc03d0026001c11440f38026039448d807d010a23c413c803d0cc209544a5846904ee03b415986bd020e26740798386820f202c4a5852b0cc22584267899f031d0396009894b010a23c412a80c18a56021e08b880901c901be1948df280af045c546403d802625dc02b803d002601f415980911a49015e02b803d00fa0acc0484057807a008c00989611296015c4ba896f001e23c403e80ed010a06cc23084dd0cde11f46c4828f15c219ec530804a80b32fb4083405780ae27a4009807d000e00f40378961071e25bc47880ed010a0acc6cf802300b606cc12a8133032e1a3c26583c902aa199c28d8b7501a6252c61b87bf14ba012c698405780b2015c45d803c80df1a9c0378da91986113c4f4403d8026001c03e803d010e25843538a6900dd021e009803d000e030449e87c5007a004c06080871279030612a801312de00f44968007010a03ac06080bf87920e8c05f41078406340c1c383c505bd03ae333851b08c6133456687b50f661ec43c486e913b211ec25a8abb0d3201c41b5836908261fd2060c03d000e030401e847304aa004c0038085102e1dc42bf8083199e1a3c199880912360b944e98026818311cc0608a5513d20c3c1868bc51705030618180bd188e18541c382a0808f137c26d82fb073e1d5201ec013000e01f412a8047007a17e43b880678b7a15fc199810d085e2f3201ec04704aa004c4ba800f125a25bc4788845000e01f404282b300ce132c01e80c1021a06cc27384d309ca0e6c075810f020e1a6a075c07d000e04340d9801312ea003c4788845010a0acc404880f022e246c07480eb102e14544a58405103d041e4ba84d309ce003c4b78845062a0c6c19083231236041c28a8699101220345018b0b156a1cec074808f0c4d0436252848f085e1bca083c4cb033a211409380eb09a6136449e839b08de12940f08407175a15b2075c11d112a0f4a060c19d12ea003c1598b7f0ba21ff43ff87f714ba2c2c4ec86990d36159c28a8315054e246c060862704c20414149834508ba015c08340c188620e542b68139093e252a01ec067099601f4023819d04aa004c4ba800f125a) (ReplayFast.packedGroup 6 0x11c32b87e514b21fb458587e70dca250401b82c5007a00e44b6890b04f225944b9884d00ee0e3c6cf8041117605c4233899b19ea253c4418bb90266065c34780350b8a027c03d806f123e04bc0a9832b08d6096c0a6834504c2189c218843b13da024c127406f821610940374077800e000447a8795008e195c3f28a590fce27844a0803d006e00e44b6890b12ca25cc4988591129e220c5dc8d9700ee10bc2c084670372351434740778b22001c32b87ef160203b42e285f506a2077c23385ff015210ac28a8a4e808f00dc162803d00021e544b289730786008c4988591087a01f42e2898f04860c440cb80c904c2208c249810506ea022a01ec03701da000401c896d11ea242c003879512e600f4335827912ca21344a084630136133432b80b10fce1f943f789e104a6096c375899114b22c042f68267018a05ba01ec0010f2a25944b980390046242c4b6803701da001c4988c950fde2c043f28a590b2201f44a780f5023617142348a4f16660d4429185ff085500de00088f511ba2a643f38a2913c2242c01e894116b606e446e88f5128202d42c28367006d00f601e803900460f0c000879500fa263c257802707bd00f600088dd0f2a00044b288f51532242c3f28a590b1a253a01cc0390bbe000447a890b04f2001c3ca896510ce250432b87e7145200f40238d9f013a04d2023c05910ce363a01ec6570fce278401e40398002242c47a88dd15321f9c4f08a2901ca219c4a0400194f20002019c579049d000601c8001006603b43ca800700ee011c4af88ef127624144b386650cae1f9c3f287ef145227644c88b0102620234028813912be24144cf80ed199e02fc4c78877026610ac66c8548811b24144cf89191aaa0c6c2b5808c817f23bc482827912be21040038671058e0c0c667898f032e04940ac80ad059a064414a404780ee001c05f804713ce348c29088fd128e214c4884047800200cc0238d9f08ce01041628077000e0c0c0288ccf131e195c0cb81250fce1f9471281591452276405680f3120623b452481b903de07ac19b8b71053d011e03b80070072000401987950cae1f944ec80471a46145405484670bea10ba054c2c507a20f4c19683331ba2065c25580a90211011e0008051008e04e62338681085d011e01c803b06060b1c00386570fca27643f389e102ba02fc03b8001006619c466785c5131e03cc0998197024a240c47689291086056413c859106a2090c05680a50c06088439d804706d6120a05fc077000e0004019879512ba02fc6cf84670b261f944ec8185199e03ce0288c1f062a04ea05fc79511d6240413c8077110e257441c80070002249c0af85910fce1fb43f28a29161627645968185183e066405f8cce80ef000401c80770065027617289e905220ddc04e407780ee367c079413588ce295203bc0591b1d00e6011800110ce1e5401c800713ce01da01cc3c3199e009c4c740018f2a00e4000895f127604d44b384cd08c6146c47788410cce001c48286570e9e09e43f386c304b6094c0bb41358f2a00044af8039127613342cb8167000e195a000c001007200cc003813501da199c28d813f0082195c0c187e50e3a276455d8946826b001c09c80018bbe00cc1628039000e000409a8d9f00822c642bf81711176128c1b88a55032e295c2658e2501e2002432b8bed0fca227410641358002146c00385df0072199c32b87e513b21a642fc88950b79000600385df007200cc3ca89370002367c2bf817106ce295426586d1128900063ca88eb120209e401c8937000e199c493815f0b221f9c3f28c6715d227644c8886d182e11bc20c83c71436363c37c89e11452118c2ef8667058e333c265813508f614ac00040398066052c3ca895f012a146c4338007120a195c3a787e51232276401c415f85fa249a0a5c0070296146c43380230cce00cc076813f8a32180c3008ddf0b2228bc5818cd102be04fc215414b800e219c09cc6670f2a221c09c410785762f1a079c467020d00ce3ca8033120a235c15c80f30cae1f9452c882e81cb02d44fe8b5b05ca0392079ca7901e5039652a81b90996144c54140339c3e1e54338800702ba00cc07986570fce1f944f08a290a8a27640a581870a36148429385251abe31c44a388cf1266039419088530cca17ec05a89fd16b60f8c1e382250e2a1df402381bb090615e40d283530b65052e00386570fce28a44f0815d12022fac469888711d625145068937027202d44fe8b5b15721e1c112814a81e700cc3ca8007004612bc32b87e513b201dc01cc0230f2a01f42fa898f0be6315c01c8027177603ca019c795000e062432b87e70fca1ba44ec88670bbe10bc019805908ce363c083c17114a900ce2ef86670a36041c07885f90b7a1e3c1da89e9006612d20ccc5c5131e1894099824113861cea037c30307a201bc3474187800e195c3f78b010fca26444ec87e71452348c1df8187007506263ca890111a623ac0c48a290fce2a620c4c5df00fa365441f8936812b02544a440718cce13344cf8071143604d20a0c66900a620cc140831b0281061e0ae80070ce22aec48188d511da09e43b6886b15a206241128047030d0646112804683170ce41e8812b001101660c583c90746262c02d820300b1062e181868f106e042c19a85b9070e2d9a03bc7951a4606146af8d210636)) (q (ReplayFast.packedGroup 6 0x4c40f4871b07c601ce297813a80db1fe419e84d7015100c641c80e511d6186c018893709a6118c32b807713f500c641c88eb0c36008c49389010cae09e43f387e513b2264452c813103d2251403d8469032205f40e481fd0fb5007e00b896511d6007c07286570fce24dc50181b30fca26444ec8839017a25744808029128a2cec098803c803f005c01183dd01ca23ac13b8c0501460f3c32b87e7022e009c48a40178c36005c09f80c900da146c01880f3099a195c0b387e5003e276416381a3018500c600b80c900da146c32b87e513b2264452c89ff027617e418a83dd04ee30140d18c8901160b14018406d802e042403986570fca29644c889d90fce03cc064813f017a04ac02c813104f202fc0ec806d03920404069c1fd081501ce00b80c90cae1f944ec802307ba09dc60280a3079e016405f856b004e027200bc0730cae1f9c3f289e11406264452c80171282074c47a82af05c202a407b82f102c225b42e5890b109a220c4a78bb9010707f40e4874c802f195c13b8083017a005c01d815d00c6251c47e80df11cd005e32b87e71406034c470840f002d034e3f38a29139a034a05ec60b0bae02f40b1885c80e709dc1ee8c050cae1f9c3f28a031322082c47a82af1216045c48f8c8904362dac2e28af916322ddc0b98073062a1c5c6bf421b80460f3c013420b8cae04cc0118083079e028c01380178cae1f944ec87e71406057406988e111be23b435b856701aa005c3c140d38fce045c47b80df122d028e30580d28133186c051880b10121e2465f80988147146c26e813b014617e410587b2842f03cc08b890e821f243c04e80631221037e3f387e5140627641718029002e043c19e40d38bae037a02fc27904ee042c08b831b0e7a0aa415589b10396034c46c8043094a017c6b18b731955053619d82d707da284c0048387115d04e630084410251044e38d83e3064204e2087c14d043604ec09c85250225003e007810e8203003c0804215801e21b2017c00f005d000e00780028097003c0254213801e0f52027c00f009d028e00780a2819f003c0674211801e0b02107c00f04d908360078aa28417003c20d40018002084a0abc00f02ad08260078cd08263003c0984207801e1b0a101c00f132d07fe000871883fb003c12d41f7801e0f5a0f1c00f03c507d6007892a831f003c0c741f1801e2b820f7c00f0539002e000800a8253003c09441ed801e355a0f5c00f17f907a60078a0483cf003c53241e5801e19620f0c00f117d077e00789ee83bb003c3a841478002051a0edc00f041d07660008cf883a700043a441c9801e11aa0e3c00f156907160078e088387000468041c180020b0a0dec0011b0106ee00788c2836b003c55341b3801e328a0d8c00119b506be0008d2a834b003c28741a3800234120d0c0011a25067e007889a80db00040364199801e30020c8c00f130d062e0078c1a8313003c60b4187801e30aa0c2c00f16fd060e00781fc81f7003c07d4177801e21ca0b8c00f10c905be0078a1c82bf003c3b24159801e1af20a9c00f16610536007899e8297003c5974143800217da09fc001109104ee00786988273003c34d4135801e12da097c00f097504ae000896a821700044ba4109800223ca07ac00111b503ce000893e81d700044b840e58002258a064c00112f10316000892e817f00044a640ab801e0b2a054c00f0ced029e00785a8814b003c33c409f801e19f204ec0011239026e19d809b03160c341048df081370cec1e940838a36020a04bc00f0b9e135c14e40938a562bda046c0ab065d022e000894d1212236c1618d3d0fad01760008909058601741544083801e1fbc58087e513b21f9c5018b6b099e17140514011801e29644ec84690a56316c4c38a65041e004203ec417002100d60cd803480f7003c52c89d908d230e462d8a651842093400840778fce02d404c4071801e30b2037c00112ea258426e8d251356252a02cc0011211014600782f309ce02dc5ab4047801e0bcc2e98143014900f600786570fca29644ec8a65034d00e632b815d01321f9a01ac3010071009609582d717e209d2007c001001d007e28d86670cae1f944ec86990c0a083c4ff87e70dd21334231809b13322f5425a86c304b6025c1dc87da8003000412880010bd229f43528277007a28f440d4001800225dc000801f004a25a44838e1f11e2001c3ca82790cca00044a5893d08c221144b789611a4a2e4c631880b101227643b280dd01b6036443986e504b620ec26684db09be2364056824f123600d414340258002007c49e894b12de19c401285df12c234942bf8b19120e011c4458dd901a623641d4892d18da03ac02c401f8002219c011808f12d21dc470f890711e2001c13c80510f2a252c29584690cca24b44b78961172610f400f80fb1016203440780d90e7e29745858b010c4e2ccc5b483b680a300044338969004624b470f8007120e1dc4047896f0f2a0f0c03e89610106263c21e880b101a009c39f8b0b1236029c0298627095e072c13082c5019220640f340418cce0102023c001127a34944b0894b12de1e4452e880b0ad6246c0388058808314ac0e4403d8d4a17a40ed884680730e1c1a540378f0a1e344c886c700a62d6c0e581b90085000653c8000806b0144181898f0d02065c09281588003001c00088f50f2a) (ReplayFast.packedGroup 6 0xa8a00fc0170cae1f944ec87e71452280c0058023003e00ec00d807b12be24044a28043193a040203dc0170cae1f9c514801b0016008c00f803b0fca26444ec8a0313c2009403184dd0086067c47e82071326038203ccc9d03d206141718077833e11bc6bb839a80db2ba404b822e80d3061402181c700cb02ec007405f920223e421e82110446040a02ec5d10c4a0884052405b8a5a03743f9401d964a09a4052401b8036007452488248073209401c8043830a071c0d9839a807305b43ad87ab018e0c92004c2d707da002201bc3c108321c44367818d19190056162819d01d2178c5fa82750602005201ac535063e030a017c2f1014a089c40940258fca276400b81af19b2080a007c39b0e76003c314402189a602a43fb86e30269005e0038016803f1f9c08b810f1229005e010801f01e20094064897711ea253c4a0890b09a6005c00288dd1b4a24c406c814f152a1e3424f86dd072e041a012c025058e007c010861b002e000c08588f111b224f44a580cd120d000e07880530cae057429587e70fca1ba44ec8a59032200440f38c3903b630fc5d380030eba034c2374017804a00dc00b402d80ee01b2012c01f0042186c017802d006a0092016c02d021500d64e580f10cae014c3f387e50a560044501803513220eac5828030805f005c01786a91396008400f80f1012222f44ce82e5062a00e406488f5129e2504485891f12da24c426981170e7a1f8c0e5804303720a4439887370e8e35c43628d4b03e601ea01cc99d062a00bc01c810b127a252c04788b08073024407680f10c36195c3f3803500720174084405381e2252c05f88e7119e24cc26982ce806b085c47240258192009447a402d923623c446c87bb1279007e00b802d0196007a019c8f706aa237a00fc017005a00cc0ad86a900460f746028133003e23c40298976803f195c3f387e5132200c400f86570fca264401889d90fce280c0ae89cb002e00bc3548021006a17e463a85c51c46060c1728d6911721c6c18a806d023a26c406a8910806b02bc62d8567122100ce35483dd094a22f45e18c04806303240d181c2805b008c00b8021005a1d8c35483dd04ee301463a86410a06066c2e2844d00120fd401a81d1161a272c7138043040a0dfc0dc8493015a314c18a80310065014e48d894b00be241a019c1d703fd00c63f387e51452264452c8a8f1bc22e9c473402d8ec61aa437a81fb1bf9009e5b0813a804b247c46e87bb1281008600b8025004223c40858017123609ec175806902b600b4496802709960cec49e894b10fe118405880b70216246c175827b108a00bc0478969013e1ff43fb878902ee05643a38ca10065009e00b806906f200c403c801700d20de401780268063008400b88f100d200b44bb819300620de408588f11236045c39e86a90ab2241c22980530396019431783d107a6047c0bc83330516016a032c17b0b1d00b6085891b05d609ec011894b127a00b4265878b00c900b60118379005a01e63548195095901a601088f11236005c034807906ca291c13740798042042c47881170e7a25dc03c88d9120e04844a540798042042c47881170f221cf44bb80170062252c49e8461120e014c0e58e2706fe108c03c849a80d3042c48d81170e7a25dc4a589070242019601688d88043005c012802080c30f441e981251c050096030832900490186354876300c2066c03240618d521d8c0308065948e18e431d845314610186354836506020b4409b40378d52018464488bc8043008406488f506aa247a010c0170042239c470802f11da00dc46286570fca264409088de806f239c0848821006223940bf865701aa1c4c3f387e513c2280c4ec8a5903ba07b40f381a70d62181c22f4021802e15040178021027e02fc04e806501e601a4062808101ea01640d18037114606f40d082e905ce0dac2754081804202fc017809d00ca03cc03481d900b901ee55c8abd06d605d202ec0c5013a09ec017812b017e04fc35488bd00b2068c172812d00f61cf43c8805d106630840e580dd008606e458787310e8e35c42bb857905b101ee13d8a290dca07240fe8b0f015617c410c8e1080d31aa422a802d01ea01640d188a6805b11543548a7f005a0de41b282750ec61762032c0bf0d520f7419d803101ea301402c819b02420b443a086d7004e14541bc87d70ec63804004402786761aa41ee8c0503360b4413b812307a20f4c1a5811f02222a6a010c9f7004e00bc4f08a03022e085c0aa81b3122e337c48880210052195c19e803d0fca019403489d9022623da013c9f7067628a408b89cd0cae272c01388f680630cec3548bbd03f60de413740278fca2764488814b14b22644011890d005e245c1ee86a904ee301401381330336232467b884b055a02840e5811316f61fe4351402f8536175c6d380810b01009e0fd810c803f247c08b88f4802f005c013893d003e25844bb88f1108a042c13b890704f200bc2eb8098805f118c28d810b12d2023c4db802f0b4a0b4a013c017003e25dc01189610a3623c40858277120e09e44a580a312d2023c0f089b6803f005c00f89770216258449e84dd11e202f404787230ffa20043c48b01120e252c13c81bb0d820e44627401f802e25dc01183dd11e2042c13b8c0501460f3c4838d25010e009c48d4017802e2594018801e80ef))) (q (q (ReplayFast.packedGroup 6 0x3642c880b3159223040e5800f0016035c04b811b045d003e4a788831282328404284150092041a005c9730b2221342a08473029a33cc4b681ef0d5a0f9c59683eb0bf22de41cc40038022005c00580030046057432b87e514b2003c00d859111f2232c0498922801f252446b80931209000e005805301e2057432b83550a5600943f387e5000600ec50189d914b2064402181db03ce11ba005c001003a00640ae86570fce1f9450189d9005200bc10a800f029a002c01d80430201003e32b87e5132227640f482790fce280c0c2854514520d540ae8017001e164446589231252377c06c884b016607d42e38abb15fe07dc56481ab03f1003e32b87e513b208544c881e90fce280c0c287ed161628a40ae801703be003c01985cf0872188c09c824280670e6c02e400f842a005c4948ddf0b8e2bfc00783e70aa100be00e8001003200a432b87e7140606143f2899113b21fb458589e102ba005c47e88f9118e1644017803b1ade010c0e381b3153a00f402e84cb04760022017c5910a8211cc0a68cff120607bc0c185fb165a0512014c6570fce280c0c287e514b226444ec87ed161628a41aa815d139600cc48688c9122233dc0f581891096164424b80b3159201ac23781cb0e5e0e6c5bd812905b50066000801d0a820e3c011815d0cae1f9c3f287ef140627645108185004a00ec02181c703661c3400c80711b8a231c02f88ce804b0d54019890f19ee337c0a8401d8002005c420894911ae195c1aa87e70fca24645018a290a8a27644c88a59120a09e406c81e9109604c4059802f1592072c5bd813b0a661064035846f139e1ca41cd81cd048a1c4c0d6893b02e205344b34011802e00040488011104223bc47a88e711be238c64a85910fce1f9424b86e913b2296410a814b078e1df400e809700fe311461c817d0019007600b801111de000404888df11ea238c4738c950fca276410a849702960f043848419139e26443f68b0b0fce1b9450189e10b22208400f814102fe23944708ca103da00541f98038802300040488017002225cc42689311216253c2c88279192a011c3f387ed0fca280c37481171616264452c8185123e009423480970236079400e839b009a0cf43be870300b611bc125824916d2036c3128d29022a19d45a8812e804b27840488931129e213400f8015110600ec4b68ca103aa020a008c00101220044014806300d200ec0ae86570036164401288f880d3000404882c5033a005c252833f00ca00b42658bcd085e360c2e2831503de298c2c88dde805b0194252802c80cb03bc2368bcd0bc610ba00dc6550036025c3f387e511fa280c4ec8a5908d2061410680af03ce0e6c05d406380ca164400d882500c5019647c892301822432031c655003601fc47b4029802200040488017003e0d540ae86570fce1fb43f28a0314522c2c4ec8991005200ec0c28043036600540e3805d0b2223e4491805f842a040202ec72d025201740f4821500c9017667f80b9120500a6486859100bd007e162833b08da041413886f48023005c42089490cae1f9c3f28a0313b22644482805d002200a400f405d802e195c3f289d913220d5448c890502621f9c50189e112922104000801512ce00a402e893b19c607b401e405d894a0cec016c46d091a04340e781bf04020dec0a1401b84f2195402387e70fca280c51489d91322061400d802c8073085402e800e8017195c3f38a03030a1fbc51087e513b228a40ae80010a82002c2c888f91196248445082790166010c0e3870d003201c407f400b8cae1f9c08b87e5132227643f68b0b1452280c02f803b008606cc00581e9042a01a2005c6570fca27643f38a0303661c3403887ab022e1fbc51088c7016a03e4005803902d605bc29b405f91ee243c0f4821503be01a2016c21503d201b2012c7e70fca280c4ec899100862c1410a81e90c3a01cc237401f841a00b2005c70d0caa1fbc51087e513b201c40d2820901f205a405d4001800e007c02c801701d60394084800b017e06c432b87e50fde27644c88a590f722c040cf8215027610642fc876f000203145278b33009603b40454001817e0e3c01180f300020d6c0e2401f800e005c00586570fce1fb43f287ef143e280c58589d91602007c41088eb11de0224473815303b6018c472802311c61644527818700ee174405282211559007e00b86570fde28843f2899113b21f9c5148a030016007c40e802512be24044698945030a09e464e81e903ea02cc1e0846f0e22010c1cd8071126e173c625802315f602b42578dea804b005c32b87ef144220743f2899113b21f9c501800b004a008c03a8185033e017c03c87ef16021f944ec8d5f11f2076c35f4075802e195c3f78a21103a1f9452c899113b2241446b8cd9129209e40f581e901be1f5c03e813a804b1f9452c899113b21f9c501801700160094417405f9196233c2908156804b01e447e806311f5007e07680170cae1f9c3f2899113b21fb45858a291406002c00f801b004a257c4808927128a061413c8c9d03d216440fa804700d611bc397839b0252173c03a4025802e195c3f38a290016006c076801f0fca26444ec8a03004a01e43f289d90fda2c2c47c859100bd009600b8657001603b43f38a29022e006c3f289d9143e2414012891919b225240a580df012a063c4b384cb01de) (ReplayFast.packedGroup 5 0xe3c04888d9016a03640c582f1001e14d4299800510161bf439f88c1006d0016422810b042a044c00287c10b29003e5c884e5042500362a0800108e6008c00f833b001a14541e980610846109c1e5812701a1003646c8907002e1dc44b4810b04ae25bc478884515762e440f1880b10120bc452e8545028a097c1f0864b014d002e000897711e2042c48d8057120d0026001800d0016322400480e3011a0e1c21a4009801632242f18bf504ea0494004400d8002252c00b897712de23c4085891b04f6045c39e8809006a2eac0fa806b07821c843848907010e20cc0c08141092a05643a5400b869a178418680e301cd00266b98008800b01ac237872f008609943ff8b0b0291000e00089610216000c49e84dd002e25dc4b788f1108a252c692890704f201bc107805102be0c84191804b009e07c41788684800700044b0801712de008c496843d12ee23c4422810b12963494483827900062ac44058809101e1cfc52e8a0316020b8c0c2854d086e38743e480d90142230435f4003800223c400b8d25021625dc4b0894b120e021c48d8023125a25bc2fc877101de1e3c644800311b212bc06c8005159a1ed43d8873f14ba321436f8ac8800b1dc408584cb099e123c4dc801316ee2fd2001c00111e2005c0858977010e246c4b7843d108a03b40018acd009e1ecc3d88a0313b20b8c02540038ee2042c26584cf00262fd40cb82888003001c00180c9002e03ac084813f0002016413c80bf000a03cc32b8199027a1f9c3f28a290dd227644c88a5903ba0854237806b0e3e1c840c0809d001604ac0078091002a031461d817d0b2206dc006400f828e07040d481cc801709e40e485790bda07346d94005800602fc000801701d6032402c8023018a32543f289d914b200140498c39188a03d40d180650255001600b800301d602fc01180c5192a1f94064849702122644000805913b207a410a806b0e4211bc38f8a590fce151400f80f5006207040e180d9029a072c0e68b7b070204ac0d681ab0369000e00380170022000c41088ef11ea239c46286570fca276452c81f5000a30ec295807f01ae024c0ed875c800b005c47788e7118a195c3f289d903ea1fbc5108a5913221f9c2a28a0313c22084000854111be08540a580d9024201ac20c83c711c21c843be800511c60e0401589b1055a0c540e581cd16f606b40d58af5033206d428a88e5013623b2002c01711de08540fa814b07c61c2c36580d9071e008c01f88e501fa07b403840038022005c000800312e62374426894f0cae1f9c3f687e50fde27845018a29022e2c2c538899114b228840c2891f000a242c6f0893104f2)) (q (ReplayFast.packedGroup 3 0x134c0138b45157a17141c88393019d00364a5852b08d20b1c00b896f11e2042c2fc87710c06180400680670b8a019449e8021116228dc0b28673017500364a5852b08d209e446c80d904be1cd4020879706461d0c0358ac90e420db2005c10b0046024449e80cd11b10026002800112ee23c423b810a800b00044a58003002e25dc004877100160b1c4b4810b04ae25bc4788845120e09e4006893d08c20144002892d01f6003c29a8011042a0c84405880914c61cfc52e8177140607f427281850e9900462308279108a042c2378a1b008604643fe880302ee05642bc804500a900160858279127a01444a58541108a) (q (ReplayFast.packedGroup 1 0x241c4a584690a56002c496800d18b6202c4048a5d1406097c46c800f127a00b403284cb15fe25a2007c2c508d209e462d880b02b229743c4852b0216) (ReplayFast.packedGroup 0 0x70f8007001200140018017000225dc4b788f10216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368195 : (runProg 6 (evenMask 217) (s2368195,get4 s2368195 0) p2368195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h58 h64 h84 h89 h96 h114 h115 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u91 := (R u123 (R u121 (R u115 Z3040 115) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368195 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R u70 Z1950 70),Z2814⟩,⟨⟨Z315,(R Z3973 u124 124),Z315,Z315⟩,(R u57 Z1229 57),(R Z2142 u58 58),Z3198⟩,⟨⟨Z562,(R Z4069 u91 91),Z562,Z562⟩,(R u96 Z1510 96),Z2367,Z3439⟩,⟨(R u71 Z732 71),Z1748,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3907,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1071 6),(R u71 Z1994 71),Z2865⟩,⟨⟨(R u1 Z386 1),Z3993,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2195 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z612,Z4102,Z612,Z612⟩,Z1552,Z2388,Z3505⟩,⟨Z792,(R Z1825 u44 44),Z2707,Z3742⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3931,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1118 7),Z2034,(R Z2910 u116 116)⟩,⟨⟨Z451,(R Z4013 u127 127),Z451,Z451⟩,(R u96 Z1413 96),(R (R Z2323 u105 105) u125 125),Z3331⟩,⟨⟨(R u6 Z650 6),(R Z4122 u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1629 96),Z2435,Z3578⟩,⟨(R u114 Z878 114),Z1880,(R (R Z2751 u113 113) u125 125),Z3793⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3950 u91 91),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,(R (R Z1479 u89 89) u125 125),Z2343,Z3385⟩,⟨⟨(R u7 Z695 7),(R Z4144 u124 124),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1673 65),Z2477,Z3613⟩,⟨(R u84 Z989 84),(R u6 Z1914 6),(R u114 Z2785 114),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,(R u7 Z1965 7),(R Z2829 u51 51)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3977 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1274,Z2158,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z576,(R Z4075 u91 91),Z576,Z576⟩,(R u96 Z1518 96),Z2372,Z3446⟩,⟨Z752,(R u115 Z1775 115),(R u123 (R u115 Z2637 115) 123),Z3710⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u6 Z1077 6),(R u71 Z2002 71),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3997,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1344 u59 59),Z2267,(R u96 Z3310 96)⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,(R u96 Z1563 96),Z2393,Z3524⟩,⟨(R u1 Z802 1),Z1836,Z2721,Z3750⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3935,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1127 7),Z2042,(R u57 Z2925 57)⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,Z1440,(R (R Z2328 u105 105) u125 125),Z3341⟩,⟨⟨(R u70 Z664 70),(R Z4128 u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1636 96),(R (R Z2458 u44 44) u64 64),Z3591⟩,⟨(R u114 Z889 114),Z1886,Z2756,Z3823⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3957,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 Z1191 96),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z4054,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1487,Z2351,Z3401⟩,⟨⟨(R u7 Z703 7),(R Z4159 u124 124),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1695,Z2481,Z3635⟩,⟨(R (R u84 Z1000 84) u116 116),(R u6 Z1921 6),(R u114 Z2790 114),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1055 u69 69),(R u7 Z1973 7),(R u115 Z2838 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),(R (R Z2167 u105 105) u122 122),(R Z3210 u122 122)⟩,⟨⟨Z590,(R Z4080 u107 107),Z590,Z590⟩,(R u96 Z1523 96),Z2380,Z3472⟩,⟨(R u96 Z771 96),Z1800,Z2664,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3919 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),Z2011,Z2889⟩,⟨⟨Z431,Z4005,Z431,Z431⟩,(R Z1348 u59 59),Z2276,Z3319⟩,⟨⟨(R Z628 u69 69),(R Z4112 u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1618 96),Z2398,Z3563⟩,⟨(R u65 Z821 65),(R Z1850 u116 116),Z2725,Z3758⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3940,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),Z2049,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,Z1454,Z2334,Z3372⟩,⟨⟨(R u70 Z674 70),Z4132,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1644 1),Z2462,Z3598⟩,⟨(R u115 (R u84 Z931 84) 115),Z1895,Z2768,Z3827⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3961,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 (R u84 Z1200 84) 96),(R u57 Z2083 57),Z3158⟩,⟨⟨Z529,(R Z4060 u124 124),Z529,Z529⟩,Z1499,Z2358,Z3415⟩,⟨⟨(R u71 Z717 71),Z4163,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u114 Z1722 114),Z2485,Z3651⟩,⟨Z1004,(R u70 Z1935 70),Z2794,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3901,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R u7 Z1978 7),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z376 1),Z3987,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1295 u58 58),Z2188,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z604 u5 5),Z4086,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1546,Z2384,Z3491⟩,⟨Z778,(R Z1820 u44 44),Z2701,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3923,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z2023,(R Z2906 u116 116)⟩,⟨⟨Z442,(R Z4009 u124 124),Z442,Z442⟩,Z1385,Z2300,Z3323⟩,⟨⟨(R u6 Z642 6),Z4118,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1625 96),Z2410,Z3570⟩,⟨Z845,Z1869,Z2736,Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3944,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z2060,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z484,(R Z4029 u124 124),Z484,Z484⟩,(R Z1475 u89 89),Z2339,Z3378⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,(R u1 Z1653 1),Z2471,Z3606⟩,⟨(R u84 Z980 84),(R Z1904 u69 69),Z2781,Z3833⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3969,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),Z2135,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z550 u44 44),(R Z4065 u91 91),(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1504 u32 32),Z2362,Z3425⟩,⟨⟨(R u71 Z726 71),(R Z4167 u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u114 Z1733 114),(R u57 Z2506 57),Z3661⟩,⟨(R Z1025 u5 5),(R u70 Z1944 70),Z2806,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,(R u70 Z1951 70),Z2815⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3974 u124 124),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1231 57),(R (R Z2143 u44 44) u58 58),Z3199⟩,⟨⟨Z563,(R Z4072 u91 91),Z563,Z563⟩,(R u96 Z1511 96),Z2368,Z3441⟩,⟨Z735,Z1751,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1073 6),(R u71 Z1997 71),(R Z2880 u64 64)⟩,⟨⟨Z391,Z3994,Z391,Z391⟩,(R (R Z1320 u89 89) u122 122),Z2260,Z3304⟩,⟨⟨Z613,(R Z4103 u107 107),Z613,Z613⟩,Z1553,Z2389,Z3517⟩,⟨(R u1 Z795 1),Z1826,Z2710,Z3743⟩⟩,⟨⟨⟨Z189,Z3932,Z189,Z189⟩,(R u7 Z1120 7),Z2038,(R Z2911 u116 116)⟩,⟨⟨Z453,(R Z4014 u127 127),Z453,Z453⟩,(R u84 Z1415 84),(R Z2324 u105 105),Z3333⟩,⟨⟨(R u6 Z651 6),(R Z4123 u107 107),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1633 96),Z2437,Z3579⟩,⟨(R u84 Z882 84),Z1881,(R (R Z2752 u113 113) u125 125),Z3803⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3951,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1167,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨Z501,Z4051,Z501,Z501⟩,(R (R Z1480 u89 89) u125 125),Z2345,Z3386⟩,⟨⟨(R u7 Z697 7),Z4145,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u65 Z1679 65),Z2478,Z3620⟩,⟨(R u84 Z991 84),(R u6 Z1915 6),(R u114 Z2786 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R u7 Z1967 7),(R u115 Z2833 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3978 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1275,Z2161,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z578,(R (R Z4076 u91 91) u127 127),Z578,Z578⟩,(R u96 Z1519 96),Z2374,Z3469⟩,⟨(R Z760 u32 32),(R u115 Z1778 115),(R u123 (R u115 Z2638 115) 123),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3912,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),(R u71 Z2003 71),(R Z2885 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3998,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1345 u59 59),(R (R Z2270 u107 107) u124 124),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z622,Z4109,Z622,Z622⟩,(R (R Z1586 u91 91) u127 127),Z2394,Z3545⟩,⟨(R u1 Z804 1),(R Z1846 u116 116),Z2722,Z3752⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3936,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),Z2043,(R u57 Z2926 57)⟩,⟨⟨Z463,Z4020,Z463,Z463⟩,Z1450,Z2329,Z3351⟩,⟨⟨(R u70 Z667 70),(R (R Z4129 u107 107) u124 124),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1637 96),(R Z2459 u64 64),Z3593⟩,⟨Z898,Z1889,Z2761,Z3824⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3958,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 (R u84 Z1194 84) 96),(R u57 Z2078 57),(R u57 Z3122 57)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4055,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1488,Z2353,Z3408⟩,⟨⟨(R u7 Z704 7),Z4160,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1704,Z2482,Z3641⟩,⟨(R (R u84 Z1001 84) u116 116),(R u6 Z1923 6),(R u114 Z2791 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1056 u69 69),(R u7 Z1974 7),(R u115 Z2839 115)⟩,⟨⟨Z368,Z3984,Z368,Z368⟩,(R Z1292 u58 58),(R (R Z2168 u105 105) u122 122),Z3225⟩,⟨⟨Z599,Z4081,Z599,Z599⟩,Z1532,Z2381,Z3473⟩,⟨Z772,Z1802,(R (R (R Z2670 u20 20) u50 50) u51 51),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3920 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1100 70),Z2017,Z2895⟩,⟨⟨Z433,Z4006,Z433,Z433⟩,Z1375,Z2283,Z3320⟩,⟨⟨Z633,(R Z4113 u107 107),Z633,Z633⟩,(R u96 Z1620 96),Z2399,Z3564⟩,⟨(R u65 Z824 65),(R Z1851 u116 116),Z2726,Z3759⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3941,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1148 71),Z2051,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,Z4024,Z474,Z474⟩,Z1456,Z2335,Z3373⟩,⟨⟨(R u70 Z676 70),Z4135,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1647 1),Z2466,Z3599⟩,⟨(R u115 Z937 115),(R Z1900 u69 69),(R Z2776 u50 50),Z3828⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3962,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u84 Z1202 84),Z2117,Z3168⟩,⟨⟨Z530,Z4061,Z530,Z530⟩,Z1500,Z2359,Z3417⟩,⟨⟨(R u71 Z720 71),(R Z4164 u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u114 Z1725 114),Z2486,Z3652⟩,⟨Z1013,(R u70 Z1938 70),(R u114 Z2796 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1065 6),(R u71 Z1988 71),Z2859⟩,⟨⟨(R u1 Z377 1),Z3988,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1316 u89 89),(R (R Z2191 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z607,(R Z4087 u124 124),Z607,Z607⟩,Z1547,Z2385,Z3495⟩,⟨(R u96 Z781 96),(R Z1821 u44 44),Z2703,Z3735⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z1110,Z2025,(R Z2907 u116 116)⟩,⟨⟨Z443,(R Z4010 u124 124),Z443,Z443⟩,Z1391,Z2301,Z3325⟩,⟨⟨(R u6 Z644 6),Z4119,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1626 96),Z2412,Z3572⟩,⟨(R (R Z868 u20 20) u50 50),(R Z1874 u5 5),Z2742,Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3947,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),Z2061,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z490,Z4030,Z490,Z490⟩,(R (R Z1476 u89 89) u125 125),Z2340,Z3380⟩,⟨⟨Z686,(R Z4139 u127 127),Z686,Z686⟩,(R u1 Z1656 1),Z2473,Z3608⟩,⟨(R u84 Z982 84),Z1905,Z2782,Z3835⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3970,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z551 u44 44),(R Z4066 u91 91),(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1505 u32 32),Z2363,Z3427⟩,⟨(R u71 Z727 71),(R u114 Z1736 114),(R (R Z2511 u50 50) u51 51),Z3663⟩,⟨(R Z1027 u5 5),(R u70 Z1946 70),Z2808,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,Z1952,Z2820⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3975,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1232 57),Z2154,Z3200⟩,⟨⟨Z574,(R Z4073 u91 91),Z574,Z574⟩,Z1516,Z2369,Z3443⟩,⟨Z739,Z1757,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3909 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1074 6),(R u71 Z1999 71),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z396 65),(R Z3995 u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1325,Z2262,(R u96 Z3305 96)⟩,⟨⟨Z616,Z4104,Z616,Z616⟩,(R Z1555 u32 32),Z2390,Z3519⟩,⟨(R u1 Z798 1),Z1827,Z2712,Z3746⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3933 u124 124),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),Z2039,(R u57 Z2923 57)⟩,⟨⟨Z454,Z4016,Z454,Z454⟩,(R u96 (R u84 Z1418 84) 96),(R (R Z2325 u105 105) u125 125),Z3337⟩,⟨⟨(R u6 Z653 6),(R Z4124 u107 107),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1634 96),Z2450,Z3583⟩,⟨(R u114 (R u84 Z884 84) 114),Z1883,Z2753,Z3806⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3952,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1184 u20 20) u32 32),(R u57 Z2072 57),(R u57 Z3116 57)⟩,⟨⟨(R Z521 u91 91),Z4052,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1481,Z2346,Z3388⟩,⟨⟨(R u7 Z700 7),(R Z4146 u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1687 u105 105) u113 113),Z2479,Z3632⟩,⟨(R u84 Z998 84),(R u6 Z1918 6),Z2787,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1051 u69 69),(R u7 Z1968 7),Z2835⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3979,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1277,(R (R Z2164 u105 105) u122 122),(R Z3208 u125 125)⟩,⟨⟨Z579,Z4078,Z579,Z579⟩,(R u96 Z1520 96),Z2377,Z3470⟩,⟨(R Z763 u32 32),(R Z1794 u107 107),(R u115 Z2639 115),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3917,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),(R u71 Z2004 71),Z2887⟩,⟨⟨Z421,Z3999,Z421,Z421⟩,(R Z1346 u59 59),(R (R Z2273 u107 107) u124 124),Z3317⟩,⟨⟨Z625,(R Z4110 u124 124),Z625,Z625⟩,(R u96 Z1614 96),Z2395,Z3546⟩,⟨(R u1 Z808 1),(R Z1848 u116 116),Z2723,Z3756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3937 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),Z2045,(R u57 Z2927 57)⟩,⟨⟨Z466,Z4021,Z466,Z466⟩,Z1451,Z2330,Z3352⟩,⟨⟨(R u70 Z668 70),(R Z4130 u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1638 96),(R (R Z2460 u44 44) u64 64),Z3595⟩,⟨(R (R Z921 u20 20) u51 51),Z1890,Z2762,Z3825⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3959 u107 107),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u84 Z1196 84),(R u57 Z2080 57),(R u57 Z3123 57)⟩,⟨⟨Z527,Z4058,Z527,Z527⟩,Z1490,Z2356,Z3410⟩,⟨⟨(R u7 Z706 7),(R Z4161 u127 127),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1716 u50 50),Z2483,Z3642⟩,⟨(R (R u84 Z1002 84) u116 116),(R u6 Z1924 6),(R u114 Z2792 114),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,(R u7 Z1976 7),(R u115 Z2844 115)⟩,⟨⟨(R u1 Z370 1),(R Z3985 u91 91),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1293 u58 58),Z2183,Z3227⟩,⟨⟨(R Z601 u5 5),Z4082,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1534,Z2382,Z3488⟩,⟨(R u96 Z775 96),Z1805,(R (R (R Z2671 u20 20) u50 50) u51 51),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1102 70),Z2019,Z2899⟩,⟨⟨Z437,Z4007,Z437,Z437⟩,Z1378,Z2297,Z3321⟩,⟨⟨(R u6 Z638 6),Z4114,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1621 96),Z2401,Z3566⟩,⟨(R u65 Z830 65),Z1852,Z2729,Z3760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3942,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z2054,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z480,Z4027,Z480,Z480⟩,Z1462,Z2336,Z3375⟩,⟨⟨(R u70 Z677 70),Z4136,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1649 1),Z2467,Z3602⟩,⟨(R u84 Z978 84),(R Z1901 u69 69),(R Z2779 u50 50),Z3829⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3963,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1204 96),Z2122,Z3178⟩,⟨⟨Z532,(R Z4062 u127 127),Z532,Z532⟩,(R Z1502 u32 32),Z2360,Z3422⟩,⟨⟨(R u71 Z721 71),(R Z4165 u124 124),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u114 Z1727 114),Z2487,Z3654⟩,⟨Z1019,(R u70 Z1940 70),(R u114 Z2797 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3903,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1067 6),(R u71 Z1991 71),Z2860⟩,⟨⟨(R u1 Z379 1),Z3991,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1549,Z2386,Z3500⟩,⟨(R u96 Z784 96),(R Z1823 u44 44),Z2704,Z3737⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3929,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1113 7),Z2028,(R Z2908 u116 116)⟩,⟨⟨Z448,Z4011,Z448,Z448⟩,(R (R Z1400 u20 20) u32 32),Z2302,Z3327⟩,⟨⟨(R u6 Z647 6),(R Z4120 u124 124),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1627 96),(R (R Z2433 u107 107) u127 127),Z3574⟩,⟨(R u84 Z873 84),(R Z1875 u5 5),(R (R Z2747 u113 113) u125 125),Z3769⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3948,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),Z2062,(R u57 Z3106 57)⟩,⟨⟨Z493,(R Z4031 u127 127),Z493,Z493⟩,(R (R Z1477 u89 89) u125 125),Z2341,Z3382⟩,⟨⟨(R u7 Z691 7),Z4142,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1659 1),Z2475,Z3610⟩,⟨(R u84 Z983 84),(R u6 Z1909 6),Z2783,Z3837⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3971,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),(R (R Z2140 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R Z552 u44 44),(R (R Z4067 u91 91) u107 107),(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1508 96),Z2365,Z3434⟩,⟨(R u71 Z729 71),Z1741,(R u114 Z2586 114),Z3670⟩,⟨Z1032,(R u70 Z1947 70),Z2809,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1043,Z1958,Z2821⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3976,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,Z2156,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z575,(R (R Z4074 u91 91) u124 124),Z575,Z575⟩,Z1517,Z2371,Z3445⟩,⟨Z746,(R Z1769 u51 51),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3910 u91 91),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1076 6),(R u71 Z2000 71),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z399 65),(R Z3996 u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1328,Z2264,(R u96 Z3306 96)⟩,⟨⟨Z618,Z4105,Z618,Z618⟩,(R u96 Z1562 96),Z2392,Z3521⟩,⟨(R u1 Z800 1),Z1832,Z2713,Z3749⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3934 u124 124),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),Z2040,(R u57 Z2924 57)⟩,⟨⟨Z459,(R Z4017 u91 91),Z459,Z459⟩,Z1428,(R (R Z2327 u105 105) u125 125),Z3339⟩,⟨⟨(R u70 Z661 70),(R Z4127 u107 107),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1635 96),(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨(R u114 (R u84 Z886 84) 114),Z1884,Z2755,Z3817⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3955,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1189 u20 20) u32 32),(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z4053 u107 107),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1486,Z2348,Z3390⟩,⟨⟨(R u7 Z701 7),Z4158,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1693,Z2480,Z3633⟩,⟨(R (R u84 Z999 84) u116 116),(R u6 Z1920 6),Z2788,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),(R u7 Z1971 7),Z2836⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3980,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1281,(R (R Z2166 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z580,Z4079,Z580,Z580⟩,(R u96 Z1522 96),Z2379,Z3471⟩,⟨(R u96 Z768 96),Z1799,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3918,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),Z2005,Z2888⟩,⟨⟨Z424,Z4000,Z424,Z424⟩,(R Z1347 u59 59),(R (R Z2274 u107 107) u124 124),Z3318⟩,⟨⟨(R Z627 u69 69),Z4111,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1615 96),Z2396,Z3550⟩,⟨(R u1 Z811 1),(R Z1849 u116 116),Z2724,Z3757⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3938 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),Z2048,(R u57 Z2928 57)⟩,⟨⟨Z468,(R Z4022 u107 107),Z468,Z468⟩,Z1453,Z2332,Z3353⟩,⟨⟨(R u70 Z670 70),(R (R Z4131 u107 107) u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1639 96),(R (R Z2461 u44 44) u64 64),Z3596⟩,⟨(R u115 (R u84 Z928 84) 115),Z1892,Z2767,Z3826⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3960 u107 107),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1198 96),(R u57 Z2081 57),(R u57 Z3124 57)⟩,⟨⟨Z528,Z4059,Z528,Z528⟩,Z1491,Z2357,Z3412⟩,⟨⟨(R u71 Z714 71),(R Z4162 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1718 u50 50),Z2484,Z3645⟩,⟨(R (R u84 Z1003 84) u116 116),(R u6 Z1925 6),Z2793,Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,(R u6 Z1060 6),(R u7 Z1977 7),(R u115 Z2845 115)⟩,⟨⟨(R u1 Z373 1),(R Z3986 u91 91),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1294 u58 58),Z2185,Z3231⟩,⟨⟨(R Z602 u5 5),Z4085,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1545,Z2383,Z3489⟩,⟨(R u96 Z777 96),Z1809,Z2700,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1103 70),Z2022,Z2900⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,Z1379,Z2299,Z3322⟩,⟨⟨(R u6 Z641 6),Z4115,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1622 96),Z2404,Z3569⟩,⟨(R (R Z840 u89 89) u113 113),Z1860,Z2730,Z3761⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3943,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2059,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z481,Z4028,Z481,Z481⟩,Z1468,Z2337,Z3376⟩,⟨⟨(R u70 Z679 70),(R Z4137 u124 124),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1650 1),Z2468,Z3603⟩,⟨(R u84 Z979 84),(R Z1902 u69 69),(R u114 Z2780 114),Z3830⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3964,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 (R u84 Z1207 84) 96),Z2124,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z538,(R Z4063 u91 91),Z538,Z538⟩,(R Z1503 u32 32),Z2361,Z3424⟩,⟨⟨(R u71 Z723 71),(R (R Z4166 u124 124) u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u114 Z1731 114),(R u57 Z2505 57),Z3656⟩,⟨Z1022,(R u70 Z1941 70),Z2803,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),(R u71 Z1993 71),Z2862⟩,⟨⟨(R u1 Z383 1),Z3992,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z610,(R Z4089 u127 127),Z610,Z610⟩,Z1550,Z2387,Z3501⟩,⟨Z787,(R Z1824 u44 44),Z2706,Z3739⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3930,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1116 7),Z2033,Z2909⟩,⟨⟨Z450,Z4012,Z450,Z450⟩,(R u96 (R u84 Z1412 84) 96),Z2311,Z3328⟩,⟨⟨(R u6 Z648 6),Z4121,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1628 96),(R (R Z2434 u107 107) u127 127),Z3575⟩,⟨(R u114 (R u84 Z875 84) 114),Z1879,(R (R Z2748 u113 113) u125 125),Z3774⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3949 u91 91),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,Z2063,(R u57 Z3110 57)⟩,⟨⟨Z495,(R Z4048 u91 91),Z495,Z495⟩,(R Z1478 u125 125),Z2342,Z3384⟩,⟨⟨(R u7 Z694 7),Z4143,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1670 65),Z2476,Z3611⟩,⟨(R u84 Z988 84),(R u6 Z1912 6),(R u114 Z2784 114),Z3840⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3972,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z553 u44 44),(R Z4068 u91 91),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1509 96),Z2366,Z3437⟩,⟨(R u71 Z730 71),Z1746,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3689⟩,⟨Z1034,(R u70 Z1949 70),Z2810,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368195 ok2368195)
