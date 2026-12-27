import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (lf 29139809902627) (lf 35738289045536) (lf 59930162274341)) (node (node (lf 9887797121270329483268) (lf 13893009460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26391030841352) (lf 110514274869385) (lf 130307430383788)) (node (node (lf 12147990661) (lf 117661166649416) (lf 12147990661) (lf 12147990661)) (lf 16040452267) (lf 5839167571) (lf 3227907)) (node (lf 4228128799) (lf 855784546461073558) (lf 68725718605853) (lf 3244369))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 88255274378863047984037892) (lf 680003) (lf 531485236082262054)) (node (node (lf 1433745) (lf 14362787926) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 876611) (lf 7382859824)) (node (node (lf 100615985504407) (lf 125358553464916) (lf 100615985504407) (lf 100615985504407)) (lf 3288702993) (lf 6174711876) (lf 3260687)) (node (lf 35736342749209) (lf 855786745484361882) (lf 139103053766869) (lf 3252619))) (node (node (node (lf 188423) (lf 13087604776) (lf 188423) (lf 188423)) (lf 125906229502117) (lf 97926681115943859833552900) (lf 128108541313192)) (node (node (lf 10805715085) (lf 138550948364346) (lf 10805715085) (lf 10805715085)) (lf 486415151055273996) (lf 3984911095072614285324) (lf 1859795)) (node (lf 14563877015) (lf 1466419) (lf 123709622509781) (lf 3195173)) (node (lf 123705863954589) (lf 139101174472861) (lf 53332690001951) (lf 12483354682))) (node (node (node (lf 92918464454789) (lf 109962706092076) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 98531217785703672605851654) (lf 8389501029)) (node (node (lf 1728659) (lf 647235) (lf 1728659) (lf 1728659)) (lf 3288719399) (lf 1712209) (lf 8389607516)) (node (lf 120409073901723) (lf 1482805) (lf 6241869907) (lf 3178821)) (node (lf 2617548835) (lf 140200686117051) (lf 123709555343520) (lf 15033491552)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275619) (lf 35738289045536) (lf 59380406452260)) (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 7969930299079227113608) (lf 7449960495)) (node (node (lf 810733705035399300) (lf 17047289928) (lf 810733705035399300) (lf 810733705035399300)) (lf 8781505959783715651750) (lf 5839151123) (lf 3326211)) (node (lf 6375596055) (lf 549473243359494170) (lf 68725987057741) (lf 3162463))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 1728707) (lf 131407277777063)) (node (node (lf 1695903) (lf 2080950) (lf 1695903) (lf 1695903)) (lf 102816082665643) (lf 1794253) (lf 7248412720)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 4362477585) (lf 14832804037) (lf 3227927)) (node (lf 35736342732825) (lf 139101174472891) (lf 139103322218709) (lf 10201653272))) (node (node (node (lf 1237127) (lf 117659019165736) (lf 1237127) (lf 1237127)) (lf 8412526040113757855906) (lf 125908377215173) (lf 7315742763)) (node (node (lf 14026940553) (lf 109964048269376) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 14832738501) (lf 974951)) (node (lf 10805780617) (lf 3959840803) (lf 123709622509721) (lf 3211559)) (node (lf 106113677893785) (lf 139100905906333) (lf 1843297) (lf 1105987))) (node (node (node (lf 110512261111941) (lf 117659287601196) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 8486430125394151096454) (lf 8389500973)) (node (node (lf 10537345171) (lf 14362001475) (lf 10537345171) (lf 10537345171)) (lf 4228243499) (lf 6510223433) (lf 16980476092)) (node (lf 981886983952621714) (lf 434212) (lf 6376087579) (lf 3211591)) (node (lf 2886000675) (lf 140200686117039) (lf 7181475939) (lf 16912539772)))) (node (node (node (node (lf 1597573) (lf 17046896664) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 106115624304816) (lf 1062977070778040484)) (node (node (lf 385041) (lf 12483739706) (lf 385041) (lf 385041)) (lf 792726454291169416) (lf 8560262142083443753096) (lf 139654017630414)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 14698602707) (lf 3227913)) (node (lf 12819112095) (lf 105016045559987) (lf 68725718556701) (lf 3318163))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 55530505183301) (lf 1044962122311188646)) (node (node (lf 3288473613) (lf 109963645616186) (lf 3288473613) (lf 3288473613)) (lf 102266259734699) (lf 6241787981) (lf 974899)) (node (node (lf 18143619768329) (lf 125359358771296) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783081) (lf 531476438915366934) (lf 3244315)) (node (lf 53330676293661) (lf 103916399599773) (lf 139103322218653) (lf 11275395112))) (node (node (node (lf 22541666164741) (lf 138549740404776) (lf 22541666164741) (lf 22541666164741)) (lf 25841275035683) (lf 125907840311429) (lf 4501501009324950700074)) (node (node (lf 7674638256168252833928) (lf 117660629778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304007577741) (lf 8707854109071898083468) (lf 8389615707)) (node (lf 50031738724379) (lf 12148170915) (lf 119311307448473) (lf 3244331)) (node (lf 123708011454621) (lf 1564735) (lf 53332555735073) (lf 647175))) (node (node (node (lf 110512261243017) (lf 17047060524) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 40136939708425) (lf 59930162339885)) (node (node (lf 14295474323) (lf 15301640259) (lf 14295474323) (lf 14295474323)) (lf 7449600047) (lf 101553310987325458780586000) (lf 2089198)) (node (lf 50579682598938) (lf 105015642841255) (lf 14698569883) (lf 3162443)) (node (lf 12013838499) (lf 140200551866551) (lf 106993846205060452603936802) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 12215091228) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 106115489988768) (lf 1062977070777794724)) (node (node (lf 647215) (lf 13423263816) (lf 647215) (lf 647215)) (lf 1044931881915957384) (lf 876621) (lf 7449976881)) (node (node (lf 10256524826167014998022) (lf 2080847) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 26941055115281) (lf 1744981) (lf 3326221)) (node (lf 1318945) (lf 855787295844221098) (lf 105181121517887267174711324) (lf 3211631))) (node (node (node (lf 1351813) (lf 12215189544) (lf 1351813) (lf 1351813)) (lf 99517145063557) (lf 55531042086981) (lf 128108608430249)) (node (node (lf 5435957257) (lf 117660227125306) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 7315497029) (lf 811091)) (node (node (lf 17593863946248) (lf 17047519332) (lf 17593863946248) (lf 17593863946248)) (lf 106114751733905) (lf 118761685926038) (lf 3211553)) (node (lf 53330676293649) (lf 106115557138589) (lf 139103053652125) (lf 12080701492))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 10847144904496058220550) (lf 8412670172895966150788) (lf 7315742765)) (node (node (lf 369322658980085779) (lf 138551351017536) (lf 369322658980085779) (lf 369322658980085779)) (lf 8707709976289488486540) (lf 909391) (lf 2072701)) (node (lf 102815008792731) (lf 12282388627) (lf 1008925627905540248) (lf 3211583)) (node (lf 123708011454609) (lf 1432179320012783646) (lf 53332488618016) (lf 14228185172))) (node (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (lf 26940786647049) (lf 40136872591368) (lf 139104127590573)) (node (node (lf 14295474329) (lf 2080835) (lf 14295474329) (lf 14295474329)) (lf 12819243183) (lf 1008921229322191048) (lf 17114710206)) (node (lf 8117414157133615939724) (lf 104465887019174) (lf 68725987057755) (lf 3293515)) (node (lf 15235113123) (lf 140200551833759) (lf 1035953273856082082) (lf 102264782405656))))) (node (node (node (node (node (lf 548869) (lf 10201194520) (lf 548869) (lf 548869)) (lf 55528088969251) (lf 4362584112) (lf 59380406698052)) (node (node (lf 95117487743109) (lf 116560312827956) (lf 95117487743109) (lf 95117487743109)) (lf 26391030824968) (lf 128107132035269) (lf 138554371571884)) (node (node (lf 14295474309) (lf 123158724870216) (lf 14295474309) (lf 14295474309)) (lf 12819226791) (lf 6107603027) (lf 3252619)) (node (lf 2080595991) (lf 1531963) (lf 53332555767885) (lf 3178845))) (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 88255274414891845003001860) (lf 811075) (lf 531481387455791142)) (node (node (lf 1302663) (lf 15033876576) (lf 1302663) (lf 1302663)) (lf 32438747488291) (lf 876635) (lf 60480387940400)) (node (node (lf 118208171548823) (lf 138552693194836) (lf 118208171548823) (lf 118208171548823)) (lf 35737416572945) (lf 14832804051) (lf 3293455)) (node (lf 53328528793625) (lf 106115557187765) (lf 121510733455517) (lf 3187075))) (node (node (node (lf 319495) (lf 11274936360) (lf 319495) (lf 319495)) (lf 125905692565637) (lf 117111747322053) (lf 128108407095464)) (node (node (lf 14026940557) (lf 17047175226) (lf 14026940557) (lf 14026940557)) (lf 97318390292645) (lf 14027432133) (lf 1859763)) (node (lf 88520954929289) (lf 3959857203) (lf 119311441764553) (lf 3227941)) (node (lf 106113677910169) (lf 103915996946589) (lf 52232909938719) (lf 12885426183))) (node (node (node (lf 110510650499205) (lf 11543371820) (lf 110510650499205) (lf 110510650499205)) (lf 100617059377319) (lf 98531217821735768159698950) (lf 7315693645)) (node (node (lf 10403111059) (lf 1597519) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 53331750395977) (lf 68727664902236)) (node (lf 120409073868947) (lf 3557179428) (lf 8255152219) (lf 3195205)) (node (lf 2885984291) (lf 106115691372719) (lf 1013430876934635680) (lf 15301640199)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 4362469408) (lf 130307497681093)) (node (node (lf 112711552966797) (lf 126455917625396) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289447) (lf 8560226109437932765320) (lf 7449927727)) (node (node (lf 954848893111255172) (lf 14227767375) (lf 954848893111255172) (lf 954848893111255172)) (lf 1450033) (lf 14430150867) (lf 3350935)) (node (lf 6375858207) (lf 549473243359428634) (lf 53332555702301) (lf 3211615))) (node (node (node (lf 306264566675865605) (lf 117658213859356) (lf 306264566675865605) (lf 306264566675865605)) (lf 125905424130211) (lf 1859779) (lf 131407143526567)) (node (node (lf 927837191354318982) (lf 105565599039546) (lf 927837191354318982) (lf 927837191354318982)) (lf 102815948431523) (lf 1794243) (lf 1007735)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 91880723694654925561987088) (lf 990910679573217476) (lf 3277079)) (node (lf 53328528777241) (lf 103916399665325) (lf 123709890928797) (lf 10469212167))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 8412490009117514285188) (lf 117111478853765) (lf 7449960547)) (node (node (lf 11879587985) (lf 12885549120) (lf 11879587985) (lf 11879587985)) (lf 95119232770189) (lf 15906480325) (lf 974935)) (node (lf 972865490711134344) (lf 3959840787) (lf 119311441666201) (lf 3227943)) (node (lf 123705863938201) (lf 9298023808194401697948) (lf 53332690051153) (lf 1597575))) (node (node (node (lf 92919001391241) (lf 123156845821996) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 8486466157489704943750) (lf 7315497005)) (node (node (lf 12147957907) (lf 14362894422) (lf 12147957907) (lf 12147957907)) (lf 7449468971) (lf 53331750363153) (lf 16980345020)) (node (lf 1286173) (lf 12148170917) (lf 4501428942933745877018) (lf 3227975)) (node (lf 3615787041520735256611) (lf 140200686117023) (lf 6778806307) (lf 2080775)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 106115624304800) (lf 8707908163813707907236)) (node (node (lf 647185) (lf 12886392896) (lf 647185) (lf 647185)) (lf 1044931881915957412) (lf 647245) (lf 131407076245678)) (node (node (lf 17044108140563) (lf 15301640271) (lf 17044108140563) (lf 17044108140563)) (lf 3288719401) (lf 14430134419) (lf 3178765)) (node (lf 10671579287) (lf 105016045559979) (lf 68725718491165) (lf 3342687))) (node (node (node (lf 1155205) (lf 17046929436) (lf 1155205) (lf 1155205)) (lf 99517413531813) (lf 55531042054213) (lf 1071983720075411622)) (node (node (lf 5435957261) (lf 12482895930) (lf 5435957261) (lf 5435957261)) (lf 102266259726498) (lf 7315529805) (lf 1007715)) (node (node (lf 17593863946248) (lf 138553498501216) (lf 17593863946248) (lf 17593863946248)) (lf 106114751766697) (lf 531472590289027094) (lf 3277083)) (node (lf 35736342700049) (lf 139100906021037) (lf 139103053717709) (lf 11543085063))) (node (node (node (lf 40133852209157) (lf 17047027752) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 125908377182341) (lf 1941613)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 6936768500368374268044) (lf 663631) (lf 8389615675)) (node (lf 50031738707987) (lf 12148170899) (lf 123709622395033) (lf 3309867)) (node (lf 106113677861009) (lf 35738356244527) (lf 53332622934096) (lf 1105999))) (node (node (node (lf 6198790635083801870468) (lf 12215287860) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707362447494) (lf 44535120453641) (lf 68726792233005)) (node (node (lf 14295670931) (lf 15302418532) (lf 14295670931) (lf 14295670931)) (lf 4058562945784431853606) (lf 123709085556937) (lf 17114710206)) (node (lf 50579682598924) (lf 100617327796375) (lf 120960977617050) (lf 3195211)) (node (lf 15235063971) (lf 140200551866543) (lf 15504023779) (lf 94568200896536)))) (node (node (node (node (lf 1597603) (lf 102265050841116) (lf 1597603) (lf 1597603)) (lf 55528357404677) (lf 1597507) (lf 1892455)) (node (node (lf 9961593105864873607174) (lf 1491023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915941000) (lf 745551) (lf 7449747505)) (node (node (lf 10256777031044682629126) (lf 2080975) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3288703017) (lf 50583239802948) (lf 3162383)) (node (lf 18144022470681) (lf 855787295844221082) (lf 123709890978005) (lf 3285391))) (node (node (node (lf 1613957) (lf 102265856147496) (lf 1613957) (lf 1613957)) (lf 125906229469349) (lf 55531042021381) (lf 128108474212521)) (node (node (lf 3288604689) (lf 123157785346106) (lf 3288604689) (lf 3288604689)) (lf 216197523944275980) (lf 5167947789) (lf 811059)) (node (node (lf 2147688456) (lf 138553901154406) (lf 2147688456) (lf 2147688456)) (lf 797232803100295312) (lf 972895731106496662) (lf 3244321)) (node (lf 87046200935750735069642768) (lf 139101174472885) (lf 8265136760400524181660) (lf 1490951))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (lf 10847144907794593103878) (lf 1630279) (lf 68726792478821)) (node (node (lf 1237139) (lf 17047224384) (lf 1237139) (lf 1237139)) (lf 8707709974640019669132) (lf 1712335) (lf 68727732019293)) (node (lf 120407194837147) (lf 12550824099) (lf 1008925627771322520) (lf 3277119)) (node (lf 7084274890716363292816) (lf 106115691405495) (lf 123709823844560) (lf 14362001415))) (node (node (node (lf 24740957888517) (lf 13087703092) (lf 24740957888517) (lf 24740957888517)) (lf 216195324652584968) (lf 43985364631560) (lf 130307497500845)) (node (node (lf 12147957893) (lf 2080963) (lf 12147957893) (lf 12147957893)) (lf 16040468655) (lf 941365585509941392) (lf 3162371)) (node (lf 1302559) (lf 104465887019158) (lf 53332555816989) (lf 3342667)) (node (lf 8338730055520019054755) (lf 7084410014100092207262) (lf 1876069) (lf 105563317338136))))) (node (node (node (node (node (lf 286739) (lf 13892780056) (lf 286739) (lf 286739)) (lf 29140078338083) (lf 4362584096) (lf 59380406698020)) (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824421) (lf 128107668971721) (lf 1957999)) (node (node (lf 14295670941) (lf 125357748158536) (lf 14295670941) (lf 14295670941)) (lf 16040452263) (lf 5704933395) (lf 3285391)) (node (lf 4228112411) (lf 279255615845777434) (lf 68725987057749) (lf 3244381))) (node (node (node (lf 4630585349) (lf 10469629980) (lf 4630585349) (lf 4630585349)) (lf 88255274414894044026257412) (lf 1614019) (lf 531485236082032678)) (node (node (lf 1433735) (lf 15302312036) (lf 1433735) (lf 1433735)) (lf 58827831861283) (lf 12175328519692063703106) (lf 60480387940400)) (node (node (lf 118209782161559) (lf 17047388244) (lf 118209782161559) (lf 118209782161559)) (lf 4362477609) (lf 14295916741) (lf 3326223)) (node (lf 53330676293663) (lf 106115557187757) (lf 139103053766813) (lf 3219847))) (node (node (node (lf 581639) (lf 13892911144) (lf 581639) (lf 581639)) (lf 125906229436549) (lf 125907840344261) (lf 7449976939)) (node (node (lf 10805715081) (lf 12885450816) (lf 10805715081) (lf 10805715081)) (lf 103915728511147) (lf 15906513101) (lf 1728691)) (node (lf 119307817394327) (lf 3557187619) (lf 119311441764505) (lf 3309861)) (node (lf 123705863954585) (lf 139100905971885) (lf 12913153249393756454942) (lf 12886007872))) (node (node (node (lf 92919001325701) (lf 13892943916) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 127008023060679) (lf 7315693613)) (node (node (lf 12013756563) (lf 14227767363) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 5436448841) (lf 8389492828)) (node (lf 837756402579759250) (lf 434226) (lf 6241869851) (lf 3227973)) (node (lf 3422855203) (lf 106115691372703) (lf 1859683) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 106115691421873) (lf 130307766132933)) (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121808009) (lf 8560262138234951729288) (lf 13503516619794991923246)) (node (node (lf 954862087250788484) (lf 14228774996) (lf 954862087250788484) (lf 954862087250788484)) (lf 35737416622125) (lf 14698586323) (lf 3178761)) (node (lf 10805829787) (lf 549471593488007194) (lf 68725987057693) (lf 3244383))) (node (node (node (lf 1122437) (lf 123155772080156) (lf 1122437) (lf 1122437)) (lf 99517413499043) (lf 1613893) (lf 1071984270166999238)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 119860593524930) (lf 974947)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318524526761) (lf 1761367) (lf 3326231)) (node (lf 35736342732817) (lf 103916399665309) (lf 139103322218701) (lf 10470088732))) (node (node (node (lf 1630343) (lf 125355600674856) (lf 1630343) (lf 1630343)) (lf 8412526040113757855876) (lf 125907571875973) (lf 8255299691)) (node (node (lf 14027071633) (lf 13893107776) (lf 14027071633) (lf 14027071633)) (lf 130303739125901) (lf 13758931085) (lf 7986798679)) (node (lf 1269787) (lf 12282405043) (lf 123709622493385) (lf 3309863)) (node (lf 106113677893777) (lf 9298023808194401632412) (lf 53332690051105) (lf 13422362631))) (node (node (node (lf 110511187435657) (lf 125355869110316) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 1646665) (lf 68726792429645)) (node (node (lf 14295441555) (lf 15033172035) (lf 14295441555) (lf 14295441555)) (lf 4228243495) (lf 5436416017) (lf 139104060407996)) (node (lf 51129237069837) (lf 12685058213) (lf 14832853203) (lf 3260743)) (node (lf 11208532131) (lf 105015911309487) (lf 7181492323) (lf 2080903)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 869299194305052832) (lf 1044961022799544484)) (node (node (lf 385055) (lf 1491011) (lf 385055) (lf 385055)) (lf 8560081976655523119240) (lf 630851) (lf 139654017433774)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 4362477615) (lf 14698569875) (lf 3195149)) (node (lf 12819095707) (lf 105015911211163) (lf 105180088500219139439820828) (lf 3228003))) (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 46734143692805) (lf 128108608659657)) (node (node (lf 2214731785) (lf 13893058618) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 5436448781) (lf 1007699)) (node (node (lf 2147688470) (lf 17047486560) (lf 2147688470) (lf 2147688470)) (lf 97318390276241) (lf 531476438915268630) (lf 3326235)) (node (lf 53328528744465) (lf 139100906021021) (lf 121510330736797) (lf 11543830572))) (node (node (node (lf 40134925950981) (lf 98967589650476) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 7822338331541218279556) (lf 7315742821)) (node (node (lf 1812127763) (lf 125357211287616) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 647239) (lf 8255266875)) (node (lf 10404368998033204142098) (lf 12550856883) (lf 1008925627905638600) (lf 3326251)) (node (lf 123705863905425) (lf 35738356244511) (lf 53332622934048) (lf 1695879))) (node (node (node (lf 7379382255801213173892) (lf 102266661453876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 44535120437257) (lf 110016824868412175078228012)) (node (node (lf 10537345157) (lf 16912449603) (lf 10537345157) (lf 10537345157)) (lf 11879702699) (lf 114912724066449) (lf 2089150)) (node (lf 10805813403) (lf 105015642742935) (lf 1810525) (lf 3244363)) (node (lf 11476983971) (lf 140200551866527) (lf 15369789603) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 565315) (lf 61029808365607)) (node (node (lf 1187975) (lf 1695926) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 876623) (lf 7315529777)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605713) (lf 6174711890) (lf 3211535)) (node (lf 35736342749213) (lf 855787295844155546) (lf 139103322218715) (lf 3309935))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 97926090784102505085681668) (lf 128108541542600)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (lf 486415151055323172) (lf 7315628109) (lf 679987)) (node (node (lf 10805780631) (lf 17047535718) (lf 10805780631) (lf 10805780631)) (lf 864788446912544912) (lf 118761685827734) (lf 3277089)) (node (lf 87046201075363972919820304) (lf 106115557073053) (lf 53332690034775) (lf 1491079))) (node (node (node (lf 79791760533807327459983364) (lf 11543273516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218610196643) (lf 56630687899719) (lf 59930565189677)) (node (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (lf 8707709976289488437388) (lf 1695943) (lf 68727664902236)) (node (lf 102814874558611) (lf 12550824083) (lf 1794139) (lf 3309887)) (node (lf 8265006124671624773776) (lf 106115691405487) (lf 123709823844512) (lf 14362402902))) (node (node (node (lf 42334217805837) (lf 109963242962996) (lf 42334217805837) (lf 42334217805837)) (lf 26391030841380) (lf 43985364615176) (lf 139104127393965)) (node (node (lf 14295441541) (lf 13422420040) (lf 14295441541) (lf 14295441541)) (lf 11745452199) (lf 1008921229322190992) (lf 3187075)) (node (lf 2214846491) (lf 100617260679318) (lf 68725718605909) (lf 3178833)) (node (lf 1351717) (lf 9371810785588751483038) (lf 59930162520133) (lf 10201096216))))) (node (node (node (node (node (lf 548899) (lf 116558433779736) (lf 548899) (lf 548899)) (lf 55528357404707) (lf 35738289045536) (lf 55531914428452)) (node (node (lf 112711552868493) (lf 123157382692916) (lf 112711552868493) (lf 112711552868493)) (lf 92919941079177) (lf 8560262142083443769540) (lf 7449960551)) (node (node (lf 14295670917) (lf 138551887888456) (lf 14295670917) (lf 14295670917)) (lf 16040583343) (lf 6107619411) (lf 3293443)) (node (lf 4228112407) (lf 549473243359494186) (lf 53332555767837) (lf 3277149))) (node (node (node (lf 2483134469) (lf 13892812828) (lf 2483134469) (lf 2483134469)) (lf 95119098552483) (lf 1630403) (lf 131407277777123)) (node (node (lf 1433759) (lf 16912924796) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 1679555) (lf 7382630448)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 3288670225) (lf 14564368581) (lf 3211543)) (node (lf 18143888220177) (lf 106115557187741) (lf 123709890928845) (lf 10200743943))) (node (node (node (lf 1122439) (lf 116559507521576) (lf 1122439) (lf 1122439)) (lf 6641602578041397330052) (lf 112713432342661) (lf 7315742819)) (node (node (lf 11879456905) (lf 13087801408) (lf 11879456905) (lf 11879456905)) (lf 97318390292621) (lf 14027432077) (lf 15168323762)) (node (lf 119307280507017) (lf 3557187603) (lf 123709622509769) (lf 3326245)) (node (lf 123708011454623) (lf 139100905971869) (lf 12913148743045081579550) (lf 548871))) (node (node (node (lf 110511187370117) (lf 116559775957036) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 7896134315035445444742) (lf 8389501005)) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (lf 3154468903) (lf 6510223437) (lf 16980476124)) (node (lf 981871590655615122) (lf 3557179428) (lf 8255168603) (lf 3342661)) (node (lf 6644080675) (lf 140200686117047) (lf 6913040483) (lf 16912449543)))) (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 869299194305052832) (lf 1062977070778040516)) (node (node (lf 253969) (lf 17047126068) (lf 253969) (lf 253969)) (lf 128104447385737) (lf 8560262142083443769480) (lf 140203773452463)) (node (node (lf 954862087519223940) (lf 14362001487) (lf 954862087519223940) (lf 954862087519223940)) (lf 3288719405) (lf 14295916691) (lf 3211529)) (node (lf 10805829783) (lf 4501284809600976371738) (lf 68725718556749) (lf 3277151))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 46734412161093) (lf 1071984270166999206)) (node (node (lf 1140957193) (lf 13087752250) (lf 1140957193) (lf 1140957193)) (lf 95669055742114) (lf 5436448837) (lf 974931)) (node (node (lf 1253401) (lf 17047404630) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 531476438915366982) (lf 3195163)) (node (lf 53328528777233) (lf 139100906021045) (lf 123709890863261) (lf 11274616839))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 125908377247941) (lf 7181459499)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 130304812916909) (lf 15906611405) (lf 8389615723)) (node (lf 32437539397651) (lf 12550840499) (lf 123709622493337) (lf 3326247)) (node (lf 123705863938193) (lf 9298010295745849426076) (lf 53332689952801) (lf 13422878792))) (node (node (node (lf 110512261177481) (lf 138550008840236) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 12147990675) (lf 15033983072) (lf 12147990675) (lf 12147990675)) (lf 7449468967) (lf 6510223377) (lf 139104060407996)) (node (lf 17594132414476) (lf 103366241173668) (lf 14832853147) (lf 3342663)) (node (lf 11476967587) (lf 105015911309471) (lf 6913024035) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 106115624206496) (lf 1062975421309026468)) (node (node (lf 647199) (lf 1597622) (lf 647199) (lf 647199)) (lf 1044928033423917192) (lf 745549) (lf 7449976913)) (node (node (lf 47830836387863) (lf 16913129596) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 8043744303020015894674) (lf 3244301)) (node (lf 12819095703) (lf 7010609527555859234970) (lf 105181121531399715726917660) (lf 3178861))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 55530236715013) (lf 128108608659625)) (node (node (lf 3288473609) (lf 116560715481146) (lf 3288473609) (lf 3288473609)) (lf 26941055131685) (lf 6241755205) (lf 1007667)) (node (node (lf 1677901832) (lf 138553766936676) (lf 1677901832) (lf 1677901832)) (lf 106114751766673) (lf 118761685926086) (lf 3178785)) (node (lf 53330676293657) (lf 106115557138605) (lf 139103053717661) (lf 12080021511))) (node (node (node (lf 22541666230281) (lf 12215222316) (lf 22541666230281) (lf 22541666230281)) (lf 10846892702916925472774) (lf 8412634141899923931268) (lf 8389501035)) (node (node (lf 3422740499) (lf 126456722931776) (lf 3422740499) (lf 3422740499)) (lf 8707655931444491223180) (lf 778319) (lf 8255135803)) (node (lf 10404369013426501148690) (lf 12282388643) (lf 977398781112287384) (lf 3178801)) (node (lf 123708011454617) (lf 1432179870104141854) (lf 53332622835744) (lf 14227767303))) (node (node (node (lf 7379454313395251101828) (lf 105565196386356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1384489) (lf 43985364631620) (lf 139104127590605)) (node (node (lf 12147990681) (lf 16913031292) (lf 12147990681) (lf 12147990681)) (lf 11879702695) (lf 123709085524113) (lf 17114710206)) (node (lf 88521223397517) (lf 855784546461073558) (lf 53332555817045) (lf 3260747)) (node (lf 15235080355) (lf 140200551833775) (lf 15504007331) (lf 12215058456)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 88253503491431971867082756) (lf 581699) (lf 531485236082262086)) (node (node (lf 1302673) (lf 14228570196) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 745539) (lf 7382859856)) (node (node (lf 118207768879251) (lf 123159530176596) (lf 118207768879251) (lf 118207768879251)) (lf 4362477613) (lf 5704925252) (lf 3244303)) (node (lf 53328528793629) (lf 846779546229620890) (lf 123709890977949) (lf 3342703))) (node (node (node (lf 73735) (lf 11274838056) (lf 73735) (lf 73735)) (lf 99517413499013) (lf 97926681079912863791333380) (lf 128108541542568)) (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 486415151055323148) (lf 7315496973) (lf 549504032302579762)) (node (node (lf 10268893321) (lf 17047715964) (lf 10268893321) (lf 10268893321)) (lf 864788446912512144) (lf 118211594469526) (lf 3178789)) (node (lf 106113677910173) (lf 139101174472877) (lf 53332690034719) (lf 12482723847))) (node (node (node (lf 79791760605864921497911300) (lf 13087637548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707747) (lf 98530627489893313900199942) (lf 68726792478765)) (node (node (lf 1466515) (lf 13423370312) (lf 1466515) (lf 1466515)) (lf 1433647) (lf 1958095) (lf 8389607532)) (node (lf 120409073885339) (lf 6863008549520194945170) (lf 6376104027) (lf 3350935)) (node (lf 1335331) (lf 106115691405471) (lf 123709823778976) (lf 15033171975))) (node (node (node (lf 9887797112474236461060) (lf 12080242740) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 22542538801160) (lf 114912455614661) (lf 138554371768524)) (node (node (lf 14295670937) (lf 116561655005256) (lf 14295670937) (lf 14295670937)) (lf 12819226795) (lf 1728595) (lf 3195139)) (node (lf 2214846487) (lf 104465886920854) (lf 51133398294557) (lf 3211601)) (node (lf 24741763391523) (lf 1581121) (lf 55531981545509) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14aa4a0c31f0805 0x16f42ea49438892 0x162c2ec49458af6 0x1e8c3ab494789ce) (w 0x1b4c36f47578e36 0x252e1dd86e89293 0x1dd24a6c5a90dcd 0x2425287010f42)) (q (w 0x27c05083fa929f 0x16742d684ac92a3 0x16842d984ac92a7 0x255e1a1836292ab) (w 0x1c0600487030e01 0x26c37f87a50e39 0x7cc2fc47038012 0x256e28a86c692b3))) (q (q (w 0x10124aec1b10809 0xd0c1b2495f836e 0x258e109836292c3 0x2aa4b2c42d0a3d) (w 0xd8a4b3c1c703b2 0x82c1b149698432 0x25b62c685d492d7 0x1c2e04d870b0e49)) (q (w 0x21416e47258ede 0x25c60ea80aa92df 0x1bd24b9c1fd0535 0x142c29b497587ce) (w 0x16bc2cf84ac92ef 0x25ee0d4840a92f3 0x25f60c980e30255 0x25fe2f986370c5d)))) (q (q (q (w 0x26062c381b10ba9 0x14ea4c1c11d06f5 0xf4437a49858a16 0x26262db86ea930f) (w 0x1b1a4aac9550dd5 0x65c096498b8bea 0x1dca4c6c37906fa 0x26c252871d0f4a)) (q (w 0x26463458687131f 0x264e31d823b052d 0x724cac3bb0dd5 0x72457c8af0f82) (w 0x239c00e499781da 0x2666119886c91cf 0x1ba24cdc6790ddd 0x8cc148499d8cf2))) (q (q (w 0x1e94397499f8666 0x26862c385208e5f 0x1bb24d1c4650c61 0x164437249a58aea) (w 0x26a6280851e934f 0x1ba24cbc5f5132d 0x11624d5c679077e 0x26b6247848d0986)) (q (w 0xdba4d7c3e10de9 0x8a41b749b186a2 0x26d619880aa9367 0x26de12f835706f9) (w 0xbe44dcc1910155 0x97c1ab83769377 0x98c1f1837e937b 0xf7e1ef80aa937f))))) (q (q (q (q (w 0x270621284270919 0x179c30349c3803a 0x271e12f8290938b 0xdea4e4c4490c29) (w 0x1ad437049cb86b2 0x273e36986e0939b 0x1e6c3b649d18b22 0x274e37a89348edb)) (q (w 0xa5a4eac3c506dd 0x132437349d784ce 0xfe41bd44c98996 0x276e2f9861493b3) (w 0x18424eec22d13a9 0x17cc30749df8cf2 0x278e1df86ea93c3 0x2aa4f2c22b052d))) (q (q (w 0xd6c00e49e785fe 0x98c05549e986ba 0x27b61ed837a93d7 0x27be1f483eb0155) (w 0x255441849f18826 0x27ce1e386ea92ab 0x16c437549f58b62 0x27e633786e493ef)) (q (w 0x1baa4fdc3f106f5 0x27fe2db89fd876a 0x279a500c32d0155 0x6341cd839f0322) (w 0x280e198841093cf 0xe7a1efc3dd07bd 0x5640554a058556 0x28261f888da940f)))) (q (q (q (w 0x282e1f983f50155 0x274e0e2819113a5 0xe6a506c3ed0731 0x1dcc2524a0f8756) (w 0x2846232853e8ee7 0x183a509c6530ddd 0xaa45034a158892 0x28361548a0c940f)) (q (w 0x285e0ac83ef0735 0x1b8250cca0d0156 0xaac1cc4a1b8d6e 0xc1417d8298943b) (w 0xd9435e851e943f 0x288e28085309443 0x1a5418383010731 0x11ac31c8466944b))) (q (q (w 0x28a627786a8944f 0x1812515c7a50dfd 0x1dc42524a2d8bce 0xbec05547718dfa) (w 0x112c2464a2f8196 0x1434295444b80ce 0x28ce0fe83629463 0x14da51ac1210155)) (q (w 0x114c30a4a378a22 0x142c3634a39847a 0x28f631a86149477 0x2aa51fc5f30892) (w 0x8f414b4a418196 0x291633086de9487 0xf64390879b0eb5 0x16c278475b8136)))))) (q (q (q (q (q (w 0x1bf439b877d0376 0xa0c176809b0e36 0xdba37ec0bd04fa 0x105a523c3a3069e) (w 0x932524c1d30672 0xe6a124c249001e 0x1b7a126c35507b6 0xa4a525c6050d66)) (q (w 0x18d43184a4d8c6e 0xdf2527c5f308ca 0x13a423d4a51824a 0x25c60e2897094a7) (w 0x1854265803108a9 0x28e411e82970c22 0x295e1a1896a94ab 0x1b8c52cc6b30c09))) (q (q (w 0x2976226861494b7 0x4da52fc9530dcd 0x7d41594a6180b6 0x22c16e4a6385fa) (w 0x1294382877694cb 0xa0a3bbc7870e0b 0x113c30b4a67841a 0x29ae12f837894d3)) (q (w 0x1842536c1430521 0x4941bd4a6f8c6e 0x29ce364893c94e3 0x6ac53ac05b0275) (w 0x29e61e8837894ef 0x26a253dc4330a41 0xc942054a7d8866 0x181c35c851e94ff)))) (q (q (q (w 0x179c33286049503 0x29ee2c38a7a9507 0x9f2542c1b70269 0x10cc3044a87849e) (w 0x2a2e092853a9513 0x1012546c5e70c05 0x1dd42524a8f8352 0x2a46093837c8eeb)) (q (w 0xdba549c4e90bb1 0x140428e4a958476 0x2a6635c8604952f 0xde254dc1b10815) (w 0xbd41584a9d84ce 0x1df43d1871a953f 0x22c16d4aa18136 0x2a9618b840a9547))) (q (q (w 0x26a553c31f1535 0xc7c205471d8e3a 0x2aae1db836e9553 0xcae19587570135) (w 0x1d5e19b832f0155 0xf7a556c45d0c45 0x97c4c64aaf839a 0x2ace12782809563)) (q (w 0xd9c55ac6bd0a39 0x2ae6274847c956f 0x2a3255dc3c306dd 0x9543ad4a8d8866) (w 0x2afe35a851c957b 0x1232560c5850a39 0x7f41484ac380e2 0x2b1e33086e4958b))))) (q (q (q (q (w 0x12b2564caa910e1 0xe02565c5b50b46 0x246c5654acd87a2 0x1b4c5224acb91f6) (w 0xdec18189b8959f 0x13ac23d49b986fa 0x2b462d0857289d7 0x23ec48d89530dd5)) (q (w 0x2b4e109828292a7 0x1b823bdc77b0949 0x2b5e3698ad58b1a 0xd9256cc3251535) (w 0x52403a4ab5956a 0x1b1a0a4c0c5005a 0x1bc446d4adb8bee 0x1c463d0871095bb))) (q (q (w 0x1b9256fc1110a65 0x2b8e3308ae18b0a 0x223b2c7a10ec9 0x14ba572c7a30df6) (w 0xa62573c5070b7a 0xaac0fd4ae980de 0x89c15582d295d7 0x2bbe2198a8095db)) (q (w 0x1bd2578c1110a71 0x286c1b24af387e2 0x2bde3e080aa95eb 0x290a57cc6b106c9) (w 0x99c1bf4a4380d2 0x2bf650d836295f7 0x2bfe132868f0c5d 0x14ca580c4e90d51)))) (q (q (q (w 0x2c1622d8b038a02 0x146a583c6690dc9 0x2c2e3708b098d6a 0x2c361aa83a70735) (w 0x1bd2587c06b01a1 0x52a588c4f713de 0x13dc2f04b13824a 0xfdc1fc80aa962b)) (q (w 0x2c6619c89b4962f 0x20e258dc9750ff5 0x2c7e1b48b1d8416 0x2c861f283e30155) (w 0xdec1bc812113d5 0x8dc2f9861293d7 0x276e11b89da8c27 0x146a591c6530c31))) (q (q (w 0x109422c4b258a02 0x2c9e2b7839a88b3 0x1d82390c79b0e41 0x15d457a479b8ee2) (w 0xf8448d83de9653 0x2cb6232853c9657 0x12b23a0c7a50e81 0x2ad23e5c7cb0faa)) (q (w 0x1a1435347d58aea 0x22744bc4b2f89c2 0x1e8c39b4979912e 0x1be2598c09b0e36) (w 0x2cd63538b338d0a 0x26bc4194b3789d2 0x2cee1f086f69673 0x28661d883551431))))))) (q (q (q (q (q (q (w 0x1241aa83db0701 0x84c4064b3d8096 0x2c5c46d4b3f8fe2 0x2bde45a8af69683) (w 0xf9c3f6891b1641 0x12402583769687 0xdde57b80ab06aa 0x14f25a2c6f51185)) (q (w 0x25844554b47824a 0x43e08e810e9693 0xb4a5a5c12906f5 0xe561d88179072a) (w 0xb4a5a6c585139d 0x281e1d88179140e 0xb345a7c9e90731 0x27a450e42cd8112))) (q (q (w 0xec407480f5003a 0x2d4e0aa838c96a3 0xec41638089169d 0x2d560ae839a969f) (w 0xaac044801d13d2 0x27a61d882d505ba 0x12b401684c501a1 0x5e40af815d021a)) (q (w 0xb32503c3b1140e 0xcd405542cd8762 0x2d6635d836696af 0x28244494b5b8c0a) (w 0x1f144638b511413 0x2d7e2c88af496bb 0x2d245ae8b61903a 0x1bec3d1873e96bb)))) (q (q (q (w 0x43237dc0090442 0x2d8e0bc803902ba 0xec40558085072a 0xd845a483ed07de) (w 0x1f144668b290a32 0x281a1cacb5d1126 0xe5a166c9e9059a 0x22c16584ad02be)) (q (w 0xd541d882cd16c6 0xb36093837a8597 0x20741ca82cb1691 0x2ca428c836116be) (w 0x224c3e288cd118e 0x73c5a042cb96ba 0x28244558b4d11a6 0xb2c44987c5119a))) (q (q (w 0xe6a1cacb5f103a 0xec41aa82cb02ea 0x224c5af881d072a 0x28245a442cb9692) (w 0xe5e2fa81fa872b 0x1f14463839516a1 0x1344164839893d3 0x43401d8a19019e)) (q (w 0xd5428c836113d2 0x5e40af84ad02ba 0xec43e282cb169e 0x224c1ca88cd1652) (w 0xe565b08b49118e 0x2862268c0cb1375 0x1f144668b490196 0x2d841ca82cb1126))))) (q (q (q (q (w 0xe562c28ab68597 0x26ee16583bd0831 0xa424f4c5850db9 0x1bfc0044a0780c2) (w 0xd1410887008dff 0x28ac3934a09868e 0x1c8404d4a2b8012 0x2b0a5a0c72b0e43)) (q (w 0x11943164ac388ca 0x20cc1f38416969f 0x1b825a8cb5f1032 0x179c3104b5d957e) (w 0xb2c4dd8b5096c3 0x1bdc59785de8597 0x25f2597c9ef1377 0x11c0a4497d8092))) (q (q (w 0x2d4618082ae8293 0x119a234c42708d1 0x109c2354467884e 0x17e621585f888d7) (w 0x1a524acc42b12b1 0x137c348469589be 0x115e21284568d23 0x9d228bc4290a2d)) (q (w 0x12c13742758096 0x1a4e26f869284df 0x9ca138c04b04e1 0x12409542738096) (w 0x4b6024812c8257 0x13f227cc4db09f1 0x136c27d44fd89b6 0x1d6023807489b7)))) (q (q (q (w 0x1da039c04700e5 0x109422a4077808e 0x13ee1a889dc88ab 0x1be24eec4df145d) (w 0x10408d4a2f87e2 0x13c626984f08237 0x118222fc04508bd 0x1142314461808a)) (q (w 0x17601f805c88c7 0x10f202fc03f00bd 0x1074220443d883a 0x171626b85c48883) (w 0x1a322e3c4d70b8d 0x107421f468d89b2 0x17c621185f0887f 0x46212cc04304b1))) (q (q (w 0x10c12b41198082 0x96e021825a84af 0x28324c9c0711325 0x109c5134a0d86aa) (w 0x112e2a8844a944f 0x184a568c50d15a1 0xf6c58646138c6e 0x2d8e1aa837a961b)) (q (w 0x26b252fc42b14bd 0x10ac4cb49ad9382 0x2a605489e6932f 0x25524e0c4df1449) (w 0x4452a49559042 0x1bf626986fc93cf 0x22384c7090011 0x1c7c04d40098e0e)))))) (q (q (q (q (q (w 0x1c6e38d809a8e0f 0x129204dc7230135 0x1e542f844a58ef2 0x1c7e3d187888be3) (w 0x1c5238dc7a30e35 0x1e943b147158f4a 0x1bfe3d286fe8e47 0x1daa3b1c7a50ee5)) (q (w 0x1e84394476b8f42 0x1d0e3d087428e53 0x17c23a5c7a10e95 0x1e4400445f18f42) (w 0x26e3c8809a8013 0x1c62252c7910949 0x1d7c39647198ebe 0x1cd63af87348e5b))) (q (q (w 0x1d3a3a3c75f0e8d 0x1d7c3aa474f8ebe 0x1c263af87088eab 0x72215c42b0039) (w 0x129c00e4425884a 0x10a6214801c894f 0x7220dc41b0039 0x12ac00e4427884e)) (q (w 0x1d7e471801c8957 0x723b9c8df0039 0x210400e477990be 0x1e4647d801c8f13) (w 0x723cac8f30039 0x23ac00e47a19042 0x1e9643d801c8f47 0x72410c8c70039)))) (q (q (q (w 0x1ffc00e4841912e 0x217e47b801c8fff 0x12b200ec8ef0039 0x4425640198032) (w 0x6e00d84ac8023 0x118222fc41f08bd 0x107c2314461883e 0x117e26a845e88c7)) (q (w 0x118a230c4d508c1 0x1374234446389aa 0x119e26e846688d3 0x106a235c4dd08d5) (w 0x134213441b8f92 0x12b63e9875e884f 0x1dca26ec4dd144d 0x1ed43bc475f8f9e))) (q (q (w 0x1de63d887888ee7 0x1e523c4c7ed0f21 0x1eb43d047918fca 0x1e863ee87a28f2b) (w 0x1e923d1c7d911cd 0x1f1441047a58f72 0x1ec63de88408f5b 0x217a3dac7a90ffd)) (q (w 0x1f8400e47c98fd2 0x2a605180a8803b 0x1bf23e7c82712a9 0x19b411046fd8302) (w 0x2b94380873f0eea 0x1f7600c87a28fa7 0xe7a3f0c1630955 0x1f9625587e106ba))))) (q (q (q (q (w 0x1ffe4098213105d 0x15bc3f2835b073d 0x164c36787748adf 0x1f9637286df0b02) (w 0xf7c05581590739 0x2106330884c9043 0x1afa42fc5eb0d7d 0xcdc410487b8bd2)) (q (w 0x34244bc3a5065e 0xfc41cc48c780c2 0xfbc1ce48df86aa 0x1f841cd48e382b2) (w 0x29cc135878891cf 0xd141a3870091d7 0x23ce0af8b0c91df 0x23de1ae835b0955))) (q (q (w 0x2d8a47dc67f05b9 0x103c3ab89558242 0xa42512c3db074a 0xfb4055806b066a) (w 0x97c1be83790242 0xdda513c355044e 0x25ba1bbc335065a 0x195c4c74a558762)) (q (w 0x6c40b84b0d862a 0x6c45494b658b1a 0x132c22a4b678b0e 0x1aa25b4c6150c22) (w 0x1c942314b6b863e 0xc6c354472589aa 0x2dbe1078a2c96db 0x1f725b8c6f5111d)))) (q (q (q (w 0x16c52947dd8036 0x6c00c879494a7 0x6c00c88ae96e7 0x2dde18b840296eb) (w 0x1dca5bcc6530d51 0x263a5bdc0190036 0xd443e44b7d89ce 0xd44116836e96ff)) (q (w 0x2e0e19284029703 0x2d1620183d11689 0x1eb25c2c31b0d41 0x2e1e00d80190022) (w 0x6c00c80110f49 0x2e2e282851c9713 0x1a925bdc01116f5 0x1e41604b8d8d1a))) (q (q (w 0x1bd443840798632 0x2e3e37a88328633 0x1aa25c8c05b0505 0x6d409d4b938b9e) (w 0xcdc4f84b9580ae 0x194c37349f18832 0x2e6627086a8972f 0x188a5bac01116e9)) (q (w 0x1dac2304b9b8bce 0x116c23b4b9d8e0e 0x2e8627085de973f 0xdba5d1c6850d41) (w 0x91452e4ba5869a 0x2ea61818270974f 0x1ec25d5c5870a39 0x227400d80110032)))))))) (q (q (q (q (q (q (q (w 0x6dc0d4882c913b 0x2ebe34286f0975b 0xdf40cb80db0259 0x83c3024bb186f2) (w 0x2e264408b889767 0x82c5c84bb58cee 0x2ee65d186f2976f 0x2eee020803f026d)) (q (w 0x18125b9c01116e5 0x23345c34b97972e 0x93c0888380919b 0x104c1f28756970f) (w 0x1bd44924bbd8832 0x2cce1e88b32977f 0x443ee4bc18d42 0x2f0e04f833e8fbb))) (q (q (w 0x5c427f814d0ae5 0x183a5e2c5871756 0x14725e3c4450c6a 0x4d25e4c5030aee) (w 0x17a43024bcb8222 0x3740864bcd8caa 0x10641db886e979f 0x2ef25e8c30b0636)) (q (w 0x643bc4bd3877e 0x1dd25eac0110036 0x21145ea4bd78cc6 0x2f5621c8762908b) (w 0x147a5eccbcd0c12 0x1bfc28286bf0bfe 0x2a025edc203042a 0x2f6c5eacbcd17aa)))) (q (q (q (w 0x147c21d86fe97bb 0x2f7435e83490696 0x108421186be97bb 0x2f862f6876297bf) (w 0x10fa5f1cb310379 0x141428e851f096e 0x1c6c38e87610dfe 0x28ae515811a97cb)) (q (w 0xe325f3c5010a0a 0x2f725f4c34903c6 0x157c28e4beb9792 0x2f8435f4bed8a06) (w 0x141408a842f08c6 0x2984274847d08f6 0x2f9437f876b00b6 0x2f7c5dd871d0e0e))) (q (q (w 0x266c49c44639792 0xf4c2014be190e2 0x46c09b4bef8622 0x45f9c05117e3) (w 0x1c843b0872b087e 0x10125facbbb0e36 0x147a5fbc1a107aa 0x15aa5fcc421083a)) (q (w 0x140c0a8857f17da 0x268425785d88ad7 0x1cbc3b181550b06 0x2fe406a811b0e4e) (w 0x1e1c2cb4bfb9792 0x12dc28f4bfd8e0a 0xd2c2314bff8a3a 0xe32231c0050002))))) (q (q (q (q (w 0x2ffc0aa87630c9e 0x2f245fc8bab0d7e 0x160c2e9464f8e5e 0xf5c1c74c0189ce) (w 0x10fc4d04c0382aa 0x1bfc1528c0314ee 0x1cbc5dd8bc917f2 0x171c600876317e6)) (q (w 0x2fac5e4864f0a02 0xe2a152cbbb17f2 0x1744343869f0c92 0x14413f813b04b6) (w 0x1bfc01481550ec6 0x147c5d58bff07ae 0xa9435e83490a3a 0x2f245fc8beb08c6))) (q (q (w 0x1d743a6871b0ec2 0x1e3c38e872f0136 0xa965dd87210e56 0x1ad436a8bff0ec5) (w 0x2f245fc871d054a 0x17fc13e42a59776 0xc4c34582ef0be2 0x13a42fe843e87af)) (q (w 0x1d841eb86a70d42 0xf5e18987710eea 0xf5c32586470d41 0x41a586bf07af) (w 0x9f2000c313000a 0xa0a002c25103ce 0xf5a0f3c0510052 0x10fa002c313000a)))) (q (q (q (w 0x1a9c35084e90caa 0x2b943ba87610d12 0x1435f83490e02 0x147c5ff800103ce) (w 0xc4c5dd8bc917f2 0x26840aa8be88003 0x9f402d8203087e 0x2fe438482510502)) (q (w 0x1dc43b087351792 0x1445e48bf90ef6 0x14142e38bf11802 0x2eec5e480010a02) (w 0x163c587270626 0xe142978bfb0269 0x180435485cb0ba2 0xbac177846104fa))) (q (q (w 0x10fc28e82f10d16 0x1d8428f831303ce 0x2f245fc8bff0ee2 0xb9c176838487af) (w 0x180409a827d01aa 0xf5c35386a10ba2 0x147c0f3851d087e 0x2ffc3b887610626)) (q (w 0x1a9a173cbc917f2 0x13a4140846385de 0x7aa2fec31300b6 0x1c2430082a304a2) (w 0x10fc1eb82e70d42 0x79c3bd87710ec2 0x1acc35a851f17fe 0x2fe43b480050d6e)))))) (q (q (q (q (q (w 0x17f41898bbb1792 0x1aa425c8520800b 0x46a151c4e70b06 0x175a173c5010a0a) (w 0x10221ebc4d309ae 0x180413e45ff87a6 0xc4c35386a905de 0x10a421586c68c9f)) (q (w 0x2fa619284088ebb 0x1bf430082b90ce9 0x1a341c686a10d4e 0x1e742cb84a30aca) (w 0x1c6c04d87830f2e 0x1c1233ac32507a6 0x165c3c387210d12 0x1e0e3ce868c8dfb))) (q (q (w 0x29fc0d486750805 0x1b2428e851f17fe 0xc9435886ab0d5e 0x2fbc39046759776) (w 0x20522cbc5970f0e 0x1bbc358c3c5078e 0x13c435486530cca 0x1e1e3be8761087e)) (q (w 0xe3430e82b90d41 0x96c112834b0d7e 0x2e4414081e10dfe 0x1d343c3805b0866) (w 0x1c6c04d871d0e7e 0x79c0d4836107a6 0x1b5c2b28403064a 0x2fe428e851f0b2e)))) (q (q (q (w 0x298215cc1a9064a 0x1c843c3872b05ce 0x29fc0d48bbb0e36 0x14845f7832503ce) (w 0x6a415c85030b2e 0xae633a8bbb14fe 0x2fa41e98b4105cd 0x9f2173cbbb026a)) (q (w 0x14437f81e303d2 0x55408d838d026e 0x1c74390872f0e56 0x78e0d48bbb07a6) (w 0x7a625884af0a41 0x78c20145978d52 0x1ad4280850505ce 0xae424b8bff0d7a))) (q (q (w 0x2fa20f1c32517f2 0x1a9a15cc3d50342 0x78c173c4d309b2 0x17520f1c3250572) (w 0x1e7c34646758b7e 0xeec1e3881c8e5f 0x10401f81388f0f 0x1c7434487748f2f)) (q (w 0x1ed25a0c6ff0e02 0xa025f8c0ef0202 0x2ff25f9c27d0046 0x2fee5f6851d17fe) (w 0x2ff61168a650035 0x300e02b81b30275 0x68c602c1870269 0x3bc08088ae980f))))) (q (q (q (q (w 0x302e10186049813 0x2162606c8ef0ee9 0x303e1df83690416 0x22f4608c21316b5) (w 0x102a609c6530cf2 0xc9442d4c15975a 0x305456e4c178636 0x2b761e383bb0b92)) (q (w 0x234a0f1cc0303c5 0x1a1456e81e30bbe 0x305c35486a109c2 0x1b9c1dd83c50ca6) (w 0xf4437941e38dd6 0x1aa45d0888695bb 0x3056329832512c2 0xc9460cc1b70815))) (q (q (w 0x30764b088769837 0x205c1078a991755 0x2ed254cc88910aa 0x205c54c81ab178a) (w 0x30741df83c112c2 0x2a6660d86e70ca6 0xc6c5d0cba10d51 0x305443b83bf10aa)) (q (w 0x1b9c4b088870ca6 0x78e0f186eb1532 0x4ea54cc6cb1445 0x206a0d3c057034e) (w 0xf1c4558c1712f6 0x185a5e2c3bb078a 0x22ec2168c1314be 0x306c28f88bd10b2)))) (q (q (q (w 0x1af40fe82130416 0x303c1b283691156 0x22d43758bc510ea 0x2f16216861694bf) (w 0x2dda0f1c1e314bd 0xf143fd87f3130e 0x2cfc1b14a5f8776 0x17ec52f87f50686)) (q (w 0x1fec56e8b7694bf 0x1a843fa86850776 0x19e43f9831b14ae 0x297c40686e70ca6) (w 0x78c3fc88110dd6 0x1f7648687dc83c7 0x29c04f833f17f9 0x3bc08081690f46))) (q (q (w 0x1f74486808b02f2 0x297e1098956867f 0x20a456ec1a91551 0xf141e388cf10ce) (w 0x295c4334bfd8776 0x297c49086e70cf2 0x201c3758bfd1106 0x1f220f1c1e3116e)) (q (w 0x245c00d80110032 0x1bf45c58b4097fb 0x7a635086a903d2 0x1a845ec82ef0e39) (w 0x1c7427884628dfb 0x1bf433187630efe 0xbbc55084f088c7 0x1c0237ec6a10d52))))))) (q (q (q (q (q (q (w 0x94c35f8aa18696 0x1e7434686c90c3a 0x1876177809b0e0e 0x4c41a5815301b1) (w 0xf4c12884090e02 0x13c43c0877d0e36 0x14402b861d0d4e 0xc945c8827d0506)) (q (w 0x4c636b84a3092e 0x5e417a8bc302d1 0x9460458a651546 0xbd638485050a3d) (w 0x198c32a86010ef6 0xf4c175838e8cc7 0x1c0438d834b02a6 0x15c27887810efa))) (q (q (w 0x54e36b849700b6 0x118c532c5030261 0x185c32981e888c7 0x13fc28f842d03ce) (w 0x942551c55d0d8e 0x17d45518bfd0cf6 0x9463e481df06a2 0x4441a683e706f5)) (q (w 0x174409a8aa3914e 0x139c5a085050a3a 0x23d43f386a10d52 0x198c35484ef122a) (w 0x23d43f382150406 0xf9c1bc4bc3922a 0x9f412788a7069a 0x2f7438e4bc39786)))) (q (q (q (w 0x2f763928a5297b3 0x1b245ff851f17ea 0x2e5415286af0d96 0x10b42f98a3c854b) (w 0x1abc364851f1276 0x1d5c4b780aa947b 0x13fc329857302b6 0x1b5434480010d42)) (q (w 0xb7c3f48917122a 0x1d8438f85c682b7 0x6ac0f3843f0baa 0x20c428089a10b0e) (w 0x245436a815b0002 0x120adc2a30bfa 0x95431040058ec6 0x111430b85f31276))) (q (q (w 0x1a845fe86b90ca6 0x1b54344815b0002 0x241c51e82a3000a 0x23d43f382a50bfa) (w 0x649b88d9122a 0x1a845168bcd0d19 0x56e18d8665041e 0xaf415f820d00fd)) (q (w 0xc6c24c86590542 0x165e33585968933 0x16c5308b870501 0x4c428f820d087e) (w 0x306c2cb877b0a06 0x1d843858b7707a2 0x126404d879d02b6 0x2fbc15c871b0e26))))) (q (q (q (q (w 0xc6c4bd840b0366 0x1c745f586fc82b7 0x15c35686b30872 0xa0c302860905de) (w 0x83c3508b9104fa 0x293a24cc31b0cca 0x24b449d81fd150e 0x1ab636586c9147a)) (q (w 0x2f92389c6890d41 0x1ab4483471f97ba 0x1b2c364871f0bfa 0x84448a88f50fce) (w 0xd9c10989370402 0x2f6a2fecb950686 0xa02356c2031542 0x6dc2ff471f84b6))) (q (q (w 0xa0c0f08280947b 0x4d4551893e9543 0x22341dc88310336 0x4043e44aa392c2) (w 0x46c13580d3170f 0x4441e8872b0702 0x28f45428be90e42 0x25ec41882b9036e)) (q (w 0x24ec3658c03064a 0x2584446834d0d92 0x24ee3f38915114e 0x191402d861d0501) (w 0x151c35386a9120e 0x24cc2ef85dd09c2 0x147c49681e71276 0x1f9c35586af0d96)))) (q (q (q (w 0xc9415c891511ea 0x1ab4532461d9806 0x1c743838c1b17b2 0x1dea356cc030572) (w 0x1ad436a86d717fe 0x140c10a81309277 0x1c2c49d8bd90d5a 0x4c660d8c030572)) (q (w 0xa020f4c66303d1 0x180435086fd02a6 0x125c281851f0c9e 0x54e192820303d2) (w 0x54c5e6846304f9 0x300c192897b0572 0x80c5f3851e82a7 0x54c5308b910866))) (q (q (w 0xa0a0a9c3250572 0x4c40a98051042a 0x56a098cc1b064a 0x23d43f388a7069a) (w 0x54e4b0888d122a 0x90408080ef04a1 0x4c449b815310de 0x23d43f3861d1836)) (q (w 0x258444683ff122a 0xc944bd88310572 0x4c64078c031182 0x4c41e1815310dd) (w 0x2234192897b1062 0x4c640788c112c2 0xaf415d84bf00fd 0x56e2fa861682a7)))))) (q (q (q (q (q (w 0x1c1a0f4c45f0c45 0x4c449142518366 0xee4209413183c6 0x17f45d5888d1062) (w 0x26ec49942bb8d5e 0xaee45383e70576 0x104a231c9611119 0x105c18582bb1546)) (q (w 0x215dc8a707ce 0x196443783b70482 0x24dc00286890d42 0x23d43f38bc3054a) (w 0xa8c49f88d9122a 0x23ea000c4631792 0xf9c45340058952 0xedc5978337082a))) (q (q (w 0x23d43f3849910de 0xa8e3f48917122a 0x196428f85030ec5 0x13c402886a9087e) (w 0xa962cb8a750276 0x15ac3b186591741 0x1df449d82a517c6 0x1c7438d870b0eca)) (q (w 0x104a152c5970e0e 0x12fe453849987ce 0x33c2ef459791b2 0x229c1f384170676) (w 0x21bc0d382a505be 0x165c1dc83b71062 0x23d43f389230546 0x24cc46c880f122a)))) (q (q (q (w 0x24fc15d800108c6 0x6491880f11b2 0x42318bd111b1 0x455184be8003) (w 0x640788d9127e 0x2151c05114cd 0x60f188c10262 0x204a098c6870c3d)) (q (w 0xf141e3883515ba 0x78e4b088370dd6 0x20f44ca8961106d 0x78e3f8885103c6) (w 0x20ea152c31f1069 0x263a000c00103c6 0x78e48988f10fc6 0x263a15dc9650c2d))) (q (q (w 0x118e43187b310ba 0xb9c5dd8bf9131d 0x1b8433386570afa 0x102c0d98bef0dbe) (w 0x12fe19286d30572 0x219c2ae83c3067d 0x19a433386570ec6 0x2fbc36f871d0ca6)) (q (w 0x25ec20588290366 0xc941ff86d30572 0x12fc48588e50fae 0x17cc31a86108573) (w 0x165e2f58c0a867f 0x17f626984d90d3d 0x146a30ec1e7087d 0x174a327c421083a))))) (q (q (q (q (w 0x2052356c4d309ae 0x8c437ec77301de 0xd341b782450482 0x1fa633386dc8efb) (w 0x13fc36348fb8b1e 0x245e1a885f50576 0x20b407781010039 0x61c0c183889277)) (q (w 0x26a435e85050236 0x1cb43b0843f0a3e 0x1445fc877b0ee2 0xee41db88148307) (w 0x1dde3bb85948e5b 0x20ca23cc05b08f1 0x102a4ddc8710786 0x23b44c74a3d8366))) (q (q (w 0x23e44c74a658fbe 0x12fc43b4a678fd6 0x80437f4aa392c2 0x17d45f84b2f8e3a) (w 0x2aae1208aaa972b 0x6845d0c2f1131d 0x100c36786d10b1e 0x300c36f86e50816)) (q (w 0x17dc135862e9787 0x2f6632b877497a3 0x23bc2be858f0dbe 0xd9457a82110d6e) (w 0x25240004bdb86d2 0x40448b87ac97bb 0x194c2c8881d01de 0x216c33088d50482)))) (q (q (q (w 0x1b4c37084bf0cd2 0x1af42828b52897f 0x1eac40f898e922f 0x1dd42f5870096a7) (w 0x2f9e127837897c7 0x4ec09a8a750305 0x425f8bdc8307 0x1c4e1898712897f)) (q (w 0x2f761a983510f61 0x29d25f5c6b90c45 0x180a5faca6102fe 0x2fd421f4c0b8bd2) (w 0x60c39c8761037a 0x303e5fc87630ee2 0x1cb4489877d1135 0x6f40bf81368e5b))) (q (q (w 0x1ce40c18c0f00a2 0xe223becbf90ec6 0x1af40c0817d82fa 0x1df439c851f037a) (w 0x60e5fc87630306 0x89448b81e70a3d 0xc9c5508283054e 0x1ccc048808f00ae)) (q (w 0x1c140c187530e8a 0x16142be872d094a 0xffc1b086d30b22 0x199c33486610cae) (w 0x90430b418397f2 0x1b4c0c186e083cf 0xbbc172827c8307 0xd2c28286be8e5b))))))))) (q (q (q (q (q (q (q (q (w 0x1ce63b3843e8e67 0x425f81831291 0x40407787a28307 0x415c88ce897f) (w 0x2ef444f42b98306 0x1f643348867076e 0x60c15c8949121a 0xa9c48b41838002)) (q (w 0x2e5405a82bb1542 0x90439a87550e16 0x20343bd87f307aa 0x195c334840b0806) (w 0x1ff43698325148a 0x1fec5f788030f4e 0x101215cc6530fde 0x1b7a0bec3d502fa))) (q (q (w 0x163c2be89d10572 0xae640386d30dc2 0x5fe0bf81890ba9 0x1fcc1db8bbd0fed) (w 0x1ea436986df0cd2 0x40c182b9100a 0xae64b088828307 0x89413e42bb9546)) (q (w 0xef44f8888e844b 0x1ee436f866910aa 0x1b4c4e888171102 0x40c182bb12c2) (w 0x1fd215cc1830572 0x60c15c82bb92c2 0xae62f48bb28307 0xbb40ef8bf30449)))) (q (q (q (w 0x100c0d0898f1812 0x1cfc1928a450816 0x1efc15a86570ee2 0x300c1b088b3115a) (w 0x163c2be86df1156 0x1fe437085911036 0x8960c18001116e 0x16c0ff861d05e9)) (q (w 0x263c176828104fa 0x1dc43bd81a10ec2 0x19bc20584030546 0x89442c83170cbe) (w 0x300c45988ad0f7e 0x163c2be86df1156 0x22dc00087f90dc2 0x2f0c35042258306))) (q (q (w 0x22cc45687bf064a 0x43fc88b71156 0x1b6c28e42f58306 0x1ad40c188b705ea) (w 0x2242112c001044a 0x25ba17ac8c30932 0x16445ae4499866e 0xbd41dc881b0c3b)) (q (w 0x60c45b8001044a 0x22b43df8bda844b 0x22dc11288751166 0x29920c1c0010306) (w 0x161437042259222 0x14541a986c685eb 0x1d4e59084128e8b 0x1a8427784e71321))))) (q (q (q (q (w 0x192c35f47558d52 0x1df6192897a8c97 0x1ea640c81010f61 0x1dea3ecc6690dbd) (w 0xe2432481550e6a 0x1ae428d4155870e 0x9ba39ac603070f 0x18c43168805860a)) (q (w 0x2436342861e9103 0x1c3a48bc3b91035 0x1c0a4b7c43d0e46 0x1c1a381c117022a) (w 0x10922e1c7750b86 0x26124c8c35706b2 0xd341be4985824a 0xae632e82b893e3))) (q (q (w 0xde41bd826d1469 0x14409d4a359642 0x29962cd85dc80a3 0x14ac22bc03b08ad) (w 0x2bc657881349547 0x29e25cac2130c0d 0x2d645ca4bc3849e 0x198c3014b598426)) (q (w 0x2cbe1088b2e8cc7 0x42a4f6c35513d9 0xeac1b74b958072 0xaba5edc233069e) (w 0xd745aa4c0383ea 0x28761ad8a1c96ab 0x300a604c21d06cd 0xc143794c0385fa)))) (q (q (q (w 0x6942024c0f8606 0x224436988a69827 0x16842d98b74982b 0x307e2f98630983b) (w 0x15ca610c8b516e9 0x24343784c2381ca 0x30960d58134921b 0x2ac260ec8b51839)) (q (w 0xeec54a4c2786a2 0x307660e86ea9853 0x30ae07e80ed115d 0x22d42d6859d16e9) (w 0x1bc41838692985b 0x10cc5ac4c2f8dea 0x16942dc8b7496b3 0xce420c4b75916a))) (q (q (w 0x1042619c1cd1863 0x1d4c59081bf136a 0x133c37547539866 0x1ba461ac681136b) (w 0x30e62d086ea986f 0x1a9a61dc6650d41 0x1c243b34c3d89d2 0x2df62778b7c987f)) (q (w 0x14aa620c6b90c3d 0x19545eb4c438a16 0x3116280852e97af 0x1a9a623c23313a9) (w 0x13a42eb4c498b9e 0x184433b84549897 0x198a626c5f50c2a 0x82428f86b90a06)))))) (q (q (q (q (q (w 0x1042331c43315de 0x90c4574c4f8eae 0x10b43014c51845e 0x17043ad4c538912) (w 0x315e35986dc98ab 0x1a9a62cc45d08f5 0x314442c4c5b8d16 0x25b60d5896c98a3)) (q (w 0x31760168039052d 0x28261b48a0906c9 0x263c62fc6cf0dbd 0x317a586c315161a) (w 0x84c13e46578cae 0x318632d877498bf 0x2bd262bcc570c05 0x2c846274c638b0a))) (q (q (w 0xd92627c1cd037e 0x319e3838c6591de 0x263a634c6b30c05 0x102a635c5c10b7a) (w 0x1dd2636c3230372 0x1b8436f84bd0af2 0x31c636886e098df 0x15e43724c738af2)) (q (w 0x31de35b86de98eb 0x1bdc63cc3d10805 0x11745814c7b8d0a 0xd441a988ae98fb) (w 0x4ac0cb86f498ff 0x320629b853d0a26 0x1d8a641c6bb0c45 0x17122bcc5790b12)))) (q (q (q (w 0x117429a4c858f16 0x32261048362990f 0x27362c289cd1581 0x197e367865f0dbd) (w 0x2d1a560c1e106c5 0x31a436f4c8b88ca 0x3236012844098d3 0x323e05b80b90d51)) (q (w 0x1f044b383e90de9 0x2c442ef4967916a 0x259e45a87c112ce 0x2c460e681bf0155) (w 0x181a648c2090e01 0xd92649c3630d76 0x8746324c958d76 0x258e35d8962992f))) (q (q (w 0x147a64cc6c50a71 0x2a744484c9b8866 0xb7c3834c9d8682 0x1ac0ce81ad15ee) (w 0xdf414884050242 0x1efc4598c9d07a2 0x327644882670682 0x4d420281111599)) (q (w 0x99c64e87f90352 0xd941a088ef1122 0x2d1418587bf115a 0x20ec10e81fd117e) (w 0xb843104acd8426 0x6b46338b4585ca 0x32763648405033a 0x180a64fc4331441))))) (q (q (q (q (w 0x15940ab4ca18d32 0x6b4058816f02e6 0x15943ba408f811e 0x674343816f02e6) (w 0x10c4047871d0102 0x1d3412b86211942 0x2437f87170e62 0x84c1b2834711de)) (q (w 0x2d1410e82090432 0x32543df88ad1166 0x1d2c38340098d92 0x188c17882570163) (w 0x261445c845d0c3e 0x6b43fc854f1122 0x102c201819d0352 0x22ec36487bf1166))) (q (q (w 0x327c45b80091536 0x824566861b08d2 0x22c464a87c10426 0x62c383400986d2) (w 0xb8c2ec85d5017e 0x5be090814a82af 0x319a4c2c0b70eb5 0x6c4603813b016e)) (q (w 0x62c2eb4acd85c6 0x93c310869b0eb6 0x1efc45983290522 0xc2c20282e30d92) (w 0x1fe403881b10816 0x6c4202840b159a 0x32543df88ad1166 0x20ec10e81fd0012)))) (q (q (q (w 0x102a34dc3690426 0x301e0d68acd8652 0x5ba615c25f1855 0xa44196837712e2) (w 0x1f041e888911856 0xdde038854d116a 0x4ca615cc9d0805 0x17c6338c9d830e)) (q (w 0x1bfc398870f011e 0x102c1a388ef168a 0xddc3fc81a906ca 0x1b2434d88bb1856) (w 0x32543df88ad1166 0x8240fe800908da 0x2164109883b043a 0x4ca047c3690432))) (q (q (w 0xe0414a8111009e 0x7f41a0889104ce 0xc2c1e880090c72 0x22fc0d484050816) (w 0xda4109883b011e 0x275c448437786ca 0x18e41bb87f900e2 0x84c41d808f117e)) (q (w 0x23e004836903fa 0x43a1bbc5871569 0x2244133837d18ba 0x5ac1b083650682) (w 0x43e0048639011e 0xf441338bcb0701 0xd941a084051122 0x43e08787f90352))))))) (q (q (q (q (q (q (w 0x20ec34dc21306d1 0x7542ee410f821e 0x22d43e0855313d6 0x2dc02f473187a2) (w 0x1fe40d4813b0816 0x1c3c55a85750e62 0x20ec61588910dfe 0x82410e8341068e)) (q (w 0x22cc1b483650426 0x11b464a87bf115a 0x22fc1bb88bb0012 0x2604788b7021e) (w 0x10f2047c58d15f9 0x2692087cae50ec2 0x259c46147318ca6 0x22b445986631162))) (q (q (w 0xefc60e88b70f7e 0x216461680091156 0x198e1b48219043a 0xd8a3e0c21906d1) (w 0x86433788b598ee 0x16042c98c60917f 0x1adc50d88ef0dbe 0x16062c08c7092cf)) (q (w 0xda410e896706c9 0x22b445986631182 0x163457a46638f7e 0x26962c68ac692cf) (w 0x3072331c6631176 0x151429e4afd877e 0x2bf442c4c1d824a 0x22dc33188c10f82)))) (q (q (q (w 0x2bf600488ab156a 0x2ac615c12106fd 0x30b619c83311642 0x278e10c89e310b1) (w 0x23042ba80091156 0x15d435d8b970cc6 0x2e5e33188c115fa 0x22ac5cb89e306c5)) (q (w 0x230457e85750012 0x17a45f140098cc6 0x147c35c86028cc7 0x2bf610c8b5a93c7) (w 0x2e5e367865b0dbd 0x1d7255fcabf0db9 0x6400887cb06be 0x145406e857297c7))) (q (q (w 0x2f8e00d8be298c3 0x7ea638c2311361 0x290263bc2ff0606 0x209c5b9418d831a) (w 0x283e1a78a0e904f 0x8f411584270c61 0xd645484a418be6 0x2d5e17c8b569523)) (q (w 0x31e14980c7052d 0x52a5b9c357084d 0x1dc0a54ca1805a 0xd5c135837c80ef) (w 0x3296029813a9947 0xa6a0c9c1930259 0x19845164ca780de 0x32ae1ed84109953))))) (q (q (q (q (w 0xa62656c9751065 0xaba657c0470096 0x1092658c39f05fe 0x2c42659c52b01e6) (w 0x1eb2184c40f0612 0x103a65ac35706b2 0x219a65bc3a71622 0x21a265cc8cf063e)) (q (w 0x206265dc8d1063e 0x32f62ba858713e6 0x3bc1b782290f51 0xebc1cd4cbf9032) (w 0x1a143524cc1869e 0x26ce1a889b29987 0x331611482390f11 0x1a4663c23d0535))) (q (q (w 0x332e32986a49993 0xccc19c82af1041 0xde4131825f196e 0x20861aa83db074e) (w 0xde414c806f1641 0x38c0c94caf995e 0x32de133837c8327 0x1a6034844d0915)) (q (w 0x29aa5f5cbeb0a65 0x8d414d4ccd86ae 0x2ac2667c33500c2 0xbc14c4ab186ae) (w 0xfdc1bc402f8526 0x31c19e4cd184c6 0xf446664cd38526 0x124025837c99ab)))) (q (q (q (w 0x33662ba86e499af 0xdfa66dc58d0dc9 0x1bca66ec0490096 0x8645164cdf8d26) (w 0x1ba2671c66519c3 0xa843284ce5878a 0xec22a46518d0e 0xdf40cb837899cf)) (q (w 0x10c421b894e99d3 0x33b65cb8c6e99d7 0x14fa677c5e71559 0x2ac2678c513024e) (w 0x17cc13a4ab1802e 0xec14d861505ee 0x33ce007802d18ba 0x2c42167c2cf0d05))) (q (q (w 0x33d620884130662 0x33de19c80610535 0xde267cc3c10ea5 0xfb61aa826307da) (w 0x1d60638075052d 0x2c865908b4b0155 0x2632233c04d08cd 0x1b0c590498d99ae)) (q (w 0x1b141b9853e9643 0x1ae44b2861486e7 0x10b423b4cfb8bca 0x307e31b8c1e99fb) (w 0x33fe08180f10f49 0x32ba680c5b31711 0x32be36182670c72 0x340e1ab83590f49)))))) (q (q (q (q (q (w 0x268a521c63b1485 0x268e1338639195e 0x18c419c83311641 0x18e413384651346) (w 0x281e11a8a069347 0xf6c590c35506f1 0x329e19c8ca6995f 0x14ca682c267183d)) (q (w 0x2ec3524c419882 0x32c447346a5817a 0x58c1ae8017001a 0x6c00c878882c7) (w 0x1e4c2e248e79236 0x341e27484769963 0x4c2039c0c900e5 0x4c63b7877b08be))) (q (q (w 0x4c2684c1f504e1 0x4c628185050e12 0x239e48d801111cd 0x102c1e981b90e0d) (w 0x1342344d0b8806 0x11ae026846a88d3 0x31fa26ec04d09b9 0x21945bd4c7f869e)) (q (w 0x2dee07b8bf090cb 0x2a225fc105097d 0x23ac45440a9813e 0x1c96022872491d7) (w 0x2f1a24cc3bd0931 0x18ec6644bc78be6 0x1a631d806897e3 0x2ac2503c335140d)))) (q (q (q (w 0x18dc5204ab1802a 0x279e52189e69483 0x2d4a4dcccd71371 0x24645334a43904a) (w 0x2d4e00b8c2694cf 0x43a613c00f1899 0x1b34620410f883a 0x15ae36b856a9883)) (q (w 0x1c0a2e1c4d70b85 0x135c63547038082 0x2df62698b7c989b 0x3152627c3bd189d) (w 0x10746754c5589ae 0x55e1eb815698d7 0x2fea5a0c4d91681 0xb9c3aa4bfb89ae))) (q (q (w 0x2f965fc8be48eab 0x58a586c3291619 0x5451340138026 0x289e00a8b5282c7) (w 0x1b9a5a9cbf917f5 0x1b043074bfb8b42 0x33ae1d8839a9993 0xd6c2fb822715d5)) (q (w 0x2cc659881ba95d7 0x343610882010e01 0xde40fd82ff07f9 0x16243724d0f99d2) (w 0x46a689c66d1a23 0x1f4a68ac7210e56 0x57c1cd4d178426 0x3bc11687b09a33))))) (q (q (q (q (w 0x347602d88989a37 0x278a68fc08905b9 0xd443d449e38866 0x3bc1b58d2186de) (w 0x1b4c4f44d2382d6 0x13fc28e4d258cca 0x229c65e86c71a4f 0x177a65ec8911a4a)) (q (w 0x33c65e88a312f2 0x106420982f90676 0x1ea463888a503e6 0x32fc0808d1b10ae) (w 0x5ac0778d211a46 0x74465e88a285f3 0x346c42b81f305f2 0x31c44528d210202))) (q (q (w 0x5ac0778d230f52 0xcee1ee839c85f3 0x22a44bcc3e10731 0x1ea40f782f9197b) (w 0x5ac0778d211a46 0xbe4082889e85f3 0x57c47b8a0485f3 0xf244cd47a98762)) (q (w 0x16842d9889c940b 0x13ae02c84ea997f 0x14aa4dac9b50dd1 0x287268dc4430b6a) (w 0x16d400d4d238762 0x34a633d801a9a4b 0x6a695c67d0035 0x34b600a800f0f52)))) (q (q (q (w 0x2bb4697c08b0035 0x5400787a90762 0x3c3d48d2e9a63 0x34940bc4d2f802a) (w 0x5400787a90762 0x8bc33d8a689a4b 0x34ce192883694d3 0x34d61178d2905b5)) (q (w 0x236a69bc3db1151 0x214c1e88d399706 0x20e45f488929a77 0x6641e88d3b07e2) (w 0x542688d31155e 0x34c61d88418955f 0x224a69ccd3910a5 0xfc441c8d3b9706))) (q (q (w 0x34c269ec3d11a72 0x65400a8d3d0eae 0x34c66978aaf1a4a 0x2bb269ec3f110e5) (w 0x34940ca8d3116ae 0x34bc1d88015155e 0x2bb419a8a00955f 0x2abc50e4a01802a)) (q (w 0x9845754aaf8762 0x24fc46f88a695d7 0x34963bf84f096af 0x3c3d485b90035) (w 0x2d5c1d886ed002a 0x2872698c3b10556 0xaac5ab4d3f87a2 0x133c0bc4b578762)))))))) (q (q (q (q (q (q (q (w 0x34c46958b569a83 0x2d5e00780150f52 0xe64698c3d11a75 0x350e1ad8ada9a77) (w 0x1ea455780170a2e 0x28726a2c015001e 0xec400a8b1107ba 0xaac1d88cbc87bb)) (q (w 0x28940864cbd86b6 0xb4c11683dd197a 0x3c1d88017112e 0x2abc69782ab002a) (w 0xf761358378821b 0x351423289c10c65 0xd6c2fb826b11be 0x2f42512c3b10556))) (q (q (w 0x34d451286431382 0x5400787a91a5e 0xaac1d888df15d6 0x2bac41c89c186b6) (w 0xaac08689c11a76 0x2292086c35b0762 0x1ea41558d2f1a6a 0x27041d88015001e)) (q (w 0x9cc46f88529383 0xaac1ad81fb18ee 0x9cc0fe8ca884e7 0x2872139c84d109e) (w 0x9ca427c3b11a62 0xaac57682d303e6 0x9ce427883883e7 0x280416d81591a81)))) (q (q (q (w 0x7cc2688273044e 0x34bc69a884f1a46 0x5400787a90556 0x7ce6968b570762) (w 0x225c16981ed0611 0xaac1d88d2f002a 0xf7c0e6841884e7 0x225c4bc869104e6)) (q (w 0x54155835b03e6 0xf6c13941f38762 0x280446f86911a72 0x34bc15581f311c6) (w 0x7ce1d88d3f0762 0x13a434f410d821a 0x33a41f680aa84e7 0x30cc1ef8cf48613))) (q (q (w 0x1bc448d43df874e 0x169400d44df89be 0x1ea61278cae8d23 0xdea348c5b90d21) (w 0x2e545d2484f8222 0xb8413f48e38776 0xb8611a8d1e84ff 0x1c2a48dc1250a7d)) (q (w 0xc5c60c4a018372 0x23bc6448700944b 0x174388870695db 0x2d5e10583688e23) (w 0x9ba5cac11d06f9 0x17ac0f54bd183ea 0x17ae287842883d7 0x1b92058c0b104b5))))) (q (q (q (q (w 0x1b92619c6670b26 0x199c6884c898cce 0x33d622e852e997b 0x5f437085651619) (w 0xb2a688c3890806 0x1c243b74d1f8666 0x34b60dc8acc9a47 0x2aa2697c3c91311)) (q (w 0xecc3744d31836e 0x34e61d786ea9a6b 0x30a269dc3b30ddd 0xd541be4d3f869a) (w 0x16842d988269a83 0x168c5fe45b78b6e 0x168e49188310b6a 0x2eca2dac6ab1489))) (q (q (w 0x150c4a14d458cca 0x35264b0883a9a8f 0x352e06480cf0531 0x17cc52089e700e9) (w 0x3536185829a80eb 0x1d26a7c03b0a55 0x290452640758c6e 0x26d42d288e6949b)) (q (w 0x22c01c82d29aa3 0x35466a886ea9aa7 0x355640e85a51199 0x2862055c4df0155) (w 0x137c4b84a1989be 0x26e626f89b892e3 0x27ba4f5c4df13d5 0x137c50549ef89be)))) (q (q (q (w 0x2c5e26f8b169417 0x6a268c4df09a1 0x137c44b401b89be 0x58e26f8162912f) (w 0x623abc4df0ead 0x137c008401989be 0x2f4e26f8bd28023 0x2ef251ac4df1469)) (q (w 0x137c5884bbd89be 0x313e26f8c4e9623 0x20823a9c4df0ea5 0x137c5f1482189be) (w 0x33e626f8cf897c7 0x632616c4df1859 0x137c557418d89be 0x34a626f8d28955f))) (q (q (w 0x2c62695c4df1a55 0x137c4d14b1989be 0x270626f89c09347 0x4320f9c4df03e5) (w 0x137c184410d89be 0xf7e26f83de8613 0x351a26fc4df0d21 0x55c20246918a16)) (q (w 0x17642af85c682af 0x355e00d87a09a8f 0x233263dcc7b0d4d 0x261c2004d598b66) (w 0x356e1e4899c8803 0x319a6aec1930735 0x26744384d5f85c6 0x1bac2d287dc9ac3)))))) (q (q (q (q (q (w 0x20ca6b1c3c9136a 0x20a26b2c9350b62 0x2ef26b3c91f0b62 0x25d44514c4f989e) (w 0x35ae2a185369ad3 0x1d7a6b6c3550d8d 0x29144984d6f8036 0x35ce135898c9ae3)) (q (w 0x176a6bac3d11705 0xd544fd4d7789e6 0x113c33d861893f7 0x35ee6a787889af3) (w 0x26d46bec5a111cd 0x19dc3734d7f8dd6 0x6c2124d818b66 0x113c6c1c7cb0032))) (q (q (w 0x40c00e4d8588a6 0x36264b088ba9b0f 0x18526c5c011048d 0x6c00e4d8d884a) (w 0x355a6c7c0190022 0x32026abc0110032 0xd645b94c8188ca 0x35f62d98d7c96e7)) (q (w 0x346e28585431a35 0x24e26c8c9611185 0x7f44ab4d93948a 0x365e13180aa9b2b) (w 0x168e28c85b70b45 0x36661338b73183d 0x366e1f883550701 0x1b1a6cec5b31b1d)))) (q (q (q (w 0x18dc2f98a391b32 0x36863428a2e9b3f 0x99c318802f16e5 0x1b2c495402f8d86) (w 0x2cf4410492b8d92 0x9ce34282729043 0x2cf631984dd0c5d 0xa42640c5471901)) (q (w 0x19465084d10072 0x369631b89e69b47 0x30f262ec26718b9 0x1b40554da7864a) (w 0x9b409080aa80db 0x335c58b837906f6 0x279612f89e49b53 0x36ae66b8b1713d5))) (q (q (w 0x18c2599cb330d4d 0x3d43ae4dad84d6 0x330e2708cc29b5f 0x2cf26d8c9711629) (w 0x2fec6ce4db38d1e 0x2f8a6dac94d0dce 0x6c3c84db7936a 0x100a6dcc0110032)) (q (w 0x261c4a04dbb862a 0x36fe00c87b49b7b 0x10124efc23713bd 0x25d43fb4dc187a2) (w 0x3716270847c9b87 0x70e0e981c30155 0x114c6e3c2430c2d 0x1194222848c88a7))))) (q (q (q (q (w 0x99c6164dc98c6a 0x276609089d89b97 0x317460f8b7306f9 0x10c0584c5d84ce) (w 0x19e460b86a88163 0x16e40084dcd8ca6 0x374657988b89b9f 0x2e826e9ca9b0fdd)) (q (w 0x34b46d38657034a 0x36fa5d0ca7f1706 0x18526dfc0110036 0x16cc6df4dd58076) (w 0x37662a58c8a9baf 0x1b0c1338da51b31 0x376e07e84269b33 0x1bd41838db1162d))) (q (q (w 0x152429e804d0de2 0x41c3ae404d824a 0x5c6b94db181e6 0x36b62fb8dac9ae7) (w 0x377628981270a71 0x21c4116823f0f11 0x377e0fe8283062e 0x378607480f50f45)) (q (w 0x378e07480f50f41 0xd5408680e91b5d 0xd5466b8a189b5f 0x379e07587a29bcb) (w 0x37a64ea823f045a 0x1e946f5c961115d 0x1ba42748dcc9bdb 0x1b442178ba09b9b)))) (q (q (q (w 0x24fc17a85851616 0x2d6449c8dcd085f 0x23e448c88531212 0x230a5d0c88f0fd6) (w 0x223c429887114ae 0x24226e6c3c9076a 0x23e448c8853085e 0x10be5d08dcd0fd6)) (q (w 0x24925d0c0f91bc1 0x10be2178de181f2 0x214c6f7cad91065 0x2c0c3ed442f885e) (w 0x2e726f8c041008a 0x35c1b24b9d89aa 0x1fb46d74df38232 0x214c5ab88711b22))) (q (q (w 0x20cc1bb89249b5f 0x223c21785511b5e 0x36be1d9899a885f 0xda26fac34706c9) (w 0x6b43834df79a1a 0x10bc49a4df9833a 0x37ee35e8364885f 0xd92217c42f11b5)) (q (w 0x4941be8dfd8682 0xd0453c4dff84ce 0x7f418583630806 0x1c431c89d70532) (w 0x3e42aa4a7984ce 0x38062178a791bfe 0x223a701c0f50f49 0x2445e4e019c02))))))) (q (q (q (q (q (q (w 0x2f340a38ac49c0b 0xc2c1e88c4d15f6 0x251c6258d2d062a 0x24e40d8840b080a) (w 0x23e4419892f1212 0x29e42338c1f0fd6 0x1e9253cc2671bfe 0x29e44474dff940e)) (q (w 0x10be49a842f1c02 0x236a53cc587152d 0x380607b842f885e 0x20ca703c0fb0eb9) (w 0x37041bd4e0992ba 0x20cc0d88141069a 0x10be49a8e01085e 0x380607580fb0f59))) (q (q (w 0x9c2217c42f11b5 0x382e1c0839905fa 0x38361c081f50731 0x14d2023c04700d9) (w 0x208a036c041008a 0x38347054e0f88ba 0x2ddc46183d11c17 0x239a706c85314ae)) (q (w 0x2f84708c5a50b72 0x295c6b04e0d9c1a 0x24e470683551186 0x24944848dcd16b2) (w 0x214c21785450a96 0x6e455e4d61911e 0x82c552827d034a 0x2af618b8a5716ee)))) (q (q (q (w 0x271401282550e21 0x6941098ad318be 0x356c1928be91272 0x24643f5812f015a) (w 0x28646c8471188da 0x2af443887ed0e22 0x3642388c7eb1232 0x155438883d116c6)) (q (w 0x24f455e88711a5e 0x1fac48c8853085e 0x321a388c88f1ac2 0x24bc48485c1030e) (w 0xc442a285510e0e 0x102c20289250646 0x6c41bb8df51bee 0x214c49e87111066))) (q (q (w 0x223c3f588f91232 0x2d45984711885e 0x1c463888934938b 0x1c4250cc5a51b9d) (w 0x24fa388c8db0282 0x24943888b3198c6 0xbc43124b638a8a 0x1c8418882550806)) (q (w 0x13ac2e08df30e56 0x242422e852f0a66 0x24bc4928dfb0aa2 0x2cc43f58919127a) (w 0x1c44217812f16c6 0x236c49a888f10a6 0xde417e8d0889d7 0x9c40f6836e8e23))))) (q (q (q (q (w 0x4944f8837b0606 0x7b44f84271869a 0x2d8e5d489f09663 0x2ea612282310039) (w 0x100c0d883171375 0x9c41bd83d1080a 0x24d4275834d024a 0x9c6217885311b6)) (q (w 0x140407b8bab1065 0x9c4643c92f1377 0x2492138c93509d6 0x13ac1388d0981fe) (w 0x97c214853e84e3 0x37b2275ccd706fa 0x3d4275835706aa 0x365c1bf44eb81d2))) (q (q (w 0x14c445c4d6199ba 0x373610b87009b2f 0x373e07580fb0f41 0x37b611482390f41) (w 0x37ce11482390f59 0x95a6fbc0e90039 0x37da706c6ff0e92 0x8e400e4df781ea)) (q (w 0x98c1484e138452 0xddc27588329c2b 0x13ae49a8125111e 0x33c470bc0fb0f11) (w 0x26dc492846909d6 0x13ae09285450a96 0x21c2678c94110e1 0xcd40554e1999c6)))) (q (q (q (w 0x89c1488e1b865a 0x3a44db87889c3b 0x20cc0a08e1f81ea 0x388649a827106ee) (w 0x32320f0c1e10c45 0x17ec62c84b90f36 0x13a43aa8d070d0e 0xa4414b830b0c7a)) (q (w 0x117448c88f90fd6 0x93c519893d1212 0x170435e86b90c46 0x51c29a85331882) (w 0x242422e8ae70222 0x51e49e89250aa2 0x1e240d88dc11379 0x3e407e80ed1066))) (q (q (w 0x24bc7108925028e 0x24d4217827109d6 0x3fc2aa414791b6 0x15444dd89248a6b) (w 0x24d40a3888f0a6a 0x10bc13884eb125e 0xc5c105827a828f 0x1b145b98a8a84e3)) (q (w 0xecc1aa8e0a84f7 0x13ae25c810e885f 0x21ba29ac3af06dd 0x15c428b479b8756) (w 0x28ce0c385309377 0x3562573c0fb084d 0x35041fe4c418b42 0x12c05180a519ba)))))) (q (q (q (q (q (w 0x3d42134c598092 0x35660928b47136e 0x4740a580cd1371 0x123422689c31322) (w 0x1c431d89e5091e 0x112431d848c9c17 0x3a46ac4e2180e2 0x18dc52089d69ab3)) (q (w 0x3f43d64e2384ce 0x376e0768dda9c4b 0x17d4687839303f5 0x2b9a713c25f199a) (w 0x2b9e0928b47136e 0x20cc4b081f31185 0xf245f041f386ee 0x21c42ba8585127e))) (q (q (w 0x3d4074878897c3 0xddc41981f31c53 0x1fac48c8abd10e2 0x7ce429893d11b6) (w 0x24d255ecbe1152d 0x27046c841f383e6 0x2d5c43880f50f12 0x2cb4429890916b2)) (q (w 0x38a24e0c1251bba 0x84c4ab88c3021a 0xddc4198871157a 0x2cba55ec92f16ae) (w 0x270455e4b2f97de 0x51c1bb883303e6 0x14e20f9c93510a6 0x161c64381251a4e)))) (q (q (q (w 0x223c49a80f71066 0x230a0f9c14703e6 0x161449f896113fa 0x35644978a970aea) (w 0x7cc49a83771066 0x3dc44749c1828e 0x2b9c54b892e957b 0x24d455e88330b0e)) (q (w 0x223c0f9814701d6 0x2d5c43841479382 0x7ce4b088c3021a 0x3e40a3c1471249) (w 0x236c49a8def1383 0x15e438e4abd90a6 0x1af456f89bc8af3 0x3b407e83650f12))) (q (q (w 0x24bc22e840507a2 0x6c44848469183a 0x2b7e49e80ff111e 0x49460e89b71bb5) (w 0x1e240fe89c695cf 0xc2c07680fd06d2 0x6c456f80710816 0x223c4e08833126a)) (q (w 0x236c0a38abd01fe 0x1945628362938f 0xde408e87890682 0x10141e88afb199a) (w 0x271c133840b0616 0x24d44e088330362 0x2af407f888f11b6 0x9143d84147828e))))) (q (q (q (q (w 0x91411887789383 0x21b42198860938f 0x181e21d8606957b 0x1d7a562c6791a69) (w 0x201256fc0190022 0x2016318862d03da 0x10e459284bd0c11 0x3076691846097c3)) (q (w 0x1ac24e0c2311381 0x9041b74d2396ee 0x6945004d27869e 0x35662d08d9c9403) (w 0x1726cec0f50ef1 0x8543034ddb97e6 0x26b401e848c8c0f 0xf1c1e48854807b))) (q (q (w 0x256e1ae895a9bdf 0x1862715c19502cd 0xd6c3634e2d889a 0xe64715839e9c5f) (w 0x1bbc33e88269c57 0x38c61d9850d0b6e 0x2abc28781030851 0x38960768e24955f)) (q (w 0x38ce477820506c5 0x20641e380ef1a41 0x8a411c87b09a43 0x348640c8d2101de) (w 0x26cc07d80eb0f61 0x8d414a4e35875e 0x38e64d98e009c6f 0x26cc07580fb0f45)))) (q (q (q (w 0x19942748b6a9c77 0x1c1c64b83689c7b 0x115e22b8c429c7f 0x72720c6370c29) (w 0x67471f4e4381d6 0x391e33e86ec9c8b 0x3f44cb4e498b72 0x392e0758e16932f)) (q (w 0x392a726c3c71311 0x31c470b4e4f9366 0x51e0a388a89ca3 0x2392591c1fd1645) (w 0x1086210841d0a3e 0x15c02d820117c9 0x36fa729c0230426 0x10f272ac5b90b4a))) (q (q (w 0x15f46064e578eca 0x23ba606caf506ca 0x19dc3774e598876 0x397633e88cc9cb7) (w 0x2dea72fc2ed0c41 0x311a5bdc3c71366 0x4043bc4e61869a 0x204c41a810d01de)) (q (w 0xe40f7875c9cc7 0x316606e8ba518b2 0x345272dc5b91cb5 0x8cc55d4d158082) (w 0xde01b84549577 0x20c229ac34f0a69 0xd344c14b87970e 0x7d425581669307)))))))))) (q (q (q (q (q (q (w 0xde41cd83990242 0xd3407b80fb06f6 0x1de20fac98319ba 0x399641a823f045a) (w 0x8cc11482390ee5 0xebc3cd4e659cca 0x271e11d89c68f37 0x1b82733c0dd0741)) (q (w 0x140467a4e698afa 0x39b607b882e9cd7 0x271a737c2290f91 0x381a738c53501d6) (w 0x154c58a4e078bee 0x380e0748e02962b 0x3992739c31f1875 0x14c0154e7581d6))) (q (q (w 0x1162015c07b0436 0x195c606407b8992 0x39de02d8280981b 0x39e620e84230c05) (w 0x2e1e41880ef170d 0x94238fcaa10e3d 0x16c44fe42518342 0x39f633e889c9cf7)) (q (w 0x2b7e4308d2b15bd 0x35be00c80111add 0x391273fc2b50d01 0x100c2028329062a) (w 0x319c1288acc9c8b 0x2aec4154c6791de 0x19ec5c44abb90d2 0x271601f89c49d03)))) (q (q (q (w 0x3a0e07b8bdb1029 0x1f22742c1111605 0x147a743c0fb01d6 0xda435e8c670052) (w 0x6b42054c6786ca 0x12409480aa9d13 0x12ac4aa81669d17 0x337429a80fb03de)) (q (w 0xebc66083991306 0x12cc278495586aa 0xa02259c6a10d4e 0x10c3d78cc1864a) (w 0x3dc4aa4e8d807e 0x3a3e035829092ab 0x2f724efc5f313bd 0xbf45e84bdd869a))) (q (q (w 0x2f462d48d5885fb 0x29a26acc0f71c05 0xee417c4a698bea 0x380e2d28a0485f3) (w 0x276a1eec35707b9 0x1b3467749db8c6e 0x349e1d58d2699df 0x2e7250bc355142d)) (q (w 0x1b347354b9d808a 0x39062f98e409cd7 0x2c52724c3c91c91 0x17cc6d24b1583aa) (w 0x2b0e2a58ac29b4b 0x38726b9c3571ae5 0x9dc0c14015802a 0x33ce11e8cf28307))))) (q (q (q (q (w 0xc22328c6d50ca1 0x18dc62e430999ae 0x335e0058da298bb 0x343a331c4230cc5) (w 0xd5c7134d0f86ae 0x31661a68c589b47 0x394a015c4370055 0x1abc0984e1d807e)) (q (w 0x2b0e31c8ac28263 0xc22328c6590ca1 0x8ac6d1430986aa 0x4c628081309b47) (w 0x389e1a68e7513a9 0x22144458c8b10f9 0xed41d988149117 0x277e31b89de9917))) (q (q (w 0xdf271ace3510e5 0x37545b44e5383da 0x4400d875c9bab 0x39e07389ba9ceb) (w 0xe647308c0306fd 0x17e24ddc3af069e 0xe43ae41f983f2 0xdbc4d98cdd024e)) (q (w 0x2504358412786f6 0x1df4152840a8bf3 0x1d3c3cf42a58352 0x11402186228f3f) (w 0x39be11c8e6e99bb 0x1bba5e1cbc304f9 0x40c3da4d2b9a56 0x34646df4e9181e2)))) (q (q (q (w 0x6a749c3550762 0x143407e842914d2 0x18ec4cb89c89d2b 0x157c283852e932f) (w 0x353c07884248a0f 0x41c3ca4e978a56 0x32ce6a78cb29d33 0x187a6c3c0f11b0d)) (q (w 0x3cc00e4e9b8bda 0x35409a4e9d820e 0xeb41d5881481ab 0x205c1d888549d3f) (w 0xf0c41a4ea19d3e 0x110c6c14ea39026 0x1baa221cd4f0a56 0xebc3774d8397a2))) (q (q (w 0x3a9e1a68a709d4b 0x1c02754cd191139 0x85c1b44e339c66 0x3ab608688569d57) (w 0xb8201bc4cd006d 0x7ea005c00b1c36 0x9e409c425d84ba 0x13363688e6885c3)) (q (w 0x2c2a644c58f1911 0x2c3270dc58f0872 0x2052734c4cd1912 0x2f6c4d986fd0202) (w 0x29fc73146fd9d3e 0x198452546fd8dfa 0x283e507831897b7 0x1bf42c88171029a)))))) (q (q (q (w 0x536205831f07a2 0x22a237ec6730dc9 0xe6c1cc86f518b2 0x2e3e1d68b8e98b3) (w 0xafc15e802700fd 0xf445c78c58804f 0x5340d483ff069e 0x1bf62c786fc829b)) (q (w 0x2e3e47487db131d 0x31125a8cb51145d 0x2c3451e4c598d96 0x133432b8c89131e) (w 0x1354622890e947b 0x24643f58a3c9cc7 0x230c1e983d511f2 0x28f20a6c14d130e))) (q (q (w 0x28f67468843107e 0x2b325c7c90f171d 0x13344a74e9f8366 0x30160c08c049d5f) (w 0xda451080291819 0x24643f58af50b1e 0x261c4544c0d91f2 0x3036606888e9d63)) (q (w 0x33ba0a6c987029a 0x6dc1eb4eb3849e 0x3ade0fe8b909d6b 0xb5a75cca7f1095) (w 0xebb8106 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(2,623990696652070370195480543372),(4,837725059920863261),(5,71333560112250490971201669),(8,14631403653),(9,986391685037916307),(10,6383334649110935617672),(12,14631403667),(13,14631403683),(14,1008895386771816544),(19,663568504858214719061443706896),(21,3726571090403085459461),(23,8560329682332482404521),(27,116561655931021),(30,574473094970082794893888233608),(35,905319193217540233),(38,9408852905719020052633),(40,22542136057861),(46,9740205143287027277828),(47,9740205152083120300036),(52,8449545644995675234437),(54,64877494984711),(57,941344691298836612),(58,69823915592343439161884818),(59,534850549461091679044652630148),(60,3984699404446899347473),(61,1139536064278995076),(71,563003283292323869),(77,14942214005766452543494),(84,846779546229547167),(85,95668115996806),(88,30830486299435568262791184),(99,1044928033423917201),(106,17593998188563),(115,117661972979867),(134,102815948365981),(135,207996898847158477818741964804),(140,1252017190694215698),(141,1252047977422446610),(147,64986773413811675177828521),(149,819742003801809042),(150,963857191877664914),(152,140212619938585350100124480939458646032388),(163,1144037463540572278),(164,13423091849),(166,562996687028084761),(169,663550369827195340507324743684),(170,1360493835177742709519972781484735790412169234),(171,119687235224565491083509766),(173,1062975419295498403),(177,6899906537418279641241),(183,7969817686545936883848),(190,549474892626935839),(191,53332488216599),(193,8117522257818525302825),(198,797232802361991302),(201,117658147291287),(211,22541934731281),(225,869290396399902854),(240,4353895526037841027107),(241,564532698138107373520033136656),(243,8707894651363544965293),(244,98531808194118316653608998),(245,3726467505962992566307),(249,1144003926086295593),(250,7010609527556194869401),(252,126459139874987),(274,554629177676250378731163729936),(292,1026919682631073957),(294,869298094726373530),(296,119686534126683053747281926),(299,1324083581899038754),(300,1324114368224616482),(301,1324114368627269666),(302,68310876637340193592213667),(311,819750800968704162),(312,2398315445104255746056),(313,131398888071241),(314,1035927981531652258),(317,7969961814379738636420),(319,220702223016165384),(337,216197523877076997),(338,774711499246772249),(348,58830650449961),(349,98966247530520),(357,53199119357137852752724021),(358,968378385771675795),(359,1135037411917013169),(368,1807965587151371051030),(371,647216),(378,68727664812117),(380,106115087376541),(382,100067035119783),(388,842273746974982288),(396,12752093228),(405,1582186420220897410657437207363590),(413,7121289991997915218074),(415,1062976521022021796),(441,968382783818195111),(443,53332018634781),(451,54432000286788),(458,563003285439946788),(459,8449410519962276364451),(491,6510207008),(494,127006345191587),(495,869297543762387078),(502,102816619552937),(512,140192095010848),(525,89070240825411),(528,1736771),(530,887298196832829572),(531,109412279795844),(532,950348591616016516),(533,1022406185653944452),(535,626467180123635282033375510678),(542,11953868503918762827780),(543,11953940561512800755716),(544,11953940565911115702276),(545,8117549295912521187529),(549,8560248627436069265541),(553,8707894651364685750405),(554,954875284611965060),(555,68916889258322026468835528),(556,1026937276964839556),(559,179226167279687),(560,179227241021511),(561,425883413369146834369548369936),(563,14362935495),(564,15436677319),(565,15436792007),(572,328801260268757017),(588,8707732492637753811089),(594,14942340130748496445506),(595,923326993851793540),(597,986377388634980484),(598,89070240825423),(601,12396707466273219805200),(607,99516675235924),(612,16980222149),(614,8389353557),(616,105015240040582),(621,114912656949392),(622,128107467563177),(623,139103053308061),(629,269896318663066720822047588356),(632,12396644407632368042000),(636,123159329734856),(637,139100369035427),(638,123159329734800),(643,531475889428029510),(651,981902380739747986),(666,139100771754148),(693,50033483800605),(695,66801232054392092378579076),(700,20771337609745775615846075549136060422),(704,8389353501),(715,59380406231075),(721,121510330073116),(730,8389582949),(731,139103053717532),(737,8032096675049588280127517135863814),(738,1576312652513886238),(739,1576312102422495262),(757,959382729979379844),(760,14647192232167689969698),(764,9334903781136771039260),(766,884815),(767,292766414593712160),(771,454917444138770437),(777,8707903660212067082409),(782,8389304349),(805,4501537039771236974642),(807,6174711875),(808,481941791554625581),(811,1024107),(815,8389484589),(817,250093812170447533423001124868),(826,436899747496984607),(838,1648378493627318318),(840,1031445275377049801),(841,16040902830),(842,17047609518),(845,6778429481),(850,60480387555345),(854,6510313551),(856,1139514621720625180),(893,2028404381750012634529708617285636),(894,68725181620269),(895,14499438098204019703812),(896,14647012050793696116740),(897,1764762774112797123438590556241924),(898,14794766178158820032578),(899,14610172612439680614406),(900,15089733908562725355524),(901,15089787958356128956422),(904,8486358058452854857896),(905,59380808933417),(906,3219725),(908,3350797),(909,14351918195407746891782),(910,14462598659850004201478),(911,10847144908894574551048),(912,14794640053176776130566),(913,3219781),(914,3763523139640452431888),(916,3252503),(918,61026049794084),(919,1837529677976879150),(920,139100838273117),(921,4501537032622934810643),(922,486444291267928132),(924,15052993565896005427204),(928,3219749),(929,3252517),(930,124259512262803),(931,3350821),(933,3252519),(935,3350823),(937,7121289989798489202822),(938,267426181904570926632681062406),(939,869292046472691846),(941,23576378033472625478598662),(942,801729803912790148),(943,900808995714924616),(945,14499618272979467206722),(946,3252549),(949,3252551),(950,3285319),(952,14352044320389790793794),(953,774708206148550700),(954,14610298737421724516418),(955,2150173130585465956269840052797468),(956,756693807639068712),(957,15053020595190753755202),(958,35736879603737),(961,1819515279467397166),(963,1139514621720789020),(964,139648849559684),(968,1026909785281298532),(970,729668911339962396),(971,2147688455),(973,851283146057941036),(975,3006759),(976,963859390498111574),(977,954852191243370580),(978,810737003167514676),(980,106115422937127),(982,864780198695960640),(984,100066430959748),(986,729666712316706840),(992,6778429485),(996,1134996176338190460),(997,14631403655),(999,959370085192925212),(1001,11419197076555677939049360733958707010131013451780),(1002,14831755317),(1004,8389607469),(1006,119860996178004),(1008,8080516166485946712196),(1010,14610384315710249123869),(1012,68727664771149),(1023,8412471988114417819676),(1026,70126220951332925597876389),(1040,869297544702009501),(1043,119860458913820),(1056,1026913082406707240),(1058,119860459012136),(1063,104465887019031),(1071,4501537034272000852003),(1074,119860459044908),(1085,4501537037571811065906),(1088,70126220951332925597876386),(1093,534845411969048621400455708724),(1099,58337570675921678262050950),(1102,14631403702),(1111,837758600931737658),(1114,68726724927524),(1119,68726255165485),(1123,62870636635070970534658181),(1126,119860459208768),(1135,1148521271623344298),(1137,626461740068109465145184551058),(1139,17047437516),(1141,1144006124372000887),(1143,14647012061241271173124),(1145,986394433817075869),(1147,986391134744920196),(1149,68727664713805),(1158,1148482783078531142),(1163,7121294495048188510236),(1165,968389381894627481),(1173,15436791927),(1181,1008905833205727260),(1184,4362584109),(1185,8449599696438547857609),(1186,436899197472735261),(1187,53331481591837),(1188,8389492795),(1189,139104060186805),(1190,139104060448981),(1191,2150158270771006118228631549427716),(1192,864796144299327633),(1193,139654957113532),(1194,9334908288042853114009),(1195,3959857188),(1196,126459139874981),(1197,124259512311955),(1198,53330676531229),(1199,53330676531225),(1200,483381),(1201,55531981414441),(1202,13221142610),(1203,68725986730013),(1204,55528894382125),(1205,29140413947945),(1206,563003286043729945),(1207,9777152703221035737092),(1208,1013405584475758726),(1209,1044931881915711525),(1210,17114341559),(1211,118761685950662),(1212,9408708775686597656746),(1213,35737349365785),(1214,100065961246871),(1215,1071983720276500646),(1216,436900846606229533),(1217,855784546662293651),(1218,193137688850221267516594921478),(1219,2089023),(1220,139102516641949),(1221,125908175700131),(1222,7896030720147173081234),(1223,2150158270771006118235229424582662),(1224,887309743919513732),(1225,8449514108801221181593),(1226,139102986444981),(1227,69218862391229365362040966),(1228,8412530542063915925548),(1229,1139536614571606189),(1230,139103590383789),(1231,7121258459103539544200),(1232,53332018757661),(1233,69823399088026170202333318),(1234,68726255525917),(1235,68726725189661),(1236,5839167556),(1237,139103590424749),(1238,574473094970082794893887996036),(1239,17114341563),(1240,103366241058979),(1241,103366241099939),(1242,16980222140),(1243,100616656674966),(1244,824256599149428880),(1245,76471568695647052710092950),(1246,855784545857069206),(1247,869295345141883030),(1248,1031424382374027410),(1249,574469467638996418572978274436),(1250,237708063293524588113074257929),(1251,1031423831544315944),(1252,8560320698775009566884),(1253,104465886789779),(1254,8389402709),(1255,8389361723),(1256,68725181472797),(1257,88521357598816),(1258,1139510223473844388),(1259,8560329682331811217544),(1260,1148518522240098457),(1261,1040457421158719657),(1262,1076457628526428294),(1263,1139537714687090857),(1264,1062977070912282820),(1265,59380406591561),(1266,8560320675132556468360),(1267,8560320698772056490117),(1268,563017030879158357),(1269,57430728741759516167766150),(1270,106115422937238),(1271,1148524020670529670),(1272,100617462005910),(1273,139102986346653),(1274,139103321890973),(1275,139103321948317),(1276,68726255484973),(1277,140200283398294),(1278,139102986395805),(1279,139102516633757),(1280,123616244075262640916799494),(1281,869299194305044649),(1282,1139536614571483293),(1283,779215655408902277),(1284,1787965339506909190),(1285,1148522920890466438),(1286,846779546565206189),(1287,855786745685557292),(1288,1040449725517078678),(1289,139102986403949),(1290,8707908163813708046537),(1291,846779546565075101),(1292,139103053258885),(1293,8389361715),(1294,855787295844180131),(1295,1076487866035806344),(1296,5704810549),(1297,531476438915391510),(1298,436884901003075609),(1299,7896030721796641939608),(1300,59380137852945),(1301,212945635287622766310694371332),(1302,59380540940324),(1303,140203705983159),(1304,990912329042010308),(1305,4353854987594686259231),(1306,69822587350213885338714246),(1307,120411020517574),(1308,8560320698775009304709),(1309,124259244089522),(1310,415985635267989981325670203417),(1311,1040457422299799716),(1312,8523427179288354660498),(1313,386269332112014665571836854288),(1314,8389607525),(1315,106115422920868),(1316,869299193029795985),(1317,68726725320740),(1318,8523427183136846692498),(1319,1040457422434017446),(1320,968374537145335961),(1321,436889300727308313),(1322,71333523232275341860118673),(1323,32439150157865),(1324,67627213692964),(1325,563009333827960868),(1326,8560320698774203957381),(1327,55529297059881),(1328,40134926082070),(1329,12483649703),(1330,1013430327178862752),(1331,76770700660638330011238416),(1332,1031441426414936227),(1333,855784546461098147),(1334,53198971810228306418278551),(1335,8707903660214080315556),(1336,968378385771675801),(1337,17047535735),(1338,40134926139417),(1339,436889298781052953),(1340,53332153114653),(1341,454916894383218717),(1342,55531176370249),(1343,4362412064),(1344,55531042013220),(1345,56631627194404),(1346,53330676228118),(1347,91812442480676),(1348,486444290798067748),(1349,7969961829224420925593),(1350,486445391383535689),(1351,35738288889881),(1352,118209782268051),(1353,53332488560672),(1354,1031427680909017257),(1355,6174728277),(1356,51682885672982),(1357,53330676416541),(1358,1040435979809603753),(1359,102266461061291),(1360,26391030816776),(1361,68916889258320926755881160),(1362,35737148137504),(1363,53330676391965),(1364,4362444832),(1365,1031430429688086701),(1366,4353895526038982172710),(1367,7859263337737592479878),(1368,963870936913961112),(1369,91812442480648),(1370,6174711861),(1371,50583239565348),(1372,53331213451272),(1373,64684209872470991880683548),(1374,8412616112100734443564),(1375,68726725247061),(1376,29140413898787),(1377,8523364146487770816665),(1378,139103590375597),(1379,8389435484),(1380,139649519984672),(1381,139652809531549),(1382,4362338321),(1383,8389435451),(1384,139102919499930),(1385,454892702644117512),(1386,68727664812061),(1387,68725986779165),(1388,53330676359197),(1389,127007687327907),(1390,35737148039193),(1391,76473302829213116002795564),(1392,68726725288021),(1393,68726255525973),(1394,14351864145614343290884),(1395,968391030155321497),(1396,8560194570494699421841),(1397,1040434329870999715),(1398,119989614136321548591611908),(1399,55531042054180),(1400,972895731105136665),(1401,17114292407),(1402,8389361717),(1403,837765198806908986),(1404,974901),(1405,1040435979809530006),(1406,59380406329389),(1407,9408884439714182324393),(1408,59380138057776),(1409,531472590490353686),(1410,896281202871934998),(1411,8389361709),(1412,67626139820100),(1413,68725651447876),(1414,2535524053240387856300673834663942),(1415,62870636635070971071570060),(1416,869290396399935622),(1417,7969961814378463568008),(1418,123708548259985),(1419,1148522920622030982),(1420,869292046204256390),(1421,1148518520494489624),(1422,819747494715301925),(1423,100066832850989),(1424,104466155495590),(1425,1044961020785565733),(1426,50583374045252),(1427,8154447273364238590130),(1428,14832082997),(1429,869299743993495686),(1430,1040450275608436886),(1431,106179065928800743338298495913529268371462),(1432,824258248685412502),(1433,140193101766704),(1434,140200483881008),(1435,1148522365094273072),(1436,106115422715932),(1437,140203706032315),(1438,8781690634858845773990),(1439,8412471985915394564120),(1440,18444864046566870888793636277804122116),(1441,106115691372688),(1442,531481387455619119),(1443,972895730301067417),(1444,105565599039541),(1445,968378385771675807),(1446,68725986992187),(1447,8781695141208057897161),(1448,9408681751339047674018),(1449,37480611550194927575646236),(1450,855787295844049043),(1451,3557138473),(1452,454910296507981865),(1453,59380406329380),(1454,8389361749),(1455,68725181423645),(1456,531485236082286630),(1457,69520282108335583481053334),(1458,563003284097572890),(1459,436895897998598173),(1460,70126147164364328548991108),(1461,59378997141549),(1462,59378996977705),(1463,486445391383207977),(1464,12752158772),(1465,109413689352324),(1466,1139532214243139642),(1467,35738289020969),(1468,15905456176),(1469,1139510222869733400),(1470,262472608100405034160608231430),(1471,9297974263098257735804),(1472,103366241132707),(1473,4362584105),(1474,60480387653673),(1475,1135006622772330524),(1476,119860459110452),(1477,6174711827),(1478,110620697468896131712155694),(1479,529870376669163829950157144080),(1480,328789163828871193),(1481,486442092445696033),(1482,824256599484997779),(1483,8389484645),(1484,14026637360),(1485,531481387657117734),(1486,3763460089245669244944),(1487,109406776270916),(1488,89070979194964),(1489,16039903280),(1490,103366375415972),(1491,8560320698774204096645),(1492,8449617691592382103648),(1493,53332018872349),(1494,1008892082800304153),(1495,2089071),(1496,963870937517965464),(1497,486444291670253609),(1498,9335119980317432512564),(1499,2693463351933144473625),(1500,140200484110384),(1501,204807),(1502,7121289989798757662854),(1503,14228635732),(1504,140194980814896),(1505,6752310006349205676068),(1506,1062975421308764229),(1507,1062976521022054601),(1508,6510305365),(1509,10133700633),(1510,7181475876),(1511,954862087452164228),(1512,139103053717600),(1513,9334921796642040709254),(1514,118780688424810906686865444),(1515,14610312254268725903426),(1516,119688268318808558325563458),(1517,8389435428),(1518,12148170884),(1519,67078128689202),(1520,454911396825112612),(1521,981896881436541108),(1522,16617074145268167293809603641629261828),(1523,104465887019047),(1524,35738288988192),(1525,4353895519990527082518),(1526,6376087637),(1527,35738087710761),(1528,1031434827398979717),(1529,26391030841349),(1530,40134926131225),(1531,35738087579673),(1532,696387),(1533,139104060399829),(1534,138553096503420),(1535,5704925261),(1536,53332622876749),(1537,11544125607),(1538,4228112409),(1539,4362313745),(1540,55528894382085),(1541,59380809375812),(1542,139650057347157),(1543,17114194087),(1544,59380406329385),(1545,53330676531231),(1546,138550948839547),(1547,105564659392553),(1548,53330676416537),(1549,53330676359193),(1550,252561531298705554139634515972),(1551,1040457421292904614),(1552,119860459159610),(1553,990912328639078547),(1554,53328260309014),(1555,76473118411316372855619747),(1556,9335083931726721204393),(1557,855784545655709849),(1558,58337423101966889293914246),(1559,2089190),(1560,869298093518225553),(1561,8389238813),(1562,1139541013154988204),(1563,139103523274924),(1564,139102919499964),(1565,60479917916205),(1566,60479649685552),(1567,11990680904179520684036),(1568,1139532216055365696),(1569,990910679707459780),(1570,531476438915391558),(1571,1139510223473844393),(1572,495449291700437025),(1573,53332622778400),(1574,2150175607069896720337866078683142),(1575,7121289989798757638278),(1576,8449446546009173213228),(1577,534852968530387144605004767330),(1578,240189082819596848264240037894),(1579,563009333827960900),(1580,51682885673030),(1581,56630217932847),(1582,1040457420286271638),(1583,454892702644117542),(1584,14765744275),(1585,68725986992181),(1586,1787965339506622468),(1587,1724197954906194844445435278598150),(1588,68726725320772),(1589,2150185509078721673959301611405318),(1590,53330676359185),(1591,119688268377364150849486914),(1592,125906699329699),(1593,8389402715),(1594,68726725288027),(1595,8338788606713825362083),(1596,12818325552),(1597,140193101783088),(1598,4353895519991534002198),(1599,99517815881786),(1600,77077544409622790849085592),(1601,531481385576587302),(1602,1765463836863447070),(1603,9371909859280780271701),(1604,8389304397),(1605,1139514622123278364),(1606,11953940565911115702281),(1607,7247896585),(1608,982954919004746136508650536964),(1609,55529901039652),(1610,811061),(1611,14647169694375189192710),(1612,118761685672086),(1613,55531042127945),(1614,283744370790965256),(1615,55531042054197),(1616,972865490711134341),(1617,127005875265686),(1618,40134322102277),(1619,8560194579840548241553),(1620,68726389776420),(1621,869298094726373552),(1622,106115154280476),(1623,106115422937254),(1624,1837521430901375006),(1625,66498890031626628634001542),(1626,864791745782644800),(1627,1040432131183288470),(1628,954868685662224433),(1629,963875884916981809),(1630,8389402701),(1631,139103053717686),(1632,35736879677448),(1633,131405666156592),(1634,1144013822497169554),(1635,8560320671284265549957),(1636,1062977070777917636),(1637,130299510521904),(1638,104465886945443),(1639,1044930232648343685),(1640,1148518522240229545),(1641,70124781871093701105991844),(1642,100616656674879),(1643,65289041676625739242455173),(1644,14832083052),(1645,68726725287965),(1646,64878099054599),(1647,140203169136814),(1648,486445391383273517),(1649,56631627259949),(1650,139104060088493),(1651,116561924391109),(1652,100617260679327),(1653,7010605019008093888666),(1654,119688268377361402070417474),(1655,463926292795432998),(1656,139649519984702),(1657,1044961019846533253),(1658,4353895523839958990921),(1659,8560158537849054044293),(1660,9334921796641772249222),(1661,1044961018638000213),(1662,108307264643142),(1663,959365687549337652),(1664,9335047916675745087540),(1665,824257699868868660),(1666,1040457421293019305),(1667,53331213467716),(1668,139650124685396),(1669,980477830443131674390876635142),(1670,119988322805682997972582406),(1671,628941851350168900648740094115),(1672,20771662081252574172268693514380263430),(1673,68726255525965),(1674,25994783020972103023345680),(1675,93546062451159088094922321490890741448934485527674884),(1676,8080529691580627828893),(1677,968391031631978653),(1678,900819983783895049),(1679,477897147441575260402257231925),(1680,1139510773430951964),(1681,76471531775072428353724444),(1682,14462679743887837822992),(1683,125906632220845),(1684,1067479020399337635),(1685,9335043413074439938211),(1686,6510092305),(1687,139102516519069),(1688,53330676391961),(1689,810740296265924657),(1690,139104060137645),(1691,139650930303163),(1692,139102986395829),(1693,1139540462862295213),(1694,1148522920890761268),(1695,9335083931726855446697),(1696,102816619479190),(1697,127007687401635),(1698,55531914240041),(1699,105784588312519601408966686),(1700,102265856106536),(1701,1044950023857815697),(1702,1044928033289470001),(1703,990910679573217413),(1704,139654956810397),(1705,61964385023750113577902213),(1706,9335047908977753456668),(1707,119861130395734),(1708,89070979194932),(1709,139103590260893),(1710,64684541958910216705867927),(1711,1582191376212553197759270488162308),(1712,7010586999660775391376),(1713,1139527265568399444),(1714,1144053408404865052),(1715,9335047913369357680668),(1716,140202766508128),(1717,968391031967523014),(1718,124258908332215),(1719,119860459274312),(1720,1026943868732391520),(1721,1040449173949014168),(1722,12818325545),(1723,1013430876934611145),(1724,8560320691627646886052),(1725,76774907085816016391127186),(1726,139654957080789),(1727,139654957015228),(1728,139103590588621),(1729,139102516641888),(1730,125908712857797),(1731,1008923425392271456),(1732,123157785346101),(1733,65893984251321865720864930),(1734,574473397570256385799292502148),(1735,123159933714528),(1736,17047175221),(1737,139653278572666),(1738,11073445941),(1739,64684394069654519379607574),(1740,1040457420286353577),(1741,1148520721598955670),(1742,6198835678227974996008),(1743,8523427203480563409065),(1744,140200283398255),(1745,76775239019109756154749091),(1746,1040457419346722949),(1747,495449290224181289),(1748,9408879909723054481552),(1749,9408663734191557648528),(1750,1044962120432017571),(1751,1139536614571597997),(1752,959366238378934406),(1753,77077544414125838975705254),(1754,139104060350560),(1755,9335034389382376636596),(1756,125358956970084),(1757,4362584111),(1758,17113292845),(1759,119860458881048),(1760,12818325536),(1761,140200685797400),(1762,114903864606728),(1763,8707894651363544899717),(1764,69823915664426324584898696),(1765,69822587350213336656715910),(1766,982944340424173133790978392070),(1767,963869836932489302),(1768,1148535565005275194),(1769,5756068751471416836120),(1770,8560320698774942449828),(1771,9335047916675744858136),(1772,1040449724912951449),(1773,653654103178505948025053118473),(1774,118761685704851),(1775,76773468010057842678898696),(1776,139648514072660),(1777,963859391236481110),(1778,842273747243344016),(1779,7822234727856114532436),(1780,76472380325361948850069588),(1781,837758600931737653),(1782,7896021708000048857174),(1783,1139514620110077996),(1784,117655663714311),(1785,7084364968756828586048),(1786,434195),(1787,1008895387510186080),(1788,119686534126683053747314694),(1789,679989),(1790,1466421),(1791,445710706420182415197703643188),(1792,864790645130338368),(1793,1139536614504374429),(1794,1026922973514604573),(1795,69823841719803698333499526),(1796,1144000073769164862),(1797,567041827403446286853348728966),(1798,163421989308510949497330778116),(1799,7379400247656378327068),(1800,139654957080733),(1801,8264956589474239889504),(1802,6752301060730723270792),(1803,1144013822027309202),(1804,1144008870265135157),(1805,68726255427661),(1806,1724197950976484900374946167070729),(1807,9371770241095530913942),(1808,69218973125754597615673497),(1809,8523427186985137225864),(1810,959372284619071552),(1811,76471310414202923573936168),(1812,139648849649817),(1813,65893393987040003075834002),(1814,8707908163812029923461),(1815,124258908332195),(1816,76472417353963032892637212),(1817,119988322805685195720671236),(1818,9334894774494252179508),(1819,70124191570778093303955589),(1820,7084396500551558438976),(1821,7822266263499940503636),(1822,454916893577846829),(1823,250087464424338234599222149126),(1824,1040457421158686884),(1825,8264956585625143771232),(1826,250087464424392286592387227654),(1827,1139531665762648237),(1828,139101979648157),(1829,139650124759193),(1830,139102516584605),(1831,1144017671593205913),(1832,9371977417125361033362),(1833,824256599417970838),(1834,1139532212296941592),(1835,14647093138680357363716),(1836,982954919705794484848919207942),(1837,1139536613564973213),(1838,9335119974268373672000),(1839,4353927053985890951215),(1840,1139511323186798761),(1841,963835197752254543),(1842,815242252061605928),(1843,855786745484361875),(1844,309510702373001228406256549894),(1845,463922444504834121),(1846,1026920231111262236),(1847,9297974257601974780028),(1848,9335083928428186116136),(1849,60479918055469),(1850,981896880899375238),(1851,328789163828887577),(1852,7248584771),(1853,139103321940125),(1854,1139541012483850413),(1855,130307430383661),(1856,8744788135111843749940),(1857,6899897528018926927900),(1858,680108420758151238),(1859,1135006622772568188),(1860,35737349365777),(1861,968374536876777616),(1862,11274821639),(1863,6494015113553259995281),(1864,959355791609102360),(1865,505136966904773384462115471384),(1866,69218862436267559920746630),(1867,66498890031626627358892166),(1868,7859128216003735076892),(1869,531485236350738502),(1870,1008923426667380832),(1871,4362280977),(1872,851283137400242204),(1873,6973684503756694421532),(1874,1139540462862295221),(1875,968378385771700377),(1876,61662227409873644037750941),(1877,3557138437),(1878,842273196816441388),(1879,20771337580030681127386411199438569476),(1880,1491007),(1881,752157769398411337),(1882,53331616079897),(1883,743134073912107033),(1884,1008898681950707744),(1885,71333117390393272100331653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3af641885af1265 0x39d275fc20f04f9 0x140c28e4ec18032 0x3b161e2899c9d87) (w 0x1a4a760c7cb1d81 0x13fc5d543018602 0x3b2627785d89d8f 0xb8c60289850275)) (q (w 0x26161b2840b0686 0x3b2e26a84d718b1 0x1326264867713c1 0x6a44a983c51591) (w 0x53449f89f51066 0x213c5424953930e 0x24d4758834d07a2 0x36424a9c98712a6))) (q (q (w 0x24fc542c8331cf6 0x5364c38935029a 0x1fac0a681a91309 0x261c4a9888f1232) (w 0x5340db8984829b 0x254c44789190fd6 0x33141b7414d930e 0x1ec24a9c34d01de)) (q (w 0x215c086810101de 0x26160a688191282 0x101420181a11cd1 0x26164c288909593) (w 0xfec0bd8e690805 0x1eec44d86f1060e 0x5341ff86f5112a 0x261645389850706)))) (q (q (q (w 0x5342018bf71cd1 0x2f162fa8bc49cd3 0xdba758c23306dd 0xd347584ecd9cca) (w 0x1eac4128ac89d63 0x5344af4ecf903e 0x118c7588a3c9da3 0xc7c32b8c89062a)) (q (w 0x6cc0d08403099a 0x5345c1814d080a 0x39bc1b741b3930a 0x2e0a231c85101de) (w 0x2e0c2314a3d829a 0x6cc418814d069a 0x250442c41b3930a 0x261615881fa88c7))) (q (q (w 0x1ecc7344e6f8bea 0x118c4a0885d10c6 0x3b3c1e183ad029a 0x5344a04e69829a) (w 0x20c41e1886f1d9f 0xde20d9c1b31cd2 0x2be44394e6987e2 0x21e40a68ac89da7)) (q (w 0x882564c87f0f6e 0x1804572873f064a 0x108436f831f0052 0xd1c1b48bbb1442) (w 0xd9420186b7068a 0x6cc0a685191592 0x10140d08c668e7f 0x1f9c0a68403062a))))) (q (q (q (q (w 0x337a564c8f5122a 0x2b244464c6787e2 0x20620d9c1b30e7e 0x205239fc1b313ea) (w 0x100c4098eb1063e 0x53439f8b830bf2 0xfea2fcc1b313ea 0x6dc6c7473f8322)) (q (w 0x27cc4da85a5080a 0x17e40d983c7029a 0x5345d6840493eb 0x37ba2fcc5f913ea) (w 0x205c0d989f71d9e 0x3b4444349f58bf2 0x10122fcc5f913ea 0xd0c44849f5829a))) (q (q (w 0x27f466fc3651593 0x17e40d988190faa 0x25840a684629b1f 0x6cc4fb8e7b0792) (w 0x322c40d44638bf2 0x15d41a1831f0dd6 0x53455a83650806 0x6ce2fc81b308c6)) (q (w 0x2bcc4b08ed11175 0x6ce0d98d8f0bf2 0xa62231c1a913e9 0x6ca2fcc4d1018a) (w 0x137424441b388c6 0x19f456f49f58922 0x186c34949f790c2 0x2b7e631888e8d27)))) (q (q (q (w 0x188a6c7c1b31151 0xf0c6784cfb99f6 0x20cc0a68d8f12a6 0x3034231c1b308c6) (w 0x2e0c42949538366 0x254e0d9814d12a6 0x6cc2318a3d10a5 0x5345478a8488c7)) (q (w 0x3b4449a8953127e 0x5360d98463111e 0x26ea0d9cd290c2d 0xd541cd81270326) (w 0x98c1fb8380824f 0x404077878888c7 0x26ee10e8c9092a7 0x1dda3ecc6d30fb1))) (q (q (w 0x2d5473a4a3d8962 0xd541f88e5b1a32 0x341c46e4a85876a 0x185a606c41f083a) (w 0x8d475d4c919b0a 0x363e330892099e3 0xfc44fd83b11ab9 0xd641664d5d86aa)) (q (w 0x399e1ae8e66859b 0x8dc081842b1b19 0xfb454e8c669b1b 0x39d61aa8c6787e2) (w 0x18c26ddc3d31b75 0x39ee1338a9d0d86 0x3aee37a83f1113d 0x2502767c5b317c5)))))) (q (q (q (q (q (w 0x36f44334ed187a2 0xc342014ed5829a 0x6a408288189daf 0x3b6676a88571552) (w 0x1a8276dceab18c9 0x6844b0875b05e2 0x19a45548e9f1282 0x1eec44d8873063e)) (q (w 0x3b664538ed910ae 0xde264ec1811939 0x1b2c5564edd869a 0x7540e18146955b) (w 0x7b40f883789dbf 0x34463698d109dc3 0x2354771c66f1291 0x3b9646c885b1156))) (q (q (w 0x28fc1188245084d 0x3ba61078b909dcf 0x3bae12282310851 0x292a6d9c2651b65) (w 0x2fc3ad4eed8cde 0x25b42ec83d70316 0x3064171879715ae 0x524b6c1b70b1a)) (q (w 0xc6c75f4eef84be 0x15be2b78e2a9d7f 0xdb437583831dc9 0x3cc3d68231045a) (w 0x12a43404ef18072 0x23647528e2b1de7 0x41477888ab1dda 0x8c40f7885b11aa)))) (q (q (q (w 0x8b40fe836d06d6 0x3a9601c80f30f5a 0x3b922b7c7c50add 0x7bc752856f1882) (w 0x4143d68231045a 0xe41b6836b01e6 0xdae62086ea83df 0xda22b7c6611169)) (q (w 0x7be0f7887703fa 0x1f1642d8c17176d 0xcea5dbc3f11125 0xcee1d88b110552) (w 0x2c324b4c34312d1 0x16042018405033a 0x3a6e3438e9a9d4b 0x197c37285890ee9))) (q (q (w 0x3bd608287ee9de3 0x17aa6ebc5a11bad 0x28fc4a18a390456 0x4343f945eb8be6) (w 0x3be630d8c2e9def 0x1b7277dc7650f01 0x263a77ec6cf0cb6 0x1eb277fc3270626)) (q (w 0x2072780c0ef18e2 0xb141d04f03875a 0x164436e42c58736 0xf0c0808f009e0b) (w 0x82c13e4f0190b6 0x22ac1da881c9e0f 0xb0425d86089e13 0x10a429544bb8ce2))))) (q (q (q (q (w 0x6c0088019084a 0x7140b247cb8f96 0x29945688c610212 0x1a041e283b31a5e) (w 0x353c254894d0dd6 0x16a42a6850d1286 0x15346bb87ca838b 0x1b0422146818b52)) (q (w 0x235c5b788d48887 0x71434048d7907a 0x1a0672e885a838b 0x92612481ed1679) (w 0x3a224a6cac906c5 0x1604619898f161a 0x84c45a4a658cae 0x328403b4d778cc2))) (q (q (w 0x3a262c68b0680ef 0x47e289811f0a75 0x38b267bc23d19ed 0x13343ba4e2d8c76) (w 0x29ba37ec65f0dfa 0x18e414b4a6f8be6 0x198452d4f0b80e2 0x3c3e33488b49e1b)) (q (w 0x3c3a757cdf51d5d 0xd141b14f118416 0x2edc37a4f138402 0x25845dbc8ab11b6) (w 0x343425c8bd89e2b 0xe545e48abf0a42 0x21da1cac5851716 0x23625eccf15020a)))) (q (q (q (w 0x2f665ec88cf139a 0x14c429781151839 0x2ede52b8bb6983b 0x2712776c20f1dd9) (w 0x9f4141818105da 0x6cc21449c58806 0x56a0d9c6c10a1e 0x174451e4f159a52)) (q (w 0x1b7c37286a90da2 0x5e251ec6690cae 0x36aa78bc3b10676 0x3c661ab825f1d1e) (w 0xdea49ecc2f1279 0xd3400b811d16c6 0x30be4b6895c96c7 0x6ce28685250365))) (q (q (w 0x1ee07d807b0911 0xaba292c66f18d1 0x9341cc8167000a 0x2d2c58c8ccd059a) (w 0x104c1f28b18800b 0x49c38842af8832 0x49e1a689550732 0xb361b786c31ba9)) (q (w 0xa8a388c34f12f1 0x19a45b642a38636 0x25e651e8aa492ab 0x61c05b80231abd) (w 0x4d409d84050816 0x2cba5b6c369036e 0xd0c1c64b2f98da 0xaa40bb82d8871b))))))) (q (q (q (q (q (q (w 0x331a0bbcb110676 0xea465542d980ca 0x357e1d486ea998f 0x29ae1ad83db14d5) (w 0xf6c1aa8c030731 0xcee0ba833a9e37 0x1a9a589c54b1625 0x26ec5e64f1d85e2)) (q (w 0x3c8601483689e3f 0x15447104f239442 0x70c0a289be9c43 0xf4c2bc89ce828b) (w 0x3c7c4c7457987aa 0xf545974f1f8e0e 0xd0c5c18df506c6 0x13bc19386a89e4b))) (q (q (w 0x23dc01d8dc69e4f 0x26fc0e14dc78d86 0x3ca603881251626 0xda2795ca090ee9) (w 0x37366fa8df91b9a 0x160432b8c331e55 0x3cb64e2840a9e57 0x38da3cfc79f0d19)) (q (w 0x6c159406180c2 0x2bdc6cd87ec9c6f 0x28c04e804b0092 0x1ee44b087bd014a) (w 0x12c3de804913e2 0x12e4ba87888093 0x27651680290c05 0x136a051c19914fd)))) (q (q (q (w 0x186c32040a5898e 0x11a630d8468898f 0x18fa31ec61b0c79 0x186c235463f8c36) (w 0x17ce2f9893c88d7 0x24f2320c61b12b1 0x189c49e462b8c56 0x18b6316893c8c4f)) (q (w 0x24f2318c6311279 0x18cc49e462f8c5e 0x9d630d82748c67 0x24f231ac6351279) (w 0x18dc49e46398c72 0x99e133893c8c6f 0x24f22fbc5f71279 0x18a449e468f8d1e))) (q (q (w 0x1196232893c8c53 0x24f2135c26b1279 0x99449e426184c2 0x9b6136893c84cb) (w 0x24f23dcca4f1279 0x2b6c49e47bd947e 0x184e309893c8fdb 0x24f24accaff1279)) (q (w 0x2f1c49e433f867e 0x28d651a893c947f 0x24f2440c8811279 0x278449e49d793ae) (w 0x293e5a7893c93c3 0x24f2520ca411279 0x2bac49e4adb983e 0x2846508893c95d7))))) (q (q (q (q (w 0x24f24d1c9a31279 0x350c49e407580ea 0x2936526893c95ef 0x24f257fcb2d1279) (w 0x2cf449e43dd87ba 0x2cf66d2893c965b 0x24f25a7cc5d1279 0x36b449e4ac39586)) (q (w 0x276e4ed893c978f 0x24f260fcd9f1279 0x186c5394afb95f6 0xbe017893c94e7) (w 0x24f262ecc811279 0x25fc49e4c819b32 0x350e6e4893c92ff 0x24f2495c61b1255))) (q (q (w 0x36a449e4d999bb2 0x35ce6b9893c9b3f 0x24f26d2cdcb1279 0x201449e4ca39946) (w 0x36a6711893c900b 0x24f2217c61b085d 0x277c49e4dad9c82 0x3416682893c93bf)) (q (w 0x24f254eca9d1279 0x381c49e4cb7996e 0x1326264893c9b93 0x24f26e5ce7b1279) (w 0x3c2c49e4dd99dce 0x235e30d88d69c0f 0x24f2537ca6f1279 0x36cc49e42498492)))) (q (q (q (w 0x17ae2f5893c9b67 0x7e2180c61b0601 0x186c5b141f98c36 0x49e30d8126927b) (w 0x1ec230dc2670c61 0x124214842b1ada 0x1d725b1c7a51bd6 0x2d8e0248b6317ba)) (q (w 0x302436882091a2d 0x286c37086e506c6 0x286e5cb8df5117e 0x2e8628c8ba10f29) (w 0x2062515c0411455 0x3b5a68bc8911d5a 0x2c544f74deb87a6 0x2aa711c0490dea))) (q (q (w 0x12459540ab8092 0x25c602489709657 0x27aa4eec04913b9 0x1244f749eb8092) (w 0x282e0248a0a93df 0x134258bc049162d 0x12425344d18092 0x225e0248896894f)) (q (w 0x270a214c0490851 0x12425549c38092 0x10ae024842a8957 0x1d5a212c0490849) (w 0x12447b47578092 0x1f8602487e091ef 0x1d725e9c04917a5 0x12451a475d8092)))))) (q (q (q (q (q (w 0x2ef60248bbc946b 0x2c424c8c0491321 0x1243a94b118092 0x33e60248cf88ea7) (w 0x632616c0491859 0x12458c418d8092 0x268e02489a29633 0x36c21efc04907bd)) (q (w 0x1240e14db18092 0x36960248da48387 0x2aba705c0491c15 0x1246e44aaf8092) (w 0x32ce0248cb29b93 0x265a720c0491d29 0x12474b49978092 0x36360248d8c9cf7))) (q (q (w 0x2a122fcc0490bf1 0x1247754a858092 0x17ae02485ea9d2b 0x3c5a74bc0491dbd) (w 0x1240d94ead8092 0x1602480048367 0x313a0bbc04902ed 0x12419d4c4f8092)) (q (w 0x51602481448677 0x3ca26e3c0491b8d 0x1241574ed78092 0xa44037863c8093) (w 0x43471542af8526 0x2c3a715c0170556 0xab412e4edf8672 0x32c055425d86b6)))) (q (q (q (w 0x63e20982f7031e 0x234c156cd691269 0x35a61d98d8285ef 0x397a773c693145d) (w 0xd943ad86bb0d16 0x25040c081ad12c2 0x397e57c831f0816 0x3c1a775c2671c0d)) (q (w 0x1dfc2594f078636 0x3c2e5a184168eff 0x362278bcb2b0735 0x82c498886b158a) (w 0x362649983690426 0xd041a18c671175 0x362442583651146 0x2bcc49a4c67926a))) (q (q (w 0x258445d8d899146 0x237c0fc8d6c9e53 0xf540ce84049e5f 0x17ae2a885ea9e63) (w 0x58416480610155 0xe6c1cc862b0d1e 0xb2631386c70df2 0x38fc1e98b450805)) (q (w 0x2d162f38af91e62 0x3cce2fb83570d8d 0x27aa79ac1c30295 0x143c5264f379686) (w 0x632526c267183e 0xf6c12684130662 0x310a0c6c3a9198e 0x3ec7214cc78a86))))) (q (q (q (q (w 0x3ce663388871c87 0x221a79dcbad1551 0x247c6338f3d820a 0xab4469880b029a) (w 0x234c79fc80b1e76 0x39844514f41855a 0x221c4998f4110d6 0x2dec4434f4198ce)) (q (w 0x3ce27a1c93318ce 0x3d1663388871366 0x319c443834d1145 0xa8434482f29e8f) (w 0x1d8c390845d04b2 0x1e2c3c789030e96 0x10b42e284890f1a 0x15ac4d48bff033a))) (q (q (w 0x140454c8b03080e 0x33c49384dd0d96 0x44409281410616 0x2b403580c707a2) (w 0x36ac66689b71e32 0x77c49a88a304be 0x3ec07f801d123e 0x23b448880eb1e8e)) (q (w 0xab446982770fbe 0x22ec0978f43105a 0x3d141e2886b075e 0x319c44389331e82) (w 0xab618f840884b3 0x9647a0836d1e89 0x2dda12ccc67110e 0x83c179c3171786)))) (q (q (q (w 0x3be41e883dc880f 0x964425801d16ee 0x247c0a6880b01f6 0x221c0758c67110e) (w 0x247c0a6880b18ce 0x17cc363401d9146 0x319c07f888684b3 0x7649a8f3f003a)) (q (w 0x24cc1e28b811e71 0x47a2e2cc67110e 0xf146c1411f88ca 0x319c443893310d6) (w 0x249e2f286c68d13 0x171600e85c510d5 0x202c0a68689123d 0x360a00ec01d0b8a))) (q (q (w 0xad461b45c58776 0x228a499c3bb0d13 0x7417b4bc3974a 0xbde0798dd8803b) (w 0x3ab203bc12100ed 0x225c3ab82c702b2 0x8f407689c2858f 0x265e03889970456)) (q (w 0x20842588b6b11a5 0x20b436888bb0eea 0x197c36f86e51292 0x3c444258edb0fca) (w 0x244447687df0cd2 0x12c6451801d10d6 0x221a61bc3551cd1 0x1b8a633c4b101ee)))))))) (q (q (q (q (q (q (q (w 0x3fc48f85910cd2 0x319c41684b1110e 0x24c2371c86b003a 0x384c4258ba91dda) (w 0xe8c78d8e689753 0x1b8c36988bb126a 0x12c4443834d003a 0x51c57988ba8dc7)) (q (w 0x1b8c00e86ab0da6 0x1b8c36f801c8dc7 0x1b8e435801d0cd2 0x1be2633c63b14b9) (w 0xf843888f1b8602 0x1b8c45147118746 0x3ce61d188ba8dc7 0x5c37189c90215))) (q (q (w 0x3cfe2fa816b001e 0x22ec152871111a5 0x18d436f89350da6 0x1b8c4058f3f0c76) (w 0x7425888870cd2 0x1b4c79c42a590d6 0x3cec4698a451362 0x74371880b10d6)) (q (w 0x24c40b584b1110e 0x164472b42a5854a 0x1b9461987e50052 0x1b7c35986030c0a) (w 0x395e1dc87528e23 0x3b544698a6b1145 0x24d436988bb020a 0x19a4371880b0dbe)))) (q (q (q (w 0x74258888710d6 0x25e279cc2a5105a 0x2f0a4bcc31b029a 0x25e479fc8d30772) (w 0x23b4488801d10d6 0x202c2588887105a 0xa9479c884b0dc6 0x5c00e886b1752)) (q (w 0x22ea152c4b1110e 0x53479f49799292 0x2e440fe8105123e 0x221c371880b0636) (w 0x3625d4c86b0962 0x1ad4112816d0226 0x195c15f894f0d6e 0x20b458385810dbe))) (q (q (w 0x13941cb829d1752 0x1a8412782ef09da 0x834498828112aa 0xc6c5c881fd041e) (w 0x244447687df00b6 0x21ac33486e31016 0x221c1a881df003a 0xe8c4bc40d98962)) (q (w 0x5ac79d88d31362 0x21ac33486e31016 0x3644258e13003a 0x5b600b84b1110e) (w 0xee454a89e31261 0x41448f814d11a6 0x364425816d105a 0x202c1a882a51206))))) (q (q (q (q (w 0x221c43586690dc6 0x221a06cc01d0962 0x5b606c84b11276 0x3642588e9d110d) (w 0x3644d3891e81b3 0x5b400e886b0cd2 0x10f477d84f081b3 0xf44547416d895e)) (q (w 0x228c74e8225999a 0xa76416814d123e 0x16042c981871619 0x4d457a840b080a) (w 0x221c3ef88ed1222 0x745d6882d053a 0x22ec0868d86853b 0x53448f80d912c2))) (q (q (w 0xa740a6891f1e7a 0x286c25b810e853b 0x82435986031bea 0x5342b786df043a) (w 0x291400e42a58cc2 0x12c61ac8b94857f 0x7f41198957110d 0xb5a272c8bb01b2)) (q (w 0x303c13a42d794c6 0x1b0c2fa81471b56 0x13b653786110d92 0xffc149829b00d6) (w 0x1b8e4b0888689e3 0x13944518f191c86 0xa7440581471176 0x13c431b86c907fe)))) (q (q (q (w 0x24c436f865309ca 0x202c45d86d3057e 0x13b2278c01d053a 0xf44090837f0516) (w 0x202c1ff84031146 0x2ac18584e5053a 0x13c406c8335065a 0x1b7c32982bf1262)) (q (w 0xafe00e88bb0da6 0x24c2272c11d13f5 0x20b46938591158e 0x36407f80f7123e) (w 0x7415f829d1016 0x19844dd88b489db 0x1b7c35b836489e3 0xafc73a88a290d7))) (q (q (w 0xffc14e880b028e 0xa76276888715f2 0x234c1de87531145 0x32aa15fc0d9053a) (w 0x234c06c83a50666 0x1042276c8a3053a 0x3a72481c333076e 0x221c48f83b718e2)) (q (w 0x2914498896113a2 0x1b4c14e88d301b2 0xafc41684ed1176 0x29b44df429d803a) (w 0x3c2a15fc1c304c6 0xcb405544ed80d6 0x2d0c208493b866a 0x26c65af801c92f3)))))) (q (q (q (q (q (w 0x286e0a680f71015 0x247c50d89d11059 0x2aac6b84a1b803a 0x234c00e86d3069a) (w 0x1b8c45180d91436 0xb0e16188968dc7 0x1b8c45d89af1269 0x26c46938886912f)) (q (w 0x36437286611262 0x247c00e86e31176 0x20b40868df69147 0x1b8c45d88a3126b) (w 0x234c0a6880b01b2 0x24d2451c91f112e 0x22ec06c88a30b22 0x534405801d0dc6))) (q (q (w 0x1b8e48f889711a6 0x2eb475c489781fe 0x3cac44388971016 0x244447687df105a) (w 0x1f7e00e829d1096 0x131a405c1050dc5 0x185c30885f10892 0x1afc15385e50ea2)) (q (w 0x1ddc2b28561071a 0x7f410086530cce 0x255c32b86e10dbe 0x5ac28c80d9056a) (w 0xd0c522893115f2 0x2e0c1e986e30da6 0x212c3ef880b110e 0x22ec14e88ed1222)))) (q (q (q (w 0x2f0a00ec01d1b12 0x3641db8e9d045a 0x221c371801d11a6 0xf5c5b6401d9e52) (w 0x236c06cc1b70f2e 0x51c40888f9003a 0x23e45b6414795f2 0xa760db879707ae)) (q (w 0x35fa153cd77127d 0x17621c6c8710766 0x39ea263c4e30b12 0x33aa2b2c10d155e) (w 0x2fc62645f182be 0x327205fc5d90baa 0x136430f46e380be 0x35b4459475189aa))) (q (q (w 0x202e77c89188fbf 0x1d4629786b90ea1 0x11ea220cc3f0881 0x49444d482d80b6) (w 0x212e487850b0a72 0x3b407e801b0959 0x151462185b30b42 0x163407c8824910f)) (q (w 0x134c44389150ba6 0x37ec297488789ae 0x135c26a8887121e 0x804220488795f2) (w 0x1af428483630426 0x742a7884b0a5e 0x135c26a8519110e 0x10b447084930fa2))))) (q (q (q (q (w 0x332c30b444195f2 0x9e42f984d909a6 0xb9a13cc80b03fa 0x26bc4658509864a) (w 0x246413c89571166 0x1f462c286ac84f3 0x242c21982791225 0x11dc02a842d0882)) (q (w 0x134c416880308f6 0x1b9c48a405589aa 0x1a7c2ba86530cc2 0x135c26c84d30ba6) (w 0x110632985fc84f3 0x9e4489863713c2 0x33f402a88431016 0x244a13cc4d509a6))) (q (q (w 0x11dc21684330c26 0x29ba416c4d509a6 0x180423b484b846e 0x16a469d88b312ae) (w 0x212c4898661122a 0xc7c431882d1216 0x134c2fe82e70ca6 0x154421880b09aa)) (q (w 0x22ca02ac279003a 0x232c4b08919135e 0x388c48c405580aa 0x398c4d18c5c84f3) (w 0x202c26b8af904f2 0x23f40e2890b1232 0x282c5f1427980aa 0x28dc4d68447162a)))) (q (q (q (w 0x119456186f5009a 0x2464405863906c2 0x53440180710aa6 0x23f40e2890b1196) (w 0x3164487404d80aa 0x135c26a8279009a 0x15447e81c51216 0x9e62328630809b)) (q (w 0x202c1f883551539 0x275a0a3c04d028e 0x3ad40fe880300e2 0x15447e863912ae) (w 0x232c0a388b31016 0x22ca026c04d003a 0x134657814792c2 0x1a7a026c80b04ce))) (q (q (w 0x136426985d30e62 0x13444d444789ae 0x20941e08446809b 0x3ad446583d70356) (w 0x243c622890a87af 0x135457c85470a9a 0x16a602a88fd09ae 0x6c00c80110959)) (q (w 0x25c43ea85dc8c63 0x714485814d1006 0x15447e863912b2 0x13440585a90be6) (w 0x18e42f541c59232 0x28dc4fe8be28b53 0x11946cc854b1a86 0xddc62c8825121e))))))) (q (q (q (q (q (q (w 0x13541b085a91216 0x1c4405804d09ae 0x71400e8eb51006 0x16a602a88fd1196) (w 0x742d485750d59 0x28fa0e2c8cb038a 0x1ab400e45a98cee 0x16a431885750b3a)) (q (w 0x202c02a88fd009a 0x1346af8146809b 0x3ccc44d404d838a 0x19e42868039048e) (w 0x16a43de8a150c62 0x23f440583610be6 0x18120a3c04d00aa 0x84c373865312c6))) (q (q (w 0x18c20e2c04d1086 0x244c0e285b30b42 0x7120a3c147038b 0x23f440581470c6a) (w 0xc94353414780aa 0x1342848842838b 0x51e0a3890a848f 0x72284c54d0039)) (q (w 0x153c00e41d183a2 0x153e2d8801c8a9b 0x720e7c1cf0039 0x16ac00e41cb8396) (w 0x13ce279801c8b57 0x722d6c5ad0039 0x169c00e45af8b5e 0x13de27b801c8b4f)))) (q (q (q (w 0x722a9c5530039 0x152400e45478a8e 0x15062a0801c8a93 0x720ebc1d70039) (w 0x167400e459b8b36 0x167e2cf801c8b3b 0x720e3c1c70039 0x76400e41c18382)) (q (w 0x7560ea801c83b3 0x722d8c5e30039 0x177400e45db8bb6 0x177e2ef801c8bbb) (w 0x13e200ec5e10039 0x172427e44f98b92 0x15662e4855889fb 0x7722ddc5c90b75))) (q (q (w 0x17242ad41dd8b92 0x15562e485548ab7 0x3a5a2e4cbd11acd 0xad471345e18142) (w 0x74e0e98ede8bc7 0x33d208fc54b023d 0x15444cb45eb8d9a 0x20b60218e0c8e63)) (q (w 0x1c42443c3ff1a3d 0x84c55b47118cc2 0x267437689130aea 0x194c18d8863077e) (w 0x1364269869f0d4e 0x1360268843028e 0x26542d6859d0c61 0xeec223804d10fe))))) (q (q (q (q (w 0x232a026c04d10fe 0x290c431804d15ba 0xf5c6c18e4d078a 0x26404b80931006) (w 0x3fc24e849b0926 0x11945e3889a828f 0xf5c765890e87af 0x200c07580fb095a)) (q (w 0x232c0a3890b029a 0x7144214147809a 0x136426981470c72 0x21fa0a3c04d1196) (w 0x1344658147048e 0x51e22086e8809b 0xb9a0e2c3251721 0x232c1e28863063e))) (q (q (w 0x15443f81470776 0x136405804d11fa 0x1b3426b84d50ea1 0x91e1838692828f) (w 0xf5e2ee80cd0bb5 0x11062d3859b0c61 0x65c18380ab07ae 0x142c29c86f50de2)) (q (w 0x11946b544478a82 0x111e2238918895b 0x2852220c4410a55 0x78c3a8c6350be6) (w 0x25c04986530cc2 0x127424d84930132 0x23f4405804d122a 0x1ca0f1c5fd00aa)))) (q (q (q (w 0x121c11d824501fe 0xbdc22487bd091a 0x19842fe40738a12 0xbde489804d122a) (w 0x27bc0ec80c30039 0xb5416e83010dee 0xc2c4318241076e 0x1a7c17386530cd2)) (q (w 0x13448a84d909a6 0xb5617b81e310fe 0x1102039c63500e5 0x14bc23b84ff085a) (w 0x134c16a807311fa 0x78c43f84d709aa 0x111c17b890f0d96 0x51c42541e39232))) (q (q (w 0x19a419288631086 0x232c34f82e70ca6 0x243c26c84d303c6 0x13448a844705ee) (w 0x226c682884283c7 0x119c0a3847b00b6 0x1534284880311fa 0x111c48782f703c6)) (q (w 0x20920a3c4d509a6 0x134c2e9858d020a 0x13448a814709ae 0xb56356814683c7) (w 0x255c44d84ff0fbd 0x15d4348890f0a5e 0x17cc26b84d505aa 0x23f440587bd03fa)))))) (q (q (q (q (q (w 0xbdc0f1887f00aa 0x24542c686ac83c7 0x21fc0828a43009a 0x25c04981e315f2) (w 0x127424d84930132 0x3b2c4854147828e 0x111431841e3828e 0x194c29b8cc90a22)) (q (w 0x134c3e8869f0a8e 0x18d4026891509b2 0x2e3c23281471216 0x25c249849b03c6) (w 0x24e24e80930132 0x17cc31b823b1ba9 0x23f402a887f028e 0x194c0f340978126))) (q (q (w 0x25542fe842d10c6 0x245426a84d308ee 0x210c02a887f009a 0x17cc04988fd012e) (w 0x1562a38536809b 0x136405804d05ed 0x2d0c58c806f0521 0x8a412f8ccd19d2)) (q (w 0x15245a34093869a 0x1d8c22f8e9a812f 0x1343c6878b0ed6 0xc3c35340998b8e) (w 0x2f242e341478d16 0x173c0a3870b0f26 0x6be02681af033e 0x2f120f1c23b1331)))) (q (q (q (w 0x16444d385210ca6 0x1aa4059807e83cf 0x10d418f82230582 0x1ad41d1851f103a) (w 0x19a43ec86df1036 0x1dec3a3871906c2 0x195c5fc84cd1912 0x152429b407f809a)) (q (w 0x26a428f8abb09fe 0x1b7c329815b085a 0x1fc741881b0da6 0x2a544e68b5d0b22) (w 0x5c2fd82770216 0x18dc234835103be 0x17d411d851916d2 0x1fca03fc00f08da))) (q (q (w 0x3dc1e18f01029a 0x1fcc0a6885a8167 0x88e0a687f68217 0x1ed411683c3174a) (w 0x40407780f7029a 0x1b1a160c0f70216 0x2e9444942d58ae2 0x1eb411683c305cf)) (q (w 0xdf2116c0ef0202 0x4ec08880bb1566 0x8b202bc057026e 0x2ee07b810b0582) (w 0x154c116c4f70911 0x2a5c4d48587085a 0xc3e00d8d8a85ef 0x16c221ac3bb1749))))) (q (q (q (q (w 0x99c4bf44418332 0x99c5488466888b 0x1343ad44479a0a 0x124e02687e4890f) (w 0x1c1a24dc04d0fa5 0x1343ba449d809a 0x1356026871a89a7 0x1c7204dc04d0135)) (q (w 0x13439044d7809a 0x14de026870a89b3 0x1d8a2b8c04d0ef5 0x13438245fd809a) (w 0x1a4602687708c63 0x2f52252c04d0949 0x1343bb46ad809a 0x1c1e026898e8e0b))) (q (q (w 0x1c0a385c04d17c9 0x1340aa4703809a 0x1c6e0268c6e82ab 0x33b238ec04d18d5) (w 0x1346854721809a 0xcae026832a8e8f 0x37e2098c04d0261 0x134500475b809a)) (q (w 0x198e02686628ec7 0x34523b8c04d1c39 0x13471f4775809a 0x94602682508eef) (w 0x253a3bdc04d1c89 0x134688478b809a 0x1f4e0268ea48fa3 0x3bfa3efc04d14c9)))) (q (q (q (w 0x1345eb47e5809a 0x1bf602686fc9007 0x3aba405c04d1de1 0x1340584825809a) (w 0x210e0268b6c8163 0x15e2431c04d165d 0x1347964579809a 0x225e0268a3c90ff)) (q (w 0xe5244dc04d1e3d 0x1346e64395809a 0x22ce02689c49147 0x397a45dc04d1e49) (w 0x1345a248cb809a 0x1c46026871091a7 0x27c2026c04d0549 0x16b446642a5823a))) (q (q (w 0x23b6342862c91c3 0x20247ecd811d81 0x10f2010c021096a 0xbc43ef40818e46) (w 0x60433486a1112e 0x3484439490b8816 0x17e4b7805e921f 0x10f4488c76509a5)) (q (w 0x12b628584ac9227 0x250a48ac34d0d8d 0x23aa48cc50d0b36 0x29440928ca101d6) (w 0x1e22475c8a9069a 0x7544dc491f81da 0x24bc2a488ea9263 0x23ae57c86cb111e))))))))) (q (q (q (q (q (q (q (q (w 0x26e203bc09f00ed 0x24bc0ea834d024a 0x2be436588eb111e 0x154c0928afe91d7) (w 0x253e2ce87dc926b 0xa524aac5c90dd5 0xef4627429580de 0x25c63378a2c92df)) (q (w 0x18dc4c989e716d1 0x253a4c7c5f30476 0x24924c9c6eb136a 0x764055499787e2) (w 0x3aec4924999838e 0x268e1e18c4e933b 0x1bc233fc4a90cfd 0x252445b49ad8d26))) (q (q (w 0x1a4a4e2c99d1363 0x249437a86f107ee 0xd4463387a293cf 0x248a4f7c6c306a6) (w 0x2452500c34d1bd2 0x233a505c6050bca 0x282c0fe84350efa 0x39844238a01100e)) (q (w 0x15b4414889f1246 0x24843ee86eb1ac6 0x248c1e286790cfa 0x28566728a01938a) (w 0x271650a89c51245 0x1f4a50ac9491245 0x1f4e79887df07a6 0x27143eb88e50cce)))) (q (q (q (w 0xf0c414899d116e 0x28de758889e9437 0x60a51ec3d51825 0x1f4c0cc882901ee) (w 0x15d43eb88e514fe 0x22dc36986e1097a 0x26744e28a37108e 0x28c2ef47d39436)) (q (w 0x267658b86f48147 0x60450dc3d30fbd 0xcfa51bca7f1706 0x1f4c467433f8482) (w 0x1f4c5558d8e8fa7 0x1f4e4e2889f069a 0x194c3e98ce51245 0x30d44a547d3938a))) (q (q (w 0x27163ec89230fa6 0x219c4038d31119e 0x27144334a438fa6 0x3dc41449c58fa6) (w 0x2a9471d884694cb 0x27144678a650362 0x27163e988671486 0x5b2521cbaf1249)) (q (w 0x1aa4647802508ea 0x83c18d82830c12 0x264c4914a658cca 0x29b63e988670fb2) (w 0x53e0a781510f15 0x2a9649283e7113d 0x1224e2c9c514d9 0x3b52536cb4303b2))))) (q (q (q (q (w 0x93c0634aaf8fa6 0x11bc2368b9b0c7a 0x1aa40fe821b02da 0x2b43328a2d0c06) (w 0x100a0b6c5e70d92 0xf4455288cf1972 0x5b46d5446f8fa6 0x201c44f834d153a)) (q (w 0x233c65c8925155e 0x211c49087d310ce 0xeec50a446f88de 0x1f4c433866508de) (w 0x20a2237c9c51242 0xeec1e388cf154e 0x1f4c56788671246 0x11be23789c51242))) (q (q (w 0x28561dd8ee31245 0x233c4928bc116ed 0x2714237831b142a 0x24843e988670cca) (w 0x22dc4cb8bbe88df 0x2a458c446f88de 0x2a61a784110826 0x1b9a237c46f113d)) (q (w 0xd344ec49978b5a 0x16742d687dc938b 0x28562f2863293b3 0x381c07582610f45) (w 0x2a962f9823b18ce 0x12fe1dc8c71097d 0x2abe07b8c19100d 0x2da40188d4d0d51)))) (q (q (q (w 0x18dc30a846d09d2 0x8ec53786530be6 0x2ace133889e8063 0x2acc14b848115b5) (w 0x8ec2f986370c2a 0xc6237803111fe 0x20a2240c8970815 0xeec1e388cf1536)) (q (w 0x211c3e988670636 0x245444f48978062 0x26d43ee85f30ada 0x225e23788970dd6) (w 0x233a559c4bf08dd 0x211c18d8ab3155e 0xc63e988670062 0x248c0188e891051))) (q (q (w 0xc63e98867112e 0x219c18d8a430d41 0x253c37348978fa6 0x194c3348a3f1246) (w 0x219c2378031112e 0xeec4c948978fa6 0x32e44bd494f919e 0x1f4c3418c29119e)) (q (w 0x2a9440389ef1052 0x17cc31a86150996 0x225c423823b14de 0x9ac6f3489788de) (w 0x227c1a680fb14a2 0x194c5d186f093df 0xeec65c89d90dce 0x249401887d31326)))))) (q (q (q (q (q (w 0x22dc6d086a09327 0x341442387d90636 0x264c4918669113e 0x1f4c43389ef08ce) (w 0x11be492889708de 0x219c3ec8af3116d 0x225e492889f0fa6 0x225c4918add129d)) (q (w 0x219c414846f100e 0x27ca237c0310fa6 0x22da2e4c16b0b92 0x1f4c43387d9135e) (w 0xc423785c91246 0x233c65c8480912f 0x219c0b588e5112e 0x11bc2e489230fa6))) (q (q (w 0x73c05540318062 0xc6018892488df 0xc601889e7113d 0x29c17f813f1ac1) (w 0x2a7c15882910142 0xbfe4858402814f 0xc44418961116d 0x172622e861e8903)) (q (w 0x1f4e5a7811d1b51 0x26ec1288acd0939 0xd5c1ac8788912f 0x264e1a28364929f) (w 0x7ea4f3c94f1e6d 0xf14454825f014e 0x3dc03f893f1ce2 0x8ec13b83510bea)))) (q (q (q (w 0x385c31d89091c9e 0x1c45b4407f81d6 0x3ec3c485f513ca 0x8ec28c807f1152) (w 0x294203fcd0901d6 0x22a4133892f069a 0x393a053c6c90d96 0x3dc41949ef8776)) (q (w 0x24e42198b0b0b22 0x27ce07f892500fe 0xf14438866513c5 0x24e44f9893f1c9e) (w 0x27ce07f892500fe 0x15d42c886e7127d 0x28fe32980ff124a 0x20cc07f89250a42))) (q (q (w 0x275c4544a4381ee 0x18242f381fd0c72 0x1c403f89390c06 0x290e4f989091486) (w 0x20ca552c5e11371 0x152c6434aaf94f2 0x242407f89250aa6 0x4945524ab393e6)) (q (w 0x14143c54aa59626 0x392c761851d03be 0x2b0a282c8f90fd6 0x77c2f4892f0262) (w 0x392c2828a970a3a 0x10ec21c88f90fd6 0x3fc492807f1272 0x27cc4848a43085a))))) (q (q (q (q (w 0xd3455289f480ff 0xc7c35488a909c2 0x393c46d83c510e2 0x164451f893f13de) (w 0x2acc07b883300fe 0x3fc4928a43085a 0x27cc4848071014e 0x138434b8c5280ff)) (q (w 0x26cc0838788814f 0x364a4f7c3bb01e6 0x27ce454834d1556 0x1b4c4f987d910e1) (w 0x1b1a4f9c8db1186 0x38406d8cb70c82 0x27bc69f843511c6 0x236c454834d00fe))) (q (q (w 0x1e2401980048c83 0x27b40c980e3198a 0x934535837904c6 0xf6c1d18a9500fe) (w 0x24fc4f988a9069a 0x236c72b88db0c82 0x89441940059152 0x41c0798b63020a)) (q (w 0x1fc408814d124a 0x1722002c8a9000a 0x223a019c6470c8a 0xcc36f407f853a) (w 0x290466940338d9e 0x33a428782fb1276 0x111431b8a4d1902 0x2722112c267183e)))) (q (q (q (w 0x198443542fb8c76 0x3ec5c08788888b 0x5dc20a464181d6 0x5de69b83a50586) (w 0x24e2161cc630b5d 0x17c42cf8dc715c6 0x254c44782c311ce 0x4340bb84991656)) (q (w 0x2b2c4928e11127e 0x4344a98ade82ef 0x2b2c4928e11127e 0x5dc26788e70b3e) (w 0x131406880aa82ef 0x354c01682dd0552 0x5740ac87890072 0xb6086808b02f2))) (q (q (w 0x21404488f71e2d 0xb4473815f1d5a 0xe940bb82c70676 0x181c21c878a805b) (w 0x165c36e86b30c06 0xe1c30340899dfa 0x179c6a2408b8876 0xb0e638895282ef)) (q (w 0x136a163c267195d 0xc5462d433b87ae 0xbe617c8818870f 0x3cc74c449990e6) (w 0x71c58c84108be3 0x17c2322c04914da 0xeec45546479702 0x17cc30848e3875e))))))) (q (q (q (q (q (q (w 0x27b611e8c6692a7 0x22aa198c3310385 0xe8c7814917922e 0x4144234917922e) (w 0x3bd440349ef9026 0x28fe5ec881c93e7 0x1fe43f78ef71d21 0x17dc13082789487)) (q (w 0xc74186849c84f3 0x75427b801c863b 0x34624cec99d149b 0xc743a34a6b87e2) (w 0x255c51e82050e02 0x1bf676d86fc94db 0x1f4a559c50f0851 0x2b9c7108abb88d6))) (q (q (w 0x274c0554acb80e2 0x8ac17d4acd83aa 0x2bfe2a0897695bf 0x13b2586cc05090d) (w 0x2cae1488b15857e 0x2bec6d2813d082d 0x1a525a2cb43165f 0x99c5968b2f07ce)) (q (w 0x2cbe3618b450142 0x2cbc01c8b731235 0x1a545964b2f8d8a 0x28401c8b6d8856) (w 0xf9c1be811d168a 0x99c5978a51153a 0x17dc34a8248971f 0x29441f38b8f044e)))) (q (q (q (w 0x1f4c1338b2f153a 0x2db2124cb450142 0x8a411c8a5107ce 0x9241a68a9d01d6) (w 0x9261338b450142 0x1ac147802f1469 0x36945958da50492 0xa24616424984ce)) (q (w 0xce44f34289962a 0x223c70c8938851f 0xa3c01d86150d2b 0xccc1a686c30492) (w 0x206a145cc2d0516 0x1bd4145428f8012 0x1f22145cb1907ca 0x105a4f3c92301fa))) (q (q (w 0xa2c14882bf06e2 0x1b245f5428b8512 0x292258ac45d146b 0x2cbe1458dab07ce) (w 0x249215fc331057d 0x27aa198ce29155e 0x1241458339081a 0x3f448f49eb857e)) (q (w 0x27ac595825f0662 0x29240554331965e 0x30aa48fc12106ea 0x1245958b19081a) (w 0x98c48f440d857e 0x154c0a5491f881a 0x1acc31049eb80e2 0x6243458a669493))))) (q (q (q (q (w 0x3a6c312856b17fe 0x14043668b150bd6 0x544658456b88ba 0x1acc34583890a6e) (w 0x17ac55686250312 0x54622e86cd17d6 0x38a4461856b1065 0xf6c12f824f1212)) (q (w 0x10341bd8b43015a 0x27ac124828b165e 0x249415f891f0662 0x247c0a583310a9a) (w 0xa2e14482bf165e 0x174c2ec81af10e1 0x27342c3893f17a6 0x1524484892509d2))) (q (q (w 0x38a44198ed715ce 0x97c597892f0fd6 0x247c144814b081a 0x6be124828b057e) (w 0xa1c0358b4306fd 0x26fc79a4287835e 0xa2e4ba89248513 0x30aa15fc5290b61)) (q (w 0xa1420b433187ca 0xa160d782630386 0xf9c0fe89571185 0x223c0d7828507b6) (w 0xa141f381af06da 0x12613181c30092 0x18f201ac035118d 0x3c2c11e8035090a)))) (q (q (q (w 0xa6412481af0096 0x51402483311632 0x33341f38694806b 0x8a411582270492) (w 0x12c401a4145835e 0x12a01ac049028a 0xa2408e81450072 0x13b201ac1af006a)) (q (w 0xd414682870286 0x98c0554035835e 0x97c11482968093 0x50e4b088b08097) (w 0x1f04430414593f6 0x8f411a887d120a 0x2a0c43041af8472 0x1d7c1158227120a))) (q (q (w 0x36aa0d7c1fd035e 0x1ac3af823986ae 0x3ec43e424980ca 0x21f2142c86119c6) (w 0x24ec09089c5028a 0x18f4482829b050a 0xa160d789090492 0x1a4c07a8a2f0795)) (q (w 0x3c6c67882d30cf2 0x24ec503808306ea 0x24240a281210156 0xd41b08285035e) (w 0x5141968e14828b 0x21f40d789090492 0x3d4411414581f6 0x21f40a288611196)))))) (q (q (q (q (q (w 0xd446487cd01f6 0x18f454f8396828b 0x36ac14b8e69066a 0x1d7c1ab825f1e32) (w 0x242412481af028a 0x24242728142828b 0x50e0a280eb10fa 0x5164b0828f1179)) (q (w 0x3c8c37d41af81d2 0x9261b48365068a 0x17ec3df88ad116e 0x139407681af12c2) (w 0x6be15a80d304ee 0x3c8c64f83450df5 0x3b4492836906ca 0xad40d787eb11f2))) (q (q (w 0x20ca0d7c0d304ee 0x21c43f580e91196 0x100c18688a2850b 0x22b442c881b080a) (w 0x1aec1a2834319ba 0xf4407486c906ca 0x6bc14284e506f6 0x6be08e83590286)) (q (w 0x258446181631c51 0x20b2142c83310e2 0xa1e2e48aad05de 0x77c35d8347042e) (w 0x23e4714836506d2 0x20cc13b82850d92 0x24bc0928e1e83bf 0x32820efc83303be)))) (q (q (q (w 0xd942a483411262 0x24944db83770f12 0xa1a142cae7024a 0x7c1b286bb068a) (w 0x37d436488f904ee 0x4446fd8532850f 0x11741438789136e 0x1b240ef8285125e)) (q (w 0x1ac11c87a083bf 0x3684310423980ca 0x22e4142ce69049e 0x1b241a086bb0686) (w 0xddc240428786ca 0x2b9c09289fb012e 0x378a143c469050e 0xa2649783f1199a))) (q (q (w 0x3ec4428287125d 0x2fc40678068851b 0xa24415828d00d3 0x2a74666846b0f42) (w 0xd541f884e51b56 0x3d44154289925e 0x119c6828287850e 0xa3649780fb110a)) (q (w 0x3ac186c1af1109 0x2344146832d8f42 0xa362338d05006a 0x33a41cb80150561) (w 0x97c115823919a2 0x24bc146801706ae 0x3b441bd428d8512 0x11344c887a1023a))))) (q (q (q (q (w 0xd4468863b13ca 0x255c442433180e2 0xf2e0fe823b0713 0x122c30c84e116f1) (w 0x36ac19a886887b7 0xf6c22689910662 0x18ec1e5829b0616 0x24bc03887d308d6)) (q (w 0xa2614488b9051a 0x14dc3b185bf0bad 0x117c3b4876f0d5a 0x7f431086230d16) (w 0x352c48e829b049e 0x15442a984e1019e 0x179c246848b1256 0x11b447487db08d6))) (q (q (w 0x21a2146c0ad00e2 0x37b419a88850f82 0x381c198c4b10532 0xd4468828d04ce) (w 0xa3603882891252 0x381c01782350679 0x1b0c01a826712b2 0x3924434402f9b56)) (q (w 0x13f43e0882b125a 0x122c2a9837715c6 0x2474017846b091a 0xd5c44287a101fa) (w 0xa346d5834d06b2 0xa24494892f00e2 0xa246718928805f 0x372a146c34d110a)))) (q (q (q (w 0x119c4978b17050e 0x1e841a68885005e 0x186a143c35906ae 0xa1c6678869051a) (w 0x1b0c1ac83570f42 0x275a143c02f08ce 0xa2449482670662 0xa364978dab00d6)) (q (w 0xcc607d87c11109 0x12c19ecce31109 0x36ac03582891252 0xcc419643cb925e) (w 0x24a4434803511a2 0xa3414488690796 0x1e84119830c865b 0x3bbc19a8ccf0536))) (q (q (w 0x27c035828d065a 0x234401782871b56 0x3742017c92f006a 0x24bc47487db11a6) (w 0x234414489291a5a 0x3bbc6f14287806a 0x24b472484fd013e 0x20ac07c891d15c6)) (q (w 0x13744948489050e 0xbc144863d00e2 0x378c0a089b6850f 0x154448e83771056) (w 0xbc144863d050e 0x13dc6fe8daa850f 0x137449785530912 0xa24017863d00e2)))))))) (q (q (q (q (q (q (q (w 0x3bbc6e74287850e 0x1c41438885138a 0xbc144892f0c7a 0x281c77787a0850f) (w 0x12c411c8dab19d2 0x48457d428d925e 0x1e845038b170156 0xa3436183571b66)) (q (w 0x24bc14382670962 0x22144b488b8850f 0x39ca14dc34d06aa 0xcb6596830d8d0a) (w 0xcb46e489691109 0x12c414d8e691172 0xa24494892f04ce 0xd4143886911a2))) (q (q (w 0x33c0a084888537 0x338c4428ded0522 0x13744948dab06fa 0x18f4038828710d2) (w 0x12c401782890536 0xd3419e40cf925e 0x24742bb86748663 0x154c2fe85370ec6)) (q (w 0x12bc3b4876f0aa2 0x1a1c345845f014e 0x2d8431186030d52 0x11b42f388e90fb6) (w 0x36ac06780ad049e 0x1b2431e80710662 0x21a465d86650536 0x24bc01a88d1050e)))) (q (q (q (w 0xa24494802f09ba 0xbc212803b005f 0x132c04382d6814f 0x340768458810f) (w 0x7f41198388801b 0x22e419a800d010e 0xd6427284b11b56 0xa244978869014e)) (q (w 0x1994301400d805e 0x179c006842d010f 0xbc144892904ce 0x12c401d8424801b) (w 0xcb2006c02f001a 0xd446880a78bee 0xa3443482891252 0x33e006835704be))) (q (q (w 0x50407f848300f5 0x24b4442804b0c7a 0x21a44db8acf19c6 0x39a445c846b051a) (w 0x97c00b823906ae 0x33c497802f001a 0x205a006c2891252 0xd4700402f9ab2)) (q (w 0x14fa03dc125136e 0x29ec46a40cf88d2 0x4940674239969e 0x3454882670a26) (w 0x33c2a58538819f 0x33e00681250a26 0x334244845b0c45 0x64412782630156))))) (q (q (q (q (w 0x29c2066c06519ae 0x4942f380cd1932 0xd403d887715f2 0x2c4c01d8ac30a96) (w 0x13f44e9407b80ca 0x32c2488d61098a 0x2fc431d8e2d09a2 0x2c4c2a5807b11aa)) (q (w 0xe40328125006a 0x11a4545403b8076 0x4945388afb0d8a 0x7547638a8a80f7) (w 0x98c13380ab08d2 0x52c03d8cd70322 0x233c07a881d00ca 0x33c3d6803b01fa))) (q (q (w 0xd40068125136e 0x1524763881c80f7 0xec234853f006a 0x3d407e88cf00f6) (w 0x4944db80cf0f5a 0x8e2065c035001a 0x1ec2a480cb006a 0x2074467803b1192)) (q (w 0x33c3d680f501fa 0x3409289b7006a 0x152c23483728077 0xdfc53886c50a72) (w 0x1ee006812515f6 0x335c0ea83711371 0x152403d81251942 0x7540a540cb801a)))) (q (q (q (w 0x2d1a067c06b019b 0x26e44f5823988d2 0x9ec5288267019e 0x3409285490196) (w 0x294411c82668197 0x52c650807104f6 0xea11cc00d024a 0x1ec0cc83d1080a)) (q (w 0x27ec40d42398472 0x6c440b81df12c2 0xf4401d8143080a 0x99c2a580cb00f6) (w 0x1d7407d8a5101ea 0x1b142898125136e 0x32da03dc00d0472 0x246c00641df869a))) (q (q (w 0x2d9c40b407b80f6 0xd9443e888301ea 0x32c2a28a510682 0x26dc54884270076) (w 0x1ec234826713e2 0x3409282390a96 0x21541e882ac801b 0xbc0d88a070077)) (q (w 0x1ee4478b17001e 0x1ec25889b70f49 0xe1435b838a80f7 0x99c13189ac8473) (w 0x1e9203dc07b111e 0x1ec4de80fd1396 0x161c54b800c84f7 0x26f4017827b1106)))))) (q (q (q (q (q (w 0x31f4682407b80f6 0x1b2c296846710fa 0x1a4024829684f7 0x279423587a5047a) (w 0x9ec038863b0fa6 0x474088800d0a5a 0x2c5c5b840498242 0x2e4c5114287911e)) (q (w 0x1b2c332831f055a 0x3bbc1e888550513 0x22240888121199a 0x1ec441800d0092) (w 0xa22146c28700d6 0x124444811107a2 0xa2642a807b001a 0xdd4144828d1bfd))) (q (q (w 0x1ec08e828716e2 0x3bbc3d242899106 0x48408e806b140e 0x36ac3618db2851b) (w 0x2154133828d0156 0x4842968e3d0c7a 0x21f4006888900f6 0xab658b86f88537)) (q (w 0x333477781b10075 0x3f407c87a5102e 0x48408e829b00e2 0x352a01dc28900f6) (w 0x112c24787a504be 0x215214dc06b0aa2 0x33bc127828d1c7a 0x14b4235829b10fa)))) (q (q (q (w 0x34144807b023a 0x1a14317429b9112 0x19943028e730bca 0x275c14681fd10aa) (w 0x1ec035829b04ce 0xab214dc03b1112 0x33343d28065143e 0xec14d80ab162e)) (q (w 0x223c03d8121023a 0xe5c14682b08077 0x8ac6688dab1cd2 0x3f43d283570537) (w 0x341458a824f111e 0xec565846710fa 0x1ec088811d0512 0x26da01dc00d0a5a))) (q (q (w 0x12c43d283570536 0x320c0a8407b911e 0x220c280845d0d96 0xf444f5854d10fa) (w 0x2b40ea80cf005e 0x13946d5837b10ea 0x99c3d28359023a 0x223c03d824f04be)) (q (w 0xbe01d87b7001a 0x27c34982ad111d 0x8f414b82630fa6 0x33ea03dc02f00ca) (w 0x153443e888308ba 0x1ec05580cf00d2 0xec14b824f04c6 0x1b34296846b047a))))) (q (q (q (q (w 0x3401780650fa6 0x5462fe8c8480f7 0x624144cbff17da 0x9ec73582979d36) (w 0xec43c88830a02 0x1943e9845d0d9a 0x18ec43e800d005e 0x12401780fd00f6)) (q (w 0x12407e88828093 0x36ac447402f805e 0x1963d283570093 0x12203dc74f0ae1) (w 0x3b43d2835700d6 0x26e40a5404981fa 0xd5c01d854d019e 0x12407e80ed0f4a))) (q (q (w 0x3f4076806484f7 0x3429680a680cb 0x215412f802f1112 0x1e9413d81211dde) (w 0x29e02480fd01da 0xec14c830b02d9 0x215412f85191112 0x1e9413d81211dde)) (q (w 0x19402480fd01da 0x18f20b6c02f014e 0xafc244429989ee 0xa64235854d0c7a) (w 0x4f403280a702da 0x34296804904f6 0x27d2024c02f0076 0x10cc43e855309ee)))) (q (q (q (w 0x2cb2032c06b085a 0x17942f3868504ce 0x199429686031ce6 0x124441828700ca) (w 0x14b401d802f1112 0x342032c855001a 0x99c66780830532 0x75408e828d0f4a)) (q (w 0x1ac04f8eef1276 0x154c64d887c814f 0x3444185011112 0x12601d802f0092) (w 0x19402480a7019d 0xbe01d802f050e 0xee0068b150285 0x1ac58b813f06fd))) (q (q (w 0x52c0278cc08093 0x17b414440658aa6 0x2ab422e8501188a 0x242403b8549125e) (w 0x23e4090817b00ca 0x93c475819110a6 0x1de6518e4a80cb 0x27c44e2812100ca)) (q (w 0xf1432040658242 0x2d345bb893f10e2 0xf441f788c300ca 0xd341bd89c510a6) (w 0x1964e28d090242 0x5041be8eb31945 0xd3407580fb0f12 0x5047298e4a814f))))))) (q (q (q (q (w 0x62c20240cf869a 0x5b60fe8aee827b 0x23e423086ad0ed1 0x116c01e863f02f7) (w 0x1b2c54c8b030b7a 0x4946ef892f009e 0x17ec28c8111023a 0x214c0b6890903fa)) (q (w 0x3dc2f081dc8323 0x24f46ef41dd8296 0xffc53981dd009e 0x64403b885300ca) (w 0x6465988e4a80ef 0x14120eec5fb0c7d 0x125c251857f0116 0xf441981dd02f6))) (q (q (w 0x377c22d804f01ee 0x474092892f1606 0x1dc47581910222 0x24240fe85fb0a32) (w 0xf6067885302da 0x2b5c4ae8c551301 0x275407b893f1066 0xc5c188832310e2)) (q (w 0x2a6c41940778fd6 0x152c497807701ee 0x33e1a689090aa6 0x5b61e880f71c11) (w 0x11b428c85551d4e 0x29c497417b819e 0x29e067817b0a92 0x20cc29a8591127d)))) (q (q (q (w 0xc0c07b83fd0a42 0x26a44978ea714a2 0x33e1a683ff0866 0x29445528303008d) (w 0x3320bdc34d1d4e 0xdd418180ab008e 0x52c22d8e84819b 0x2ac02381d5045a)) (q (w 0x19c31f848c808f 0xde413682690f12 0x44408e8b0308b6 0x35d41bd88eb069a) (w 0x24bc4d4842d008e 0x23ac067890902f6 0xf405385fb069a 0x20ca033c06510a6))) (q (q (w 0x275407b893f19b6 0x9f4107860110e2 0x24bc4d4807717ce 0x19c0b6834d1d4e) (w 0x245201ec853007a 0x8c472540678be6 0x3cc43438a6680ef 0xc5c3508c0717de)) (w 0x275432988c310e2 0x10b449f86170a6a 0x147c25b85910afe 0x53c501152e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336053757865033852),(2,17047134377),(4,837725059920863261),(5,71333560112250490971201669),(6,100616656592982),(8,14631403653),(9,986391685037916307),(10,6383334649110935617672),(12,14631403667),(13,14631403683),(14,118761215754336),(16,9887819639268466335753),(19,663568504858214719061443706896),(21,3726571090403085459461),(22,1144020420774961309),(23,6752319071829623316532),(24,14228562004),(25,4612217502014202634313),(26,106115154387097),(27,116561655931021),(29,60453043250254893008863254),(30,628928854991698592473172058177),(35,35893233135848152057040551067469406293),(36,9408663729243553996937),(37,8560113508450185797768),(38,309515537854918758038709149702),(40,22542136057861),(42,968389382096076896),(43,824256591095341073),(46,9740205143287027277828),(47,207996898847158481117142654980),(48,70124191570778093304029317),(50,6752323574879898247233),(51,1031439775671165030),(52,8449514118147069845637),(54,64877494984711),(57,8449568162992670687328),(58,69218382631766610765037670),(59,1144040211581542553),(60,3984699404446899347473),(61,1328620170230988866),(63,1144013267908698137),(64,14499519186090680950788),(67,55531914428461),(68,20771378184468201444822499143341719558),(69,454914145603887109),(71,563003283292323869),(73,7416460412976784285859),(75,968382783817982048),(76,2393579377594298915494469717999646),(77,1823983139865886726),(78,486445391383642117),(81,990906273673781289),(82,114912388055181),(83,2832506376415851156425926778266750061950345245),(84,7121298999747731169449),(85,11678236816),(88,3763342978062366261264),(89,69218087573941670631874604),(93,864790644794236972),(95,17614238565688953697295518918458474502),(99,1044928033423917201),(101,824251650809790550),(102,534850852541200400581133541472),(106,17593998188563),(108,436885452101165081),(115,117661972979867),(133,864785696656367660),(134,102815948365981),(135,207996898847158477818741964804),(140,1252017190694215698),(141,1252047977422446610),(143,968384431072108646),(147,76471568700152851495034983),(149,819742003801809042),(150,963857191877664914),(152,17115798332346844420839107683149725700),(158,52231164657695),(161,7379521881134630494280),(162,125356809093173),(163,56630217924653),(164,13423091849),(166,5704785945),(167,2150123604822501335320604474130436),(168,32040076422541273087885342),(169,663550369827195340507324743684),(170,166075907614465590813080524401325675610130),(171,119687235224565491083509766),(173,1062975419295498403),(177,6899906537418279641241),(183,7969817686545936883848),(187,56631627194409),(190,549474892626935839),(191,53332488216599),(193,8117522257818525302825),(198,1139516821147672745),(199,7121298999747059966103),(201,117658147291287),(211,22541934731281),(215,495231330306088107722226016309),(217,8449568168489692463236),(224,88521357631584),(225,106114550341785),(226,328798509677707289),(227,106113677910112),(229,88521223381088),(231,88521223315552),(232,106113677893728),(233,7674714822310257369228),(235,106113677860960),(236,106113677795424),(239,824258248953741414),(240,4353895526037841027107),(241,815244452360388652),(243,8449347465716450369565),(244,98531808194118316653608998),(245,3726467505962992566307),(247,117110874611776),(249,1144003926086295593),(250,7010609527556194869401),(252,125359560679527),(273,100065759371329),(274,8449568158045003128934),(284,34088820228122),(291,16040583271),(292,247613699965951798551639113734),(294,869298094726373530),(296,14610114065644726198278),(299,1324083581899038754),(300,125908175700070),(301,1324114368627269666),(302,8338770590665645785251),(304,92919941062758),(306,96218610196582),(307,100616656707686),(309,100616522457190),(310,100617059360870),(311,819750800968704162),(312,2398315445104255746056),(313,131398888071241),(314,819750800901554279),(316,8560257634633377931366),(319,220702223016165384),(322,77075920906972773523185762),(325,116561186054228),(327,837755299376349237),(330,70125113921492577663877265),(331,2393579377896714833338562880487447),(334,1143967636028563481),(337,24741763293189),(338,824258248752439443),(339,1144052850595635241),(343,68915265733147416218181735),(348,58830650449961),(349,98966247530520),(352,7084364962154389446700),(353,1144040212051435677),(354,7010605019008362455194),(355,869297544702009446),(356,190835487593577634169932974801314183357422198263423078),(357,53199119357137852752724021),(358,70126147101307335890870436),(359,1135037411917013169),(362,124259512238235),(364,8560320671284265689221),(368,1807965587151371051030),(371,864794494696194112),(377,6752310007448515977252),(378,68727664812117),(379,497711743266150577927317266461),(380,106115087376412),(381,8449626716386238996644),(382,100067035119783),(383,37782031213234857670189062),(384,16040419431),(388,842273746974982288),(390,131398418047021),(391,8043699249428938686629),(396,12752093228),(398,14610114067294798987270),(405,158471136067117589551607054342),(413,8117540284864371687520),(415,8707894637618642919526),(437,1139527816599535680),(443,53332018634781),(451,56630218072111),(454,1144053407868739628),(458,37782510914149717129895942),(459,8449410519962276364451),(491,120960775757920),(494,104465886896230),(495,106115422822557),(502,102816619552937),(512,140192095010848),(515,6752310027241067487273),(525,89070240825411),(528,1736771),(530,108312768168068),(531,109412279795844),(532,116009349562500),(533,124805442584708),(535,626455090754740651402967826535),(538,1139516820879220900),(542,11953868503918762827780),(543,11953940561512800755716),(544,990910679236739105),(545,8375812721243422630089),(546,8389435445),(547,8449509606301105283174),(553,8707894651364685750405),(554,954875284611965060),(555,68916889258322026468835528),(560,179227241021511),(561,9408663734191960432790),(562,118210990497894),(563,14362935495),(564,13423403111),(565,14362927207),(567,783714856452989024),(572,328801260268757017),(576,14228602964),(579,2324550987356571828230),(585,1783494179163750429),(588,106115086319644),(589,1393944955634237999951901235275096629882961924),(590,1783450743219552262),(594,1824016129241743426),(595,112710814679172),(597,120407396073604),(598,118211795820646),(600,100616455266451),(601,12396707466273219805200),(605,454905896783683620),(607,1031430429687914580),(611,563003284903239712),(612,1139538264443166822),(614,8389353557),(616,12819243169),(617,1783483732595408962),(618,1751925545827958790),(619,1765436344710070278),(620,1805968741356404742),(621,114912656949392),(623,139103053308061),(626,1148520721598849171),(629,269896318663066720822047588356),(632,119990499737670222782545926),(633,114912724066400),(635,114912455172192),(636,114912656949345),(637,139100369035427),(643,531475889428029510),(644,119311307448416),(651,981902380739747986),(658,68726255288365),(666,139100771754148),(667,1841997538375368710),(672,119311441764448),(675,119311441666144),(676,119311441272928),(678,119311307055200),(679,139103053258848),(681,119310501748832),(684,977398780306587745),(685,977397680794959969),(690,8117540287062253871261),(695,68726255165476),(696,1837526928123854914),(700,2535563673063673692252786527436806),(704,8389353501),(715,59380406231075),(717,121510733455456),(718,139103053766752),(719,121510732996704),(721,121510330073116),(723,121510330736736),(724,1139536613565079654),(725,121510330343520),(726,139103053652064),(727,121509793472608),(728,990910679237263456),(730,8389582949),(731,139103053717532),(733,8154442781860312612961),(737,8032096675049588280127517135863814),(738,1139527816666587232),(739,1576312102422495262),(749,120960776274016),(750,120960775880800),(751,120960239009888),(753,9334876759546255319080),(757,463922444504809545),(760,959366237305143324),(761,15369789542),(763,15235047526),(764,8560149530649933652113),(766,1769972933713297474),(767,292766414593712160),(771,454917444138770437),(777,8707894634869326946406),(782,8389304349),(787,131407277744230),(788,131407277252710),(789,131406874599526),(790,1071984269831225446),(791,1071984269830963302),(792,1806001730732261442),(793,1071980969417031782),(794,128108474212454),(795,128108473950310),(796,128106594902118),(798,128108407095399),(802,869298094457823328),(803,7859159751647628066844),(805,4501537039771236974642),(807,6174711875),(808,481941791554625581),(811,1024107),(815,8389484589),(817,30529029805961730265759748),(831,138554371768539),(832,9335119974268372779052),(836,139103523274797),(838,1648378493627318318),(839,140203772993638),(840,1751958535203815490),(841,16040444007),(845,6778429481),(850,60480387555345),(854,14499595754981800034340),(856,1139514621720625180),(881,653654103731903762788488708100),(893,2028404381750012634529708617285636),(894,4612068860683155251206),(895,14499438098204019703812),(896,14647012050793696116740),(897,215421515808933400127878594564),(898,262472305979671137239836409884),(899,262470491963644309505084358662),(900,15089733908562725355524),(901,2028451431934207563698445481984004),(904,563005483590893597),(905,59380808933417),(906,3219725),(908,3350797),(909,14610384323408709820482),(910,262473817026188621641226010630),(911,10847144908894574551048),(912,14610384323408374276162),(913,3219781),(914,3763523139640452431888),(916,3252503),(918,61026049794084),(919,1837529677976879150),(920,8560320691627378417817),(921,4501537032622934810643),(922,486444291267928132),(924,15052993565896005427204),(927,7084410014100092207265),(928,3219749),(929,3252517),(930,124259512262803),(931,119687235102965002542497798),(933,3252519),(936,1062975420436652134),(937,869298094457823389),(938,267426181904570926632681062406),(939,106114751766686),(941,14610114065644726231046),(942,97867407704196),(945,15089873537195483340806),(946,3252549),(949,3252551),(950,3285319),(952,210465826642909663278395498505),(953,774708206148550700),(954,3173047162755119988752),(955,30527812154203187353616390),(956,756693807639068712),(957,30527812208255180518694918),(958,35736879603737),(959,14462742802528689586192),(961,1819515279467397166),(963,1139514621720789020),(964,139648849559684),(965,262470491963644302907209203716),(968,1026909785281298532),(970,729668911339962396),(971,2147688455),(973,851283146057941036),(975,1328622920084013102),(977,954852191243370580),(978,810737003167514676),(980,106115422937127),(982,864780198695960640),(984,100066430959748),(986,729666712316706840),(988,1031442525658071142),(990,1031441426146426982),(992,6778429485),(994,58034785350261517198893081),(996,1134996176338190460),(997,990911779286196428),(999,959370085192925212),(1000,309507981847180732473360662534),(1001,8449433037409784758374),(1002,14831755317),(1004,8389091373),(1006,119860996178004),(1007,37781367125934157930405894),(1008,986391133604241540),(1010,262470491963644311155090112518),(1012,68727664771149),(1014,115460667629670),(1023,8412471988114417819676),(1025,1783485382601162818),(1026,70126036357782601903415398),(1029,119688268314308807794114605),(1040,869297544702009501),(1042,2535563669437265172788473585778692),(1043,119860458913820),(1046,19948973304261590514810884),(1056,1026913082406707240),(1057,3578965623612744343558),(1058,119860459012136),(1061,1062975417752035430),(1063,104465887019031),(1071,4501537034272000852003),(1073,16118228248875984687684932382610309126),(1074,119860459044908),(1077,8389492789),(1085,4501537037571811065906),(1087,29016617963676006952960024),(1088,70126036357782601903390822),(1091,58337054131051667529572405),(1093,534845411969048621400455708724),(1099,16782842246766628977134978689918976006),(1101,16783329051835726748712216444658647046),(1102,14631403702),(1111,837758600931737658),(1113,237704134358433848958984093720),(1114,68726724927524),(1117,29318886388638902076645382),(1119,68726255165485),(1126,119860459208768),(1129,2089338273013732066594577149198342),(1131,68915856024422285364953133),(1135,1148521271623344298),(1136,9335047916674335113280),(1137,1139514621720789050),(1139,17047437516),(1142,1044959371652358246),(1143,14647012061241271173124),(1145,986394433817075869),(1147,120409074065540),(1149,68727664713805),(1150,1139536614437593266),(1153,869299193835266217),(1157,309510399698819962280727650310),(1158,1148482783078531142),(1159,1139510772624687132),(1160,1463728159052103746),(1161,262470492258837264976979705860),(1162,124258908299445),(1163,851279839670779932),(1164,8449595192838920413280),(1171,14094319715),(1177,1139536063003795501),(1178,7933005275835791097952),(1181,97318390276254),(1182,6752323574879495544935),(1184,4362584109),(1185,8449599696438547857609),(1186,436899197472735261),(1187,53331481591837),(1188,8389492795),(1189,139104060186805),(1190,102266795630628),(1191,139650259116164),(1192,864796144299327633),(1193,1062977070777532518),(1194,1139514066260885532),(1195,3959857188),(1197,124259512311955),(1198,53330676531229),(1199,53330676531225),(1200,483381),(1201,55531981414441),(1202,13221142610),(1203,68725986730013),(1205,29140413947945),(1206,4612122903329598840857),(1207,106115154419869),(1208,563006585048506404),(1209,1044931881915711525),(1210,17114341559),(1211,118761685950662),(1212,869298094457880720),(1213,35737349365785),(1214,100065961246871),(1215,1071982616738316390),(1216,436900846606229533),(1217,855784546662293651),(1218,559605119375428575655932231843),(1219,2089023),(1220,139102516641949),(1221,125908175700131),(1222,7896030720147173081234),(1223,69218825407669225529745510),(1224,108314177724548),(1225,434211),(1226,139102986444981),(1227,139104060285024),(1228,106114550341728),(1229,1139536614571606189),(1230,9408812365624584118368),(1231,7121258459103539544200),(1232,53332018757661),(1233,869295345544568989),(1234,68726255525917),(1235,68726725189661),(1237,139103590424749),(1239,17114341563),(1240,954865383973421140),(1241,103366241099939),(1242,16980222140),(1243,100616656674966),(1245,119989614136321549866778630),(1248,1031424382374027410),(1249,70125667436400930001584260),(1250,1148518522441425049),(1251,1031423831544315944),(1252,8560320698775009566884),(1254,8389402709),(1255,8389361723),(1256,68725181472797),(1257,88521357598816),(1258,1139510223473844388),(1260,1139532215987470420),(1261,1031432078418583654),(1262,131403519107230),(1263,1139536611417333862),(1264,1062977070777794662),(1265,59380406591561),(1267,9297888680411686469716),(1268,563017030879158357),(1269,7416352313939464470624),(1270,1031448572972048517),(1271,815243897168265244),(1272,100617462005910),(1273,815235101075144728),(1275,9335119974268909715500),(1276,68726255484973),(1277,140200283398294),(1278,139102986395805),(1279,139102516633757),(1280,8744711553576743043156),(1281,869299194305044649),(1282,1139536614571483293),(1283,779215655408902277),(1284,1787965339506909190),(1285,7748456769202871377956),(1286,846779546565206189),(1287,855786745685557292),(1288,968389382095683686),(1289,139102986403949),(1290,1071965574106234979),(1291,846779546565075101),(1292,139103053258885),(1293,309504959495729198902536282118),(1294,855787295844180131),(1296,5704810549),(1298,436884901003075609),(1299,7896030721796641939608),(1300,59380137852945),(1301,25994340245071138465660932),(1302,59380540940324),(1303,140203705983159),(1304,990912329042010308),(1305,4353854987594686259231),(1306,463918595072901142),(1307,37781367125941305494183942),(1308,8560320698775009304709),(1309,124259244089522),(1310,53330676506655),(1311,1135012665723715612),(1312,8449369985366539518054),(1313,7858997554432419528728),(1314,8389607525),(1315,106115422920868),(1316,554007632735428646),(1317,68726725320740),(1318,972888030699462752),(1319,8781695138458540515430),(1320,968374537145335961),(1321,436889300727308313),(1322,71333523232275341860118673),(1323,32439150157865),(1324,67627213692964),(1325,563009333827960868),(1326,8560320698774203957381),(1327,55529297059881),(1328,40134926082070),(1329,12483649703),(1330,454916344560066601),(1332,1031441426414936227),(1333,77077101521116441236357277),(1334,1967557159286619224573112345477124),(1335,1062975417483559014),(1336,968378385771675801),(1338,40134926139417),(1339,436889298781052953),(1340,53332153114653),(1341,454916894383218717),(1342,55531176370249),(1343,4362412064),(1344,55531042013220),(1346,9408979014204228296861),(1347,91812442480676),(1348,486444290798067748),(1350,486445391383535689),(1351,35738288889881),(1352,118209782268051),(1353,53332488560672),(1354,1031427680909017257),(1355,6174728277),(1356,51682885672982),(1357,53330676416541),(1358,855784546461098086),(1360,26391030816776),(1361,68916889258320926755881160),(1363,53330676391965),(1364,4362444832),(1365,1031430429688086701),(1368,963870936913961112),(1369,117112149655684),(1370,6174711861),(1371,50583239565348),(1372,53331213451272),(1373,69218899275718010443341960),(1374,8412616112100734443564),(1375,68726725247061),(1376,29140413898787),(1377,7933005282983690838118),(1378,139103590375597),(1379,8389435484),(1380,102266795630643),(1381,8449568162992805453977),(1382,95668317397088),(1383,8389435451),(1384,139102919499930),(1385,454892702644117512),(1386,68727664812061),(1387,68725986779165),(1388,53330676359197),(1389,1031433177661751398),(1390,35737148039193),(1391,8449626716386238996643),(1392,68726725288021),(1393,68726255525973),(1394,14351864145614343290884),(1396,8560194570494699421841),(1397,842268249416818790),(1398,119989614136321548591611908),(1400,972895731105136665),(1401,17114292407),(1402,8389361717),(1403,115461271609446),(1404,974901),(1405,855784545856962662),(1406,59380406329389),(1407,118211795796064),(1408,59380138057776),(1409,531472590490353686),(1410,896281202871934998),(1411,8389361709),(1412,67626139820100),(1413,68725651447876),(1414,2324550987356236283910),(1415,62870636635070971071570060),(1416,106114550341789),(1418,463918595274227734),(1419,140200551833744),(1420,106114751733918),(1421,1148518520494489624),(1422,819747494715301925),(1423,100066832850989),(1424,104466155495590),(1425,1044961020785565733),(1426,50583374045252),(1427,8154447273364238590130),(1428,14832082997),(1433,140193101766704),(1434,140200483881008),(1435,1148522365094273072),(1436,106115422715932),(1437,140203706032315),(1438,1031417234541551718),(1439,8412471985915394564120),(1440,18444864046566870888793636277804122116),(1441,106115691372688),(1444,105565599039541),(1445,968378385771675807),(1446,68725986992187),(1448,9408681751339047674018),(1449,37480611550194927575646236),(1450,855787295844049043),(1451,3557138473),(1452,454910296507981865),(1453,59380406329380),(1454,8389361749),(1455,68725181423645),(1456,531485236082286630),(1457,10872832132),(1458,563003284097572890),(1459,436895897998598173),(1460,70126147164364328548991108),(1461,59378997141549),(1463,486445391383207977),(1465,109413689352324),(1466,1139532214243139642),(1467,35738289020969),(1468,15905456176),(1469,1139510222869733400),(1470,262472608100405034160608231430),(1471,9297974263098257735804),(1472,103366241132707),(1473,4362584105),(1474,60480387653673),(1475,1135006622772330524),(1476,119860459110452),(1477,6174711827),(1478,110620697468896131712155694),(1480,328789163828871193),(1483,8389484645),(1484,14026637360),(1486,3763460089245669244944),(1487,109406776270916),(1488,7859042642662341509148),(1490,103366375415972),(1491,8560320698774204096645),(1493,53332018872349),(1496,963870937517965464),(1497,486444291670253609),(1498,9335119980317432512564),(1499,864726316384362537),(1500,140200484110384),(1501,204807),(1502,869298094457856160),(1506,1062975417148006469),(1507,1044943977483362406),(1508,6510305365),(1509,10133700633),(1510,7181475876),(1511,954862087452164228),(1512,139103053717600),(1513,1139516820879155360),(1517,8389435428),(1518,12148170884),(1519,67078128689202),(1520,454911396825112612),(1521,981896881436541108),(1524,35738288988192),(1527,35738087710761),(1529,26391030841349),(1530,40134926131225),(1531,35738087579673),(1532,696387),(1533,139104060399829),(1534,138553096503420),(1535,5704925261),(1536,53332622876749),(1537,11544125607),(1538,4228112409),(1539,4362313745),(1540,55528894382085),(1541,59380809375812),(1542,13422567491),(1544,59380406329385),(1546,138550948839547),(1547,105564659392553),(1549,53330676359193),(1550,160630226750391141527820944769468277506052),(1551,8449568167940607778918),(1552,119860459159610),(1553,990912328639078547),(1554,53328260309014),(1555,76473118411316372855619747),(1559,563003284097572889),(1560,869298093518225553),(1561,8389238813),(1563,140200283398310),(1564,139102919499964),(1565,60479917916205),(1566,60479649685552),(1568,1139532216055365696),(1569,990910679707459780),(1570,531476438915391558),(1571,1139510223473844393),(1572,495449291700437025),(1573,53332622778400),(1574,2150175607069896720337866078683142),(1576,8449446546009173213228),(1578,240189082819596848264240037894),(1579,563009333827960900),(1580,51682885673030),(1583,454892702644117542),(1584,14765744275),(1585,68725986992181),(1586,1787965339506622468),(1588,68726725320772),(1590,53330676359185),(1592,125906699329699),(1593,8389402715),(1594,68726725288027),(1595,8338788606713825362083),(1596,12818325552),(1597,140193101783088),(1599,99517815881786),(1600,1031424931995656294),(1602,1765463836863447070),(1604,8389304397),(1605,1139514622123278364),(1606,11953940565911115702281),(1607,7247896585),(1608,8707894651365021622436),(1609,55529901039652),(1610,811061),(1611,14647169694375189192710),(1614,34636696854536),(1617,100616253915238),(1618,40134322102277),(1619,8560194579840548241553),(1620,68726389776420),(1622,106115154280476),(1625,8117540287063797440674),(1626,864791745782644800),(1627,824256599686299750),(1630,8389402701),(1631,139103053717686),(1633,131405666156592),(1635,990910129817329860),(1638,104465886945443),(1640,1148518522240229545),(1642,100616656674879),(1644,14832083052),(1645,68726725287965),(1646,64878099054599),(1647,12483739701),(1648,486445391383273517),(1649,56631627259949),(1650,139104060088493),(1651,116561924391109),(1652,100617260679327),(1657,1044961019846533253),(1658,4353895523839958990921),(1659,8560320680630114459781),(1660,1139516820879122589),(1663,959365687549337652),(1664,9335047916675745087540),(1665,824257699868868660),(1666,1031433178601300070),(1667,53331213467716),(1668,139650124685396),(1670,119988322805682997972582406),(1671,628941851350168900648740094115),(1673,68726255525965),(1675,819744746271768604),(1676,8080529691580627828893),(1677,968391031631978653),(1678,900819983783895049),(1681,76471531775072428353724444),(1682,14462679743887837822992),(1684,1067479020399337635),(1685,9335043413074439938211),(1686,6510092305),(1687,139102516519069),(1688,53330676391961),(1689,810740296265924657),(1690,139104060137645),(1692,139102986395829),(1693,1139540462862295213),(1694,1148522920890761268),(1696,102816619479190),(1699,105784588312519601408966686),(1700,102265856106536),(1703,990910679573217413),(1704,139654956810397),(1706,9335047908977753456668),(1707,119861130395734),(1709,139103590260893),(1710,77076917049169904818954392),(1711,139102986444987),(1712,7010586999660775391376),(1714,1144053408404865052),(1716,1139527816263868512),(1718,124258908332215),(1719,119860459274312),(1721,963870936511217766),(1722,12818325545),(1723,68726255165481),(1724,8560320691627646886052),(1725,76774907085816016391127186),(1726,139654957080789),(1727,139654957015228),(1728,139103590588621),(1729,139102516641888),(1730,125908712857797),(1734,574473397090681576128855122066),(1736,17047175221),(1738,11073445941),(1739,64684394069654519379607574),(1741,1148520721598955670),(1742,6198835678227974996008),(1743,9408663734190483832934),(1744,140200283398255),(1745,76775239019109756154749091),(1747,495449290224181289),(1749,9408663734191557648528),(1750,1031432078150107238),(1751,1139536614571597997),(1752,117110136520866),(1754,139104060350560),(1755,9335034389382376636596),(1756,125358956970084),(1757,4362559535),(1758,17113292845),(1759,119860458881048),(1760,12818325536),(1761,140200685797400),(1762,114903864606728),(1764,8375637058863494217830),(1769,5756068751471416836120),(1771,1139532216055037976),(1772,69218862391245859177250918),(1773,653654103178505948025053118473),(1774,118761685704851),(1776,139648514072660),(1778,842273747243344016),(1781,35738087710765),(1783,1139514620110077996),(1784,117655663714311),(1785,7084364968756828586048),(1786,434195),(1792,864790645130338368),(1793,1139536614504374429),(1794,1026922973514604573),(1797,69218973071709751813152921),(1799,7379400247656378327068),(1800,139654957080733),(1805,68726255427661),(1810,959372284619071552),(1813,8043627195683594150051),(1815,124258908332195),(1816,76472417353963032892637212),(1817,119988322805685195720671236),(1818,9334894774494252179508),(1819,981896881436475563),(1820,7084396500551558438976),(1822,454916893577846829),(1824,8449568168489692373138),(1827,1139531665762648237),(1828,139101979648157),(1832,9371977417125361033362),(1834,1139532212296941592),(1836,982954919705794484848919207942),(1837,1139536613564973213),(1838,9335119974268373672000),(1840,1139511323186798761),(1842,815242252061605928),(1843,104466155389075),(1844,1148520721599053990),(1845,463922444504834121),(1846,1026920231111262236),(1847,567032759611140857305326977187),(1849,60479918055469),(1851,328789163828887577),(1852,7248584771),(1853,8117540287063797285021),(1854,1139541012483850413),(1855,130307430383661),(1856,8744788135111843749940),(1859,1135006622772568188),(1860,68725986664477),(1861,968374536876777616),(1862,11274821639),(1863,6494015113553259995281),(1864,959355791609102360),(1865,505136966904773384462115471384),(1866,1031440325292630162),(1869,64878367531078),(1871,4362280977),(1872,851283137400242204),(1873,6973684503756694421532),(1875,968378385771700377),(1876,61662227409873644037750941),(1877,3557138437),(1880,846777347407716521),(1883,743134073912107033),(1886,9298154421375527026716),(1887,55528357437478),(1888,14631403698),(1889,6174761045),(1890,139103590326445),(1891,116004986986525),(1892,53332488224785),(1894,6936791021113678594088),(1895,76472712533407704160846004),(1897,12215287927),(1900,9408974484765070073881),(1902,104465887043750),(1904,104465886912675),(1905,68726255214637),(1906,9298185939430254411840),(1907,1148520721599021159),(1908,3726571092053426774041),(1909,7416415369282788204646),(1910,68726255099945),(1911,6752287546632903573640),(1913,130307430506668),(1914,959366236633006104),(1918,68726658211932),(1922,563017030879059997),(1923,29140078370854),(1924,9334917296333632520220),(1926,68726255484964),(1927,68723033874468),(1928,68723033874473),(1929,3557105699),(1930,8449590678241492107427),(1932,77075773301490041740353689),(1934,43984693362735),(1936,4630945797),(1937,5704687621),(1939,59380137795601),(1943,77077433661589509834727527),(1944,35738087579677),(1945,115461003173990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf741cb83931a1d 0x17d41a6836f04d6 0x14d40f3893e819f 0x24bc7538c7707fa) (w 0x17d441980cf014e 0x1dc075878901ee 0xffc01e893901f6 0x34244298065069a)) (q (w 0x1963588830807b 0x3ec12082310ee5 0x29e6ba837880ef 0x7f4127832504f9) (w 0x177a053c34d014e 0x19dc00c40cf8b3a 0x5ee2fb898482db 0x2ba20c8c2d50ae5))) (q (q (w 0x7561f28b431632 0x32120eec5a11461 0x14cc2f585fd022e 0x1dca0f3c45d0a0e) (w 0x2162116c0f3020e 0x2a5c433426992c2 0x2cc30e881484f7 0x2ce1a6886d152a)) (q (w 0x21bc143c66118d1 0x2ce43780b30866 0x18f2144c0eb1d99 0x97c025817b1cde) (w 0x1e6c1b680eb0ee6 0x1b6407d806b0512 0x21c40598cd11b56 0x2184085834d04ee)))) (q (q (q (w 0xc945cc80a28097 0x10b455e815b0ca6 0x2a5c28f85750b0e 0x3ec07587730a02) (w 0x11a44ae80968147 0x4945388ca307a2 0x1dcc40a80a310d2 0xd3407d80eb0176)) (q (w 0x216c02588350216 0x12c41a885b014e 0xd34144404b90aa 0x2c12053c10b0147) (w 0x44409f82f70d96 0x29444f88b1710d2 0x3ec12581ed1dc2 0x1dc1a680f7102a))) (q (q (w 0x29c13b887101d6 0xf3203bc10b174a 0x21c418c83f101ee 0x2932053c10b00ee) (w 0x2c5c13d85870aa6 0x21a405386b10632 0x21c4085834d14a2 0x332059c51900ee)) (q (w 0x1ac4059895d0aa6 0x271418c83d1014e 0x42c025807710e2 0x2152025c85510b6) (w 0x29fc41a407781fe 0x41442a40a78352 0x2052059c04b10ce 0x1dc3f980b3014e))))) (q (q (q (q (w 0x29e42d804b10ce 0xf32059c9b30459 0x219c05380b3020a 0x21c2066c8550096) (w 0x2d8c12f81ed9cd2 0x29c066810701e6 0x12c4338855069a 0xd346e08378814f)) (q (w 0x2cc35881a904be 0x17d417d40b38fe6 0x41c0598b62819b 0x18e413c40b381e6) (w 0x6a44c38be8845b 0x21c441a8105102a 0x1dc05380b30fe6 0x215442d804b10ce))) (q (q (w 0x1de7998db08097 0xd3400b81f71319 0x5e1a686c71b62 0xd3407f8ab11b61) (w 0x36c2059c50b014f 0x1320fbc34d199a 0x12a026c85d0f66 0xf4c3bb426984d2)) (q (w 0x9ee13381ec84f3 0xd540258af90509 0x13aa142c5e704d2 0x2d6c1a283471e42) (w 0x21c2146c3631926 0x9a41aa827b050a 0x2904063427b906a 0x18dc13384b10612)))) (q (q (q (w 0x9a41aa81ec818f 0x444034803a83db 0x13946d589fb0ee6 0x21b4063846b06aa) (w 0x34296826904f6 0x20d40f6825f049e 0x3b9c682403b90e2 0xbec12e850b08ce)) (q (w 0x1a62fa822b1ada 0x28bc08884630d25 0x119c682845d0a66 0x142c17d886910c2) (w 0x12c57c86c109fe 0x42c433887106aa 0x7b641a82690076 0x37d441683451581))) (q (q (w 0x1a14349862105be 0x1dcc00f8a2f15f2 0x35b42f2806910ba 0xec0858867183e) (w 0x12c41a826910e2 0x9ee5a88e6684bb 0x1a41f881ed04ba 0xec085886710e2)) (q (w 0x2d8a0f6c83504d2 0x1a40f6823d04f6 0x9a441a887107e2 0x1a601d810b10ce) (w 0x150436385f51cf5 0xbbc12b41ed8a16 0x100a11ec61f0c46 0x12a12ec2f105ca)))))) (q (q (q (q (q (w 0xec3f9885b009a 0x136236806910da 0x6a40db8c8b12a9 0x1c0a13dc3150816) (w 0xd1410e8a2b016e 0x4d409d8c050816 0x37d4547836506d2 0xa1642e88150352)) (q (w 0x1bfc202870f0dc5 0x225c10e82090342 0xa666fa8b5b1d3e 0x300c68d812d1b35) (w 0x2d5453588df10ca 0xed450b887107e2 0x134437827b050a 0x9a41aa804b10b6))) (q (q (w 0xec08588670fe6 0x310a026c06910da 0x27fc142429b8a82 0x42c433826904f6) (w 0x12c034886d10b6 0x99a01dc03b0fe6 0x180a085c24f16c2 0x1acc36882090e3a)) (q (w 0x37d4522856f0cc2 0x218401d886f172e 0x1ecc034886d009a 0xbb4243403b8096) (w 0x2e0c0c080b5009b 0x305c5698c5f14fe 0x216c02587b314be 0x37d457240698076)))) (q (q (q (w 0x12e423a843f0ec2 0x9f435086a70402 0x9a679082ed05e2 0x6041348a090939) (w 0x9a653f80b51706 0x21a213dc9610095 0x35b451d84ff0a66 0x219a142c5f306aa)) (q (w 0x1c9c08c82851442 0x11cc3128df50dfe 0x2174034826910da 0xbc43538bf310b2) (w 0x121c176827d0402 0x2d40c087b304f6 0x2be460b8b8314fe 0x1a6025803b10b6))) (q (q (w 0x1743878df50dfd 0x8045f9885d00d2 0x9ec24382ed04fa 0x29fc05a81810f66) (w 0x216c01d8c171706 0x1bfc3bf40698096 0x1a46fa8c1b00b6 0xbc413e8bf30402)) (q (w 0x1ecc13d848705da 0x2e0c0c08c1710ba 0x12c42d8a7f016a 0x25841ec40698076) (w 0x1ecc6fa86ff0eb2 0x2e0c53f818110ba 0x2e0c14082ed1542 0x305c03482830422))))) (q (q (q (q (w 0x25d4025803b10b6 0x282432b84d28077 0x1a661985810097 0x756133863903a9) (w 0x104201dc03b10e1 0x2594023418f831e 0x11e28085530142 0x134a0f1c1e314dd)) (q (w 0x9ee36782698da2 0x180c60585e70d19 0x182c476869e850b 0x38ba156c6530c1a) (w 0xb9419542bf8bea 0x9409d42d78d3e 0x376c14042ef887a 0xbee0dc8ec885ef))) (q (q (w 0x2462181c64d0c95 0xec42b43098a12 0x142c2a085388077 0xc8e4be853e8633) (w 0xf1c43b83b51691 0x227a195c9890782 0x2dbc41b428b8516 0xcc611580cc865b)) (q (w 0x21da190c3211451 0x3a54648433d8f82 0xdb6360850f0a1a 0x11ba1b8c8f70d8d) (w 0x85c1b143738382 0x202c36f8e330d6e 0xdfe2ce88e086eb 0xe16453890f1071)))) (q (q (q (w 0x1fc440980f9108d 0xe2e3a5823c8713 0xe4e0d281b909ad 0xf2e2ec855f0bad) (w 0x21a093c3af024d 0x6346c840878bce 0x25d4002888f07b3 0xf964b08e0487b7)) (q (w 0xa521f7c5b70dd5 0xfac58c43fd8c72 0x2062206c4130832 0x10e40984417995a) (w 0xea098c5e70866 0x199437483bf877e 0x26cc2f8443f8ca6 0x70c1f48a028897))) (q (q (w 0x2a4c480440d881a 0x2e2c63a808888b3 0x1b44044445f8b0a 0xfcc1cc40898dba) (w 0x11ae69a803a88c7 0x15c2237c6530cca 0x33fc40b44738e32 0xa1614286a08907)) (q (w 0xea242c59d1711 0x5343fa43a5874a 0x2c02245c8830913 0x1174486448d8cc2) (w 0x99c03a448f8d9a 0x2f4c01d4075888e 0x94c3b681e8888f 0x46c515872b0bde))))))) (q (q (q (q (q (q (w 0x94e23f85da83d3 0x11fe5e88c4312ee 0x242a248c5890fd1 0x122a26ecb77062e) (w 0x28ca245c5530a12 0x320454e44e58b82 0x13b63648a4889d7 0x1a8227ec5ed0ca1)) (q (w 0x153c41345058cd2 0x16b475e452197fa 0x347441c45218a42 0x8de11b803a8a67) (w 0x14d6404814d1239 0x2be43698bdf0af1 0x153e0a6880c8a7f 0x6c0088019084d))) (q (q (w 0x8be117803a884f 0xea19fc33f0075 0x154c2ee45559c06 0xd7e06f835e8ad7) (w 0x11da2dec2450f11 0x1e4223bc47b191a 0x11ee086810301e2 0x1a7a2dfc02f10e5)) (q (w 0xdba172c6a905ca 0x34c46e945c983de 0x15a423945d3863e 0x17640578021096a) (w 0x4ec0b981710baa 0x290406640218356 0x142c2878ab308ce 0x3364cd803a815f)))) (q (q (q (w 0x250a0b8c4fb0075 0x395400041738a12 0x201c4a082c08003 0xb063f783ff1dea) (w 0x11ce122863514b9 0x185c120c2410075 0x36fa25ac6530cd2 0xa3227dc59d0b5a)) (q (w 0x1baa2b4ce3d0432 0x18061e285e189f6 0xf442ef8cc30ded 0xc7c55489410332) (w 0x9e679882788c17 0x1fbc3fc8c070ef6 0x19e41e483b3101a 0x1bac329860b0076))) (q (q (w 0x1e9c3fe84fb0dce 0x204227dc7fb1022 0x13aa27dc4fb1b86 0x13ec3fa41d583aa) (w 0x1fea27dc60109d7 0x13ac2f083bb1282 0x1bd41e884fb0076 0x2a9c3f744eb9022)) (q (w 0x13ac730803b16f6 0x29fc0cc800089f7 0xe0c27d87f10db2 0x3a4a000c7ef020a) (w 0x119450a45e19c92 0x1a1440081771766 0x1a84580880d025a 0x300c5098a851b36))))) (q (q (q (q (w 0x2d542f0803b1caa 0x43fc88df142e 0x1fbc1e382c107a2 0x1fc4192881109d6) (w 0x1fc41928a9b09f6 0xaec000c4eb09f6 0xaee74887ee825b 0x28f43a383150939)) (q (w 0x7f414a42c19a5a 0xec6eb8dae89f7 0x6c4403840b063e 0x43fa84eb06ee) (w 0x1fba300c12d0ff2 0x1fe44088601150a 0x2a1c61b4601825a 0x20443f88b3f064a))) (q (q (w 0x1ed433e800b0fea 0x1fbc50b8b551d26 0xecc50e880706ee 0x1f0401d881107e2) (w 0x2e40684eb0fea 0xb543f88f2f0591 0x2b6428686f90fc2 0x34ec72387ef1b7e)) (q (w 0x28740058dd70bc2 0x1f0401d83b30736 0xfc41aa8601101a 0x43fa812d0ff2) (w 0x204458d84eb1022 0x135c13f8ad28003 0x30ea005c70f00ba 0x26ac01d412d8636)))) (q (q (q (w 0xb261e2803a84ff 0x1fda093c3f1024d 0xc6c01d45e18002 0x59e3f081668c03) (w 0x194c33c86010d41 0x182e6a385d68c03 0x3972306cf150075 0xf1467286eb0b3a)) (q (w 0x52e06d814a878b 0x1866449800d1079 0x1cc2169c2d30075 0x1c431e461b8c76) (w 0x1092149c2910526 0x142c62180ed1a9e 0xaa6154803a8c3f 0xea30fc5450c3d))) (q (q (w 0x1b0c6e44623910e 0x19cc719827a8c4b 0x18fe26d801c8c7b 0x2a7224dc49b10d5) (w 0x268c01d464187e2 0x1936762803a8c97 0xea1dbc3b70075 0xec401d43c38786)) (q (w 0xef61de803a8763 0xea19bc3370075 0xcd401d42338466 0x90e121803a866b) (w 0xea11fc23f0075 0x8d401d4227844e 0xeae1d5803a846b 0xea1d9c3b30075)))))) (q (q (q (q (q (w 0xad41e746518cf2 0xf3615a83cc879f 0xea16ec2dd0075 0x19ec01d46738cfa) (w 0xb6e16d803a8ceb 0x92a158c2b50561 0xccc01d424b856a 0xf261e4803a8667)) (q (w 0x1a0a155c2ab0075 0xad40464679856a 0xcbe197803a811b 0xea168c2d10075) (w 0x21401d40838106 0x19ee4cf803a810b 0xea33ecde50075 0x275401d4683941a))) (q (q (w 0xb2e165803a8d2b 0xea359ca550075 0x1d5c01d416382c6 0x1b3615a8c168d8b) (w 0xea371caab0075 0xad460146f7977a 0x1c76623803a8e33 0xea009c2b50025)) (q (w 0x281c01d472b94d2 0x1d1e50e803a8e63 0xea3a7cd290075 0x34bc01d410d821a) (w 0x1d666ad803a8eaf 0xea3afcd790075 0x10bc01d4015802a 0x1da6730803a885f)))) (q (q (q (w 0xea3b6ce310075 0x34ec01d476f93be 0x178e2f1803a8ee7 0xea3bbcac50075) (w 0x390401d477f9b5e 0x1e866ae803a8f37 0xea3d9cd8d0075 0xad477247cd9d62)) (q (w 0x1fa615a8ed88fb7 0xea3f9cd2b0075 0xad43e248099dde 0x202e502803a8f8b) (w 0xea40acaeb0075 0x6cc01d48359702 0x186030803a8367 0xea309c6130075))) (q (q (w 0x212c01d485593b6 0xc3e15a830e9097 0xea42bc9030075 0xb1401d48599276) (w 0x216e715803a858b 0xea42ecd690075 0x159401d486192de 0x2196500803a8acb)) (q (w 0xea229c4530075 0x391c01d46478c8e 0x21a673e803a90cf 0x5ea016c02d0075) (w 0xad4779417b856a 0x21b6740803a856b 0xea23dc47b0075 0x133c295403b878a))))) (q (q (q (q (w 0x1d3c30843c58996 0x274405d881c899f 0x153e2a788d48177 0x2d8a3a7c23f0f29) (w 0x1fca437c0190022 0x2f72291c50d0a46 0x198462b47f3820e 0x4c621d813090e3)) (q (w 0x227a2a7c54f1241 0x228e44988878446 0xd345ee80fb0fed 0x231e32886169173) (w 0xedc45548cb8482 0x5fc0f448cf8756 0x29dc0d5813500a2 0x7a63648b8b152e))) (q (q (w 0x1de1a680b300ed 0x21ba470c37f11b1 0x53447f486f8036 0x53449148019002) (w 0x3445048e9901e 0x1c84689827a91d7 0x14862ce85208e43 0x197c719863d0e35)) (q (w 0x634454437586ea 0x4d231ec9611186 0x6242e34115822a 0x3cc41a878891db) (w 0x10b46e248ff820e 0x16c62a0829b0b62 0x3c444781f30f11 0x18320f9c103020a)))) (q (q (q (w 0x19bc52d460d845e 0x5c47004901841e 0x24161838acc9207 0x70c1f1832f0821) (w 0x59a0e1c3bf088e 0x260c3a380fb138a 0xfc440b8ea1141e 0x1be4182869282cf)) (q (w 0x206441983f1186e 0x20ac7538818860b 0x1afc0aa850107a2 0x1fbc364881f02fa) (w 0x55620b881d029a 0x147c0758bc50f29 0x196c417824101f6 0x194c40f87ab0f16))) (q (q (w 0x205c3f7857d0b1e 0x3ac0ad842a82fb 0x10ec41782410c2e 0x5f428f801f085a) (w 0x1ccc0aa86bd0692 0x163c329814d0fde 0x206c4b088170afa 0x207436486db060a)) (q (w 0x259425a401f882e 0x179435c85e7105e 0x206c4b08817003e 0x7e5ae8669060a) (w 0x21fa0aac00d1031 0x5420adc3251a1a 0x13340c4858f0d9e 0x39ac58186e50dbe)))))))) (q (q (q (q (q (q (q (w 0x1b2440f88231c1e 0x3684276417d803e 0x1b7c40d8e69049e 0xd34419801f1292) (w 0x11a182c819102e 0x346d5817d013e 0x3434409881906aa 0x163c35b827b06c6)) (q (w 0x252437286df1036 0xc1457088331bea 0x1b2440f87ab003e 0x105c40e814d0fde) (w 0x11e02380aa803f 0x5343f785531339 0x5f620b881d1066 0x20ac182cc95091d))) (q (q (w 0x5f44118469012e 0x20cc40c814d0fde 0x20ca1f1c417103a 0x218a182c823060a) (w 0x25ac3bb881b147a 0x111e40f87ab06c6 0x366c18b820b150d 0xd0c40d83f1085e)) (q (w 0x9dc5ac882f088e 0x37d4419801f1062 0x204a217c417103a 0x20ac092842f001a) (w 0x20740a687ef060a 0x208c1f18819082e 0xa0412a8392860b 0x1c3402e832514fe)))) (q (q (q (w 0x31b47898ae50dfe 0x139426b4255829a 0x1eac205840505c6 0x2a642e78386885f) (w 0x10bc0d283930232 0x3428086c90e4e 0xc1423682551026 0x207c6fa83e31e46)) (q (w 0x5343f788190f56 0x1bfc6968417103a 0x37d41f18f231326 0x105c40e881f0f56) (w 0x2b46f584d684ab 0xc161a687691b56 0x204c6368bef09ad 0xc1651e87ab060a))) (q (q (w 0x4441278b150e15 0x3a9c1bd83791056 0xf44107820d03fe 0xd343d58b7705e6) (w 0x105c40e814d0fde 0x1a540b8874e83ff 0x24f46368bef03fe 0x206c51e834d1026)) (q (w 0x205c0a687ef024e 0x7c418883304aa 0x7fe20b881d1032 0x2ffc5e484fd0bf9) (w 0x7fc3b4800d0a02 0x49c40d881f060a 0x95440b814d0fde 0x20c420b881d1066))))) (q (q (q (q (w 0x2d4a093c819003e 0x14042f5848f0bda 0x208c23480971056 0x1fbc40c812702fa) (w 0x2074419801f029a 0x39fc398401f882e 0x1ac25887950fa6 0x206458b82671e66)) (q (w 0x209c2b68b831026 0x1bac4da86f507a2 0x7c419814d0fde 0x1b64290406b8dd2) (w 0x24540708e94812f 0x2072093c5f3086a 0x21ea035c06b082e 0xcd4148417d8daa))) (q (q (w 0x1261338dab0092 0x348a0ffc9611035 0x3ac3ca83dd07a2 0x1fbc00f878701f6) (w 0x205c0358787029a 0x8a40bd420d83fe 0x99c07d811d0f2a 0x2841068813196e)) (q (w 0x19400f834d1b3e 0x20cc0a687ef0db2 0x1ac0ff88170f0e 0x1904419406b9032) (w 0x216403080aa8143 0x2072030c1610fc2 0x26c3c14161935e 0x1ac579883282f7)))) (q (q (q (w 0x31c40c406b9032 0x20bc00f881303fe 0x195c64484d309e2 0x207c6fa87ab099a) (w 0x1d8a106c06b1062 0x34340ad827d05da 0x8345c1832514fe 0x322432b84d30ae2)) (q (w 0x207c3d58df5099a 0x56e097806b1062 0x12e2668c890095 0x2584106c9af1035) (w 0x5820adc15b103a 0x1fbc4b0881b029a 0x270a0adc83302b6 0x18e4038822d023e))) (q (q (w 0x20c43ec820c823f 0x1a34352416180d6 0x1cf43ce81bb0122 0x2b8431884a50302) (w 0x322432b84030816 0x836334831f099a 0x20cc10681611039 0x1ac418801f103e)) (q (w 0x53459c881c82c3 0x20c43ec881b02c2 0xf5429b416180d6 0x204c0568b8317de) (w 0x20bc0f1834d1b3e 0x291432988190ae2 0x252447d84cd0cae 0x7c40f87ab0da6)))))) (q (q (q (q (q (w 0x56c40b806b1062 0x20740a687ef02c2 0x59c40c401f882e 0x56c0b0801f1036) (w 0x105c40e814d0fde 0xd3c050401f9066 0x20a4112881880d7 0x31e454e40a1803e)) (q (w 0x19418f8819069a 0x207400f88290896 0xf340358818815b 0x1b6400f88290896) (w 0x252440d406b815a 0x2b4330806b0756 0x20a422580a1105e 0x9ac6d8406b803e))) (q (q (w 0x20641e8834d06f2 0x28600f882916ee 0x2b6079810716c5 0x1ac40980a11039) (w 0x9ac2938cb28143 0x17cc120861706da 0x29141e8882f06f2 0x20642ba834d1706)) (q (w 0x1b4c4a486e10ca6 0x191c03283ab1036 0x207403588130142 0x2062032c01f1052) (w 0x20744a083d1153a 0x205c0ff881506b6 0x1434413406b80ca 0x1cac40c83570fda)))) (q (q (q (w 0x20a452f882f14ae 0x1db457b40a1803e 0x20c20adc01f1052 0x8bc417815b17b6) (w 0x19440b80a11036 0x2d5c0fe806b1026 0x1ac4098065102e 0x7ec135881882b7)) (q (w 0xd6c0ad8b570556 0x1ac40980a11036 0x1ae03288170bee 0x16604880590e3d) (w 0x60437f81bb0e92 0x1adc1a3873b0e36 0x195c1b28a090816 0x207c3d588311706))) (q (q (w 0x1ddc40e8065102e 0x84410089611036 0x20a419287bd1046 0x205c13b87ff003e) (w 0x28640e81fd00ca 0x206c0888d411031 0xa04127896114c2 0x1ef441180a100b6)) (q (w 0x1ffc00f8829064a 0x7f4032881704ee 0xdc440d40a1903a 0x20c44138ab31292) (w 0x1dbc51c875f0ca6 0x20a42f986371096 0x1e2a0adc06b003e 0x1b4425b81619bea))))) (q (q (q (q (w 0x29145cb82870dca 0x59e40f87ab0cc2 0x78e41883b30f9d 0x225a0ffc01f1052) (w 0xaec6fa8bf71b76 0x7fc40d88330092 0x20a440f87ab02ce 0x82440981fd003e)) (q (w 0x205c0ad882f043a 0x7f4035881d00ca 0x12640c80a11026 0xd040328365102d) (w 0x114c55940498092 0x1adc36f86530d8e 0x1ddc41883630682 0x1ac00f88290be6))) (q (q (w 0x205c02489571036 0x1242b740a180ca 0x2844178065102e 0x1244ab881b03fe) (w 0x23f2024c065102e 0x7c41482590a1a 0x3c3c41883630682 0x1f0441740a1902e)) (q (w 0x1272050c8170142 0x1a840c080bd05e2 0xc7c4a0840b0d52 0x28e43ca80d30e02) (w 0x29bc31b85f30ca6 0x81410c8813105e 0x2840fe820b042e 0x19440b806b0092)))) (q (q (q (w 0x7c414881f0f56 0x2df40674049903a 0x1a2c34384e10aba 0x19dc35086a9104e) (w 0x19640f87ab0ca6 0x208c30d8b571025 0x36d42e98b0100d7 0xbfc41880651052)) (q (w 0x60440f801f0f56 0xc7c20581991282 0x552050c049103a 0x186c411847708ba) (w 0x2f62fd801f1052 0x2f44098a57090d 0x1a2c34b83930e46 0x102c0c080490f56))) (q (q (w 0x2843358941063e 0x28640e8d2d0ba6 0x7c41484e900d5 0x1a9a035c81d0ba6) (w 0x207418f806b0142 0x60441880651b6a 0x250420582ff0332 0x12440f87ab063e)) (q (w 0x19640e801f1052 0x11a457f80ff002d 0x209c28683091032 0x12400f88291b02) (w 0xbfa00bc065102e 0x207c3d5806b863e 0x5c41880a1803e 0x289440e4017903a))))))) (q (q (q (q (q (q (w 0x7c41480ff0fde 0x2f600b8065102e 0x44405e89b71025 0x2b43f781b7026a) (w 0x5c00f882901fe 0x206440e8065102e 0xd340d986c6802f 0x1e6c08440658482)) (q (w 0x258440d8d6d0a1e 0x20a42298065102e 0x36c4fd4065803e 0x15d457a85a2817b) (w 0x12f401981e6819f 0x142436f882b1046 0x210c35b86bd0a82 0x353c418836515ea))) (q (q (w 0x3f43f780cf0ee6 0x258440d80bd0f2a 0x1b042fa80ad102e 0x1b2440f87ab00ca) (w 0x207400f88290092 0x262a032c833002e 0x19440c40bd86a2 0x252415f881a80cb)) (q (w 0x209c2868653015a 0x20c400f88290cea 0x33e00b80650ca2 0x20c4067886b102d) (w 0x5c03286530ca2 0x5c222882e802f 0x20a44b0881b03c6 0x12dc3824065803e)))) (q (q (q (w 0x1960328816819f 0x20a436c86b10f9d 0x2062084c065003e 0x2b4155883311be) (w 0x42441889491036 0x1984032801f1052 0x4244188017105e 0xeac567881a82ab)) (q (w 0x194084883102aa 0x43a032c017105e 0x1814301821b040e 0x33d429880d70cca) (w 0x19400f87ab1056 0x1b2435f855f092e 0x12400b882f0bce 0x19206bc5610ac6))) (q (q (w 0x11a2050c81d0142 0x42657f854108fe 0x38f441185430885 0x35c28586c70212) (w 0x179c36486bf0682 0x15842b1855d0aea 0x20bc40e804900ca 0x20c400f8829002e)) (q (w 0x199441740a18142 0x2b206bc065002e 0x197c2cc4155944e 0x10f448987650f0a) (w 0x180c10d815b896e 0x7c40f8e3d0c0a 0x20bc02485e7103a 0xe2a0b3c065002e))))) (q (q (q (q (w 0x11b441587851c1e 0x12dc0ad829b0b2a 0x180c04e8207085a 0x20a440f8b6f0c0a) (w 0x1242f386c9003e 0x15d40328017105e 0x27605080d702ce 0x204c050c0a71031)) (q (w 0x35c6708b6f102e 0x20a44fc88310212 0x5c4178049003e 0x20a2053c09d00ca) (w 0x2dbc409801f0142 0x20bc0248ce1102e 0x208c6638065002e 0x7c41480651c7a))) (q (q (w 0x20740538603085a 0x5c41780490bce 0x19404e89f90b46 0x7c4148017105e) (w 0x17c4414401781ae 0x3aac1ba401f803e 0x3772032cdf50093 0x2e7c156409d8a82)) (q (w 0x105c00b40a1885a 0x29e52f8008802f 0x22633085910111 0xae42cb879f04b5) (w 0x19941078ebf0e5a 0xc6c51686a101af 0x5a084c20f0cca 0x3bb4330864b134e)))) (q (q (q (w 0x269c00f415b927e 0x230c1d18c710586 0x24e437186690fb2 0x7e49f834d02b6) (w 0x140adc03d1151 0x6ce082801682cf 0x204400288530efa 0x16b4433416782ce)) (q (w 0x5340ad881083c7 0x59e0028167124a 0x214c00f88ff1249 0x5a0ffc3b7000a) (w 0x2e2c044422983a2 0x9560ff88a88113 0x10d40fe843f1415 0x5c411f878901c2))) (q (q (w 0x236c12a88a9086a 0x14084885281c3 0x38649c816701c2 0x28420b3c8350159) (w 0x2424088892f03d2 0x6ac5498135152e 0x5c492859d0ada 0x15d47088d7d11ce)) (q (w 0x23e41dd8995136a 0x5a0f4c00510a6 0x249411fc10515ba 0x19340f488db029a) (w 0x39420f4c81101c2 0x7a407083bb01d6 0x9540ad88da84ab 0x12fa0adc1e9000a)))))) (q (q (q (q (q (w 0x3840028853003e 0x41449241e982b6 0x22a40f488db029a 0x5a082c0171022) (w 0x41608280f781ee 0x291c63880f30b79 0x1f6449288c30746 0x214c07081ff003e)) (q (w 0x22a40ad893f000a 0xf43be8810803f 0x41400f88db1152 0x1a2002c00510a6) (w 0x1444788f90fd6 0x7c13f893e803f 0x2c9c0f188e6807b 0x3c1c1aa877f0766))) (q (q (w 0x1d6c5f782ed1186 0x2b645c18a7f07a2 0x223c47c87eb1412 0x38600f893f000a) (w 0x144478b570079 0xf407088da807b 0x29c2378b5a807b 0x24fc01e89390426)) (q (w 0x1444788a9003e 0x5c7888860803f 0x202a01ec005111e 0x1dc449c817f0aea) (w 0x230c1a183670426 0x4d409d81d1005a 0xb7c002888f0332 0x23cc47340e19622)))) (q (q (q (w 0x295c49c88c31cb6 0xf0407081058212 0x14447832b124a 0x236c01e893f002e) (w 0x412070c8a9003e 0x5c002888f0782 0x7c46d803d127e 0x38440c141059152)) (q (w 0x20440708105005a 0x236c01e893f0656 0xb6454801f002e 0x230a070c1c311b5) (w 0x38452b8f070f52 0x236c01e893f005a 0x7c4548005111e 0x255c0d2804c805b))) (q (q (w 0x22cc5c18c6d04fa 0x82c09787eb0816 0xb418b8005111e 0x1d5c153403d803e) (w 0x13600b8005111e 0x181c1a286ff0015 0x37d45ac8c6d034a 0x258c20588b306c6)) (q (w 0x1344928213064a 0xb409788f90fd6 0xf400f8005111e 0x24fc0258de08017) (w 0x223c47c87eb0eb2 0x2c49c8017000a 0x2492005c01f007a 0x204400b814d03e6))))) (q (q (q (q (w 0x2e00f802d0016 0x154c0388abb1c15 0x5a00fc0cb0a5a 0x1114447402d8b56) (w 0x141c03d403d800a 0x31c22e8033047a 0x230c25e803d1272 0x1aec1a283430dbe)) (q (w 0x24241b28af50d6e 0x32c49f8af911f2 0x223c454800b10a6 0x7c4544033800a) (w 0xce00588530066 0xcc026c4451271 0xce002888f127e 0xef46538b43081d))) (q (q (w 0x1ee31d82370666 0x1ec3ec83df1185 0x24e442988a903a2 0x1ee49f800b007a) (w 0x5cc3608adf1565 0x53449285ab0206 0xf449c807b11b6 0x214c49f80331022)) (q (w 0x2c8c1b4407b8016 0x249435b84490dbe 0x1ec00b8b5f06ca 0x214c01e89390c76) (w 0x2c002888f127e 0x4dc0f3811a807b 0x14c329884b0336 0x23bc36f8217194a)))) (q (q (q (w 0x134c35b86bd0e52 0x30cc1b28af506d2 0x214c47c87eb0b02 0xf432b8df51212) (w 0x24fc002888f15f2 0x1ee00580331022 0x329402981990b61 0x19a40f386fb125e)) (q (w 0x1af41a286df097a 0x1fac1b28af50d6e 0x2be432b8df511f2 0x16ac49f8005111e) (w 0x223c01e890906d2 0x2c0198811000a 0xce03d80170bf6 0x28e4233894f03d9))) (q (q (w 0xcc2f986371a0a 0x2c42988a90b56 0xce03d8017007a 0xcc49286fd0491) (w 0x2c47c87eb0bf6 0x14447893f1bea 0x26ec21882688067 0x24e42b78287148a)) (q (w 0x24246fa86570066 0x23e43f5893f007a 0x1d5a019c005111e 0x24e4002888f0432) (w 0xb8c381811a807b 0x2a3c2058135180a 0x18f446d81a91d3e 0x1c9c005803310a6))))))))) (q (q (q (q (q (q (q (q (w 0x144478df50dfe 0x2492029c8f90fd6 0x191446d814d007a 0x22a402980170792) (w 0x824005803310a6 0x223c49c821d0432 0xda4447403d800a 0x35944fe4053800a)) (q (w 0x1f04447407b802e 0x5bc02340c7800a 0x2424023c55300e2 0x20440658acd14fa) (w 0x144478af9029a 0x2c429818d11b6 0xcc45483b30d06 0x3b46bd40e1818e))) (q (q (w 0x214c45481630a9a 0x219c473850d0016 0x41601983b317a2 0x249201ec03d00a5) (w 0x364406380e1020a 0x223c49c803d1022 0xa5c581403d800a 0x2be447c845d0bd6)) (q (w 0x32c2808005111e 0x14e454800b10a6 0xf4029801f1211 0x14e454800b10a6) (w 0x2aa4063c4e10881 0x36d4329865116d6 0x14c4928bd10a9a 0xd446d803d0066)))) (q (q (q (w 0x14e454800b10a6 0x7c2588a4116d1 0x99c31b8225167a 0xf402980350be6) (w 0x7e454800b10a6 0x2aa446181a900f5 0x24946da865112c2 0x14e002888f029a)) (q (w 0x223c02983d911b5 0xcc42988a9000a 0x2c00f8811007a 0x307c51c80ae803f) (w 0x341431b82670be6 0x14b400680748067 0x22a401ecd0508ce 0x22a2029c00b10a6))) (q (q (w 0x1d6005885307b6 0x34b40a384b91899 0x13a46838e9b1602 0x316400b8759063e) (w 0x2be447c87eb06ee 0x117400f8005111e 0x236c0a68811001a 0x1d4454800b10a6)) (q (w 0x1403f407b924a 0x368c07e878880ff 0x35fc03f8811035e 0x214c4548005111e) (w 0x14c03d801f0016 0x14e03a88db1212 0x35fc3ab83b30289 0x242400f88db1c7a))))) (q (q (q (q (w 0x14c002888f1272 0x204453e800c80eb 0x236c03a8925029a 0x242400588531152) (w 0x5a03ac0531272 0x1d40c683e519f2 0x14c00588531152 0x3542029c005111e)) (q (w 0x1444787c10792 0x230c2b4838c80eb 0x5c1bb892512c2 0x236c00f87eb00ea) (w 0x2c42988a9006a 0x27f203ac005111e 0x37d453688c31c22 0xddc00b87591d56))) (q (q (w 0x1d449c8acb124a 0x23e43f5803511b6 0x214c4548005111e 0x14e029801f0016) (w 0x230c0c6884311b5 0x223c47c87eb12c2 0x2c42988a9000a 0x14e0298811003e)) (q (w 0x1d4c6fa80490779 0x1fac4b38c73002e 0x214c002888f11f2 0x24fc00f800b1152) (w 0x208400b404980a6 0x236c14e801e80eb 0x1ee002888f0092 0x13203fc0f9002d)))) (q (q (q (w 0x223c029893f1596 0x22a403d8811000a 0x2042026c00b10a6 0x2fa057c07b01f2) (w 0x163436784c705c6 0x2b540d88a9b12ba 0x13448480af002e 0x1fac03d8811001a)) (q (w 0x2c42988a911f2 0x24fc00f804911b6 0xcd4359404980a6 0x5c49c867d046e) (w 0x1bf446186530cc2 0x24945a68ae106ee 0x7c029893f0092 0x1fac454800b10a6))) (q (q (w 0x16002888f11f2 0x5a005c54b023d 0x1134561401f821a 0x1363ab80168093) (w 0x14e0da8c8f0275 0x5a03dc3bd002d 0x1a0437440af8396 0x12065c6eb0b3a)) (q (w 0x1f6441d40e193f6 0x4162c88b0681f3 0xee41db8851002e 0x1208fc83d0776) (w 0x47e08f81459b7a 0xeac42889d11075 0x47e08f82c91d46 0xf5450d414793de)))))) (q (q (q (q (q (w 0x1ebc41f814710a2 0x5ce07f87f082b7 0x47c423815b151e 0x2b740b9415b828e) (w 0x211c0a3815b0592 0x2f42124147823e 0x1ebc41f806a82b7 0x21441d5811f02e7)) (q (w 0x47e0a3883b075e 0xedc1d180f910a1 0x47e08f883d0776 0x21120a3c4c51cfd) (w 0x8d4169418d8b3a 0x1bcc002419b90b2 0x72e37a8004835f 0x74643b8b2911b1))) (q (q (w 0xd6c07a83550f61 0x231c3c841e786ba 0x7a621281fd0426 0x203c3d387fd0df9) (w 0x16742d68d5683e7 0x85e29a88d083ff 0x211a112c8011191 0x7fa11ec83d029a)) (q (w 0x7fe2ba89d9152e 0x9265e8854d0f95 0x9562f4865d0c09 0x21cc5648b1d06c5) (w 0x7ee13081fa84b7 0x21d2134c8e911b1 0x17bc0f04297959e 0x13cc3e587dc83c3)))) (q (q (q (w 0x9b4317429d8bb6 0x14ac26185da84db 0x261c00242a78b4e 0xaee3478004855b) (w 0xb0e6da86770491 0x19ec1998a6305a5 0xbce286891485bf 0x1e4217fc5a5002d)) (q (w 0x41c1254305823a 0x17d411889c88657 0xdd61f8800486e3 0x121c6c2ab073d) (w 0x346400b43af9772 0xf6659d8004877b 0x121efc9af0009 0x11ec00b43e3881a))) (q (q (w 0x1b4436f86690b02 0xffc2a78961117a 0x39dc259440d825e 0x1e04128825d05da) (w 0x2e0c53f8e8d1412 0x105e74f8277064a 0x20ec1aa81ed0f41 0x7b61e980051072)) (q (w 0x8f42a085651a91 0x3a7c243442f87fe 0x45c09781ed0f5e 0x21242af85610a62) (w 0x19a41ff823d085e 0x5c37085750dbe 0x291420684170b02 0x127c63986d115f2))))) (q (q (q (q (w 0x2eec586411792c2 0x212a0f6c9611d3e 0x7b412e82ed0c42 0xd9435d8653022e) (w 0x291420686df0cd2 0x2e7208bcaf90da2 0x1d2c29782570c42 0x1a74128877508fa)) (q (w 0x45c20183150d32 0xa409d81370342 0x1aec1a286fb0046 0x3a7c1b283691776) (w 0x37d4370855f0ac2 0x291420b86df0cd2 0x127c63986d115f2 0x1f1c1a1853e8047))) (q (q (w 0x18ec60641178942 0x6845aa87b28343 0x45c456810d0762 0x3a7c53f8d31107e) (w 0x25b40db83d1002e 0x239422288f112be 0x40c20d4117829a 0xd0c5ef41a1821a)) (q (w 0x6820f6caf90da6 0x23940f688ad01e2 0xe2c01941a1829a 0x142ca87e90f0a) (w 0x19a478886e5107e 0x107c36c816b0342 0x127c24a8423000e 0x1114478814d11ca)))) (q (q (q (w 0x135a08bcaf9022e 0x301417182210e82 0x2a3c2058aa906d2 0x45c00b81a90efa) (w 0xc3e384451d3e 0x1bc40024003800e 0x45e6748858800f 0x89c1ab825f1e32)) (q (w 0x88615484628343 0x1d843ce82ef0509 0x9a04dc4d50136 0xe4c38387150542) (w 0x102c0d28c6d17de 0x94616a838c804f 0x5a12bc3ad002d 0x2bcc240425d8762))) (q (q (w 0x12150c89f000a 0x34746435795e6 0x2734150438b9606 0x1a1c3458b7c871b) (w 0x1469e81ca875b 0x20c11a82dc8763 0x9a041c09f10b2 0x34b451e87070cb2)) (q (w 0xc7c20183d31536 0x139c35440279792 0xbc41b80270cd6 0x1edc43c831f10e6) (w 0x21d4150814d0fea 0x12e459240278762 0x300427385c70d52 0x1e3c2c18497064a))))))) (q (q (q (q (q (q (w 0x21d451e8bef09b2 0x1edc1508c6d0762 0x155472d8b88813f 0x1d5405843d39bde) (w 0xf4c44486550b2e 0x2cdc17b8bc90e0e 0x1edc26a870d10f2 0x2e0c54d83d1002e)) (q (w 0x31b45f7809f1a66 0x22340a6888f147a 0xec443a82a1071a 0x2fa2013c837004e) (w 0x16fc013409f9666 0x9e150814d0fea 0x153c07480f50f21 0x3c7424340b1819a))) (q (q (w 0x34b40c585cf0f76 0xbde4a08aa9063e 0x345c07480f50f61 0x2c21d8c0171146) (w 0xf2406688bd021a 0xffc17b83b08163 0xa84013896106ee 0xc9454e877885ef)) (q (w 0x3a407a8b350602 0x4341aa83f1145e 0xc9404f43d391be 0x10365998408813f) (w 0x19541a383030d3d 0xc541948c4d1136 0x3428085c1081a 0x2c41e9809f1076)))) (q (q (q (w 0x15dc2c185cd0b96 0x2fe41e483ff0aea 0x2be4002814d0002 0x27e1508377002e) (w 0xc5424e8f2315d9 0x140c2b3885e8607 0xd1e26b87070dfe 0x17640d2830318f5)) (q (w 0xc0e5c582fb17f2 0x2be444d84a3068d 0xd1c18a8400868f 0xbec5fc8c09027a) (w 0xc0c27385cf1716 0x258400282f7013e 0x102a09ec2a1004e 0x146c21d88ef02ae))) (q (q (w 0xc0c2e7813d0d7a 0x27c150800517f2 0x27e013896105ee 0x27c0588af316e9) (w 0x1417b896107fe 0xa840138377002e 0x104022838a813f 0x121c1788c48827b)) (q (w 0x2aa418f8d2d0316 0x2be409e809f1282 0x9c17b800112c2 0x229a04fc2a1029a) (w 0x140abc6f507e2 0x258404f88c105ef 0x3204fc027071a 0x1ca445381191532))))) (q (q (q (q (w 0x23041608a3d1bea 0x1f9c0a6880f05ee 0xa841c68027013e 0x22ec0ab88c085ef) (w 0x9c00282f710a2 0x55e1c688f50fce 0x6e41c982e902a5 0x1c5c18e840b0806)) (q (w 0xd8c1a288ef0dfe 0x366c38c88de82a7 0x212441d8125076a 0x1c9c08c8a99001a) (w 0x54c102820b0dfe 0x41bb801714da 0x37d4755814d000a 0x9c43d7411997f2))) (q (q (w 0xfc021806d001a 0x694554403f95f2 0x401f81190087 0x367201fc2a1029a) (w 0x84c41d810d01d2 0x3a445741198162 0x44fd81a101ea 0x141bb8017029a)) (q (w 0x2a6408889610542 0xa840a68001001a 0x10ac0f44125807e 0x286400c84df108a) (w 0x5c01f85a50b72 0x55c09282a106ee 0x4620d0c027013e 0xffc09281a112c2)))) (q (q (q (w 0x27c01f814d0002 0xa840138377002e 0x3964269411982ae 0x4965e483671502) (w 0x2c4600813d179a 0x44ab8bf907fe 0x5c57c803f029a 0x2ada01fc2a106ee)) (q (w 0x27c08c803f0aea 0xfe150802702ae 0x22543dd804302a5 0xec41bb8eab1bea) (w 0x9c1bb83ff12ae 0x2292021c03f0542 0x37d43dd82c11376 0x155472d8be2813f))) (q (q (w 0x27a058c3c9114a 0xec41c180b10bf6 0xddc00b83ff112a 0xfc150802702ae) (w 0x1eec536409f8086 0x25041e88ea88163 0x22441da81e71cb6 0xffc05888a3114a)) (q (w 0x8647558377002e 0x27c44a82a11bea 0x9c0ab803f0086 0xfe4ba8004804f) (w 0xd3476e818f06f5 0x40c07887c88087 0x2c61108004813f 0x9c27540f18156)))))) (q (q (q (q (q (w 0x219a08cc2a1029a 0x16cc373413d8b66 0x1320a9c86f0ce6 0x2174147418f8352) (w 0x312c14c41a18eae 0x225c5fb818b0342 0x10142058797062a 0x37d45ad8e790426)) (q (w 0x63c2d086e70ca6 0x1f8c4788842831f 0x1684373818f0ca2 0xf920c7c5e102a6) (w 0x63c3ab801710ba 0x54c2d086e70ca2 0x63e33a886e82a7 0x121a0d0c59b17f9))) (q (q (w 0x4ec6028bbb016e 0x2a3c1b282e30686 0x4bc0a940b78352 0x102a0dcc14d0542) (w 0x27a05bc1a9016e 0x27e4b088c1021a 0x14e2086c9611179 0x1c1457a41298252)) (q (w 0x8c32b886b0cce 0x36405b814d0006 0x1a140d740038006 0x2de4b088c08047) (w 0x250400b81b9013d 0xc0a682a1151e 0x169c0d04003855a 0x36618885fe813f)))) (q (q (q (w 0x119a0d0c373002d 0x6e60068d050a5a 0x79e3758d8303fd 0x1b9c23585ad17c5) (w 0x7fe57e887683d3 0x2a72052c0c30149 0x16744ca40c3869a 0x8863298864840b)) (q (w 0x11ca054c3a30151 0xd6c42d42718be6 0x17e012805e851f 0x244a14cc22f099d) (w 0xc3e242c1883a 0x1b60368c1c85d3 0x1217bc3e70009 0xfe400242fb87c2))) (q (q (w 0xc761fb80048607 0x121a2c3e90009 0xfd4002434787d6 0x161f9800486e7) (w 0x5a0aec15d002d 0x57c00b415982b2 0x3be077801682bf 0x5a074c0e9002d)) (q (w 0xf0400b43838772 0xe4e1e380168717 0x5a1d3c3a7002d 0x72400b43b1876a) (w 0x7360e680168393 0x5a0bac175002d 0x40c00b41018202 0x3d607a80168207))))) (q (q (q (q (w 0x5a042c085002d 0x167c00b41bf837e 0xee62d78016876b 0x5a0e7c1cf002d) (w 0xf2400b41c18382 0xf0e1e180168783 0x59200bc179002d 0x5ac046416582d6)) (q (w 0x5e60b583ce811b 0x16ea0edc16b03b5 0x5ac1e643c782d6 0xf26342800682d7) (w 0xc0c0e543cd8d3e 0x37d4104849a879f 0x2e5c45f83690d36 0x3d407487ac87a7))) (q (q (w 0xf9e3328a8c87c3 0x1e1c37589b51aa9 0x1c12381ca87d3 0x40407787ac848f) (w 0x1eb406d81de87d7 0xa520efc0390496 0x342125c0ab10b2 0x8d43d6429589ee)) (q (w 0x2140684227844e 0x6ba11ac06f09ee 0xe6a1f8c68507a2 0x1a073c6c701ce) (w 0xf1422b43f38c52 0x8c34f43c58a16 0xfd61ba81ae8047 0xaac147815f073d)))) (q (q (q (w 0xc041cc415f84ba 0x1842155c37507ea 0xc063298669046e 0x16002837504dd) (w 0x12c137c07f0541 0x1ddc5a4439f80d2 0xfde10988d50416 0x1f0c1fb839f11b1)) (q (w 0x28fa1cfc369118a 0x23143e188d900d2 0x23541e080cc87ef 0x16dc1b482130416) (w 0x1d444648a77147e 0x1bbc1a18f08819b 0x28fc55a83650aea 0x1a6c46a80cd0542))) (q (q (w 0xa841bb839f0ff6 0x1fec34d88d5019a 0x2d5c32840cd873e 0xfe6066896711b2) (w 0x1ee41d880131319 0x232412788931156 0x2e4413e83410686 0x1b34105896b119a)) (q (w 0xfe451f86770ca2 0x4e066839f0ff6 0x194c0098c1111a9 0x2ffc39c4013819a) (w 0x84435e87090a3e 0x3366fa836906ca 0x33415081ef0f79 0x3c4c46287c308da)))))))) (q (q (q (q (q (q (w 0x9f63298c1111aa 0x23241cf82e90ff5 0xdf4002837a85d3 0x224c45581111946) (w 0xd944b081370682 0x1fec13e88c900b6 0x2362002c277073e 0x15c3bb81bd16be)) (q (w 0x22ac39d8a7517ea 0x33410583411126 0xda41b289611412 0x23143e182a11e26) (w 0xe7c2fd80130ff6 0x1eb44ad8d848027 0x7f44498ca30c2e 0x17cc09b83690222))) (q (q (w 0xba45a485f308a6 0x4c3a888c900b6 0x161cf87fb000a 0x16002869b11a9) (w 0x5a009c1111421 0x10cc1434057810a 0x48409f8808819b 0x4de15883968243)) (q (w 0xc7409b87c111a9 0x32d40f7837906ea 0x21dc712825f01fa 0x4841be413781fe) (w 0x389465a825f026e 0x57c455412181fa 0x4fe0e48418826f 0x162c03e84310981)))) (q (q (q (w 0x15b429c407d8ce2 0x2aa0afc42708ce 0xa820dec347068a 0x1441e420b829a) (w 0x9f62948ce6800b 0x2b2174c9b30159 0x12bc16043458e8e 0x3b40b189e6872f)) (q (w 0x1f9c28c828d0432 0x230416388a682c7 0x12400542198686 0x144c4f684288017) (w 0x236410c83628093 0x7f411d888d0006 0x75445342198f7a 0x241c407821904d2))) (q (q (w 0x1f4c453421990a2 0x241c49b821900e2 0xaec0d7421990a2 0x4b606b812c851b) (w 0x18e03184f501a1 0x2ae2068c67912a5 0x2a3c08142c780b6 0xe7e156814d0542)) (q (w 0xec61ae835b0f49 0xc1cf8d0310e5 0x13a4296860a873f 0x2a3a1fcc87d0ab2) (w 0x10f46054401855a 0x53405682a0881b 0x1b821cfc39f06a2 0x138c03e4417982a))))) (q (q (q (q (w 0x106e1a98b7e80fb 0x229a1a2c3ab0689 0x10be3658423801a 0x106e3618ba70835) (w 0x6ba21ac1ab0ba9 0x14345c4443f85ee 0x9740ac839a8883 0x3dc0d9854e8887)) (q (w 0x4f461c8db8888f 0x1e42225c9370592 0x153c07d80eb106a 0xffc49b82c90896) (w 0xdce1b984428897 0x3ec3a389830f21 0x153c1d588a506ea 0x2744150444387fe))) (q (q (w 0x112c22188bd1cda 0x3fc221c3ff0a9e 0x20343be884c8897 0xffc223444b8896) (w 0x4ca225c44b089b 0xa44027837d0222 0x203412f81a9022e 0x22941a680ff015a)) (q (w 0x111c22582330886 0x1c641bc404f87fe 0x95c1ba8399022f 0x95e18e83788267) (w 0x13a18ec37506f5 0x3fc40681a91552 0xdd4061437d889a 0xdec66683048887)))) (q (q (q (w 0x13c07d894107a2 0xffc1be854f069a 0xdf61568b76860b 0x22940278305109a) (w 0xc1619c81bc809f 0x6f2223c1d91861 0x734055444b866e 0x7343628978889b)) (q (w 0x10a22bc6f7037e 0xfc46a404385ee 0x2c2027c8a5009e 0x6f40e5445d869e) (w 0xf8e1df83e288c7 0x66e00782b30335 0x592235c6931539 0x15aa237c5dd13a6))) (q (q (w 0x2292239c097015e 0x13c444810d06ae 0x436199840e809f 0x72420c844b0825) (w 0xe7223bc07b0897 0x6fc05582a902ea 0x1ec22b4175839a 0xe7603f80268553)) (q (w 0xe6617d83a70731 0x2c8222bc2bb1599 0x1184622447b86ea 0x11fe6bb804e88c3) (w 0x120622e83730155 0x1e92247c6cb1115 0x21d224ac01f02ba 0x7c14b44979292)))))) (q (q (q (q (q (w 0x35dc07a80e90f4a 0xf0c24040e9809e 0x3a607b80e8852f 0x1b7c2c786cf1049) (w 0x15bc104821d0dca 0x1ebc41f88370903 0x13c074884101ee 0x3dc41b40e984de)) (q (w 0x3a4776804f117e 0x10cc29240e9809e 0x25c1e086ea8937 0x1baa250c851093f) (w 0x2bc2ee44a38726 0x12de1e080ca895f 0xc9443f44b991b2 0x12e40978213097b))) (q (q (w 0x223225cc04f01d2 0x12e4074849f01ee 0x12e61e08d82893f 0x127e074849f0941) (w 0x28b402780d71ce5 0x83c07488d90cca 0x2322250c04f093e 0x13c3328a8908e6)) (q (w 0xf261e48e7288e7 0x9bc027820f08e6 0x20da137c49f0942 0x214404b84a30f82) (w 0x13c074849f04de 0x60c00f83ea81d3 0x117405d88aa84df 0x9bc0e081cf0156)))) (q (q (q (w 0x198428c86e50aea 0xa820e0c8770786 0x11fc43b81c10366 0x70646c80e9009e) (w 0x1bb443b86531821 0x70404b83c10946 0xee443741c1809e 0x4045b1426f876a)) (q (w 0x7c02b80dd07d7 0xd3c14b81cf04de 0x1fd41e189490ff2 0x13ac13486611aee) (w 0x1fd206ec519029a 0x1252137cd770366 0x2ac0e780570206 0x21d412e80b106e6))) (q (q (w 0xb601686611292 0x59a081c39f1aee 0xa8413781030786 0x13c07481c101ba) (w 0x84c00184bc8207 0x9be275880e839f 0x73c15081b31119 0x37415084b90206)) (q (w 0x37602780e90382 0x14143378a2d01ad 0x13c06e86cd041e 0x25c251833c8207) (w 0x37408188d90383 0x71443e4103809e 0x53453241cf8006 0x13c06e8eed04de))))) (q (q (q (q (w 0x8f206ec10301d2 0x1fc400188370366 0x37606e883d01d2 0x1c2ee89050395) (w 0x40e34d887681d3 0x13a14bca9711a1 0x198455f445d958e 0x1d1a23fc59108e7)) (q (w 0xd3c2e4449f86ea 0x29944a488ab119e 0x198423f82a10206 0x76a250c04f01ba) (w 0x2e320edc5dd07ae 0x1e6402e80910172 0x15fc761405d8e1e 0x1824012805d0d5a))) (q (q (w 0x2a245b782830572 0x23140978665041e 0x1a8a012c03b0d9a 0x35c0d386ad1a4a) (w 0x2dbc5448a970afe 0x83c54084390cca 0xdfc0cb81da80bb 0x11942a381cb0a7a)) (q (w 0x2dbc464805d11a2 0x231401284eb1512 0xec33286cd041e 0x17607f82a0804b) (w 0x1d942e140b9804a 0xa7c35c843d00da 0xae430484bb0b2e 0x1e415e82a31766)))) (q (q (q (w 0x234446b86cb1dd2 0x199410788c50f86 0x94c1e2406d809e 0x1b457f85410536) (w 0x360c47180b909d6 0x941508db517a2 0x128446c803b0d9a 0x9602780dd0206)) (q (w 0x1b61ba81170741 0x3b4a03cc2ad0805 0x37205cc6c9091e 0x35e02782a108fe) (w 0x1ba4375859d13ed 0x1e2081c9070592 0x960128079864a 0x45e0a6847f04dd))) (q (q (w 0x69e2c9866d0dc9 0x1c420edc3f10d41 0x13c41f80cd819a 0xf4c07f883684a7) (w 0xa1c52284370da2 0xa0e3d7883f0e22 0x8742c08b9702c1 0x5860d383690412)) (w 0x37412982830541 0x1baa129c04f004a 0x63608f81e3031a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139100503080984),(1,4362510361),(2,864783494277496885),(3,238),(4,837725059920863261),(5,8449577170191120539750),(6,100616656592982),(8,14631403653),(9,968389382095290391),(10,6235747184072773926956),(11,8117414157133414498332),(12,14631403667),(13,14631403683),(14,118761215754336),(15,102815276302364),(16,32040113302505425337557017),(17,12751568976),(18,1026926279431815209),(19,116560312934465),(21,3726571090403085459461),(22,4320598957793759650985496283545628),(23,6752319071829623316532),(24,14228562004),(25,1031441424938508390),(26,106115154387097),(27,116561655931021),(29,9334917291937733541932),(30,1031434278112927846),(31,1581239),(33,106115490046133),(35,33400565505907696253234007691728969813),(36,69219342069648768820912290),(37,4612068860683155218438),(38,139102515462172),(39,1867876),(40,22542136057861),(41,59380137664529),(42,968389382096076896),(43,66497856775236931906011164),(44,10847144922638604115985),(46,12147957844),(47,25390246441303525526994953),(48,4706061302308096830037340319866924),(49,61964864639088881522802821),(50,37782510936667715266781190),(51,1031439775671165030),(52,4611983285142604193798),(53,4612064357084333187078),(54,842273747578863661),(57,8449568162992670687328),(58,869297544702009372),(59,959367338091946086),(60,532521),(61,106115556016156),(62,3726679194389281349661),(63,14295441436),(64,14499519186090680950788),(65,8707709972439318437932),(66,79724055724060),(67,56631627382829),(68,309515538592874089928961794054),(69,454914145603887109),(70,918811848412078109),(71,563003283292323869),(73,7416460412976784285859),(75,139103052759068),(76,2393579377594298915494469717999646),(77,1204377728755325305931536646681329678998962182),(78,968391030155141216),(79,1135028616427438176),(80,8744788123561736405065),(81,6936800029962670538792),(82,14027391117),(83,837725059585220637),(84,869299194237984937),(85,11678236816),(86,14295670946),(87,88520954478620),(88,846779546229661740),(89,959382731389051049),(91,138550948364341),(92,7969804171896079056948),(93,58035117625853570204524588),(94,125908175724707),(95,17614238565688953697295518918458474502),(97,855784546662424678),(99,990910671720423457),(101,9334917295786024239148),(102,563005484463308829),(103,262472305979671137239366647836),(104,76170886956408315099004973),(106,17593998188563),(107,8412670166296949661792),(108,292766414526554144),(110,1026926279431815196),(112,12550856854),(115,68312204969557683284172978),(116,120960775823456),(119,12147908636),(120,6936818042712248942636),(122,10268745756),(123,12147957788),(124,837761898056622120),(128,12147793948),(129,7379512849192538669100),(130,68725181358109),(132,6778363945),(133,6752269531131862171749),(134,7121298999746523037740),(135,207996898847158477818741964804),(138,47830903496723),(139,5608265114752331030557),(140,1139527266038120513),(141,1252047977422446610),(143,103915996905512),(144,7859177767145380716608),(146,2150185511194600126211085490749446),(147,9335083931726855446630),(148,972895731106373791),(149,819742003801809042),(150,56081871380521),(152,255046176606053935253157068806),(153,6899906541816929165340),(155,58035007116514368512426012),(158,1139527817471950892),(159,869298093987930140),(161,7379521881134630494280),(162,532525),(163,130307430424621),(164,13423091849),(165,972865490711109768),(166,5704785945),(167,2150123604822501335320604474130436),(168,32040076422541273087885342),(169,9335011851584909254700),(170,7896165830885780037784),(171,1135023666410299457),(172,102815008776220),(173,8449554649994765680772),(174,102814740275228),(175,8154433770262743277718),(176,4612140918277193048070),(177,41875002483515317086938431093685682229),(178,837756402512576541),(179,117110606307372),(181,9298023808194400591901),(182,1139541013222342803),(183,7969817686545936883848),(184,139100368953388),(185,6198669004903681466408),(186,58337681405933412396924956),(187,56631627194409),(188,9298010295745848385565),(189,33551602663442038795665414),(190,4353913542086423437362),(191,53332488216599),(193,8117522257818525302825),(198,9334867745195006722088),(199,130307497607212),(200,1017934476763349170),(201,117658147291287),(205,465521676242143196477459046444),(208,95668316930076),(211,68726255362077),(215,1949886),(217,14295670812),(220,8449509606301105332326),(222,12953575568),(223,106113677910044),(224,76471642095265942985875484),(225,1139516820878991404),(226,328798509677707289),(227,106113677910112),(228,106113677860892),(229,190),(230,106113677795356),(231,7379508313153626996761),(232,1135028615018610752),(233,7674714822310257369228),(234,8449514115399230496870),(235,106113677860960),(236,106113677795424),(237,7248273456),(238,1139531116745236676),(239,4624864813922701154592507961016365),(240,531481385576472611),(243,139102583750752),(244,76473265935712872613806124),(245,3726467505962992566307),(246,68723973513269),(247,117110874611776),(249,9297843607025775648792),(250,7010609527556194869401),(251,959371186516959401),(252,125359560679527),(253,68310876614821645363994726),(255,7084360431617800929325),(258,1139531115201470560),(261,14227611673),(262,309515840565989007611914321944),(267,963886881375977558),(268,9297717515585212448808),(272,1067469672066744364),(273,100065759371329),(274,954873085051469896),(275,7084310923361001144364),(276,106113677393948),(278,968384432145981542),(279,125905155678252),(281,99517145063468),(282,497705094764506066768378560540),(283,125905424130092),(284,34088820228122),(286,954868685393428505),(287,959366230794674201),(288,125906229436460),(289,125905155432492),(291,103),(292,9335034403127479705696),(293,574464933171080219927644454956),(294,869298094726373530),(296,68312389328910379384070188),(297,8412580081109256085600),(298,58830650449956),(299,100617260753062),(300,125908175700070),(301,837769598330011693),(302,103916398542876),(304,92919941062758),(306,96218610196582),(307,100616656707686),(308,1135023667216056444),(309,100616522457190),(310,8781695138456392818790),(311,83571205996568),(312,1031434827734229094),(313,131398888071241),(314,819750800901554279),(316,2048686797701373507247487576047622),(317,1783494180170465346),(318,121509726716101),(319,139103590424620),(322,13503503106245048795182),(323,8389435460),(324,6936791021114148356136),(325,14228660308),(326,12752117862),(327,981888085410471980),(329,68915265733147416218247271),(330,60755016410204726159802464),(331,963875879548264512),(332,8560320698775344799788),(333,990910129817288800),(334,8117549295911714947156),(336,1736788),(338,824258248752439443),(339,972894631594926176),(340,106115153362972),(341,846779546565230695),(342,63),(343,68915265733147416218181735),(344,102266259726381),(346,130307430506541),(349,16040452198),(351,125908175773859),(352,32039855012065095822385156),(353,9335083945472763830368),(354,7010605019008362299436),(355,436889300593090585),(356,139100905971756),(357,53198639584143957704482860),(358,70126147101307335890870436),(359,1135037411917013169),(360,130304007315500),(361,6936768498718703976492),(362,124259512238235),(363,2190698326945287159563953180377094),(364,8560320671284265689221),(365,8707709972990349377580),(366,8707709976288884260908),(367,3914970575181272789438627425878060),(368,1807965587151371051030),(370,7248412719),(371,864794494696194112),(372,117110606307497),(375,97926090784102505085403161),(377,1017933926604660917),(378,68727664812117),(379,12953575607),(380,106115087376412),(381,12953575611),(382,100067035119783),(383,139103053766684),(384,8560320698772056154221),(385,12819292319),(386,106115691323561),(388,1031444725486919776),(390,131398418047021),(391,8043699249428670226477),(396,118211795402848),(398,102816619577494),(400,59380137828369),(401,7933045816480721232024),(405,68916630846253165832323117),(406,54407860475112470654386221),(407,106114751782956),(408,1031441426146468003),(409,106114751733804),(410,97318121644076),(411,106114751537196),(413,8117540284864371687520),(414,864790091280154669),(415,8707894637618642337836),(418,959371186785394732),(419,12953575583),(427,1532087),(431,837769598330101922),(437,1139527816599535680),(438,1062975420436734133),(440,8560320691627378516131),(441,842270997523824668),(442,12819325111),(443,53332018634781),(446,4362444841),(447,1139532214645293120),(449,106115557138460),(450,819723305392341020),(451,56630218072111),(452,756650919571193880),(453,139101174472732),(454,14228103265),(457,139100905971740),(458,37782510914149717129895942),(459,32039855012067844601454596),(460,869297544366473244),(462,810732052076306460),(463,12013019161),(466,106115557187628),(467,106115557187612),(469,103916399665196),(470,274853822140283216529620975622),(471,12751568944),(472,842272098378350644),(473,139100906020908),(474,121510732496924),(475,106115557138476),(476,121509792972828),(478,8080529691580627828764),(479,139101174472748),(480,139100904849436),(481,103915995889692),(482,71637267518375069864337608),(483,8154442781860312129565),(484,6778527789),(485,53332421509152),(486,884816),(487,1499295),(492,15973490875),(493,139101174423721),(494,104465886896230),(495,1581243),(496,864780199165165596),(497,1139516819939467308),(498,125356808249373),(499,463926292661215277),(500,1139516270988230684),(501,99516675145756),(502,102816619552937),(503,139102516641820),(505,15637733478),(506,15973441719),(507,9298023757608678498345),(508,7099380687708066996619311508095006),(510,60755016450748669288915046),(512,4362313753),(515,6752310027241067487273),(518,802217790402114154643147259908),(523,1135009372893585500),(525,76170886956406666973044860),(528,1736771),(529,1135000025098584150),(530,108312768168068),(531,14631403719),(532,116009349562500),(533,124805442584708),(535,1135000025098584183),(538,436900847075696665),(542,11953868503918762827780),(543,15973490871),(544,959382732798328884),(545,842273747780313190),(546,8389435445),(547,869298093518102624),(549,869298092443533340),(550,869290396399943708),(553,8707894651364685422636),(554,954875284611965060),(555,1076448831896076384),(556,7896107236805650858016),(558,15301845084),(559,309517654545153862499356188678),(560,98531808189612518070198344),(561,1581200),(562,118210990497894),(563,14362935495),(564,13423403111),(565,8818399451779626811561),(567,544758906142713448415682625565),(569,68726255485013),(571,106113140097052),(572,328801260268757017),(573,12550856870),(575,68726255427613),(576,37782916814587379010936838),(577,959365687548477468),(578,9335047908976948412468),(579,2324550987356571828230),(580,810731501515186228),(581,8006792250477536354356),(582,563005485268672560),(584,68727664812109),(585,1783494179163750429),(586,56523923592980962855976988),(587,837768495126904884),(588,106115086319644),(589,563005484463366189),(590,1783450743219552262),(591,846779546565107756),(593,139102986346524),(594,1824016129241743426),(595,112710814679172),(597,120407396073604),(598,118211795820646),(599,990910675545751580),(600,100616455266451),(601,12396707466273219805200),(602,8449626707039047622765),(603,9334917245206341713948),(606,3542067618670417510424),(612,1139538264443166822),(614,8389353557),(616,12819243169),(617,1783483732595408962),(619,1765436344710070278),(621,114912656949392),(622,37782031213234857468829702),(629,139098422247448),(635,114912455172192),(636,114912656949345),(637,70125113921492577663721509),(642,68726859104301),(651,981902380739747986),(657,9335011884028757565484),(658,68726255288365),(665,900819992306720777),(667,1841997538375368710),(672,119311441764448),(676,119311441272928),(678,119311307055200),(681,119310501748832),(684,977398780306587745),(685,977397680794959969),(696,1837526928123854914),(700,2535563673063673692252786527436806),(704,8389353501),(715,59380406231075),(717,121510733455456),(718,139103053766752),(723,121510330736736),(724,1139536613565079654),(726,139103053652064),(730,8389582949),(731,139103053717532),(735,810740851927425076),(738,1139527816666587232),(740,7859177769894965297216),(749,120960776274016),(750,120960775880800),(751,120960239009888),(752,16979787800),(753,9334876759544912248872),(761,15369789542),(764,8560149530649933652113),(766,1769972933713297474),(768,1139541013221457961),(774,1031444174589943852),(777,8707894634869057962028),(780,864775246866546728),(781,1031441426146467993),(782,8389304349),(783,990910129817010329),(785,58336906516547437068722220),(786,1022416631484268646),(787,131407277744230),(789,131406874599526),(790,1071984269831225446),(793,1071980969417031782),(794,128108474212454),(795,128108473950310),(796,128106594902118),(799,7969912284128411254880),(807,6174711875),(808,139104127590444),(811,1024107),(815,8389484589),(817,30529029805961730265759748),(825,139104127393836),(826,130307497500716),(828,138554371571757),(831,138554371768539),(832,9335119974268372779052),(833,846779546565206060),(836,139103523274797),(838,1648378493627318318),(840,1751958535203815490),(841,16040444007),(845,6778429481),(866,106114751643692),(870,105556404969513),(894,4612068860683155251206),(895,14499438098204019703812),(899,262470491963644309505084358662),(900,15089733908562725355524),(904,563005483590893597),(905,59380808933417),(910,1139510223473811500),(911,10847144908894574551048),(912,1783494178694242370),(914,3763523139640452431888),(916,3252503),(917,1031441426414854188),(919,1837529677976879150),(922,486444291267928132),(927,7084410014100092207265),(929,3252517),(930,124259512262803),(931,855787295844098092),(936,1062975420436652134),(942,97867407704196),(943,8560320691627646812204),(945,15089873537195483340806),(946,3252549),(948,1139511323186765868),(949,3252551),(951,1139536611148349484),(956,756693807639068712),(957,30527812208255180518694918),(958,35736879603737),(965,262470491963644302907209203716),(971,2147688455),(977,954852191243370580),(978,810737003167514676),(982,864780198695960640),(984,100066430959748),(986,729666712316706840),(988,1031442525658071142),(990,1031441426146426982),(992,6778429485),(996,1134996176338190460),(997,990911779286196428),(998,846777347407683628),(1000,309507981847180732473360662534),(1001,8449433037409784758374),(1002,14831755317),(1004,8389091373),(1005,9298185939430253527085),(1007,37781367125934157930405894),(1008,986391133604241540),(1010,262470491963644311155090112518),(1014,115460667629670),(1017,14295670963),(1025,1783485382601162818),(1026,70126036357782601903415398),(1028,6752269528935523483692),(1034,842266049990410284),(1046,19948973304261590514810884),(1058,119860459012136),(1061,1062975417483051052),(1063,104465887019031),(1066,1031432078149599276),(1067,869299193835233324),(1068,97318121750572),(1070,1139527816263237676),(1076,1139541012483850284),(1078,8744788135111842758700),(1079,1786060),(1080,68726255484996),(1088,70126036357782601903390822),(1091,116560447602753),(1102,14631403702),(1105,116561118937240),(1114,68726724927524),(1116,12148170776),(1119,68726255165485),(1125,9335083949869669720108),(1127,851279839670779948),(1129,2089338273013732066594577149198342),(1136,995401079087431744),(1141,117659086823510),(1142,1576312102422495255),(1147,120409074065540),(1152,563005484932898857),(1153,9334917291941558747180),(1160,1463728159052103746),(1163,851279839670779932),(1171,14094319715),(1177,1139536063003795501),(1178,7933005275835791097952),(1186,436899197472735261),(1187,53331481591837),(1188,8389492795),(1189,139104060186805),(1190,102266795630628),(1192,864796144299327633),(1195,3959857188),(1197,124259512311955),(1198,53330676531229),(1200,483381),(1203,68725986730013),(1208,563006585048506404),(1209,1044931881915711525),(1213,35737349365785),(1215,1071982616738316390),(1216,436900846606229533),(1223,69218825407669225529745510),(1224,108314177724548),(1226,139102986444981),(1227,139104060285024),(1228,106114550341728),(1232,53332018757661),(1234,68726255525917),(1235,68726725189661),(1240,954865383973421140),(1241,103366241099939),(1242,16980222140),(1243,100616656674966),(1245,119989614136321549866778630),(1248,1031424382374027410),(1249,70125667436400930001584260),(1251,1031423831544315944),(1255,8389361723),(1257,88521357598816),(1262,131403519107230),(1264,1062977070777794662),(1265,59380406591561),(1267,9297888680411686469716),(1268,563017030879158357),(1269,7416352313939464470624),(1270,1031448572972048517),(1271,815243897168265244),(1273,815235101075144728),(1276,68726255484973),(1284,1787965339506909190),(1288,968389382095683686),(1298,436884901003075609),(1299,7896030721796641939608),(1301,25994340245071138465660932),(1302,59380540940324),(1306,463918595072901142),(1307,37781367125941305494183942),(1308,8560320698775009304709),(1309,124259244089522),(1311,1135012665723715612),(1313,7858997554432419528728),(1314,8389607525),(1315,106115422920868),(1317,68726725320740),(1319,8781695138458540515430),(1320,968374537145335961),(1321,436889300727308313),(1323,32439150157865),(1324,67627213692964),(1325,563009333827960868),(1327,55529297059881),(1328,40134926082070),(1335,1062975417483559014),(1338,40134926139417),(1339,436889298781052953),(1340,53332153114653),(1341,454916894383218717),(1342,55531176370249),(1343,4362412064),(1351,35738288889881),(1352,118209782268051),(1353,53332488560672),(1354,1031427680909017257),(1355,6174728277),(1357,53330676416541),(1358,855784546461098086),(1361,68916889258320926755881160),(1363,53330676391965),(1364,4362444832),(1369,117112149655684),(1370,6174711861),(1371,50583239565348),(1377,7933005282983690838118),(1379,8389435484),(1380,102266795630643),(1382,95668317397088),(1383,8389435451),(1384,139102919499930),(1387,68725986779165),(1388,53330676359197),(1389,1031433177661751398),(1390,35737148039193),(1392,68726725288021),(1393,68726255525973),(1400,972895731105136665),(1404,974901),(1405,855784545856962662),(1408,59380138057776),(1409,531472590490353686),(1411,8389361709),(1412,67626139820100),(1413,68725651447876),(1415,62870636635070971071570060),(1420,106114751733918),(1423,100066832850989),(1426,50583374045252),(1440,18444864046566870888793636277804122116),(1444,105565599039541),(1445,968378385771675807),(1451,3557138473),(1453,59380406329380),(1455,68725181423645),(1458,563003284097572890),(1459,436895897998598173),(1460,70126147164364328548991108),(1461,59378997141549),(1463,486445391383207977),(1465,109413689352324),(1468,15905456176),(1473,4362584105),(1474,60480387653673),(1475,1135006622772330524),(1476,119860459110452),(1477,6174711827),(1480,328789163828871193),(1483,8389484645),(1488,7859042642662341509148),(1490,103366375415972),(1493,53332018872349),(1496,963870937517965464),(1498,9335119980317432512564),(1499,864726316384362537),(1501,204807),(1507,1044943977483362406),(1508,6510305365),(1509,10133700633),(1510,7181475876),(1511,954862087452164228),(1512,139103053717600),(1518,12148170884),(1520,454911396825112612),(1521,981896881436541108),(1524,35738288988192),(1532,696387),(1533,139104060399829),(1538,4228112409),(1539,4362313745),(1540,55528894382085),(1541,59380809375812),(1544,59380406329385),(1546,138550948839547),(1549,53330676359193),(1552,119860459159610),(1553,990912328639078547),(1554,53328260309014),(1555,76473118411316372855619747),(1559,563003284097572889),(1561,8389238813),(1564,139102919499964),(1566,60479649685552),(1568,1139532216055365696),(1569,990910679707459780),(1573,53332622778400),(1576,8449446546009173213228),(1578,240189082819596848264240037894),(1579,563009333827960900),(1584,14765744275),(1585,68725986992181),(1586,1787965339506622468),(1590,53330676359185),(1592,125906699329699),(1593,8389402715),(1594,68726725288027),(1599,99517815881786),(1604,8389304397),(1608,8707894651365021622436),(1611,14647169694375189192710),(1614,34636696854536),(1617,100616253915238),(1620,68726389776420),(1630,8389402701),(1631,139103053717686),(1638,104465886945443),(1642,100616656674879),(1644,14832083052),(1645,68726725287965),(1646,64878099054599),(1647,12483739701),(1649,56631627259949),(1652,100617260679327),(1657,1044961019846533253),(1659,8560320680630114459781),(1664,9335047916675745087540),(1666,1031433178601300070),(1670,119988322805682997972582406),(1673,68726255525965),(1686,6510092305),(1688,53330676391961),(1689,810740296265924657),(1692,139102986395829),(1700,102265856106536),(1703,990910679573217413),(1711,139102986444987),(1712,7010586999660775391376),(1718,124258908332215),(1719,119860459274312),(1721,963870936511217766),(1722,12818325545),(1729,139102516641888),(1730,125908712857797),(1738,11073445941),(1739,64684394069654519379607574),(1747,495449290224181289),(1750,1031432078150107238),(1754,139104060350560),(1755,9335034389382376636596),(1759,119860458881048),(1772,69218862391245859177250918),(1784,117655663714311),(1785,7084364968756828586048),(1786,434195),(1792,864790645130338368),(1805,68726255427661),(1818,9334894774494252179508),(1819,981896881436475563),(1820,7084396500551558438976),(1842,815242252061605928),(1849,60479918055469),(1852,7248584771),(1855,130307430383661),(1859,1135006622772568188),(1860,68725986664477),(1861,968374536876777616),(1862,11274821639),(1863,6494015113553259995281),(1866,1031440325292630162),(1875,968378385771700377),(1883,743134073912107033),(1888,14631403698),(1891,116004986986525),(1895,76472712533407704160846004),(1897,12215287927),(1902,104465887043750),(1905,68726255214637),(1909,7416415369282788204646),(1910,68726255099945),(1918,68726658211932),(1922,563017030879059997),(1926,68726255484964),(1928,68723033874473),(1937,5704687621),(1939,59380137795601),(1944,35738087579677),(1945,115461003173990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc0f1c2ad0ef5 0x3741298851031a 0x9441e87af107e 0x47c0b340dd809e) (w 0x8f4001883702cf 0x20f406e87f1031b 0x14640b940dd804a 0x35c06e8025107a)) (q (w 0x94e08f868881af 0x35c42887c1106e 0x9606e804f004a 0x95a06bc6cb0c31) (w 0x111402740dd84c6 0x224a131c87704af 0x19844a488cf0f9a 0x94131804f0507))) (q (q (w 0xf941d980ca84c7 0x236401d8877096e 0x3b4237403b84c6 0x21da065cbd10a9a) (w 0x33402780f7117e 0x33601d88c5009e 0x1cfc1fd819713d5 0x65e00381cb060e)) (q (w 0xdfc37381470bb5 0x19944f188c90aa6 0xec02780cd11b2 0x254431f40cd8542) (w 0x72c2d683070e7e 0x51e2a480e9000e 0x224a131c097095d 0x9406681218242)))) (q (q (q (w 0x81c368878a819b 0x296c77e86dd0876 0x386c3378b8b0e6a 0xd3409987da853f) (w 0x224c01d88bf10ee 0x2d2a151c8d9009e 0x70415142ad8606 0xc720e0c03b009e)) (q (w 0x2ec2036c06d0326 0x64e1a683e704ce 0x99c27b85f90bbd 0xc0c34980ab0c72) (w 0x64c46481cb000e 0x7fc1a680dd06fe 0xa8423f88d90cca 0xec06688930382))) (q (q (w 0x23820c9c04f004a 0x13c0e082a108fe 0x31426882908547 0x131454885df1be6) (w 0x1b9c3498e7f04ce 0x2ac4b088770546 0xc1c1ba83031156 0x23640c980070396)) (q (w 0x9402782a108fe 0x64e0e088930076 0xec46c88bf009d 0x1724036816a8523) (w 0xec1488877069a 0x64c0e08893019a 0xa46222887680db 0x1eb40b583751999))))) (q (q (q (q (w 0xa44083834d0b92 0x13c46c806d013a 0x704449803b004a 0x3cc3d6406d8326) (w 0x194c0ff8107144e 0xa741e2409d809e 0x36d415a809d0a82 0x64c28c806d17a2)) (q (w 0x224c066803b004a 0x1b674780aa8077 0x291464489bb04f5 0x1eec240409d96b6) (w 0x2c3a066c6611cf2 0x2164055808509ee 0x97405783730162 0x64c07a83b08327))) (q (q (w 0x33443a89e310fa 0x272066c6611292 0x3c204ecdf51cf2 0x332078c25d06e6) (w 0x336453847f01ee 0x37c404ec6610139 0x3436580f7005e 0x29f448341c188fe)) (q (w 0x20243e441ff801a 0x1c407a816f0296 0x52e0ff80af0aa6 0x23d43f381e3005d) (w 0x2b34023800c82df 0x11c53e8102808f 0x1b2c0b7834d01ba 0x3340e0814b001a)))) (q (q (q (w 0xd5c3fc40cd8542 0x221c0a686611292 0xa840a680cd04de 0x17742ba8ac6819b) (w 0x19842a489a7015e 0x108a081c0cd0542 0xec06681030a5a 0x1fd2081c04f004a)) (q (w 0x2760a687a7013a 0x7c1dc816900ad 0x3bc33f87b51b7e 0x68404282dd0202) (w 0x216405581170786 0x8cc1a682ad01ba 0x334443826f013a 0xa840a6804f004a))) (q (q (w 0x3da04ec1030076 0x2ae3e0887308fe 0x22c2066c7c1009d 0x11c36981430886) (w 0x37400686cb148a 0x126c066802f069a 0xec012804f0156 0x40e3e088728157)) (q (w 0x18ca08bc7c1005d 0x99c2588625061a 0x11b42198467010e 0x21c0238906810f) (w 0x229c08b834d01ba 0xec01280ab085e 0x340814047809e 0x41407b40878a5a)))))) (q (q (q (q (q (w 0x13c0128047010e 0x11c296800d114e 0x11e04e82a1004a 0x9bc0998ee30ff1) (w 0x88c082834d029a 0x11c0f9826f0fea 0xa840a6804f013a 0x29f444c40478076)) (q (w 0x154c0f18262810f 0x1eec4508895010e 0xa22043c14d09d6 0x21cc16480fb17ba) (w 0x5342758277010e 0x9401d82a1008e 0x22543bd4087809e 0x65c0a3409d8f76))) (q (q (w 0xf4404b809d1c6a 0x21c2a481cb01d2 0x13c150814d09d6 0x21e01280470076) (w 0x3429683c103cd 0xdd423583f4813b 0xd94004834107da 0x178c017809d12c2)) (q (w 0x13ac0278277010e 0x11c01d82a1029a 0xf2401d4047804a 0x2b42023c04f008e) (w 0x11a043c2490196 0x4744f3409d81fe 0x9e44608355063a 0x1dec60383d1199a)))) (q (q (q (w 0x229c03f88f50fce 0x11c027851904ae 0xec012809d0b7e 0x524064801c813b) (w 0x1504745801500de 0x97c4db8a2719d2 0x1fd41a680dd015a 0x1fdc3e08015888a)) (q (w 0x94023809d101e 0xdd40fb40ab809e 0x1fd40d982e902d6 0x203c3fb80150156) (w 0x11c012804f013a 0xa1c20e8710802b 0x39e40678524813b 0x1b7c36889f90cbe))) (q (q (w 0x6cc01640ab8cde 0xe7c001804f008e 0x2aa016c03b002a 0xb402780470a32) (w 0x1a7c0f0868c805b 0x1e7423a8471043e 0xa404e8c9d0e86 0x1f7c2498a4b094a)) (q (w 0x198461982870b6a 0x16045cb87b710f2 0xc2058a8f05c6 0x365a04ec2770352) (w 0x135c1a2818b030e 0x17f41e887970536 0x10142ba842d083a 0xca45638287034e))))) (q (q (q (q (w 0x1b4436986cf062a 0x291420586ab0d6a 0x6a4554809d0352 0x13c0238025005a) (w 0x72016c03b002a 0x2b440480c9018a 0xc642a081291d16 0x374059812f02aa)) (q (w 0x38c1d0401d873e 0x30c66681f90856 0x5ac1ba831d0d8e 0x2cc17481b3003a) (w 0xb444688a7020e 0x9400a8003073e 0xf0200ac0470076 0x21a00ecd830792))) (q (q (w 0xb66da867310ba 0x21e016840109d5 0x2763e080ff0b7d 0x21c04e8add09d5) (w 0xec0238015003a 0x229a00ac04f004a 0xfc453401d8552 0xee1db8042804b)) (q (w 0x1772023c30b075d 0x1ec20a4087813e 0x3054522409d8452 0x10440e389dc813f) (w 0x5942b940ab8826 0x2ce2cd850d18c2 0x13a004c00910e9 0x5417b82fb013e)))) (q (q (q (w 0xccc04e409f8396 0x5404f8024813b 0x3265e78056813f 0x106419b8689013d) (w 0x32e00a81bd03b2 0x32c055c0ab035d 0x96c1df40cb802a 0x32c17b83a90776)) (q (w 0x32e0e5809f002a 0x2ae22381bd0155 0x2ac1df83bb0205 0x27c065803f009e) (w 0xfdc41e4015802a 0x20e403c8892813f 0x236423f8a3e8157 0x32e02780150542))) (q (q (w 0x7d2067ca9b01ed 0x2fa06ec3750756 0xd240f58be10c92 0x24b412782030b2e) (w 0x135c75383790dfe 0x3641e8840b18da 0x374460895d1e62 0x161c0d8808b1716)) (q (w 0x23d43f3834d01ee 0xd345718269080e 0xa8400a804f004e 0x28a045c0ab0196) (w 0x19bc57040a3823e 0x21443f880270146 0xa8400a804f0116 0x52045c0ab0196))))))) (q (q (q (q (q (q (w 0x28e02782a115c6 0x4c2055cae30541 0x1b4c46740bf8412 0xd342e48eed0dc2) (w 0x23642c688930522 0x540278a3f107a 0x1a6c3fa40cb8116 0x1c1c0c28b6481b3)) (q (w 0x102c6368d130622 0x6c44ae85811dfa 0x1edc03f80dd8b1a 0x54027869b10f2) (w 0x32c045804f01b2 0x36407f808a81b3 0x1e9c06e81b281c7 0x13c06c80e30ffa))) (q (q (w 0x32e065808b002a 0x3fc027869b1119 0x32e04580cb101e 0x3664ab8c970e41) (w 0x22c41b816100fd 0x13c3f887af107e 0x1fc407f80cb10a2 0xa82045c08b0196)) (q (w 0x233c1a7847f0b92 0x21dc4808ad71156 0x5451f858d12ce 0x244417740cb809e) (w 0x182430285890bd2 0x315a06ecc7514b6 0x31d42ec8efd072e 0xc940ed8be881c7)))) (q (q (q (w 0x540278661036e 0x1172065c08b0196 0x306c00a40e98b1a 0x32e065808b11b2) (w 0xc41b8c2f0365 0x32c41e8851047a 0xf82045c0150116 0x297c43b40cb803e)) (q (w 0x40c06588aa8207 0x1fec02780f70ff6 0x3dc5db88768207 0x2ada081c7fb0206) (w 0xecc05341058b0e 0x84c08282a106d6 0x416027801510ee 0x22c08289030ff5))) (q (q (w 0x40e02781090206 0x52082c3750779 0x41e28c8103004e 0x5c408bc0ef07d5) (w 0xc9454d81070116 0x1fd2083c103002a 0x2b6400a412982a6 0x41c1508103009a)) (q (w 0x40e02781090116 0x2adc5e685830249 0xbfc34041078426 0x21dc1e084a30dd2) (w 0x1f0c46282a1020e 0x41e045804f002a 0x4440bf80991421 0x234421a84ff0d5e))))) (q (q (q (q (w 0x2eac5e481351192 0x251c53b8a790b0e 0x5415081070356 0x21da04cc8c50206) (w 0x1bbc3298c110366 0xc72083c3c10b6e 0xd9c08888930682 0x21dc10980a7184a)) (q (w 0x180c53a810e824b 0x310437786530b2e 0x1f0c4a281150cc6 0x6ac4a380510a32) (w 0x23242a18af0822b 0x4ce28581ab1526 0xb940c483270e49 0x294c62581390d52))) (q (q (w 0x12b4464805b09d2 0x29d4464405b91a2 0x180c21681dd0a86 0x194c340805b0bce) (w 0x234409985750dde 0x6ac09282c9022a 0x13c0458099020e 0x5460d8103002a)) (q (w 0x16e02781090206 0x9c04cc5e31071 0x20f400a808b0fe2 0x14641c4410380b6) (w 0xe6c07e87e0820f 0xd5424f813d108a 0xca413c883b0766 0x1014205883907a2)))) (q (q (q (w 0x6c402787af107e 0x26441b4109802a 0x22c08181070212 0x22e02d883d0fe2) (w 0x1f0441b831f019d 0x54027808b0fe2 0x20f2045c05b107a 0x26602d808b031a)) (q (w 0x22c04c8d311079 0xf3202dc01500b6 0x364455408b89d2 0x26646c88c50f86) (w 0x5402786610115 0x68c16b86a8819f 0xb0407184e7036a 0x315c52d8efd0052))) (q (q (w 0xff206cc66118ea 0x3c4349810b066a 0xd5434181ef0d0a 0x33c464889307ea) (w 0x2be44b3809904ba 0x236402d80a310ee 0x16c1418015009e 0x129a04cc8d9009e)) (q (w 0xa82041c15d0106 0x3dc2df40a395c2 0x40e22289a5019f 0x1fe4160827307e9) (w 0x1b4436785890fee 0x1b7c5638949043a 0x41e33088b5050e 0x27ca084c9490ff1)))))) (q (q (q (q (q (w 0x146408387f5134a 0x16c02781030156 0x175a055c099002a 0x1dec4b08d2d18aa) (w 0xe1c0d888f50fce 0x2164149410389d2 0x17041d683cf0216 0x229c0068eeb128a)) (q (w 0x2d9c4c085d9120e 0x10bc02788f50fce 0x8cc07b85870362 0x203c02d809902ae) (w 0x41e15080150156 0xc1c181885900d9 0x255c0fe80070396 0x2234133847b1182))) (q (q (w 0x40c0b188c080db 0x22340368d2d11a6 0x229c006807f01fe 0x41c40788f50fce) (w 0x16c00a804f0156 0x1bc4b9400d8132 0x22c43e80dd0c72 0xaba036c8790cc2)) (q (w 0x1b4654827503fa 0x1b602d8015009e 0x374133863909f5 0xfd4045869310fa) (w 0x3c4058885900da 0x21d400f825d06e6 0x30bc0d988791292 0xe7c001805b0cc2)))) (q (q (q (w 0x340a682a1036e 0x1b604c8015009e 0x229c0568cd50809 0x16c0a682a1036e) (w 0x1b404c8003111a 0x1cd2006c00d002a 0xb2471c406d8872 0x12c41138eea8133)) (q (w 0x160c03640ab84ce 0x8244dd878b1006 0x1f0c6048df506c6 0x1afc36b817d118a) (w 0x9dc06b85e70686 0x2ac06588ab009e 0x140453c8a7d1192 0x26443b88930c32))) (q (q (w 0x3402d82770ff6 0x21ba036c015009e 0x3c41cd86810106 0x7c1aa8375020a) (w 0x20e4498b490782 0x5fc21d82091455 0x30944d08ab71716 0x2314041858714f2)) (q (w 0x21dc3b488928107 0x3402d806d0106 0x1fea036c04f002a 0x1b4150805b0242) (w 0x44407083e48107 0x224c3b48877026a 0x156455140998356 0xa841e0836a8157))))) (q (q (q (q (w 0x213a036c00d00da 0x1b2058c35506ea 0x20c006805b0132 0x7c08b406d802a) (w 0x2ac1918ad08107 0xe7204cc01508d2 0x462055c01501ee 0xe12065c3c107de)) (q (w 0x2ac06583610ed2 0x3436c805b04ee 0xd543ae40cb80da 0x168465f80190022) (w 0x1d9c625840c8033 0x39e43848c550f16 0xd5451a8a9c81af 0x35c02080450f76))) (q (q (w 0x37d44a38945105a 0x39e45ad821d0412 0x1bbc30f865311d6 0x9dc00487470032) (w 0xddc4b0813d07a2 0xca418a8405004e 0x662df81b10816 0x641d989610011)) (q (w 0x22e438e40198b7e 0x18200cc12f0032 0xfd415586270c56 0x1a0c1cd886f05aa) (w 0x82020c3750e8e 0xfe2010c5710af6 0xa421e81dd08da 0x302c5e6886f085a)))) (q (q (q (w 0x1d943c980210caa 0x301c171849d0a6e 0x244ae8f310816 0x1edc28c813d0082) (w 0x251c094839f10f2 0x10601381530362 0x10f4022c4e90045 0x19546058bcd0052)) (q (w 0x127429b87650042 0x2418a83d107aa 0xecc2058c07080a 0x21e443989470082) (w 0x14640a981290f6e 0x2600c81b1004e 0x194c029805f0c05 0x4ec4a386ef08da))) (q (q (w 0x249c3f68cbf0132 0xe7c05685230036 0x1fdc451813d029a 0x6400487690592) (w 0x5402780cb0362 0x1b4006805b04ee 0x38e456789168013 0x13c46c88bf10ee)) (q (w 0x343e080ce801b 0x36004804f00b6 0xa8400cc585053d 0x6cc46287c3009e) (w 0x2446c88bf10ee 0x1fd2010c04f002a 0x6cc05140299a62 0xa63e080290cca)))))))) (q (q (q (q (q (q (q (w 0x840148d31101d 0x13c0048015001a 0x1fdc0018872801b 0x13c19e80088043) (w 0xe4c71c40298156 0x3402d80ab0052 0xbc4602809a8053 0x13bc27384091ce6)) (q (w 0x1edc0db8b6b09d2 0x19943e0831f0fea 0x13c00480270a32 0x1782020c0150052) (w 0xe4c17482a1029a 0xa4006805b0082 0x10606680088053 0x179c30281fd05cd))) (q (q (w 0x26cc0ef40538cca 0x13c0298893174a 0x21dc1c9800900b6 0x3600680290082) (w 0x540068aa70011 0x1063378cda8053 0x81c39a81310a39 0x1743328587145a)) (q (w 0x338c43b88c50f86 0x1760988baa80a7 0xc8402e805f0275 0x28b41038603128e) (w 0x1762f386650356 0x9dc02e80530ff5 0x14e23688c50f86 0x1cd42168ac3052d)))) (q (q (q (w 0x3fc43b405f8b0e 0x199402f82a10f82 0x3b1c508405f80a6 0x29e409a88d10222) (w 0x17c3fd80530356 0x21dc03b889280bf 0x14c02f82a10f82 0x2402d8015009e)) (q (w 0x22a006c029001a 0xa400688c90cca 0x2600a804f0012 0xe2c2098305027d) (w 0x2b8c441400d8392 0x1fc07b8ce3111a 0x338c4394029801a 0x14e0048035009e))) (q (q (w 0x229a02dc9330011 0xa4029805b0082 0x13c0048015006a 0x1994671832c8053) (w 0x12aa029c029009e 0x3ac1b780fb06a2 0x14c014825280bf 0x10407b805280c3)) (q (w 0x13c014806110a2 0x13c3328b6f002a 0x20dc1ed88728053 0x5dc004804f19c6) (w 0x1d44394053809e 0x3b8c1078875106e 0x338c44689710082 0x2400a804f00a6))))) (q (q (q (q (w 0x14e00489330083 0x104420c81cd0379 0x2a2036c38300c3 0x6fc209407785f6) (w 0x1b419c8b19037a 0x24c1c2406d8706 0x2e1c49189e3120e 0x19941b088510366)) (q (w 0x6cc03a88b68127 0x1d61b08ae10932 0x3b8c03a8ae113dd 0x10402986650126) (w 0x1d600a804f0012 0x53c383818b0471 0xb944608687056e 0xf2c190869f0d52))) (q (q (w 0x81c03e8a471896 0x28b4274802b03fa 0x203c47a81ab00ba 0x1d44d286650fce) (w 0x1040148009002a 0x13c0bb804f00a6 0x241c586888053 0xe9c023840e8057)) (q (w 0x7243ec887505f6 0x6fc22640418cde 0x14141858415008f 0xbec1ec828d0d0a) (w 0x174406e4053874e 0xb9426b405d94b6 0x17424885fd0346 0x31d452c825501ba)))) (q (q (q (w 0x1d600c866f0642 0xa1c5cb8cbd0581 0x19bc63a80750436 0x21d417d80450032) (w 0x1edc02087f50fb2 0x13c004866f10f2 0x54066802b111a 0x20dc01a88728033)) (q (w 0x21cc17b8afa8057 0x1fd40d581350222 0xa400480150056 0x6606688370032) (w 0x2e14342843f10e5 0x13c00480190cca 0xae02d8019819a 0x6201ac2f70185))) (q (q (w 0x229a020c00900da 0xac00a8e89006a 0x10400480290032 0x2e94135832a806b) (w 0x211c41c82f71dba 0x47c428866f15c2 0x54027802b006a 0x6600c80290012)) (q (w 0x13c00c80290259 0xa61c180428033 0x1bac17f82a910d1 0x24015c07b0dd2) (w 0x64004801d0032 0x1ec199813e806b 0x10e05f851c8083 0x641f181c31071)))))) (q (q (q (q (q (w 0xf7c05340458012 0x13c022800900b7 0x2401a81c310e6 0x10c4d040458032) (w 0x193c2f38cdd156e 0x10e43985871da6 0x221443e84ff0025 0x2a5c53d8bab026a)) (q (w 0x10c55a87f50356 0xfc00a8587009e 0x114004828b0012 0x4e0048025006a) (w 0xefc375803f197d 0x72012c0190012 0x4c01280090032 0x21441998410803b))) (q (q (w 0x241f282fb074a 0x9400e888d0032 0x16c44640358026 0x4c012801d006a) (w 0x198a009c009009e 0x178200ec6050f76 0x10e400e81fd00be 0x157439a8b8b0876)) (q (w 0x194c1db8221078e 0xedc4da803b0aea 0x7601589951296 0x644ca803b197d) (w 0x54027801d0012 0x227200ec0190012 0x26d401d802585fe 0x46a015c995076e)))) (q (q (q (w 0x6243c687291716 0x157421a813511da 0x15d411083c714f2 0x740158cbf0356) (w 0x252c01d8995136a 0x2400c83b7002a 0xae17b8ccc803b 0x6f406080c505bd)) (q (w 0xedc42b841905f6 0x104a01ac2330666 0xec4534043837a 0x64009801d0012) (w 0x18419987f08027 0x5d200ec07b0896 0xbec20782fb00f6 0x74004403b80f6))) (q (q (w 0x5402789a50032 0x1fc441401d8026 0x163404440458b0a 0xb04273802280b7) (w 0x67c3f2402388da 0x21f45808a930862 0x201a011c05b0046 0x255c23b8ae31486)) (q (w 0x16e109808f0426 0x21c2022c045158d 0x1edc63a8efd0046 0x3c3410a866110f2) (w 0x2b3c43a82fb0b1a 0x7402d87f5008a 0x640048015009e 0x1b14030401d8026))))) (q (q (q (q (w 0x1042011c07b068e 0x8c20981bf0d8a 0x64004802380f6 0x16e12b8012808b) (w 0x2f340da82e50e0d 0x198463a80dd00ba 0x7345e58d6080bb 0xbdc0868199037e)) (q (w 0x16c41b807b10e6 0x17e0048019003a 0x1c1c26b80811815 0x6d42e882e500c3) (w 0xd2c06a838e80db 0x1a843c582eb05e2 0x1b403083130e26 0x165c22f805d042a))) (q (q (w 0x1b742488f2718ea 0xa1202ec6610da6 0xb043cc811305c2 0x2542cb85fd0f16) (w 0x44c09a4061842a 0x8540308c0b021e 0x124402e81a301ba 0x31d42cb845f0da6)) (q (w 0x734031405d8cc2 0x2e2424a8337010a 0xd54082824d01e2 0x1ec43e805d10ea) (w 0x17643987b710f2 0x14b436085591a9d 0x1c945e3862d0f4a 0x1f945a0868701a6)))) (q (q (q (w 0x1a1422d88790f6e 0x18e0d18a7480c3 0x1f9403085751df9 0x10dc172869f00c6) (w 0x123452984310c86 0x17423682c709d2 0x31d444188731e4e 0x17c13b845f0b2e)) (q (w 0x13c00c80090cc2 0x7409788790f6e 0x17600a801300b6 0x1634549847301b1) (w 0xffc027805f8356 0x743db80190012 0x4c00a805d00b6 0x198454980e280b7))) (q (q (w 0x16c028c05108fe 0x7402e858d0356 0x760278013002a 0x3dc563858513e5) (w 0x54009801d009e 0x16e009801501d2 0x4043d1802b0931 0x6cc1b0884701de)) (q (w 0x74027866115c2 0xae00a80090026 0x11fc1ff87d700bd 0x39943f9836e80bb) (w 0x13c015805d01e6 0x741db8013002a 0x2602d80090032 0x14200cc32f0565))))))) (q (q (q (q (q (q (w 0x24022858d0356 0x13c00a801300b6 0x29441358e008013 0x136c2ef4013869a) (w 0x1bac17f8db6802b 0xae0d98482803b 0x282022c5fb0011 0x21f4425885509d2)) (q (w 0x21b2027c009106e 0x24184875100e6 0x16e1ef887480a3 0x20dc31b83011292) (w 0x20e202ec0090be6 0x113c068405f806a 0x17cc31b823b0c2a 0x17c030c8390012))) (q (q (w 0x1ef444c405d80ba 0x16345498e890482 0x29d202fc0090356 0x10b4293847d018e) (w 0x25244e784b50aea 0xf7c44c85331122 0x21cc0d9805f00e6 0x2402e82770be6)) (q (w 0x17e5128a3e80bb 0x6ac2c68a931191 0x1d140ad4063985e 0x21543af886f0a1a) (w 0x9042f986371472 0x1df4449406d8012 0x25ea036c06d02ce 0x1b40308893062e)))) (q (q (q (w 0x17602e88730366 0x1862cd850d0321 0x1fda02ec05d114d 0x176439805d01fe) (w 0xf2036c4dd0fe1 0x35b2039c00903aa 0x8bc01540758a1a 0x172015c0090f7a)) (q (w 0x306c027407d807e 0x21dc3fa8c2f0056 0x73c0fe8c908057 0x1840c7884b106e) (w 0xe7c2f9802b00a2 0xae00488770fea 0xac26e8033106d 0x2443b87b70a32))) (q (q (w 0x1e943958b888057 0x1b1c436850f08a6 0x242f9835500ea 0x21d451b807e809f) (w 0xbc41b87b7009e 0x1f443b888d0056 0xbc41b84dd00ba 0x223403e88770056)) (q (w 0xae02e85190f6e 0xbe00480f3138d 0x22027c4490011 0x185c00440518476) (w 0x22630780088103 0x22047c44f0011 0x19d400440938cee 0x2662288008812b))))) (q (q (q (q (w 0x2204dc2310011 0x8ac00440a3848a 0x2a630a8008814f 0x22055ca390011) (w 0x2ed400440bf952a 0x30e62880088183 0x22062cc270011 0x31c400440c799e6)) (q (w 0x33639580088197 0x22067cd850011 0x270400440d396d2 0x35e4e3800881ab) (w 0x2206cccf70011 0x3a5400440dd9bb2 0x38e6d6800881c3 0x22074c60d0011))) (q (q (w 0x1ef400440f18f72 0x40e31a800881e7 0x22082cadb0011 0xb3400441078992) (w 0x4364f080088217 0x22087c5f30011 0x3414004411394de 0x46e4bf8008822b)) (q (w 0x22090c6370011 0xb6400441258b52 0x4b64f680088253 0x22098c98f0011) (w 0xcfc00441338fa6 0x4e61b68008826b 0x2209dc7510011 0xcc4004413d84b2)))) (q (q (q (w 0x50e15f8008827f 0x220a3c16d0011 0xf4004414984e2 0x52e42a8008807b) (w 0x220a7c4b50011 0xa640044153845e 0x56e229800882ab 0x220b0c84b0011)) (q (w 0x9fc00441638c26 0x5a63b7800882cf 0x220b5c2410011 0x1804004416d8ca2) (w 0x5c611b800882df 0x220bac2430011 0x2f400441779196 0x49e0938008817b))) (q (q (w 0x220bec61b0011 0x28400440338066 0x5fe1b880088143 0x220c2c1b90011) (w 0x34400441878586 0x19e033800881a3 0x22022c0450431 0x124004400b8016)) (q (w 0x62620d80088093 0x19a004c3010011 0x1d720c5c1491566 0x47c1b7411d823a) (w 0x6361a6803d005e 0x62e081817f0315 0x33c43780950101 0x634031805e831f)))))) (q (q (q (q (q (w 0x43c179405f8316 0x169c14d8d7280c7 0x17c031801b019e 0x43c031809b031e) (w 0x1e9c03587fa80bf 0x26c0c7851900be 0x3fc056810f00c6 0x2b60b5818e80bf)) (q (w 0x18c056823f101d 0x17c07f810f11b2 0xae02e802b00fa 0x19e202fc0bd0849) (w 0x2840544063811e 0x33c054407d8226 0x44c03180a8811f 0x52a031c121021e))) (q (q (w 0x2242050c1610142 0x2c044a4830b0076 0xb1c21680810ca6 0x43c27480a11072) (w 0x8444987f712ce 0x286079889906c2 0xb12032cc7300c9 0xec0ae835d05f6)) (q (w 0x5d44ab87b11122 0x19405081fd02a6 0x1eec01089671126 0x59201dc02b06c2) (w 0x15cc1a3806581ca 0x1842cd88f70396 0x484055808f0a1a 0x1a441c40a1821e)))) (q (q (q (w 0x224c3dd80230142 0x20e2011c3610042 0x8c03180a19e22 0x2532011c03b0056) (w 0x8444981fd07be 0x1b6401583610046 0xb1c43e4021912a 0x1bba011c8370fea)) (q (w 0xee0b682c90a52 0x13a4056cb790101 0x21f441b842d0636 0x10b405641538046) (w 0x2b627482c70636 0x1f6090810f00f9 0x5da010c021114d 0x43c439803b8076))) (q (q (w 0xc0b3889282bb 0xec41af415d82ba 0x143409e803903e2 0xe6079813b0182) (w 0x201409e835301b9 0x5240bf80511566 0x43c08180f30072 0x1e9406f813c8073)) (q (w 0x2ac03e80a71566 0x3ada06ec10f0242 0x37441b81530636 0x574087887d09d2) (w 0x1d1402f40dd8072 0x14407180cf0a1a 0x17e08781210156 0x30e4329808b1add))))) (q (q (q (q (w 0x22e1dd894b136a 0x22c41e80ad1191 0xe7c46440ad847e 0x2acc18d813d1722) (w 0x7f404d80a3005e 0x37402f808b015a 0xbe0ae810f0072 0x2acc1b183410279)) (q (w 0x2ac079813f03fa 0x1f202fc10f0242 0xda444c81fd09d2 0x5740178b1f00be) (w 0x394568402f8fee 0x5941c5405f8956 0xe440ca80e510ee 0x1840e58ad1073e))) (q (q (w 0x1f66da8d830182 0x17142518add1125 0x5b45e8810f00fa 0x654032408b9b6a) (w 0x2f8c03081cb15a2 0xc4498d5f0716 0x36d4049808b06c2 0xbc5e884eb1b06)) (q (w 0x30a010c10f0042 0x26441aa80811b2a 0xd6409e402f86b2 0x56c01d8ab30f4a) (w 0x3cca030c10f02da 0xec03080cd0882 0x7f40404061821e 0x22e09c806680cb)))) (q (q (q (w 0xbcc09e839f10ed 0x6a04dc86f0a1a 0x6e2868ab3019a 0x82017c02f0d8e) (w 0xcc01040a3807e 0xc0518005015b 0xcc00240a38056 0x43c0ad802e8183)) (q (w 0x1d4084402f8042 0xbc32980951b7e 0x203c0158021021e 0x3c443f8402f8146) (w 0x2b4036407380e6 0x1e9c01780730ff6 0x8428c80a3101e 0x11e441f402f8056))) (q (q (w 0x107c0c588dd007a 0xfc462406d883a 0x8403688790006 0x21f2017c02f0ffa) (w 0x1a1461e816f0276 0x49c41b843f0636 0x712036c0610066 0x20dc43b842d00ca)) (q (w 0x4ec045887d0046 0x40368033021e 0x26a011c021005e 0x43c03680230126) (w 0x8e010802f0002 0xbcc036c0931d81 0x43c03e8db5069a 0x8401780010046))))))))) (q (q (q (q (q (q (q (w 0xc01f80c08047 0x8401780010046 0x8643c802a8007 0x2202011c00301fe) (w 0x163403f402b821e 0x1772017c6530dca 0xf7c66f40738b36 0x23c4ad842480fb)) (q (w 0x2ac0b8814b102a 0x192047c10f0242 0xd0447b8363019e 0xbc0ad8ab30d8e) (w 0xbe001810f003e 0xbc032cad91071 0xbe03e808f013e 0x48400489491121))) (q (q (w 0x15e43e8408f821e 0x195c65e889103da 0x23c04f87bb1a5a 0x17403e802f1592) (w 0x1f607e84aa805f 0x23e286895b0286 0x3a455982a71139 0x1534047815b019e)) (q (w 0x1f2a04dc10f0006 0x26c329809519b2 0xc2a6810f011e 0x1a645680688137) (w 0x174017809b19bd 0x1fc001402f914e 0x4840048cdb0137 0xbc01180a1021e)))) (q (q (q (w 0x19e40444009914e 0x23dc1ae80cf094e 0x18c0538ab30d8e 0x18e08781210156) (w 0x229c28c8f1102e5 0xbc03183df000a 0x111c021406380ba 0xc0eb807f02f2)) (q (w 0x27e78880f88087 0xc0eb854d010e 0x17401783610086 0x46a004c00900c6) (w 0x1ac449404384ca 0xbc28c87bb112a 0x42004c8a70012 0x1b1c00d815b012a))) (q (q (w 0x6e087835500ea 0x258441d87bf00d1 0x6c04d8021016e 0x24019800301fe) (w 0xbe1ab80088043 0x27c4288a571181 0x840118033005e 0x860b380098012)) (q (w 0x21cc41c8ad90009 0x43c01d8169009a 0x1340018021005a 0x2b646a440238012) (w 0x134001802d0036 0x18401080c102d2 0x118a00dc0090046 0x41c04684f903a6))))) (q (q (q (q (w 0x6c0be8121001a 0x3600180fd0012 0x3402010ccbf1abd 0x1aa432986e717f6) (w 0x21f441b84e90636 0x34004801b0072 0x4940ee830e801b 0xc027855101e6)) (q (w 0x32011c01b0012 0x3fc004802119be 0x1cc0c3400d8006 0xc006854d03ae) (w 0x48c0b2400d8012 0x1fc0768ad10a72 0x862858545011e 0xd745d08aa70f59))) (q (q (w 0x33c621402d86b6 0x3400d802d1d9e 0x842a280fd1476 0x3fc0018009021e) (w 0x5f401140218006 0x17c09e40238006 0x119c08282611566 0x48405580210046)) (q (w 0x2f8a017c009021e 0x33c0868093005a 0x984559813d005e 0x43c09080ab020a) (w 0x84233801b0006 0x8600680090046 0x1a9c32c82f102f5 0x69444c84e91602)))) (q (q (q (w 0x34b4746840b0806 0x840068893063e 0xa006c0230036 0x2ba006c00d01fe) (w 0x1cc04789d30166 0x43c006854d030e 0x1f2006c0090006 0x1434799813d06b2)) (q (w 0x369c41b40218006 0x1cba016c87710fa 0xbc45b587630cb2 0xb42748b8314fe) (w 0x21dc3db887d106e 0x102c0d8809a805b 0xcc01680c1063e 0x3400d803f0046))) (q (q (w 0xd34036808a8037 0x61a011c0090042 0x3401080230036 0xb72001c0090006) (w 0x3c00c4009806e 0xdc22a82dd05b6 0xc08780810952 0xccc0048162801b)) (q (w 0x44a004c00302e2 0x11c311400f80a2 0xaec021401996be 0x161432786fc8037) (w 0x8e13b80448043 0x229c43980210031 0xc00d889f0f76 0x21cc1ca88388033)))))) (q (q (q (q (q (w 0x227c3dd8895114e 0x7200cc0030032 0x227c1bb838b07be 0x6600c88730006) (w 0x32c1a980c70849 0x3054782401d817e 0x741c1889f114e 0x14400780a90ca6)) (q (w 0xc087812100ee 0x293c073401d8032 0xb634282fb0043 0xbe2c28b0913d1) (w 0x62436384ff0a3d 0x2a4329842d005e 0x40c087816b026a 0x109404c8010805f))) (q (q (w 0x43c329814f001a 0xb4448400d82d6 0xbc33487d9170a 0x43c081814917ba) (w 0xb6001889f114e 0xbd2017c2f90031 0x227c01683a3182a 0x352016c8a70006)) (q (w 0x1fdc4488a4701d6 0xb444c8a7715ae 0x740178839114e 0x29e422c401d8032) (w 0x156c0af853b0356 0x52407d812b0bc2 0x2f40e584ab068e 0x941e387450ada)))) (q (q (q (w 0xc44ca89b50aea 0x43c00c801d0776 0x9c44940198006 0x228a00ec0190006) (w 0x19444940258006 0x6407b88a2805b 0x2262017c01d0006 0x22840d8800b1526)) (q (w 0x10b459288a31126 0xa842c3805101c6 0x64017802d0006 0xbf4078400b803a) (w 0x43c17d839901ce 0x144409e40198006 0x27411a81bc803b 0x337c24b402d8666))) (q (q (w 0x8c1ef802d0cd2 0x2c00d81a108da 0x119402480548047 0x4b44e1402d821e) (w 0x154c00f819306ba 0x225437e401f80e2 0xbe00182a10f76 0x43c012801f008a)) (q (w 0x21cc236812104ee 0x2c011887319be 0xdc1688162803f 0xb2c42c8159002e) (w 0xed406440238006 0x214169819b1c6e 0x241a381bd012a 0xccc0b8807b0826))))) (q (q (q (q (w 0xf7c00d81a10006 0x1f6402d40098016 0x2466f8025911a 0x1bf2004c3df003e) (w 0x26c43ec88ad0f7e 0x10401288a70cd2 0x2600183df0012 0x8a012c48910ed)) (q (w 0x24451402383a2 0x8c15040098006 0x34a011c00304ba 0x484001810f01ea) (w 0xbc453403382e2 0x7c00488730066 0x1eec44a804a8013 0x229c00182a11072))) (q (q (w 0x227a004c00910e6 0x24453800316be 0x34401a400990e6 0x43c02880a90996) (w 0x24451800f0242 0xb3c085401f8006 0x98421281490252 0x132c00f813101d6)) (q (w 0x484028800f0152 0x7e0048003021e 0xac2128745084d 0x43c0b580a90292) (w 0xae09a80950206 0xb541da805708c5 0x43c015835102aa 0xae08183830452)))) (q (q (q (w 0x252463f80191121 0xe0c0a4802b0cd2 0x3bc08087788033 0x1b743698c208057) (w 0x60c2ba83b50772 0x8a4001800d0056 0x361c180ef07be 0xb5407484c31089)) (q (w 0x8a42ef80a5002e 0xee413e80e8802f 0x60c00b402b876a 0xf7c00683510056) (w 0xc1c18229021e 0x1f640298890801b 0xc2006c019001a 0x228c00680030c3a))) (q (q (w 0xc0058009003e 0x2c2c216814e801b 0x2407b800c802f 0x10a4128828e8033) (w 0xd3c36380fb01d6 0xae2c88416803f 0x43c01583ab003d 0x3400c80030542)) (q (w 0x642c88b070012 0x2645380030542 0x3604b838b0dd5 0xb200cc0a70189) (w 0x1bc14a401f845a 0x4f2015c12d011a 0x36425585151846 0xac00c8be30b3a))))))) (q (q (q (q (q (q (w 0x72c1a381bd1632 0x6c083899907be 0x59c001810f0242 0x24c4cb400d801a) (w 0x341ef825a8033 0x36005800902ce 0xae0b481451125 0x2c7c41b837d10ed)) (q (w 0x20dc03c8876805b 0x1b9c2ce81e8805f 0x34015802d02da 0x2272006c00b0012) (w 0x1b2015c2050032 0xb61a78d390b3a 0x144087835103f5 0xce3a281468063))) (q (q (w 0x72c4a8873f0029 0x10940a480110b3a 0xb415880310066 0x3c07180930036) (w 0xac087816900a2 0x3e0058009001a 0x16742ee8457000d 0x72c6ba811e800f)) (q (w 0x2274008c59d0dd6 0xac00780191126 0x260058009001a 0x2e32986690269) (w 0x9b2006c03f0011 0x28fa007c10f0576 0x340018015804e 0xb60968b728057)))) (q (q (q (w 0xb41c083030495 0x108437e811102e2 0x116c10b8df11606 0x43c1338115003e) (w 0x40c0078af90542 0x8f43f8400f8006 0xa840028024803f 0x1ff4025402d8006)) (q (w 0x7c016814d1d1a 0x9a4004802b001e 0xc00682a1004a 0x946318268801f) (w 0xae001800d0542 0x2eec37e80231691 0x8e00182a10416 0xda43c581e506c9))) (q (q (w 0x195c6fa84cd1e46 0x68401187a71912 0x9413484210036 0x60a00dc0030542) (w 0x74453081990162 0x12a011c20b14ea 0x6c00f80230f4e 0x3c112802b0842)) (q (w 0xa8401282690012 0x945af8003001a 0xc00682a104d2 0x6140388132801f) (w 0x5443b584608037 0x1334644818109a6 0x221420584030cae 0x11b424589350172))))) (q (q (q (q (w 0xc1c68d3310f2 0x1640dd40238036 0x1a4425287370e9a 0x195c2668c890302) (w 0x21f4012c40314fe 0x20dc43c812f0046 0x6c001838d1a66 0xc150888d10ee)) (q (w 0x134c7918c648047 0x2fe4025402b907e 0x195c2668c890056 0x1c7a015c01b1d1a) (w 0x1d240dd8091016a 0x60468686ff0e76 0x8441008b831bea 0x214419284bd0816))) (q (q (w 0x1401587e711ea 0xa840978023002a 0x3c00d8003001a 0x2a5c44240158012) (w 0x11d41404023926a 0x121c17882ed0d4e 0x1b840d6819d0da6 0x21f42058b831616)) (q (w 0x16441c68d330046 0x1edc4468877106e 0x8e00d80030542 0x12cc14084750a3d) (w 0x1e0417882ed0d4e 0x6745c18a09090e 0xd9420586bd035a 0x23d4428832512c2)))) (q (q (q (w 0x140ab8b5f0fce 0xa8400d80150046 0x24001800f001a 0xf40788bb0801f) (w 0x4da00ac34d04ce 0xa841a681170176 0x2b82011c0090006 0xa840878585002e)) (q (w 0x3c014800304d2 0x1a1401040178012 0x22ac48b850506ea 0x43c01187d90d9a) (w 0x2400a801f069a 0x20a010c1030006 0x1b7c36987f9041a 0x2c010814d0ffa))) (q (q (w 0x3c01482690542 0x22aa005c0030012 0x14143ec868507ea 0xc00f80230d9a) (w 0x92010c009002a 0x840a683250ffa 0x7c00b800b044a 0x5401482a104d2)) (q (w 0x3dc00780090006 0x1874150400b801e 0x7e00580178006 0xdec0a480db0f91) (w 0xd3417b837904d6 0x8453089068043 0x214417b837b0222 0x5400f8269101e)))))) (q (q (q (q (w 0x24007834d0006 0xdec135811c803f 0x3ec1a682f71dba 0x3ac06b836e8043) (w 0x35d41ee4023823e 0x8c00b88d91d0e 0x2c00f801b0042 0x2e004800f069a)) (q (w 0x141b481fd01c5 0x4f427f851f085a 0x21dc4b088ab06aa 0x2408c800d0542) (w 0x20ea002c0030016 0x1214373400f96ae 0xc43b80270032 0x1f54373401782da))) (q (q (w 0xa84005816d002e 0x3a00bc003001a 0x5c017896106ae 0x24002801b001a) (w 0x3600d8014800b 0x49c000820b07d1 0xc004800b000a 0xcc070400f81ee)) (q (w 0xa8200ac0890152 0x5421680030a3e 0x19c27f810f0206 0x5e00480050016) (w 0xc1508ec700cd 0x3e0048005001e 0x742ab833b0bb5 0x641a686e700da)))) (q (q (q (w 0x140018009002e 0x82c1bf800f0016 0x3c00181270002 0x600480050016) (w 0x145c6518141000d 0x19c00180eb1c02 0xa92003c1270026 0x4e03380e107e6)) (q (w 0x204003801100d9 0x6422a80150026 0x5c007800101f6 0x141a68067001a) (w 0x24001810f0016 0x48e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h52 h56 h58 h60 h63 h64 h74 h92 h111 h117 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,Z866,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2560⟩,⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z1848,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u74 Z483 74),Z4106,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u71 Z1171 71),(R u57 Z2067 57),Z3321⟩,⟨(R u7 Z713 7),(R Z1393 u123 123),Z2339,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,Z887,(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R u71 Z321 71),(R Z4042 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u37 Z1883 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,(R u56 Z1198 56),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3386⟩,⟨Z764,(R Z1499 u125 125),Z2361,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z908,Z1737,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z362 71),Z4063,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1102 u30 30) u150 150),(R Z1931 u166 166),(R u121 Z2942 121)⟩,⟨(R u74 Z576 74),Z1235,Z2250,Z3489⟩,⟨Z788,Z1542,Z2389,Z3908⟩⟩,⟨⟨⟨Z179,Z4005,Z179,Z179⟩,Z947,Z1788,(R u56 Z2764 56)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4081,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u7 Z1135 7),Z2011,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z641,Z1288,(R u37 Z2281 37),Z3632⟩,⟨(R u1 Z814 1),Z1583,(R (R Z2486 u111 111) u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z873,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,Z1002,Z1866,(R u56 Z2810 56)⟩,⟨⟨(R u74 Z487 74),(R Z4113 u63 63),(R u74 Z487 74),(R u74 Z487 74)⟩,Z1177,(R u57 Z2080 57),Z3327⟩,⟨(R u7 Z723 7),(R (R Z1470 u30 30) u157 157),Z2343,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,(R u101 (R u65 Z1703 65) 101),Z2627⟩,⟨⟨(R u71 Z331 71),(R (R Z4049 u27 27) u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1051,(R u101 Z1891 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,(R u56 Z1202 56),(R u74 Z2161 74),Z3425⟩,⟨Z770,Z1530,Z2367,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3991,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z912,Z1752,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z367 71),Z4067,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u74 Z583 74),(R u57 Z1253 57),Z2256,Z3500⟩,⟨Z796,Z1546,Z2435,Z3913⟩⟩,⟨⟨⟨Z183,Z4009,Z183,Z183⟩,Z954,Z1814,(R u56 Z2768 56)⟩,⟨⟨(R u74 Z467 74),Z4087,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u7 Z1143 7),(R u56 Z2028 56),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z651 u69 69),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),Z3644⟩,⟨(R u1 Z823 1),Z1588,(R u57 Z2493 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3959 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R (R Z1654 u92 92) u128 128),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z305 7),(R Z4034 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1017 u92 92),Z1870,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,Z1187,(R u121 Z2102 121),Z3353⟩,⟨(R u71 Z739 71),Z1474,Z2348,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1724,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z337 7),Z4053,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1907 37),(R u57 Z2922 57)⟩,⟨⟨Z551,Z4147,Z551,Z551⟩,Z1213,(R (R Z2193 u44 44) u171 171),Z3445⟩,⟨Z774,Z1534,Z2371,Z3900⟩⟩,⟨⟨⟨Z155,Z3997,Z155,Z155⟩,Z918,Z1757,(R Z2722 u181 181)⟩,⟨⟨Z386,Z4071,Z386,Z386⟩,Z1118,Z1957,(R u57 Z3111 57)⟩,⟨Z609,(R u121 Z1270 121),Z2264,Z3521⟩,⟨Z800,Z1553,Z2450,Z3917⟩⟩,⟨⟨⟨Z187,(R Z4016 u63 63),Z187,Z187⟩,Z966,Z1822,Z2772⟩,⟨⟨(R u74 Z473 74),Z4091,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u7 Z1149 7),Z2033,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1378,(R u101 Z2320 101),Z3661⟩,⟨(R u65 Z845 65),Z1592,Z2511,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3963 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,Z882,(R (R Z1658 u92 92) u128 128),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z316 7),(R Z4038 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1021 u92 92),(R u37 Z1876 37),(R u56 Z2863 56)⟩,⟨⟨(R Z514 u27 27),(R Z4130 u63 63),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1194,Z2117,Z3380⟩,⟨Z758,(R Z1495 u125 125),Z2354,Z3820⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3982 u27 27),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z904,Z1729,Z2683⟩,⟨⟨(R u7 Z341 7),Z4057,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4157 u63 63),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1225,(R (R Z2219 u111 111) u123 123),Z3470⟩,⟨Z778,Z1538,Z2375,Z3904⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,(R Z941 u27 27),Z1763,(R u56 Z2757 56)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4077,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1126,(R u37 (R u7 Z1974 7) 37),Z3158⟩,⟨Z628,(R u121 Z1277 121),(R Z2274 u124 124),Z3608⟩,⟨Z804,(R (R Z1579 u27 27) u63 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3922⟩⟩,⟨⟨⟨Z261,Z4020,Z261,Z261⟩,Z982,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2797⟩,⟨⟨(R u74 Z479 74),(R Z4101 u63 63),(R u74 Z479 74),(R u74 Z479 74)⟩,(R u71 Z1163 71),(R Z2058 u120 120),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z702,(R (R Z1389 u92 92) u123 123),Z2332,Z3668⟩,⟨(R u65 Z856 65),Z1598,(R Z2537 u117 117),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3949,(R u1 Z7 1),(R u1 Z7 1)⟩,Z868,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z285,Z4025,Z285,Z285⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z1856,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u74 Z484 74),Z4107,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u71 Z1172 71),(R u57 Z2070 57),Z3322⟩,⟨(R u7 Z716 7),Z1447,Z2340,Z3742⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,Z888,(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u52 52) u179 179)⟩,⟨⟨(R u71 Z327 71),(R Z4043 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1034,(R u37 Z1885 37),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨Z526,Z4138,Z526,Z526⟩,Z1199,(R u74 Z2150 74),Z3388⟩,⟨Z765,Z1527,Z2362,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3988,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z909,Z1749,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z4064 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1103,(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨Z577,(R u57 Z1242 57),Z2251,Z3491⟩,⟨Z790,Z1543,Z2395,Z3909⟩⟩,⟨⟨⟨Z180,Z4006,Z180,Z180⟩,Z948,Z1791,(R u56 Z2765 56)⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),Z2022,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z644,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),Z3633⟩,⟨(R u1 Z817 1),Z1584,(R Z2487 u128 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z875,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2573⟩,⟨⟨Z293,Z4029,Z293,Z293⟩,Z1003,Z1867,(R u56 Z2813 56)⟩,⟨⟨(R u74 Z488 74),Z4114,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1182,(R u121 Z2093 121),Z3328⟩,⟨(R u7 Z725 7),(R (R Z1471 u30 30) u157 157),Z2344,Z3752⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3972,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z894,(R u101 (R u65 Z1704 65) 101),Z2633⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4050,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1054,(R u101 Z1898 101),(R u57 Z2919 57)⟩,⟨⟨Z540,Z4142,Z540,Z540⟩,Z1203,(R Z2164 u122 122),Z3427⟩,⟨Z771,Z1531,Z2368,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z913,Z1753,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z368 71),Z4068,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1108,(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z597 u92 92),(R u57 Z1254 57),Z2258,Z3501⟩,⟨Z797,Z1549,Z2437,Z3914⟩⟩,⟨⟨⟨Z184,Z4010,Z184,Z184⟩,Z958,Z1817,(R u56 Z2769 56)⟩,⟨⟨(R u74 Z469 74),Z4088,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u7 Z1145 7),Z2029,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z652,(R u74 Z1322 74),(R Z2299 u173 173),Z3645⟩,⟨(R Z833 u145 145),Z1589,(R u57 Z2497 57),(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R (R Z1655 u92 92) u128 128),Z2590⟩,⟨⟨(R u7 Z306 7),(R Z4035 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1018 u92 92),(R u37 Z1873 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z494,Z4120,Z494,Z494⟩,(R u56 Z1189 56),(R u121 Z2106 121),Z3372⟩,⟨(R u71 Z742 71),Z1475,Z2349,Z3757⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3979 u63 63),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z901,Z1726,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z338 7),Z4054,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1075 u69 69) u117 117),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4151,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,Z1219,(R (R Z2194 u44 44) u171 171),Z3446⟩,⟨Z775,Z1535,Z2372,Z3901⟩⟩,⟨⟨⟨Z156,(R Z3998 u63 63),Z156,Z156⟩,Z921,Z1758,Z2753⟩,⟨⟨Z387,Z4072,Z387,Z387⟩,Z1123,(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57)⟩,⟨Z618,(R u121 Z1271 121),Z2267,Z3524⟩,⟨Z801,Z1555,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3919⟩⟩,⟨⟨⟨Z188,(R Z4017 u27 27),Z188,Z188⟩,Z968,Z1825,Z2773⟩,⟨⟨(R u74 Z476 74),Z4092,(R u74 Z476 74),(R u74 Z476 74)⟩,(R Z1151 u151 151),Z2048,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1381,(R (R Z2325 u111 111) u125 125),Z3663⟩,⟨(R u65 Z847 65),Z1594,(R u121 Z2516 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3964,(R u65 Z33 65),(R u65 Z33 65)⟩,Z883,Z1659,Z2594⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4039 u27 27),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u92 92),(R u37 Z1879 37),(R u56 Z2869 56)⟩,⟨⟨(R Z519 u27 27),(R Z4131 u63 63),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u56 Z1195 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3382⟩,⟨Z759,(R Z1496 u125 125),Z2356,Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3983,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z905,Z1732,Z2689⟩,⟨⟨(R u7 Z342 7),Z4058,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1097 u30 30) u150 150),(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4160,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,(R Z1231 u120 120),(R Z2220 u123 123),Z3471⟩,⟨Z780,Z1539,Z2377,(R Z3905 u27 27)⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,(R Z943 u27 27),Z1765,Z2758⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4078 u63 63),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1127,(R u101 (R u71 Z1988 71) 101),Z3166⟩,⟨Z629,(R u121 Z1279 121),(R Z2275 u124 124),Z3610⟩,⟨Z805,Z1580,(R (R Z2482 u111 111) u128 128),Z3923⟩⟩,⟨⟨⟨Z264,Z4021,Z264,Z264⟩,(R (R Z991 u28 28) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2798⟩,⟨⟨(R u74 Z480 74),(R Z4102 u63 63),(R u74 Z480 74),(R u74 Z480 74)⟩,(R u71 Z1165 71),(R Z2060 u120 120),Z3317⟩,⟨Z705,(R (R Z1390 u92 92) u123 123),Z2333,Z3670⟩,⟨Z859,Z1600,Z2541,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,Z869,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,Z997,Z1861,Z2806⟩,⟨⟨(R u74 Z485 74),Z4108,(R u74 Z485 74),(R u74 Z485 74)⟩,(R u71 Z1174 71),(R u57 Z2074 57),Z3324⟩,⟨(R u7 Z719 7),(R (R Z1468 u30 30) u157 157),Z2341,Z3745⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3969,(R u1 Z39 1),(R u1 Z39 1)⟩,Z889,(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u71 Z328 71),(R Z4044 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1041,(R u37 (R Z1888 u5 5) 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z529,(R Z4139 u63 63),Z529,Z529⟩,(R u56 Z1200 56),(R u74 Z2152 74),Z3390⟩,⟨Z768,Z1528,Z2365,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3989,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z910,Z1750,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z365 71),Z4065,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1104,(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨Z579,(R u57 Z1244 57),Z2253,Z3495⟩,⟨Z791,Z1544,(R Z2406 u63 63),Z3910⟩⟩,⟨⟨⟨Z181,Z4007,Z181,Z181⟩,Z950,Z1799,(R u56 Z2766 56)⟩,⟨⟨(R u65 Z430 65),Z4085,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1139 7),(R u56 Z2023 56),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z646 u69 69),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),Z3635⟩,⟨(R u1 Z819 1),Z1585,Z2488,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,Z1634,Z2579⟩,⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1008,Z1868,(R Z2832 u63 63)⟩,⟨⟨(R u74 Z490 74),Z4115,(R u74 Z490 74),(R u74 Z490 74)⟩,Z1184,(R u121 Z2096 121),Z3351⟩,⟨(R u71 Z733 71),(R (R Z1472 u30 30) u157 157),Z2345,Z3753⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3973,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z895,Z1712,(R Z2641 u123 123)⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,Z1060,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z2920 57)⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1209,Z2170,Z3430⟩,⟨Z772,Z1532,Z2369,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z916,Z1754,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z369 71),Z4069,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1112,(R u101 Z1938 101),(R u57 Z3013 57)⟩,⟨Z599,(R u121 Z1265 121),Z2260,Z3505⟩,⟨Z798,Z1550,Z2439,Z3915⟩⟩,⟨⟨⟨Z185,Z4011,Z185,Z185⟩,Z961,Z1818,Z2770⟩,⟨⟨(R u74 Z470 74),Z4089,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u7 Z1146 7),(R u56 Z2030 56),(R (R Z3208 u125 125) u128 128)⟩,⟨Z661,(R u74 Z1331 74),(R u101 Z2307 101),Z3647⟩,⟨(R u65 Z840 65),Z1590,(R u57 Z2499 57),(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,(R Z1656 u128 128),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z314 7),(R Z4036 u27 27),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1019,(R u37 Z1874 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u56 Z1191 56),(R u121 Z2109 121),Z3373⟩,⟨(R u71 Z745 71),Z1487,Z2351,Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1727,Z2676⟩,⟨⟨(R u7 Z339 7),Z4055,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R Z4152 u63 63),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1220,(R (R Z2195 u44 44) u171 171),Z3449⟩,⟨Z776,Z1536,Z2373,Z3902⟩⟩,⟨⟨⟨Z157,Z3999,Z157,Z157⟩,Z924,Z1760,(R u56 Z2754 56)⟩,⟨⟨(R u1 Z398 1),Z4073,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1124,(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57)⟩,⟨(R Z621 u5 5),(R u121 Z1274 121),(R Z2270 u124 124),Z3525⟩,⟨Z802,Z1556,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3920⟩⟩,⟨⟨⟨Z189,Z4018,Z189,Z189⟩,Z969,Z1831,Z2778⟩,⟨⟨(R u74 Z477 74),Z4099,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u71 Z1158 71),Z2050,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u74 Z679 74),Z1384,Z2329,Z3665⟩,⟨(R u65 Z849 65),Z1595,(R u121 Z2523 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3965,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,(R u37 (R u1 Z1666 1) 37),Z2607⟩,⟨⟨(R u71 Z319 71),(R Z4040 u27 27),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,(R u37 Z1880 37),(R u56 Z2875 56)⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,Z1196,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3384⟩,⟨Z761,(R Z1497 u125 125),Z2358,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,Z1734,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z343 7),Z4059,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1098 u30 30) u150 150),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨(R u74 Z573 74),(R Z4161 u63 63),(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1232 u120 120),(R (R Z2221 u111 111) u123 123),Z3472⟩,⟨Z782,Z1540,Z2383,(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z163,Z4003,Z163,Z163⟩,Z944,Z1773,Z2760⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4079,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z631,(R u121 Z1280 121),Z2276,Z3611⟩,⟨Z808,Z1581,(R (R Z2484 u111 111) u128 128),Z3924⟩⟩,⟨⟨⟨Z267,Z4022,Z267,Z267⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2799⟩,⟨⟨(R u74 Z481 74),Z4103,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u71 Z1167 71),(R Z2061 u120 120),Z3318⟩,⟨(R u7 Z707 7),(R (R Z1391 u92 92) u123 123),Z2335,Z3689⟩,⟨Z864,Z1603,Z2547,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3951,(R u1 Z17 1),(R u1 Z17 1)⟩,Z871,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z289,Z4027,Z289,Z289⟩,Z999,Z1865,(R u56 Z2807 56)⟩,⟨⟨(R u74 Z486 74),Z4112,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u71 Z1175 71),(R u57 Z2076 57),Z3325⟩,⟨(R u7 Z722 7),(R (R Z1469 u30 30) u157 157),Z2342,Z3746⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3970,(R u1 Z41 1),(R u1 Z41 1)⟩,Z891,(R u101 (R u65 Z1698 65) 101),Z2621⟩,⟨⟨(R u71 Z330 71),(R Z4048 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),(R u101 Z1890 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,(R u56 Z1201 56),(R u74 Z2158 74),Z3424⟩,⟨Z769,Z1529,Z2366,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z911,Z1751,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z366 71),Z4066,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1105,(R u101 Z1935 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z581,(R u57 Z1245 57),Z2254,Z3496⟩,⟨Z794,Z1545,(R Z2408 u63 63),Z3911⟩⟩,⟨⟨⟨Z182,Z4008,Z182,Z182⟩,Z952,Z1813,(R u56 Z2767 56)⟩,⟨⟨(R u65 Z431 65),Z4086,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1141 7),(R u56 Z2025 56),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R Z647 u69 69),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3641⟩,⟨(R u1 Z821 1),Z1586,(R u57 Z2490 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,(R Z1653 u92 92),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z304 7),(R Z4033 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1012,Z1869,Z2850⟩,⟨⟨(R u74 Z491 74),Z4116,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u56 Z1186 56),(R u121 Z2100 121),Z3352⟩,⟨(R u71 Z736 71),(R Z1473 u157 157),Z2346,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1723,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z335 7),Z4052,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1072 u69 69) u117 117),(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨⟨Z546,(R Z4146 u63 63),Z546,Z546⟩,Z1210,(R (R Z2191 u44 44) u171 171),Z3443⟩,⟨Z773,Z1533,Z2370,Z3899⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z917,Z1755,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1117,(R u101 Z1939 101),(R u57 Z3110 57)⟩,⟨Z605,(R u121 Z1268 121),Z2262,Z3506⟩,⟨Z799,Z1551,Z2444,Z3916⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,Z964,Z1819,Z2771⟩,⟨⟨(R u74 Z472 74),Z4090,(R u74 Z472 74),(R u74 Z472 74)⟩,(R u7 Z1148 7),(R u56 Z2031 56),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R (R Z1336 u92 92) u122 122),(R u101 Z2311 101),Z3651⟩,⟨(R u65 Z843 65),Z1591,(R u57 Z2503 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,Z881,(R (R Z1657 u92 92) u128 128),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z315 7),(R Z4037 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1020 u92 92),(R u37 Z1875 37),(R u56 Z2862 56)⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,Z1193,Z2112,Z3375⟩,⟨(R u71 Z748 71),Z1494,Z2353,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1728,Z2677⟩,⟨⟨(R u7 Z340 7),Z4056,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1077,(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4156,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1222,(R (R Z2217 u111 111) u123 123),Z3469⟩,⟨Z777,Z1537,Z2374,Z3903⟩⟩,⟨⟨⟨Z158,(R Z4000 u27 27),Z158,Z158⟩,(R Z938 u27 27),Z1761,(R u56 Z2755 56)⟩,⟨⟨(R u1 Z401 1),Z4074,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u57 Z3124 57)⟩,⟨(R Z625 u5 5),(R u121 Z1276 121),(R Z2273 u124 124),Z3545⟩,⟨Z803,(R (R Z1578 u27 27) u63 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3921⟩⟩,⟨⟨⟨Z190,Z4019,Z190,Z190⟩,Z970,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2796⟩,⟨⟨(R u74 Z478 74),Z4100,(R u74 Z478 74),(R u74 Z478 74)⟩,(R u71 Z1161 71),Z2055,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨Z680,(R Z1388 u92 92),Z2330,Z3666⟩,⟨(R u65 Z853 65),Z1597,(R u121 Z2529 121),(R Z3943 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,Z885,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R u71 Z320 71),(R Z4041 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,(R u37 Z1882 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z523,Z4133,Z523,Z523⟩,(R u56 Z1197 56),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3385⟩,⟨Z762,(R Z1498 u125 125),Z2359,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z907,Z1735,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1100 u30 30) u150 150),(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u74 Z574 74),(R Z4167 u63 63),(R u74 Z574 74),(R u74 Z574 74)⟩,(R Z1233 u120 120),(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨Z787,Z1541,Z2386,Z3907⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,Z945,Z1787,Z2762⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4080,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1129,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z635,Z1282,(R u37 Z2278 37),Z3613⟩,⟨Z811,Z1582,(R (R Z2485 u111 111) u128 128),Z3925⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4023,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1845,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u74 Z482 74),Z4105,(R u74 Z482 74),(R u74 Z482 74)⟩,(R u71 Z1169 71),Z2064,Z3319⟩,⟨(R u7 Z710 7),(R (R Z1392 u92 92) u123 123),Z2336,Z3690⟩,⟨Z865,Z1606,Z2551,Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
