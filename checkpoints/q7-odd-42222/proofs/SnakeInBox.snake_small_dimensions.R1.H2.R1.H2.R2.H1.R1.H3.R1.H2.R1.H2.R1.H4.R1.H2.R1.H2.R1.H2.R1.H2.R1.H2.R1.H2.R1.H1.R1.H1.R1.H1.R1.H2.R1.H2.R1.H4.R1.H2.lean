import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 286725) (lf 95669055742114) (lf 15369789603) (lf 13087703092)) (node (lf 5436088337) (lf 12282388627) (lf 13798705064517816729654) (lf 17047486560)) (node (lf 1269787) (lf 140200551866527) (lf 3391797) (lf 1269787)) (node (lf 8338730055520019054755) (lf 6510223437) (lf 1105999) (lf 8338730055520019054755))) (node (node (lf 1409359877) (lf 3288719399) (lf 991335) (lf 138550679928886)) (node (lf 14161191059) (lf 11437512784544503578662) (lf 2089150) (lf 14161191059)) (node (lf 10478164982626875768844) (lf 106115221553312) (lf 3440961) (lf 10478164982626875768844)) (node (lf 99517413499043) (lf 14430126230) (lf 100065759117336) (lf 99517413499043))) (node (node (lf 1368199) (lf 35737416622125) (lf 68726792233005) (lf 126456722931776)) (node (lf 99516071190675) (lf 106115288703129) (lf 3547567) (lf 99516071190675)) (node (lf 35736342749213) (lf 14027382921) (lf 3309935) (lf 35736342749213)) (node (lf 30239724216359) (lf 120960977617050) (lf 13892812828) (lf 30239724216359))) (node (node (lf 95118293082253) (lf 864788446912544936) (lf 974899) (lf 15301640271)) (node (lf 118207768879251) (lf 35738356211759) (lf 3244321) (lf 118207768879251)) (node (lf 106113677893785) (lf 119860593524930) (lf 3416479) (lf 106113677893785)) (node (lf 10920688686960707141640) (lf 123709890863261) (lf 117659019165736) (lf 10920688686960707141640)))) (node (node (node (lf 1106053) (lf 11068262641749675245580) (lf 13134568224772871192612) (lf 126455917625396)) (node (lf 11879456905) (lf 1482805) (lf 2072701) (lf 17047519332)) (node (lf 10404369013426501148690) (lf 1581121) (lf 3522869) (lf 10404369013426501148690)) (node (lf 29140078338083) (lf 123709085556881) (lf 15033491552) (lf 29140078338083))) (node (node (lf 10000343173) (lf 4228243495) (lf 827433) (lf 13893058618)) (node (lf 1220629) (lf 855785096552530086) (lf 3162371) (lf 1220629)) (node (lf 990879889489035404) (lf 1614019) (lf 3244363) (lf 990879889489035404)) (node (lf 95119098552453) (lf 991319) (lf 13087473688) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 3288703017) (lf 139104127393965) (lf 1597519)) (node (lf 99516071190661) (lf 1531963) (lf 3195149) (lf 99516071190661)) (node (lf 35736342732817) (lf 13960265864) (lf 3457393) (lf 35736342732817)) (node (lf 127004935774371) (lf 68725718605853) (lf 126454307012636) (lf 127004935774371))) (node (node (lf 647185) (lf 3691421747) (lf 679987) (lf 2080847)) (node (lf 118209782145171) (lf 106115691405487) (lf 3195173) (lf 118209782145171)) (node (lf 106113677861009) (lf 7315496973) (lf 3383707) (lf 106113677861009)) (node (lf 828755251310133384) (lf 1135030266232520860) (lf 11275272232) (lf 828755251310133384)))) (node (node (node (lf 1204359) (lf 97318390292621) (lf 125909249589412) (lf 105565330604086)) (node (lf 14027202705) (lf 169328347742228) (lf 1711436586065690716) (lf 2080888)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 3522871) (lf 120409073885339)) (node (lf 55528894308389) (lf 14698602707) (lf 983047) (lf 55528894308389))) (node (node (lf 11074183301) (lf 12819243183) (lf 1941613) (lf 126456320278586)) (node (lf 1946361877) (lf 855784546461073558) (lf 3260675) (lf 1946361877)) (node (lf 2080595991) (lf 1613893) (lf 3244369) (lf 2080595991)) (node (lf 125905424130181) (lf 794649) (lf 125354526933016) (lf 125905424130181))) (node (node (lf 92919001391241) (lf 4362477585) (lf 13503516619794991923246) (lf 15301640259)) (node (lf 810733704834072708) (lf 104466155454634) (lf 3244303) (lf 810733704834072708)) (node (lf 53330676293649) (lf 745551) (lf 3211639) (lf 53330676293649)) (node (lf 127005875298467) (lf 68725987057693) (lf 98967321215016) (lf 127005875298467))) (node (node (lf 1302673) (lf 3959873587) (lf 1728691) (lf 126458199326806)) (node (lf 88520954929289) (lf 106115691372703) (lf 3424553) (lf 88520954929289)) (node (lf 1335331) (lf 15906480325) (lf 11274616839) (lf 1335331)) (node (lf 32438613270563) (lf 123709890896033) (lf 13087637548) (lf 32438613270563)))) (node (node (node (lf 1597603) (lf 1062946280693907620) (lf 130857387704486) (lf 123157516910646)) (node (lf 1812127763) (lf 99517749035156) (lf 2072796) (lf 1812127763)) (node (lf 1286173) (lf 106115624272048) (lf 3277119) (lf 1286173)) (node (lf 88255274378863047984037892) (lf 761877) (lf 85772107743256) (lf 88255274378863047984037892))) (node (node (lf 188423) (lf 12819226791) (lf 7315693613) (lf 13893107776)) (node (lf 1946329093) (lf 106115288719529) (lf 3416479) (lf 1946329093)) (node (lf 12819112095) (lf 1026932878448541828) (lf 3342691) (lf 12819112095)) (node (lf 125906229436549) (lf 6241869851) (lf 17046896664) (lf 125906229436549))) (node (node (lf 1155085) (lf 106114751766697) (lf 1657385143260282928) (lf 16913031292)) (node (lf 47832447000599) (lf 1564735) (lf 3326235) (lf 47832447000599)) (node (lf 106113677910169) (lf 1679555) (lf 3187075) (lf 106113677910169)) (node (lf 8486322024707362447494) (lf 139103322218715) (lf 11274838056) (lf 8486322024707362447494))) (node (node (lf 1187857) (lf 12148170915) (lf 8121147447) (lf 125359358771296)) (node (lf 828750302635278484) (lf 105015911309487) (lf 3440941) (lf 828750302635278484)) (node (lf 2886000675) (lf 909391) (lf 12214255623) (lf 2886000675)) (node (lf 58827831861283) (lf 15101198496) (lf 126455380754476) (lf 58827831861283))))) (node (node (node (node (lf 548869) (lf 102266259734699) (lf 15504007331) (lf 117659824472116)) (node (lf 10805715085) (lf 12550824099) (lf 8389615723) (lf 126459138850916)) (node (lf 32437673631771) (lf 140200551833775) (lf 3424565) (lf 32437673631771)) (node (lf 1351717) (lf 6510223377) (lf 1695879) (lf 1351717))) (node (node (lf 2483134469) (lf 4228259887) (lf 843817) (lf 17047142454)) (node (lf 14161207443) (lf 11437512784544503578646) (lf 17114710206) (lf 14161207443)) (node (lf 720662262378037388) (lf 565315) (lf 3522881) (lf 720662262378037388)) (node (lf 125905692565667) (lf 118211594469526) (lf 102264782405656) (lf 125905692565667))) (node (node (lf 1630343) (lf 35737416622121) (lf 139104127590605) (lf 12885884992)) (node (lf 99516339626131) (lf 101716973658265) (lf 3178761) (lf 99516339626131)) (node (lf 35736342749209) (lf 13960265924) (lf 3342703) (lf 35736342749209)) (node (lf 56628540153895) (lf 1810525) (lf 117658213859356) (lf 56628540153895))) (node (node (lf 95118293049477) (lf 797232803100295312) (lf 1007715) (lf 983119)) (node (lf 100615985504407) (lf 35738356211743) (lf 3277089) (lf 100615985504407)) (node (lf 123705863938201) (lf 6241755205) (lf 3441021) (lf 123705863938201)) (node (lf 97318121824393) (lf 139103322218653) (lf 123156577386536) (lf 97318121824393)))) (node (node (node (lf 1204357) (lf 11068532859376786292772) (lf 129757741859012) (lf 12080578612)) (node (lf 14026940553) (lf 169328347856932) (lf 1711436586065690716) (lf 15436021862)) (node (lf 102815008792731) (lf 175926223028272) (lf 3359031) (lf 102815008792731)) (node (lf 55528894275619) (lf 15101206673) (lf 15301640199) (lf 55528894275619))) (node (node (lf 11074084997) (lf 7449600047) (lf 991273) (lf 117660227125306)) (node (lf 29139004465171) (lf 855785096552530070) (lf 3195139) (lf 29139004465171)) (node (lf 2214846491) (lf 1630403) (lf 3260747) (lf 2214846491)) (node (lf 125905692598437) (lf 712729) (lf 13892780056) (lf 125905692598437))) (node (node (lf 92919001325701) (lf 4362477613) (lf 130307430383788) (lf 14362001475)) (node (lf 99516339626117) (lf 11585104751532957909034) (lf 3244301) (lf 99516339626117)) (node (lf 53330676293661) (lf 13960249480) (lf 3482023) (lf 53330676293661)) (node (lf 100617059377319) (lf 8389402717) (lf 10469965852) (lf 100617059377319))) (node (node (lf 647199) (lf 3959857203) (lf 13651140118577370775602) (lf 2080975)) (node (lf 6715326495144419672198) (lf 106115691405471) (lf 3211559) (lf 6715326495144419672198)) (node (lf 123705863905425) (lf 14027432133) (lf 10200743943) (lf 123705863905425)) (node (lf 828759099802173576) (lf 1135028616763637916) (lf 138549740404776) (lf 828759099802173576)))) (node (node (node (lf 1335431) (lf 95119232770189) (lf 129757741613220) (lf 13087719478)) (node (lf 7674638256168252833928) (lf 101167217918116) (lf 208915598770268) (lf 7674638256168252833928)) (node (lf 102815008776339) (lf 175926222913568) (lf 3359035) (lf 102815008776339)) (node (lf 29140078338053) (lf 14430134419) (lf 1106040) (lf 29140078338053))) (node (node (lf 13221666949) (lf 16040468655) (lf 8389501035) (lf 12483231802)) (node (lf 29138736029701) (lf 106115288719541) (lf 3285391) (lf 29138736029701)) (node (lf 4228112411) (lf 15369609413) (lf 3424597) (lf 4228112411)) (node (lf 99517413499013) (lf 991257) (lf 126454038577176) (lf 99517413499013))) (node (node (lf 10268844169) (lf 97318524526761) (lf 140203773452463) (lf 15302418532)) (node (lf 1237015) (lf 104466155454618) (lf 3260687) (lf 1237015)) (node (lf 87046200935750735069642768) (lf 876623) (lf 3228023) (lf 87046200935750735069642768)) (node (lf 127005875364007) (lf 8389369933) (lf 100066832859176) (lf 127005875364007))) (node (node (lf 1433745) (lf 3691405331) (lf 15168323762) (lf 14362280022)) (node (lf 88520954912905) (lf 140200686117047) (lf 3457321) (lf 88520954912905)) (node (lf 2617548835) (lf 15906611405) (lf 11275395112) (lf 2617548835)) (node (lf 58827831877675) (lf 123709823778976) (lf 13892943916) (lf 58827831877675)))) (node (node (node (lf 873787397950718084) (lf 1062946280693907596) (lf 127008761233574) (lf 125356540198966)) (node (lf 10134659219) (lf 101167217803412) (lf 16980476124) (lf 10134659219)) (node (lf 15944730714125) (lf 106115624272032) (lf 3350935) (lf 15944730714125)) (node (lf 95119098552483) (lf 1531274456344330260) (lf 92369177608216) (lf 95119098552483))) (node (node (lf 319495) (lf 16040452263) (lf 8389501005) (lf 117660629778496)) (node (lf 3557007381) (lf 106115288719513) (lf 3449251) (lf 3557007381)) (node (lf 12819095703) (lf 15503909063) (lf 3457381) (lf 12819095703)) (node (lf 6641602578041397330052) (lf 14832853203) (lf 92369446043676) (lf 6641602578041397330052))) (node (node (lf 24740957888517) (lf 97318390276241) (lf 1007735) (lf 2080963)) (node (lf 84023517438318590189256710) (lf 35738356244535) (lf 3391773) (lf 84023517438318590189256710)) (node (lf 123705863954585) (lf 1794253) (lf 3219847) (lf 123705863954585)) (node (lf 8486322024707295297670) (lf 123709890977949) (lf 13087604776) (lf 8486322024707295297670))) (node (node (lf 2214731789) (lf 12148170899) (lf 7986798679) (lf 126458870415456)) (node (lf 828746454143238280) (lf 105015911309471) (lf 3457325) (lf 828746454143238280)) (node (lf 11208532131) (lf 1712335) (lf 12214919222) (lf 11208532131)) (node (lf 10994736881380318601250) (lf 123709823778976) (lf 11543707692) (lf 10994736881380318601250))))) (node (node (node (node (lf 548899) (lf 102266259726498) (lf 1876069) (lf 123157382692916)) (node (lf 11879456909) (lf 12550824083) (lf 8389615707) (lf 15301804132)) (node (lf 50031738724379) (lf 140200551833759) (lf 3473717) (lf 50031738724379)) (node (lf 24741763391523) (lf 12396644407632502292496) (lf 14362001415) (lf 24741763391523))) (node (node (lf 4630618117) (lf 3154468903) (lf 8121016361) (lf 105565599039546)) (node (lf 14161240211) (lf 11437512780695877238806) (lf 17114710206) (lf 14161240211)) (node (lf 990879889489084564) (lf 680003) (lf 3547567) (lf 990879889489084564)) (node (lf 125906229436579) (lf 14430027926) (lf 105563317338136) (lf 125906229436579))) (node (node (lf 1122313) (lf 4362477615) (lf 139104127590573) (lf 138551351017536)) (node (lf 86321931657349) (lf 106115288604825) (lf 3211529) (lf 86321931657349)) (node (lf 53330676293663) (lf 114362498449544) (lf 3408241) (lf 53330676293663)) (node (lf 88859811084653856798556166) (lf 68725987057755) (lf 123155772080156) (lf 88859811084653856798556166))) (node (node (lf 112711552966797) (lf 864788446912544912) (lf 1007699) (lf 1695864)) (node (lf 118208171548823) (lf 11732412989545260630046) (lf 3326241) (lf 118208171548823)) (node (lf 123705863938193) (lf 5167947789) (lf 3473789) (lf 123705863938193)) (node (lf 6789194545579406164104) (lf 139103053652125) (lf 125355600674856) (lf 6789194545579406164104)))) (node (node (node (lf 1335429) (lf 11068532859376786292748) (lf 129757741858980) (lf 17047126068)) (node (lf 11879587985) (lf 169328347856916) (lf 208915598884972) (lf 17047535718)) (node (lf 102814874558611) (lf 175926223028256) (lf 3408183) (lf 102814874558611)) (node (lf 29140078370853) (lf 1728595) (lf 15301927012) (lf 29140078370853))) (node (node (lf 13221568645) (lf 11879702699) (lf 7315742763) (lf 123157785346106)) (node (lf 1946329107) (lf 828762948696850582) (lf 3227907) (lf 1946329107)) (node (lf 2214846487) (lf 1728707) (lf 3293515) (lf 2214846487)) (node (lf 99517145063557) (lf 8120885273) (lf 117657945423896) (lf 99517145063557))) (node (node (lf 10268778629) (lf 35737416572945) (lf 138554371571884) (lf 14362894422)) (node (lf 702645114753925252) (lf 11585104751532957909018) (lf 3162383) (lf 702645114753925252)) (node (lf 35736342700049) (lf 647245) (lf 3359091) (lf 35736342700049)) (node (lf 127005338443943) (lf 6510321693) (lf 138548935098396) (lf 127005338443943))) (node (node (lf 647215) (lf 3557187619) (lf 1859795) (lf 123159664394326)) (node (lf 7896026205551422750854) (lf 140200686117051) (lf 3227943) (lf 7896026205551422750854)) (node (lf 123708011454617) (lf 14832771277) (lf 10201653272) (lf 123708011454617)) (node (lf 828759099802157192) (lf 1135030266232406172) (lf 17047027752) (lf 828759099802157192)))) (node (node (node (lf 1335443) (lf 130303739125901) (lf 1892455) (lf 13893025846)) (node (lf 1204243) (lf 101167217918100) (lf 16980476124) (lf 1204243)) (node (lf 120409073901723) (lf 106115691389105) (lf 3440955) (lf 120409073901723)) (node (lf 55528894341157) (lf 14698569875) (lf 16912539772) (lf 55528894341157))) (node (node (lf 13221798021) (lf 11745452199) (lf 68726792478765) (lf 17047175226)) (node (lf 3556974613) (lf 101717107974313) (lf 3326211) (lf 3556974613)) (node (lf 4228112407) (lf 13758931077) (lf 3490133) (lf 4228112407)) (node (lf 125906229502117) (lf 8120967193) (lf 10201530392) (lf 125906229502117))) (node (node (lf 11342585993) (lf 106114751783085) (lf 131407076245678) (lf 983107)) (node (lf 30238247673875) (lf 104466155389082) (lf 3326223) (lf 30238247673875)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 3252619) (lf 106113677910173)) (node (lf 6715398561535624495238) (lf 8389369885) (lf 102265856147496) (lf 6715398561535624495238))) (node (node (lf 1433759) (lf 12282405043) (lf 8121147495) (lf 138552827412566)) (node (lf 6789122479188201341064) (lf 140200686117039) (lf 3195179) (lf 6789122479188201341064)) (node (lf 2885984291) (lf 14832738445) (lf 11543830572) (lf 2885984291)) (node (lf 32438747488291) (lf 15101296800) (lf 117659287601196) (lf 32438747488291)))) (node (node (node (lf 1089541) (lf 1062944631225090188) (lf 843877) (lf 126456051843126)) (node (lf 10403094675) (lf 1499191) (lf 2089198) (lf 10403094675)) (node (lf 18143888187405) (lf 106115624206496) (lf 3375425) (lf 18143888187405)) (node (lf 99517145063587) (lf 1761367) (lf 94568200896536) (lf 99517145063587))) (node (node (lf 1122439) (lf 16040583343) (lf 8389500973) (lf 123158187999296)) (node (lf 3556941829) (lf 101717107875993) (lf 3482023) (lf 3556941829)) (node (lf 855771900802187414) (lf 8486466157489704943750) (lf 3244399) (lf 855771900802187414)) (node (lf 8412490009117514285188) (lf 14832853147) (lf 105563585773596) (lf 8412490009117514285188))) (node (node (lf 9887797112474236461060) (lf 106114751766673) (lf 974947) (lf 14362001487)) (node (lf 87421443301523) (lf 35738356244527) (lf 3490077) (lf 87421443301523)) (node (lf 123708011454623) (lf 1794255) (lf 3375485) (lf 123708011454623)) (node (lf 1384489) (lf 139103053766813) (lf 11274936360) (lf 1384489))) (node (node (lf 2214731785) (lf 12550856883) (lf 7986798647) (lf 15033368672)) (node (lf 828750302635278472) (lf 140200551866551) (lf 3522861) (lf 828750302635278472)) (node (lf 11476983971) (lf 1695943) (lf 12886007872) (lf 11476983971)) (node (lf 102816082665643) (lf 106993846205060452603936802) (lf 17047060524) (lf 102816082665643))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 7315693637) (lf 125356405981236)) (node (lf 10805715081) (lf 6863008549520194945170) (lf 8389615675) (lf 138553766936676)) (node (lf 10404368998033204142098) (lf 7084410014100092207262) (lf 3506485) (lf 10404368998033204142098)) (node (lf 29139809902627) (lf 15101206733) (lf 14362402902) (lf 29139809902627))) (node (node (lf 2483200005) (lf 4228243499) (lf 991333) (lf 13087752250)) (node (lf 7748434236364146507923) (lf 105015642841255) (lf 17114710206) (lf 7748434236364146507923)) (node (lf 990879889489084556) (lf 811075) (lf 3195211) (lf 990879889489084556)) (node (lf 99517413531813) (lf 794711) (lf 10201096216) (lf 99517413531813))) (node (node (lf 9739988966106397196292) (lf 35737416605737) (lf 130307497500845) (lf 17047224384)) (node (lf 99516339658901) (lf 833265998702641304) (lf 3178765) (lf 99516339658901)) (node (lf 35736342732825) (lf 13289160840) (lf 3441009) (lf 35736342732825)) (node (lf 100616656707747) (lf 8389369947) (lf 125354795368476) (lf 100616656707747))) (node (node (lf 385041) (lf 864788446778294416) (lf 1007667) (lf 16913129596)) (node (lf 118209782161559) (lf 106115691405495) (lf 3178789) (lf 118209782161559)) (node (lf 123708011454621) (lf 7315628109) (lf 3539325) (lf 123708011454621)) (node (lf 828759099802173604) (lf 1135030266232520908) (lf 126455112319016) (lf 828759099802173604)))) (node (node (node (lf 1597573) (lf 11068532859376786243596) (lf 1062975421309026468) (lf 102266795671606)) (node (lf 14027071633) (lf 1387137825643986964) (lf 208915598884956) (lf 16912449656)) (node (lf 120407060603027) (lf 1441187619047604256) (lf 3424567) (lf 120407060603027)) (node (lf 29139809902597) (lf 712787) (lf 15436144742) (lf 29139809902597))) (node (node (lf 13221601413) (lf 11879702695) (lf 7449960491) (lf 125356808634426)) (node (lf 3556941843) (lf 855785096552431766) (lf 3252619) (lf 3556941843)) (node (lf 4228128799) (lf 1859779) (lf 3342667) (lf 4228128799)) (node (lf 125906229469349) (lf 991329) (lf 123155503644696) (lf 125906229469349))) (node (node (lf 11342520453) (lf 4362477609) (lf 1957999) (lf 15033983072)) (node (lf 810731505810817156) (lf 105015911211163) (lf 3211535) (lf 810731505810817156)) (node (lf 53330676293657) (lf 630851) (lf 3162487) (lf 53330676293657)) (node (lf 127005875314855) (lf 68725987057741) (lf 94569274638376) (lf 127005875314855))) (node (node (lf 9961593105864873607174) (lf 3557187603) (lf 1859763) (lf 125358687682646)) (node (lf 1253401) (lf 106115691372719) (lf 3408169) (lf 1253401)) (node (lf 123708011454609) (lf 14832738501) (lf 10470088732) (lf 123708011454609)) (node (lf 1400875) (lf 1843297) (lf 105564659515436) (lf 1400875)))) (node (node (node (lf 1597587) (lf 792728653582860428) (lf 130857387704518) (lf 117659958689846)) (node (lf 1543675923) (lf 828761849185206420) (lf 2072812) (lf 1543675923)) (node (lf 981886983952621714) (lf 869299194036617376) (lf 3522875) (lf 981886983952621714)) (node (lf 55528894275589) (lf 981902380672499858) (lf 2080903) (lf 55528894275589))) (node (node (lf 73735) (lf 12819226795) (lf 8389501029) (lf 13087801408)) (node (lf 29139004465157) (lf 101717107974297) (lf 3350935) (lf 29139004465157)) (node (lf 10805829783) (lf 15369543813) (lf 3318163) (lf 10805829783)) (node (lf 125905692565637) (lf 1794139) (lf 138548666662936) (lf 125905692565637))) (node (node (lf 11342651529) (lf 106114751783081) (lf 892977) (lf 1597560)) (node (lf 30238650343447) (lf 102816283967642) (lf 3277079) (lf 30238650343447)) (node (lf 123705863954589) (lf 1695949) (lf 3449251) (lf 123705863954589)) (node (lf 8486285992611741450374) (lf 68725718491165) (lf 105564391079976) (lf 8486285992611741450374))) (node (node (lf 927837191354318982) (lf 12550840499) (lf 8121147479) (lf 17047404630)) (node (lf 720660063086346376) (lf 140200686117023) (lf 3244331) (lf 720660063086346376)) (node (lf 3422855203) (lf 663631) (lf 12080701492) (lf 3422855203)) (node (lf 58827831894059) (lf 123709823778976) (lf 125355869110316) (lf 58827831894059)))) (node (node (node (lf 872488965) (lf 1062946280693858444) (lf 8121016421) (lf 12214796342)) (node (lf 12013707411) (lf 11437260579116744491030) (lf 17114710206) (lf 12013707411)) (node (lf 10478164982626875818004) (lf 869299194036617376) (lf 3408193) (lf 10478164982626875818004)) (node (lf 125905424130211) (lf 14430126278) (lf 98966247473176) (lf 125905424130211))) (node (node (lf 1237127) (lf 1450033) (lf 68726792429613) (lf 125357211287616)) (node (lf 86321931657363) (lf 106115288703145) (lf 3514795) (lf 86321931657363)) (node (lf 1318945) (lf 14027382981) (lf 3285391) (lf 1318945)) (node (lf 1368103) (lf 14698569883) (lf 13087506460) (lf 1368103))) (node (node (lf 9887797121270329483268) (lf 106114751733905) (lf 974931) (lf 15034081376)) (node (lf 100615582834835) (lf 35738356244511) (lf 3178785) (lf 100615582834835)) (node (lf 88521223381137) (lf 1794243) (lf 3391869) (lf 88521223381137)) (node (lf 3288670247) (lf 139103322218701) (lf 13892911144) (lf 3288670247))) (node (node (lf 3288604689) (lf 12282388643) (lf 7986667575) (lf 138553498501216)) (node (lf 828750302635262088) (lf 140200551866543) (lf 3375413) (lf 828750302635262088)) (node (lf 12013854883) (lf 1958095) (lf 1597575) (lf 12013854883)) (node (lf 102815948431523) (lf 15504023779) (lf 105565196386356) (lf 102815948431523))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a0a349c24b0615 0x19ea34ac4270842 0x59c18e46978842 0x5940ab80768d33) (w 0x1a762b085008d37 0x140a34fc4870919 0x130429146a18976 0x1a8e134828c8a47)) (q (w 0x14ea352c26b0515 0x12bc256453b8a96 0x156c26744ad800e 0x12be003806f0956) (w 0x6f600580150379 0xc62353c5690a15 0x15842af46a9857e 0xc34355c51f0abf))) (q (q (w 0x1abe135828c8d5b 0x158a358c4bf0a69 0x5bc03b46b38d42 0x65414546b582ba) (w 0x1ae60c6828a8d6f 0x12de03784b709a9 0x1da235c54d08d5 0xf5424744d582d6)) (q (w 0x1aee2b4855c8a9b 0x142235ec2f30941 0xf6c1b046bf8982 0x155c28746c187c2) (w 0x1b0e1ff84188a1f 0xc4a260c4c10a21 0x1aac18945118a3e 0x1b1e16c84a08d8b)))) (q (q (q (w 0x149a364c40108e5 0x1bc1aa84cf0ab6 0xb0c0d781e88d97 0x1b3e16185e88d9b) (w 0x1b462eb816d0bc5 0x190a369c16d01f9 0xb0c30546d5858a 0xb0c16285fe8daf)) (q (w 0x13d62ad84f48db3 0x125a36dc69d0a3d 0xafc0f246dd888a 0xa5236fc259034e) (w 0x1b8e13d86e18182 0xd22372c33b0835 0xf5424946e78676 0xd1c1b583388dd3))) (q (q (w 0xbb425043398692 0x1bb613c82928dd7 0x1da377c19d0525 0x152c27d46f184ae) (w 0x7aa379c56509f7 0x9fc15646f58396 0x4e403b46f7838e 0xaba118c2310df3)) (q (w 0x1bf60e586fb85de 0xd1a175c2eb00ed 0x6c37fc3290656 0x83c379848c8e03) (w 0xe6c232848e8de7 0x1c16243848e8e07 0xcec1d1470787aa 0x140425c85108e13))))) (q (q (q (q (w 0x140625086808973 0x1252288c1cf03d1 0x1042385c37106de 0x158426d470d87fe) (w 0x15860d0829289b7 0x1c3e0da84450819 0x102a388c1a10531 0x67c0f4471387fe)) (q (w 0xa14141801a8e2b 0x1c660b180fc8e2f 0x1da38dc1ab03d9 0x5ec0f6471d8396) (w 0xbdc03b471f83d6 0x10b40fd472185ea 0x124a391c209041e 0xbf41554725887e))) (q (q (w 0x1ca612980768e4f 0xbaa395c2570631 0x128c33542e985d2 0x7fc16b42eb86fe) (w 0x1cb60cd81e48947 0x191a397c10b00ed 0xbf432347318942 0xbfc18080768e67)) (q (w 0x56c09c85008e6b 0x137625f84dc8a03 0x1cde13882db0599 0x1032293c52706a9) (w 0x7f439747398802 0x1cee233848e8e5f 0x1c0a39ec1ff05a1 0x12ec25f85630a6a)))) (q (q (q (w 0x14ca25dc5030a0e 0x1aac18744bf8aae 0x14ce24382db091e 0x14d611d823303d5) (w 0x1c0e0b081630c79 0xcec384846d0835 0x1cfe2ab856288db 0xa3c3a0c6b30919)) (q (w 0x8cc03b474384d6 0x10842e44233811a 0x1aee35d85128b93 0xe7a3a2c0e300ed) (w 0xd1c19b801b0726 0x7241d9859900ae 0x171c2dd83ff0836 0x16fc2b784270856))) (q (q (w 0xe441cf45998676 0xea42cc85c28e8f 0x68c00d45998b92 0x6c40f445c3836e) (w 0x134c29f85188b93 0xa4a172c06f05ca 0x146616084d384ee 0x97c3a4c2c5063d)) (q (w 0x118c246474b82d2 0xe401d82a488c7 0x1234355830a8e9b 0x10f43a7c48705b6) (w 0x70c15047518496 0xffc372475388fa 0x1d5607382ac8dcb 0x1ae20adc15b09a9)))))) (q (q (q (q (q (w 0xcdc20844d584d6 0x8d40be82048eaf 0x1d66032821e840b 0x12ce1aa84b30a55) (w 0x792295c1c70551 0x11d4346475b81e2 0x1d7e07382aa8ebb 0xd523b0c0e70745)) (q (w 0x11e431145298a52 0x1d9607482ac8ec7 0x1d9e0d782bf0525 0xaa2278c55709e1) (w 0x8b41014769839e 0x12f625e84f2845b 0x13ce290850f0ea5 0x1232267c4cf00dd))) (q (q (w 0x11fc1514753886e 0x9a414540d981b2 0xcec3a383608ed7 0x1dbe02b83468edb) (w 0x1a223b8c7050c69 0x8e437c4773884e 0x17b237cc2ad0556 0x9a415247758856)) (q (w 0x1de60df82b08eef 0xd523bdc2770531 0xae437e452f8a5e 0x1df602b81ea8dfb) (w 0xf2c249477f839e 0x1840af81288f03 0x1e1608681248f07 0x85a3c3c1ff0301)))) (q (q (q (w 0x12823c4c19b03fe 0x1cfc247478b85fa 0x172239fc28d0a06 0x73c15745c9809e) (w 0xfb41ad83e88f1b 0xfa40b0831a87d3 0xc821f6c2c50912 0xbdc03b878f84be)) (q (w 0x162416283ed05ea 0x12241f481610cbe 0x1e4621585e287db 0xecc31e85af07da) (w 0x1e4e229841887db 0x15c0f44795839a 0x1e6621e84928f2f 0xc821f6c3af07d9))) (q (q (w 0x144049479b858a 0x190402b86e68f3b 0x1b9e1d484210c76 0xfe23cfc7210941) (w 0x1b9e1f686e702da 0xfe405d81670b31 0x159c2928509051a 0x168421e82690926)) (q (w 0xecc1e186e70b4a 0xe2c3cf46e787da 0xdec2d2856d0f3f 0xfc07280768f43) (w 0x1e6c12b80570da6 0x1e3c16283f106f6 0xa323d1c3f1058a 0x39428480f70152))))) (q (q (q (q (w 0x8f42b380770a4a 0xe2c250849d0926 0x184421e826900ae 0xdec1e187a30afa) (w 0x161c3cf43f187e2 0xea43d083f10c76 0x1b9c1f6837b0766 0x1b9e07380fc87e3)) (q (w 0x9943d0c38b07f1 0x15c3ca81eb02b6 0x18fc32083ff039e 0xaf410384270842) (w 0x1da3d1c57d0c72 0x1e8a3d2c303060a 0x97c37847a38d7a 0x1e8c35e85a48de3))) (q (q (w 0xfc61f683b307e2 0xfc43d1c42b0bad 0x176c36085ba8f4f 0x1ea621585d28b77) (w 0x1b443cfc79f07f1 0x10ac2ef859b0ae6 0xfb41f783f10f4e 0xbbc03b43ed8766)) (q (w 0x39c31142ef85e2 0x1a8c16280570da6 0x15c16280ff0152 0x149428483ed0eea) (w 0xf0c21e84930ace 0xea433b43f182da 0xd0a1f8c3ed07e2 0x1db4368c36f06da)))) (q (q (q (w 0xfc4323476d8676 0xfc61f683b30b72 0x1b441f383bb073d 0xebc34043bb8676) (w 0x3421f6c3ed07e2 0x5b41f443f18062 0x38c38e46d182c2 0x190238ec2ab0552)) (q (w 0xea431d876d0842 0x103a3d3c6390c6e 0xe82207c1ab07fe 0xcec1cf47ab81c2) (w 0x1ebe176831c8f5b 0x24c1ba806107d5 0x1ece1d985b88f63 0x185a3dac0610245))) (q (q (w 0xf9a3dbc47708f2 0xb4a3dcc35706ba 0x1cbc10d47bb877a 0xebc1d4866c8e5f) (w 0xebc1d985ae8f7b 0x1ef41dd86968f7f 0x16221ddc489075e 0x1b4418e4697875e)) (q (w 0x1f0e21585728f83 0x16323e2c7210c69 0x1b443d047c7884e 0x1f2e1bd83f88f93) (w 0xd5e1ab835d07d5 0xd76176866b05d1 0xe923e6c4890f92 0x18a43e247cf8676))))))) (q (q (q (q (q (q (w 0x1db431847d18e0a 0x189e31486270c56 0x13ac274c55b09d1 0x89405e81c50332) (w 0xb2c357828b02ea 0x109c2108627090e 0x1424150874d0856 0x15a4292850b0a26)) (q (w 0x9a43e8855d0ace 0x5d61d482d90786 0x5d430a87210c45 0x5d624487c90f9a) (w 0x142e2bf858306c1 0x5d61f083db02ea 0x183a311c3c30ee1 0x2ec14686af04d2))) (q (q (w 0x159c29285090b32 0xd5c39082e90c46 0x34407b460f8912 0x4401f8009007a) (w 0xa243e481750c1e 0x1b020bac4890da2 0x1f022c1c57f0b06 0x2ec35746238912)) (q (w 0x159c29285090b32 0x5d431146278e0a 0xfc01e86d282eb 0x18a621585e08c47) (w 0xe922bfc57f0d81 0x10ac2dd46d381ca 0x5d412c87cb0232 0x183a2ddc4890da2)))) (q (q (q (w 0x1cfa18ac3150c46 0x12843ba460f8176 0x9742dd831504b2 0x18543cf417582ea) (w 0x5d423c87630af6 0x17f20bac4890da2 0x5d42ba85f30f3e 0x1ec20bac4890da2)) (q (w 0x16aa18ac38b00aa 0x1c843d945bb8766 0xc542dd86990c47 0xc560b383db0912) (w 0xc822ddc42b0bbd 0x59c1448315058e 0x3c06743158b06 0x8443608123002e))) (q (q (w 0x1dc174810b05aa 0x33e12e825502ce 0x9740b386230635 0x16ec2bf82590b76) (w 0xa2418a8259058e 0xb1e37587b28423 0x84431383b30b46 0xecc2ce42118786)) (q (w 0x1e9c1dd81750422 0x156426f417587da 0x12943234211899a 0x846108806e85ab) (w 0x6a18ac17f08e5 0xebc31e43bb83fe 0x3f402982ee894b 0x39c38182bb062e))))) (q (q (q (q (w 0xc5e1d787bd0f7e 0x5d226fc2f30d01 0x129424487b9062e 0xaec18d43178d2e) (w 0xbbc0aa87bf0b07 0x95424487b900ee 0xc5c12c87c304ba 0x1c620aac175094a)) (q (w 0xea431d805701ce 0x129602b80fe862f 0x55431b86390d81 0xb9c17986348b3b) (w 0x188e15d83208b77 0x188c2d5856d05dd 0x2a405a812300c2 0x142416686af0202))) (q (q (w 0x159c2b485250a26 0x9ac24387050aba 0xb640b383c30b76 0x19ac17745ab8d32) (w 0xc6c2ddc2f30b2e 0x1a5e0b385ab04ba 0xa2406784a10c69 0x9742dd86970576)) (q (w 0xe92067c57f0b56 0xbac067457f81ce 0x33e2d5825d0b76 0x16e2175c1670b05) (w 0x142435780b50942 0xbac38285670a4a 0x9742dd80cf0786 0x5d40aa859d0b56)))) (q (q (q (w 0x5563998174819f 0x189413584870c1d 0x33c2de83c302aa 0x1f241f441558e62) (w 0x34407a42eb8912 0x4401f8009007a 0xd5c17582ee8b3b 0x122436882bb0b3a)) (q (w 0x189c31a42eb8512 0xaec175831e8b3b 0x1672175c4890da2 0xb9e1e182f305ce) (w 0x167601f80410561 0x7f42ce86b50639 0xfac1b983750436 0xd5c1f4827d0f76))) (q (q (w 0x168a173c2e70912 0xb9c1abc6270766 0x342173c2eb0786 0x16ec2c142eb801a) (w 0x122417386d104ba 0x16b21f4c2c705cf 0xd5a1f5c3a90766 0x33c0aa82e707d2)) (q (w 0x4f2067c1750786 0x1af42fe413d81c6 0xfb40ba80cf0bde 0x49c1678216819f) (w 0x18f438183f482ab 0x29a0bac0cf075e 0x42c05f80dd072a 0x1c5c03b801b06c2)))))) (q (q (q (q (q (w 0x1d6403181fd03fe 0x87c030821f0432 0x37638b82d0814f 0xeea10ac063042a) (w 0x1e0c10d80bf018a 0x1cbc093421b80c2 0x18c10980dc859f 0x29e053821b059e)) (q (w 0x31400d87170e79 0x2bc25740dd817e 0x86e1c583fa8427 0xff425a851b0a71) (w 0x37409442cf800e 0xb9e2b4846a81bb 0x16921abc10d05a5 0x5d60ba83bb8766))) (q (q (w 0x18fc20981ab0f45 0x12ec21884070662 0x155c2b183d50926 0x2ec134828d0a06) (w 0x5d630881750b7a 0x29e053821501b9 0x33c053873302e9 0x29e2be86390c6e)) (q (w 0xbe417d821b00ed 0xebc31e857d0c72 0x75c17580f681bb 0xe4c19d83410476) (w 0xfcc1d083a5094e 0xaac15882bd0c8e 0x18f431d80e701ba 0x33c14483af0752)))) (q (q (q (w 0x29c06ec27d0afa 0x8ec16a40a782ea 0x56c07382f90562 0xebc1d4863d0c76) (w 0x5d413e857d0c72 0xaf418b40a7814e 0x5d40ebc42b0bae 0x189a10ac3af0c7a)) (q (w 0x189410a85bd07aa 0x156427340a7814e 0x85600381990952 0xeea16ac0e90555) (w 0x10040c040a7814e 0x18f40eb83ba85d7 0x18920ebc175075e 0x16941ea862701ba))) (q (q (w 0x5d40eb85bd0766 0x8c6046823081bb 0x56c073822f0561 0x189431e863b04fa) (w 0x8c431383af0752 0x16941ea86390afa 0x3740eb85bd0766 0x1792053c0a702ea)) (q (w 0x10ac2ed85c3084e 0x1e6c030815501bb 0x5561748783017e 0x13fc0bac5690a25) (w 0x9a424386af059a 0xebc1fa86190c5a 0x1e0c09380a90202 0x75e0aa82d900c2))))) (q (q (q (q (w 0xb34174c5250a2d 0x49438281010ace 0x1abc17cc0a90732 0x12342b385250a12) (w 0x10c431a826b090e 0x75c390815505b2 0x5540eb87c485f7 0x86405f80dc82ab)) (q (w 0xb2c08081ef024a 0x13fc2b48513059a 0xbe4243826b0d5e 0xbec0aa826b090e) (w 0x29c06782d90f36 0x29c31180a7063a 0xebc1f9865e81bb 0x37606780dd06f6))) (q (q (w 0x1efa0aac04903c9 0x12ac00340dd81ba 0x37406783f483af 0x9b40c784ac81bb) (w 0x1ebc3ba41ef84de 0x183a10cc0a70f36 0xcec3b742f987aa 0xc5e19d841685f7)) (q (w 0x29e10c82c7014d 0xf5431383f50c59 0x37405383af0b32 0xcac19e40a7819e) (w 0x866196839681bb 0x7520edc04103b5 0xdfc22a41d58082 0x76602081d8858f)))) (q (q (q (w 0x3b2075c03f01d5 0x9e42b040ed807e 0x8ce1bf8232863b 0xe1206dc03901b5) (w 0xdc023433d86ee 0xd061bc8450808f 0x1b320e2c03b0389 0x1bfc19c437980ae)) (q (w 0xdee15e871c8673 0x1ba003c4b1000d 0x1334037438589a2 0xd56296835480df) (w 0x12021cbc5510901 0x154c24043998a9e 0xfa62a585488777 0x1ba1f6c52509f9))) (q (q (w 0x15641cc406f8ab2 0xff62ad84c88733 0x149a0ebc55b03ad 0x155427644078ab6) (w 0xeee2aa83ba88a3 0xd52003c53f000d 0x146c26c43558a6e 0x11ae28d84e488ab)) (q (w 0x6a197c32f0035 0xd6400d43298652 0xcb6196801a86b3 0x6a195c32b0035) (w 0x192400d435f86be 0x129e2f8801a8903 0x6a254c5db0035 0x194c00d44ab8cb6)))))))) (q (q (q (q (q (q (q (w 0x12c62df801a895f 0x6a25ac64d0035 0x18dc00d44c98c02 0x1346309801a899b) (w 0x6a26cc6570035 0x196400d44e58b52 0x6e327801a89cf 0xd8200bc01706c1)) (q (w 0x641b0400f801e 0x3761be80dc8033 0x1202195c0430655 0x15d425343618b02) (w 0x12062b984a886fb 0x12ba253c5970955 0x15bc25844a98b1a 0x12be2c384b48957))) (q (q (w 0x1332258c5770991 0x15ec26844b58afa 0x13362c984d88993 0x139a268c56d09c9) (w 0x162400d44d98b2a 0x139624387428037 0x14a2273c2690545 0x12341e483d70906)) (q (w 0x9bc25644ed8926 0xa0c1af426d84da 0x1a74286435f850a 0x13f613484e7051a) (w 0x1b2a281c2590e91 0x98a284c2450866 0x5c266426380e2 0x5c25545138032)))) (q (q (q (w 0x91c18544ab8032 0x5c00c837c8a2f 0x146e1c086ca86fb 0x149613d80c30529) (w 0xa32293c24f0615 0x30c266452d816a 0x10a434245378196 0x5c00784b48a73)) (q (w 0x3c1be453f8032 0x15261a0845886fb 0x1d5a289c00f0a25 0xffc206454b8372) (w 0x28e05184728a9f 0x6400780170991 0x12e435744c98c2a 0x12ae00784aa8973))) (q (q (w 0x14fa2a8c6db0615 0x1b6c145453f8c72 0x1556211868a8aa7 0x187c2abc6bd0d21) (w 0x156e135852c8ab3 0x3c00c80170901 0x15860d9829a8903 0xb9a240c5df0901)) (q (w 0xc2a192c325064e 0x11ca121c24305ba 0xa52197c32d065e 0x1de22b4c2750566) (w 0xacc149456d85b2 0x5c26c42b384ea 0x15be3338019001e 0xe122b9c2f30555))))) (q (q (q (q (w 0xe442394575829a 0x11e435e85d28aef 0xb3e16782e68af7 0xb9e1e9843b0915) (w 0x171406180cb0035 0x32e09882cc8187 0x934098c14d0625 0x122e0c381d6829b)) (q (w 0x6d4149457d899e 0xc3409582cc8b03 0xcec336458385be 0xe5413d84728b0f) (w 0x9ec13c84cc8b13 0x3a41c987088b1b 0x115622a852e8b2b 0xb2c166842d020e))) (q (q (w 0x752083c2cd0132 0x106c20b81d58476 0x16a635987048b3b 0x16ae24686b30515) (w 0x124a0c8c4370322 0x74c3a245bd8d8a 0xaec17782a90556 0x17c1fe84ce8b7f)) (q (w 0x17e08f81210266 0x1282099c18f0af9 0x5f4100457d85ee 0xd5e142835682fb) (w 0x5f22e1c2830e79 0x135c06d417d846a 0xa941508007026a 0xb8c0a2830c800f)))) (q (q (q (w 0x4d61ff841a81b7 0x13f211ac36f0825 0x8f4163436f816a 0xb1a26bc4a1093a) (w 0x176e24e84a10606 0x112c2efc3730931 0x1b6c14645ef892e 0x17c60a580bb0626)) (q (w 0x153a1c1c3830a35 0x3b228dc4450356 0x172300c0ff0136 0xac2037c06f098e) (w 0x7a2158c27f03a2 0x7a2016c02d006a 0xa32263c0290062 0x12320f7c29103de))) (q (q (w 0x1424365860f8906 0x10cc3074613848a 0xa2c059826c8867 0x54418940b38522) (w 0x544365424d849a 0xc2c18980db05c2 0x1856242848e8c1f 0xe4c075813b0941)) (q (w 0x101a075c39f074a 0x1422311c3c5079e 0xc4a284c2510876 0x10d4246414f829e) (w 0x60c0f646258906 0x15fe19d857e8c4f 0xc5a31ac1610f35 0x18de1ff86e503aa)))))) (q (q (q (q (q (w 0xa3231cc18b0959 0x65c13681d70156 0x11c41d041d78316 0x114622883848c93) (w 0x4de07f813701f5 0x193615e80e301f9 0x524327c2510625 0x144615e85108ca7)) (q (w 0x195e22982f5093d 0xaba1e4c3c90c29 0x95c177807701c6 0xcba12bc2c504be) (w 0x5c007850b050e 0xb0437042878032 0x69437642ef84f6 0x8dc11c81808c2b))) (q (q (w 0x19942218512846f 0x12ae2e084aa8473 0x6c40cf832b0835 0xa043b245c187fe) (w 0x79c04481e88cb3 0x196e13f832a8113 0x197e07c802901f9 0x199e13f81d10559)) (q (w 0x7de29481f70709 0x7b202ac05503d9 0x157c383469780ae 0x1ad619d83468d33) (w 0x17e6320824b0bf1 0x7b2360c2790ddd 0xd12362c04f0362 0x14aa1a2c04f066e)))) (q (q (q (w 0x6a40f6452b84fe 0x7aa024c25b0092 0xaa2015c1e70056 0xab2366c1cb0606) (w 0xaba368c03f0082 0x76a01fc03f0082 0x7b4208822f07fe 0x3401484c70066)) (q (w 0x5560d481548053 0x1520edc1950bf5 0x73c09a405584be 0x1b8614084cc845f) (w 0x1bb6040807f08b1 0x1c402880ed01f9 0x1bbe359849281db 0xe1227ec2db09f9))) (q (q (w 0xc2c18982dd02a2 0x37602180dc8dff 0xdf2289c6650a25 0x96c0aa437d8be6) (w 0x17ce36886f882ab 0x184a1c1c3770705 0x1cc133461384a2 0x66c3c3426184c2)) (q (w 0x54a133c2830806 0xaec15542118422 0x63c0c384ac8507 0x1be61e286ca8ccb) (w 0x1eaa381c3cf0925 0x69414c47078726 0x4441af84a28e13 0x2de05b826c8947))))) (q (q (q (q (w 0xa3238bc2770529 0x1c6634e855f0e76 0x179a38ec5df092d 0x1a0a397c5e5083a) (w 0x1cbc398c4290846 0x1cf622380188e67 0x6239fc41d0d11 0x1d0e009800d0946)) (q (w 0x3425180650031 0x1cf410e47458026 0x10dc34747498346 0x1d24399474d8d0a) (w 0x4c00684a303fe 0x96c39447338e8a 0x99a394c0130f12 0x10ac2f242678392))) (q (q (w 0x2d605a85b48eb3 0x1a42093c373024d 0x10ac34247658856 0x7fc3a287490edb) (w 0x10a4009800d0946 0x1d143a487308edf 0x4c00684a303fe 0x1cbe3c4872e8e63)) (q (w 0x1ca410e810b024d 0x1cbc11887330336 0x1d143a487310b86 0x4c00684a303fe) (w 0x109c2f441278e86 0x1d243b785e5043b 0x49c133800d0946 0x3600981ff0e8a)))) (q (q (q (w 0x49e1bf849d0cd5 0x82a133c2bf0d81 0x1a5a1bfc247031a 0x25c15244a38586) (w 0xa960a884b6812f 0xab225bc1b50ef5 0xadc14b466b81be 0x2dc148469784ea)) (q (w 0x10ec1eb8492816f 0x1ca621d849287af 0x193a053c259014d 0xb6c185464f82a2) (w 0x19cc37286848e5f 0x11840c847318d16 0x154c189419188b6 0xd0a399c4610aa7))) (q (q (w 0x144a3a1c335070e 0x12643a2c3df07b2 0x8e419b87128e93 0x7443a38595099a) (w 0x19cc34587310676 0x2440f5476f8d0a 0x1d0c266408b8116 0x1d1c20d84030a26)) (q (w 0x1d0e0e785950676 0x45a0f3c5c103cd 0x45e0918129077a 0x13e02783350d69) (w 0x1da1dec1270d35 0x49c0ad4077824e 0x17ce09385f282b7 0x1c821bdc12706f5))))))) (q (q (q (q (q (q (w 0x49c39a469b824e 0x1c8609387a48d6b 0x62118c1270461 0x49c00b4019824e) (w 0x3e093800e802f 0xa1a2dfc1270b7d 0x49c12b4287824e 0x1cd6093873c84af)) (q (w 0x32378c1270de1 0x64257400d824e 0xe4408783c0824f 0x1cf622d8752821f) (w 0x1b823a9c7650bd9 0x10cc29446e184fe 0xf1430947658cca 0x144a1e7c48f079e))) (q (q (w 0x172c1eec3e507ba 0x1dc61d8867c87cb 0x1dbc0754779876a 0xb1c33984150676) (w 0xeac250849d047a 0x14e43a980ef080a 0x108c1dd47538bd2 0xf1c365852905c2)) (q (w 0x5342478313025e 0x93c17385270866 0x164432a866308b6 0x14b435085630a42) (w 0x1d4c34783ab08c2 0x149a0a6c5e90c86 0x1c9a211c4a105b2 0xecc0a6472784fa)))) (q (q (q (w 0x1d4e2218494829b 0x49e0078017024d 0x187a3a9c3df0ea5 0x3aa3b7c47f0d7a) (w 0x11f434580eb8676 0x19cc25082f30c3e 0x1a423c1c0ef0ede 0x10ac0a687830766)) (q (w 0x17b42bd814c8f07 0x196a0a6c7830bd2 0x92c399457b8502 0x1074342465b832a) (w 0x1e1e213866e8f07 0x15ea3b7c76f0ce5 0x11bc0e7841b0056 0x19cc23d868a8057))) (q (q (w 0x11d423b867088f7 0x1124289447b88f6 0x109c37286788ce3 0x19ec3368619039e) (w 0x11dc23a814d0ef2 0x1a42336c77108f2 0x1d74348467b8ec6 0x1d0c1d586728ef3)) (q (w 0x5361d9866d029a 0x19cc33d80ef01d5 0xecc0a6861f08fe 0x5362ed877881d7) (w 0x3ac345847d0c3e 0x11e40a6861c8bb7 0x3ae07585db08ea 0x53637082d50999))))) (q (q (q (q (w 0x1b942ca81d10999 0x78216ac3ff0eae 0x7922b6c30b0ada 0x197c07d82310062) (w 0x8c407a45958096 0xabc156802b098e 0x176e02582bd039e 0x108a336c14b0e65)) (q (w 0x118414586a10a42 0x1d0e02980768cf7 0xa2c01380af0915 0x1c52245c461051a) (w 0x1c841bd4715838e 0x1f42b646d18da2 0x1b84194815301be 0xcdc0c181a308d6))) (q (q (w 0x1c4c2a785fb0a5e 0x4bc218843d078e 0x12341738433091e 0x14842b185270626) (w 0x198c28286a1097a 0x3ac2da85930caa 0x93c22d846105f2 0xcbc0e8841a80fb)) (q (w 0x11cc1f98395067e 0xccc28986e107b6 0xa2c0c18411066e 0x58c1ff859300fa) (w 0x118417c85cb0cfa 0x1f607585b508b6 0x19ec0c686dd0bf5 0x159c291842285cf)))) (q (q (q (w 0xb9c34783cb091e 0xf6410d42e788b6 0x1c840ad87530a26 0x16d42c984a10606) (w 0x86e173867d01d6 0x1a3a19fc78b0c65 0x17a4173821b00fa 0x1a442f4853908f6)) (q (w 0x74023407d8c86 0xd5c15881e1099a 0x149c31982d90452 0x12f429086ff070a) (w 0x1a840a281510b96 0xa2c399866d0a0a 0x164433180eb08c2 0x60c16a421b849e))) (q (q (w 0x130c1dd80e70436 0xa741ce84150732 0x86e29c80eb0b6a 0x56c28983df07e9) (w 0x12841d083030722 0x39c2c9821b0cfa 0x122a10dc0eb0b6a 0xf2c24785670d7e)) (q (w 0xe5c2c8865508b6 0xb561ce829d082a 0x56c289838907f1 0xe4425083030e42) (w 0x1a3c16a867d0742 0x190c2c986910436 0x16d403e80e70bd2 0x15542f4407d81d6)))))) (q (q (q (q (q (w 0x1cb4266407d80fa 0x1e4a10dc15504b6 0xaf4368807708de 0x9403742d5839e) (w 0x165437042e786ca 0xaf42c982ad055e 0xe5e1d386728713 0x164c15685db0dc1)) (q (w 0xe6623d81cf057a 0x164c071808905a9 0x2260c181cf057a 0x17240aa81db0d09) (w 0xab415786e10e42 0x73c15e85930112 0x131c1f180d08113 0x5ac14480ff07ea))) (q (q (w 0xb5402881cf01be 0xaf423d839901c6 0x19f42c980eb0b6a 0x2a407f4155872e) (w 0x12342b386bf051e 0x5ac10d85fb087a 0x38c06f82d500a2 0x19f40aa868f0732)) (q (w 0x11ec0e78089072e 0xaf42c9845b08c2 0x7b2044c0eb0b6a 0x76e02b81558062) (w 0x12b40fa81f90d95 0x4841b2802503ee 0xf3408281030736 0x25416c82cd0596)))) (q (q (q (w 0x1ac40ed84cd029a 0x13fc283817509ba 0x117c22d8461051e 0x71c2c886550cc6) (w 0x1e409f80fb0152 0x3f40af85cb011a 0x16d415e80e700ae 0x18cc046862701d6)) (q (w 0x39c02b80fd0e4e 0x3ac2da82bd0112 0xaf432486d0811b 0x224046810381ce) (w 0x19f2046c0eb0b6a 0x14407e808d02d6 0x22407382bd0206 0x1332046c0eb0b6a))) (q (q (w 0xe22081c0c5017e 0x1f404480e7011a 0x1f634880eb0b6a 0x10cc170843b0df1) (w 0x158c185848d091e 0x1a840a281510a42 0x116c230828b0e66 0x5c00c84a88113)) (q (w 0x36c1e7408d801e 0x22435085210ac6 0x22622d84610516 0x41617082450615) (w 0x3fc072805100ed 0x1b1c349414d81f2 0x7d600b84d083b7 0x5ec2bb82390a9d))))) (q (q (q (q (w 0xffc31b86e502fe 0x7de199841082ff 0x13320fcc4470a25 0x1eb2144c1b1033e) (w 0xb5622485130722 0xc341b2802500bd 0x1ac429081210736 0xa3428386a109ba)) (q (w 0x2ec1e68251048a 0x117c230814b0be2 0x102408282e6804b 0x13ec29d8521041e) (w 0x5440a585050d42 0x196c125828b028a 0x117423081950872 0x144c087870080bf))) (q (q (w 0xbec1ee870b066e 0x1b940bf81c900ae 0x92c2f885cb0b26 0x16d423086dd0bf6) (w 0x19cc23e868b01d6 0x190c03e861f08fe 0x941f28494821f 0x1a1402f85fb05aa)) (q (w 0x190c2c88663021e 0x11fc339847d0d16 0xa7a012c07d0c3e 0x149c069819902e6) (w 0x7e41c886c70742 0x1a9c2028691040e 0x1afc14680270aba 0x13a432a808908c2)))) (q (q (q (w 0x198c06d864f099e 0x159c29181050b22 0x11fc33983cb091e 0x1a3c03e861f08b6) (w 0x17ea013c643004a 0x9c206405f83b6 0x123c2b3852300be 0x1a4422d83ff0796)) (q (w 0x2240c1847d0d16 0x94347807d0c3e 0x190c2c886630caa 0x36c109828c804f) (w 0x148c35f864f020a 0x1cf40cb818b0ace 0x22423080270d0a 0x94347807d0c3e))) (q (q (w 0x190c2c886630caa 0x56c3a283f4804b 0x9e2c9849d08a6 0x172a02fc49d0d21) (w 0xdb428983db05f2 0x114c0ad83f907ea 0x164c22d846100be 0x9433e80270d1e)) (q (w 0x1f430f847d0d16 0x9634880eb0b6a 0x9e0b4815900ed 0x1b8426681d10551) (w 0x14c11d807680bf 0x1f61ff86e5062e 0x2260e7825703d5 0x5fa087c5570049))))))))) (q (q (q (q (q (q (q (q (w 0x19cc01283090daa 0x3ac2da861f08fe 0x128417b807c8243 0x19cc012859301fa) (w 0x16d4348861f08fe 0x546087812101d6 0x187c23f817f0ce5 0x7b401884cc82b7)) (q (w 0x3fc0ad86f10e3e 0x3940908593004a 0x3ac2da815101c2 0x43c30f847f0ce6) (w 0x1dc028815a8243 0x11fc339815101ca 0x3ac2da810f0c3e 0x164c34880250cae))) (q (q (w 0x5461ee8498821f 0x43c090415b8b96 0x4862508690821f 0xc2436a85390bd1) (w 0x1a4432b8027021e 0x942c980eb0b6a 0x9c087853882ff 0x3ac2da86910cae)) (q (w 0xc82087c0250b26 0xbdc08785e90de2 0x195c013817f0242 0x3ac2da86910b26) (w 0xccc1a3410f804a 0x1d1c289417f8676 0x164c19d807d02fe 0x19cc03ec12105ee)))) (q (q (q (w 0x9415d861f08fe 0x14e407585b50d22 0x16d418486d50bd2 0x95a0bfc02501d6) (w 0x1dbc348418b839e 0x1a4403e8199804a 0x1f601280eb0b6a 0x2a4147818300a9)) (q (w 0x17a42b3814d0d7e 0x116c2308191091a 0x3ac2da819902fe 0xbd403e8685086e) (w 0x1a4409085930d36 0x156087868f004a 0x1a4402a8657004d 0x3ac2da8593004a))) (q (q (w 0x1a2c23e855880ab 0x10ac012c02500aa 0x1f615e878c80ab 0xe94087c57b0559) (w 0x17b415e81cf0cbe 0x19dc3b180e700aa 0x9407585b908ee 0x176c0878134829b)) (q (w 0x1c12087c2bd039e 0x74c37d417f8796 0x17f20c8c2bb004e 0x12c32d81e50352) (w 0x9fc0f384a70d12 0x1f432c82ad0462 0x1542f682bd039e 0x53409f81910c8e))))) (q (q (q (q (w 0x16e42cb867701ce 0x9423b80eb0ec6 0x3c00c81f4829b 0x1b9421385b08333) (w 0x166c0e784770b5a 0x76e01280eb00aa 0x37c25785c90f0d 0x73c15e807d0a56)) (q (w 0x9423b80550bc2 0x8fc2a886a483cf 0x15c28881eb0306 0x76a0fac1cf057a) (w 0x1d1c26441db8afe 0x15c17d834906d6 0x168402a85d30676 0x16b2109c7b701d6))) (q (q (w 0x3ac012847703ce 0xbf40fa862a83cf 0x53431d81e705b2 0x1542f080eb0b5a) (w 0xaa0f3c02508ee 0xbcc01f82a90316 0x178415e81cf03ce 0x9423b80eb0b5a)) (q (w 0x84c0ed8055029a 0x179a01fc02508f2 0xfc01284750856 0x8fc38d85f880ab) (w 0x3f4054813f0972 0x18c4320805701f6 0x1d7407382bd0e4e 0x16cc23c861d00aa)))) (q (q (q (w 0x11d401f847b01d6 0x109c3414055804a 0x9423a803f00aa 0x11e430e875d0d7a) (w 0x96012803f08ea 0xfe1c980e90741 0x133202ac0cb020d 0x1332065c19d035a)) (q (w 0xa2a074c0c10192 0x5241c240b7816e 0x91c18940eb8282 0x4343da8076820f) (w 0xf43a140118022 0x6740d684ae807b 0x6740d6801a829b 0x94c12d807683b7))) (q (q (w 0x1d820cdc19b03ca 0x17ca0f3c4710af6 0x39c07d80f9010e 0x3ee1df821881f3) (w 0x7d60e785c10a21 0x133a099c2430265 0x3426642138c46 0x20604082108433)) (q (w 0x106c20b817b03a9 0x7560a282a482f7 0x1c3a11dc0bb0d45 0x6e4266428f87fe) (w 0xd41a3429f834a 0x3242b042a58672 0xb5619b8412855b 0xb9e13681890515)))))) (q (q (q (q (q (w 0xa6c14a827b0195 0x2da17cc6c101d2 0x2de267838503ae 0xa5a0ebc6e30035) (w 0xa6a1b5c27b0182 0x50405b438983b6 0xe96224849a8733 0xeee35b843f0ddd)) (q (w 0xa2a1e6c0c70535 0x102432843cf84da 0x17aa193c3270646 0x1ce21f2c621056a) (w 0x32c2f443f3834a 0x105e1e3848e8827 0x171c2fb81a70799 0x108e0748294879b))) (q (q (w 0x67426c443f863a 0x39607280fc8893 0x116222ec6ab0a99 0x5e40e2433d867a) (w 0x11860a1857488bf 0xc3412882450731 0xe6629186bf0616 0x1332235c2690a59)) (q (w 0xc4a23ac12900c6 0x9bc14641498292 0x1440f2426f815e 0xaf43bf869488ef) (w 0x11f61f787be88f7 0xdba245c02509cd 0x9427e436f804a 0x12be15e86d08937)))) (q (q (q (w 0xbe2009c0130335 0xb0c1e6419b8586 0xa60d8802885f3 0x202004c0090b29) (w 0xae4044408186ee 0xae608184748113 0xdde0078019065d 0xa6a052c0a501f5)) (q (w 0x1b0429285370826 0x6b422440fb8bd2 0x1a4c36d876a879b 0xd601a83288893) (w 0x14ba192c32509fd 0xf1421ac441086a 0xa7c16a84cc88eb 0x71c26642d587e6))) (q (q (w 0x11260ca84488973 0x12f613a82b70ebd 0x130e304833b0c05 0xa42173c2e70959) (w 0xb9c0c9c0bd0326 0x105e2428416898f 0x124a264c3d30e51 0x8ac19e44418882)) (q (w 0x8c02e433d80ce 0x482011c20d0416 0xf4c220412185b2 0x192c2c286ca87a7) (w 0x4861d981208883 0x132436586130261 0x7e42fd41318866 0x110632e844083f3))))) (q (q (q (q (w 0x174430384c3045d 0x108421584270c12 0x158c098422f8752 0x105c2c886630a42) (w 0xf8433f41318ac6 0x5c1bb44d98b9a 0xa3c2e743778a16 0x10ac21385e70bca)) (q (w 0x1d2433e428f8842 0x1c2c221871289bb 0x51c058811e89cf 0x1ad41de87a08163) (w 0xec42c985cb0cfa 0x47e25082ff0766 0x1dc2274c3b30c65 0xecc34744fd8766))) (q (q (w 0x47e08f84e88a0f 0xf841ed847106ed 0xef409d83f50742 0x19cc24e823d060e) (w 0xb2418485930b96 0x13f408f84a10766 0xad407d411f8756 0x24410f40fb8bd2)) (q (w 0x17ec0da83f700c2 0x10c421e874d0786 0x147c2af848d091e 0x121c1de824f0616) (w 0x128431983030e42 0x172c07d85930f16 0xecc3b8811f0242 0x14941e6829281f7)))) (q (q (q (w 0x9d421583e50bd6 0x3ec2e6868f053a 0x1ab424640fb823e 0x4ee1018180823f) (w 0x4c2149c2fd0551 0x187c23581050d42 0x187a154c60b0caa 0xaa215ac60b08d6)) (q (w 0xdbc35080d70a42 0x484305861f056a 0x862154c0fb0766 0x5dc2568633003a) (w 0x2cc137852d0ab6 0x17ec09884610d42 0xc2c3498143048a 0x19543318121061a))) (q (q (w 0x156c19f401d8b22 0xfc00e851f0d3a 0x762e583ab0ce6 0x7201fc22f0c15) (w 0xaa407d803f0766 0xc1a00ec1510a0e 0xecc00e403f8272 0x2ce2cc85ca803b)) (q (w 0x1174186401d803a 0x35422a810881f7 0xa8c05884c901ae 0x121c35384db0abe) (w 0x119c22d8483090a 0xc3407d851d0a3e 0x198c32a868f07aa 0xecc0a381210c3e))))))) (q (q (q (q (q (q (w 0x2c61d9801d0e92 0x356118808703d5 0x1a3c07d8487067d 0x35e1d981470242) (w 0x1d1400e80b10932 0xecc00e80b101ae 0x1054163401d89fa 0xecc00e86908163)) (q (w 0x35e0cb8638803b 0x1daa07dc1730429 0x44c2664109832a 0x1c1435986ae8227) (w 0xb84120830a8243 0x6e40d2832c8263 0x4e0e380128273 0x16d20a1c35b0895))) (q (q (w 0x52c1894147803a 0xc340a0861282a3 0x8420a0c3c90616 0x135a0b9c251048a) (w 0x1cec1504177882a 0x147428f86a70abe 0x27604e82d2832f 0x5220dcc2790e21)) (q (w 0xf241eb86cb0c26 0x5a41ae41498866 0xa0a0b4c3210632 0xe8a10ac2f301be) (w 0x14a2070c39301c2 0x86631283d3082e 0x8be24784750919 0x90616686bb0919)))) (q (q (q (w 0x1fc0ef845108bd 0xa8416585830442 0x1304174872f061a 0xb6c13884790a46) (w 0x123422b872e80ff 0x10ac0e241df890e 0x5e4216840709d6 0xb3416583b9044a)) (q (w 0xa840ef851d02ea 0x123c1b382db04e2 0x11e403f8567091a 0x11dc257407f890e) (w 0x5e615e827f038e 0xa620e2c4d70d19 0x93409941df8192 0x5a616281688267))) (q (q (w 0x88602b82c503d9 0x1c12112c24f02a1 0x84e16f82dd0426 0x1f1a122c01d0969) (w 0x10c020858f026a 0x105406e40418842 0x3761ff81c48087 0x71209ac4150d29)) (q (w 0x10640e242518836 0x76620a81d88553 0x7120e7c1cf0389 0x114c0e242b58806) (w 0xb2e19d81c4858f 0x7120e8c1d10389 0x7340e241c98392 0x74e0e981c4839b))))) (q (q (q (q (w 0x712166c6e50389 0x103c0e242dd88da 0xc1e3ca81c485d3 0x71219dc54f0389) (w 0x16fc0e2433f8b0e 0xdbe2ce81c486cf 0x7121d0c5110389 0xac40e243a38c6e)) (q (w 0xc5e18b81c48563 0x7121d5c7cf0389 0x43c0e2404f809e 0x22604481c4821f) (w 0x71217dc2fb0389 0x6440e2405f80be 0x1f603e81c48323 0x712015c02b0389))) (q (q (w 0x62c0e243bd8d86 0xf2633381c48317 0x7120bdc17b0389 0x1c340e241f583ea) (w 0xf4e28d81c4879b 0x7121f2c7690389 0x1042c941c589ce 0x91618482448083)) (q (w 0x79c07382bb0cbd 0x1de020807687ef 0x8ca1aec04106b9 0x1041bd42338082) (w 0xffe020869a86f7 0x1c82201c0410d69 0x10411844078082 0xd6602083588463)))) (q (q (q (w 0x1c02196c0410659 0x104194440f8082 0xd7e020835e8653 0xd9a197c041065d) (w 0x10412b43678082 0x105602086f084af 0x222087c041021d 0x1040c840898082)) (q (w 0x9e02080268323 0x3520c5c0410315 0x10405340d58082 0xd60208034814f) (w 0x5a209cc0410271 0x73403b40418082 0x1066071807682d3 0x6a1f2c2bd07c9))) (q (q (w 0xb3407083370392 0xea43de833f05f6 0x1741fe84c48037 0x10ac33e4047808e) (w 0x72c07881ea80bb 0x3c616280270dfa 0xb1407884df063d 0xffc02881ea81e3)) (q (w 0x9416c82a1037e 0x14d424f433f858a 0xcfc18f802700ae 0x8ec27f86a70d02) (w 0x18b413580f10c32 0xb1431a80410b8a 0x10542be86808083 0x16bc02e85e30082)))))) (q (q (q (q (q (w 0x19e2020c67d0766 0x16bc21384210036 0x18f402e85e3003a 0x1a0200dc67d0082) (w 0x16ec1bd40418d7a 0xa6c13d81da80bb 0x6c30282bf052a 0x9ec01480cc81e3)) (q (w 0x46421386790ece 0xafc13380f10186 0xa6020801b0c0a 0x6c30280c903ad) (w 0x99c07880290083 0xa600d8605057e 0xa431e801d0b5d 0x1b8c02083888053))) (q (q (w 0x6c30282c30d82 0x11ca00dc7910052 0xb2c070402981ba 0x30e0d981de8083) (w 0x19f2066c2070bdd 0xb143be401b8036 0x6ce0e4879681e3 0x35a0ebc2810cd5)) (q (w 0x2ae146828b0156 0x5ca0edc051095d 0x1d3c120811f0256 0x37c393411f890e) (w 0x77e12c86a88257 0x9c0e5875b0df9 0x96c129807684cf 0x199405e83ce84a7)))) (q (q (q (w 0x13243b241ef83de 0x157c137876b082e 0x5dc334427b8d3a 0xa56165825082ef) (w 0xd8219fc4270cc1 0xd8600c8017001e 0x8d21bdc42b0cc5 0x59c00d423586e6)) (q (w 0xdce1f1801a82cf 0x6a0b2c1650035 0xe1c00d416382c6 0xe261ef801a870f) (w 0x6a1e7c3e10035 0x5b400d438b8716 0xf661ec801a82db 0x6a1edc3db0035))) (q (q (w 0x55c00d415d82ba 0x5be0b7801a82af 0x6a0b5c16b0035 0xfd400d43df87f6) (w 0x6e1fc801a87c3 0x99a1f1c3ef07cd 0xc240534267858a 0x9062438240814f)) (q (w 0x2c2111c2230679 0x6bc1b5423d847a 0xf9e1d48662867b 0xe4c196804f06c1) (w 0xb340e4839f0722 0x1a41f384410596 0xd441a6806d00d6 0x13e1bd85dd06a6))))) (q (q (q (q (w 0xcfa034c2cb0685 0x13e0bb8663009e 0x1ae1c5816f0035 0x98a036c3bf08e5) (w 0x37c02f417780ea 0x540dd405f8506 0x13c172400b8016 0x98e02784ec8377)) (q (w 0xe12141c04f0a11 0x13c29442e5809e 0xd0e02784ce867f 0xd521a6c04f0965) (w 0x13c3654351809e 0x156027805486a7 0x1ba1aac04f0c1d 0x13c108406f809e))) (q (q (w 0x3ae02780ea8423 0x2da0eac04f03a9 0x13c1cc40b7809e 0xdee027843486c3) (w 0x5220a0c04f0281 0x13c10c4149809e 0x5ce02781728433 0x84a099c04f0265)) (q (w 0x13c03f4213809e 0x8be027822e80ff 0x9ea08fc04f023d 0x9d4239404f809e) (w 0xe1607383aa84f7 0x14ec2b184630811 0xe663b585050d42 0xefe0ae816f00ed)))) (q (q (q (w 0x12721f3c3d90931 0x13cc29340b18162 0x12821f7c27105b6 0x6d419d43f5880e) (w 0xc6c0ae841487f3 0x12520aec2bf0632 0xdb400d43fb8712 0xdec381436d87c2)) (q (w 0x5960b2807686f7 0x43e08780df03e9 0x7d613f8281094d 0xcf21fec26f098d) (w 0x7d402e433d8586 0x1a9c210807e80bb 0x7d6012877680ff 0x272204c1b10ead))) (q (q (w 0x12b4075409d813e 0x4d609a82dc813f 0x6fc16ec0d303e9 0xa521d5c2950756) (w 0x4220dc2b50392 0x100c17f830102be 0xf7a008c0bf06ae 0xe2c00d415f8716)) (q (w 0xff410c401b82d6 0x140403b42198abe 0xac1b3435782d6 0x62c15e808900a2) (w 0xaf4133831e8057 0x95a044c0510b76 0x172044c08903c6 0x104439f405d84be)))))))) (q (q (q (q (q (q (q (w 0x11bc015805d0066 0x22415e80e301ea 0xbc4250841502b2 0xa9c18f405d882a) (w 0x22402e81e504ce 0xbcc3a5405d857a 0x1084348805d095e 0x15c07e405d8056)) (q (w 0x37c2b986908113 0xaa0c5c2bd0502 0x62c1448685083a 0x72c03b402b80ba) (w 0x62e11682ea80bb 0x24636280910689 0x19cc02b8421021d 0x19bc213867283c7))) (q (q (w 0x19243af41e383c6 0x7960f180e7057a 0x8b6028816b01f9 0x78c07382bd0111) (w 0xa9c00481e684af 0x7940f180e7057a 0x794118815483cf 0x79c12b80f901e6)) (q (w 0xcaa079c1e3057a 0xaf407386f70e0e 0xcb20aac0f303c6 0x3cc0aa876101c2) (w 0xaf40f180e70dee 0x3ce213860681c3 0x75a004c2bd0011 0x1bdc2584155857a)))) (q (q (q (w 0x2600482bd02aa 0x18340e781cb0161 0x108430540098012 0x7a2004c00900fa) (w 0x12c40d8809100ba 0x15c08787150086 0x37c070839d057a 0x2430580f301c6)) (q (w 0x12a420f84cc8013 0x37c03880130092 0x7aa009c2bd045a 0xaf412d8013039e) (w 0x4e15e825b0e36 0x11bc15783070831 0x73c15e84af080e 0x1dc12986f48087))) (q (q (w 0x4c15e864d0093 0x1761fa86908027 0x4c0b585010091 0xf641ef4013857a) (w 0x1f622180168093 0x9fc0e3821b095d 0xe9c0094015802a 0x133402580e10027)) (q (w 0x9fc0ed80148123 0x4a00ac691057a 0x24414084af00a2 0x4e00a869101c2) (w 0x17a200ac3a701c1 0x107402140138026 0x24601980fe8087 0xe8403980b10d21))))) (q (q (q (q (w 0x12e02e85e90096 0xa4a02ec2b50275 0x1a4415e812b0972 0x62c0bc40b18dc2) (w 0x2c43708691038e 0x8b2079c41d0d0a 0x133409dc0df074e 0x12bc15e80e101e6)) (q (w 0x1332079c6910dc2 0x3cc0e781d700ba 0x12c37086cd0162 0x4c2f48691057a) (w 0x1761f884a48097 0x1741ee83a707bd 0xaf429580d50116 0x1a440e380e1095e))) (q (q (w 0x46c08b85ca80bb 0x139412086f30152 0x21402e868f090e 0x60c12581eb01aa) (w 0x9ac257805100e2 0x1a1421c86330012 0xb640e385fb0512 0x190c34882bd0a56)) (q (w 0x3541f240098056 0x12bc15e841d039e 0x133401880ff0d22 0x104c14486850012) (w 0x144009804b057a 0x4ec2f48691095e 0x1a4415e80e1095e 0x5ac25240098bd2)))) (q (q (q (w 0x543708031057a 0xa0414486850086 0x12c2f486910012 0xa243c181ce8013) (w 0x2413e812b0526 0x17a434882bd0096 0x155c00e86428013 0x5600480138b6a)) (q (w 0xae1ec83890a25 0x17da018c3a901c1 0x8a40dd4043884e 0x17613980968097) (w 0x1472042c1390531 0xb8c05b407f80fe 0x148c1b08653020a 0xebc2fd408b8d7e))) (q (q (w 0x17d41658746812f 0x2c62fd84210752 0x1a205bc01b0805 0xe1c19985fb0842) (w 0x17ec1d485f5012e 0x17ec02180b106fa 0x128403583fe8087 0x25e0e680f080d3)) (q (w 0x592058c0150c3d 0xbdc20a40d582ae 0x1caa078c31b0642 0xb14078802705ea) (w 0x2de05b84a081e3 0xb42079c14b0b79 0x23c048411785fe 0x23e1a48339068e)))))) (q (q (q (q (q (w 0x65a048c3d101e5 0x3ce08282e10382 0x182a08dc01d0b3d 0xdcc255412b8766) (w 0xe2426c413b8ade 0x742cd413b8276 0x5560d580428297 0x11a0abc01d0b59)) (q (w 0x824105801f06d2 0x1c8c3128212808f 0x141435084fb0ac6 0x4010801f0522) (w 0x84a000c0370006 0x1a94243826b064a 0x1bc3914003804a 0xd0c27a8005069e))) (q (q (w 0x12141bd8354800b 0x6ec002801f845e 0x7540a886250006 0xdc1a184f50002) (w 0xe1858313028a 0x14143b586a50375 0x51401b818d0616 0x8612682470626)) (q (w 0xe35085630005 0x4002826d0516 0xd0c17284fb09ea 0xc2c0a8818d0042) (w 0x91c1898145049a 0x13ec0234001806e 0xf2c39d4005831a 0x142b285050516)))) (q (q (q (w 0xc2c0a8818d044e 0x16123814f049a 0x427d80030d49 0x63412380050042) (w 0x189400f4001849a 0x1600e85b08007 0x1daa00fc5a90d49 0x1a2010c43d0dde)) (q (w 0x190c398839d072e 0x70c0df8539080a 0x3c00b832a806f 0x68c02140478032) (w 0x1be1fc804280d3 0x10140e183a70e61 0xf820a7c1bf0a72 0xf6400e85b506ae))) (q (q (w 0x172a0a8c1c50a26 0xf6c319851f0d32 0x1b1c1f080b70a4e 0xdb205bc01d0b6a) (w 0x2dc289416586ae 0x742da835702ca 0xb1c0a781510d1e 0x70c0df80dd0552)) (q (w 0x16aa01bc0370a72 0xdc34840b7887a 0xf6c09d40378856 0x5461ec808c829f) (w 0x10402683c9065d 0x19cc37380e707ee 0x5ae0da804282cb 0x5e61ec83890331))))) (q (q (q (q (w 0x12620c5c1af03ed 0x65e23e817982f2 0x16d20ccc6dd0085 0x9e43844197832e) (w 0x63c02e80068347 0x1e134828b0d46 0x17607e809b01fd 0x9a400381870515)) (q (w 0x26e095859e800f 0x10a07ec2170085 0x29c021412b83fa 0x61e12e8042814f) (w 0x10a0c7c1a70085 0x6dc02141a784b6 0x6860d080428357 0x10a0d4c1a90085))) (q (q (w 0x87c02141b1888a 0x6de2238042836b 0x80a032c0650085 0x81c10041c1840e) (w 0x71e10382648387 0x10a0e5c2590085 0x18c02141cf83fe 0x75e103844c80c7)) (q (w 0x10a0edc2550085 0x1b7c021406180c2 0x796281804283c7 0x5f20f3c5810085) (w 0x81c130417d840e 0x7ae2e1804283d3 0x10a0fbc7350085 0x3402141fd896e)))) (q (q (q (w 0x7fe21f8042801b 0x10a100c3d30085 0x19c402142038572 0x6e60dc80428413) (w 0x10a0dec2070379 0xba40214213863a 0x2e103800a842f 0x10a0efc1df0085)) (q (w 0xab4021421b84a6 0x30e0618042843f 0x10a0bbc20702ed 0x440214229874a) (w 0x10e10381428023 0x10320a1c1bd06d5 0x1431f41bd83ee 0x3c12284d083ef))) (q (q (w 0x63c2f24017802e 0x87c254420782d6 0x6e60dc86e3045b 0x8be308801d0b41) (w 0x16da00bc019002d 0x4cc3524231803a 0x159c05785230d7e 0x2be1e5817f0242)) (q (w 0x4ea001c1d50005 0x1e14101413387b2 0x4ca081c00d0206 0x28409c41338912) (w 0x374159856904f6 0x10cc0f7833e8143 0x4e613784170992 0x15c20d8041081d))))))) (q (q (q (q (q (q (w 0x7be1b881d68277 0x8a2101c2790d91 0x59c05942298712 0x4e62af813882cf) (w 0x9161358487016d 0x11a423287410519 0x36e06d82e484a7 0xbea12ac00d0165)) (q (w 0x19dc12bc13b066e 0x1dd43b984210752 0x1afc00342598f66 0x1e2ae85670d4e) (w 0xf5c0a482e30281 0x5062908563020a 0x12620a4c2590d21 0x2ca0a8c22902a2))) (q (q (w 0x52c2eb422982c6 0x9663d186428297 0x52212dc49f0291 0xf3c007425d8942) (w 0x4640a7400f87b6 0x97e1d4863a829f 0x16d210cc69d0431 0x19c37683410842)) (q (w 0xf2c271854102a6 0x105c374834d06a2 0x10f421984930992 0xc2c189812f0a8a) (w 0x15ac2d382190a3e 0x108405a42618496 0x10bc0fd83410d5e 0x1ec107820d0312)))) (q (q (q (w 0x151421e80670dda 0x92c10c851f0626 0xb9c29e84f707da 0x64c2d3856b04de) (w 0x19e13085670d7e 0xe6c10683650445 0xf5405d822704a6 0x10f4033815305ca)) (q (w 0xc2c189812f0a8a 0xfb412582190a3e 0x14c42708563097e 0x169c2b5826f05ce) (w 0x9842b386bf0326 0x8c1c0845880cf 0x193c17282270456 0xb9c26580670122))) (q (q (w 0x1afc1f6819304de 0xc4c09782610ace 0x86428f85450616 0x10f412585a70ad6) (w 0xe2409340238b6e 0x55c31d406787b2 0x54e0e48180824f 0x44081800f0999)) (q (w 0x22c059800d02c6 0x40a006c5910caa 0x1a84055400f82c6 0x3c059814104c6) (w 0x342b384930786 0x1d3413485910caa 0x5240a38489080a 0xd842b3400d8c86))))) (q (q (q (q (w 0x9a416d869f023e 0xd4c03d820e801f 0x1214241836309f6 0x141417182e10aa6) (w 0x92c1dd80b70732 0x340ca876b0892 0x1d3400e800f0c66 0x164432a84050c86)) (q (w 0x1912006c2690912 0x74c154400f8462 0x22e36381488023 0x3f2055c2c70291) (w 0x2de0f181cb040a 0x1c6207ec14f0165 0xd9a081c0bb07aa 0xbac266414f8dc2))) (q (q (w 0x1464177829e82af 0x163414f815682c7 0x60630a842282af 0x16c0f981f1059d) (w 0x82c23f8271071e 0x60c30f8673041e 0xa5c04a82150082 0x164432a80e9099a)) (q (w 0x152c2c682c103ce 0x1a140b1863301ba 0x104419981d68083 0xfb402081a507e6) (w 0xf54248855d0ace 0x18cc124843d090e 0x524160816303ce 0x3742a5858d0912)))) (q (q (q (w 0x602020c4290d0a 0x1a1406e854b0b1a 0x28c07b405b8852 0x10f402285bd027e) (w 0x93c0c1816b03c2 0x614107404587aa 0x4740fe83ed095a 0x18cc2b380eb0172)) (q (w 0x1d3c24985bd0736 0xcec20884310662 0x3cc27884bf008a 0x3741ea838f0282) (w 0x11fc04a8037049e 0x3a426683a30ce6 0x16342c8865503ba 0x10a434280dd0a96))) (q (q (w 0xadc30f80410c86 0x2e404f403780b6 0xe341cd8105015a 0x159c10184bf0a46) (w 0xf5424985bd0282 0xfcc20884310662 0x187c01b8171034a 0x190c127805b056e)) (q (w 0x10a434280dd0082 0x2201bc5910caa 0x5ac34b40098852 0x2ca020c0090d0a) (w 0xbf40a440458252 0x10430a80e880b7 0x2615b80090d0a 0x1060ff821f0b19)))))) (q (q (q (q (q (w 0x7ac0ab823703b1 0x3a40608401039e 0x2413b877b0186 0x2560b580410586) (w 0x1b3c04a83ef0c65 0x2430f82c10c86 0x27e03780958082 0x1b407481cf05ad)) (q (w 0x1d3c31982770ef6 0x10c40d881f90d1e 0x25406e824f013e 0x190c36780090c3e) (w 0x260b580410582 0x2434284290d9d 0x1d3c30f40098082 0x5a401640418c86))) (q (q (w 0xbec09b808f0276 0xb2c07480570586 0x522016c6730836 0x3c40a4406d8dd6) (w 0x5cc1e28282811f 0xc34185848f0d3e 0x256243851d0aba 0x45a04fc49d0291)) (q (w 0x20422c40a38256 0x151c0a083130262 0x1742056c43d0a42 0xb7c18840b98856) (w 0xb6c15040e9828a 0x3c6215848081d7 0xe401d81f50af1 0x10540ac80e48073)))) (q (q (q (w 0xee02b86d50442 0x522072c6bd0291 0x3ce03b80a38146 0x96a08bc01d032d) (w 0x354059411d889e 0x4a628f822481ab 0x4e206dc10501b5 0x94003412b8d3a)) (q (w 0x12ec1918140800f 0xf5405d823b0d42 0x3ac3a880fa8273 0xee421d805481d7) (w 0x7c39b869f0546 0x9a401282db090e 0x158c27f81750d4e 0x84207dc76b0d42))) (q (q (w 0x154c171807b0006 0x741258693041e 0x158c28284fb04d2 0x1dac3508521020a) (w 0xa8c04c87368007 0x94353817501d6 0x1ee24382db04d2 0x4b428a850f0545)) (q (w 0x147404a830d0b06 0x9416d848700f6 0x147a012c269003a 0x152a03dc6930432) (w 0x11c4042409581ba 0x26603481bc810b 0x522075c2bb02c9 0xbb40a4410585e6))))) (q (q (q (q (w 0x5061828148825b 0x5220abc3030291 0xbdc0a4415985ea 0x596180814882c7) (w 0x2ca0a4c2ff0291 0x42c059410d821a 0x44608880b28217 0x2ca032c0650165)) (q (w 0x2fc05940c7818e 0x5860b080b2817f 0x2ca062c0c50165 0x184059406380c6) (w 0x5a61ed80b280c3 0x2ca0b8c3cf0165 0x48c0594125824a 0x34608c80d08167))) (q (q (w 0x46604f823d04b9 0xd2a06cc08b01b1 0x3fa091c387066a 0xb4a0b9c04d018a) (w 0xc520c2c473014a 0x5c29f4189856a 0x58c0ac8076802f 0x9a028c05102c7)) (q (w 0xeb42db4097812e 0x1a1c06e82950cea 0x19d20c9c421084e 0x17ac21082570752) (w 0x65e21386870856 0x6c61c984090659 0xeb433a82cb073e 0x65c2db81930392)))) (q (q (q (w 0x10ac34380dd0bd6 0xcea0c9c4270842 0x42c169419783ae 0x6f606381f68217) (w 0xb0c0e7c76d0bc9 0x10ac10341b98372 0x160dc800483a7 0x12a410982c3051d)) (q (w 0x140fb80c90182 0x1634283090d0e 0x1a1410982c30eb1 0x3040e9877a8373) (w 0x9dc06181b90952 0x59408540c18d0a 0xc2406081f68187 0xaac06f822c8183))) (q (q (w 0xc2413a81f7056e 0x42e10d847a81bf 0x148c08585270bc9 0x7dc1ea87050ace) (w 0x42e184814105b2 0x37c08582f90eb1 0x14060862f0d0a 0xa6a06fc30903ee)) (q (w 0xea433741b9837a 0x6840dc810b097a 0x1a1400282b701be 0x304317830903ee) (w 0x81c11f84a281bf 0x1fc215830b0bca 0x18bc06f861b05b6 0x1a14328858b0182)))))))))) (q (q (q (w 0x1618481f7000a 0x1fe0d6819d0951 0x74425480c901f1 0x1d542f28143084a) (w 0x141d4866f01c2 0xc240fb82b704ea 0x34c09a866e8183 0xa8415183a9037e)) (q (w 0x9c4349851d0d4e 0x30430d847905b6 0x1b8c03f4005800a 0x18bc3ac82c309a6) (w 0x1a1418481f7000a 0x1c74021808c800b 0x5dc119825a8087 0x1e3a03fc3190636))) (q (q (w 0x1431f816302de 0x1fa060c6850eb2 0x1431f80c102ba 0xc6c0ed83be80ff) (w 0x5641df40c18632 0x58a064c0050c7e 0x3040648321030e 0xed4002863f00fe)) (w 0x39431f407f8d0a 0x32608680b28183 0x23206fc0630951 0x46c16902e2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,792319407653467446512659537929),(1,20771378097804237154147269260521734150),(2,125356473090113),(3,7727811004627348921133997612007430),(4,99516070953004),(5,810740302977589293),(6,58033051568008114838364213),(7,138551351246972),(8,1071980968410472550),(9,12282167416),(10,12281905192),(11,119860459208856),(12,14631403683),(13,10268844128),(14,532505),(15,563000534916046884),(16,4612100379833232891940),(17,9297843596030659371032),(18,1393932698822381789674710373147069850455162884),(19,106114550341785),(20,125908175700070),(21,139103052955744),(22,68915450200581003534975062),(24,100616656593017),(26,108312969625746),(27,54709538604264456242667549),(28,170436516552711),(29,64986884008697277275111488),(30,95668116070537),(31,7084410014100092207265),(32,58035154519360962029903920),(33,1139541013154267181),(34,990879888884989980),(35,14631403719),(36,1139531116207931488),(37,19042721724458782177755142),(39,126035128678111334384345094),(40,869299742785609865),(42,427414925790639929054189556803002207272983),(45,12819325111),(46,828750302635253896),(47,3914975526337040848655056068608102),(48,79724055724060),(49,77524495597596),(50,112709404557340),(51,1139532216121688150),(52,125905155678252),(53,12953198688),(54,1581243),(55,1062975418288357420),(59,11678236816),(61,37781367125942955567063046),(62,1139541013222342803),(63,1026921882257752089),(64,237708969987889299084955287558),(66,1031440325292490898),(68,828755250907390102),(69,63),(70,1026942217787015196),(71,12953395353),(72,4612172460517820334109),(74,125906229174374),(75,7121235938905842458726),(76,1031448574112849964),(77,12080840756),(78,104466155217043),(79,238),(80,1031430429822328934),(81,102816284008492),(82,14363025563),(83,58336906516547439484641324),(85,16040452198),(86,4683326651153723545746508596944897457302732806),(87,2535541380773754532879218289917958),(88,8053506088),(89,720660612707876892),(90,83570937208853),(91,477901076893251419556918919212),(92,98967321780276),(95,84122639949852),(96,125356607307840),(97,102816283877404),(98,84122639835164),(99,99516071190556),(100,6899802940881478189084),(101,815244452360765560),(102,16980410413),(103,995364245246312501),(104,810729856341934109),(106,95668316930076),(107,119989614136321549866778630),(108,1396163716932059161),(109,119695462494940364082905094),(110,15369789542),(111,68914749120716812730073116),(112,100616656592982),(114,1581239),(116,11806353092076055691295),(117,58337423025396896448168022),(118,529893954117221069737363128465),(120,119860459012217),(121,842270997457535020),(125,309504959495711182306547105820),(126,121504357154844),(129,229256563433501),(130,12953575607),(131,1441187617906696224),(132,1387164214258737197),(134,102814740275228),(135,8449433037409784758374),(136,120409073868828),(137,6899811954128583688312),(139,16979787841),(140,103),(141,98966247579700),(142,1556591),(143,170159129985684600992166132798790010339334),(144,563000534916046868),(145,112709069742176),(146,990879889287708700),(147,117660630319190),(148,1873550775662485533),(149,15385147543714628182022),(150,12953575611),(152,1441187618577834029),(153,139103052759068),(155,828749752879448200),(156,4611978782643293757446),(157,968366838885941350),(158,7010586994713040208025),(160,12819292319),(163,10201530433),(164,12819325103),(165,105564391800872),(166,7896021708000048857174),(167,58337422993866752059703398),(168,1139536056761974828),(169,68310876614821645363994726),(170,125905424130092),(171,12819292335),(173,16979525660),(175,120957017661536),(176,106113677860892),(177,12953575568),(178,12819325087),(179,106113677393948),(180,121510732496924),(181,125906229436460),(182,106113677860960),(183,106113677795424),(184,121509792972828),(185,828750302635139100),(186,3383611),(188,139098422247448),(189,8338820134109770457190),(190,11476983853),(191,208915598680123),(192,8449437547608159756408),(194,1017931176282120370),(195,106114751537196),(196,115459929432166),(197,1031448573240582313),(199,99517145063468),(200,7121267459704650645606),(201,16912449657),(203,9298190449625474580525),(204,16980418604),(205,99517144965240),(209,125906229420180),(211,97318121644076),(212,92919806599212),(213,125905155432492),(216,8449626717486421713058),(217,6789163017633034084454),(218,1062946280089681964),(219,130307497500716),(221,19042721724462630468452358),(224,102266259726381),(225,95668988559405),(226,139103590522982),(227,864788446912315437),(228,92919941062758),(229,106114751733804),(230,96218610196582),(231,15302197348),(232,100616522457190),(234,15089873537195483340806),(235,138554371571757),(239,869299193835233324),(242,7121298989300558536748),(244,105564995911725),(245,104466155331628),(247,138554371514413),(251,125357211713636),(256,1139536611148349484),(257,125908175724707),(260,1139541012483342380),(264,237698391407338813264566026246),(267,8707894634869057962028),(268,15385147543714628214790),(269,97318121750572),(270,11275116584),(276,88520954478620),(279,105565331324982),(282,125908914118820),(284,1139541013222342776),(285,169328482099229),(288,4612172441275964211226),(289,1441187618846269481),(290,562982392571469860),(294,1441205211434917905),(296,124258102853734),(298,102815276302364),(299,1031442523510480998),(300,12886278208),(301,1949886),(302,190),(303,117660630065216),(311,20669964307),(323,981896881436541108),(338,125357614473352),(344,855784545454309478),(357,14430036070),(358,125908511146086),(362,1062975418288717944),(366,1396198901304172582),(381,968381683366830182),(395,130857052069990),(403,1603406818917769252),(404,108312768168068),(406,116009349562500),(413,129757741351014),(414,1031423831812808851),(427,95668317397088),(428,112710814679172),(430,106115691405456),(431,120409074065540),(435,7121267469050499432550),(439,8338820134109770432614),(443,14631403698),(444,1031423831812915353),(447,90673421260580225223573545),(449,262472608100405034160608231430),(450,118209782161510),(453,14026940512),(459,14362280033),(465,8449577159745693040742),(469,11437999257420053274677),(478,130857252995174),(486,125907236061286),(492,139103053766752),(495,120960239009888),(496,14765260896),(497,1135028616763637857),(499,16980336736),(500,3481969),(501,14362542201),(509,139104060285024),(516,125909249368197),(519,89070240858244),(522,106114751733918),(525,118208842719334),(573,8412539553111730233465),(581,1396149973036736534),(589,2398342472200383283220),(594,828755250907390100),(596,1026909785281298532),(605,1391681010508791828),(607,3449173),(609,896315288739037236),(614,89070240825464),(617,102816686710948),(618,1387141124380270633),(622,16979525728),(637,3481901),(640,88521357598816),(649,14631403640),(651,1441187619047579689),(657,3547457),(659,175926223028265),(665,37782326356633139330547744),(666,1076461477756739720),(669,3481957),(676,911234489611508778457467584558),(708,124259512262803),(710,99517815881848),(751,16980484301),(760,3578961113415846068253),(768,529893954117180536241205207176),(788,117659019452502),(807,175928370536465),(841,175926223028269),(848,3449141),(849,169328482099220),(851,3383607),(853,3121473),(855,169328750534676),(860,1387137825644060713),(863,3547445),(871,833265447134494760),(873,118210788843673),(875,833258850064728116),(876,833258850064269364),(880,100617327509624),(881,101167217713299),(884,208915598770205),(889,37783433354926297895436300),(898,208915598639163),(907,102816686710932),(914,1711436584656273453),(920,747663515687092310),(925,208915598639155),(931,14698602694),(940,125355600846948),(949,169328482099236),(960,208915598770273),(971,828755251310133401),(972,208915598639149),(974,62870636635070971071570060),(980,100066833408054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x18fc03f82bf0eb1 0x1d6203fc685000a 0x1a14002863f011e 0x16c2002c07f0b62) (w 0x1b4319407f8766 0x42e0b1825c81f3 0x10e24b804302a1 0xf82047c08f039d)) (q (w 0xebc34241358452 0x147a021c0430287 0x152027c527009e 0x48427f83c702ea) (w 0x10ec05e86af0936 0x13c07d811f004a 0xb6c00e848704d6 0x181c0538758804b))) (q (q (w 0x18fc0218687000a 0x156342863f02ce 0x69c053c38b0f39 0x1dc030842b0bca) (w 0x8a434281650292 0x9205ec01d0b62 0x10c34386510b16 0x11ea07dc0050c0e)) (q (w 0x16c421585e5034e 0x5040ab8077003a 0x2f431780fb0c36 0x43406f40bd8d0a) (w 0x12a206fc125008a 0x37a04ec09d018a 0x8a40f5809d011a 0x16c401885e4811b)))) (q (q (q (w 0x3ec30d842b003a 0x1a1405e808d0c5e 0xebc02a801d0b62 0xd7c1f140318d0a) (w 0x2cc169837500c6 0x18e047863e80ab 0x122a046c3cb0f31 0x15c07b80d30116)) (q (w 0x10ac2f282190a1a 0x19442c582290d0a 0x186c02186870062 0x2b2047c0050c0e) (w 0xb64171825b089e 0x19442c5824b0d26 0x1a8429080430d0e 0x50c04780a90d46))) (q (q (w 0x14303803100c6 0x1a12018c0ef0c36 0xc601885b10766 0x23e07083a90d09) (w 0x3940e7803103ee 0x158c37440318062 0x42a04ec43d0d42 0x162c09c406b80d6)) (q (w 0x10c34380050c0e 0x1fc30d80630062 0x23c2d840058d0a 0x30400281cf003a) (w 0xc62138005800a 0x12021c0ab00ed 0x4cc24c40638852 0x14213864280ff))))) (q (q (q (q (w 0x1dc015815e811f 0x872056c0ab06ae 0x187a05ec00500c6 0x182c006c68f001a) (w 0x18405340c18012 0x30c051821b00ee 0x30c07940a38452 0x30621380c0814f)) (q (w 0x30421381dd0029 0x30e21381468183 0x1405e808f0182 0x8a406384a48183) (w 0x15c300808881a7 0x1d40e381ec8113 0x17404480ed0196 0x14d412d407580ae))) (q (q (w 0x4fc1ab830f05b2 0x159c291805700ea 0x1b5c06983d50e4a 0x2f4125800d0c16) (w 0x54347808f000a 0x1421380bd03ba 0x22620e800480eb 0x14006860b005a)) (q (w 0x1d405e839d01c2 0x3600284270182 0x23c00680c30009 0x140401583e0801b) (w 0x5e408c809f015a 0x23c0028427003a 0x1b8c0a6400d801a 0x180c31582c309a6)))) (q (q (q (w 0xb600485b48057 0x24a006c06b0019 0x2c203ac077007a 0x35c06d409383ba) (w 0x2c432a85910ed6 0x148c35f864f04de 0x10dc0ee87810ace 0x2f4006802d0c16)) (q (w 0x142138005011e 0x23c00e80310d1e 0x31405f84cc813f 0x109c0ad809e815b) (w 0x8240da40bf800a 0xbec0d4802f0e8e 0x19cc11f813b0596 0x2430583a70be2))) (q (q (w 0x3405f809f017a 0x243058269011e 0x23c0a38005083a 0x24a004c005084e) (w 0x2f40028009084e 0xc9c001868e8013 0x1414353853b0072 0x10e414e810909fe)) (q (w 0x24c00281950c86 0xbe05e80090c16 0x40409f80590165 0x121c12085330de6) (w 0xb6c138868f0796 0xa6c0c187170c66 0x141258439001a 0x2f40ee86cf018e)))))) (q (q (q (q (q (w 0x16d40048643005e 0x7740588643003a 0x5240e1402f817a 0x109c017403985ae) (w 0x334004402f800a 0x92c2f8402f805e 0x182c0ee80b104d2 0xbc00480bd001a)) (q (w 0x2f2002c005084e 0xc40a380050336 0xb142f44005811e 0xb2c152803a8013) (w 0xc2400683a70ce6 0x16d2002c057000a 0x224002402f8762 0x4dc20a8096800b))) (q (q (w 0xbc00285e88077 0xec07f4005801a 0xc4002400d80ae 0x21c05b400580c6) (w 0xc8409681630106 0x63c0e582bf03be 0x2600485b48063 0xee0268053029d)) (q (w 0xbec09d80330019 0x444289400d8db2 0xce022812500ca 0x180a022c255015a) (w 0xd72006c5d1001a 0x1014002405380c2 0x20e0d7800480c7 0x12043c40b0009)))) (q (q (q (w 0xcdc0024089836e 0x24e0d28004811f 0x1204bc19f0009 0x8e4002409f8822) (w 0x2de03187308163 0x1205ec2d50009 0xcec00240bf879a 0x30e16680048183)) (q (w 0x12062c3a30009 0x37400240cb838a 0x34e1de8004819b 0x1206bc2350009) (w 0xde400240db8812 0x37e087800481bb 0x12037c06f0009 0xa400240e1867a))) (q (q (w 0x21604280048053 0x1203ec07d0009 0x1a40024095812a 0x26604c800480d3) (w 0x12076c18b0009 0x66400240f3842e 0x3ee100800481ef 0x12080c16b0009)) (q (w 0x6ac002410982aa 0x43e10180048217 0x12050c0a10009 0x604002411f8346) (w 0x4de0cb8004824b 0x12012c0630049 0x6c4002406384ae 0x4ee2ef8376800b))))) (q (q (q (q (w 0x34a09fc0cd06dd 0x1b8402f40d3839a 0x62409f405f8576 0x3020a0c0cd04a2) (w 0x50e06682cb02f6 0xca20a3c0830181 0x72404f8149812a 0x33406e80e10106)) (q (w 0x34e05580d2829b 0x4240f2805103d9 0x42c04f40518396 0xc241d4800c8213) (w 0x361d9859f03ba 0x5220a7c1ef013d 0x37606e80e10392 0xe4c08680390309))) (q (q (w 0x31c239811f010a 0x2d409080f88073 0x9c02840858c16 0xebc1e58085058a) (w 0xb7407a405181a6 0x2a43cb8057037e 0x16d435f80270d46 0x159c0c1850d0012)) (q (w 0x23401082190762 0x7741e586550b22 0x18c2da400981a6 0x2402840278ce6) (w 0x261d7860b0c3e 0x1162028c0d707c5 0x243474085823a 0x5340174009875e)))) (q (q (q (w 0x312004c3af0012 0x14c059408d84aa 0xd62029c11100aa 0x1a408580650192) (w 0xcc029805107c6 0x1461d7802e8067 0xca010c18d0041 0xce0b08255015a)) (q (w 0xe7406181bf000d 0xcc3198705072e 0x3bc1e586550b22 0x7ac06240078d1e) (w 0x4843398633025a 0xf2c00380bb074e 0x1442f4861f0c16 0x841d7868f0012))) (q (q (w 0x1a3c1e5861f0c16 0x1e1d780090bd2 0x861d783b10059 0x3140a18093029d) (w 0x841cb8033819a 0x1e1d78009000e 0x742da8063072d 0x1644045804e8013)) (q (w 0x190c347861f0caa 0x241d780070bd2 0xebc30580070c86 0x8606680388013) (w 0x2442188143072d 0x17a4123868f0042 0x7401685b5029a 0x2542c680070c86))))))) (q (q (q (q (q (q (w 0x145a01cc009075e 0x13e16d817f0d56 0x17a402780390c65 0x16d4004802d029a) (w 0x1a3c0038643003a 0x502003c3af0c3e 0x9a004c2cb0722 0x9e1d783a70762)) (q (w 0xe5c06280090031 0xebc00380cb004e 0x103c04b81b2800f 0xb1402b805d02e6) (w 0x33c1f0401982ce 0xc2400c81930136 0x6600380d301aa 0x167c03183a90c05))) (q (q (w 0xe7a013c5ff003a 0x1606682cb000a 0x169201cc25507d6 0x9c01c83b30046) (w 0xa1406d840e8047 0xe602b82550146 0xb6417180810109 0x151403d81310626)) (q (w 0x192c027c2190a3e 0x10f407783a90b0a 0xea430b40518496 0x64c12f805100a7) (w 0x33401180630072 0x942d14023804e 0xecc2d285a70ad6 0x18aa007c22f001e)))) (q (q (q (w 0xea42c2864b004a 0x18c0c9805304be 0x640138023001e 0x46c2ff400f800e) (w 0xe4c12a832c8033 0x1b4c00d80428047 0x33430184c3062e 0xe600780b88037)) (q (w 0x3f2021c16707c1 0x1c1848043019e 0x1461d585e08087 0x174c10c83a90a1a) (w 0x10ac06685d90ae2 0x10c01c40558326 0xea404685e08087 0x15c42e980250baa))) (q (q (w 0x64c21585d70bb2 0x3c01c804300aa 0x34013400f800e 0x10c4079400d8172) (w 0x2ec25d86e90662 0x9e350856307aa 0x8ec013809d0475 0x185c03185a0804f)) (q (w 0x64c01383a90766 0x142013c00d001e 0x1a9c1d480cd0856 0xe63d4823b09fe) (w 0x36007800d004e 0x27c1b881370061 0x3e0a380cd0106 0x5c1c8810f0009))))) (q (q (q (q (w 0x27c1b883a9024e 0x3c0a380cd0106 0x20c04f80dd001a 0x11a007c00d019a) (w 0x25409f83290b12 0x2240668101013e 0x10ac0a5401780de 0x8613b8020804f)) (q (w 0x24018c3a90c51 0x3c06680170132 0xcc3144009801a 0x3400780090752) (w 0x1620d80048013 0xa1a006c6a701b1 0x58c0b7838b0092 0x24065806d04ba))) (q (q (w 0x177c1fd400f800e 0x641d4802a802f 0x5e400681268057 0xd5c03383e0801b) (w 0x1fc11d84ff001a 0xac1d480d304d2 0x1402980050592 0xa1c1ec83e0801b)) (q (w 0x34c006825d007e 0xea400d400d802e 0x45a00cc0390032 0x640998259026a) (w 0x1c004800f001a 0x12641ec813a801b 0x9e40a9400f84ee 0x1f200cc083019a)))) (q (q (q (w 0x70400c81490b12 0x51c05f80d3001e 0x3406680fb0106 0x3c2006c0070012) (w 0x24006801707ce 0x1c0354009800e 0xc0c180c0801b 0x11c4053843d03ae)) (q (w 0x9431981110782 0x187c32a85910c16 0xf7c1c5835b0d1e 0x742da822902d2) (w 0x1c004800d0c86 0x16240eb80bc8007 0xa007c35b005a 0x334007860b0272))) (q (q (w 0x74347861f0b22 0xe004800d0c86 0x3e01080410c65 0x5e2c881390c15) (w 0x11421e824b009d 0x94319851302e2 0x187c32a85910c16 0x16d411480030d1e)) (q (w 0x240068643003a 0x3c2da4019800e 0xb4125868f087a 0x34321801d0032) (w 0xc289400f8012 0xdc2f440038012 0x5c2da80cd01da 0x190c007801d0c3e)))))) (q (q (q (q (q (w 0xc004868f001a 0xe003800909ba 0x2ac008400781ca 0x141f54009819a) (w 0x37a002c007004e 0xe14018400d80ae 0x160018005001a 0xa4060839500f9)) (q (w 0x30a005c2810016 0x16c0c282d102fa 0x642006c0cd04fa 0x23c084400f81ce) (w 0xc00280128023 0xc082805e8027 0x8c0c24017800a 0xb640a280af0c66))) (q (q (w 0x4ac28f85270626 0x11cc32a8591049e 0x190c00180150dc2 0x182c0668011002e) (w 0x40c0944019800a 0x4400b86430032 0x182c0018015019a 0x4c002868f000a)) (q (w 0x3440308074802f 0x1cc03881870716 0xd9c0b680ff00ba 0xc37082bb0076) (w 0x3340c24019800a 0x84412186328037 0x1400a85910036 0x158c39d401b8006)))) (q (q (q (w 0x12ec1cd828d097e 0xcc400d80bb07aa 0x1dc03c838b0696 0xb64097813d007a) (w 0x4ac28f85270626 0x190c0048357049e 0x1b8423980a50032 0x19542c880cd0022)) (q (w 0x3bc347860b002a 0x5c1c28673071e 0x4600280030026 0x38c09e82b10225) (w 0x3aa00bc0050006 0x140018673001e 0x12c0f0400f874e 0x9340838001028a))) (q (q (w 0x86428f84ef0616 0x3c3218247003e 0x19542c8829d0796 0x182c0018015031a) (w 0x1a8435c4001800a 0x82c37984f908ce 0x6ec03a822700b2 0x63403b80790716)) (q (w 0x144a00cc357048e 0x5c08a804d0246 0x16c0978019027a 0x147c319830b020e) (w 0xd5c10c8245087a 0x190c004824703d2 0x440c68001000e 0x19542c8829d0026))))) (q (q (q (w 0x182c001801503ba 0x3dc000c0050d1e 0x3c002802e800f 0x7cc1c185488013) (w 0x10c4058837f076e 0xfa427d80010caa 0x150c12380e90a0a 0x90c2c8810703aa)) (q (w 0x1c26a86a10a42 0x5400486430c16 0x2da004c003000a 0x21c01a83a703a2) (w 0x3431980090182 0x77400080cd0016 0x1c0018005002a 0x400284dc800f))) (q (w 0x9d40924001800e 0x190c00e85b5056e 0x400280030142 0x232) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h42 h44 h52 h56 h58 h63 h64 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1072 u69 69) u117 117),(R u121 Z2523 121),Z4021⟩,⟨(R u7 Z343 7),(R u121 Z1277 121),(R Z3024 u63 63),(R Z4152 u63 63)⟩,⟨Z599,Z1595,Z3564,Z599⟩,⟨Z859,(R u56 Z2025 56),Z3919,Z859⟩⟩,⟨⟨(R u1 Z37 1),(R u7 Z1135 7),(R u56 (R u52 Z2652 52) 56),Z4048⟩,⟨(R u65 Z422 65),(R Z1363 u28 28),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R u65 Z422 65)⟩,⟨(R Z678 u30 30),(R (R Z1658 u94 94) u128 128),Z3616,(R Z678 u30 30)⟩,⟨Z895,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3943,Z895⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1184,Z2773,Z4074⟩,⟨Z469,Z1432,Z3339,Z469⟩,⟨Z761,(R u100 Z1851 100),Z3824,Z761⟩,⟨Z922,(R (R Z2325 u111 111) u125 125),Z3970,Z922⟩⟩,⟨⟨Z287,(R Z1230 u120 120),(R u57 Z2922 57),Z4120⟩,⟨Z523,Z1558,Z3471,Z523⟩,⟨Z796,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3875,Z796⟩,⟨(R Z991 u28 28),Z2370,Z3991,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1097 u30 30),(R Z2566 u58 58),Z4029⟩,⟨(R u71 Z366 71),Z1288,Z3158,(R Z4157 u63 63)⟩,⟨(R Z625 u5 5),Z1606,Z3570,(R Z625 u5 5)⟩,⟨Z869,Z2052,Z3926,Z869⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1146 7),(R u56 (R u52 Z2660 52) 56),Z4055⟩,⟨Z440,(R Z1389 u123 123),Z3317,Z440⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1692 65) 101),Z3665,(R Z704 u94 94)⟩,⟨Z902,(R u44 (R u42 Z2226 42) 44),Z3947,Z902⟩⟩,⟨⟨Z179,(R u56 Z1195 56),Z2799,Z4083⟩,⟨Z480,Z1447,Z3373,Z480⟩,⟨Z772,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3829,Z772⟩,⟨Z947,Z2339,Z3975,Z947⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1239 57),(R u57 Z2928 57),(R Z4130 u63 63)⟩,⟨Z535,Z1581,Z3489,Z535⟩,⟨Z801,(R u37 Z1915 37),Z3881,Z801⟩,⟨(R Z1020 u116 116),(R Z2378 u106 106),(R Z3996 u124 124),(R Z1020 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1105,(R (R Z2591 u116 116) u122 122),Z4035⟩,⟨(R u71 Z370 71),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z3183 u30 30) u58 58),(R (R Z4166 u63 63) u124 124)⟩,⟨Z635,(R (R Z1631 u28 28) u64 64),Z3579,Z635⟩,⟨Z879,(R u121 Z2102 121),(R Z3933 u124 124),Z879⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1163 71),Z2753,Z4060⟩,⟨(R u42 Z453 42),(R Z1393 u123 123),Z3323,(R u42 Z453 42)⟩,⟨(R u7 Z716 7),Z1712,Z3691,(R u7 Z716 7)⟩,⟨Z906,(R u44 (R u42 Z2236 42) 44),Z3954,Z906⟩⟩,⟨⟨Z184,(R u56 Z1202 56),(R Z2832 u63 63),Z4091⟩,⟨(R Z491 u106 106),(R (R Z1495 u94 94) u125 125),Z3385,(R Z491 u106 106)⟩,⟨Z778,(R u37 Z1879 37),Z3852,Z778⟩,⟨Z958,Z2345,Z3981,Z958⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),(R u121 Z2944 121),Z4142⟩,⟨Z577,Z1585,Z3510,Z577⟩,⟨Z811,(R u101 Z1937 101),Z3899,Z811⟩,⟨Z1028,Z2476,Z4004,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1124 u94 94),(R (R Z2642 u116 116) u123 123),Z4043⟩,⟨(R u1 Z398 1),(R (R Z1339 u94 94) u122 122),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R u1 Z398 1)⟩,⟨Z652,(R (R Z1654 u94 94) u128 128),Z3610,Z652⟩,⟨Z887,(R u44 (R u42 Z2130 42) 44),Z3939,Z887⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1172 71),(R u56 Z2766 56),Z4069⟩,⟨(R u42 Z458 42),Z1425,Z3331,(R u42 Z458 42)⟩,⟨(R u71 Z739 71),(R Z1763 u106 106),Z3774,(R u71 Z739 71)⟩,⟨Z910,(R u37 Z2285 37),(R Z3959 u63 63),Z910⟩⟩,⟨⟨Z247,Z1219,(R (R u56 Z2883 56) u64 64),Z4100⟩,⟨Z503,Z1553,Z3449,Z503⟩,⟨Z790,(R u101 Z1890 101),Z3866,Z790⟩,⟨Z968,Z2358,Z3985,Z968⟩⟩,⟨⟨Z334,(R u121 Z1270 121),(R u57 Z3003 57),Z4147⟩,⟨(R Z595 u108 108),Z1590,Z3530,(R Z595 u108 108)⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1974 7) 37),Z3905,(R u1 Z823 1)⟩,⟨Z1041,(R (R (R Z2486 u108 108) u111 111) u128 128),Z4012,Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1073 u69 69) u117 117),(R u121 Z2529 121),Z4026⟩,⟨(R u71 Z362 71),(R u121 Z1279 121),(R u57 Z3110 57),Z4153⟩,⟨Z602,Z1597,Z3566,Z602⟩,⟨Z864,(R u56 Z2031 56),Z3920,Z864⟩⟩,⟨⟨(R u1 Z41 1),(R u7 Z1137 7),(R u56 (R u52 Z2654 52) 56),(R Z4049 u63 63)⟩,⟨(R u65 Z428 65),(R Z1364 u28 28),(R (R (R Z3261 u111 111) u125 125) u128 128),(R u65 Z428 65)⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1666 1) 37),Z3619,(R Z699 u94 94)⟩,⟨Z897,(R (R Z2220 u108 108) u123 123),Z3944,Z897⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1187,Z2796,(R Z4076 u124 124)⟩,⟨Z472,Z1434,Z3351,Z472⟩,⟨Z764,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3825,Z764⟩,⟨Z926,Z2329,Z3972,Z926⟩⟩,⟨⟨Z290,(R Z1231 u120 120),(R u57 Z2923 57),(R Z4126 u124 124)⟩,⟨Z525,Z1559,Z3472,Z525⟩,⟨Z797,(R u37 Z1910 37),Z3876,Z797⟩,⟨Z1002,Z2371,Z3992,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1098 u30 30),(R (R Z2588 u116 116) u122 122),(R Z4031 u124 124)⟩,⟨(R u71 Z367 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z3179 u58 58) u64 64),(R Z4159 u124 124)⟩,⟨Z628,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3572,Z628⟩,⟨Z873,(R u100 Z2055 100),Z3927,Z873⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1149 7),(R u56 (R u52 Z2665 52) 56),Z4057⟩,⟨Z446,(R Z1390 u123 123),Z3319,Z446⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),Z3666,(R u7 Z707 7)⟩,⟨Z903,(R u44 (R u42 Z2227 42) 44),Z3950,Z903⟩⟩,⟨⟨Z181,(R u56 Z1197 56),(R (R Z2802 u117 117) u120 120),Z4087⟩,⟨Z483,(R Z1469 u30 30),Z3375,Z483⟩,⟨Z774,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3830,Z774⟩,⟨Z948,(R u42 Z2341 42),(R Z3977 u124 124),Z948⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1242 57),(R (R u57 Z2929 57) u58 58),(R Z4131 u63 63)⟩,⟨Z540,Z1582,Z3500,Z540⟩,⟨Z802,(R u101 Z1932 101),Z3895,Z802⟩,⟨(R Z1021 u116 116),(R Z2380 u106 106),Z3997,(R Z1021 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1108,(R (R Z2593 u116 116) u122 122),Z4037⟩,⟨Z386,(R (R Z1336 u94 94) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),Z386⟩,⟨Z637,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3589,Z637⟩,⟨Z881,(R u121 Z2106 121),(R Z3934 u124 124),Z881⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1165 71),(R u56 Z2755 56),(R Z4062 u124 124)⟩,⟨Z454,Z1421,Z3324,Z454⟩,⟨(R u7 Z719 7),(R u100 Z1750 100),Z3710,(R u7 Z719 7)⟩,⟨Z907,(R u44 (R u42 Z2239 42) 44),Z3955,Z907⟩⟩,⟨⟨(R u100 Z185 100),Z1209,Z2850,Z4092⟩,⟨Z493,(R (R Z1496 u94 94) u125 125),Z3386,Z493⟩,⟨Z780,(R u37 Z1880 37),Z3853,Z780⟩,⟨Z961,(R u42 Z2346 42),Z3982,Z961⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1251 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4144 u124 124)⟩,⟨Z583,Z1586,Z3512,Z583⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z3900,(R u1 Z814 1)⟩,⟨Z1032,(R (R Z2483 u108 108) u111 111),Z4007,Z1032⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1126 u94 94),(R (R Z2644 u116 116) u123 123),Z4044⟩,⟨(R u65 Z415 65),(R (R Z1340 u94 94) u122 122),(R (R (R Z3208 u94 94) u125 125) u128 128),(R u65 Z415 65)⟩,⟨Z657,(R (R Z1655 u94 94) u128 128),Z3613,Z657⟩,⟨Z891,(R (R u42 Z2142 42) u58 58),Z3940,Z891⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1174 71),(R u56 Z2767 56),Z4071⟩,⟨(R u42 Z459 42),Z1426,Z3333,(R u42 Z459 42)⟩,⟨(R u71 Z748 71),(R u100 Z1799 100),Z3780,(R u71 Z748 71)⟩,⟨Z911,(R u101 Z2307 101),Z3960,Z911⟩⟩,⟨⟨Z264,Z1220,(R u57 Z2919 57),(R Z4102 u63 63)⟩,⟨Z515,Z1554,Z3452,Z515⟩,⟨Z791,(R u101 Z1891 101),Z3868,Z791⟩,⟨Z969,Z2359,Z3986,Z969⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1271 121),(R u57 Z3013 57),Z4148⟩,⟨(R Z596 u108 108),Z1591,Z3531,(R Z596 u108 108)⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),Z3906,(R u65 Z840 65)⟩,⟨(R Z1049 u5 5),(R (R Z2487 u108 108) u128 128),(R Z4014 u124 124),(R Z1049 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1075 u69 69) u117 117),Z2541,Z4027⟩,⟨(R u71 Z363 71),(R u121 Z1280 121),(R u57 Z3111 57),(R Z4155 u124 124)⟩,⟨Z609,Z1598,Z3568,Z609⟩,⟨Z865,(R Z2033 u36 36),Z3923,Z865⟩⟩,⟨⟨(R u1 Z42 1),(R u7 Z1141 7),(R u52 Z2656 52),Z4050⟩,⟨(R u65 Z431 65),(R Z1365 u28 28),(R (R (R Z3262 u111 111) u123 123) u128 128),(R u65 Z431 65)⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1677 1) 37),Z3620,(R Z701 u94 94)⟩,⟨Z899,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3945,Z899⟩⟩,⟨⟨Z141,(R u56 Z1191 56),Z2797,Z4077⟩,⟨Z477,Z1437,Z3352,Z477⟩,⟨Z768,(R (R u100 Z1867 100) u116 116),Z3827,Z768⟩,⟨Z940,Z2332,Z3973,Z940⟩⟩,⟨⟨Z293,(R Z1232 u120 120),(R u57 Z2924 57),(R Z4127 u124 124)⟩,⟨Z526,(R Z1579 u63 63),Z3475,Z526⟩,⟨Z799,(R u37 Z1912 37),Z3877,Z799⟩,⟨Z1017,Z2375,Z3993,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1100 u30 30),(R (R Z2589 u116 116) u122 122),(R Z4033 u63 63)⟩,⟨(R u71 Z368 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4161 u63 63)⟩,⟨Z631,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3574,Z631⟩,⟨Z875,Z2064,Z3928,Z875⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1158 71),(R u37 Z2710 37),Z4058⟩,⟨(R u42 Z447 42),(R Z1391 u123 123),Z3321,(R u42 Z447 42)⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1703 65) 101),Z3668,(R u7 Z710 7)⟩,⟨Z904,(R u44 Z2233 44),Z3952,Z904⟩⟩,⟨⟨(R u100 Z182 100),Z1199,(R (R Z2803 u117 117) u120 120),Z4088⟩,⟨(R Z488 u106 106),(R Z1470 u30 30),Z3382,(R Z488 u106 106)⟩,⟨Z775,(R u37 Z1873 37),Z3833,Z775⟩,⟨Z950,(R u42 Z2342 42),Z3978,Z950⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1244 57),(R u121 Z2942 121),Z4140⟩,⟨Z545,Z1583,Z3501,Z545⟩,⟨Z803,(R u101 Z1933 101),Z3896,Z803⟩,⟨(R Z1022 u116 116),(R Z2381 u106 106),(R Z3998 u63 63),(R Z1022 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1112,Z2594,Z4040⟩,⟨Z387,(R (R Z1337 u94 94) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),Z387⟩,⟨Z641,Z1637,Z3593,Z641⟩,⟨Z882,(R u121 Z2109 121),Z3936,Z882⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),Z2762,(R Z4064 u63 63)⟩,⟨(R u42 Z456 42),Z1422,Z3327,(R u42 Z456 42)⟩,⟨(R u7 Z722 7),(R u100 Z1751 100),Z3713,(R u7 Z722 7)⟩,⟨Z908,(R u44 Z2242 44),(R Z3957 u124 124),Z908⟩⟩,⟨⟨(R u100 Z186 100),Z1210,(R (R Z2855 u117 117) u120 120),(R Z4097 u124 124)⟩,⟨Z496,(R (R Z1497 u94 94) u125 125),Z3390,Z496⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),Z3854,Z787⟩,⟨Z964,(R u42 Z2348 42),Z3983,Z964⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1265 121),(R u57 Z3001 57),Z4145⟩,⟨Z593,Z1588,Z3519,Z593⟩,⟨(R u1 Z817 1),(R u101 Z1940 101),Z3902,(R u1 Z817 1)⟩,⟨Z1034,(R (R (R Z2484 u108 108) u111 111) u128 128),Z4009,Z1034⟩⟩⟩,⟨⟨⟨Z35,(R Z1127 u94 94),(R u56 (R u52 Z2648 52) 56),Z4045⟩,⟨(R u65 Z418 65),Z1341,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R u65 Z418 65)⟩,⟨Z663,(R (R Z1656 u94 94) u128 128),Z3614,Z663⟩,⟨Z892,Z2170,Z3941,Z892⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1175 71),(R u56 Z2768 56),Z4072⟩,⟨(R u42 Z460 42),Z1428,Z3335,(R u42 Z460 42)⟩,⟨(R Z754 u111 111),Z1817,Z3821,(R Z754 u111 111)⟩,⟨Z913,(R u101 Z2311 101),Z3965,Z913⟩⟩,⟨⟨(R Z269 u5 5),Z1222,(R u57 Z2920 57),Z4116⟩,⟨Z520,Z1555,Z3456,Z520⟩,⟨Z794,(R u101 Z1895 101),Z3873,Z794⟩,⟨Z970,Z2365,Z3988,Z970⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1274 121),(R u57 Z3014 57),(R Z4150 u124 124)⟩,⟨(R Z597 u108 108),Z1592,Z3534,(R Z597 u108 108)⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z3910,(R u65 Z849 65)⟩,⟨Z1051,Z2511,(R Z4016 u63 63),Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u52 Z2553 52),Z4028⟩,⟨(R u71 Z365 71),Z1282,(R u57 Z3112 57),Z4156⟩,⟨(R Z621 u5 5),Z1600,Z3569,(R Z621 u5 5)⟩,⟨Z866,(R u100 Z2048 100),Z3924,Z866⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1143 7),(R u56 (R u52 Z2658 52) 56),Z4052⟩,⟨Z436,Z1378,(R (R (R Z3263 u111 111) u123 123) u125 125),Z436⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1678 1) 37),Z3663,(R Z702 u94 94)⟩,⟨Z901,(R u44 (R u42 Z2224 42) 44),Z3946,Z901⟩⟩,⟨⟨(R Z163 u36 36),Z1193,Z2798,(R Z4078 u63 63)⟩,⟨Z478,(R Z1444 u124 124),Z3372,Z478⟩,⟨Z770,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3828,Z770⟩,⟨Z945,(R u42 Z2335 42),Z3974,Z945⟩⟩,⟨⟨(R u7 Z305 7),(R Z1234 u120 120),(R u57 Z2925 57),Z4129⟩,⟨Z529,Z1580,Z3488,Z529⟩,⟨Z800,(R u37 Z1913 37),Z3879,Z800⟩,⟨(R Z1018 u116 116),(R Z2376 u106 106),Z3994,(R Z1018 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1102 u30 30),(R Z2590 u116 116),Z4034⟩,⟨(R u71 Z369 71),(R (R Z1313 u30 30) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4165 u124 124)⟩,⟨Z632,(R (R Z1630 u30 30) u64 64),Z3575,Z632⟩,⟨Z878,(R u57 (R u42 Z2067 42) 57),Z3930,Z878⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1161 71),(R u37 Z2716 37),Z4059⟩,⟨(R u42 Z450 42),(R Z1392 u123 123),Z3322,(R u42 Z450 42)⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1704 65) 101),Z3670,(R u7 Z713 7)⟩,⟨Z905,(R u44 (R u42 Z2235 42) 44),Z3953,Z905⟩⟩,⟨⟨(R u100 Z183 100),(R u56 Z1200 56),Z2806,Z4090⟩,⟨(R Z490 u106 106),Z1487,Z3384,(R Z490 u106 106)⟩,⟨Z777,(R u37 Z1874 37),Z3850,Z777⟩,⟨Z952,Z2343,Z3980,Z952⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1245 57),(R u121 Z2943 121),Z4141⟩,⟨Z546,Z1584,Z3509,Z546⟩,⟨Z804,(R u101 Z1936 101),Z3898,Z804⟩,⟨Z1023,Z2435,Z4002,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1123 u94 94),(R (R Z2641 u116 116) u123 123),Z4042⟩,⟨(R u1 Z389 1),(R Z1338 u122 122),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R u1 Z389 1)⟩,⟨(R Z651 u69 69),(R Z1653 u94 94),Z3596,(R Z651 u69 69)⟩,⟨Z884,(R Z2112 u106 106),(R Z3938 u63 63),Z884⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1169 71),(R u56 Z2764 56),Z4066⟩,⟨Z457,Z1423,Z3328,Z457⟩,⟨(R u71 Z736 71),(R u100 Z1754 100),Z3756,(R u71 Z736 71)⟩,⟨Z909,Z2276,Z3958,Z909⟩⟩,⟨⟨(R u100 Z187 100),Z1213,(R u56 (R u52 Z2872 52) 56),(R Z4098 u124 124)⟩,⟨Z499,(R (R Z1498 u94 94) u125 125),Z3427,Z499⟩,⟨Z788,(R u101 Z1889 101),Z3861,Z788⟩,⟨Z966,Z2349,Z3984,Z966⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1268 121),(R u57 Z3002 57),(R Z4146 u63 63)⟩,⟨(R Z594 u108 108),Z1589,Z3521,(R Z594 u108 108)⟩,⟨(R u1 Z819 1),(R u37 (R u7 Z1962 7) 37),Z3904,(R u1 Z819 1)⟩,⟨Z1038,(R (R Z2485 u111 111) u128 128),Z4011,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1128 u94 94),(R u52 Z2649 52),(R Z4047 u124 124)⟩,⟨(R u65 Z421 65),(R Z1362 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z421 65)⟩,⟨(R Z675 u30 30),(R Z1657 u128 128),Z3615,(R Z675 u30 30)⟩,⟨Z894,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3942,Z894⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1182,Z2771,Z4073⟩,⟨Z467,Z1431,Z3337,Z467⟩,⟨Z758,(R u100 Z1845 100),Z3823,Z758⟩,⟨Z917,(R u101 Z2320 101),Z3967,Z917⟩⟩,⟨⟨(R Z270 u5 5),Z1225,(R u57 Z2921 57),Z4119⟩,⟨Z522,Z1556,Z3469,Z522⟩,⟨Z795,(R u101 Z1898 101),Z3874,Z795⟩,⟨(R u52 Z977 52),Z2369,Z3989,(R u52 Z977 52)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1276 121),(R u57 Z3015 57),Z4151⟩,⟨(R Z598 u108 108),Z1594,Z3563,(R Z598 u108 108)⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z2000 71) 101),Z3914,(R u65 Z851 65)⟩,⟨Z1054,(R u121 Z2516 121),Z4019,Z1054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
