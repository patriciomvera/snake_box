import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2087302 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 12986944728738600517712) (lf 3408169)) (node (lf 14026940553) (lf 55531042054213) (lf 136905372803303) (lf 3539301)) (node (lf 33537319477269) (lf 909391) (lf 1974385) (lf 16912679036)) (node (lf 56628003282983) (lf 136904298930377) (lf 210015244730478) (lf 56628003282983))) (node (node (lf 11074084997) (lf 1351829) (lf 6778806307) (lf 3350935)) (node (lf 1243008891726479364) (lf 1630279) (lf 16040960235) (lf 3482023)) (node (lf 2080595991) (lf 132505178579145) (lf 1007715) (lf 2031683)) (node (lf 10920940888539839889416) (lf 68725718605909) (lf 141304224751857) (lf 10920940888539839889416))) (node (node (lf 9740205138888510980100) (lf 104466155454618) (lf 107598678076771388835266596) (lf 3162443)) (node (lf 1237015) (lf 119311039013063) (lf 139104127639781) (lf 3506557)) (node (lf 53330676293649) (lf 51132995625029) (lf 7852564565) (lf 16644964464)) (node (lf 130303739125925) (lf 139103053766869) (lf 3293443) (lf 130303739125925))) (node (node (lf 1433745) (lf 1581121) (lf 9076843046387410583718) (lf 3473751)) (node (lf 32437539397651) (lf 1679437) (lf 62129856929839) (lf 10470227996)) (node (lf 8338730055520019054755) (lf 990910679573102740) (lf 8255266875) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 9298154428528259072156) (lf 3375377) (lf 11745452199)))) (node (node (node (lf 1597573) (lf 8855301943827497287824) (lf 12986944727638820388896) (lf 3244331)) (node (lf 7674638256168252833928) (lf 55531042021381) (lf 132506789388489) (lf 3457383)) (node (lf 85837127663780156267462668) (lf 1958095) (lf 13577312604388730732592) (lf 131951865233436)) (node (lf 127004935774371) (lf 1794139) (lf 141304358756543) (lf 127004935774371))) (node (node (lf 13221798021) (lf 20804059158) (lf 15772459235) (lf 3473729)) (node (lf 10537312403) (lf 8486430125394151096454) (lf 1941613) (lf 3424627)) (node (lf 10805829783) (lf 132506252353681) (lf 811059) (lf 131954818023496)) (node (lf 1342130966160039970) (lf 68725987057749) (lf 141303956250849) (lf 1342130966160039970))) (node (node (lf 1155085) (lf 35738222026781) (lf 1044961022799544484) (lf 3342667)) (node (lf 86871620378758) (lf 8560226109437932765320) (lf 132507057823917) (lf 3408255)) (node (lf 88521223381137) (lf 102762974726248130400632852) (lf 17249018103) (lf 17047683198)) (node (lf 792728653582860428) (lf 139103322218709) (lf 3514795) (lf 792728653582860428))) (node (node (lf 1140957193) (lf 1441187618913386528) (lf 62129454243941) (lf 3318163)) (node (lf 102815008792731) (lf 7315628109) (lf 69826438324327) (lf 12886147136)) (node (lf 95119098552483) (lf 1540282755513466902) (lf 14020088513050675347548) (lf 95119098552483)) (node (lf 16040452263) (lf 53332690034719) (lf 3195163) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 417811) (lf 8302034753247350751392) (lf 3408183)) (node (lf 82814444134824463330082835) (lf 125908377215173) (lf 9150634525732254580904) (lf 3211631)) (node (lf 121506572181645) (lf 53331750395921) (lf 8892402629997261095088) (lf 126455112319016)) (node (lf 1384489) (lf 14832853203) (lf 1148553160883421374) (lf 1384489))) (node (node (lf 581639) (lf 2039977) (lf 15772442787) (lf 3178821)) (node (lf 117108525703317) (lf 44535120453641) (lf 68727060930661) (lf 3449251)) (node (lf 12819095703) (lf 5704933395) (lf 2023635) (lf 16644735060)) (node (lf 129204227498147) (lf 68725718556749) (lf 9482761497348356702400) (lf 129204227498147))) (node (node (lf 112711552868493) (lf 106115691405487) (lf 13208364209916567371846) (lf 3375445)) (node (lf 10805780629) (lf 876635) (lf 139104127590605) (lf 3539327)) (node (lf 8265006124671624741008) (lf 121510599237843) (lf 1153058410315186392) (lf 8265006124671624741008)) (node (lf 1062946280693858444) (lf 139103322218653) (lf 3326217) (lf 1062946280693858444))) (node (node (lf 5436219409) (lf 581699) (lf 57731273269289) (lf 3490145)) (node (lf 120409073885339) (lf 15906480325) (lf 132507192090855) (lf 1245263)) (node (lf 11611218085) (lf 5973385289) (lf 114852565098911132447113276) (lf 11611218085)) (node (lf 62126769446959) (lf 8523604059) (lf 3522845) (lf 62126769446959)))) (node (node (node (lf 2483101701) (lf 12550824099) (lf 9445746396616225063072) (lf 3522871)) (node (lf 7748434236364146507923) (lf 125908377182341) (lf 7315742819) (lf 3375473)) (node (lf 990878240020267148) (lf 62128917192721) (lf 1007733) (lf 2031788)) (node (lf 57727649128487) (lf 999920078253867162) (lf 141304358969585) (lf 57727649128487))) (node (node (lf 1630343) (lf 11585104750433446281258) (lf 59930162274341) (lf 3375433)) (node (lf 10537312389) (lf 99135754527527676485877768) (lf 13429788191944845590604) (lf 3391869)) (node (lf 53330676293663) (lf 14295916691) (lf 1728691) (lf 16644866148)) (node (lf 1053944579064422562) (lf 105180088500219139439820828) (lf 3227907) (lf 1053944579064422562))) (node (node (lf 918820095555379332) (lf 140200551866543) (lf 128108608643271) (lf 3490133)) (node (lf 14563877001) (lf 1925325) (lf 9298240007368016167116) (lf 1695879)) (node (lf 11208532131) (lf 990910679573217476) (lf 8389615675) (lf 11208532131)) (node (lf 11879702699) (lf 139103053652125) (lf 3244303) (lf 11879702699))) (node (node (lf 11879456909) (lf 1728707) (lf 62129453998121) (lf 3391845)) (node (lf 981871590655615122) (lf 15906480269) (lf 140203773485287) (lf 15302066276)) (node (lf 15369281669) (lf 123709622493337) (lf 17181941980) (lf 15369281669)) (node (lf 97318524526761) (lf 140202699612319) (lf 3326241) (lf 97318524526761))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 12986944728738600517664) (lf 3424553)) (node (lf 11879587985) (lf 46734143692805) (lf 132506789404873) (lf 3359079)) (node (lf 51131384602653) (lf 1712335) (lf 62129856946281) (lf 17046896766)) (node (lf 6912548903) (lf 123709622395033) (lf 210015244730462) (lf 6912548903))) (node (node (lf 13221568645) (lf 11946721428) (lf 7181492323) (lf 3375425)) (node (lf 86321931657363) (lf 6912811079) (lf 16040943843) (lf 3506545)) (node (lf 6375596059) (lf 132506252353741) (lf 1007699) (lf 2031811)) (node (lf 10920940892388331929608) (lf 51133398294557) (lf 141304224751841) (lf 10920940892388331929608))) (node (node (lf 110511187370117) (lf 104466155389082) (lf 107598678076773038304034852) (lf 3195211)) (node (lf 188435) (lf 119311039013001) (lf 130307900350637) (lf 3539325)) (node (lf 10625756950164884652048) (lf 46734814781461) (lf 17114800375) (lf 138554572243056)) (node (lf 130303739125901) (lf 121510733455517) (lf 3326211) (lf 130303739125901))) (node (node (lf 1433759) (lf 35738221944865) (lf 9076870068535266164902) (lf 3490135)) (node (lf 50031738724379) (lf 5436448837) (lf 69826572574823) (lf 11275534376)) (node (lf 1351717) (lf 6376071191) (lf 8255135803) (lf 1351717)) (node (lf 12819226795) (lf 1826911) (lf 3424531) (lf 12819226795)))) (node (node (node (lf 1204359) (lf 1466419) (lf 141302345474265) (lf 3309867)) (node (lf 1204243) (lf 97926090784102505085681668) (lf 136904835899593) (lf 3506535)) (node (lf 85837127663781805736230924) (lf 1712209) (lf 141303419363565) (lf 16644276252)) (node (lf 127005338427555) (lf 6376087579) (lf 1153061708850118878) (lf 127005338427555))) (node (node (lf 73735) (lf 1581209) (lf 15369789603) (lf 3506497)) (node (lf 14295408787) (lf 1035941177349128326) (lf 62129722712165) (lf 3473779)) (node (lf 12819112095) (lf 1728595) (lf 679987) (lf 16644636744)) (node (lf 102816082665643) (lf 53332555767837) (lf 141303419248833) (lf 102816082665643))) (node (node (lf 1207006482650996740) (lf 68723839311931) (lf 1062975421309026468) (lf 3178833)) (node (lf 86871553228934) (lf 8560262138234951729288) (lf 139104396091597) (lf 3441023)) (node (lf 123705863938201) (lf 102762974708232082422267924) (lf 17249018089) (lf 123705863938201)) (node (lf 1062946280693907620) (lf 123709890928797) (lf 3547567) (lf 1062946280693907620))) (node (node (lf 5435957261) (lf 175926222913568) (lf 57731273498697) (lf 3375457)) (node (lf 120407194837147) (lf 14027432133) (lf 69826438291503) (lf 1245251)) (node (lf 11611185315) (lf 1540279456575832086) (lf 14020088513050675347516) (lf 11611185315)) (node (lf 16040583343) (lf 8523620447) (lf 3277083) (lf 16040583343)))) (node (node (node (lf 1597603) (lf 1532083) (lf 9445746397716005191840) (lf 3424567)) (node (lf 10403094675) (lf 117111478853765) (lf 9150666052579047833768) (lf 3285391)) (node (lf 720662262378037388) (lf 62128917192777) (lf 9445818464107209818288) (lf 131952670539816)) (node (lf 26940786663461) (lf 14832853147) (lf 141304359002361) (lf 26940786663461))) (node (node (lf 1122439) (lf 2039961) (lf 8634112179769926238370) (lf 3227973)) (node (lf 10268876933) (lf 44535120437257) (lf 62129722662989) (lf 3187075)) (node (lf 14966841503) (lf 679955) (lf 2023603) (lf 16644833376)) (node (lf 129205167038635) (lf 51132995575837) (lf 3162371) (lf 129205167038635))) (node (node (lf 95118293049477) (lf 106115691405471) (lf 13208364209916567371814) (lf 3391829)) (node (lf 10268876937) (lf 12175328519692063703106) (lf 139104127590573) (lf 1245191)) (node (lf 1335331) (lf 121510330785941) (lf 8523849851) (lf 1335331)) (node (lf 3288719399) (lf 139103053717709) (lf 3244301) (lf 3288719399))) (node (node (lf 82209907429036952849055752) (lf 811075) (lf 62129454227529) (lf 3514795)) (node (lf 102815008776339) (lf 13758931085) (lf 140203907735787) (lf 1695896)) (node (lf 11611185285) (lf 6510288969) (lf 14020088509751603462204) (lf 11611185285)) (node (lf 35737416572945) (lf 8523603999) (lf 3359007) (lf 35737416572945)))) (node (node (node (lf 1409392645) (lf 12550824083) (lf 1859683) (lf 3359035)) (node (lf 1220629) (lf 7822338331541218279556) (lf 7315742763) (lf 3408241)) (node (lf 990879889489035404) (lf 101553310987325458780586000) (lf 958563) (lf 16644522042)) (node (lf 57727649128485) (lf 1810525) (lf 141304358969569) (lf 57727649128485))) (node (node (lf 1122313) (lf 11585104750433446281242) (lf 107598678076773038304280644) (lf 3424585)) (node (lf 117108525670533) (lf 99135754527527676485861384) (lf 132507057873125) (lf 3416479)) (node (lf 35736342732817) (lf 14698569875) (lf 135255098540210) (lf 139653278580836)) (node (lf 97318390292645) (lf 123709890978005) (lf 3252619) (lf 97318390292645))) (node (node (lf 918828891648401540) (lf 140200551866527) (lf 9076870068535266394310) (lf 3359063)) (node (lf 7969714099905612644488) (lf 1794243) (lf 1957999) (lf 15301927012)) (node (lf 15235063971) (lf 990910679573217428) (lf 8523833451) (lf 15235063971)) (node (lf 11879702695) (lf 9298167940976811344076) (lf 3260687) (lf 11879702695))) (node (node (lf 14026940557) (lf 1859779) (lf 132506789404901) (lf 3424613)) (node (lf 981886983952621714) (lf 663631) (lf 140203773452463) (lf 15436284006)) (node (lf 1368103) (lf 136903762026697) (lf 16980476124) (lf 1368103)) (node (lf 106114751783085) (lf 1008928926708908190) (lf 3391779) (lf 106114751783085))))) (node (node (node (node (lf 1204357) (lf 132503030833297) (lf 12986944728738600452128) (lf 3457321)) (node (lf 14027071633) (lf 55531042086981) (lf 136904835915977) (lf 3408231)) (node (lf 85837127537679366701088780) (lf 1695943) (lf 13577312605488510992432) (lf 116558702215196)) (node (lf 6912532515) (lf 136903761928345) (lf 210015244632158) (lf 6912532515))) (node (node (lf 13221601413) (lf 20804157478) (lf 6913024035) (lf 3408193)) (node (lf 10268876947) (lf 98531217785703672605851654) (lf 16040943787) (lf 3539313)) (node (lf 10551960966121102983190) (lf 132506252353737) (lf 1007667) (lf 125357748158536)) (node (lf 10920940892388331913224) (lf 68725718605853) (lf 141304224751809) (lf 10920940892388331913224))) (node (node (lf 110511187435657) (lf 102816283967642) (lf 1062977070778040516) (lf 3244363)) (node (lf 253975) (lf 8560262142083443769540) (lf 139104127639725) (lf 3359103)) (node (lf 88521357631641) (lf 102762974726248130400632900) (lf 16712130791) (lf 139654083887216)) (node (lf 130304007577765) (lf 139103053766813) (lf 3350935) (lf 130304007577765))) (node (node (lf 927837191354318982) (lf 175926223011888) (lf 9076870067985174806694) (lf 3490139)) (node (lf 10404368998033204142098) (lf 6241787981) (lf 62129856897071) (lf 1409176)) (node (lf 55528088969251) (lf 6375923735) (lf 2072701) (lf 55528088969251)) (node (lf 16040452267) (lf 6510338139) (lf 3227925) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 483379) (lf 141302345474209) (lf 3326251)) (node (lf 1543675923) (lf 97926681079912863791333380) (lf 136905372803273) (lf 3539303)) (node (lf 121506840682651) (lf 53331750395977) (lf 9445818464107210014928) (lf 109962437656616)) (node (lf 783718705347707014) (lf 104576584825608357357961242) (lf 1153061708850118846) (lf 783718705347707014))) (node (node (lf 188423) (lf 2040001) (lf 15772475619) (lf 3522881)) (node (lf 86321931657349) (lf 1646665) (lf 68727060930667) (lf 3539315)) (node (lf 12819095707) (lf 696403) (lf 13651140117477859147826) (lf 2031695)) (node (lf 129204361732267) (lf 68725987057741) (lf 9482770506747171700928) (lf 129204361732267))) (node (node (lf 95117487743109) (lf 68723570860061) (lf 1062977070777794724) (lf 3244369)) (node (lf 10805780631) (lf 8560262142083443769480) (lf 139104396091565) (lf 3473791)) (node (lf 123705863905425) (lf 102762974726246480931749908) (lf 17249018073) (lf 123705863905425)) (node (lf 1062946280693907596) (lf 139103322218701) (lf 3178761) (lf 1062946280693907596))) (node (node (lf 5435957257) (lf 1441187618913386528) (lf 57731273498665) (lf 3408225)) (node (lf 102814874558611) (lf 14832771277) (lf 110620845065368920025317422) (lf 1597592)) (node (lf 125905692565667) (lf 1777753) (lf 14020088513050675216444) (lf 125905692565667)) (node (lf 1450033) (lf 6510338079) (lf 3326235) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 1466531) (lf 9445746397716005126304) (lf 3473719)) (node (lf 10403111059) (lf 125907571875973) (lf 9150666052578913616040) (lf 3309935)) (node (lf 990879889489084564) (lf 53331750363153) (lf 9445818464106941382832) (lf 16644374568)) (node (lf 22542605918217) (lf 14967070875) (lf 141304359002353) (lf 22542605918217))) (node (node (lf 1237127) (lf 136352328122520) (lf 1876069) (lf 3211591)) (node (lf 117108257235077) (lf 48933703852041) (lf 68727060930637) (lf 3219847)) (node (lf 1318945) (lf 6107586579) (lf 1859795) (lf 126459138850916)) (node (lf 102816082649251) (lf 68725718556701) (lf 3187075) (lf 102816082649251))) (node (node (lf 112711552835717) (lf 140200686117051) (lf 13208337187768711561254) (lf 3424597)) (node (lf 14563877013) (lf 1679555) (lf 130307497500845) (lf 1245319)) (node (lf 3422904355) (lf 117112149942421) (lf 8389615723) (lf 3422904355)) (node (lf 7449485359) (lf 121510330736797) (lf 3162383) (lf 7449485359))) (node (node (lf 9731940489) (lf 1614019) (lf 62129454227497) (lf 3539297)) (node (lf 120409073868947) (lf 15906611405) (lf 140203907735783) (lf 14228324436)) (node (lf 15369347237) (lf 53332287332425) (lf 140754468831452) (lf 15369347237)) (node (lf 62126769446953) (lf 140202833862875) (lf 3178785) (lf 62126769446953)))) (node (node (node (lf 4630618117) (lf 1466533) (lf 6913040483) (lf 3391803)) (node (lf 46731190509587) (lf 8412634141899923931268) (lf 7449960547) (lf 3441009)) (node (lf 2214846487) (lf 101553901283135817486237712) (lf 958547) (lf 16644571200)) (node (lf 10920940892388331929636) (lf 53332555817045) (lf 141304358904033) (lf 10920940892388331929636))) (node (node (lf 40134925950981) (lf 105015911211163) (lf 107598678076773038304280612) (lf 3457353)) (node (lf 14295474325) (lf 114912455614661) (lf 139104396091627) (lf 3441021)) (node (lf 53328528777233) (lf 981901281160872082) (lf 8389566565) (lf 131956831289446)) (node (lf 97318390292621) (lf 139103322218715) (lf 3260675) (lf 97318390292621))) (node (node (lf 9961593105864873607174) (lf 864796144299262110) (lf 9076870068535266394278) (lf 3408215)) (node (lf 1269787) (lf 1925339) (lf 62129856929895) (lf 2031623)) (node (lf 11476983971) (lf 972894631594852500) (lf 8523833435) (lf 11476983971)) (node (lf 12819243183) (lf 8265136760400524181660) (lf 3293455) (lf 12819243183))) (node (node (lf 10805715081) (lf 1613893) (lf 136904835916005) (lf 3457381)) (node (lf 1286173) (lf 647239) (lf 8855513644349823500462) (lf 16107372656)) (node (lf 2751782947) (lf 119311307448473) (lf 2089087) (lf 2751782947)) (node (lf 132503030849709) (lf 1843297) (lf 3457315) (lf 132503030849709))))) (node (node (node (node (lf 1335429) (lf 132504104607889) (lf 12986944728738332016672) (lf 3522857)) (node (lf 14027202705) (lf 46734412128261) (lf 136905372803301) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 1827023) (lf 13577312605488242360368) (lf 125354795368476)) (node (lf 6912598055) (lf 1117015867454554312) (lf 141304358887615) (lf 6912598055))) (node (node (lf 13221666949) (lf 20804157462) (lf 15504023779) (lf 3440961)) (node (lf 117108257235091) (lf 927851487757353094) (lf 1071986469458690218) (lf 3359091)) (node (lf 10805829787) (lf 132505178546321) (lf 811091) (lf 126457259802696)) (node (lf 1400875) (lf 53332555767885) (lf 141304224686305) (lf 1400875))) (node (node (lf 6198790635083801870468) (lf 855786745484361882) (lf 1062977070778040484) (lf 3260747)) (node (lf 87421443301523) (lf 7969930299079227113608) (lf 139104396091621) (lf 3383707)) (node (lf 123705863954585) (lf 102762089264516544363790356) (lf 17114783975) (lf 16913465468)) (node (lf 130303739076749) (lf 123709890928845) (lf 3482023) (lf 130303739076749))) (node (node (lf 1187857) (lf 175926223011872) (lf 1908841) (lf 3277149)) (node (lf 10404369013426501148690) (lf 7315529805) (lf 69826572574767) (lf 12483493946)) (node (lf 55528088969221) (lf 1540282755513466950) (lf 68727731888189) (lf 55528088969221)) (node (lf 12819226791) (lf 69825498701915) (lf 3277077) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 417827) (lf 9445746397716005191888) (lf 3359031)) (node (lf 1812127763) (lf 117111747322053) (lf 9150666052579048063144) (lf 3178861)) (node (lf 121506572230805) (lf 62128917192781) (lf 9445818464107210014896) (lf 125355600674856)) (node (lf 1035923583082487942) (lf 14967087323) (lf 1153061708849987774) (lf 1035923583082487942))) (node (node (lf 319495) (lf 1384601) (lf 15504007331) (lf 3547567)) (node (lf 10537345173) (lf 44535120453701) (lf 68726792478821) (lf 3252619)) (node (lf 14966579355) (lf 6107603027) (lf 2023651) (lf 2031823)) (node (lf 102815948431523) (lf 68725987057693) (lf 9482770504547611443392) (lf 102815948431523))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 1892455) (lf 3342673)) (node (lf 14563877015) (lf 8560262142083443753096) (lf 132507057627309) (lf 3506559)) (node (lf 7084274890716363292816) (lf 102762974726248130400518164) (lf 16712016089) (lf 7084274890716363292816)) (node (lf 1062944631225090188) (lf 123709890863261) (lf 3227913) (lf 1062944631225090188))) (node (node (lf 5436088337) (lf 565315) (lf 62129454243881) (lf 3440993)) (node (lf 120407060603027) (lf 14832738501) (lf 110621361578709332567638062) (lf 13423018056)) (node (lf 15369281699) (lf 6510288981) (lf 14020088513050138345532) (lf 15369281699)) (node (lf 35737416622121) (lf 69825498701855) (lf 3391773) (lf 35737416622121)))) (node (node (node (lf 1089541) (lf 1466515) (lf 9445746397715736690848) (lf 3506487)) (node (lf 14161240211) (lf 125908377247941) (lf 1925227) (lf 3342703)) (node (lf 990879889489084556) (lf 62127843385361) (lf 9445818463007429755056) (lf 15302230116)) (node (lf 26940786663433) (lf 14698569883) (lf 141304359002337) (lf 26940786663433))) (node (node (lf 1368199) (lf 1531963) (lf 59930430971973) (lf 3342663)) (node (lf 14295441557) (lf 99135754527523827993837576) (lf 68726792429645) (lf 3375485)) (node (lf 35736342749213) (lf 14698586323) (lf 1859763) (lf 131956697071716)) (node (lf 129205167055019) (lf 68725718491165) (lf 3195139) (lf 129205167055019))) (node (node (lf 112711552966797) (lf 140200686117039) (lf 13208364209916567142438) (lf 3473749)) (node (lf 14563942553) (lf 1794253) (lf 139104127393965) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 121510599237829) (lf 8389615707) (lf 87650737709102135901454371)) (node (lf 7449468967) (lf 139103053717661) (lf 3211535) (lf 7449468967))) (node (node (lf 10805715085) (lf 1630403) (lf 57731139051561) (lf 3375461)) (node (lf 837756402579759250) (lf 14832738445) (lf 140203907735727) (lf 15033630816)) (node (lf 125905692565637) (lf 136904298930389) (lf 17181941996) (lf 125905692565637)) (node (lf 62126769446929) (lf 140202833862815) (lf 3244321) (lf 62126769446929)))) (node (node (node (lf 4630683653) (lf 1466517) (lf 7181475939) (lf 3440955)) (node (lf 46731190509573) (lf 8412670172895966150788) (lf 7449960491) (lf 3457393)) (node (lf 6375612447) (lf 101553901350691461298487312) (lf 958515) (lf 15302418532)) (node (lf 89464347790445215167578120) (lf 68725987057755) (lf 141304358904001) (lf 89464347790445215167578120))) (node (node (lf 40134926016521) (lf 104466155454634) (lf 107598678058756990325784612) (lf 3490121)) (node (lf 14295408773) (lf 128106595147973) (lf 132507057873069) (lf 3473789)) (node (lf 53330676293661) (lf 1744981) (lf 8389566549) (lf 16644882534)) (node (lf 95119232770189) (lf 123709890977949) (lf 3285391) (lf 95119232770189))) (node (node (lf 1302673) (lf 1144019871287591070) (lf 8781695141208057757862) (lf 3424599)) (node (lf 32437673631771) (lf 1053962173398220994) (lf 69826572574827) (lf 2031751)) (node (lf 15235113123) (lf 990909030104334484) (lf 8523833403) (lf 15235113123)) (node (lf 16040468655) (lf 9298167940976811278492) (lf 3326223) (lf 16040468655))) (node (node (lf 11879456905) (lf 46734412161093) (lf 128108608659657) (lf 3506533)) (node (lf 33537319477275) (lf 778319) (lf 9372026984762365821102) (lf 2031768)) (node (lf 3154452519) (lf 136903762026649) (lf 69827243663455) (lf 3154452519)) (node (lf 132504104607919) (lf 53332555735073) (lf 3375401) (lf 132504104607919))))))
set_option maxRecDepth 524288 in
private def p2087302 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x181e31786068bab1ac42ea40918d62024230ec6b10c75170e35d85c28bfb1aec30e438d8ce60e322fdc6730cc517ce339863e82af1a840ab45e38d421a7a2f0c6a10d111776350863c824b1b1c092452d8d5614b22ecc6ad0a591756354852c871b19941c641578bfa055a2e1c5fb02ad04962f981248123178c04840738bc201ca02ec5dd00b917062ea805c8b7b176402e40018b82000228ec5bd000113fe2e18000855f0dcc15743038606210a27ec5410ff90b4e18082d2884b09cc21242eb84f61e7a165c2cb05d50d0e28e834289df15043ff435584ea0d52276c2150f750fee1068226863f0c04277431d85f60c72146c26f05190c6e18084ec851709bc145404180560102152c03105490a6e17d831a84ef0bec18f418f84ee1eca065c2750535011e0198046806b00d406540c9806a032201bc037031d0c2618484fc831b00dc0c6433d84f20cf214ec27505390c1e18484fe821709ec08542ab860e0fea154c27705550a9e13b82a6821f09dc1544093821e024a435c41d08a5206e40d856c8bb7176c02e45b78b6e0002434c281056d219e0d881ca90cb0f8c2c8461b8d8e186a2f8c0830be1218e21581608ed31b1c3b44763840a07f40324643835e08fa306c0450ec50b4e16984ed0c861ad4348425383520b4c129860c90c30bd417b81cc903320642b6485f836608fa42ec4c90899216e36381a70c3608e242cc3f307e21e4242bc343068917d62fa805c855f100415783668beb175435985f490ab154c2b6485382f608922edc6930bb5214627a858c909f0e4c1204763864e1d8a423c04f0225210e4218846853f09d414f484d890613d428a484b89e612fc28943438a4e0d0c21f484984fa026c1a648478a2a145c17a84a105bd211617782ed0589210e13a827705890c0e18483030a2921062b68523068920fe1898508907b109c418483b82d206bc0e44839835e058241bc0ed022920d62a985829067013c0a4811a8b671acc2d980008c671abc31945cf8d5e173a418c54709ea116a417c547085e14ea416c5d30bfd20ae17b8058905315641d7856c8c93192416947d78a3e1f5a413c2130445209620e846d0fe2200c21e482387ae0d6a410c35d103f14e41114425884610943aa481d8a7e0ea41a4481b8a460d223f9c24b0fe52006140880090331f641a447838ad61e0c2844817854611523d8c43b0cfb1ec433e48158a7a12c42b545d78bae0172409c12f01f5204631386130fe9181624285508b8f171c30246038d62180a407c17504452036179844a90171e24204480984d6041e0838602900f0c4c20446458c8a0b4a402c1a70471200e33c86009003107421d47ff850211cc22147fd887e149c1a547fb86ea0a041a346678702191e24585508b7f199c16985bf0c8d1fe60bf82248fef15c4290843c8feb060c11247f38ab215ac3ae826486ab0d5414d47f188da060c0ce47ed87821fb232dc6c70cb5024e049839301f11fbe04180648fdb0cdc1af47eb884e0a4423f84488edf1dbc30d47e9866e0d62320c4330d6d07fe10381ff00c916d61938064830f16d432082d2830b089c11280c3030e061407047e783ee0c6428447e584820e542c847e38aa615aa3f0c4e308de1d4a3efc32d06d11f762af82388fb714942c147d98d7a195635886548faf14942b647d5852211123e9c42b088d1f4632182d28f9f083411d47cd8b2615e23e5c25904b601923e4c17b02c117160d7824484a71714324425184a2094a3e3c3eb0b051efe120824502561efa0fcc1f900c91f1624685508f8714d41ad47938efa1ada341c7930d051f060d781ca8f7f078c03247bd884e11123ddc16b04451ee60ba84d3088d17be35d85ee8f6f183c22a47b58ab215b23d9c54505551ec635086be8f5f0a4422442cb84ea09dc16547ad8392072c17c805884a7094c03247ab8cfa1a8432b47a98d3614222f8c1dd025601922e5c5cb0be119e635d86788f4f13342bb47a5866e0d6a175c2cd05960bac14f479f8a6a10ac3cf835c8bd31ad42f447a381561e723d0c4d30aed0e161c2837d0e611e7e05380148f3b0ce404c467b8d6219ea3cdc233045e1c523b8c5190ee209923ccc54508fa15423cbc77d0cd51e5621985fe8f271b1c34c479180ba0b4c2eb86b50c851e3e1eb85788f1b1d74136478b88061e2631586718ce619c23c3c4030d731ae435d866c8f0b189413647838eb61a6a3c0c77d0d311dc62c086c58ee21b12343c6b10d0d18662e586188eff0eac09f84028efb1b1c362477b8d0e1ac4365477987ae15ea3bbc6cb0c271ac430947758d96197e358865e8ee70cdc29d47718d8e188a03dc4c9040a074403d85168d4f14b42b686a70edf1b1c35b476d814e0ce41ad476b876a15b23b4c6a70a591d9e05e82228bbf01742e285de8ecb0ebc2014763809e022232cc4870cb11d862648175088d1d5e3ab83488cb3132422345c98b9219623afc2670ebb18943adc6bb0d71183e33b85d38d8e1a0a2ddc62308671b1c307410b82b610ca083c6b10c4d0386000805d0b6e1ad42eb404b8216041c02580e10ba616e600085bb0b711d66350867c8c5b172c31647578c4a194e35d86528eab000416985b90d5e19122bac3c90ae91d4e0c18453069f14a41124347868e14741a74751830e1394229474f818a0fb43a6c3690a56089a3a5c29106b1) (q (ReplayFast.packedGroup 6 0x18c61d288ea851716cc318828a88f711ec3de489b88f6226a47ac3d9099615ea479c2a111bd23be17980ca8b6b213444c85b4907b11ec41e489989ea151c2c581330b1903ae07583988ae31d6c32983450a4615c23c9c7930b01214623488ee89371df444c430382fe05f407042cd8a861204231407d914a175a011c3810b520c9416282cd0046011c03e807f0936105c1c7830288c713d4428883108c610bc0f3818c8f2f160c3cb840291e312bc0b287548f031e042c048ef8f66138c3c048ed8a8616642a848eb8aae15b2474c62d04c91aa62a286a891cf07cc0a0826c87cb0fb41f2879091cb178432b47c586f61f12256c1f1095a1e442aa856a91c7139c26f87908f0f1e1c2b642b7856e19b23c1c4b108e61e0a157c671055e0d12468c48d11a1238618984068f770bbc14f46178c4e19bc34e86cb04d616143e381390282139c26f855d0f221eec35882e908010da630b86130bf61b2c1b448dd8ab6237246fc32d06cd23762ae879091b7050413548d9885a14ea35ac3c106b51ac618c86b48cc31ac421e44418a4e11021b4c3690a461f1a0f4c1e904b90656235841d032919763c4826a8c0b0c4c23c85068bbb15141bd8604856f194c1a441958cba198433c85dd0bc210fc15b819508a9235e196834906ce194c32e48d58f560d12469c1f504c920460fa881104c922fe45f85048d470eac1898375027e1a8a468c3810aa1233e215816f0f5d1a2e151868a919b168426385768b771fd42dd826a91970f242d185788d47102435185088e371c6c464c2330dcd231e25e8576918b14e41ad48c386fa0d72460c13904cd22fe2f1862883d3079c0f4858c8c870864321410f8b521544240848d021d22f62f0861491770f1c1918418917314942c048a5841e08442db468b88e21a2c29485270fea22941b3468b83061154346868b0c3217ec3fa852b06cd22de05b8826916b0a4422488b38a6a0d72458c5690aaa155c32448778f1a15ca15cc47105460adc15c827d06161114286841b09b611421a1c375075214fc2b686bd0cf6195435b828108ee1fec45488a7068a12dc257852b06620d0c324887702ce13fa457c54508c2116c456c1e9031922ae0ba885c91530a0423b843b0a4e0d122f6c42b0ec1126e2d4832507021062072c23b011e08e411d849b01ca17b432448a78a7e0cbc1d0889d0ad922962fd8616914702a411148a1842e08541aa489f8676085c29d489d8d7a19541a2489b884e1d8244cc3e31069225e0eb81d5033922562ac824d0ed51fe610687f8912713cc2c548918c8a10842dc488f83de0992446c6790ca60a240b384fc911708343fa45e98bd203922dfc32f06890ee62df83b89113048411d4887876212d42b448858842221223fc42708fe111a441c489019521d6441845c895712ac43a84b30c5d22160b2843c910705ec0b1819c8f7714243dd83190bad2206124813f04cd00660ce8019034521fe05480b9002913862db85b90bae1384322463385f60c04283428d8c660a3243ec27904f614ea43dc19d0872141243cc11f0b0521de0b2842106861da23ddc5090a0a0c3c3dd48758956110c142862e846b08d43714873838e15ea438c4d30af517562ea86ca895712ac20f843c90df137c255850490db10f40ce841b02f61172434c06300be08223c0c7810a092186260857a90bf136c22d4843863a061c32546a38ce21a8a401c42708fa111a183c45b08c207a418347ff8eea0d9a3fec4ff0fa30e741d386488f77137c31747b389c616023cfc18308da1c8a3cec1830e47107422a471f88ee0a0427e46ed890a117211ac2350dfd1ab600486ac8be70f9c1f78790846b08d42f946db82fe139c11287770b0117ce11686e8846b17cc13082348db302e405483548be717cc38046d7893e017434a831a8d8f107440b46bb8c261b2c31bc55f0f8d17ce37386f50af2164c381855f0b461bdc2f986130d961f1a2f9c5a10dfa07d42c987030abe168c37b86f10da61bac10687f507f608940bf817d0d761b44367862d0be617ec13581410272177c2de8637065a030c1b783eb0b720d9c1528479062600f414182ba8d77164c38185a30f8e1bda35ac30f0f21182e23b88688003000430581a88d67151430246b190060692129c77d0b01038e0be80e304a51abe3be87c68d5b004c00883548d5711f42138449088e0bc406546a989021542350c54709f2116a256c1f1095a1e4234fc4f9085a129a349c21b10be0042344c21b01da0902339c21b04320b6a332c045064e0222101c20310c20734179835e84070bd4178835e83f707ec10186648cd3086c3ce40c784360ce406380f301311996128806501d2090a31ec3930c7a198e10c82448c7f14e41af463d85b618ec10d824488bf117c29784628c7703d416d462184ea0d7a02cc02500b1005636a801486ab1b7c31d43058db6188217ec02706a90b7e36c82de831f0c140c742a9860a0aa2153c305054d043e182810e854b0bf413882a485bf1b5c16f401380260b7a004c00905bd004600882de802b1bb400a463b8e460052310c71f00290b6e16d801484f309e400a42d585aa005213ac275002909ee13d801489ff188427f45f98c4217e22f6c6210bd9174631085d080bb19a402e40018cd2000228ec6930a39179635785e48c5f1ad43e845b78d6a16da2e0c6b30b81) (ReplayFast.packedGroup 6 0x7cc134411784ca1d743f1409187b20f14009401987020a9a006c189001a251c2678090801b00340d781eb03f60062074c2530ced00660c4800d035e07ac321816d0be200640b481f9039e03a408b4019801a190c0f58189003205b42f881af0286056c0e782f5023602bc371416d835e20ec0e4815b028500660b680190c8505b60d781eb129100660c4800d035e07ac2f8801902d6073c17a80e1815e046a00cc019031206bc0f58839099e1bf200cc19103120b840e2800d000e17140d781eb02da08640a980fd0a0205ac0e481cf03da21a42548827047e091404d80af0e1e1f2c06e80670dd2064428084690df214f400c88250df5006637d8167083a14f40c180190c4618943138629086619e43ad86030bc61fd4114843b034618cc2848211005a0acc14540198306214420e826b0032184434286010fea08a43a984550ea20844016811d09ba09c439d401984d6060c20e853d0cf210ec13780190866174c3fa82290ea61d44108802d023a0c040704019883a14f433c843b04de1d6c132826b030621442ff8699034618cc282850900560acc26e84e5053618641a0828b08620ffc00c856707720cd42ec443191621744020428b84de14f414584ff003222c21a0c26f0a7a1494108856900320a2a14dc1830fea08a4108873c83b7076c01b4189801a001c2e2801303d606bc33180e903f2190c21882010432050c0b589430a8e003c485414382d606bc10c816103ce00da048c00d0312086400385c50402253200cc3a9076212c40fa847501221a0433d86070d3a068c00c834081230ea41d884b103ea11d429e85b3012224ac0d185ff0c0610cc34e82290a12047414d864f0bf2050a2d9c4750a7a059c14489408123024435283418a12193414d4091805618b430c826b069e10ec1a0864d0536142434e80910b661734020409184220244020811d0b9e17dc0a1464d8c9a173c02041899296062421781eb035e08644a7816b039205840ed8208929f252c030805f04be190a4a6c00f067a20ba4a5c1eb035e00340fdc1fb12911bb62a286ec833f075c0ea819e838b06bc0f581c5129305ac0e441c5800e00342e289470e6a07144a4411785ea045a4a4c827015e1c024a3c1af03d620e24a2c5b30b9920e60b581ce8403086439441eb83d6190a0c4c189107107e6006883b040207e23c1c16308791cf608e873a84a31ce43a084b10e8d05b60b68251039d1cde18987828e27154c3e3425189861c4a0f5c1af001a001c2e2821900ae013c00982510f9610c4331812d04be079c0f581c7094d1cd626b84c500251ca60b587668e271354009470f83ba1ca2234c4690e1e1cd423787368e1f11b423a873c88d31c3c38984690e21250e0d78219001a079c0e4872983f6097a392c72908ea11e439247298e6e11dc39449418962110a49fc593127b15dc17a857892771d24399859d0e811cee18085d700ba16dc34a801903ea0c7a339c73b0b321cda2e2c0f10ce617123a5c37b0e95095612a823e927305bc111493780ba1a52441c44b088e0bbc441493581e20902499c0a5029620da1cfc55311d61f8c2b684b7073e1e42498c3af027e0fac1b987968e8b0ed419683710e8917d62fa8142925f10740c1846d08aa1a3434386190d9624b63ed87f4907308642178169107124ae40481a291db13dc28748e384661c02278c1b3097e13c425344458a6a1112459c9190aa11f563ea829106fa22ca087c18f021d1abe1d4853f0aa615b435786b68c2f0fac30b44ad83ee12b233ec53d0cf9138618084e08957150425546b18602238a17dc2fb0d611e0e29e878287cb0bfc1f24303805e0c0a42cc2ff10b122a62a088a88be70bfc2f948418a7e210235cc24f0d7115c629f8570851709bc14544638a8e118a414c191046909361268828859b16641664023891a008a087c039021d229e2ab88a6910f14fc44348eb8a7a23aa400c46b1001095e2cf825691a316a446848a3890223b243fc217114511ee263847a8d5b02bc43f46a1885a1a82063c72f0d59029e05380c680b30bcc02c418f8072063a154c039055124a623781f50339249e30c85d8924b16843d348e5835608fa1a5c41d0a820cb4151837105021154472834a9247174c39149218366091248fc29106b9247626285768a0f1564283491b87760f1c00949198a86245e1198702922b1074235843c854f00e4153472388d61c8a489c31502821022488c315080d243e07681188d8f11ac363490d8502150421f436787d61f1c291836690331c1c05c881892170cf429d48018a82200235cc3af027e1ae2420c6530eb62102484c0ed0cd119f61ae835b04fa0e6c21d867d0add241e1ae835b05de0a7235cc4090d7215ba2b9c4a30a7515be2b985190add1a0e3418504920b13ac2c042b7827e0eac15b48518aa612c44284819860a02a438345d58abe18dc10685d48e8b14fc40c47438e86164c3a2490385e20a7a480c35b06b202ac13a425784ae23fe27b858c91fb14f4258841d08d210f215bc2b70805225629f88948c831bd41b786f68a0f083412587f50c8215b227ec28108e6141c34d86530cf213f247dc213048123e639784c109a21ab23f7c1270fdd132e39784cb097a1ab20f3c1e303ce0582406c2f91019219e25f886691ef0a4c41048eb8aaa12bc2b548918a4e10ea3dec41f1121))) (q (q (ReplayFast.packedGroup 6 0x6de2bc857b099616ba02dc3eb0e421cb402d86d10d9e18642fd86710e9e1d3406181b70446082c4508225098e005c1cd83030282100a157c6d10c321fd41b782af0b6d06de0ba871880b70fac31b85850e36136c10981fb098e088c1ec870d02de05e421484c1094e0d540db80ed0d12097c42b805f00b6044a172c2230e320ade276817306a90ac64068718833f059c26e40ad815a0cd2009c2b706fe1ccc15b837f00261c7209ec1830d8d004e15b837f0e2a004c15b833f06fa0dfc382813d0e561f643a3413d856e0dfc1be8013067e1c14395836d07d61a2c39f836d027e0fac456872d0e421b7423d873908ee0d4431186270c5610cc32d877d0c0619c43a783670f8e1f6c2c2813d080e0b942e782b111ba059c0cf43518e821594440871b0e320ee410983510b6614bc27848ad83ea1974470447b898e0d5c23d85b2856f08cc15b87328a3307cc09d826a856f0adc119871c856f0adc1198714856f08cc15b43878a7e0be612782f883f304e40fc42f98ebe215215bc01306da1cb439087310e160eac09f83eb065a1cdc3cb866b0cea146429284330cb618b415b874f04d6027c0f985ce8163214c22e402d805a00bc1144013870e0dfc399838706fe1c741c3837f00261c541bf80b106fa0db41f5872d0e421b7439587470d161c4c39f86d10d921b3c31686190eb617ec3a7871905be1ce43f682f90e351fb629e824b0ff209940f9839e85f302c41bf8213104e05cc06b818885bf07ec44d871b0e82092c4694013870e0f5c058837d06fe035c2bd811b0f1e131c17c85af097a1ff43f6835f0022004c16f800904f11ff6012829c883f107c3fe40078a8a11f4003480d90761c3421684c509e2203242bc12b04bd1fee140865310721fec1a2816502ce0cc4411c51d0bce02823bac73f08e21caa1c3c233070e1cca31ac0f1116117fe230845b02b222b22b3c2130a750e1e1198386887b195c2908566800f109c4578461000e056435543878e3a1c541c3843d01ae03541b6872d0e420e142ff820b0426228438d80170eea18dc06286d10c5a18642e781f311b517fe36e87210e5a0ab422780fd10461ce448887190d760624152c71b041a0a920c4c00d06aa062411142a5865a0fac31b85d50da21b24367841f0ca617ec42882a50c3217fc31a83a710ad0626076818902251aee0b982228bff0cb42db8289068916de112822702fa030c2db851d0c6a179c15280a111ad173e112822701860c0a26ec289087d10f639f871d0e2a10f410582130e361aec3fa443d8e2a0e1c498843d055a0fac06a872d0dba0e1439c891108da10740c1892b0bfe188c33b88c1111e099c111814102c616f40d0843f0b9e0a24020443d870e0fac06a836d070a1ce4488832d125617fc328866b0cee1adc21e87470aa60ea42b48403068a098c21c87f0887b1074236822302c61fc421e826309521374201493181aa208a496c623125710cc3be892c92232444398491b82f205bc1aa4823901e1c623eac90700520d723a8c36f0e6114b6058882282af055c296473786de1dfa244c1f50e6d0dae24487d486670ccc046836a8c431784296457f84f218820a2c1450ea1114e290857f08a506562a0819491ab107414088d5087d24462a08738832b0a040ca490b8b9a0742382c70b06fe1c12397c26504ce07cc2fa44c78af615e426385ae806700cc3974847801603b4423806491630f1408a48978ce2201a09ec13d1221222609b813b0b79215e1ce862e90a30fac46f435187820f4c1a888d90a760b7c0048013002209ea41dc5790af613342d74839850219e432988570ff511ee23d84c1101b16bc2bb47ef8272100a3efc0a501660d523ecc55312611dd61f586370eea1f7a083c2d3111e041c44b42af865a1b2436786530bf60aba3e5c8810d8b1b1431b40e5911203923dfc0ab017e21f23dbc3d30ec7002400987628f570c9c426478d853205de0bb844a899f1c6426784bf018d135626a84c3018d1d8e008801483e307c41324751829201923a5c48711651cf605680a306a91cee21d87ab0699183610281490c19021e28680870a1d1cd63c4826c8e5f0114032472783ea1812388c4f9085a1192387c4c5018d1c361e283d9018d04a608a8119025201dc0a8429785320a5c16f86f38022004c13a4699885614ea349c579127a0f04063466389ea120c286464f85260d82326c4f508b91116222870d08d61c42222c47708da1c9a129c291088a1d2a048c25301210036129800c8c67094c39a45f984a6246a0e2c253038917de12987ee8b6b094c2da400984a60022008c253002117c612986928027094c00945d984a617c22e8c2530f951736129876283ff094c0ff45c584a61efa032c25300c9086610c882e81f7044c08d839301f50d661ac802706b516ce1e083d3018d159e3ac843a89ff10b427844e58952200a26ec39b0af511a6012880d019510c623a843c87ff15e41e683bd123a031a172c40305ca101a1dcc7470e321d04266857a86d30fac1b443b78f1a15ba1a0c0b9066b014c08c42e1850a10ea159c4b5076e15ba14dc16f02f20ce413c428b865a0fac15b42718a7e0a0425883450fb215a2137c15d0319094e39782330de507ee0ba882683f305042ef41eb837e044a0c4c1bf048905b60c1822882d30834112415b883a0a8c3db88008287) (ReplayFast.packedGroup 6 0x15f413082eb0dfe0ea429f85650022058c130857d05d60cfc11886e304be0234370866d0eb62154372824b119200343568826858b1c640d9870a853f09842be83ee802315f4130833f07de08c4008405b8a82016a11ac80f0a6e1d82008c2eb0dc60bac008870107de023433581f98efa1c4a046c2eb0e02190429f825f0dc20ea436986eb0de20bec1f5832d0d5e1c4c201824b0da21b2436781410dca232430c86530bf600341a2881d0e9a1ab400f808d03f6173c17f86f883ef020437e41b3801a1b620bdc00d0d5905460fb8319101609aa02dc4771071004617580110dfa0fbc20f86410dee1bac46686f90a820ee4370813f07d6016a008c2eb07de08c4371864105d61bdc1f7801107561b841cd85010da61bac37881f502a2026c35680b902f61be423a81b30dde043437d8545085e1214214830708b612842bd41b383ea0c4c27e84e709be1f440fc83eb115905ee10a886102de10ac08686fb0a8a200c35584d10ec614ec1f5832d066a0e5c0bd815d048a06ca0a8c2eb0dee00441d586e1073606442b286e502a208d2008c2eb0c820042040c10d0df500461f782eb083e00441f782eb0dee011c37c854108ea1bc437586d3013607d419686170caa0d22023c2eb0dee011c0c8809b0a02043437d847d06a2109c150844904fa0d1c328865b10a1011e175840480230fbc17586f7080e107c37c847503ea064408686fb0022088c29b8213042a23242af8047095215dc2a58429115d011e2a2847503ea11043c086ef09b61214214845a8023043437d86f908ea07d40c886d30dd6004425484b30dca05cc17c86ef085212142bb857b0a9a2114165829f008e020416242f988ea150441c86250cda1a6c364807105f60be435887268023043437d85450df211d40fa81910a821b942768173002a1104377842908a612142ff80110836232419685d488a715140c8854b0a9a0b2c2ff803b08361982220c541062620e43d44011801615dc2bc893d0382131431e801088531b4c37586f10542214432f8616880f0fbc1758407083f08c4371440787de0bac202810d0df6200c26986e4880b05d437243ef85d61bfa1c3c3b5070d0f661ec83c50ec50ee62d088f50af215dc1e283b887cf10a422343b9897a1d8a121c3d909ae15ea0a8c57b09ae13143b180f10c6a046402781c302a204ac12142f98aba0f9c2c142eb84660be43a4429b85221fac14d835c816b02d417543a7830624a21cfc03f06050a1e143809f069906164528184873b10743104369866e1ad21b3c1ed04c90c4633d865508820d1217fc52b041e0d241a2828910450bee1f787ee80e30504135807108110be6117801284c70c0417f8584822f14f40fa84b1022d004e1198012821b098c086401380261cca16fc7d70fe9004e11980130e3906ce15288c881f3154c283856d06361e4a060c53d073d006e11f80f90489004e119801b002606cc38a87470e260fac36886c90c5a18643ad80c10e160ade09f824f04cd030638c80b70dba1c8439680c10e7e0b7c39c82010e36092c46087ec840302dc45b820102e60d5419c835b036f0f541e180c28183060c3fa816d054a082c060871b0ece1ca40b9890906a906ce38a801b00260fac15b870b027e1f2c38d81b3125a0adc385813f016e0fac36e87210e5a06cc311862b086619c40db877d073616cc3e385850fb6101424b855d044e0894062817f05f106de0db835a85f30bec18d82d30d2e0c442ef41b384d61c640f681f5107606cc2668740856f14b41eb81b7866e06da12fc13f075e0be20d9c5b3016e22dc10981b3056e05cc11f81cd014e20ac030825e86a311f421385450bfe0c1c2608802866b12142a286ed08c2136c15087ff0b090c5635888dd0b010ac62c285830aba1ac2157c375100d03e609680f884c7098c15785250fe90abe271846f0f66098c3bd8752854b157c0b487770b05098e30986cb0c2a17840c1846f08a61eca0c4c2a7000d043627185850da21b3430c85e10fc1030e10d80ed1242004200dc23300361c72039c18310d5006e00d8714804322e4112401b803604fc390873100421ce448883eb06de016e02d80730cb901f60b587c080e707d40f783ab027e1dfc3cb866b0cda148c2ad855d0efa24ac3298585068a0a141694021803604fc39883ab070e1d1c010862b0ce2016e1f58736804304fc440826b0e361c640fa81fb02ea134c3a084c701661f7c215888280371c2c38a80af00361cc4010872d0e421d1c39c891107d60dbc196855307521abc38987970da21b2436781390282098c30c86070ca61d6c2fd881d068a15a43a6808d003e10e421b8303033900863a386af04961c6c0fd871880371cc4057872d0e421b741f5836f065a016c39c891100421b4436786190bf61d34061801b0416084c45082250e36005c0be85d5083e0aba00dc36f07d6008436886190d9e17ec3a680c30e9e1b342f086c90cf2181c3be80af00b61ce436e87210e5a088c0b1807d0e7e006c38c880d0549006e33c865308ee0a043fd871f087e110c1d3839d09320d3c31786490f7a05fc2eb81f9007a006c0f9831500e501f6236841d0fea1d4c27587f1033e07cc03e4021815e0dbc00986370e36084c111810d05620da406080db0042062438c42b18c6e1c6c1f587db0fea0ac439f410d8dbe05242e280f1021a)) (q (ReplayFast.packedGroup 6 0x188c3be85830b02002c106861b0472127c11d843307f6023c0b4817d0c4a1b6c39086dd035218241b1888d0b7100ee00586ff01fe18a42f186270c0618942f786230efa10cc13b8719004200ec09b8103018900ee00580110a0200ac07e83150e7211d41ff81f504261c8413180490136027404f822302c60a7c0ce81a5060600ec01f806d00ce1cac2848121070612a404a857b081a036a024c00b0022140401580fd062a1ce423a81f5045e098408080670276048406e8049020a0e6c2bd84a909ae131428480c706160c5c07a83950e560a7c1c1882701a21042024c501009201ac0348509034a12a40b1857b104e0744434809282430ffc10986df11f609142e281af03561f7c03282230262058c0e081a50af600ec20580da80431df421984e702fe0082080c4750e421b740808166818b0fcc062812482071df4219812302421f6c113410187460ecc0c240ff862203f400885010056002c19f86ff0dba1c84396871904ee07d428c826b01fe0404081831512221ce423a827f0da21b2436786cd0c32181c32986790bc621bc17f832f02fe139c112819d0a0a14ac21c834c865f04dc19a88dd0f220cbc1c642ff850a12cc17f433587e20cd43c8427f80160044280802b01fa1bfc18a873908ea0cfc48881f504fe05fc27385810a4a148c11286110c2a194c2e385e310f60d3213fc00b0022140401580fd0dfe0c5439c8475067e244409b87210dba059c30886530cf209fc1f88185066b0a14196834c862b084c4078871014a1f7c1de82b1835e006a0b3c7210dba15040b3858305621484291828509661cea0b3c72d0e421b741f885410bae061414284b3065a0d3432b8759095610ec0b385290b9d0c46005826503ea09de13b8714860f07d4474415182820542182c37506090bce23582f2830b098c18a402d805a0612182c54110710bce2a088d485c31504188427384e61ef20adc46b02b50b4e2d38306833f15040cf407388da01ca129c48b04a50aee2a38710821f085439440198032043a145c2f30ff909be0f0826e8507149c1a6427f8b060ac429084b305c100ae015800b04ef08bc37f402b80161d1c005802b0e8107ce19a858281cb099412581f28057002c38a81f50056002c07281b38496093c0f940e580161cb439085530a7e099431186250866186c3ad81c5110e1f8c42a81f307420392015c53f001600441fe872d0e72094437f8475022e092c12787190e361c2c0d9814b001a00ac1cd89330487046c029835483e71c6438d82c503f5002e118800a831f08cc37d418984661b92005c00b046600442d185770af224f41de8763098a1b92005c00b11c503a631183348017002c1a540238702043c011408182e6209a005c011010216a419f800b01d21514333818881d302040058011055208cc0c7802301d1063e243824b049e1b9446486e103f617b435640e98aa600441fe86fb0da61bc4377818308e20a8c1b8868b07e203a419a8623020f10cc2e9834f08a903a615181c50516090c35b828304fe02742e9842508a9002e040800b090215142a980110b52140411988d10aa21be437782a706da0a0414586e10dca03a412583c481d311dc29f82810dca1b8437886eb0da6113c2a9801107fa229c0d187e311d612dc0c3864b01d21b9c0c986230c72099419a81f3054a09dc0cb82ba81d3113c109800d0d5a22bc111841b02c610fc08380e880170204008800b11a208cc0c7802280170044169824b049e232400584450466084c29f86fb0dde1b94370841d03060a0400686ad0446058c21f86770ba61b1a169c2330aa600441fe86fb0da61bc437c86ef08da0c6414082a304ca099c447828b125e07cc08f85f48103238c040834683471adc361877d0c5a0cd441a4193841a154c219861b0efa1fe411d8581106a0e2c16940c38aa615ac3f986b70d7a10cc33d81690326110a005c2130e0e1c5c0068819104e05cc005830481030d2c29f8081002208cc1dc406f81da030c08a402b8aa615a40fa878109ce1adc36186bf0efa18b430385e304d6142443c806f0bea00ac01781a287730ee4125824f0dca1b841e2c8c904260034356882702e6002c00a43b983ea154c2a282650c461894313877d0eb6180c2c087e309b612a425885030df211f4213887510050206040834b84661b8a040c081068f08cc37e400b80160d1a040c23301010d1e07680c3121e045402785c481870efc1e780c2866b223c133811f0e5d0c6631184330ba624ac0b683650f390c1e2bc83bd099615da17fc89106990a2e196837105150bee38c829f82e605ac1aa428b8a7e0ed444e81c48487093c3a241438276050a0e2c53f049e1daa0d8c3a10ad904a6235834a81cb083407283fa811b05bc3e940118afa098400882eb0ded011e0768129121e026402b833b0185004614f82610afa0bac11886e3011a1c040088163067e011c37083b90dfa07d40e288c90362088c10b82150d8a005413581350dca20a41218053078a03ec3b18869098a07420d8c70102c60cfc35686e51052024608883c5012218cc0d881ce838b09842be82eb011a011c370801102c6084c11186ad038a1b92023c0470f962322023c2610afa0bac118808d0e0200440b1833f0426088c17c86fd0c82026c1d582610afa0bac371808d0e02011c37c854105150be649286e4811b) (ReplayFast.packedGroup 6 0x135438c406b81721aea034c53f0aae06c202ec05d04e610fc478843a8007000c0298173121500b6380802d049e092c37086e502f61b9a02ec3a10b7d016621587be808f15341ad40398866222a01ac2130ecd00c620d8782805f02ec08d402986b22402011c03501b500763d780b5116900660148274802700f41cf40018afa098400080190e621bfc05b822f0f36004c175801d0e8200bc3a380230e721cc405b8261002615f4175801d0e8200bc3a3803107360eec1e380c709760dac3958719113607ec39f87750e36060c28381690a3618542f0881680631cc405b876d06b6246c40f402f86d2169c2658574804715f4130800100321bfc1758731045e004c38c80230e16052c1e5810f0eda00ea011c00100321bfc3cd87190a7a154c3988261045e004c00e80b70e42093c01186230c4a1d6c475856d0ad60e6c174876d06b60a7c19588b70e36083401081928047093c29e85530002006439886ff0f3609841178013003a15f4175872d0dba099c0a1888f026e017434a802307360eec1e38855018e1adc24b84330ba61df441a8581063605b41b2879e8047093c1338137111e050c13287190a7a154c05b872d0dba1c843b6835b06c20a7c195827d116e1c6c10680230ad6030c35b819908660d3c3b4402380ba1a54127853d096e12bc3c883a501f1008620e89270fe900762be826105d602dc00e873900421d1c1b483c911f215ea010c10d0e7e1b7c05b829b0e5611e40fa85010afa098417585650b5a008438580e502960f2c311849b0825008613085010afa15942d6855303ea1cb4390824f04ca188c31286290866186c3be80210eb6178c41a858107c6137c01184b50e3207ec38d820d02d208e4071823a804715bc284839b0616103a00ec57d04c20bac05b801d0e8e0f243b6835b0a720b9200ec1170496093c38c871b04021c2a00cc2330dea00643808023003a233437e401d804608cc00e86f700321c0411886e30afa140401881f70a8a11f41a88427007200bc14d82a6805f0044110821f011a1ebc22484d105fa14ea011c23300321c0401182f90df9008e1198023003a1bdc00c870104621b8c28081f700620da401786e107ae0d6c1b087c30a720ce42bd876705e200a43b18015053a12840ac86ec805f08cc00c87010046007437b803106d208c4371850103ee15140fa813f04d6188c30d86e509da00bc1ad835d07a61d8c46c84c50416085c109821d002a1b9c01282490abe08e40d381ce805f14e419c802f044500c611982310dc60db42a6837b0dde0fac456813f0f1e1b82011c23300321c0411886e30022087c01186fd0b4215e41e983c1118e1d8a011c50103ee151421786e50a760cdc1a986330af50076119801911961c0200cc23304621b8c00c86f7003a1be4011802d00621bf424382350dc900c637b81f504ca07e43114023846608c437180bd04421b8412783af04be0adc28f86230c4a10cc3ad87f50ade139437d401d8dee098429e825f0dca1b8405e810f003a092c3738213104e05cc00a81b7008d007637886eb0da61c4c36886c90c5a1d6c47388c1111e030200cc23304621b8c1bb8019004600b400e86fd0b52121c2a8852f0ec21b9200ec501003a109c0fb402d84961b9c0fd86e4804708cc11886e3017a004411086e10856093c00e86fd0cb21b9200ec50103ea099400e81f70c46147c3b8854508fa10cc26d80b080330ddc11982310dc61be429e86e50032007437e80230b521aa437d802d0a720ce4111816b005f05cc00a402d8df214f41ad87d50736209c28386e6803b14041dc81f6803308cc11886e30df21b941bb8553017a02fc00882210dc2093c08b86fd0032008c2d486ef08ee007431183190efa1bec2c08545090210bc42f401d84ce099409a81ed1176219c14e87630bf21fa2009c57d06f2004a008c0bf01560052005c031005e1152000c00b00021d04008801d05a61d1a00ec00b0e5a1c8436e86ff00021d0400883fd0a7e154c00e871b041a092c3cd802d0e1601640d180af02961cfc2b6839b07621c6444d81150e720374475823b032617f431186c903e500b6016824b041a154c0008387038a04dc09d86b70d8610cc30d877d0c5a05a43ee858104ca074c36b4059841a060c3fa82a5086603a200ec00b0e5a1c8436e86ff00021d04008823700b21cfc00e870b015e052c38c84ff001a01bc01d83cf077e031a02cc00b0dfe1e6c39687210dba0044016870b015e052c38c806f00b100b62a9853f070e0ed40e2813702761adc35e84330efa24ac32a8581120a13a4016401d8aa614fc000824f070e0ed40e2813702761adc36186bd0efa18b42e586550b0209940ea85db00ba175c2f5869506360b4424e832d0d4e084445280e7013e0d3400e8108805b175c196802d050e216202cc29f104d012612483ab027e09a43c482ae805700cc163400180021404015800b00221bfc385814b07a21c64057811b09da00ec439887e80771cf412140018002002c13b400180761c6c124855f0016083439086dd03ea1b6c13286230866186c3be816907f608e411d858102fa023c24f8049013e0002024c00b00761c6c2af8501049207d41328623041a186c11c81a7021a00ac02c84750091016639f80fd0e72109c38c817509a6112c0e781cb00f20162024c03b0e36157c12481f504ca)))) (q (q (ReplayFast.packedGroup 6 0xbbc1f0443d854a0d8c234844a8873092c106881088630b5c16e84d8885f0ef42bc442d890e01ea214c38f0555104e1e2851284030804312417b82f61cc21a9c60306a5103e1c082a687df0f4447283ee87ff0c241ff43fd816e13b20c0c18107c9049e0938842826f049c09b405d824e01721ccc1270ea9004e093801284e7049c1394343824e173a181c127111109560938302837b049c1a141b5824e1e420c3c127030d0586093862e82bb049c2eb414f824e1702088c1270c8902e609385bc8123024405786e881530e5c29d4091815e1b9405480b900020054381816b02221c0404887cd0dfd044608880af017202a400a800d0dce000429f814f0dc6156412584a9042a05ac38186ff02ba0584308875b0ad5058610687f5062a214c0b04111815e053c05786ff022202e405480af002a08540b580010e0606d43808593012215e20dac00d0dce1b8c000870302ba06f40e7415d8ab2092c10681a702ba057c0da41bd801a1b9c2ac853f041a1b8c0de804f04aa058443183150df20086196802084ab076c0c5820900ca16641be4111815e02e40548015001a1b9c0b580010e06072c0e881a702ba057c088857b0e02092c2ac814f0dc61bfc10681b58472187c30d86130c461fd446986fd050e05a20a7c2310dfd049e37882330e5903de19b83bb082600a41ad83fd0732003c10a80b7017a049c07b814f00ca06d412a43fd88260214207405d8a7a017209bc24f026d040625881008437156410d42018a7a08020c2c53d03090f7e1fe83de87bb0ff41ee43db87fa0f6a20bc3fd0b610aae1fe82aa84af105c12b4415882a095a209c41304ad103e20782568833106412b414d829a095a0a3c14704ad0ef61de825687770eec12b43838706095a194c32904ad0c96192825687ef0fdc12b43f587ea095a191c32304ad0f1e1e38256879b0f3412b44278b3a095a1e5c3cb04ad052e0a58256884b16ac12b437986f2095a1e4c3c904ad10462cb825686ef0ddc12b440d8b46095a205c59b04ad0e061c0825683a716640e943ad870e0a9a186c30d075a1022201c3210745020605f808086b312a41ac43538cf60d4a1c6c6570a421d64108411581da045212bc4030e6507fe12b837d03fe0e32203c2ef05da0b3a202c30905a216321cec32d073a04f2180c301062a1dcc131440384661bda121c17304850ffe168858a810f16342c5850f010e04cc1e781dd04b90fee0c187f50f2a24a2131c00f035e003400d401d84c60072084c2630211039e13180e68277098c09d41b184c606c20a2c263028900661318018806b098c01a402984c600a214dc26305350fce131857e87e3098c3df43ef84c617da1f5c26312010e36131838c87cf098c43e43d784c618ea13ac26304e909ee131827a85b7098c16d427984c609e21e9c2630c790b5613182d487a3098c2ec43cf84c617421e2c2630b9907fe13181fe80cb098c03243658a9e0d921dfc2a50622112213bc62d1101064e1d4853f08e60a0425882770a46149c0c9418f841a16ea049c44f0125050e0a1818e83f307e40c7416982d2063a037c06f031d0ee6354818e87671acc0c7429b8536063a003c007031d0ec646c818e874b1eac0c743a38cc6063a15dc2bb031d076e22781da843308640c743a189fe063a1cfc89b031d0e362da818e8717118c0c743878bba063a1bec899031d0b36166818e86d7228c0c74369907a063a1b2c8af031d0d8e23f818e86b3200c0c7435390da063a1a8c69f031d0d3e350818e866b21340c7432f905e063a18dc799031d062e0c5818e863313ec0c7431789f2063a18ac42f031d0c4623e818e8613151c0c743018a8a063a17fc44f09210bf6242818e85f3120c0c74037889e00da175c465031d0b9622f818e85a711740c742d189ea063a158c459031d042e227810a855310b40c742a5884e063a14bc44f05510a46227848e850f12040c7427f889e124a13bc2810a820dd41d48271087a0d12131c6df04661b520fec1fd11d90406360867f0201097e39a8806849b0ea43da4121827e048208ac1b702290076148837d0039090e0598222831f063c39f423b842e1e8a113c2890b71086e11d876f0ad500be029802e842314f425884730875080633c875b0fed07e62a388d88213086c076810883ef0e5440940c1854603020f9c6c70c1e24520eac5730b19074e2a187c483630a4c14786f2834311c4363882d034106a6078811281cf1744073858f025e09020d1c2330dd106663b9829683271ec42b441858aaa12bc2b4417f8a7e194c3ad881a82f708cc37a417987821eda09bc63104ca099c09b84ac8007000c0298341024e046a0b6c0010e0505a62a3864c82cf02ac41340ff88e604fc1d580ff055d050e2a385fe827705e40b7827882570c0449b831e821304242e240598afa16643a54035842605d40fd8059006a02ac3df877305610166109805903f5049649186388247130c1f34121875e201a08cc4d70e1d045e126875d056d0436463869281d70fe40754109823201dc08a41058b2a1e9a081c6790eb604062b48521086103fe182866c81f3136c03940e98cb623ca073c0650ba223fa072c4b110ed038e1f180d18f16099a062c625056d030e095825c81831fd445e879e81771d7c2b540b5860e1b0a058c4db10c9024e25281e5061101be240883080db) (q (ReplayFast.packedGroup 6 0x6221d8c659031102b6056818886e724940c443698c1a0622006c00d031107ee0fd818886830d040c44347901e06221a1c6330311043e08781888627190c0c442b98bda0622157c7b9031109b62f881888407080c0c4425f878a062212dc84b0311094e4198188848313b40c442058f5a0622027c04f031101360268188835b06b40c441c3838606220dfc1bf031106ee0dd818883d708140c441c7838e06220e8c4c5031107060e0818880a7014c0c441af835e06220e7c1cf031107360e6818880af015c0c4405580aa0622028c0510311072e0e58188839307440c4416b82d606220b8c171031105561a3874080d301a40aa4071841a01c41a14031842e029444f8031044501f603e81888357042441b4197835606220c3c1c9031106160c3868f097100be01780bd021e21fc1f9412f842a24e2049c241047e024c3f2812f0b2106062c985a50e0600043744175881a15e42068175123a06220bac3bd079a1d8a064c68904b6211a03dc3b106a2025c0f54059862612c435c400b8dd20ebc09f80010e06093c36986eb0016032437e859900b2074c243836d0dde0a9c1b482a304621b8c238807b061a10243b28913061605d413686250c4e1d6c2b784a90a1a136c3438457030211420bac1ed0a2e0486264818880f711c4151866b0cea19b433785d30c5a1d6c30e826d0ade07b4254850f0572136c0cb84568017107c37a86e900161bf424380010e06166429f8919022e1c6c109818902ea01ec07340c9883e002e1d786e9027e093c0fa80c90dea002c1b6837b04bd0326127813f04da18943ad8189075e15bc254862b0ce2194c29f8895038a0abc38d85230dde05d40fd848b10921132005c6e9049e04fc0fa826d0c4a1d6c0c483af0ade12a400087030aca002c09083730dde03241294121800222cc24583730ddd034612784b10a7a21dc0fa841e80171ba41d7813f00021c0c12786eb056e034431186250c56174c3ad86710ade102417381210dfa0c7c2cc80590dde22cc1dc86f91226119c0c282a3001504861d7824f0ade12a400087031232159409084b103121bbc37c82530192191a146c36d051a1bd41bd83770dde0f9415b428d86da093c37583b5087e0adc312862b0eb621040bf8671056607142b7801f02420444258828c887f14fc1da818906da093c1c086ef04e21be421f871b04621b8c469862502fe026c0fd443f849e2254361862d11a6107a1f2c78902410dc612783af05be0ada12fc25f0ddd0d8e1938045059d0d5e192844e83ff0c242cf81fe800f001c18d430790e2062217cc7a103110a7e269818884f70d8c0c441f384561bfa0dbc17503110686125824f04461c6c385818901460a7a0b9c0c90311058618a827a826305cc0c44103883e000438189190e020e6c08186f90a7a00fc0b081630e3604c40c4410380021c0c380802d02061bf402c848706ae22ac0c44103800224641cd818902ea04c41ac88c8807f064437586d30a8614f408186fd0f8a0be43778471030606841b981f3087e00fc25b84af03de0f9434541038a7a07d42588475104a0e1c377837102061a6a0b0c19104961564283856d05f21b0c18386fc819306dc0d880c9023e000448c8131119216641cd8161046600b438086fd06b310e41ac80b482c323242cc800102c219cc3a182d50e11058646488e302c20d2e11986f882c307d4258853d02c209d611986e082c3092c0b041b78362032408f8001123204c44648599017a1d9c087887f046614e42a6882104ea111c14c87010dfa1bbc37c824b0ab212220d8c231069504c6109882701020fc40d783d304c5047e11681a2819308b41cd817102e605ac0ba8233044208742a4854d01920f0c0a4835d04ea06dc46481a306ba241c0d887010dc61be429e85070761032608f833906ba0bbc1ef839304760324098884f1192068c38086f905aa1b8216dc1a30e021be437086ef0002156429e813f0e0615b42cc86fd112e1b0216ac53d022d047e16a82db07bd047608f811d0e99113e0a3825688470f3c2c84125824a182a1c6c85d031105de0bb818886e312c441f418188460602138c371065a0a041a2838d04e11116346862d056d0fa625f844485bf188c31284330eb60b7a070c145009e038218fc599089d05861d7816083af0964472818882c304fc43b40b5816a15ba0aec47504b2163426d83190d0601ca0a0c4f70a2a07742c6412b827205040ae400b883a002c391845103ae17cc18f812b0d220fa40b0440189e610044494447852602fc1ae443b872a04be09782aa88031634099c13305550eb61688590822315542ab8110866b109c19a4353884e1012181c3530c4d0be614383ad071502c61ba83130c0a02c4200418983121c62086c59502190bae20885790aee0ef447c428982d20b4417c82a705d50a0e29f889d049909e620e846b121905fe1da817e828f05340a3806482930ce413c40a381461a241e7825904b6052442342738b720c0a112c2a5088d0596119816c82ab1d6c0c28679087612dc088839902ca05540be8224833f027c1448283033d05962dc827302ca083c0be85c28877061444285690a4210ec0cf82850731113e24688b281732304473888f01711116279889307ee104a003c40f0702001a221c3f507fd11061ff837d055510fe0ce882d0d8d0d8e0ba836287c3) (ReplayFast.packedGroup 6 0xec40aa817b005a1c041d4835880171c0400586e0802b0054004817a802b068c0d88233000e00fc1d481650002246402381550b32009c38d8213104e005407381630dc207ac09f824f088a0174377837500b61894133405d8b32123419383a501f21452013c5990dd61b4c1d481910a82092c12685590a0e1b0c0de82cd07720b44143862d0dde0b041b38514802b059401f804702aa166437586d30482000448c80070426209c03580e7002a01840f580ed0192091404281c10a2e123414386ef06ea009a023c007007e0ea4120854102ca000448c81f508ea064c25886ef0fe61c6c109882702c604c4412801505fa075c02c86e10d12032409a826b008e161c1814047811615041d481010b9207d425888250fe61c6c0c986ef0dd61b4c1d9836d065a20741a2801f050a011c0d380a10bce179428e811102fa1084107815680b304fc0684047848a03b414686e0807f05940008919000e08cc38081810f9a24fc08285770dfa12a40e881f508ea1d8c1ec838f0dc2162c09f84db005f22fc135401b8c7e06241af4009845a068c0008009122d004e40483a6802302fc09888f68013004c10a82170466005400885930aee1f3449f83c103a20022008c03f0466001c081803f0026085410b8001123208cc00a8131017e084c0088261000e18fc0128231030e006c0178341018607dc2c7403f8026085410b8233002a02fc00381730a9a231201ac13102d60522009c0011232004c3b98011046600d41188039007e006c003403f817a062201cc08104c6052200dc01b0e3500d60008919002614ea00dc6e300362204370401b8072188a009c01b0002246400985350022001c1a3822302160b740ea84a30266162a00dc013000224641f8801b046608c437180bd0022001c37083710e01006e2bb87cd07820d0a009c00112320044003859302e6004c1f8815f085605ac05b80bd0156166411886e3006a024c00d83cf086201f403c81ce806b1c0438d84390df9004e29a80468023004c2b28007002205cc1198102805314f40fa80e48023004c0008919000e00441d7803f0e36084c1188081006a0174119814907ce00a40b3854d02c6042201fc0110026000448c8007021e03dc01f85370a72085c014836d06fe0a9c0378015017e18fc14c86f90dde016437e403f8466000448c810f01ee004c0038011075e093c07e856504c2041c0b181b7026205c40a4802906da1be416d803e82131be401fc03f0dc5041e000891902120a94083410f8022004c0008919000e08540b583150466041c084c2d50df1041e1df831102460662008c011021e09d202ec2150601004602e80b70021017602e8539042e0fcc118810680bb000448c80f7054e042438d8013046615641258231068e0b3402e86e28213084c04083e704660fc437081090229041e000891901ee00a415380bf0262088c29b836481ef0dec014853902920fc432740138466004c38085790aee07440bc40138b261c02003c23302ea08cc38083fd0816001c0bd837701ee08c4119811f0dc615f42a180130e36084c0408035020e098c1f881490446241c0b1831f0dfa0e9c300867911fa1be207bc3f501ed041e1fe8543006a084c1bb840b070e0c0401e83f1104d004e1fe82310466047c371840b000e05ec1bb85590496004c1b5831b00bb1bf446986250eb6205437c4013823e0ff411882330816001c0bd8377002500f6110813102d605243ea40138dc615f4459820d08721bf424381d30df203043774007867e08cc118822d07fa1ba436986eb0dc61c0429f8013023a0db41c0840f0a9e1bbc00386f9004e0b340aa84b103ea09c43f983b50e361b840488826804f11dc1408183027a0a8c0ad81290d0a04940ca84b70666194c33c803d00b9001e11986ef04621b8c11686e907fa102c2a18007005a048c1518471020e0554090838d05720ec41de823503fa009c477853701ce1032083c183020e188c469411d84661c0411886e3045a1ba41fe840b0afa047437c874b063600b40aa84390e3607ec04886e111a60ed416f411d87fa15f4205801304661c0429f82310dc604740aa831f07721bbc0c181430e3608342ac839c8287209c04d8128823b14fc11982310dc608b437484b103ea1fcc38d882701221b841da824f0169004e11987010a7e08c437186eb045a1ba41fe840b0afa058c0db813102d61be400a808b028622cc23381ab02aa12c40fa882507661bbc27786770d0219ec219865b0c5a181c34e819d034a142400982b5023a09aa0d5c40b0afa0c7c1dc81df0ddd050e110816304661c0429f82310dc6102c1b68381081e153c377832d02860e6c1da86e1035605541c581df827a183c13c41ab896207d43f981ab0e35050e14081630a7e08c41a282f30cae0b340a1875902aa106c1084187882616340ef81e5030d104e0f181dd030d10360dc81ce87fb08cc0b6811e831309040a48131044500be0178188819303240c4407b80f60622070c0e103110fbe1f7818887d3104c0c440a3814606221f2c3e903110f363c68188878b0ff40c443bd885a0622121c24303110206040818886030c040c4426384c6062208ac115031107f60fe818887430e840c4439f873e0622001c0030311046608c8188820b04140c441238246062201ac035031101ae0358188807700ec0c44235846a))) (q (q (ReplayFast.packedGroup 6 0x1c7410682370e8207d40db8435010a028439081cf0392069c43481d904ba234c31186290c56186c2f18671047215642b085630e8e061417582e901610096115871d0f36016438d888b0c2217f410681b7010a02841178037068e14dc45080630e8e10e40d985590e8208e409081a7089600940e74063820a0abc14f80ed04fd00de115871d0f36016438d888b0866188c30885fd041a0214050822f015e02cc0528093049200dc0d382390ab21d1c44082ea806f06dc08381db006e01841024059836e08bc109882704861f7c052842b035e0c4c08381e7006d008e042871d0142093c031400184c2000405087470a7a1c6c106855900b2032401083150612008a00fc32d07521c8403586b70d861af436084330cb618b432a86710e9e0d141a4801f00e21c6c05182b7012501ae00e81c50e36018e05180928087000405080c90886133c18482d104c2008c1be82a907d20c8c06340278a7a1c6c00080a104c21cac38a811701920304011c35306fa07a4144401d8a7e092c1264019914e239c13281ef0369005617a83da801f0ab407b830908ce0424046850105a200541da801906da0e0c01381ff0e3a007413e804305860114007806a803b229c00e400f81ee02340ff871d00320e0c00a853f001e0b44084830908ce0644011402780320e0c1b68015076a14fc00780f7011a0b4408482ad0612119c0c882c100d6167c38e80870047008c0318026810f03dc2cf871d027e0cb41da853f05a2140436e846700ce07ac28884a90ade1ae436186bd0d8218b432a8671068a1dfc17183ed063a192c0a781ef04d101ae1688515074607b4254806b040e1c7409f83b680d70c241be814100c9010e07b82d10612119c1a782c906160c9c19081ff018e1c7401186b90952021a00cc109011a0054233819101ee003c00c83630086018c1ff80f7011a0b4423381910212003c00a801906c60c24021806308461c6c29f85010afa24ec2cf81170e39018e19f82d10a0215f41f1806b1276167c3a882ab0e3a018c3bf818d0cd603a4172406b888202fc1fb825e80870ed419f80f703fe1c74011844307fe04fc3a880e2804703dc29f833f05a21404184857d08ce24ec3a88023004f108c0484023827e0ed429f83e3087616241fc877f0f0e019433585590cb61c6c46f8213048e0a840f082e480330b4428082ad061215f413e81ff0e3a00640118389004e24ec00ec13f076a14fc19f8721065a1d441a2884105061954336871b0d7a1dfc20481c50ade0f8c2aa82e70039009e38e83b5067e0b441848443010e0ffc25483e30ea2030a011c27d067e0b4407e856506120f84063834f057a008c01384050a2a0f4420c4023865a0ed419f85010afa24ec3a8828307421c6a00ec06b024d00660ff871d04fa0b44280857d06420bc42018511127607b405c4015811a03dc00a81ff0e39005623380f7011a003c3ef83850e62007439c853d05a203f42b28309002a00b408b871b00460a3c14980190eda029c12f83df07260e3c1e98669084606fc06686648047230c1b0833702920f7c0218406802b1cc41c287df064a032406884cf0745003e07b808d08ce003c18a81690316056400a8731070a233c05b873904561c7401680c9028e0d5c1fb8033004500b629e8117116e1c6a00ac103011a03dc084853f073e1ce4233831502d2062c00a84a9086e027c0f6825f017203241c1802c81730ed419f8751027e21043c2409f817e01f4048c1170e35005607b83b50a7e0cfc0a986dd0e4215bc36186bd0c5a195413281ed033602fc3a880b905c20054113408d821203dc18486dd0e42119c3a084750e720a94115871d03ea042c0a9816f119e02342248731095209f429f83b50ade21dc05e86c301221954316832b069a07c404e809f04e5042e115871d0e8211d439c87df02161cc41c2829a821707d4233853f036e089425487f303f61c6a084c24f020503de07b800703e61c72083c8a11236218c1aa410384561c72080c72b08f21d0207cc0070e5611dc39c40f780020282076c29502ed03960a5805a81a30eec3d240c9800e1404212893b010b000438e401d816e247c042801c818b109c12b40c38ae219b43bf40bf864a0cd205ec6270d7a0acc09b40ab8426090441383d703820912050c0070e91024e003870a8123085434c4085867204ea01cc337007101be1eb88fa806b00d4410406b80ce108a02ec5370895016e006873d106e00ea01ac03504420d7202bc057023501663a3853f022d011e05f83cd0a6e0d1a01fc21701560d1a017c5590176086c2f4812a805b0fdc1ab402785ba100200ac331013a0d22005c1b7053e112a004c355000f08b40d1802d04661bf41b98009004e05ec00a8091005a08cc00089190dfa08c437180070dc205b404d87010a7e093c10f800b0df2045c222871b01ce07ac02e86ef06ea05fc062402d846600b4003800112320024013817b002a02440b686e10e0215dc09f82f9127e1f3425481d10df21d8c1c7858b09b608c437181f508ea00ba016c00902f6005404882750aca001c004817b002a0244016834b0466002a016c3a904660162013c0150012001c119822d07fa164c2cc81550dea068c380809107521b8400580590df100561168233002a1be40db81a302da009c2c982f8804f209c38d81b10346002400383470a6e) (ReplayFast.packedGroup 6 0x63c09f80928017001439c879b001208ac04280a1020a1d0423a871d03ea000408c84a9067e08bc109824301561f7c06980d5058a06bc12283d3072e15e410c841105220a5c35182cb0e550026000822b010a0284007871b042600243a084cf001624ec00683cf11f60c4c12183d6801b0fd40f5814d0652031420a80d9072602240e18244801700040048741099e0034007871b04261d1c25480050e7208ac04280a10e3a1e6c00a800b0a161f9412c83cf06e2024c162804f028a06a200ac00100121d04267879b001a060c007871b04261d1c25480050e720cfc115808501421c742988243052e240c0ad87510e56005400e82c7019e0354111824105f60f5c04c401d86160c9c35c83cf126a024a00ac2130486034c0228241079e01ba005c00b01ce005426d80730d0a19e43ad88010ade1cac127801c802b017c030858b08520dc40708092801300143a3800f0e36084c000850100120052006c00f0e361d1c000822b010a00340108009003d008605087411276110c267401f801e1c6c1098001000a140400ac43104c61f7c111400d845602140508309001e1c6c1098747000212a419f80050e721c743cd801f0046093c04982c5001a0d5402980210e8210c420b81f502ba051400a805a80430c2416884cf0fca03c412c81450225007e38e8747001612a404280a10ade1b0c35e862d0caa19ec4698741003e1cac1ba88a8803f0c2416884cf0fca0f3c15b801d86d2024a007c747000212a419f800512221ce4115808501421c743cd86dd046e083401b824b0ab200843a084cf0712010c00e8117003e1adc04987f30176086c17d84330c3602bc0f781350272037411c802f0226069c0478053045222841aa81610f91000619f800512221ce4115808501421c743cd800105f6003c38d802b0e8e156401080370e82010c00fc33f0ea2007a01bc50103ea0122015c22b0e3a003c38d820d0002087417d822102c60cfc00289110e720214050879b0af615dc208810507361d041fd802b012600641b7815080570c24386835100f606b40a2401988ea07d4045833f0e42220431186250c4e10cc32d86530cf2180c0cf819d04aa1d443a7400f8002087417d8221067e08ac04280a1014600dc00781bf048a08fc07a8095079e01dc028807501b6031c1a880190e8e15dc2bd83dd08210066115808501420bec0518093000a1c74117879b00120dc41c1804c801f08ac04280a100020bec0518093000a1ce43cd802b0e8e0064236800f01f10066000802b0e8e00243a0822b010a028417d8037039a065c019800b0e3a088410e81a10146024c0458163067e00144888739045e1e6c36e8721003219940a68041056d006639c86dd0e421cac140804d027e0dd418281bd0c4a19b42aa88c1061a0062026c74100be028449d832907d2145c17f82d08083188c31284330ca619e43ad819f00d100ce1e7806501e623ea015c037039a065c11580850142000417d80a30126022c10e813102c60cfc00289110e721c74117879b0dba1c842bb857b082204141cd87bb027e1d040fa847501fe1cac02088fb109e025c079826d00ca00cc176808901ae00ac167829105620c242b34041879e09ac03386250c4e194c33c8603033e06940ce804102fa251201bc22b010a028400082fb0146024c045821d0442058c19f800512221ce438e879b0e4207b40dd8245047e04b41f78095079e097c033807f0e82036c23a836d00121d1c2bb857b08220e6c09f826b0c46189431384330cb6194c33c86030e9e067c12a819c8013001439c879b08ea0874110816304560214050871d0342002c258820111a5000611580850142000400487df104d002e1d4839b076a03940494009835e0c4c03e81cf00f20f3a000c33f000a244439c822b010a028438e822f0f361c6c000888b0c2a10cc2f0862300e6136c01087470af615dc20881051102024c057887f0e1a090411180090a6e014c00584a6804308342ac802080030cfc002891104560214050871d006e000438d8043041a088c08288a10e8e092c2ac8117003a024c35b80530c3620140e74001800a1ce4115808501421c743cd87df015e024c0828000806f08ac38e871b067e00144888085014208bc3cd874103ea01242bd80370fbe029410f832f07220cf201bc085014215dc208857b0612088c450803706a2073c0e5870d009a01541ee8209071e0c640ee859080931d1c12887f2806f088c10b8241061215ec2bb84110016014c02a83dd05ba0e3c0dc831903c61642005c1c910d2076410481b901060b6416e80fb07b9001619f822b010a028438e822f0f3606dc01b853f0e8e0a7c1758307004a041413d843d02aa0a943958059039e07240fa800b0e3621a40ec82ef0412032c0248083000a02cc07d8092806f06dc115808501421c743cd8025073e0c24152874103ea00dc254829f00da1d1c3f9871b0426209c05487df035e091201bc33f004a06dc21e805904f608ac04280a1045e073c0e4826f03b200dc09781b9054e0aea01bc1b7067e009421e822b073e016438d80370f3609ec080872b0e3a1d040fa8085014202bc04986a305d61fcc3a34059836e209c0e781af0fbd00de012827b0e560cfc0db843d045602140508309073e1c74117879b046e00dc12481cf0392024c43481d9015e051443f80fa806f)) (q (ReplayFast.packedGroup 5 0x7e2007c22b010a028400280010e62000c05b837900120f1c06383cb01261ce438e822f099e03240078537041614cc45082130022009a007c4f306f202dc00682430446241c19283e504b614bc0dd84a6801b14e40c4400986b623140c440038e72000439883c5000a02dc115808501421c743cd80090e3600343a3853d022e00dc0498741099e003c00d800302920fac1c280d700ae0a72007c559049608341cd83d50a0e15b4063835110b61ada006c22b0e3a002438d820d000a000439880b7010a0284117879b021a04643bc87410af6024c0fa85b3027e16ec154831706120d4413782bb05a612541c282bf0069002600280010e6208ac04280a10e3a1e6c10988b70072058c17d80a3012604fc0048747021a04643a0857b03ea16cc00981f8801308ac38e80850142000439888b705f6028c049813f014e084c01c8739000a02dc3cd856503420ebc01484450e82133c12f800906b60d7c1c280cf05160aac395823b039a04f411e8309075900260518213007202dc1ef82ef05da0bdc101835d032e035c06c8089006500160008731016e08ac04280a10e3a1e6c16e800500120e6c2d983c307261d1c049824f027e003439c853d005a00a408b82fb026208743a0871b014e08ec42783d304be033406783cf037e199401e400d80021cc43cd822b0e3a0b7400485b30e8e0f0c04983c5049e0e6c01f802506aa0e7c0238741095202d2004c79b04561c7404280a100021cc405b82d7000a0cdc1af835b070a035c0048747078a002c39c828b053a046c098802d0125002e01f829906a90026395810d060e15ec3a0872505160a7425481f50236020441f80930e3609dc3524005866e0de41dd835a800308ac04280a10002002408c8005082210ba002c00b0e3608ac38e879b0012021405081050e8207d4000811907120744254833f000a244439c86dd0e4200342998539043a0854450821f042e005c00780930e1a094c0758053015a00ec0328395026a104c0c783190b21003e23a81f5049222041d5813f0c461894314861b0bde19e42f188850fce1414284830f009602741cc84e10ac2037c3e7400d84561c740048085014204143a0800b0e361e6c0fa833f000a24440078241001a026c057832b012622041d587510ead003e0078009048608ac38e8085014204143a0800b0e361e6c0008119067e001448887390fbe0d54111833b02c6071c04c80cd0226024c3a883ab02a20062007c009048608ac38e8085014204143a0800b0e36001439c879b08ea07d4000811909520cfc4888397001a1f7c1aa822301de058c049882511020c24312867900610036120832f015e) (ReplayFast.packedGroup 2 0x180070001000e00386fe800300140008731016e0f1400181b7068e002c036805c8007000439880b700060de4004800d07921d1a006c00500021cc400180b706f200241e380c70796024c39c800d04560214050871d0f36159429e824f001e1d041288475006e19f438d841d0426)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2087302 : (runProg 6 (evenMask 217) (s2087302,get4 s2087302 0) p2087302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h22 h27 h31 h43 h60 h64 h90 h92 h94 h122 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2087302 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,(R Z2456 u64 64),Z3509⟩,⟨(R u71 Z367 71),Z1726,Z2678,Z3783⟩,⟨Z664,(R u37 (R u7 Z1974 7) 37),Z2859,(R Z3958 u12 12)⟩,⟨Z924,Z2266,(R (R (R Z3233 u31 31) u59 59) u64 64),Z924⟩⟩,⟨⟨(R u65 Z64 65),(R u92 (R u90 Z1328 90) 92),(R u57 Z2497 57),Z3613⟩,⟨(R (R Z461 u12 12) u26 26),Z1765,(R u101 Z2729 101),Z3830⟩,⟨(R u7 Z716 7),Z2049,(R u57 Z2923 57),(R Z4097 u60 60)⟩,⟨(R Z994 u28 28),Z2335,Z3301,(R Z994 u28 28)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1496 u94 94) u125 125),Z2566,Z3661⟩,⟨Z493,Z1849,Z2784,Z3878⟩,⟨Z778,Z2122,(R u57 Z2954 57),(R Z4162 u60 60)⟩,⟨Z1109,Z2361,Z3325,Z1109⟩⟩,⟨⟨(R u71 Z321 71),Z1606,Z2644,Z3721⟩,⟨Z605,Z1905,Z2810,(R Z3939 u12 12)⟩,⟨Z859,(R Z2169 u122 122),(R u57 Z3123 57),Z859⟩,⟨(R u71 Z1167 71),Z2380,Z3392,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1233,(R Z2461 u64 64),Z3521⟩,⟨Z386,Z1732,Z2685,Z3789⟩,⟨Z677,(R u101 (R u71 Z2000 71) 101),(R Z2885 u64 64),Z3976⟩,⟨Z947,Z2276,Z3247,Z947⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u121 Z2519 121),Z3617⟩,⟨(R u90 Z472 90),Z1814,Z2753,Z3837⟩,⟨(R u71 Z736 71),Z2057,(R u57 Z2927 57),Z4110⟩,⟨(R (R Z1046 u5 5) u22 22),Z2341,Z3307,(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨Z247,Z1503,(R Z2591 u122 122),Z3670⟩,⟨(R (R Z544 u91 91) u107 107),Z1867,Z2792,Z3882⟩,⟨Z795,Z2140,(R u92 Z3085 92),(R Z4166 u60 60)⟩,⟨(R Z1123 u94 94),Z2367,Z3337,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1630 u31 31) u64 64),Z2648,Z3756⟩,⟨Z628,(R u37 Z1913 37),Z2817,(R Z3945 u12 12)⟩,⟨Z891,(R (R u43 Z2193 43) u59 59),(R Z3179 u64 64),Z891⟩,⟨(R u71 Z1174 71),Z2386,Z3443,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u27 Z1251 27) 57),Z2483,Z3574⟩,⟨Z410,Z1752,Z2697,Z3820⟩,⟨Z696,Z2026,Z2908,Z3994⟩,⟨Z970,(R u101 Z2307 101),(R Z3263 u125 125),Z970⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 (R u90 Z1435 90) 92),(R u121 Z2532 121),Z3632⟩,⟨Z479,Z1825,Z2764,Z3861⟩,⟨(R u71 Z748 71),(R u57 Z2074 57),(R u121 Z2937 121),(R Z4137 u60 60)⟩,⟨Z1056,Z2346,Z3316,Z1056⟩⟩,⟨⟨Z289,Z1581,(R Z2615 u59 59),Z3707⟩,⟨(R u92 Z584 92),(R u37 Z1885 37),Z2796,Z3886⟩,⟨Z809,Z2144,(R Z3099 u122 122),Z809⟩,⟨(R Z1128 u94 94),Z2371,Z3359,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u1 Z1672 1) 37),Z2657,Z3762⟩,⟨Z635,(R u101 Z1937 101),Z2833,(R Z3949 u12 12)⟩,⟨(R u90 Z901 90),(R u43 Z2225 43),Z3183,(R u90 Z901 90)⟩,⟨Z1191,(R u43 Z2394 43),Z3458,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1279 121),Z2487,Z3579⟩,⟨Z436,Z1758,(R u37 Z2706 37),Z3826⟩,⟨(R Z703 u94 94),Z2031,(R u57 Z2915 57),(R (R Z4014 u22 22) u60 60)⟩,⟨Z977,(R Z2325 u125 125),Z3295,Z977⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1469 u31 31),Z2560,Z3652⟩,⟨(R u90 Z483 90),Z1843,(R Z2778 u22 22),Z3874⟩,⟨Z768,(R u121 Z2100 121),(R u121 Z2944 121),(R Z4155 u60 60)⟩,⟨(R Z1075 u69 69),Z2351,Z3321,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z295 u69 69),Z1594,Z2623,Z3713⟩,⟨(R u92 Z592 92),(R u101 Z1892 101),Z2800,Z3920⟩,⟨(R u65 Z840 65),(R Z2164 u122 122),(R u57 Z3112 57),(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),Z2375,Z3385,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z363 71),(R u101 (R u65 Z1703 65) 101),Z2666,Z3776⟩,⟨(R Z647 u69 69),(R u101 Z1941 101),Z2843,(R Z3954 u12 12)⟩,⟨(R u90 Z910 90),Z2262,(R (R (R Z3207 u94 94) u122 122) u125 125),(R u90 Z910 90)⟩,⟨Z1209,Z2424,Z3475,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R Z2458 u64 64),Z3510⟩,⟨(R u71 Z368 71),Z1727,Z2679,Z3784⟩,⟨Z668,(R u101 (R u71 Z1988 71) 101),Z2860,(R Z3959 u12 12)⟩,⟨(R u27 Z926 27),Z2267,(R (R (R Z3234 u31 31) u59 59) u64 64),(R u27 Z926 27)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R u90 Z1339 90) u94 94) u122 122),(R u57 Z2499 57),Z3614⟩,⟨Z467,(R u43 Z1773 43),(R u101 Z2738 101),Z3831⟩,⟨(R u7 Z720 7),Z2051,(R u57 Z2924 57),(R Z4098 u60 60)⟩,⟨(R Z995 u28 28),Z2336,Z3302,(R Z995 u28 28)⟩⟩,⟨⟨Z182,(R (R Z1497 u94 94) u125 125),Z2567,Z3663⟩,⟨(R u43 (R u27 Z509 27) 43),Z1862,Z2786,Z3879⟩,⟨(R Z780 u12 12),Z2126,(R u121 Z3026 121),Z4163⟩,⟨Z1112,Z2362,Z3327,Z1112⟩⟩,⟨⟨(R u71 Z330 71),Z1620,Z2645,Z3722⟩,⟨Z609,(R u37 Z1906 37),Z2811,(R Z3940 u12 12)⟩,⟨Z864,(R u43 Z2177 43),(R u57 Z3124 57),Z864⟩,⟨(R u71 Z1169 71),Z2382,Z3405,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2473,Z3524⟩,⟨Z387,Z1734,Z2687,Z3791⟩,⟨Z678,Z2011,Z2887,(R Z3977 u60 60)⟩,⟨Z956,(R u37 Z2291 37),(R Z3258 u125 125),Z956⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 (R u90 Z1432 90) 92),(R u121 Z2523 121),Z3618⟩,⟨(R u90 Z476 90),(R Z1817 u107 107),Z2754,Z3839⟩,⟨(R u71 Z739 71),Z2064,(R u57 Z2928 57),(R Z4111 u60 60)⟩,⟨Z1051,Z2342,Z3310,Z1051⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1504,(R Z2592 u122 122),Z3689⟩,⟨(R (R Z545 u91 91) u107 107),Z1868,Z2793,Z3883⟩,⟨Z797,Z2141,(R u92 Z3096 92),Z797⟩,⟨(R Z1124 u94 94),Z2368,Z3339,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2650,Z3758⟩,⟨Z629,(R u101 Z1932 101),Z2824,(R Z3946 u12 12)⟩,⟨(R u90 Z895 90),(R (R u43 Z2194 43) u59 59),(R Z3180 u64 64),(R u90 Z895 90)⟩,⟨(R u71 Z1175 71),(R u43 Z2388 43),Z3446,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u90 Z1268 90) 121),Z2484,Z3575⟩,⟨(R u65 Z418 65),Z1753,Z2698,Z3823⟩,⟨(R Z699 u94 94),Z2028,Z2909,Z3995⟩,⟨Z971,(R u101 Z2311 101),Z3291,Z971⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 (R u90 Z1436 90) 92),Z2537,Z3635⟩,⟨(R u90 Z480 90),Z1831,Z2765,Z3866⟩,⟨(R u71 Z751 71),(R u57 (R u43 Z2080 43) 57),(R u121 Z2938 121),(R Z4150 u60 60)⟩,⟨Z1058,Z2347,Z3317,Z1058⟩⟩,⟨⟨Z290,Z1582,(R Z2616 u59 59),Z3708⟩,⟨(R u92 Z586 92),(R u37 (R Z1888 u5 5) 37),Z2797,(R Z3895 u12 12)⟩,⟨Z811,Z2150,(R u57 Z3106 57),Z811⟩,⟨(R u7 Z1135 7),Z2372,Z3375,(R u7 Z1135 7)⟩⟩,⟨⟨Z360,(R u37 (R u1 Z1678 1) 37),Z2659,Z3763⟩,⟨Z637,(R u101 Z1938 101),Z2834,(R Z3950 u12 12)⟩,⟨(R u90 Z907 90),(R u43 Z2228 43),(R Z3184 u64 64),(R u90 Z907 90)⟩,⟨Z1199,(R u43 Z2401 43),Z3460,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z1280 121),Z2488,Z3589⟩,⟨Z440,Z1760,(R u37 Z2710 37),Z3827⟩,⟨(R Z704 u94 94),Z2033,(R u57 Z2916 57),(R Z4062 u60 60)⟩,⟨Z983,Z2329,Z3296,Z983⟩⟩,⟨⟨Z141,(R Z1470 u31 31),Z2562,Z3654⟩,⟨Z484,Z1844,Z2780,Z3875⟩,⟨Z772,(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4157⟩,⟨Z1103,Z2356,Z3322,Z1103⟩⟩,⟨⟨(R Z296 u69 69),Z1595,Z2641,Z3716⟩,⟨Z594,(R u101 Z1898 101),Z2806,Z3928⟩,⟨(R u65 Z847 65),(R Z2166 u122 122),(R u57 Z3116 57),(R u65 Z847 65)⟩,⟨(R u71 Z1161 71),Z2376,Z3386,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z364 71),(R u101 (R u65 Z1704 65) 101),Z2674,Z3778⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1962 7) 37),Z2850,(R Z3955 u12 12)⟩,⟨Z917,Z2263,(R (R (R Z3209 u94 94) u122 122) u125 125),Z917⟩,⟨Z1210,(R Z2430 u107 107),Z3479,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1224,(R Z2459 u64 64),Z3512⟩,⟨(R u71 Z369 71),Z1729,Z2681,Z3786⟩,⟨Z674,(R u101 (R u71 Z1997 71) 101),(R Z2881 u64 64),Z3971⟩,⟨(R u27 Z932 27),Z2269,(R (R (R Z3236 u31 31) u59 59) u64 64),(R u27 Z932 27)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u57 Z2503 57),Z3615⟩,⟨(R u90 Z469 90),Z1788,(R u101 Z2742 101),Z3832⟩,⟨(R Z728 u31 31),Z2054,(R u57 Z2925 57),Z4108⟩,⟨(R Z996 u28 28),Z2339,Z3303,(R Z996 u28 28)⟩⟩,⟨⟨Z185,(R (R Z1498 u94 94) u125 125),(R Z2588 u122 122),Z3665⟩,⟨(R u43 (R u27 Z512 27) 43),Z1865,Z2788,Z3880⟩,⟨Z785,Z2138,(R u121 Z3027 121),Z4164⟩,⟨Z1115,Z2365,Z3328,Z1115⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2646,Z3739⟩,⟨(R Z621 u5 5),(R u37 Z1907 37),Z2813,(R (R Z3941 u12 12) u22 22)⟩,⟨Z868,(R u43 Z2188 43),Z3158,Z868⟩,⟨(R u71 Z1171 71),(R u43 Z2383 43),Z3415,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u27 Z1248 27) 57),Z2477,Z3525⟩,⟨(R u1 Z389 1),Z1735,Z2690,Z3792⟩,⟨Z682,Z2022,Z2906,Z3987⟩,⟨(R Z964 u91 91),Z2299,(R Z3259 u125 125),(R Z964 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 (R u90 Z1433 90) 92),(R u121 Z2525 121),Z3619⟩,⟨Z477,Z1818,Z2755,Z3841⟩,⟨(R u71 Z745 71),(R u57 (R u43 Z2067 43) 57),(R (R u57 Z2929 57) u59 59),(R Z4126 u60 60)⟩,⟨Z1053,Z2343,Z3312,Z1053⟩⟩,⟨⟨Z285,Z1510,(R Z2593 u122 122),Z3691⟩,⟨(R u92 Z578 92),Z1869,Z2794,Z3884⟩,⟨Z802,Z2142,(R u92 Z3097 92),Z802⟩,⟨(R Z1126 u94 94),Z2369,Z3351,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1632 u28 28) u64 64),Z2651,Z3759⟩,⟨Z631,(R u101 Z1933 101),Z2829,(R Z3947 u12 12)⟩,⟨Z897,Z2223,(R Z3181 u64 64),Z897⟩,⟨Z1182,(R u43 Z2389 43),Z3449,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u90 Z1270 90) 121),Z2485,Z3577⟩,⟨(R u65 Z424 65),Z1754,Z2699,Z3824⟩,⟨(R Z701 u94 94),Z2029,Z2910,(R Z3996 u60 60)⟩,⟨Z973,(R u101 Z2317 101),Z3292,Z973⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 (R Z1445 u91 91) 92),Z2541,Z3644⟩,⟨Z481,Z1836,Z2767,Z3868⟩,⟨Z758,(R u57 Z2083 57),(R u121 Z2942 121),Z4153⟩,⟨Z1060,Z2348,Z3318,Z1060⟩⟩,⟨⟨Z292,Z1583,(R Z2618 u59 59),Z3710⟩,⟨(R u92 Z588 92),(R u101 Z1890 101),Z2798,(R Z3896 u12 12)⟩,⟨(R u1 Z828 1),Z2152,(R u57 Z3110 57),(R u1 Z828 1)⟩,⟨(R u7 Z1139 7),Z2373,Z3382,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z361 71),(R u101 (R u65 Z1692 65) 101),Z2660,Z3764⟩,⟨Z644,(R u101 Z1939 101),Z2837,(R Z3951 u12 12)⟩,⟨(R u90 Z908 90),Z2234,(R (R Z3205 u122 122) u125 125),(R u90 Z908 90)⟩,⟨Z1200,Z2411,Z3469,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u92 (R u90 Z1316 90) 92),(R u57 Z2490 57),Z3591⟩,⟨Z447,Z1761,(R u37 Z2712 37),Z3828⟩,⟨(R u7 Z710 7),Z2034,(R u57 Z2917 57),(R Z4076 u60 60)⟩,⟨(R Z992 u28 28),Z2330,Z3298,(R Z992 u28 28)⟩⟩,⟨⟨Z157,Z1487,Z2563,Z3656⟩,⟨(R u90 Z485 90),Z1845,Z2781,Z3876⟩,⟨Z773,(R Z2112 u107 107),(R u57 Z2951 57),Z4158⟩,⟨Z1105,Z2358,Z3323,Z1105⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1600 u91 91),Z2642,Z3718⟩,⟨Z599,(R u101 Z1901 101),Z2807,(R Z3933 u60 60)⟩,⟨(R u65 Z849 65),(R Z2167 u122 122),(R u57 Z3117 57),(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),Z2377,Z3388,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1712,Z2675,Z3780⟩,⟨Z652,(R u37 (R u7 Z1971 7) 37),Z2855,(R Z3956 u12 12)⟩,⟨(R u27 Z919 27),Z2264,Z3211,(R u27 Z919 27)⟩,⟨Z1212,Z2435,Z3483,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1228,(R Z2460 u64 64),Z3515⟩,⟨(R u71 Z370 71),Z1730,Z2684,Z3787⟩,⟨Z675,(R u101 (R u71 Z1999 71) 101),(R Z2884 u64 64),Z3974⟩,⟨(R u27 Z935 27),(R Z2270 u107 107),Z3246,(R u27 Z935 27)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u121 Z2516 121),Z3616⟩,⟨Z470,(R Z1813 u107 107),(R Z2748 u125 125),Z3833⟩,⟨(R u71 Z733 71),Z2056,(R u57 Z2926 57),Z4109⟩,⟨Z1023,Z2340,Z3304,Z1023⟩⟩,⟨⟨Z188,(R Z1499 u125 125),(R Z2589 u122 122),Z3666⟩,⟨Z520,Z1866,Z2790,Z3881⟩,⟨Z791,Z2139,(R u121 Z3036 121),(R Z4165 u60 60)⟩,⟨Z1121,Z2366,Z3335,Z1121⟩⟩,⟨⟨Z334,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2647,Z3746⟩,⟨(R Z625 u5 5),(R u37 Z1908 37),Z2815,(R Z3944 u12 12)⟩,⟨Z880,(R (R u43 Z2191 43) u59 59),Z3168,Z880⟩,⟨(R u71 Z1172 71),Z2385,Z3417,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u27 Z1250 27) 57),Z2482,Z3572⟩,⟨(R u1 Z398 1),Z1749,Z2695,Z3810⟩,⟨Z685,Z2025,Z2907,Z3993⟩,⟨(R Z968 u91 91),(R u101 Z2304 101),(R Z3260 u125 125),(R Z968 u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 (R u90 Z1434 90) 92),(R u121 Z2529 121),Z3620⟩,⟨(R u90 Z478 90),Z1819,Z2758,Z3854⟩,⟨(R u71 Z746 71),(R u57 Z2070 57),(R u121 Z2936 121),(R Z4127 u60 60)⟩,⟨Z1054,Z2345,Z3315,Z1054⟩⟩,⟨⟨Z287,Z1516,Z2594,Z3696⟩,⟨(R u92 Z582 92),Z1870,Z2795,Z3885⟩,⟨Z805,Z2143,(R u92 Z3098 92),Z805⟩,⟨(R Z1127 u94 94),Z2370,Z3353,(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u1 Z1666 1) 37),Z2654,Z3760⟩,⟨Z632,(R u101 Z1936 101),Z2830,(R Z3948 u12 12)⟩,⟨(R u90 Z899 90),(R u43 Z2224 43),(R Z3182 u64 64),(R u90 Z899 90)⟩,⟨Z1187,Z2392,Z3452,Z1187⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u90 Z1271 90) 121),Z2486,Z3578⟩,⟨(R u65 Z431 65),Z1755,Z2700,Z3825⟩,⟨(R Z702 u94 94),Z2030,Z2911,(R Z4011 u22 22)⟩,⟨Z976,(R u101 Z2320 101),Z3293,Z976⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1447,Z2553,Z3651⟩,⟨(R u90 Z482 90),Z1842,Z2770,Z3873⟩,⟨Z761,(R u121 Z2096 121),(R u121 Z2943 121),Z4154⟩,⟨Z1064,Z2349,Z3319,Z1064⟩⟩,⟨⟨Z293,Z1588,(R Z2619 u59 59),Z3712⟩,⟨(R u92 Z591 92),(R u101 Z1891 101),Z2799,Z3914⟩,⟨Z833,Z2154,(R u57 Z3111 57),Z833⟩,⟨(R u7 Z1148 7),Z2374,Z3384,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 (R u65 Z1698 65) 101),Z2663,Z3775⟩,⟨(R Z646 u69 69),(R u101 Z1940 101),Z2841,(R Z3953 u12 12)⟩,⟨Z909,Z2261,(R (R (R Z3206 u94 94) u122 122) u125 125),Z909⟩,⟨Z1202,Z2418,Z3471,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 (R u90 Z1317 90) 92),(R u57 Z2493 57),Z3593⟩,⟨Z458,Z1763,(R u37 Z2716 37),Z3829⟩,⟨(R u7 Z714 7),Z2035,(R u57 Z2918 57),Z4092⟩,⟨Z993,Z2332,Z3299,Z993⟩⟩,⟨⟨Z160,(R (R Z1495 u94 94) u125 125),Z2565,Z3658⟩,⟨(R u90 Z486 90),Z1847,Z2783,Z3877⟩,⟨Z774,Z2117,(R u57 Z2952 57),(R Z4159 u60 60)⟩,⟨Z1108,Z2359,Z3324,Z1108⟩⟩,⟨⟨(R u71 Z320 71),(R Z1604 u91 91),Z2643,Z3719⟩,⟨Z602,(R u101 (R Z1904 u69 69) 101),Z2808,(R Z3934 u60 60)⟩,⟨(R u65 Z856 65),(R Z2168 u122 122),(R u57 Z3118 57),(R u65 Z856 65)⟩,⟨(R u71 Z1165 71),Z2379,Z3390,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1723,Z2676,Z3782⟩,⟨Z655,(R u37 (R u7 Z1973 7) 37),Z2856,(R (R Z3957 u12 12) u60 60)⟩,⟨(R u27 Z922 27),Z2265,Z3225,(R u27 Z922 27)⟩,⟨Z1217,Z2450,Z3508,Z1217⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2087302 ok2087302)
