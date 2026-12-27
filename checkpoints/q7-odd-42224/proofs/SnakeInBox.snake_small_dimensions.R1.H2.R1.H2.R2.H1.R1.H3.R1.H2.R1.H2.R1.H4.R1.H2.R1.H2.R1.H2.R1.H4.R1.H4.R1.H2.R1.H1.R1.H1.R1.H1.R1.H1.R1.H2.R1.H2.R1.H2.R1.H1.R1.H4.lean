import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228676692) (lf 155653) (lf 155653)) (lf 56628540137507) (lf 4765294601) (lf 60480388137040)) (node (lf 1302673) (lf 3288719399) (lf 46734747664404) (lf 1139548160517701820)) (node (lf 1253401) (lf 7010591510958326464662) (lf 123710025195735) (lf 10200743943)) (node (lf 35736342749209) (lf 96114251522628260181950494) (lf 7047274537) (lf 102265856147496))) (node (node (node (lf 4630814725) (lf 14362992726) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1925315) (lf 549504032302579762)) (node (lf 11879456909) (lf 8781505959783715651750) (lf 1843413) (lf 3285391)) (node (lf 32437673631771) (lf 864792845495894168) (lf 7181475939) (lf 1695879)) (node (lf 123705863938193) (lf 140200551833759) (lf 15906726115) (lf 11543273516))) (node (node (node (lf 1368199) (lf 139652204838996) (lf 1368199) (lf 1368199)) (lf 32438747504683) (lf 15906480269) (lf 2056315)) (node (lf 1220629) (lf 106114751783085) (lf 14967070875) (lf 3195163)) (node (lf 51129505521677) (lf 9224227823600260169882) (lf 486445941139210276) (lf 92369177608216)) (node (lf 11476983971) (lf 869299194305118384) (lf 8389501005) (lf 116560447045686))) (node (node (lf 1155085) (lf 97318390292621) (lf 123159329751184) (lf 17114816699)) (node (lf 1237015) (lf 12550856883) (lf 121510733455517) (lf 3244363)) (node (lf 2080595991) (lf 35738356244511) (lf 4353927054535982366758) (lf 92369446043676)) (node (lf 95119098552483) (lf 6778691653) (lf 8523735147) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 1835203) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 57179973926980) (lf 60480119504944)) (node (lf 1433759) (lf 4228243495) (lf 14832804037) (lf 572024230805094462)) (node (lf 17593863946260) (lf 855785096552431766) (lf 140202699612375) (lf 11274616839)) (node (lf 35736342700049) (lf 140200686117051) (lf 860201) (lf 11274936360))) (node (node (node (lf 11074117765) (lf 15302516836) (lf 11074117765) (lf 11074117765)) (lf 468400752277372936) (lf 7315529805) (lf 1859795)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 1794139) (lf 3178765)) (node (lf 10404369013426501148690) (lf 549473243359494186) (lf 15504023779) (lf 14362402902)) (node (lf 123708011454609) (lf 35738356162593) (lf 16040943787) (lf 117659287601196))) (node (node (node (lf 22541666164741) (lf 138552827412566) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318601250) (lf 778319) (lf 8389615675)) (node (lf 1946361877) (lf 106114751766673) (lf 68725718605909) (lf 3178785)) (node (lf 88521223397517) (lf 103916399599773) (lf 128108474179749) (lf 105563317338136)) (node (lf 1351717) (lf 869298094524989600) (lf 110016824868412175078228012) (lf 126456051843126))) (node (node (lf 42334217805837) (lf 103915460059277) (lf 5704933395) (lf 68727732019293)) (node (lf 30238650343447) (lf 12550824083) (lf 123709890863261) (lf 3277149)) (node (lf 6375596055) (lf 69823350956087) (lf 131407143526567) (lf 105563585773596)) (node (lf 125905692598437) (lf 55531042021381) (lf 8523735087) (lf 13087801408)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 12175328519692063703106) (lf 974931)) (node (lf 1187857) (lf 12819243183) (lf 531476438915366934) (lf 140204511707358)) (node (lf 101715094462613) (lf 12953526455) (lf 15101321437) (lf 12214255623)) (node (lf 106113677910173) (lf 140200686117039) (lf 15638241449) (lf 15033761832))) (node (node (node (lf 13221798021) (lf 16913129596) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 6241755149) (lf 8523800679)) (node (lf 10134659219) (lf 26941055115281) (lf 6376087579) (lf 3211535)) (node (lf 102814874558611) (lf 138001528610971) (lf 15504007331) (lf 15301927012)) (node (lf 1335331) (lf 35738289045536) (lf 7315742821) (lf 138550008840236))) (node (node (node (lf 1677860873) (lf 16913268860) (lf 1677860873) (lf 1677860873)) (lf 1053937981860438178) (lf 1827023) (lf 8255266875)) (node (lf 5704458261) (lf 1466419) (lf 51132995575837) (lf 3227943)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 1062975421309026468) (lf 13892780056)) (node (lf 3020234789) (lf 811075) (lf 139104127590605) (lf 12482797626))) (node (node (lf 95118293082253) (lf 130303739076749) (lf 14430150867) (lf 68727664902236)) (node (lf 47832447049751) (lf 65424633159703) (lf 139103053717661) (lf 3342687)) (node (lf 14966595743) (lf 34638576148511) (lf 1071984270166769830) (lf 117658213859356)) (node (lf 1026915284316102818) (lf 1026937276964839618) (lf 140203773452463) (lf 117660629778496)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 1925325) (lf 1007667)) (node (lf 3288473609) (lf 16040452267) (lf 14967038103) (lf 1148555359906676926)) (node (lf 101715094446217) (lf 106115288604825) (lf 15101304993) (lf 12885426183)) (node (lf 88521223381137) (lf 140200551866551) (lf 7315742763) (lf 139649252048936))) (node (node (node (lf 319495) (lf 15034122324) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 15906480325) (lf 7986798647)) (node (lf 14161207443) (lf 4362477609) (lf 14967087323) (lf 3326223)) (node (lf 981871590655615122) (lf 9224227824150620029098) (lf 486445941139456068) (lf 16912539772)) (node (lf 6644097059) (lf 106115691389089) (lf 68726792478765) (lf 12214362166))) (node (node (node (lf 92919001325701) (lf 139653278580836) (lf 92919001325701) (lf 92919001325701)) (lf 486415151055323148) (lf 663569) (lf 16980599003)) (node (lf 117108525670547) (lf 417811) (lf 12839492372788972978204) (lf 3277119)) (node (lf 2214846491) (lf 1135011022429847708) (lf 61029808136231) (lf 125354526933016)) (node (lf 55528088969221) (lf 1859779) (lf 1135037413930598604) (lf 116560715481146))) (node (node (lf 918820095555379332) (lf 8707709976289488486540) (lf 8043744303020015894674) (lf 139104127525053)) (node (lf 118209782161559) (lf 531454995955236886) (lf 69825364451415) (lf 3309935)) (node (lf 12819095703) (lf 69823216672815) (lf 7047274597) (lf 138548935098396)) (node (lf 56627600613411) (lf 6912925767) (lf 1144045712428351662) (lf 138551351017536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 7047012361) (lf 60480388137008)) (node (lf 1433745) (lf 4228259887) (lf 414377900465750036) (lf 139104060407996)) (node (lf 18143619768341) (lf 855785096552530086) (lf 140202833862875) (lf 10201653272)) (node (lf 18143888220177) (lf 106115691405495) (lf 860261) (lf 105564391079976))) (node (node (node (lf 2508919334607006007301) (lf 1835087) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 216195324652584968) (lf 1925339) (lf 2056419)) (node (lf 11879456905) (lf 1450033) (lf 1745049) (lf 3293443)) (node (lf 32437539397651) (lf 1531963) (lf 7181492323) (lf 14227767303)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 15906726059) (lf 13087637548))) (node (node (node (lf 1630343) (lf 15034138710) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 8707854109071898083468) (lf 8523849851)) (node (lf 1677893651) (lf 106114751783081) (lf 14698569883) (lf 3244315)) (node (lf 144131132739452940) (lf 106115557187757) (lf 130307497681093) (lf 94568200896536)) (node (lf 12013854883) (lf 869299194305118368) (lf 8389500973) (lf 117659958689846))) (node (node (lf 24740957921293) (lf 130304007577771) (lf 1728595) (lf 16846250171)) (node (lf 17044108140563) (lf 12282388643) (lf 139103053766813) (lf 3260747)) (node (lf 4228112411) (lf 69823350956091) (lf 4353927053985891008550) (lf 94568469331996)) (node (lf 125905424130211) (lf 5704818693) (lf 7449960495) (lf 138550948364346)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 468418346409820168) (lf 59380607877168)) (node (lf 1695903) (lf 7449468967) (lf 990909030104334484) (lf 572024230804963390)) (node (lf 13745371906056) (lf 855784546461073558) (lf 140202699579551) (lf 11275395112)) (node (lf 10625473221738958618640) (lf 106115691372719) (lf 15638257893) (lf 13892911144))) (node (node (node (lf 13221601413) (lf 15435874383) (lf 13221601413) (lf 13221601413)) (lf 468400752277356552) (lf 6241755205) (lf 1859763)) (node (lf 1204243) (lf 3288719401) (lf 6376104027) (lf 3195149)) (node (lf 87421711769747) (lf 549473243359494170) (lf 15772459235) (lf 1835015)) (node (lf 8265006124671624773784) (lf 35738289045536) (lf 15772442795) (lf 15033794604))) (node (node (node (lf 1677795333) (lf 139652339056726) (lf 1677795333) (lf 1677795333)) (lf 102816082665643) (lf 909391) (lf 8523833451)) (node (lf 46731190542357) (lf 106114751733905) (lf 51133398294557) (lf 3244321)) (node (lf 121506840682651) (lf 139100906021037) (lf 1062977070778040516) (lf 10201096216)) (node (lf 24741763391523) (lf 565315) (lf 139104127639781) (lf 138550679928886))) (node (node (lf 9887797112474236461060) (lf 130303739125901) (lf 6107619411) (lf 68727664902236)) (node (lf 47830836387863) (lf 837769598262853778) (lf 139103322218653) (lf 3211615)) (node (lf 6375858207) (lf 69823350956079) (lf 1071984270166999238) (lf 13087506460)) (node (lf 125905424130181) (lf 125908377247941) (lf 110621361574202983892762670) (lf 12885549120)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1695949) (lf 974899)) (node (lf 1140957193) (lf 16040468655) (lf 531472590289027094) (lf 140204511707326)) (node (lf 10268893333) (lf 101717107875993) (lf 123710025212065) (lf 12214919222)) (node (lf 123705863954589) (lf 140200686117023) (lf 128108541542568) (lf 125355600674856))) (node (node (node (lf 7231862348606289805445) (lf 17046683727) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335497) (lf 14832771277) (lf 8523800663)) (node (lf 10403094675) (lf 3288703017) (lf 6107586587) (lf 3244303)) (node (lf 120409073885339) (lf 102816351084699) (lf 15772442787) (lf 15435874311)) (node (lf 2617548835) (lf 4362469408) (lf 8389501035) (lf 139649520484396))) (node (node (node (lf 2751602697) (lf 17047486590) (lf 2751602697) (lf 2751602697)) (lf 1053944579064422562) (lf 1958095) (lf 8255135803)) (node (lf 5704491029) (lf 450611) (lf 68725718556701) (lf 3195179)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 1062977070777794724) (lf 116558433779736)) (node (lf 55528357437477) (lf 1614019) (lf 139104127590573) (lf 13087752250))) (node (node (lf 112710479126669) (lf 6936768500368374268044) (lf 14698602707) (lf 8389492828)) (node (lf 84023517546408279781031942) (lf 279253416822489110) (lf 139103053652125) (lf 3228003)) (node (lf 10671579287) (lf 69823216705591) (lf 1071983720075411622) (lf 15033663516)) (node (lf 1026915284316102788) (lf 954875284410613892) (lf 1144045712696983758) (lf 15033958464)))) (node (node (node (node (lf 872488965) (lf 14227767375) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 1794255) (lf 811091)) (node (lf 3288604689) (lf 12819226791) (lf 1761493) (lf 3195139)) (node (lf 12416458905) (lf 12953526441) (lf 1013431976714698912) (lf 12886007872)) (node (lf 106113677893785) (lf 140200551866543) (lf 7181459499) (lf 100067101294636))) (node (node (node (lf 581639) (lf 125358553464916) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 13758931085) (lf 7986667575)) (node (lf 12013756563) (lf 3288670225) (lf 16846135515) (lf 3211543)) (node (lf 1286173) (lf 9224227824150620029082) (lf 486445941139456036) (lf 17046683655)) (node (lf 6644129827) (lf 106115557171361) (lf 8389501029) (lf 13087719478))) (node (node (node (lf 92919001391241) (lf 138553901154406) (lf 92919001391241) (lf 92919001391241)) (lf 486415151055273996) (lf 123709085556881) (lf 16980598971)) (node (lf 86321931657349) (lf 3959873587) (lf 139103322218715) (lf 3350935)) (node (lf 2214846487) (lf 1564735) (lf 4353927054535982596166) (lf 126454038577176)) (node (lf 3020201989) (lf 1613893) (lf 1067481769849749676) (lf 117660227125306))) (node (node (lf 385041) (lf 8707709974640019669132) (lf 1744981) (lf 139105000063196)) (node (lf 100615985488019) (lf 531458844581478422) (lf 69825364418591) (lf 3252619)) (node (lf 14966579351) (lf 69823216672799) (lf 57731273498665) (lf 139648446742556)) (node (lf 30239724216359) (lf 98531217821735768159698950) (lf 7449976937) (lf 139650862661696))))) (node (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 7047094341) (lf 495455339618631728)) (node (lf 1302663) (lf 3154468903) (lf 50583239688212) (lf 2089087)) (node (lf 18143619768329) (lf 855785096552530070) (lf 140202833862871) (lf 10469212167)) (node (lf 35736342732825) (lf 106115691405487) (lf 7047258153) (lf 11274838056))) (node (node (node (lf 11074084997) (lf 1835215) (lf 11074084997) (lf 11074084997)) (lf 468400752277372964) (lf 1053962173398220994) (lf 2056403)) (node (lf 11879587985) (lf 26941189365801) (lf 1843353) (lf 3326211)) (node (lf 50031738724379) (lf 34638576050203) (lf 6913024035) (lf 14228185172)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 16040943843) (lf 13892943916))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 663631) (lf 8389615723)) (node (lf 46730922074131) (lf 106114751766697) (lf 9224371956933029675162) (lf 3277083)) (node (lf 414348759850500116) (lf 106115557187741) (lf 130307766132933) (lf 100065759117336)) (node (lf 15235080355) (lf 869299194305052832) (lf 68726792429645) (lf 15033876534))) (node (node (lf 42334217707533) (lf 103915460059301) (lf 5839167571) (lf 16846119099)) (node (lf 30238247673875) (lf 12282388627) (lf 139103322218709) (lf 3293515)) (node (lf 6375596059) (lf 35738356211759) (lf 128108608643239) (lf 100066027552796)) (node (lf 125905692565667) (lf 6778560517) (lf 8523735143) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 57179302821896) (lf 1007735)) (node (lf 1695919) (lf 7449600047) (lf 1761367) (lf 572024230268092478)) (node (lf 17593863946248) (lf 106115288719529) (lf 8265145767599913156766) (lf 11543085063)) (node (lf 10625612834976808796176) (lf 106115691372703) (lf 128108608659625) (lf 116559507521576))) (node (node (node (lf 11074183301) (lf 15436734566) (lf 11074183301) (lf 11074183301)) (lf 101716168335525) (lf 7315497029) (lf 1728691)) (node (lf 1812127763) (lf 4362477615) (lf 6241869907) (lf 3326221)) (node (lf 102815008792731) (lf 549471593488007194) (lf 15369789603) (lf 1835143)) (node (lf 8265006124671624741008) (lf 4362584112) (lf 9224444023324234498218) (lf 125355869110316))) (node (node (node (lf 2751537157) (lf 15302656100) (lf 2751537157) (lf 2751537157)) (lf 102815948431523) (lf 1712335) (lf 8523833435)) (node (lf 1677893637) (lf 797232803100295312) (lf 68725718605853) (lf 3277089)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 1062977070778040484) (lf 13087473688)) (node (lf 2751766563) (lf 581699) (lf 130307900350637) (lf 139650191573046))) (node (node (lf 9887797121270329483268) (lf 130304007577765) (lf 5839151123) (lf 8389607532)) (node (lf 47832447000599) (lf 1499191) (lf 139103053717709) (lf 3277151)) (node (lf 10805829783) (lf 69823350956063) (lf 1071984270166999206) (lf 13892812828)) (node (lf 125905692565637) (lf 125907840311429) (lf 140203773485287) (lf 13893107776)))) (node (node (node (node (lf 1597603) (lf 16913031292) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 1679555) (lf 1007715)) (node (lf 2214731789) (lf 11745452199) (lf 531476438915268630) (lf 140204511576254)) (node (lf 10805780631) (lf 12416639145) (lf 15101321425) (lf 12482723847)) (node (lf 106113677910169) (lf 105015911309487) (lf 1925227) (lf 126455112319016))) (node (node (node (lf 73735) (lf 17047347326) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 15906513101) (lf 8523800631)) (node (lf 14161191059) (lf 4362477613) (lf 8255135771) (lf 3260687)) (node (lf 102815008776339) (lf 138001260044443) (lf 8634112179769926238370) (lf 15436144742)) (node (lf 2885984291) (lf 106115691421881) (lf 7315742765) (lf 102266795671606))) (node (node (node (lf 2751668233) (lf 126459138850916) (lf 2751668233) (lf 2751668233)) (lf 1417261) (lf 1712209) (lf 17114833147)) (node (lf 5704425477) (lf 483379) (lf 68725718491165) (lf 3244331)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1892455) (lf 117657945423896)) (node (lf 2751766533) (lf 1630403) (lf 130307497500845) (lf 12482895930))) (node (node (lf 95118293049477) (lf 8707709976289488486564) (lf 14430134419) (lf 139105067180253)) (node (lf 100615582834835) (lf 531458844581576742) (lf 9298167940976811344076) (lf 3195245)) (node (lf 12819095707) (lf 69823216705583) (lf 1908841) (lf 125354795368476)) (node (lf 1368103) (lf 1026937276495052932) (lf 1076488969238724782) (lf 125357211287616)))) (node (node (node (node (lf 4630585349) (lf 14228774996) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447494) (lf 1925327) (lf 811059)) (node (lf 5436088337) (lf 16040452263) (lf 1843415) (lf 3227907)) (node (lf 6789122479188201341064) (lf 12953526425) (lf 1859683) (lf 1597575)) (node (lf 123705863938201) (lf 140200551866527) (lf 4501501009324950700074) (lf 102266124582956))) (node (node (node (lf 1122439) (lf 126458065109076) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 15906611405) (lf 1908921)) (node (lf 14161240211) (lf 4362477585) (lf 14832853147) (lf 3277079)) (node (lf 18143888236557) (lf 9224227824150619963546) (lf 468429893160960036) (lf 17046757502)) (node (lf 11208532131) (lf 106115288670369) (lf 7315693645) (lf 12214460470))) (node (node (node (lf 684626317392527492) (lf 139653412798566) (lf 684626317392527492) (lf 684626317392527492)) (lf 97318390292645) (lf 123159329751244) (lf 17114816747)) (node (lf 117108525670533) (lf 3691405331) (lf 123709890977949) (lf 3342663)) (node (lf 4228128799) (lf 35738356244535) (lf 4353927054535982596134) (lf 138548666662936)) (node (lf 6778363941) (lf 5704884293) (lf 1957999) (lf 15033909306))) (node (node (lf 9961593105864873607174) (lf 8707709976289488437388) (lf 50583239802948) (lf 139105000063164)) (node (lf 118209782210711) (lf 101717107957927) (lf 12913148743045081579550) (lf 3187075)) (node (lf 1318945) (lf 96111964126363120197550110) (lf 860263) (lf 94569274638376)) (node (lf 56628003282983) (lf 963883583311200390) (lf 7449976881) (lf 1695811))))) (node (node (node (node (node (lf 1204357) (lf 1835075) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 5436383241) (lf 60480387940400)) (node (lf 1433735) (lf 4228243499) (lf 14295916741) (lf 572024230805094494)) (node (lf 18143619751945) (lf 828762948696850582) (lf 140202833862815) (lf 10470088732)) (node (lf 35736342732817) (lf 106115691405471) (lf 7047258153) (lf 13087604776))) (node (node (node (lf 10000375941) (lf 15301640271) (lf 10000375941) (lf 10000375941)) (lf 468396903785332744) (lf 1679437) (lf 2056371)) (node (lf 14027202705) (lf 35737416622125) (lf 123159665344664) (lf 3350935)) (node (lf 10404368998033204142098) (lf 279255615845777434) (lf 106993846205060452603936802) (lf 14362001415)) (node (lf 123708011454617) (lf 1581121) (lf 16846282987) (lf 116559775957036))) (node (node (node (lf 1140924421) (lf 126458199326806) (lf 1140924421) (lf 1140924421)) (lf 10994736874783114616866) (lf 647239) (lf 8389615707)) (node (lf 5704425491) (lf 97318390276241) (lf 1810525) (lf 3326235)) (node (lf 414348759850450956) (lf 139101174472891) (lf 130307766132901) (lf 102264782405656)) (node (lf 8338730055520019054755) (lf 869299194036617376) (lf 68726792429613) (lf 125356540198966))) (node (node (lf 24740957888517) (lf 130303739125925) (lf 6107603027) (lf 2072701)) (node (lf 47830433718291) (lf 12550824099) (lf 139103322218701) (lf 3342667)) (node (lf 4228112407) (lf 35738356211743) (lf 131407277777063) (lf 102265050841116)) (node (lf 95119098552453) (lf 55531042086981) (lf 7449927727) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 57179973926920) (lf 974947)) (node (lf 927837191354318982) (lf 11879702695) (lf 531476438915366982) (lf 572022031244836926)) (node (lf 17593863929864) (lf 106115288719513) (lf 9371950412022486253726) (lf 11543830572)) (node (lf 88521357631641) (lf 140200686117047) (lf 15638257833) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 16912449615) (lf 13221666949) (lf 13221666949)) (lf 101716705222823) (lf 7315628109) (lf 137454121795762)) (node (lf 3025491222364862709779) (lf 35737416605737) (lf 6241869851) (lf 3162383)) (node (lf 120407194837147) (lf 105015911211163) (lf 15772475619) (lf 15301640199)) (node (lf 8265006124671490523280) (lf 4362584096) (lf 1941613) (lf 126455380754476))) (node (node (node (lf 22541666230281) (lf 15436873830) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 1695943) (lf 8523833403)) (node (lf 46730922074117) (lf 864788446912512144) (lf 68725718556749) (lf 3211559)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1044961022799544484) (lf 10201194520)) (node (lf 6778298403) (lf 680003) (lf 139104127639725) (lf 105565599039546))) (node (node (lf 95117487743109) (lf 103915460010125) (lf 6107586579) (lf 8389607516)) (node (lf 47832446984211) (lf 34638307581975) (lf 121510330736797) (lf 3318163)) (node (lf 12819112095) (lf 34638576148527) (lf 1044962122311188646) (lf 116558702215196)) (node (lf 774711505958748292) (lf 125908377182341) (lf 140203773485231) (lf 116561118134336)))) (node (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1794253) (lf 1007699)) (node (lf 2214731785) (lf 12819226795) (lf 14967038151) (lf 140203706269886)) (node (lf 10268893321) (lf 12416639129) (lf 15101321377) (lf 12483354682)) (node (lf 123708011454623) (lf 105015911309471) (lf 7449976939) (lf 138549740404776))) (node (node (node (lf 188423) (lf 117661971955796) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 14832738501) (lf 7986798679)) (node (lf 10403111059) (lf 35737416572945) (lf 4501428942933745877018) (lf 3293455)) (node (lf 120409073868947) (lf 7010609527555859234970) (lf 1876069) (lf 16912449543)) (node (lf 2886000675) (lf 106115691389105) (lf 68726792478821) (lf 105565330604086))) (node (node (node (lf 92918464454789) (lf 138553766936676) (lf 92918464454789) (lf 92918464454789)) (lf 486415151055323172) (lf 663629) (lf 16980599019)) (node (lf 86321931657363) (lf 417827) (lf 12839352759550854397980) (lf 3309867)) (node (lf 8117414157133615890572) (lf 864795044787617948) (lf 61029808365607) (lf 15033630744)) (node (lf 6778331173) (lf 1728707) (lf 139104127393965) (lf 13893058618))) (node (node (lf 112711552966797) (lf 8707655931444491223180) (lf 14698569875) (lf 139105067180221)) (node (lf 100615985504407) (lf 531458844581576726) (lf 1826911) (lf 3285391)) (node (lf 14966579355) (lf 69823216705567) (lf 7047274597) (lf 126454307012636)) (node (lf 30239321546787) (lf 1630279) (lf 1144045712696787118) (lf 126456722931776)))) (node (node (node (node (lf 2483134469) (lf 14362001487) (lf 2483134469) (lf 2483134469)) (lf 8486322024707295297670) (lf 1794243) (lf 679987)) (node (lf 10805715085) (lf 16040583343) (lf 1761433) (lf 3252619)) (node (lf 1269787) (lf 12416524441) (lf 6913040483) (lf 1695751)) (node (lf 106113677893777) (lf 140200551833775) (lf 16040960235) (lf 105564659515436))) (node (node (node (lf 1237127) (lf 138552693194836) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 14832738445) (lf 1900728)) (node (lf 7748434236364146507923) (lf 97318524526761) (lf 14967070931) (lf 3326231)) (node (lf 51129505521691) (lf 9224218816401005428890) (lf 486444291670442020) (lf 85772107743256)) (node (lf 15235063971) (lf 7121298999747529801888) (lf 7315693613) (lf 13893025846))) (node (node (node (lf 756688309476966532) (lf 139654889193596) (lf 756688309476966532) (lf 756688309476966532)) (lf 103915728511147) (lf 114912791199888) (lf 17114816731)) (node (lf 954846693886673028) (lf 3959840803) (lf 139103053766869) (lf 3195211)) (node (lf 6375612447) (lf 35738356244527) (lf 4353900032388126785574) (lf 139648178307096)) (node (lf 6778298373) (lf 6778626117) (lf 7449960551) (lf 125356808634426))) (node (node (lf 1187975) (lf 1433647) (lf 50583239802900) (lf 139104999932092)) (node (lf 7895918115861830975622) (lf 105015777091751) (lf 12913288357382577569822) (lf 3219847)) (node (lf 35736342749213) (lf 96114251527134608856825886) (lf 7047274537) (lf 100066832859176)) (node (lf 56628540153895) (lf 7047012421) (lf 7315529777) (lf 14227767363))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49c001869d0d8503f607e8304915f141c45789998c4e1a5225dc4bb09721a5221fc43d087e09e24cbc03f00820c2a4cac62706050c064b3808f05c200fc020830092cf1f5c4b3499385c20d244c7499185c2263e331824f067126363a081d70eb1262e331859f0d2513ee27d84f911151b2603e86af0dfa1b224c4c1e90aa51bde2f686928db3190c337437f85560aec1bf86b58db201f219ec6f70d690cde19e8627066d261e0eb87ac930b10f427a498385a623f245cc4bd1306053403a88b8930712ec25e833a930301c40a6497f86860e241e2497d88ca11fa4bdc453089e15c24bcc0e1061125de1c6838b011d25d622984510f7e1e2c416869706b623f24b9c1dd03a21e4a4b8c0d30e7d2276165889c8b4f1a5c34a84530c4e169c18182130be925be1cf83a1011d25b6232849292d714a42b549698c2211fa4b3c717011d25962d4825092c70784126827292c309340e3495f8c861a2a4aec0710332055a4adc0ed0215228618688a092b3212c31d87cc8dcf1b9c208495783ae1614115495585a60be24a9c30504660c2a4a8c3e10901253e2be83e3129a157c2ad82010bbe21c24a6c5230a4a21c24a5c61708fd252607480e510ed251e0fa830691870f84461420b841605e24a2c0ed0c760bda4a1c3f90abd250616482c1011d24fe2dd866c8d631ac403e493d87f2147c2ad493b8caa10ec49cc8410942214a49bc07704f524d62eb890a9267084c18146e18dc21042498c185075d24be15c892d80aa08aa461c51f0a7110ee32a8819106a230c21d85af0ba2175c42c87b3122f077448ac3e10b06150243ac1f50449219618a83048877195443a87fb0cae196c3f28819106a10ec42c891501a603443bd875f10ca1a0c1aa87b307c2245c31f831f062e1e643e682af06ba0eb248bc9170f6524ae1f089278a7a247630d8480922b195421d891510b121d632a8657103220d421d885910ea1dec0698914922f16fc47c491590a6127442588ff87c2226243ac86506a61a0a21dc91d0caa196c3f282d5103220d4461865710ea1dec43288ff018203443af89170ff6195440c88351186188c49387990b2215342a581e908761ecc48a817d12530ad41d949278cb619543f28627124e15d415c83ad044a0d6c1ae81f50f9a0c5c18149278caa206441a88c30c46152c21d891502fa248e15c83b2922b195440c8657106a219432d87e50c82053c08f863f06560c5c1ae87cc91ff1954429865510ea1dec48e8835103223fc49383530ff521d632a891d106a206432b80d312521fec4298875123e1ecc48a85750b221e6415989229253195448e80d310a6249e48a85750b221e6415c892384560154252875e922b245424e848108ca212a48ec6550cb61f9416a8819106a230c3208623039215342a88591086e1e640e887b3123e1fec15c891d0ef6248c1d9492580aa043a491c18512431d7c2528852923f0d44341491d86aa01dc13d827d047e0a8c19683b3023e05f40a949158c460f6c1f08914923716342a6491981a2120248bc35303361a0c2208156922b152c42c49138bae1a0a488c5d10a99243e1058302921b0fac2a846e38dd21a8620886a10dc5242e03b827c921307ec1b782f484a70a540e08252920f188c29588750cf5241630a853a92070d2c127827a920303e418348ff8d0619f432b887491fb18e40ff82f491f7170c43648f98aea14e42a0851f03ba075c3d7858f0ef923de01b803905f123d629d86150cd915ee2bd88f383fe0892478c339066e19940b9813891df07fc2c0822683e70b841c1833a83e307c400481f2870301f41c086d98d6a1bdc36c48ed8b2207ac11d48eb83d60fbc2a748e986d20eb2473c5a70c5d2396295854a91c70294149808e91c30bdc17a80ef0406080443b48df8dfe1a6a46ec6430cd906be2cf85f7053e0a6419c41ab835602040d7468f88ca1242346c68f0c1a1a3246dc64f065106760cd819d0fe5236631a837305ed235e469808f025a0e5c19d48d38496234a46ac5af04b51b7e36f841091a70e5419c48d187360e7404748cf8a0a1a52466c24d067d232e2f2860891470e1445148b786760cfc0b788b691930afc04748c7869a19fa462c3990609230e32b8659084923061a9867e917f0e441c9808e917b0e0c18248bb88ca1d5245cc2e905ce005a45bc297011d22d6294854a9167174c2a648b1898e19ea457c3a1060922b62e98742915719542e9867a9153195433d48a78cc20d0211cc6490cdd08260f082bf041208e2452c38f0d25228e1c3808e9143083c1c58308913f0a440b7808e913b0b0c047489b87120cea44cc4650901225e26986708d831bfc36048958ba619f2369c6ff0da52006400801691271c9440e808e8fa71f4c38b801691231954348488f8aae1a22446c1770271222e03e84110d621bfc36f417986060c1c0bc80fe911318a4243854e910f13c433f48858caa19f2441c58b0c7d22062c8854c90ff06141d9487d89a619ba43dc4c70cd51b76038827c8d731b74353c07d0d4e1ae243cc123024221de001807d0d361bfc358469f80061a7634f869c90eb136c273842490e7020404183a290e3000c208869d0df61b82437c4e50cf521b6324866c90d70d24197827890d306840c9808e90cf0f8423e44218842005a432c4e309e61092431c2030bce1572430c2b50759) (q (ReplayFast.packedGroup 6 0xd6c16d82b304b6095c192824313e6018c03389ff1372281423280ed08fe05040844a05893a200c40f872710ed27fe23480e5015d27ce3bd869509ee1c8450149c18f661a5427b872110f31ea446787aa83ef1fec34a84f70e421fc446787f2827b27cc0fb893b0cfe19ec1a883530b5e04f439187ff10361e9c3b781d113820acc16d825b04ae018c0338243129220143068879065504f649d867b0cfe0d4c1a882db027a27fa158c2b100c6096a193c3e3004504f616d89c103a2251406885af0566096c12b82431406018c033813d0656183440288f701ca03a44dc849d1006207c193413d827a2492501c773093a1dc2500c589045527fe4a289fd8f5212743d549fb906e27e624e883893a720741a885fb93be274a0fbc64f0c6a0b6c3458449100207dc46c80e901ca1a2447b894503f6178446d832b096213f437586ed0d821b4c19e8127048e0ac4027806303a208ac2fd825a8db7002c36d49f78cfe196441489df002a004c37749f385b60bb43f7832113e624ec33d85af11fa1fdc44187f503ae24524fac2b3045527ce31a880501da27c63f889ef893a1fca4f6c46908fd27ae00a801300161bf23c3c67f0cb21a0c2eb85cf0fda277c00a878683f718d40fd82f488831d244ec87430ea611041ad83730ebe10ec33d86930b5e177415985890c0511064ec874305b61d4c3a889c108821cfc069875703a21d3c380874b056612743aa863b08ca16244028801090208ac07880ef03ee0f8c029887688830d4c341867f0c82195c32c832b023e05440a980270882004c06f49d98ea20d444ec49e993d227943f149e993ca1f643a389e90f3a0abc1d687dd06b60da43f2843b0d2a233c27b87210fb527a63ea871513aa0d543b38185075e0ecc1b4836706fd27563eb89d493cf27743a149e586ba278e15c83ac93c316fc48a49d593be27524ecc9df13b1000e00186d7048d277e33f86830cae19642eb800a8db7004c00a86da93bb0abc1d649db86e618d416d88d913960bd24ecc67f0d06195c32c85d713af0054009870e93ab19fc34186570cb2175c3e9c01500261f4a379c01500261bca4e9c67f0d06195c32c85d70f7700543dd49cb83f6272a4e8c6ed09f9273e4a2872106b613dc34a49cd848221da4e5c1f7129127261f18484938f015408546b98566182a152c94903f60a9411441cb83ee072c11343fb888e1ae41fd49c58b1614a4352c54f0a9a12d621c805c864f039406582db0d4a25241208327065212d430b865108fe134437342cd81020b324e1c63505e9270616d81fb04820bd43068328937f17b42b549bd869201c413949bb909a073c4dcc80710461cac43b49b7855a16cc44549b586921b724d9c6a70de126c62f6852f0b5926be1628319077d26b6126899b0029263e174898f0025253e33284c4914f0b841cc88a685b30ba4173841e85af0b5c16c869e872f04b41cb833691bf0b841cc88d78cc20ce245cc0570151226e330889a90330d0c16082c9102120562dd87929023228c047812d066d04de09b880d85ce0cfa404c76103ae1dd2402c2d305ed200616982f4826f199420f813705d20cfa09bc137083d1fa640e824d049e002c3ddc0130e0d18b631682e70f470f4c245478780261bf23b5c639129d1d361a488b88e4b0d2446b47218c76237a00bc72d002d1c7639c876a8e1f1c0c3a646ff8e261bfa37ec71b0df91c1e39288008df71ca437d46f58e6a1bd2379c7070de51bbe39886ee8dcb1cf437246df8e161b7a36dc70f0db51096390842487ab010c1ea43fd889e0ff21fdc447079a0fea212c71d0849005600a84248017002c21240138026109200bc809002d1dae40a80168e9b1d3400b46ff8f76005a37ec7e9002d1bee40280168deb204400b46f38ed6005a377c80d002d1b9640c80168dbf1e1c00b46db8f46005a20fc41f002d0f561ea801687af0f5c00b4415882a005a1e9c3d3002d0f661ec80168d4b1b6c35246c78db61b1a35fc6db0d7d1ab636d86ac88231bbc208407d8dde01f2001c6ef0005149e37d85268da31bec36846b78dfe1b7a34dc6ff0d351ace37f86f48d571bfc35546af8dfa1aba293c6f30a4d1046372841080fb1adc03e46af8d5e01f2351c6b300f9000e35180028d4b1a94001494f87ba253a470c63711c122e620f88b886ff0ae41bf4949806e25224d5c589125d235e17088d6929b0f444a641af88a606ba457c3a1115d241e1ec890692070b8418248638c72218a471c5cf1205234e17088d291b30b6c46c42078072081a102c0390409149e1e885268bd7112c2f544fd889213f227fc44909fd0fee01d83fa81e700dc07946b587321ad21f9c45311c501761e983f2807b00f402e445f889a117a230c44d08c11176226845c81ff00fc07f421d8082087210dc041043517d622985f48433010410c421f8082087a23cc3d708f10fc61e983f087eb0f4c1fa45f388a617ca2fbc4530bed17e622985f88a6b0f6429a450f88a2143a286c4510a190ff61ea83fc80bf00f402f4965853225924d4c5e50a3e15724d3c94b0cdd26961c783c691bf11940768490867b0cf403e46bb8006237c35d46b58cc21a621bec6890c060aac343860302d60aec35a837c8d371a6c00149a3847e16bc13a49a183fe089a44fc0a5113d267e093832c933b093419c499b8cc60ce2361c0d50d3b) (ReplayFast.packedGroup 6 0x29b641880150016004c38e4a6b89ee1a2a534c36313c51eee40e87ba93af196432b87510016275a533c227128f03844a34a65809e060c0874a6385660ae43cf4a61809e062408749d78ea2195c32c89d694bf07241124a5d949611fc52dc42b14a9178e34d869f0d62178c3704a5986c6277252bc44508961822024c3d707b218ba010c049004208aa215c47f0856120252ac6a10dd21362529c69b0d9d12de23381250996292c25b4a51879e0f2c2404a4f85520d7c1d64a4d8ba61a02525c467095611fa35dc46508d21aec079415f82ba057c3454a498d920632523c44b08921a1a522c3cf07a21882520c64f06ea17a434447038bf615041f386b6827b04f43818796915b1e2c45647038f021e34381877f05b61d0452287990876273c5204a4586e618d43a088050f2203b424e878e8e071c0c3c04a4389021194520c78f142f12743c847038f1a1c0c3a048ad8016005400986de8e070344381878305aa22b43c8870b0c7a12743c783fd08ca12041f08793142e1e6421d867b0b5e174c3be82b5075a0d6c34985dd080b181c2028602942f193c1b18a3f0c66188434487950a3a285a51fc36313cd22b606882d50e121e2431f85750f2212743c7846508fe12041ee83e107c61e4c44187950c6e0fe4247849309ee12ac073894d0c42156c320864f0bba1a443cc47038e161e2c18882230efa27dc2ba8791093a1e3c2328a3d11061e5431b88ad0c9e179438182a3078e0d6c344470388ca28f4441879507f218dc38148ad915a1e62381c48f13821c0a51ec79312f30f8448c47038c1618242d785bf0cf61e4c49d88830bca1e52111c3510e0504f609e822312f128ee0db832c92f31f2c3f1875d105e204c39b883f01a225e43fc82b9076606040c48851075a0d6c1b1835f10be1ac402a8589028208a408581cd03aa07d4070869b0616039c31388cf109125e63ae80d1062228ec42f838f078e0a8c4fb857500aa08a44bc810a94770c4451e82a3078e0d6c4f3885b110628ea51ec311105e1cdc4288a1910ae220c4fb885b0aea12744248055142528ee42b8a3981a228c251bc6d1040d28d62f286310d0d02ce05980de8bf716c4290853a8447088c3a985fb0fde274c51787a68bf717ec3a947bb80161eea519c363126117ee15c85fb143a1e9a2fdc81d0bf60d5443f876e844704f41114a0583a20ac412d825700d2019c071478786221c0e1e483c3071a2502111c703140a03443c38a33130e28d415982230f5928d63818a050f0e28cc4c3814094671e1c519858b146e0a8c159879f0f3a1e6c3d78311146a0f1a51bca330b1615d4068814103a21e7c3ce879b0f5e0c4402a810b045203840fa8309146b0d6c1c789e70f6528ce5138a2f83a228b6159814081c7034416a82430482091437086e70d3e1a9c234812301c602ba513c79f0f3627de188863e93d71fb44f5478781a228b42ba8a2714661a0c3c3867f0b9e175c31186410caa196449d89f7141a10940eb831107920f0c15182c105920d6c11285f712ee24ac0fa844f0ae620b2513c5750b16174c33d891f12761c643f587f700aa1fcc5098a26945b03445168a2f14670d443fa8a3183ae088a517c6830f0e19fc2e785d70cb218fc1888a0c945b174c33d891f0c46152c515c3db123228a623289f0944f12743f84a2586c60eba379c00b0de5261e0e88986944700dc01a810a943f06144924a058572287c1d981810312061450287df0ece075c51289e10f39281615c83ad06b60d8c1af843b0cfe19ec2d78a0506aa288c24e8a19109928163ba877b0b0a281250fc2b9076606040c48185143e1d9c02a8589144a1e740e8822a944b0d544ea4a1f85720eb41b1835f087619ec2d785d3143e288e06880550b1208a4085860b045600e422281d1039a075435187a90f422886073869e943f12743d58a1d83a2050250dc35b12f307d44bc4a1980aa255a50bc5dd0ad528561b5836d0d45284e2f283f90c6e1194207840d091e124c2ad845707c613e4073894c83a7074c29d4a118b3e17d2507c1850ee528363df80150016004c37f40b9817218ba505c29b043527ce294858b0a99279e327892a90eb15ac2b7829d0bed1c0e3a38745138e1c0c3ac898d0b0a21d43a489d913c21d0a43ac2b913e51c0e3aa87030e92276418887430c7e220c15985750eb6129c43a875f115b10ec1c789a50cf6282c34948758c6e193c2f288cb08aa146c27b86868e070ae44f382b90e0614a42c588ad07fa162443a856e915b07240e888ad0a99282e2e58a09852617d2503c3e10a7927ce1d6835b06c61d7c21d867b0d2616bc4f949e78eb615fc4f4875f087619ec2d785d313ce0d6c502c69313e7177430149e986c60eb24e3c49d0ead270627b84550a3524ae31885e50d1104f609e883f0eba0344428849d109203b44e3446f83ea089a111c587125504f64f4813d0f9e1f643a381f70f3a03440e8846f03ee088c3ce47d380161f4a111c2b3138e0bbc02a822288df0b4c4a284418fb60c9624e87dc83ef0d444ea414180aa280209ec9e9088204f41b9893b0cfe19ec2d781410e461ffc40d87ef13a61e9c1a981d10ede032415882b306e20dbc35386a305b6096c12b806900ce0c9412182450dce1a7c4a4846f015d05061b9893b0cf619fc1ad80d103ee0d441a989c103a216bc1b7837106e6))) (q (ReplayFast.packedGroup 6 0x1f742528747162207dc3f18abb0fbe2c543c087db0fba12943a387d50fa21c5451087cf13ee11ec26384d30ece068c2f14a21962213242678a2116021b8258ac315161b164431f4a2181a201544d5810b039a07545104abb8b0607dc3f185bb0fba12943a38abb0f022c34589c315157d2c4606889a6950b16145424b0f8b7614ea586c8c30fc12c2e2c281d704492c2615c8a18960f13e431985e50d0d2c161b5836d11152c062d98b0096070ab44db888b1603191433645e98bd217844454aff83ea1582550c5bb15412bf6029845915f715f41fc840e935315dc4d44af983ae150249ec6330bca24f2550c51f154126664cc830495ef0c44546838f03222bd64a083c095e701742e8843715e31a04311854c95df14b42a7854d0ba20172576c92b0c2a156a575c3f90ac12ba629484190b962b9e4f98acb9596152a572c6af0d5201aa570c5d315c12b763258adc95c711942474ae183d227ca56fc36b055a0ec256ec64d11152b6e30d855a95b314bc3174ad78c3614fa56ac28707012b4e0688924959f15bc0de86c6959700c402e4ac987f2156a55fc58f0c7d27564ea879c953f05a444541f783ee1f7238bc3910be90b2e16583c883ef2a7c31f8abf0fbe12843ec8575094a1d1c1f08acb157e1f7c38b8ac903ee16fc3ce41f78fae07dc1a884e709b62b5433e4abf8e2e2afc1a8879d15a615d42c8878105662b3c1a8879d03a224b2569ca9f093a1f6c25087d911061f841fc86370e2e11944fb87b5094a1d1c0768492953f12843ec8717063a0c6c18887470f021ed40688055021603b454f4ac989421f6438b8ac9157e1f7c569831d06361d1c51c878095a71f5c32c86570fa6139c5648683157e1f7c2d784a10fb218fc2ba84a50e8e0f84565c8c30fc2163c48e878095931f5c32c86570fa6139c25087d90e2e0d4c3b380d3159218fc24e87db094a1d1c5698acb0f012b4e2c888ff0fbd2b2e2ba871703ee1e740e8805513e92b2638b84e703ee1e7418e831b0e8e28bc3c0471795a22b5c31f84a50e8e1c5c3da83150f022b2451c87de95932b5c38b87b50c7e0c543c084a50e8e2b2c3e785d315912aee1f0891c8e2f12943a3849d0fb61c5c55187de8e2f2b5c24e87db15a61f84252874701da18ec38b83fd15962afc2e58abb0a5219dc2b5856f053a17dc281869506b62012569cad70c7e2b2c2d788c30fbe15f42e9879d0aaa1f3c5698781062a2b643da48c38af2230a56ccabf0b962aec2e986770f3a0ad447487e50a061a54348829f0be92b5e25087d90aea2b5c3f0858b0b1e1f7c3c084a507c224743a34ad7959612843ec85750b5e1f3c46187df0ba616443ce8781158e2b3a569c2b503a208940a081ff15a61d1a56ac5cf0fa52b2e5658ad189421f62565cacb15a12476068891c95a70c5c3da4ad18fbe12743ed8aa3159d2b2e3e787d7157e241c25087d915961e042c8854d093a07a43ed835709d619ec21d863f0c66129418a87470f6a2aa60768aa895972b2c567c4a50e8d2b3615c88e895971f3c55f8a1f0ece0d54564c79d158f07444d54ac582fa04f211dc6590cfd08de4318948814708dc11d80a300792b0e32a862e958310dc2a94abf8fae2afc32c865715761f4c2738682957f19fc33e84db15752af60f281ed08412aee3eb85cb0ba21f4a55cc5290add2ade14d8ab5853a1a4a556c29515592ace066810f003a12024cec2e713392ac6174813106752abe31a8aa8955b070412849c1819621444e087970b22215c47f8aaa95530b4c1b482f6938321442ba8aa910ae162c42d8055019624940be8aab0c6e11941fc897d081e123c26389c0917b0b8445e4aab893a2122554c0cb0aea0f8448ec91d15511aae2aa859282c705140a3816300da1aac3584aa983ae14f230cc6190d112a9e235846d10e12a9607580e710ed284e32386e68bc71d1c3ec87d50e2a15d402a85e30fca2a942dd87df0b161f8450987dc954b190c2ba8a9d0fbe162c3f087dd0c62179434389c10c012a76321893e8bc71f643a385750faa1f4438a87dd093a1f6c55187df0b161f8431b8a9d0c2a191c2f14a9983fe0b4c54c4aa381a223fa550c1d70a75284e5098a9f893a1f6a54ec7dd0faa1f44342849d0fb618dc1fc866d0b8216cc54d84650d6e1bac4b6848f01d613fa542c5bb1509178e1fc8055081a103c4b6855f0ab60f8c1ee845901ce03ac0fc85e28d8f15bc2b5829d0431166619580ad06520cac2cc81270d8e1b9a50fc0cb143d2a6e264866e896b162c25a4a998c7203b417c44b58a5215bc2b585f1043200240de89f3096a153a54bc7ab069e1dca54ac84f152712744234a91857221fa547c2c907912a36188838f07852a2e16d837311f90dc61b8836f0d451b8e41186e28dbb0b2436e4a8585722a143014a8988d212020acc36102b20eba543c64910f905660ac832a933f056c085490985b62422381c2db01d21c0a30fc61f08d2267a154c2a906d60eb2542c2b70cda19cc1d983ad0c8a191c2678181051a222a371c72b100e222a15bc2b714e9135e37184d695070e3c1824a8185de0caa0b0c161065529fe26785c10cd529f647b871094f7288c528888a94f3209c405872f111529de2e9877c94eb06241d94a7380a2043a4e5c2f513960bda538c22b036608a2537c20704511c0e1b882f68bf717ec38185bd0d6d) (q (ReplayFast.packedGroup 6 0x28dc50a43b9801e002416c834900ee0ee44d6420d841a2582464c00f12c60b1c4644bb984f209cc2d781c90a752ede5a489e30ff52ec632d888695431e4c3cb8b3f0f2924363fb8aa10fe90e563cc8b490f29017e250805e84130794104827a80bf128c1a4800f00120b6402f89ad133a188c4868661176e0e52486c1e50baa243249ec2b90f21151e151835b07590e564298851035f2a74426405f801e017c126881905460d6c0d742098b9a2ec20d7c3ad0fe5017e1dc835b05ce0934007800905b20d24104839500be09e41398547037a06fc2c9893d002a13bc0d78435010602a43c0817d0f221fcc238c2b9076106be45188d1035e0cc40a9816f035906be31781af08e12ece1fe8572927b198c2cf862f08e315cc23883fc87730934007800905b20d24173807700e2005445188d10a66203433181750e4a0e94594829f04e216b21cac24d001e002416c834905ce07844b189bd00ee0054299880d16520ee2104c24d001e002416c8349072a07844b189bd00ee00f400a8209101a0ee60ba808e872b2edc126800f06920ee446f839707060e5404789bd039206f40f281bf09360ff42b78791175a24f44248845167e211a49ec7f31766214c49e884c97672154584875a8773002402f824d001e0d2431f832107722eca5dbc00f00120b641a4865b09e21a045dac5d70b9e00525d9c8a300e202a413c843508b92ec62ea8014975f1f1c56687f497570a445d54bad975a16142bf8854975b1e4c2bb8794975720641d24ba9893e0ff25d3c655174b19f421e867e919b0dcc4e142d9869204cc33282d911992e8e068847e840f1b3c10348d78712235a5d0c385066d2e7e275843b0cfd2e76231847e847708ec5064b9b8266054a406c663101919c632486709733092c139499b8cca04cc19d45a38b46266a5cbc3f100651af619e86bd01e52e5642c83690f8d2e4e0ea81cd0d3d1b26364818a97232a644244b8f86b60d7434a866103ed2586173853103c225825c6c34906752d360998154929f04cc4a74a5d8aee2d32528ca5114b926fe06588ec8c3f119c30f45e98cbe17a235dc3cf0d75031606289be9717198432e865f0fa50df6523837c96070af45814a5d889229723b5c3cb0ed52da631d82f88c3f185c30f4af387962da2535c61114d51c5e57983f48bd3108c38b4325869e0c92225c44b0bd12a9601b8aa489f7112427d44b78ca612da56dc63715b52a862bf8aa095df00245774af7869e2bda583c64d160d2a9e1e78aa68d7700dc35d4811868a20424d6c2e7135907ae2c681ea8417003c1054b898aee24f24ffc647153526fe16e89fe8c5b0ba431646dd869e1b721fdc03b07f526c632e89b08f4b14bc4df46db8f4a1b6a3e9c7d70fa529b63318a6c96fb20d40058b7c8383070410d47d58afe1f52476c4d308fd087e02c88ed047a0a3c10f4b87849e0cfa5c2c35d10092e0e2e7867c9703014c026887687cb0f940ef853c96ff01344774b7d906a005400986e496f716ec57c406f80de001c018802504ca0974133833b0152110c0a5813896f315f41fc8ada8c0f027404d860695b72b6c2494b778ba609f25bac38305c20c0a55cc58d15712dc632b85cb0cf9274e4e987a695cf0e0c32d8b7082f32d4c0bc48758a5215ac43a84190b3e2b9a5b9c2e1041e0e541814b71868e0b840f9817306092dbe1a984f30d050b0e1e083c305861e02105c01104152db61a4813102a92dae2bc851f12852da61ef83e510e12d9e33083990d2516762ef82450b392d961e483c107221e025b1c4790c5d2d8628b851501512d7e2df81dd16792d7606588fe96b7270441f4b598c722b225abc03f00820c225aac2e501fd23ae306866c8c5323ac1f786290a5613bc270800a96a700fc020830696a3083c1cf8302969f18dc30a855e969b18dc28f855e84170b8c105490f85c6243a314c8eb01ba18a42454b4b8b8623720b9c0b702e52d26321892a968f1fc415a87a8968b1fbc15a87a6877f0efc150878096870dcc4f34b4185b607da59fc5bb167b147c2bb853a9677114c22886909673147c2bb855c966f0cf4362888b024e1944195417382e603fa066c0cd0096043a59ac5030cbe1a52599c4d312f92cc641c8b2f8f222cb651c884c91cf034c064875287fb010c1fe43d591ce17da0f5c52903d6078c1ea856e8de71db43794b2b85c214a42c5856f10ea15ac10a86630b3e16a431789f30a960d0405e803107ad29ae231861714d61312536c65b0cca29b2594c2970536071a593c5d311090bae00a8013001610941758048964b252c33545b78c8a16dc3364ad18902186c29c4abb899a2aea3edc5f107221a4a0e7c1cf0d3d1e060cf8191011d178e1c783c30782178c1f94717897212ec38b86908b7304141d744418c8a16e433641f78fba2b44220878103ee1ed424e87db0c7603b4232896d0802246238ac1a30791110622087150f0207dc3da8b2381da03440854b2185a625124dbc2bd0b8226da58fc6eb09fd2c7631c80ed16370fe44b64b198992222a58bc6350ade07d44004af5863e2c3255dc6470cdd28862e08672933316bc4f9494d8b1208a23eac2b904491f462dd85408f031e043a347cf87c60f744a64781894a1f723b3c0c9030a043a0fbc1f70e2b1f6425087dc8bc705b40b88998864b067c0c8897715e907de19281f70fc6) (ReplayFast.packedGroup 6 0x17c20c85f30232071c1ad899d0c460b9c00881c904f614c421e80a502ae037c18b811312050bee5d6866715420a8c48683b302ba08ac112866d0cde2c0404b82890b7629e4264883a854320ec068875882230d24007824d077208740df8397038e0d6c20c88df0be60464464826d0cce017c00482d904120b9c139843f039206f4550830306160a84088815710d21fcc12682790b5e2402088c0090022044406f41c786920ee412681bf072e232446f821d083209b4007800905b208242f98119038e0e544f18b28838f199c55089e3038d04661c18118838f2edc3fb41bf843a1064136805f0692003c00482d9049a0ee410482e7037e206446b896304f209cc2d781c90be604641ad81c716161f1a0e3c1c7175a0bec3e8885485f7260c48a4119849a0d241dc800f103209cc0de821d04f210d421f805f001200441df82a110221e0405481570232037a0e3c793167a1e520dfc21d04da0d24007800905b209341dc820905f6192c0df889f038e0784464827b025a16b20e3c00f0c960d241dc800905b20934104826d05f61e0c1a48547037f09344b18273037e071a325c2fb04da0d2412683b9133a0cdc330812d11921e0c3bf879906d20e5217dc349001e002416c824d0772082417382fb1652075c5d788590cc2241419c461383fe1f5217dc349001e002416c824d07720824136890d04da0d2400783b900120b64126820905f626743308221175a278c5ca85338b7623d217dc35b0c2508761368349001e002416c824d077208244d6835b043a09e440c82fb0a66184e4f1890c8a6708741268349001e002416c8015101a04b443d864a85f709341a4800f00120b6400a880d025a0ee44648533135a09b41048612843b0d241dc824d001e002416c8015101a04b4464826d04120bec4d887930f06206438a8273043a1e524d8c34907720934007800905b20054406812d11920bec5d58209165226c25d5c349001e002416c824d077208245d685850e2a1fd2594c349039209cc40c81d70fe926c617d8349001e002416c826d049a0ee410489b1041a24324d8c00f00120b642d78349077209344d6835b00be082438a838313612c2e59f87c8936326c43e3898310a926c659e89158a820f8441e47d193062d243e642fb801e002416c801506920ee4126880d025a23244d68533041209b417d8613841a071e3c98795038e08760e48b3e838f0d6c12682e7038e2ca410e88df07290bee1a4800f00120b6448289ac83b316140ec83e90fa10bce17d861305e514c613981c7051e0b3a149c0550451083643d87150692003c00482d9049a0ee4104820d052607240eb87f513622452149c20d10f60d24007800905b209341dc8209052614c44f189b186b62e54330899c8a6309b410685310b5e17e62c288f48a630ee412683490bf209ea149c20d0e2a0d24007800905b209341dc82090fea0a4c15185f904e50a4e1a4800f00120b6412683b904121c543fa820d0a620b9c2fc8292841b1c54106887b00be0d24007800905b209341dc820904da1e343c1877f041a1c243c28789049a0b9c007881511ba1e64330833906b6234404883ad075e19b43398b0111d60ab432384cf100a056c445491584e60a8c1d6487b8692093400782e70a6208540e3805f00120b641dc820903921c54106826d10f617e43fa89ab0eb20c5c181890586b6278a43dc8150f2624543c6471585ce09341dc8349001e002416c820900be09b4106881913622c2c48282790b5e004438a831d01be21ec0ab4b0b8692235c30a864310b21e642c28bb89363003c02f8009049a0d241dc881904e60b640e482790b5e08244d84a3788ba02a24d8c84d122a20e2482c349001e002416c824d041a0ee4104805f0346066c5dd490193c60d6c4ce86410cd9192e12683b9069209e4007800905b200544d689b1175517e60e4826d127e16142dd890487ab0f845bd429186222dd2136c349049a0ee413682730392003c00482d905222ed4104805f107e16bc48a885684db00241a4800f05b209341dc820905222ed42d782e704da0f543cb88c9025a0cdc19f889f14da16b621e815287ab0a8c1ea88568af7187430782f487ab161412682e703ae28da149c1c703ea2c2a148c05f0692003c00482d9049a0ee410482e704f609e40e481bd03c20a8c5df883f10ae1e5c148885b052615ec3e583d506b60c0c18b8a390eb90f561a483b9049a09ec0e482790546003c00482d90412215c0f0879707aa217c2bd87cb0c6217944098737037e2ce4495868d03fa190432587250b5a024400a842709f6118642483f5893a2142149c85b05460a4c2fc83d591be15ec3e54291977e0d241dc824d04f607843cb800f04f2002416c820910ae017c41f8a390eba0a4405384a508c10a465df83490772093413d81e10f2e003c00482d90412215c02f883f14721d741fa8279037a0b9c1488443002a26b440689b1113e05d45d58157062e044c1834291977e0d24007800905b20a4448089ac85232efc1a483b9049a09ec0f08797001e002416c820910ae017c41f8a390eba09e440c81bf037a0b9c0088291059e02041ea8bab13620054480c4e910a10f5646f890108f20ff41ea8572977f0d2432d867c97772eec4264bbd94721d7a5ddc791107228e43ab4901862e240251bc2250a7607d428e81c692c3)))) (q (q (ReplayFast.packedGroup 6 0x2b0a497c2e9002d2096412892d8de62142412c7910c1a1cac40388231072214449e887d0ee60adc4f183b30cda19bc5808a7f06b605742d785c30992222c3d58a4f03ee0b84330808b13260d244cb8ab1067601240998825001514b6411880708f61834336866f160216bc2e084d7095226ac0e485530a9a0fac1f7852b0a5a004c00b4111889a044418a87cd0c7624564258875893a214a088c44d0f3211340888875121b217431b849d109521d6226863d094204644208a3910ea2162088c44d10a5022e045811080bf022c02f489d81162272483c08b176924160458b648587022c16142eb81160baa314c08b0c510c9604583249207022c57b478181161e023c3c08b0f0d088e04582228017022c00540138116004a480c08b13bd237e045898e91af022c4a048198116206200ac08b002923460458976919b022c4b748c98116234245fc08b117d0c060458300916f022c48348a3811622da392c08b0e49227e04588a2811f022c0474869811621a2440c7650c721dda43dc1d7161d21de3bf87d10f8d20d603b8273087e20c60168156905b1f2c31d884890531754412c1ed07da154a410c08b1322263c00580488ffb0d345d8444d889a18d431987c3093a1f12226c6330c622a5422686330ffa1274589878e903b18cc42147fd96261ff2408c611101b28f43c647fd889a1e423f6c58f0b161e4a226c633089a126c25088428faf01042b747d389421f12226c6330c622a54319844d13f51efe0e48998889b1efc2c5868510ea0ff424e8635089a1efc2c589f70f891f4630781d70b0a2c3a3dfca390c661c7c24e884c889b113431989f08f1728e43fa45018a0213743b6c473129d1d46533810a8e3f20dc51c884483a7183c0e947158b0a14ea0e9c5bf0b0a074a379c3b910991a1e4b0822888a3126c421444d8c6218cc54a86330d0a1144226464b83ae24ba2f9c2b9045517260eb892c889b113424e849b107228e442685290b1616b62a781c91355114630883db08a2127424d8919107111463198685089b210c08c84a1106e28e442283bf8b1621d21dcc60d127d08d642285d30f51083632d868083c71724301408d85c20c1a045c08b03c618c431a83bf1059022e41283b9041a1c5441284a50ea202343f681e301160c5455487be841b1c54412863f094a1d440458591154620a2046c715011a08d4418844d08a21d442d68829104a08343b68b5d077116b6045845386362c3220dc3470cf908c61a38291070618fc11883c0882715f41fc80ed15b5078e11a8831106a19540f14397833626ba11ac08b072e1fb418d8235161a20a2136c0ed100908d61cb87ed153a107413688348117022c3c5403d807a08d21dfc41b0f7d0e5e1df87d70c920e5c49f8828872f104c1cb882c88270e9c045878b08261a142298829162a17ca2c6c3f9091d159625789b688a70efc3eb841d8c9224fa209c3bf0fae28fc41a43bf877e20d420983690f7e20d420e8a9d105110760458b150f15104e1df88350c86022c3c5892b105a106c3df863511ba20042dd81f5082620a220dc08b0f16084c2c7897a882716344bd41b3836621da1dfc45308a21ad41d385ac85a3170426a867284db107420d84130fa611442298b8b07121a62045c08b0ea2023625288248117022c3df8825093a1284410881d153228e441683971051022e38a83bf0fda0c44080826d06b60884046808b091a27dc2ba82d105c60b9407f830903ea086c1cb882903ae015411342d184420404246808d01160c1418180ff0022086c1cb882914722074250882484db09b424e882484db209441083bf0fda12943a882d104da25143df43b989422072136c3bf0fda12943a888210772088418884a1103a034423285650fae09b423f8055098e2b14087426d88361074226845108262a1c13682388acb106c20e841307062b9c418864310fa1bcc1a281a307850b463a88221011a022c16882d505a607dc3df829107060c442508305103a03fc008821b072e28e441443b9877e1fb441a8b3b0caa20c41dc87bf05a61904110893f10520e5c4ba43bf88a2114c1df8835120a1a5a1dfc9e30aca17942bf85550c961efc15c82210836023420e841306b60d8c0fb82e10d0e20c453683bf03820c0c18b87510c0616bc33e834d10fe1bca343c5650bca15fc15c860908b215942f288dd0b661704321836b0c621ff438f868709f61c56412849d10411596416839710522a74416864b0f7e0ae420d841d082620c44f1835b06c607dc1708a6d0e2a1bcc43f8751062e128c31f8303060a127c2b280f516c51c561a6820910490e5e2c583968c970ae41d382ed11d217ce41a85ad811a022c22884530d2e2cec33083a28a8f13ac1a686828a630b6c466444f972608aa1dcc45108a60ee21dfc2e10cb6106c046808b06720d041a68139016e004410d830a87730e3c34b4397889e114c4b54395808a0434070895285f70b4c1b489c285bb06cc57942d9855e074412b426d898e1bcc0d1851a843b0b7407282f8841b068c275851a838f14b40e3420989d619fa0f1c45308a21a4441a41c783c622020dfc49b07f9046624e83fc8223083402fc26d069209340df88df001e0ee410e8397083217cc08c8111038e0d6c4ce864100120b6410488c9084e017c17d824d069200241dc81bf11be0e5c464821d0222) (q (ReplayFast.packedGroup 6 0xfac2ea855289330b84462444d88aa103a178c66105c218ba14eca390f5908d62f188a483a720dc31d87c08177113405d823503a6203441282f1093a1fcc42786390f8a0a7458685f285e302ec22681d3101a08d44e189df104a2bcc068838f0c2225e44c88b0d135a015408580e1060a0c24313890c83a702ec31f858f1106074c24e849b1661074e22680bb0c7e163c4418499046a15d408081d305e2129c408871f0c7601543c587d10c9620b44d880d112d228e426988eb0eea189c1a7894f0ea120b642b8a39107d1f4643b882c8c970e3c54685170d2a1a5c313864a8f171fe43e887f485e302ec44184a11259074e22680bb0c7e163c4418499046a15d408086110cce24ec475878b12f21e343f781d300aa0bc44ab87a7071e0a8c1a883c08f1725d425088ab0fe5126642984a10f150a761c7896b0c4e1974182830309321a5c14e85f492d70e3c34a8499060a0c24486c2e3156e086a192c3250f0d23ae3fa89af11570e3c45288878d2a159c184830302f62d523c5c79910b228e4420464b96a6178a2e4c93b110d08d630885c9104a08d447545f38c2222aa11ac0bb046a17242f988250c7e15d43088b0d0c96127457989ad01a211fc02a82b9021e133c2648a5715ed192e41188390f2224f40688b1100aa2c222f9c96b08c1172605d863f0aea163c44185c90942204405d863f0aea08d42c788830c96172425085f314c226c22f9c5f30f2d08d605d86110f16209411a8b0d11d722ac24e8af312f2264211ac78b104a184411a88ab093a2bcc56289ac915720e44bc884c846b02ec3c58825089a2034333863f0aea22ac24e8235135a01544f748ab8c2220e43c880d108fe015426389ef1155209624d84a11331203648688528f17199c05d863f0aea18442c788830c961724250878b12f217cc3c9478b8be61e322e4c791127a1724426464b889a1e6432588588de720e4275876e8b5b214c275877a8a5b19fc2e784e30f7511d627185cf115907ae42e8637109504460b9833a817718442d683150de61e2c2d683150de6184405d891907b6203424e87c50c7225e4427884d0a5229e42a540bb8de616b418a86110f1616b418a86f301a214b4088861108fe246426383db101a123424e84610f8a22a431c8979109e21342948ae90a9e08b40f58ab908ea125c05d480d8c220ff44bb8979131e26bc2948ab9045a153a3c5c5910b1e25e453b40bb8caa1744561801301761312379c5ad062a20322d6c1010b5a0c841d3878b142e1bca3c5c82511d604042d68321074e1e2c51c897a91d704042d68321074e23ac51e89fb893a213c31c87c491d718f43088529104a24641ed854b0b5e23ac308882501a211fc26381010b5a0c842968111096a0ff424b848d08c2195433f83b50d2920962d6880d8a5a1f0431d89fa8f17127459645ad8b5a14b4308880d0b5a0c44412878b104a16b45858a618c22034423f84c914c210ac3e882b9104e0ecc1d68b01030216245504b0b8b5a14b408885890be520962d6852d10760ee42d6852d10760c443f781110b0a17ca2d6c5ad104a285c4d64a87966e0a1419449ef83a20abc11548258b5a0c444f783110b5a2a1c333863d0a5a044430882b9104a127402a858914ae2bcc068847f1613043c26784c915ef06240c083ad16022a82579c83d0c6e20da543ca8713df27bc51e4a878a5a0444543849d158e08d2543c999158e2a1a500c49d106d16b631e852d0222184429485ad0f1a24641ed854b0b5e28044758796940314a431e85cb0ba222b43c88119166a0bfc2b745ad8a5218f43088a0112320f6c2a585ad14f316bc47545ad8a5218f4308891907b6152c2a781c9062216b43fc85d314c605022d6c5290c7a184448c83db0b592806296811106221fbc50080550cce14a431e8589057208ac41281c903a204644f987a70f4a15bc2ea82ff166a1eea500c52d022201543b38a7903a20abc50049b18c1a24fc41d42f18c2201544d880d1147211fc42b87c7098e1954085867f05e20d444a782269363183c41f883b03ae08ac159853b13621e9a562ca3913212a860688a7b05120a4a543c0550a5a0444308876714f2034423f84c7093a2144455c8ab0f5529e641f87a70ede1954536c355112908d629b8611130e29b431b88371092034432a8235116129b6308883d10b6034432a85d3116322c423f45f380aa17cc080861103ae253c42b82a110761954087847f030a131c3ba83550cfd14b629684a114da25d253bc8550c721f1a536c2ed1281299e27689ea947b270c18889df92ee263a4e1c7f10c6e1fda4d8c5af06a222124bdc7f5062226ba437c5af10dd25063f983110f891bce3c1878f062218ec3bf452d92f612844a086f309421e4431e84a112822a4429649af8f8e18ec42249ad8f2a18dc3c74999909e18dc4214991908a18dc42a49778c7225da4c7c7c90c76211a4c3c7a90c6e1eba4a0c94112f70c544ba49778c6e1f0a4bac49b094225be421863b0f8925ae31b885a928325044b1c4a10f222c244264941874e04041908111128225862508850928319544a0857512c20ecc1d6835b0d26177430185af0cf621bc2788a0e92c324f415c82b514ee21ba4a0c49b0942210c3c8893d0c6e050442781c91281254e32a8355110d253e4b989870ef9250624d83fd0a52153c2b7848705fa) (ReplayFast.packedGroup 6 0x17c3e287f305a620e424f884308ca0da439588071046035c3b980d3155e0ebc23f80ef01e2061c26882fb09020eb414083e313722b740dc862081af017c4d687f30f8a0d3427680d70116046a276c36907e321843d5411b802e13b406dc0db07e2045408d47178e2e154a08dc0db023514e62c185388b3303541f4848087e301640f385988237079c02c80750066001408d8598831f031c544411b8236063c1f882bf1269277e15f8b98867f16ec3354175867205d419f468d88962b74344464d8d1a1a2c326844a938f031c4f6417582ea04e21d2c3fd12a1035e32d834d01ae0ba40988ab1067e093c12583a5029a054403b84e30025270e1748131170e004a276c65b069a293427184f300ea07b4471800a89bf137c27649b1806e00e417949af87d6122a4d6c05f0fe61f141b4896892a3162c4a849998c8629fc22543a582de0e924c8c67d0b5e2be24c7c2d306d223f24c0c09d0d9125ee3118b1692a314a4363856f001206f44e2492d8ba623aa2b8c5dd03ea15c22ccc0750b3103d603a8157029a00cc25e80f4921b002c02e48cd812a1b223d1c4df14cd130e26184788a7704b4466405f80be214a189cb5f0f65017e02f853b109e127c4218b89109a0c4c58642a7875e0eb404d82a70d910f5e06d83d6831f016c0c743d781ae005a08ec05901b6016c08e818f831e023a0ccc3d70f45016e02d8199023920960c7897a811b2d5c412830880bf1fcc29d8853109e0c5c24f84a3108620e41fc895110a225dc3c887db0ee624b43d5805f121a02324a8c95112ef07dc4b7c93d13d12546427849f10860fe4251883908ca0c5c4b7877301a62544426896f0ee6034c32d84650f2224b43d5834b149a25d6263847e92df196c1a6829506b625a64f18790811b0b840468a0b060924b617089dd06b60c14486c0e112d923ae32d8974852b0b8419c830303830a540e048cd831e0532452c0970d91221e00681311302023a2e4c3550b91183e1a58a4c807700dc01d896d0e4d14ee29d8313157d14ee24f853b09462ea442188390ee611940698951077e213229dc4a3175214ec3f988530f22183c1aa834d0f5629640fb453b90a6128c5d487910fe614ec307c85110720efc42683d58b120f5229dc317077e213453481f703ae20e41708b530a7627843d5453b8cb60b8404587250c1e035c29d460f80e20664045865b12ba053427184f3026211e4024860f0015208615783b28fb7190c43e46f7823e05f40a6459982ae00cc27983f082c305842cc460f8cae2b620b8c17702e205320f5c1eb0d2917ce0ee87aa89eb0d4444a44b9801600544c843b9884a208211ac65d0ded07ae285808e8227198455840f780ba01dc21b815681eb10dc27a40bb834a065404740a1877202ec25283b90176028424f8998817702ec050860f125902862f9849f03d617cc07a8887094a25bc252831d071e23343ed88a50d2a159c1488309007e044c08a80f7046a0f1c047850d11ae028425c84c1029e0d62466c6270cbe23ac18180810ace143434b48878be6107e18e863e81eb17cc18e81eb0946233431f8abf094a03d44d78969121a074a07ac6550fb60e3c45286950ace0c24181803f01ea044c08b811501ee0b8c11183c7011e14340f880a1082e2e5c20f45f38c1e02ec466875903d625dc443875d131e15d42c785f30e81263e05d89f712ed221e188838f0c7e1954443886e919b02ec2c5888313ee0c7446648b38cbe142434844b583d222ca1dcc3b9096a27ec4ef44b5896a0ee44c7849f0c1e263a4c8c0130e1d0ab61b282ad0759263e05d8977063e2afa4bdc199011d25de3a2863b0ea912d60f583b9096925660058013002a1bba25ac4b5093e25624bac34b0cf911d63b084750ef925ae3d585cf0ea112d64ac89df12d22ea425181d3096a26bc486c589121925a63bf863b0f1d256605d88cd8e8a18ec462c9c70ea921be32a8692903b17c45d947bf812e08a229dc0db00910ee61dc853b093e14ec307c0bb138d03f604788cd01f914ee05d8b13125a129458989988773207424e881d01760ee4252892c8773207405d83b9094a1d221dcc1eb103a129429d87bf077114ee25280bb0e821efc3ac898d0176183c32a8587118a14ec43787528f7f02ec3a0858b0a520ff42b5856f0b1217740fa82b9044a1efc301481d903a25a44cc492d8eaa18dc3ad481d903a162c2ba892d09461e444268839121b075c1f0860f0a7923ae5a988cd06060c1410b80f7011d0ee605d83b90eb9207605d88eb0c7d07ae0f5890d0176127c40e490d92b218d431987c2903b1d7c31a874483d720740f584a5121a07ae0f58969893e24b20f5c315157e07aa462c60f1189243605d890c903b207405d849d094a1d7c3198754921b1d7c319849d0ea90ee61dc8758903b243431f892d093e07ac44184a30aea183c40e879910b221040eb8a06925b02ec3ab41eb83d618c43198846921b02ec475c3170ead23162c28a069157142434a44ed89da1d4243dc1330ea121de1cc82e106152096107808e835b197c1f5854e82db05440aa816d013e06b2408c34d0675203626f8b7c8c23139c30847d18016004c00a86fa8f170acc50247518026002c00a80168deb0f4c2a743ef801607ba1f5c3ef07d61094009801507a5192e009801500161bd2308c5d1115117ce307887a8bc7))) (q (ReplayFast.packedGroup 6 0x118c473847e8d6712942c48759131a29a40fb83e115f227842d788eb0e8517863a2898f0eb513f624e83a488d313ac21043cf95321f1a0f1c32f029906be2bd855e825706bc3cb89e303c606bc3cb812b0e6e20bc1b4836b0572155415b8a150da2162402a82d794e229ba0f1c1af03c61d720d7c643035e0b5c1e787890f0a1c242764429865206dc10242d78c86291c0d7812b00ba278c342847b153a0f2c16b872f09f90f2e08c83be835f01740d784a50e9d06be02e8865035e278a154c131123a05420f1c4a500b906be02e81af094a1c020d7c369025615540f187b90b1206bc14ac4cf1441081e2dd81d70bf1078e321812b14fe0a5418b858903c506be0d786d883c71d2c32185550cde06be26481af06d60da415c81e305520ecc2f080970d6e29c410342d78796202c2c28b7a852b0d6c1b181f705c20c0c0fa82b9035e16240f1c7bf076506be3ed8294825704ac0d787970e6e204c417885b131e1f2c18b875d05720eb42f2857f05720dac1b682b70c0618242148add057215fc2f2836b06da05040ea81d703a2285435886b317260b5c23486210a46078a0d7c12b0c8606bc38487850f121e54471892b09db190c1b684ed15362c0c2678b1091c7190c3a0831711c61dfa447c64314fe0da447482ad075e19bc58082bd03022c620d7c12b111e0c5c49a87331056203c3ad84fd035d13b61b5836d09d924d6095888f062e190c5238935057215fc2f28039079a26b201cc035007208a24d6c9e309fb0db41b584fc9297116458249358afe1794380874f0551247626e84e9118f270c3318012825704ac463879710b6263c3e548c78256190c463877f0f2a238e1b4892a918f04ac447c88f159a1f22447c2b9131e1c443de87b913c60dac1b684ed131e0174343c4a50e890aa615c87db07660a5404e8608825704ac15487090f0a1e243cb87950c862c4426784c9147e24ac0fb835b05c20c14070868706da2c0a343c8dd0b66043458283ac821b0624028810c855304ac176888f0e6620ac15c858900aa26ac0e682a913c60adc343488f82560ae44f481f705c215fc15c89e306b60c0c0fa8292825701740958865894a1d02095c05d025603ea14ac2b90552278c1d9836d0d9104ae02e82b913d207dc25282e10fb6278c39f88dd06b616bc2e183030e86022c1a4899304360a54125828f0cca09e403b84b881f712943ae40bf81f604ac05f476d81c22c6a22bc8ff10ad0f4622b84fa879b0f341e8855a8c4b11942c644b3896611a4094447783121ac20b6c13102da2db405f80770c4a11dc4e1405d874e1a1423d811a805700ac02e46bd806e1af22d5c4f30b551c5e52d894a8037006c57246f18cfe196c4ea468d87a20f2c29f880a8c9b16442e9898889b307a426c45fd89c61db2225c5c1089516ae2e886808237046c3f944d98b22174c578442f89e6138c4f544218cb6231a08dc11b107106be3218689075e0aa415b88dd0db20604358842f0b2e132435b411b823610841b4836d06d6136442887c50b562c540d745ab8e56201c411893d09d913f646e85c10b660adc44584c90db113b632183b303121b6453f8b011631136600487568843046c4288643079f1a241d685fd11b9046e41c80090eae0f3c08d43e788ce11a409343cf879e0d2c1aa87dd026f0d8c09b43cf8f560ad41dc81f7069a09aa1dcc36310c1083621584af09b1046e004875702360d6c1b483630f8a07dc170820d05f6283c06883b3021224f41d8c0e110c908363d582b5041a09ae43f8772841b0d8c0fb865b06b60da43e282e1067604cc3d58339047e03441068aad0ea20c0c27983150d021e442d782d8841b196c19c85a30b56083431784c71739046e004875701a21cac4038823026e046c3ee83af0c9e0b540c481810656279c520868b075a2184258884f0d4e24f43d5868d15c21bc442684fd07ce226209bca0f075d046e09d88610f561dcc32d821f0e5a046c3e282d3155e03a41d8817d031209ac2718133079e04dc340426b8cb6022c396880710461d444e1826b08421e4400c89ca8763196c068872b100e208c56f83b1127a0af413584a909c604cc535842b0d1909ae32d808b0e5a1d444e1826b03ce108208dc7730cb6087c04580d10e5a1cac403866705c21c940488071077205f40c083cf0ea2270c1358595084207b40f3884d0f22161448e83e70c9a29445258617023509ae32d808b0e5a1d444e188e300ea108209bc07504d604da1e7c4e317350ee61d88109054624f40708315060e07d4109884f0bca2ce442681e916ed0bee32d821f01160b844c9881102660ee2153c52b0a99087e27981b38bae1a0208dc44b0d11036e1e783cb0ffe24643a5409b8c4a199433189ae80130024429405f875a0ebc400809b050206ca004c4a3135a017c3e287f30012214441c82d30c860da424f8ba91086119410f864305a60da4310888f05f50026251800881af1794576400980be1fcc4d6800901ae1f72004c7c505a620e424f884308ca0da432780090ee6034c1d7847f027e0caa004c64f0f8a0b4c41c849f108611945d483690276046c3d583550012036c4268b89043f213c2c78b170373147431040db8b22174c0f4871680130d545d4800901b6079c1df81b88237193c3e282d306d21cac4118101023506e62c8831f043d046e0ac82a681af) (q (ReplayFast.packedGroup 6 0x20f43b7836b0ecd0bee17d849b07a509ae15c826a85f70da41ad83df0cb604041e983eb04130d3410482fb0f890fae2168a9108510bee17d83ea885b1e442f0877c885312843b943d381420f4a1efc65b06d20f7c3bf80550ece1d943e2834d04110f7e080835b04aa02841e983eb07be1e44507882087d70b8432d84f1069a12d4340833902e6168c556830a87bf028425083d380ba1a141d3878d00aa1d9c08d84690edd0dae064818507f2012c028836b0a4a0f4a0f1c07103c626f2167c3df081902960528851014a130c058c4a1107d02962148801014a0b3c058849b162a2042058c2cf014a10a4400897709360ff4058836d07d61e421b6c58b0a5215ac56786c70a9a153c44482e706d90fae42187c51532213a1b6c59f0c5e19941f540b192d2126c1fe847b0d0a0d6c058879106da028441188071086213c02a858107f2103446e86d9085a12ac26b859707db148c2ad436d95221e42167c4a1014902c6294858b0c31029e2be85890f29029634283a7014a028408d40a58852200405281f706c6028402e8a690f1a029c30787c0814f028402e8b13147e20f2052c0a100ba02942c880a701621f045908931106e1dbc5a587a703d22d2441e85290a0203ea058c05d0c862c4c495883c814f028402e835b06d21f04170831516261274182883d106e03842be85e507f22b6a052c0a100ba1e344f183690f820d6c17080a100ba1e3402a83a7057216241158b4b03921e9c1b6876f1326022c1a4899b0f7617542748077126e27cc485824b03820b3c05380a5061601fc221815701620fb21b6c0a100ba1ffc40d872306d910a640489610851037606e8156902321fc408884290ff0da43e248658f22213c18a893286d70dac552810890232c843e2480988522a74250884c81b3036406e8016895712ac235848e8853028402e8429107d183e5908a008ae307d42764429953a20ea179c0ed085215c417944158cb6183a1e9c5e50afa156a018c03107a50fb61f6841490031a141d38801100b1294050800886db16241b682b9100a2aec46e812b0895201615c88dd0b6617043048abb12952006050805d0faf1d4c25087568c331f5c59545b589de137e27084de81bf04c419780df005a26f2261c0a100b910a631a8619128902f605e84c28093002c00a804880df0b6c32784290a6100d620b806e803700d400d459d8b6a1672037c08100dd1db64d888e083f70de40fd4631888a260206bc63101ad006e049801a8e2f0d2444346a58c6e2de22cec6510b390aa61a482a885f70d3417d411d800a047223ac43d08e91a1e0508b848c4b162c57440bf85ca02fa10fc355043d168631b862489db18dc5b544df8692231a25ac65b1021106e1a88b268797028440243b981422002136c4e509bd08de32d841a830f131c241412b830e0eca05cc6170e2d017e01a88a480bb02e4095805f00ba1a1423d849d094a2c5413683cb046d09b61e5875a817304ac02f859100ba02e424e8b15094a13b425a83b906d209b443087a887730174095805f0b2202e425a8b1507721e6a25ac5d3116e12d21dcc05d00be02e40958b15094a13b41dc81f708d21bc43b244ed8e8a28fc1b481f7125a21843a140b98d0e017424e80b90afa168435240b980ba127434383690d4a02e43e587bd0e221ee427646a590921c9c40f880309d91a1e343857d00ba127425285a10ea91a1e02e849d06d20174343805d094a02e43aa40fb8a9a1a942ea85cd0015017e02f876d01f621523b6c05f00ba04ac3428abf093a0c7c18a88450eb21f1c5ca826c81f715f4342805f01f62e5402e849d108a16861fc80d681f7017402f812b062a18fc24e8575108a0fe406b80b982560c541ad836303ee0b843b6830480bf03ec05c805e846f211c55487c880bf017409582370b42127406883e1144620241b4880504da063c074881f1006160c49381df00bd202606888ff0f85168602e812b046e1a1c24e805d02560ff42d08809094a0da43ad858f12f6082443083550e852026252847b0e7e239c47f45a1894a1d5211bc4a5162612743ad8aa3108d02e602e80fb0af20f842d080b910122c7424e8236901328fc0fb8b5f0f3623ac29ac5af118508de28f881f10061f0c47489a90a7a2abc15e820103be08da05cc05d01f61684068810102560c5424e820b11fe15545af8a3f13521ea40fb81f511d6196c170830702f214d405c45a18b4201723dfc4690ee11686252849d17121d5229ac5a10a6913b62768b488d670cac344895f0962266207dc12b01f6215c397880b104e1acc3df8b4910aa2c4c44787c68f7f209c405872f09d91ace02e84a50eb103ee07d8a9d08ef0344230c8ff08c1118e0c0847681f7017454e80fa8257118c02e812b0d660404333847b101207dc5128a3302fa1efc3b0480988d217843b0877d0de30ad443f46b388c6219402e45e18cb60d2c47585470b9e19fc26d88ac88c7118c02e812b00aa034408086670d0a11ec35983cb0de207dc087817d030a17843dfc4eb02791bc6234892d143e2b1c3b146b38202199c23d89ab143e07444a7880909d610841aa86f1027a05f451246038ba21b6a2f0ca3f0eed151e273891288c7017409586b3094a11ec342805d079617843ad85890572179451f81f705c2118c2d7860288c7196c23d88b70a8e19ec317873f098e) (ReplayFast.packedGroup 6 0x109616989ce87e31f741ae87c485df131c4be41c58d2a071418542d9962602342fa4299860a0c2c18a8ab710d204f2024c6930cfe12ec5d2867d0b3e0122141c5a9053217d2024c4250091071655b821b02c700440e2862f097e11e2094c1c500222d8a041c46708fd0126009804881032124467885080e714242fe406b8caa19843f1401f814a007c39d8833102e0b64052801f10a6028440b873d10661cec3f280810c82198c3328b7d084e01cc4258465082a168c0a7866f10fa2a6c13f84c70ef621a403587b3127e19b4045834900ee21642d78153066a04c449b81ed0dc90206052801f06b61f9442980a1102e1cf4419873b01061234232841502521f3417085a31622053c26384c9099e134c13f877b10d201ac3d989930e4a0d24040899b0a1e2df422d851a80d70a0c0354129814a007c05080d108ca1054419873b06ca03b423f84c90e42042427f81891365020e00f80a5109601ce0528875003f01cc00f86611046201c39582d90fb9007e039801f08ca028441188070e561054041864906be0fc2041c0730252028400f8465082a1cac403872d10461234176835b0fba0b840a78b1104fe134c3b982ef0f22058c3d589930e4a0d24040899b0ea21434041869885df0b84080831505de243c24c869902e605ec453833b0a1a0d242118250890705dc260850c85df0b840808315121e12640b989bf114e0cec3b9834912c9007e0398823100e1cac00f82d986be0d8417741638b86029441082d90302062456a401f803e01cc421835b0d2a1a4c28480830ea1007e0398b1109a61dcc26784c90e56201c41185a3025207dc1ad859513261b9c35b88790d5a0ad42e183b308c60a1c00f408380e62c442698773025207dc170872b100e1cb4411835b0832058c3d5872501160d240418ab10bea005c2aa8865150a21342c5882882c701cc39588230b4604a4176835b014a0ad42e183b303020e0413f82870bea0b642aa886480e7028403986410cc207dc1af836105aa291424e8163007616dc224814e82c727fc393881f090502d622484b280e704a41ad847b0202058c2468b350d2a1a4c27b850701b616dc13f828905060d7c0fb82e1132e023c3068235162611ec05083b302fa2c4426984c7091a1a3c070810510ee15a44a688ad0ec201cc05a82f08c1b11ec2d285f48b6f028401d8465082a1234259814e8077123401d406b8b862c04035441582d616da0b1c12906b602940b188cf0d261834589878f05721054144858905251836094847b108e158c3c7841504fe0d7c2fa81f70b4b16a42d285c5914e02f41784563962a21142aec5bb1185105640f872708290236041831516a22d54046441585720ecc0c08129014a0bbc17682b70701053e4ff8482816b02f423c80b5029d04a6094835f06c20d7438887b90f7a0bbe11c89ff099e2c0420a412982521f141b383651046201c3958b01052a27fc5818a750dc50a3606880a1021e042417780e5051a186c2928ab313710a362b184030ab904a60fb86610252191c30b860d06b618643de87b90e22034446786950f8613dc44c897d052a16dc33485c516060a3230cc35b06ca0d9c14a85c48bc3191c32284148b8b18342e28449119e12ca2e2c0d10c8e19142d18a7a825307dc330835b014a04a43de87110e26028446786950f8613dc283846510fa2c443b284c70b4616dc1c0827f011e21a449f866d0f8e16bc2e1879b069226740388ab102ae1bfc01685a113e61f222dbc1670921168e0c482bd076504a61ad836506ce04a21f8cb0116222a6c267841482531984467869509ee2c0414a89ff0cda1c84052812902c6207c1f889b714e90fc640f83f08b2f0344280c0ed021113c638f878e89b301cc05444b3888e2b8c40f448396020a5420ac88b160629d2202c4c111190fc64018727111501ae14386e70d5a007e12c8257003e01aa146c28d0809058e4038163102d0fae4ff85b71116133c2e2867282c7233c401414395ae120a094c73b0e561c9c33088ce815b134421584b3028901b635786a9067a1b140b1806d0996050c056812885bf0b7c12188da87a7196400943638cc62e1a17dcacb0a990bd616a862085e7022c3cd4209801a0014387413785ea0bdc10182011291029617d849b05f60d8c10480a510020bcc1e983eb03ee21843d5864d091213641aa813687d70fc4326848908290bce1b1820910020f4c1fe83eb1626163c42182f30f890fae42688431712213a1e9c4a105f70bec1b18209014a0ff41d380a100ba0fac400883712621dbc23481f70c9e24ac41e8b130b1e0bcc3e04369909a28e441c436386c60da424d84c310710da624e836384120294400836906c607dc53483d2896b1e34238c4a10f2110b624488e486c70d8c1e9c78f0f2218cc02e83d286c70d8c2508471141e13c420a89dd0f550f7e2e587ba86d30294400836907be07da1f5c68502350f7e4b780a100ba29a41e9c4a10f190dae3b8876515321dda1b4c96307a50d8e0508368841320040528363041207da1b4c05d0d0a0e9c3c6811b08d224b43b787a7030a2082104c20909360bee34283a70142127408d420986b60da417d836b0cb60404104835b06d20bec1b584a1141e196c08089290f8a0c54170830502e60cec1a587aa86d71a14050805d06d20e9c41b87c110361ffc08d8b1308d2))))) (q (q (q (ReplayFast.packedGroup 6 0x284052801d0cce000423d8101173e11a41aa81f705aa127408c846512fa10ac06d80b48233034400e866700020e9c393881f10061ea45a380b9875606040c482d501720ca41958241067a1b1437483e7041a11fa05ac0b501721884194832b0b3612bc52a40b98ca2194c05c406b803a000403587651642280a035c11909c613cc263806b01a2000423d89c71446201c41187c50ea20ee42ca847f08ce12141f083dd07c6213443886250402213a08cc0a500d610ec00083a70f8a0464097cb211085046645485af0cfe0d5421081630ba2172c3a888b308e614242628695025e04620b1c7ab122e2132035c0a5087600041d38b9f09d611a41aa88a90b5e0114035861102c6140c59a889110e60a7c22f83a302de146a035c0d1038a2c8403541c58f52245c42241638c22172c1754045919e1414022816f1122046614f83a2820b0b4c16a87b4808b233c282851b10e610d422f401d803a214408280d102c61e5c23d882d135607240e887b1008a220c2c58529023215bc07d82ff1669011600080d102c61e5c15c858900aa0eac42d849d008a21220b1c49d08ae2122082c0010f962c84555401d820a1cac4118807000200720a7c64905e904160a7810500020ebc0c083ad1626028458884c9099e1274144803b13c61e243c28b02820b053c00083ad075e058c0508b11093a131c26484cf038a0a242be81048513278c3c74163862a127431f857500020ebc1d68b110992133c0b181c58302203c41587331605058e58884c70142158c082c3f908ca05f42d0849309ee0414226851a829f058c000814e82c7000424e81630f721c443de801d875e0eb40c0801c829f1f1440388230e560f2c074814e82c700041e58b21006e03a440f8803029f0ab40a7409396421f22022c17d08ca18dc1fc85a10926103c27b810308aa25f4263851a803f0e64181401d852a27fc581400182c604ec00e80a5003e000442f83a701260114144832306ae174c0e24289808a02940008163003e217c3f2834b0de21eca022c001014a0074232801f10be10ec022867e82c70004052877b01260074232801f10be03440b1834d06aa19e43d980a500021f941ae87cd003a007c23d8101125205f409e823d962a0716551885882c710ec4ba867e8127007423280a5003e000442f843b010319ec022c4c717450076052891500030004232848d014a0d6c022843b0d2a13dc43780d10142007c23d8101010205f400e807308fe131c34788a9027a03842cf8315094e22bc16c40738d2a21bc1708073009205cc0bd834b114e03fc008896481030004052835b008a10ec34a84f708ca0344050810f091e100444c40738d2a21bc170849910ee012418a8163069607144b285690b89007600080d108ca0284052835b008a10ec34a84f7092203b43e28b35003a2834308806b91fe1f1a00ec86f0b3e006e177867a800302941ad804508761a54437801f08f60404035807303ee0d7c1b0808102fa06141d4800110861dc428384eb115204f42cf82d8800306240c282ed10de029421d8695119e1424285872b1046283c11e846306aa1b0443c80ad0e5a208c39580d100021d442cf82890cf6042c26389c708fe121430f801d048626e2000c427003613cc08588a90d7a16bc0008ae504b5020603981f706c20d7c035835b008a0bb443780a508761a541d3809310862cd42838729103e034408482890fa202043d484e70bae22a2040c25501021f442cf867d0cf613ac1ab4093814a10ec43788cf0d2a142411e872d1046142c17680d10212043c1448751051a21e41aa85d70ee619ec26389c7028e024c35e428d90460e9c12a80ad056a006c1ab42898b3e17bc33d808f098e02444e386bc803704ec21384f300362354454423d974e19f42cf875080e702941ad8045087601ac03982e100920d2c4948878815b07740e8884d162a1e4204cc0bd114d01ae02280a506b610ec03581f706ba1f0c46783f080d70114052835b087601cc03587c3119e1f12039c1850132283c4218073069a2e9c33e898b0ea1026646787be81031844422806d83ba2782035c06b07660344087809906ce0d941ad804510de1774052843b0d2a210c1468509109e08d43a88929174e0d2c43c406b87660344169810f0132042405088f706ce0d94191835b008a029421d83a7119e2cd4234881f0ee21ac436080ad12522d1c036834b133a151c00c88df0df50116068801f08f6040402286270cc201ac1ae87cb010221244be84c7076205f411e4081803e0fd2022c28901a2007c1ad847b0202116c3e582e1008a05f4040897d098e08f622b813c808b0a2400f845b0f960b8c172871d05c21f8c068810f021211e456980e106be007c1ad8797062a0c240fa821310b61e5c0228019102620bc050892907661ec415182bd03ce08f455285750a4a250a144c47906b6028434a84f70d1e007c068845b0f9611e425980a506b60ea434a84f708ae1e5c0508465082a1cdc417818905320e04144810515c622641ff822888af2c5422b429986b6007c259869509ee21440c2877908f2119422d87cb0e720344050847b02020c8c23f84c70d1e038414c44b386b6007c22d87cb01a211e423280a10d2a13dc24880e1060a0c54492879688f30d6c00f80808763034400f835b07660ae43cb83b10211116e00f835b0102) (q (ReplayFast.packedGroup 6 0xce4141869282cb057402f416383a223ca0aac58b13ee128427e4127811601dc0388075113e0664316899b11bd046e1bb832b02ca1a2a088c5df07d90436127881904f104261a4878104962e82083c5911311040e050893b0caa046a07ec79f14c6287205fc0a5108200043af40b98d0619fc32c8906815f105c21185da8153084440e40a382d20f2a01bc1f1005a00a41a7814c8067075c1154019800212d400c8685008a00dc2e480a3062a2c5458984a10936210c5078773109a213c06480328147006402280370d0a172405740378caa000400e8839000204043b788e7030a127441b85010f820c5458a8b13107620f4019c0a3021e02a4084401d86aa087c296867c80330064238801c8033007400c84a1006e02e4019885081530d6c2dc40a3821203842b8830880670c54080820b0065023618a858f042624cc315856e806712840fb8649008a0404396808d01b200cc49f884c80670c540f485910bc618a401980570146222417280bf002606b4129820f0c5e1384047848b058e01c42a18276811b283c3b9880710461cac0464037803a006418a84a1008a0e9c08083230cc20b841cc8b73093224cc24d811102e606ac50788a70676093c12f82690bea1ad40bd83010a1a105c22e83950151006605c801903ee03f401b87c481fb128400e403786ba1a1c01b80ed01d2212440f88030465006600e8019015f12843e284a100021dcc10681c480330074022808b09420364250834900020e9c08081c510a21f1407682d30206213407e801900ea0f2c2dd858311ea0d941b3810d1376030c23681090dee02ba07ec349011603f400b84ef05d205b2081c1e90b22178c31480fd8692022c06c801705d2137c0b640b989360072046c235075d015e2e682a6806707a431483d90de90076000883f006602e400080c1020201143c688e70186015c1d0839f112602441ad83150ede00740fb8249106e0b5432480a10ffe1c8c40d83af0302040c0838b13162a20f441d83f90af2124c167846b150e297202bc10100021e3418a80450ede0924105883710722c4c07e8b15107a023441d82c700e2049c31382e50d2a1c1c02b8b60824f15c4181408d811a224a07ec3150112141c2d3401d8cc20b841cc8b730222022c1a48b53133603f4558801d0e0d02e601980c100021e3402281010f82092441b88e70ede02e40b181f681730004045834902aa05f441c812705520e6c1ce8707000a079c05c4155800205541d741278cc2049c34a41558692022c330835b171e2ac43838075024e05540b8850c82ab12ec5a64127811619841a48ab10e0e079c03a89df166a141c449801d80ea079c16389b5003a26f421c87e88067000441f80330002092441b878d062a011405087ff0e46206c0808b13162a20f441d857907f2147c0aa8185030206243b7811103ee192416a814f08da11ac276855b07ca0a2c35886c10d36049c51d41118cc20b841cc8499069204420aac001049220dc3c68315008a1ffc391881b04aa05540fb822f075d055624c80e1021100ce02280010f1a1f04124883701da1a1c0fb8b2106b620e459a8b8f0a0e05543308001030a1dbc1a4808b15621c1c00281e700ea277c44982c7137a26d401985d50fd105560008154849300044fc423d8b7620ea11ac36104720ecc26a84cd160508ce16a864904720cac1d685650cd908be1af836105aa1924050823907660af403e8b010cda1b5c4db846b095e053c19681bb048d05be28f857902dd0116022822f09421dcc37887aa845f0114000876f0de21e9a106c185039d080600081e388521dba0e7c0ed019204220e2c451107105be0b78692835b188c0d640458002011425a8001062a2c540e98abf00020714250884d16be213a0e2c83b16be20f20dac1dd11e904be27784e10ea102c62be860a808b00040e280b1008a1ff40fb835d0942126c09740458162000432a813b074e1bcc41c867b084201140fb883702c70d7459040b18002058c25a81b503ee02c40e788508163000405884a10f4d02c600088fb016106d600081b512c220fa0dac001038a00040da81d38f4e12843d541b58cc20c8c0e988610e56208c403818903020d941d486b10da611042e186730cda1784218825904b606d412441d383a61284000860e83a706240c0817d00020d6c1b283a9171e233c34984a110361c8c41b81d30d620b4c07686d303c620ec2e381dd05f2095c22081b70491078e41b85dd0a0e2cd458683fd0a2a1a9441e82350be22ae43dd8893045e08cc26c41cf91f61eaa0e2c7d30f81058e0b184a112521eaa0b7c5dd16b1058e00083a7168a0eca0aac501106d04660ef81ce8173023c43482c703c5027e0aa809f02a102d6200896c8067079c03a89df10d209cc13e824f0bb210d427488b90a36141c047401d80ae079c0194001803a0294429801d014a02d4052801d000212744258b21047a1f3205ac7990002278a049ca71045207f4552406b8126211a024c0cb1665007600e80011261007605a8773016a01ac052801d0876199c02481f701721eac1aa821f0cfa19fc06dc4e312d502e6000872b1046201c06882b5017101261a6839905c2012205ac06b01a2007405a80db098e12744be877081b70344052843b08f60e9c080867f115212743b8807306ae174c47f877480e70e6403940b581a2) (ReplayFast.packedGroup 6 0x7f457e84fa80471fcc229879103a2034c403882300aa02345328209063225042a589db07b6019c011404590a2011405287f302de09b405c87ab04d6128c20b426b909a02943f9826b0f2209340b7826d01722d7c3d5426b814a1fcc0b7826d0172108c3d540b986a202e4480891f0cfe005c2eb83d282df02943f98657059e1eac0b7867b0b96213413587910847128c3ab803380aa00ca135c65702de19ec2e5884d014a1fcc16787ab16be09320b7c0a50fe6195c16787ab09461d5c0b7824d0f220154019884d0b960c6424483768067161c019424d86360d720b7c0a5011a2d7c426408d8fe6114c3c881d100aa16044fa404590a2214c49d84a30eae01140b787f3011a00620b7c351059e09b4108408d92a609aa022c85310a2128c3ab893b0f5602343f98ac7008902363ab808d049a1a52046c757049a105c42681dd02de27dc2ba81ab011a1e4402a8033856600ca046cb5f011905be3ab87c5145a1e4418d849b06ba05bc42144178eae114c134ca2f0f21093623d835b071e1f1459081c4834b278c1b383650255065615381a5032a0f9a0bac011049a022c0ba4005800a09a2153c005054d0a9600282a48527001414941eb800a07aa146c0050519097e002825e821b00140864109800a0422093c005024d105600288248063001401841a5800a069205dc00501750ffe002889c87f7001448242c3800a0b0a1fac00512050fce002878087e300143c343ed800a2af2111c00504450f9e00288d687cb001440c4335800a2342199c00511910bce00288be839700143a6414b800a0fca071c0051145023e002889e810f00140474085851e086203fc2590632153a021c0550396042a01ac005069210cc21e8075025a052c46b883504fa21ac1258335066600d4047403f8f6a0bcc3b2400f8002038c383400d89a6034c5924005800a003c0068017010e021403f800f000a003424e84a1094a1bec449870f00861b7c01f8a390ddd010e007800d000a1294387807f010e02142508893093a1bec021846512f22c3437743d98566058a141c555141102a62aa828280d702a4035415582aa01aa119c23300d5079e0f3806a82db15540b643bf8aaa2842046c08d00d50dae2aa836a86db0db403543b1926601aa1d5cacf00d50e961d2806a87530efc03543a392a201aa1d0c555130d0e7e3f6806a838315540e043958aaa22021c0cab900d50dee4e2806a86f315542f44377916a01aa1aecabf00d50d36589806a86971b1c035434193e601aa19ec7a500d5085e10b806a842b085403543258bda01aa18cc58b00d50c2e2c7806a8437155410d43018aaa17d217ac57300d50bbe2b6806a857b15bc03542898ad601aa13bc52f00d50966294806a8413220c0354043801e0034002870700021c6c18d870b04b200fe01f82ed0086088454c89510e6904fe0eb8532814f034c23f404180aa268201fc713001e0014006820904ee1c4c01f80410412029c188830906b60c1c315864f0142010c09f4209801e001400686fd014a003c002800d0dca1c4c043808500fe1cb410484a1112509de372838f06222d5a104c041001e00fc252820900021c6c188838f0611096651c8730827f1a242ee857313ce01aa071c4a1002d029e3898087010a01fc020800f000a00fc006896705c221dc39e830b0706029437e406b909e129442780e300d6216c05387950eb609643fb831b161a21541f089790c36094a053c13f0eb6015411080a705de1d6c13b8055074e0a24035885b109e0284415880f0e661274188884705ea134c26484cf0eee0c0442e8643124a042c0af80e101ce22f43f08a4114920aec44c8b0107c60af2180c84f03460c443ad8735120626943d782a314390bd6035885b16221d6a177c75b109e1f2424e8b23108d09de42782770eb50a263ad80d1027d01ae3ad884f00d609de3fb800101c501ae427806b01c504fe42780e3894220f2035c84f0eb601ac42e843b01c61f2424e8425108d038e035885d109e27dc17a838f05de164c59a85110c220a24454406b8eb60344427882b101e1cd4399806b0f2a28e402a885506021f2424e831115ce211c3f084650c9e11fc08784c702fa09dc1118777113210ac3d784cb030604fc1f180e305150c06427875b00d61e5402a8a9316461d6a035c75b01a2213c24e8a9505ea1f244be84c705321f841b9806a85eb2a543ad80d1162a23fc42a42ef8caa0e3c34a42d9812e103a167c35117050af6538887085530d4452642a787920f0c164889e854b0c44192427786a609dc33f42998cb60d1c33f4293863206920f5c8bf03d50a363c081090496052413c428b85aa0cb213bc6830ba209da144c5cb0c95031609180c484ef196432b864a84d30f241e1838d1139037603a80dc84bf0d24084815284b3029400c885c8397072c15242538b7614e2124c5670b2508d61fd81ff0d7908ce294891a845f028416a864f0c4108960e882b304b506961e483c1034a227a109c64f0656236c09081231399084632a867e82572c0455d82d111162c0c09541fd8bce07f42b0420d80a6082e15d822881f30c5c07c849883e3074411241e78a52121c31741ab892e0ff2067c0cf139106662c08292830b0fe42c081ff05a6028447e82f90abe23bc1bd837901de14945c0417b8676097c1a0417185760aac445416d8cc2))) (q (ReplayFast.packedGroup 6 0x21b204fc2d5004619241ad801f069e08e42638151023e0caa02dc01f0692022c0228017026216d404f80e302a10026004817f00b3128c3ab400980b602841d3817f0eae00240b1805901ea213202cc05b01420e9c0bf87570012008c0b1858311ea072402c40f5803e07a402c405b81420e9c0bf875700120c7c41c802302c6007c33385af0b7621340f4849f038e041c42182050ee60d241eb805b022e045407a80f680b320e4330801f0046199c339800d098e1dcc045834907ae25741998ab1002e016403a80f513be105202dc01f0692022c02d83330226005c08e807513bd058e3ee82d5004602840bf875702c6192420e884d093e164442184a31072119443685af03721532102c4650181058e01187dd0c92007c0f4884d127e008a06fc24f0b9a09ea056c4d31649026610d8302812b177417a401f80461eac5a580ad093e007c2518838803f11ec42980df109a008c3d585c3015a02543e283170cda0ff442180230c921f74170801f03ea058c12c8319067a085c10a82f104a202620b1c57d07f22d3a06fc2050f5502b63d580950f8a037c0568757040a21342c8816281bf1eac06f884d040b160c0ee80230b8623d206fc7ab012a1d5c3e280ad162a27dc3c889ab0fe5030606988ec812b008c3d585c3012a1d5c060884d03ba2cf446e885301be1e4400c823081bf008c2e185f881831d5c06f80c102c728b43c840df8eae07443c880c182fe037a04ac10100461eac2e182051046201c39580950f220744159825704b60a1c060816306ce0694466882082c71fcc18e863f041215d40b140c180461eac2e181d10bf2213204ac0230f56170c1028823100e1cac06082b506ce0d9457a884d03ba128c41c825b076602541f540c1863e1eac3f9821f018109a6251825f97520ea210fc1dd00462cfc1ae42058f5621843d580230fe6081442685c703ba087c59e8231849a1fca10fc7ab040a2134011879103ba171c10f88f907c220e415984a302821d5a10fc26d16422cbc0e2420585a6114c3c881d111fa0c6431f831d145a1d5a0f9c2d311fa0c641dc81f504b20bbc2ee80a10046190c34440df88a61fca060c453109900963b9808f033e0e1c1c28345011601c406f80c1029a1c5c1978017137a10fc0128a368183037c263877301160e24429808f01220e0c3e2835b01b220e416980c10046190c31a88070e560bdc4af86890cd605a4525844a81bf1dcc04780710116067c1a2815704be0f5c06c80de830f0f941f38261025a097a0bfc0a510a605be110801882070c3411840db8a62236410280e514a502361b0817f075d020e2e588a880bb0acc0f8404585ce24ba011c045107221440508023074e0174000810310a61d5c04187ab011a1dcc06980db0f2205bc42685d31152131c23f849f08ca210a0b7c0d30142017442981d707c2161c2a0853d0b5e186c0c388a881b72bd424f884d11fe210a046c7ab06aa087c10880db0cf9020e022883900462144041806d1099020e41c80010eae023457a879101060c5c05c87c48107028402e885300021d5c57a879103e622a426382af03a218fc24f85751086271c23283f902de123c24981fd01061f54115816901aa07e402989b883e70ad42e885cb0ea212a40008757014201740e8849f108611940b7c3f90afe1cac411848f092607f4115816909fe014c4d940b983a2184a046c25904120c645d48317063e0eac577834a8047011441c88510fe6008c429893b01720c7431f857503e61eac0b7884d08a608243c8808d110a08445d385cb06f21d42046c31d093e210c10483f9055220e4232863f0aea0284395880710460d4c3b980d3011a131c26884cb115216bc2478493022207f41588a9e82df0c7431f83e102de131c45485af11f107ce1a8841b059e08445d3884d0ea20f841bc8991049a1e4205cc851008a008c42987f310721d5c05c82690f56106c59740b98fe6114c0f940238fe620e401180b90eae07ce068884d0fe60f84597824d03e6131c24241f38af2147c1f081f30a6a1a0a0f9c3510be614f205cc84d093e210c0f980b906a61dcc06988fe817319fc32b80b900da1eaa0f9c84d098e05be24f88430087119443340238fe620e40b784c7004607dc32d8237068e24b45d285cb0f561d4427184bd0ee607cc06980430eae127c421808d92fa20e2021c7c501a6201c41184530f22033c53285890085008e41c816f098e1fcc1e9875701a209ac1a883530cf21eac3b9848507ba023412c802284d71fcc0b7841709521964271867d112a1dcc2d7826b0f55105e20b867d174a172c3a844178fe603440b786230cae19d422987510f22109c279843700aa1dcc2a58551021e008c18c81c902fa1eac47783f10f890f4e41c831d093e210c10484c70e56208c232864f05aa028431085a108fa271c27c87ce85530744229879082df1fcc395880710460a640fb816f0cfe19ec15483530b5e172c2e887ab0ee61d4425483d3063216443c881d105660894502806900c61d5c12b849f0482091442184fb0b410f4e14c81f70cfe19ec2e585d10ea212a41a9877305521eac2d7826b04db107c3ab426b8e56201c41184530f161e420b7c7f3053207dc31186590cae1d4405c84270ba22dbc3d5877300471fcc229879101421cac40380230eae0c7424f8209108616041fc85a10222) (q (ReplayFast.packedGroup 6 0xbc00b831909461d5c12c80230c8600243c8872b0936210c1fe858900fa0154085828901da17741be401f805e00f402c87dd002e1fcc00f8319006e04bc2da83ed00ad00de017801f011603641a181270136055c02d81ed006d00f600487910afe005c3f9801f00b21f741a18023011a214c330838902da1a4c34a804505d202a409f8337109a10140f680750079023600b87f300b21f7404680090f2215fc05085e50ac200bc23d83f903890236004879103ea07fc14887c480b3008c0178649127e2134580866d00b201f400487910b12008c2e080a11046201c3958055011a07540e680dd07f22a9c57d84930bfe116404940dd88a200ba046c0090f22015403e802f028217fc57d845080fb00243c885890b5e00bc12c8341063207241bb84a307b61d5c02a8141044e17fc0fa840b07ee0af200bc02300121e4400b87dd011a24f41d9872b100e208c4f1836106be192416a893f014204ec017847b003e0954580866f0cda170426b84af095a1624310828b0376091c36a86d70a4e01f404e820d0aae1822046c023002e1f7400487911046201c3958773006b293c046812a802f005c3e28009005e1e440528853006a1dcc5488058806b0e64330802f05c2007c5c6849b09061a5200bc823100e1cac0048791004606943b9893d005e007c4f289e307660ab447487dd06b60d9c0be885301160d24089801701ba01d4263812f0b2a00d402f8957109a07b406f4035856e1a9c339866f0b82284a017c0090f22007c01186671046201c395883901ca1f7407a8853005e1fcc000893d0eae00d40d2877301160d241eb89e307660ab41ad836702fa017c364811312ae024400b884d00ea07b429d815701be021c0e587510496261449b4035805e1fcc01180a1107200043ab8009127a03d442980e50fba208c40387c5062e03e424c884301c227fc14a8b010d421bb407b8035076503de01787f3001225a201ac46502ba13fc248402f803e03943ee80f510a619841a18389133a00d400b8045113604d41f3811f004620e4017877309a6034c4bf817d028900d601780e50fba03d44298389003e0d0c3308007006a0cdc2028694806b00d407287dd003e092c07a885312fe05f405d8757005e1dcc41c80d3001224943c8403581ca1f7400f824b059203943ee80f510a619840f5883910861194011802f01821dca017c0e50fba03d44298661003e0d0c1c4899d10720024089801700ea00d401b803d049603dc36e8087025a226c0a6862b07ae00bc2a8810881ef03943ee801f01ea214c330834307122674089801700ea00d401e803704c625fa01ec34307ca09ca01bc34303220fcc1f38b98806b03943ee80f510a6198400f8343071226740898017074e00243c881ed006a041c0ce83690ead00d600f81ed005a045403a834300120a340ab8037006a00f207ac0e50fba20e400f84c30fe603dc08680f50ee5045612e83e4821b20e43ed802282132cbc3ab4107803e03943ee808b0046199c1338271066e04c40998017130a20c207bc83909861fcc18e87570046190c4a0887d0ee603943ee80090f22007c07b82a3030e0f9413184c704ba19ac2dd884d068207fc0cc40f781ee20e426187f301ca1f7400f8343078a20e426187f301ca1f74047809106b60c743ab894105a6028400487910046208c40389cb03b207cc42640f7803e03943ee80230c8620e4261887d0ee6022c3f9831d0eae00241a183bd07e6042412581310292005c13981ed165d03d61a182a703220fcc1f383850781039640388231072008c07a89ff00121e443248a7f16021cac42980a105aa046c0b88a410dc624fc42680e50eae097c2c484591195039641c80f510a6130c011864900121e4441188070e5601542c480a105aa21f411c80d1021e133c264815f021629040708a4910da0aec106816101ca07d41ad87c512820c22072c58901421c0c06882d50282075402a810b14e208a4072869d150103d601186491072002443e80f50eae03dc49e80231072043414a8106821b008c4ff8838820f008c41c864910fa03d43ab80f700121e443428823100e1cac4f2849f0b12210c58082d50c921b8437386b70da21bac0ac8a4f07661a9c27f80970b420b5a07bc773003e09543f9819d01ee2a5c18e8a8e81ef1dcc00f82550fe6067454b831d05e60f0a07ac0231072192443e877300121e44050801f1046201c3958001047203443f984cf09922c0437083f50f8a242438186e302e2013c0a0810b01ca2e4a01ec01f029a043443d4025858e0afc043400980121fcc229884d004a1dcc011803d1086126c41c80e389a6034c1f08484807b00f43ee80a1004600243f98453109a208c395824d0aee147c1fc814f08d611b42768111167e0b74129403d807a00243f9801f06860c341628383078100f601180250ee600243f9801f06860b143e282d3063600f43ab83c106b60e244a288531086190c24d887d107100f600487f3003e0d0c1628292804b007c00487f3069e009418d82c2804b00243f9801f069e0b14011802503d2213418d83fb153a214a012c0e300121fcc00f834f004a0b14139807500e20c6c1e483f3053600f2071c0090fe6007c1a782c5052e0fcc04fc31b0791009600f80090fe60d3c09d82c5004606741cb835b004a1f7432482d5013e0f5c0f083291346) (ReplayFast.packedGroup 6 0x37c33d414987fe0f1a091c335024e0012067c123024a07f2066c1150cfd031608e8127010d02d618482e3043502ae1a782a4804b00941ce869902ee05ea04bc343054e0f04093808e80cb022c1fe4053811a19ea018c031006e1fba01ec5dd051100c601885d30f3e11ec01e8749063e0c5c01c87830f6e15fc0ff8a6303e100f604587f10062174c3cf803d014228bc3c183150f6e2c8c07680b51131013605082d50e0625142cb8b2306de025c0f5403d88f600c42e885cb13d612a42e9879f0b5e1f9c38c80c701a6035406887690e9210bc210831f062e07dc3c187b714c6074412b825b0486091434f81fd00ca07bc4c18039893e0e92018c007007219ec26387ef0c7a00f4217876901a600c201ec4190a560bea01cc0070c7a19ec21687a2806325f44f840078cce188c320865b0cae196449d80370326065405281f7000e07a4229859102fe1fbc3f3879f0a9618fc16a842707b610dc18a831f0d061edc3a4835706e6034409d83291232121412284670419005e1fc86270d4a251c2b040079276029401b816d127602940ca81930392195432c86570c46001c018817f0f0600e42a5863f07b610dc40283210d061d24176819702820aac00b4039832607b449d80a503ca1bf405585890cae19640bf819503920c642a480390d0609bc1aa84430ed21154069819d0e9201540a08ad30216089c14082bb02b62bec0a4840e8073195c32c80df02fd00c600381950cb2195c48f803101be22b2018c007032a247c01b86230062152c21b82fa8063001c0ca891f0326072449d8575063200c406f81a08063196c0fb84c701a22a2c02a89250216089c23f80cf02b607e435d40078cae19640c98161000e24ec05281950c460134018854b007200f43c14039863215d401b893b0cb607dc0ca8193039219043138b6f018a18f401c82d5014229142f280a100b2022c3808755030a0fe457f80528073015411381f503f200e410a40c5863215d405085e50c7a05e404581f515d61e3a026c93b014a196c0fb82d50142195c32c819302c2109c00381950c82189c0d881bd009a1e0c3be87090f0a2dbc3b080d302f20c7418887410efe0dcc38180c5096e0ca4120824503fa07340c180cc82f3082402c874101161e3c0bc8b1d0efd01360c981bd006e24ec052865b03ee195c32c8161032a189c026879f16de08563b180d3014a1e7c02c874300aa042c070821506220c1a10ac79b151604f604583a4809b064c32b865902c2013401e40538e8a022c0bc404d832a00dc49d8b6f032606f40d8865b03ee072432086270c46199c01c820906320c742a584370d060eec09e403985aa02845228a8b00b2160416a82b3028200e4115873f0e8a014c026831106060d6c109403d927602940c981c90caa298c0a088050e9100d601e8034830b00f40c24171807a05c2109c03d0425059601e8164825700f4095420d807a2952049c03d012507f601e8870826f00f409b405f807a017a0f9c03d154907be01e837083d700f452441e1807a222a0ecc03d0bf5073601e8a7a839700f420841c7807a1a820e2c03d0d6d06ee01e86e6837300f437041ab807a1a8a0d4c03d06fd069e01e876a834b00f43b64007800e00440f741a3824e0cd20cac1930cb2195c2e880130016005449d80370f76130c37e85d308a607ba0c9c6590cae064c0ca85d10ba622b436d81d1056605040d0c05913ad065601b81950cb2195c31185510d0610dc4864195832624ec0528037032a05b60b687ee832b188c33b855107b6064c49d80a5032a1e0c1a9876101a6290a0cac6230cee154449d80a5032a01640cb419d8caa20120cbc1970e921da41aa80fc832f0d4c1a8873f145e1d8a0cac3db00b2034c240846501161fc43aa8351145e27f200bc03d01a6015444c8a65031e005a0c9c4531276029432c86570c4627ac2c88910830f0224166417f814a27aa0b6c16d0cb2195c3dd878d0ba228bc3d380df123d05b601b816380b21d4a0b0c01507dd057e1e183c9071a0f9a0aac74300021e7a0a7c0df0d050536046867e826f18e409b406f86e601ba0a4c4470469046e327811a8083160402041458142053a09fc6370b1904d62bf81fc825f16241064005861a0012004c51b0011049e0d48008823f064c004411d832e002208bc4dd0011045626d800882271464004410d834e0022084c5170011041e289800881f3141c00440f78a06002207ac50500110396274800881bf139c00440dd8342002206cc4eb0011026e2888008811b1394004408b893a002203ec1a30011016e21e8ac0807b01643a7803d0fd6000403e403d807a016c3c480590e9e022c40d8a39104e0554004408b81160c44046849b103d023602c874f0f7a112422380a101da1252045c05b0f1200f4104882700b21d3c51c807d806e206a02dc03d061618fc18f874f04420c6c3f580a5003220ca01ec037103600f43c4807d104e016c3a7800108a61faa03ec447088a15e41f0840880b700f457a8788807b00f43a78059894a0022022c8cf001100f6223844500aa1604207403789420022017c20710b1008e5d2867f0b9e203200fc3430329005e087810b02b61af2004c0170fe600bc0048791004601643ee803d040e213400f88530cc20e2418c869513ee06ac1b6401f807a0164050802f003e1dcc25187570192)))) (q (q (ReplayFast.packedGroup 6 0x6b60f182750ec206b43ba8a390e7d06b6133826f04ea04f418c8259037e0d2c1d5833d057a01fc0d681c303cd099e13a8321074e1d9416982750ec207fc1ca873f0e0a099c24d805504f21dbc15582bb01a20be408780e903d509e63b282750ec207fc0cc873e84df09d43b0877b014a1da4188826f0116099a137c77b014a1da4188873f006e1dbc13a8761147209bc3ba4097844e025a13ac1b908a61da4052877b02de2bd439f427381a2134c242427184d61e5a137c037027909b62e383e103ba2b5c4bc41fd8b022b2202dc05b022e12e205ac059013300243ae400f8cba016400786230cbe153c2a684390971005642283cf0eb1004e54183090026189c55a4013871e02d2008c01105ca0262005c0150015003e0fe883a8017004c005800e84d71f2c5c8875c84cf0dac39f400f801e1c3a0fec1fd0fe9095632b8266814700dc02c80be8103028c04040af84aa02ba04ac255012906d612a81b4804b009404041b38366020204bc0970101008e0118080815702ac040418784aa061a00fc01f010105d60ba808082bf057c0404267859e0202132c2a7010103f612a80fc80af015c040401d803a0202131c363010103ee07d808084c32674040425f87e2020212ec3ed0101096e1f3808084af242c040425391a60202038c071010109461308080849f0b04040424b849e0202121c5cf010108d62e68080846309542ed407580ea0202115c3550101089e1628080844b09ec040422384f2020203bc0770101087e2ea8080842f175c040421184ea0202106c27d010106ee12a83588363174c04041a784ca02020b6c2c9010105ae1a78080823f0d2404040c78d2a0a7c18040b988da124a053c0c70d85028e00384f48107092c040407382d6028a034c2730101019e35f81ba80bb16fc35c401b866a0f02004c05d0eb200dc3a9808b0eaa11942c183e10012020400d8749014a24ec3af80670cf608442d783550e7e239c5684067898e03644b8847e80bb0024040801b0e92029449d811f0ba61cfc33d805311ce131c3a9808b117611fa004c7d7118a006c3a480a50ebe24ec24683fd00ba1cfc06c84210cf601b43ac80830ba212e407b86950d220a7c18080dd0412096418c8009057a117c17f887280bb123423d813b00ba01b43ac405d84aa006c3a480a512761d7c0b68357014e01cc18c85910e8a02e43a0401b811600dc3aa8753041a1d64003816d06a61cfc473801b00ba08343ac816d068e1d1c16a80370ea602841a9873f11ce0d44040808b0eaa16bc2e885cb097212a40d38745162a1d04112806900ce06c20d3c20907f202842328701092603bc0d3848080bb08343ac816d06a2020401b831106361d1409e805d0e8106c623287010e9608242be83f90b4207b42498169030a06c41b980d70e890836106821513b2020210ac037042701b43a9420d806e1d4c1f0808b0eaa1194263847c82db05b45b8820c80bb07fc2bf805c841b045406f84b8814f1cfc3a9820d0c7e084c26380a708ca2312109c753000e0a6433d87490ba212e41098321073222ac0394213962a1d1400380d3011601943aa897d098e19ec2e884b901ee1a543488b8f07360efc1dc81f50701083620c852b0b960bea105c6570b3e19f2101c11512b107f6000875883f31d54000883683d307a404041f180321d020f6c5230b39079604e82d883a70b6c1b988da83a3088c040403995ea082418b8038816b02d454141cd868602020dcc1b90ee907162d785bf0cfa06f61a88080837300dc02c808b0ede1cfc5518770836b0c4c42c41b18c9e0cac16f80ce823f001c53640dd823e037204ac037010206d43c687ef06a606c4040883b0b7e0acc2c481d100ba05044ab871516be06540fa8753080e147424f860507fa02520dac7ef06a609345af883b0363001c0b685ab0cfa138c1ef419583ba15020c9c86304060d942bd403d8b5e15142a1803d0c0105ee3228647037105c61f181fc82db001c33f415583fe05b2040c155010205ec0328037036a082418883a2810305c43d88195011600dc3d487a708ca06c404081710f6200dc3d3843b000e064c3d641b1806e1e9c0b887b10b5e06c400381bc836316bc01b87a7036206f646187ac8363022c0ca81bd0f36055418881710f620e9c51385750f5200dc3d3846507f20e8458681b10efa12a408a80550cfe0d4c068876308fe25b408784d101d6060c0888135039906f601b87a701161ea458e81948363172c3014171836205540ca808b006e1ea43d381b504120fe42be81bd0efa015454c879b0c6e11943d0870d01a225b407080eb01ce22f43ce814508fe148c26784c902e2113c0dc41bd82aa114c0dac08b0f5200dc3d38465032a25e43d641b182aa065418d83110efa1e6c04580370f521e9c0ce829c8343013c0f5419d8442123454c8037074905560ca810102aa074a0cbc3f90956124c09f81c501d62c7a0cac0590e85064e0458b890f5105ee1ae824d063e1e7c3a180a502de1eca031c06700c60b6c0bd4185838a2c7a090c125024207820bfc61d0c2a0caa0bdc2df0425054623680ef0921009e0a8802702a5048e12c854c800b0c340028123023a0ffc1e04179838e27420bbc5c70369008e49d80230cf905b60508954809f013c10540d78bca2b6c06b8a1b0ac1037606e808682c3045406f87ba82b7) (q (ReplayFast.packedGroup 6 0x1145148007036222c2032c4f70bba03e2006c0590e92054c3c180d10ff2003405087e70e32249401e8065099e13244f8857f07f21684088813503ca13ec0c2406580b21d2458887f8807b01544cf892480630484131400d82b21fd403281c900fe0f6c18c812300621fe40a987830fce1c64006808b0b120ff43a487f100aa00f40c78b1101a2042c08784591726134c07586cb031901960ae874902b21fd418c825902a61e0c2c4806500aa11bc15e415d82b200343fa415982ba05620b0c27701ce008c17a80bf07f9054e0ac81530fea0576068808b11fe1fc20a9c0590e92054c58a87b7163a27c20a9c15302b301643a44153961a054c11680650701054e515807e80d70fe4088806a827704ec0dd4079827601e209cc13b0271004e0a9801282af08ac00940d981b2004a072c0e50025045e08b801282a30644009407180e2004a03ac075002505260cf80128267066c0094131868a004a096c353002501de03b8012825713cc0094129825a004a090c1310025047e34285f680471a4401140fd8d2a008a07dc693004503e634b802281ef03e401140e7864a008a06ec39b0045035e1c98022818f0e4401140c38712008a060c38f004502f632f80228173197401140a78cc2008a035c637032d005e31b8016809b0004026405f81a6029a02dc2ed0339015e07380b8808b03d407e4039838604a201ac63703f900ae4e9800e804f0b9c0ba40258c76054200cc1cd04c9003e00c87ee801b128c01c400b80b2048407a880100461d7400581f10572162400681f70c92003c032831904b20af40fa866d0b5e297c1a0400f81ea2004011800b03e21d2c090875d0e0200340fb803505aa19242c482b902b2293c1d9805f0c6208a43048559081d003607a8121001e0034061400f81ea2004011800b03e21624090875d001e00dc07a82b91002008c3a58701008a1d140c981ff13c60ecc114836702560592007c66100ca0c6412c82bd0412022c01b813d05fe0bf41788695017a03dc453833b034e03ea005c0f51002008c090875d074e14dc2c8808b0eaa00dc00c800d08ca07a40608057001e004c02d80d70e8e047c012823304b201ac1bd800b01ba04cc013402583d2015c012800b01ee031c3484025823e07a402b854d005618ac141802481af03d44008037003204843ae808b0eaa119400681e90e96028443685af0b8216cc11983f9091e124c4ff80d6824303d402c80088227092c19b410181ee008a07ac001018700dc00c400b843e08d4005401d823e004a00cc01d014a008c02c875300320ae402a80c30b120c6412c8065057a07d411440c381161ffc41b80590ea6029401180190afe1c8c1fc80c312450116330839916ce011405485a5114e0c040b98ab710ed007600e80a5004601643a98a2f003100760b1883b014a008c080816f03e2081c41f8655003a2a4400940bf81ea008a017c0c901a200ba001c2db02fe0cb41b780028177055c009402b8aa6095c015820c806300c431f40b78f821f0c024874481630c6c0a440ab86520cac12381250155027606584b6811b02340b0407b86520cac1208120801b1d7415a874b075a0ecc0ae85c3014a2c0414a89ff001a071c0e586cd0df2062c03d8607013a02c42f540ad81a225f2055c1cb0dad007e18e801e814706f412a8169040619fa04bc227037a0f22011c0230146025c2c18858814715f40114097806e2104051809704d21d7a051c0230b121e62011c9390046248202ec16b0025008e02e801300021fec011885f087616b4460402380021fec068802308a621642dd83e115a1008e068847b0f32008c518885880471e6401182ed027a0554076891480bb00043fd80d100ba216404b87990146134c4d340a38302217a04bc00108a61fea04ac31b012d017600080d1012a217c518805c812b16ec056405d8f321fec21d81c511860932017c0950025008e011802f0f322c543e6402f80461e643e68315005e06d41ae402f80ba1f34051893b005e1fea02ec92110be0404055805d0ff502ae01187990f9a114c01b8859108215741a6402f862206f40e881130cfd008e011802f0ebe000449c402f80460e9c40240238ff6008c00987cd00b21d7c51780aa80471f34011802f10be028c3fd81bd145e248202ec037017d00be01784d3127100be339802f074e2a44402875e805f170c3e680230ff6073411c81f68047008c42f802f0046217c02e80a30ff5017609d82210622082405b81f70c9221f449c40238046001c5d2867f16e204545be402390b2008c420805d0ff6201405f405d83ae2ef44f080ba8047008c42c8585056616fc0ca805d080e255a03ec07d002505a606f81b281c3096c1e240b785c20e0c5ba88bd03820cdc05b88f081af05a40c240bb861e06f40e880bb0716093c1e0401380b21cfc0c480d70ef2004c3bd80a50ed2038413a87610c7e1aac0c0ca2f0101004e070803700b21dbc39f800100261da2070c189041206e206bc66701ae06fc3ba40d780b21cfc0c0873f0356035c009c2750ec202840c4803701161dbc3b8836b07f225b41c780e10025035e39f81ab0ef609d43b0857f01420624045877106d60fe406b41ab8412062602c873f035a0c440c0c2010ed1030e15c80a100aa04d40c48181035626ac53881d5172607cc061810a837f09d43b082070ef1) (ReplayFast.packedGroup 6 0xc22004c0370002004c01180590012001449d8051037a03f4012804280a30004060835b0026001401b808b00b200242788b21008703d43e04023803e004c0008023007324ec02180fa8047007c0008087024e0f240b68013127619fc01c8022803f000418d801e807703ac05980ba803f0004188801e807300ec33e401f802624ec00f803901f900ee5d2803a807304040288013000224ec00f8059001203ec01c8025145e1dfa012c001002602841a38105000a04b40fb8a7d03ba032449d810109ee05745af805305d6037c33d80370b5e13c43468025128900e633f80df007219f42cf82ea80a3004c000893b003e06f433f80fd01ee041c070403b8b3e08c201cc20b046e2e94118401f800a0004009801f12760ed40a680c70cfa2e9405782310b3e054c5af807f0072086200fc3b5018624ec0668255174a0baa009c0050026022c4248037107e0164551875c8027004c0008005003e00ea021c3c3078204740a5403b863600ec060807902560d3407c83c701720a0a01dc31b011616ec01b803b01f203f432080b9049a01641418301078e02240be807d0086014402481cf0f81014644b88368087040c3a984d3008500ee061831b010e037401d813b00a2021c04580908077014418d808701ba022c01b805d007609b441b40518636021c06e808b006e014402c88e70eaa23fc3a9405180ba0164109401f8026000407b83ff003e0c3403c8158803f007c00981090001009631d80ed12b60094248849500a2100c200861b03de046429e40b1866e0ba409c401f800202c4002801f017e00ee01b806d00761f0205fc0bf006e01b441b40b18002021c00f80bf00260014048c0910186021c1ad80370636037402e8105009225143e04091806e0c6c41b80dd07c209cc02e401f8002004c07b8091003e001402c82148123030403c80b0803f000407b83ff017e007c06981030162043401b82050ea5007e00285bb017e00041ad80c3010e039c00f8091020a000400283cb01e2093402c874b006e06943a984650b31040e3aa810d0161007e3a28037003a007c0b140e78eaa0074251801f106d034e03e805d0789014e05c80e701f500ee1ad80c316822512009c03700261e5c02c882d0131004e03d8013000a00ec41f80d308c100ee00080850f1a2054269801f0e8202b4338878f03ee02fc019c0a700a5007e00f81f70c92225a009c0370026001401d80330f2e09b43c640338076004c0198004814728e4002403b8026001405a8163014616142e383e115f1004e01b80050002004c01d810300361f02081c01b01eb28e43bf403b8026022c000807d00ba003c0fb800509e22c841ad83c5054600ec50c878c8077028401d804c8027001400987410eba0f543a94013803a0002007c0a70205000601b800d000a022c02c81f9001e0004380874b013216ec2c1801311e9035e08a88ac819f090c45640a380b21d02042c207000901fe05c816080f700140bb80478b060012009c3e10b76010c0c784cf023205ec336400580b21d640098005008e215a03cc0c1061a016408e80c5041e2284181899505ca04ac05f80fe808f011c00ac4d31621004e00a80790025005600a807f00f601f4060830d078e0ffc07b80fd01f2189c05c8283076101fe00989730f260acc02c80a2802b004c00a8079800a2d2c42b40158f8e016401b8759107603d43fa872f00f20c6c03f80150fbd01fe03e80c302620f0a03cc0130f2625cc15980ce80370174188801a80ef04a4089401d80ba04cc18e83c90786035c12d4017825201fa009c01300f61f7c01b883b00ba01f412f87c70e5e01643ac8015809a022c4224013802e1fd400980370029004e03e801d0cca198c4ac807701ca004c198812901c1005600e87f500fa097c3e382d3012a1e4c08181fb0fea01f400c831d05421d6404a87930e5e00540478091007a07ac4924015803a01f40818019063a097c04a8793078a098412d824f010a01e4094862b066e022c12583fd002a047c17a41038186027607e83c501ee096a002c00500f71fd400bc0f500b21d62002c07b00b21d640a0831b06ba005c1d3880b0e5e022c422802f006e20ec58e87c7020600143ef812d0cee05bc02bc3f90142015c232822f03da149404e8899085605c20b7c12b0182042608480f70161053e06180fa82831e4c03d82b300b225cc067c793014705043ac407b802e090c10b89590cb2028a029c0c301f9005e02c80170cae19ec263867d025a1d6406480531076022c4be884480a7005c32b8052802f005c023c0371075005e0b78959008e01ec3e3831113ee15d40a780df00b2022c0de867b0eb22114517839f0bca005a03dc16f00f62562023c16f12b2011c03dc93b02b5011e0a781bd046e1f7c1b9864f02460b54069842710161cbc46d832b00c60b7c12280cf00f6076c023832682df196408a867a82d70404095415f82be068c0b4401b82be05440a4825b003505a61e083c3049e031206ec1270595008e04d80228107029c06e808280f30074094833a8053088c108802900f1059606080fa82bb02fc07e415981820f1a041c0830671054e05f8022810f035c06380868257030407e4123825a04ac341412185320032075c071002501fe0098251066d01161fc840c801b003401b800e801b05643fa81530f06003402c874901a2))) (q (ReplayFast.packedGroup 6 0x8404940078006001400a800b00b200dc473808b05da1d544018837145e0154269804d138e07dc01e810b08fe19c407984670b6617040334005802a002c002803b001a1e5c0038009025622b404d80130cf5003601d80370f1a022c3c780590e820124001400b8062016401d808b00160264138805b145e00c401d808b00b2002c0078098801700c400a803b00b2022c2be80a10022005c1fc80190e961c043a2805f03fe002c0fb81af02aa157c09780ef0a4a07bc34f8b9316fd002e0188003002a030c00581cd007200cc006811d015204040588082803300c400180590116005401d80110afa005c54c8037016d005e01880a10eaa200c39387c303fe260c0aa821d008206640278167172607bc0d44011806202843c7877f0e820fe40768064800700ec001808b00b2005c0188059011601f4001801500760c440608159030e008c1478011043603fc1718304802f00c42be801700be28bc3a2401780621d04007c78f0efe2c7425a40038062005401d805b003a006c0458271006200dc00a801d0036017403e808b001e04140fb8025007615f41d38043002e1d2c38087450eaa1d4c0ff846500062da423f814501e213242678523030a168200bc0310142005c3e087b90f860344232847f099e01aa00bc03100aa028402881ff106e1c9c06882f9021e03a448481a0802b016400a80171696026200bc031002a0e9c00b801900d200bc5178027006e00b4045878d0e121e1400f878f00ae07da013c031006e005400b801900d228bc1d3802f00761e343bf87090f0a0b4c038801f03ee0dcc09b806303b6012c193401f80120d1c14c804701ad0066517803b0f2d005e5a58015806e005c00a80990fb61d4a00ac0310076005c01b805b002a20fc4e08797011627dc1354015806200dc00b857d014200543ff872300e61f04016878d011600d441b4017806201f402e801b005200643a2874113062a2c1ad81f701a6005c12d80e5022e04a408984b8803300c402e807d0052006c02d8019011609c200cc031003600dc013808b00321c443dc87c10f86007c068803d08ca2bf458381f7028a01b411c852306ea133c0f040198062022c013805d006e0144037898303ee0d6c00c80d301ca045c12d80770fa1007e00d805d0646006401f80e5022e2834015801f0496018437f40278036017403e8029006e1dfc02981f70032039408b88ad0056009c00f824b0dbe018603080750449017e1ec8030800700c42be82d307f207fc5b480ef01e2192401880d508ca0b4c050862115c60444292805f000501961e5835b0d4a019424a40738062179420980310c8628d40398078806b00c402a85e5079a0fe457d803515fa044409a83d080f32aec58082d102f101c60c18a72806b00c409f861b0069013600680a7039a094a021c77f0f1e010c384878d015a131c00c804d03ed01be545803080a72d0c018c001006227dc01b824d00a501b632482d50142046c3594009800e00240ad405f8962017a034c00701b204b433f400d818a002e05380c3039a0272000c00d00160002030c25d0001016e040800080a704f4000405180b60002023cb710001001e00380008077114c000403186320002016cb15000100ae11a80008027172c00040098ba20002002c0bd02d500060288001006e02940068005001220fc015825501190026002803700a20004052800d047a02143c6809510da1f62002c059000200dc0528009001a014400980310032131c00280010c860cfa00cc07d0032017400b83b7011e01c4075803b01760cbc0168068802f01f400b80d2806300240fb841d0009005e02e801704b5002604c805100020294006801300fa01740028029147200243cb4029844e027a009c0010fb6001404c802914720004052800d00a200c404a8797002604540904031800202940068051012a08dc3cb4029800a07dc014820703ee00a405180988053001407180010c9e0014052800d00a2026406580a105aa2914014804700a6131c018853103a623dc14281b700c201e406d81df07d2050a030c0050b7a16c40304031837a00c412f80970efd018616a80010c9e01441b9853103a60a14036405380a20004052800d037a028416a864f000a2914341807f0b5e14c40e988f700f20a140db806f01b61b3c0ef83e90da614fc2908246808f032c230402980a20004052800d019600140be811d018a049c12d8053037a011c263811501be051c030807b005201a42d7801303922cf4126407b800202940068051037a08fc14b81d3006205a2023c00500020294006805100a606f413f86830b5e01fc023807a80ff06f43418243042e00c40af823a80f7028416a80010c9e001452283730a62074c47b832b036e049403c806f01b61b3c0ef81d880f3230c00240539382014a036c1b70155009e33180268013095400486590026048c456405180f6014451780b480a300dc0284053883e11dc04c4051800a0004052800d16be0934036878c80630c4418d877e804b0174012816d0062096a021c31d06361d0201cc0a7029d00c60438151078500961e083c90292021a00fc2e90061004e10b80ce8013055c33e84750cfd00060008013003e00240028025037a2d7c1ae402581ba021c01c40098002004c49d8009025603dc0b2805102ba007c02c8023049218fa011c30316aa) (q (ReplayFast.packedGroup 1 0x1e0018059006e239c003800916661d4a004c031000e000c0028015001627dc2ba8059006e239c188805500921ffc087817d0306056408580450546) (ReplayFast.packedGroup 0 0x40018059001600dc4fb8005000e0264517805b16b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h56 h58 h64 h90 h100 h108 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R u36 Z1822 36),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u71 Z320 71),(R u7 Z1135 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3209 u122 122)⟩,⟨Z546,Z1388,Z2409,Z3895⟩,⟨Z764,Z1579,(R u36 Z2657 36),Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4117,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z363 71),Z1177,(R u124 (R u108 Z2261 108) 124),Z3324⟩,⟨Z602,(R Z1441 u90 90),(R u57 Z2493 57),Z3920⟩,⟨Z799,Z1598,(R u101 Z2732 101),Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4139,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1025,(R u101 Z1941 101),Z3105⟩,⟨Z440,Z1210,(R u101 Z2317 101),Z3443⟩,⟨Z667,Z1499,(R (R Z2567 u58 58) u178 178),Z3940⟩,⟨(R u65 Z849 65),(R Z1654 u128 128),(R u56 Z2767 56),Z4041⟩⟩,⟨⟨Z247,Z1105,(R (R Z2062 u100 100) u120 120),(R u121 Z3144 121)⟩,⟨Z493,(R u121 Z1274 121),Z2362,Z3665⟩,⟨(R u7 Z716 7),Z1556,(R Z2619 u179 179),Z3960⟩,⟨Z891,(R u36 Z1726 36),(R u56 Z2808 56),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4090 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u71 Z330 71),(R u7 Z1146 7),(R u108 Z2154 108),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1392 u123 123),Z2420,Z3899⟩,⟨Z775,Z1583,(R u56 (R u36 Z2666 36) 56),Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨Z386,Z1187,Z2276,Z3372⟩,⟨(R Z625 u5 5),(R (R Z1469 u30 30) u157 157),(R u121 Z2516 121),Z3924⟩,⟨Z804,Z1614,(R u101 Z2742 101),Z4009⟩⟩,⟨⟨⟨Z155,Z4145,Z155,Z155⟩,(R Z1049 u5 5),(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57)⟩,⟨(R u26 Z452 26),Z1222,Z2335,Z3469⟩,⟨Z680,Z1534,Z2583,Z3945⟩,⟨Z864,(R Z1658 u128 128),Z2778,Z4045⟩⟩,⟨⟨Z267,Z1110,(R u57 Z2074 57),Z3166⟩,⟨Z499,(R u121 Z1280 121),Z2370,Z3746⟩,⟨(R u7 Z723 7),Z1560,Z2633,Z3965⟩,⟨Z903,Z1732,(R u56 Z2815 56),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57)⟩,⟨Z334,(R u71 Z1163 71),(R (R Z2193 u44 44) u171 171),(R (R Z3258 u123 123) u128 128)⟩,⟨Z575,(R u124 Z1427 124),(R u108 Z2462 108),Z3905⟩,⟨Z787,Z1588,(R u124 Z2688 124),(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1003,(R u37 Z1914 37),(R u57 Z3010 57)⟩,⟨(R u65 Z415 65),Z1194,(R u37 Z2291 37),Z3384⟩,⟨Z631,Z1489,(R u121 Z2529 121),Z3928⟩,⟨Z811,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2754 56),Z4015⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4151 u48 48),(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57)⟩,⟨(R u26 Z456 26),Z1235,Z2347,Z3501⟩,⟨Z701,Z1541,(R Z2592 u122 122),Z3950⟩,⟨(R u26 Z875 26),(R u37 (R u1 Z1678 1) 37),Z2796,Z4051⟩⟩,⟨⟨Z287,Z1121,(R u121 Z2093 121),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z512,Z1361,Z2374,Z3757⟩,⟨(R u71 Z740 71),Z1565,(R Z2645 u123 123),Z3972⟩,⟨(R Z912 u90 90),(R Z1759 u100 100),Z2850,Z4071⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,Z964,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨(R u7 Z340 7),(R u71 Z1171 71),(R u108 Z2203 108),(R Z3263 u123 123)⟩,⟨Z586,Z1437,(R u108 Z2474 108),Z3909⟩,⟨Z795,Z1592,(R u37 Z2710 37),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4133 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u101 Z1937 101),(R u57 Z3014 57)⟩,⟨(R u65 Z428 65),(R u56 Z1200 56),(R u101 Z2304 101),Z3390⟩,⟨(R Z647 u69 69),Z1495,(R (R Z2562 u58 58) u178 178),Z3936⟩,⟨(R u1 Z827 1),Z1638,Z2762,Z4036⟩⟩,⟨⟨⟨Z181,Z4157,Z181,Z181⟩,(R (R Z1100 u30 30) u150 150),(R u56 (R u36 Z2030 36) 56),(R u121 Z3137 121)⟩,⟨Z473,(R u57 (R u26 Z1245 26) 57),(R Z2353 u48 48),Z3610⟩,⟨(R u7 Z707 7),(R Z1551 u90 90),Z2613,Z3954⟩,⟨Z880,(R u101 (R u65 Z1704 65) 101),(R Z2800 u120 120),Z4056⟩⟩,⟨⟨(R Z295 u69 69),Z1126,Z2112,Z3204⟩,⟨Z529,(R (R Z1365 u28 28) u155 155),Z2394,Z3824⟩,⟨(R u71 Z748 71),Z1571,(R u36 Z2650 36),Z3978⟩,⟨Z921,(R u36 Z1773 36),(R Z2857 u120 120),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,(R u36 Z1828 36),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u71 Z321 71),(R u7 Z1137 7),(R (R Z2142 u58 58) u170 170),(R (R Z3210 u122 122) u128 128)⟩,⟨Z547,(R Z1389 u123 123),Z2411,Z3896⟩,⟨Z769,Z1580,(R u56 (R u36 Z2659 36) 56),Z3984⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4118 u48 48),(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨(R u71 Z366 71),Z1182,(R u124 (R u108 Z2265 108) 124),Z3325⟩,⟨Z605,Z1447,(R u57 Z2499 57),Z3921⟩,⟨Z800,Z1600,(R u101 Z2736 101),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4140 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,Z1957,(R u57 Z3106 57)⟩,⟨(R u26 Z443 26),Z1213,(R u101 Z2320 101),Z3445⟩,⟨(R (R Z673 u30 30) u142 142),Z1528,Z2573,Z3941⟩,⟨(R u65 Z851 65),(R Z1655 u128 128),(R u56 Z2768 56),Z4042⟩⟩,⟨⟨Z261,Z1106,Z2064,(R u121 Z3149 121)⟩,⟨Z494,(R u121 Z1276 121),Z2365,Z3666⟩,⟨(R u7 Z719 7),Z1557,(R Z2620 u179 179),Z3961⟩,⟨Z894,(R u36 Z1727 36),(R u56 Z2810 56),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R (R u36 Z1841 36) u164 164),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u71 Z331 71),(R u7 Z1148 7),(R Z2168 u122 122),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1393 u123 123),Z2427,Z3900⟩,⟨(R Z780 u48 48),Z1584,(R u124 Z2675 124),Z3989⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨Z387,(R u56 Z1189 56),(R u37 Z2278 37),Z3373⟩,⟨Z626,(R (R Z1470 u30 30) u157 157),(R u121 Z2519 121),(R Z3925 u48 48)⟩,⟨Z807,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u101 Z2745 101),(R Z4010 u48 48)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4146,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57)⟩,⟨Z453,Z1225,Z2336,Z3471⟩,⟨Z682,Z1535,(R Z2588 u122 122),Z3946⟩,⟨Z865,(R u37 (R u1 Z1666 1) 37),Z2784,Z4048⟩⟩,⟨⟨(R Z269 u5 5),Z1112,(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z500,(R Z1282 u90 90),Z2371,Z3752⟩,⟨(R u7 Z725 7),Z1562,(R Z2641 u123 123),Z3967⟩,⟨Z906,Z1755,Z2832,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨(R u7 Z335 7),(R u71 Z1165 71),(R (R Z2194 u44 44) u171 171),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u108 Z576 108),Z1428,Z2465,Z3906⟩,⟨Z788,Z1589,(R (R Z2696 u100 100) u120 120),Z3993⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,Z1004,(R u101 Z1933 101),(R u57 Z3011 57)⟩,⟨(R u65 Z418 65),(R u56 Z1195 56),(R u37 Z2294 37),Z3385⟩,⟨Z635,Z1490,(R u121 Z2532 121),Z3929⟩,⟨(R u1 Z814 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 Z2755 56),Z4016⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4152 u48 48),(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57)⟩,⟨(R u26 Z459 26),(R u57 (R u26 Z1239 26) 57),Z2348,Z3519⟩,⟨Z702,Z1542,(R Z2593 u122 122),Z3951⟩,⟨Z877,(R u101 (R u65 Z1692 65) 101),Z2797,Z4052⟩⟩,⟨⟨Z288,Z1123,(R u121 Z2102 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z519,(R (R Z1362 u28 28) u155 155),Z2375,Z3769⟩,⟨(R u71 Z742 71),Z1566,(R Z2646 u123 123),(R Z3973 u48 48)⟩,⟨(R Z916 u90 90),(R Z1760 u100 100),(R Z2853 u120 120),(R Z4072 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,Z966,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨(R u7 Z342 7),(R u71 Z1172 71),(R u124 (R u108 Z2252 108) 124),Z3319⟩,⟨(R u108 Z591 108),(R u124 Z1438 124),(R Z2485 u128 128),Z3910⟩,⟨Z796,Z1594,(R u37 Z2719 37),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4134,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1020,(R u101 Z1938 101),(R u57 Z3015 57)⟩,⟨(R u65 Z430 65),(R u56 Z1201 56),(R u101 Z2310 101),Z3424⟩,⟨Z652,Z1496,(R (R Z2563 u58 58) u178 178),Z3937⟩,⟨(R u1 Z830 1),Z1644,(R u56 Z2764 56),Z4037⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,(R (R Z1102 u30 30) u150 150),Z2052,(R u121 Z3138 121)⟩,⟨Z477,(R u57 Z1248 57),Z2358,Z3613⟩,⟨(R u7 Z710 7),Z1553,(R Z2615 u179 179),Z3955⟩,⟨(R u26 Z881 26),Z1712,(R Z2802 u120 120),Z4057⟩⟩,⟨⟨(R u7 Z305 7),Z1127,Z2117,(R (R Z3205 u122 122) u128 128)⟩,⟨Z531,(R (R Z1366 u28 28) u155 155),Z2401,Z3854⟩,⟨(R u71 Z749 71),Z1572,Z2651,Z3979⟩,⟨Z922,Z1791,(R u56 Z2860 56),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,Z940,(R u36 Z1830 36),(R (R u56 Z2882 56) u184 184)⟩,⟨(R u71 Z327 71),(R u7 Z1141 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨Z551,(R Z1390 u123 123),Z2414,Z3897⟩,⟨Z770,Z1581,(R u56 Z2660 56),Z3985⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4119 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨(R u71 Z368 71),Z1183,(R u124 (R u108 Z2268 108) 124),Z3327⟩,⟨Z609,Z1461,(R u57 Z2503 57),Z3922⟩,⟨Z801,Z1604,(R u101 Z2738 101),Z4007⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57)⟩,⟨Z444,Z1219,Z2325,Z3446⟩,⟨(R (R Z675 u30 30) u142 142),Z1529,Z2579,Z3943⟩,⟨(R u65 Z853 65),(R Z1656 u128 128),Z2770,(R Z4043 u48 48)⟩⟩,⟨⟨Z263,Z1107,(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨Z496,(R u121 Z1277 121),Z2367,Z3668⟩,⟨(R u7 Z720 7),Z1558,Z2624,Z3963⟩,⟨Z897,(R u36 Z1728 36),(R u56 Z2811 56),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2919 57)⟩,⟨(R u71 Z332 71),(R u7 Z1149 7),Z2170,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1425,Z2430,Z3901⟩,⟨(R Z782 u48 48),Z1585,Z2677,Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,Z998,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨(R u1 Z398 1),(R u56 Z1191 56),(R u37 Z2281 37),Z3380⟩,⟨Z628,(R (R Z1472 u30 30) u157 157),(R u121 Z2523 121),(R Z3926 u48 48)⟩,⟨Z809,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2748,Z4011⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4147 u48 48),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57)⟩,⟨(R u26 Z454 26),(R Z1231 u120 120),Z2339,Z3472⟩,⟨Z699,Z1536,(R Z2589 u122 122),Z3947⟩,⟨(R u26 Z866 26),(R u37 (R u1 Z1672 1) 37),Z2786,Z4049⟩⟩,⟨⟨(R Z270 u5 5),Z1115,(R u57 Z2080 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z503,Z1341,Z2372,Z3754⟩,⟨(R u71 Z736 71),Z1563,(R Z2642 u123 123),Z3970⟩,⟨Z909,Z1757,Z2843,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨(R u7 Z336 7),(R u71 Z1167 71),(R (R Z2195 u44 44) u171 171),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u108 Z579 108),(R u124 Z1429 124),(R u108 Z2466 108),Z3907⟩,⟨Z790,Z1590,Z2700,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,(R u101 Z1934 101),(R u57 Z3012 57)⟩,⟨(R u65 Z422 65),(R u56 Z1197 56),(R u37 Z2296 37),Z3386⟩,⟨Z637,Z1493,Z2537,Z3930⟩,⟨(R u1 Z817 1),Z1633,(R u56 Z2757 56),Z4034⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4153,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1076,Z2011,(R u121 Z3132 121)⟩,⟨(R u26 Z460 26),(R u57 (R u26 Z1242 26) 57),Z2349,Z3521⟩,⟨Z703,Z1546,Z2594,Z3952⟩,⟨(R u26 Z878 26),(R u101 (R u65 Z1698 65) 101),Z2798,Z4054⟩⟩,⟨⟨Z290,Z1124,(R u121 Z2106 121),Z3192⟩,⟨Z522,(R (R Z1363 u28 28) u155 155),Z2376,Z3811⟩,⟨(R u71 Z745 71),Z1568,Z2647,Z3974⟩,⟨Z917,(R Z1762 u100 100),(R Z2855 u120 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨(R u7 Z343 7),(R u71 Z1174 71),(R u124 (R u108 Z2255 108) 124),Z3321⟩,⟨Z593,(R u124 Z1439 124),Z2488,Z3914⟩,⟨Z797,Z1595,(R Z2722 u181 181),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4135,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,(R u101 Z1939 101),(R u124 (R u108 Z3098 108) 124)⟩,⟨(R u65 Z431 65),(R u56 Z1202 56),(R u101 Z2311 101),Z3427⟩,⟨Z654,Z1497,(R (R Z2565 u58 58) u178 178),Z3938⟩,⟨(R u65 Z840 65),Z1649,(R u56 Z2765 56),Z4039⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4161,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1103,(R (R Z2058 u100 100) u120 120),(R u121 Z3142 121)⟩,⟨Z484,(R u57 Z1251 57),Z2359,Z3651⟩,⟨(R u7 Z713 7),Z1554,(R Z2616 u179 179),Z3958⟩,⟨(R u26 Z882 26),(R u36 Z1723 36),Z2806,(R Z4058 u48 48)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1128,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u128 128)⟩,⟨Z538,Z1369,(R Z2404 u48 48),Z3866⟩,⟨Z758,Z1574,(R u56 (R u36 Z2653 36) 56),Z3980⟩,⟨Z924,(R Z1813 u100 100),(R u56 Z2863 56),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4089 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u36 Z1831 36),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u71 Z328 71),(R u7 Z1143 7),(R u108 Z2145 108),(R (R Z3232 u64 64) u191 191)⟩,⟨Z557,(R Z1391 u123 123),Z2418,Z3898⟩,⟨Z772,Z1582,(R u36 Z2663 36),Z3986⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z994 u28 28) u148 148),Z1905,(R u121 Z2941 121)⟩,⟨(R u71 Z370 71),Z1184,(R u108 (R Z2271 u100 100) 108),Z3328⟩,⟨(R Z621 u5 5),(R (R Z1468 u30 30) u157 157),Z2511,Z3923⟩,⟨Z803,Z1606,(R u101 Z2740 101),Z4008⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4142,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57)⟩,⟨(R u26 Z450 26),Z1220,Z2329,Z3449⟩,⟨(R (R Z678 u30 30) u142 142),Z1530,Z2580,Z3944⟩,⟨Z859,(R Z1657 u128 128),Z2771,Z4044⟩⟩,⟨⟨Z264,Z1109,(R u57 Z2070 57),Z3158⟩,⟨Z497,(R u121 Z1279 121),Z2369,Z3670⟩,⟨(R u7 Z722 7),Z1559,Z2627,Z3964⟩,⟨Z902,Z1729,(R u56 Z2813 56),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2920 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1161 71),(R (R Z2191 u44 44) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1426,Z2434,Z3902⟩,⟨Z785,Z1586,(R u124 Z2682 124),Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R u37 Z1913 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z410 u137 137),Z1193,(R u37 Z2285 37),Z3382⟩,⟨Z629,Z1487,(R u121 Z2525 121),Z3927⟩,⟨Z810,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2753,Z4012⟩⟩,⟨⟨⟨Z158,(R Z4148 u48 48),Z158,Z158⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57)⟩,⟨Z455,(R Z1233 u120 120),Z2346,Z3500⟩,⟨Z700,Z1540,(R Z2591 u122 122),Z3949⟩,⟨(R u26 Z873 26),(R u37 (R u1 Z1677 1) 37),Z2788,Z4050⟩⟩,⟨⟨Z285,Z1119,(R u57 Z2083 57),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z509,Z1358,Z2373,Z3756⟩,⟨(R u71 Z739 71),Z1564,(R Z2644 u123 123),Z3971⟩,⟨(R Z911 u90 90),Z1758,Z2847,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨(R u7 Z339 7),(R u71 Z1169 71),(R u108 Z2201 108),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u108 Z581 108),(R u124 Z1430 124),(R u108 Z2468 108),Z3908⟩,⟨Z794,Z1591,(R u37 Z2703 37),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4132,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1018,(R u101 Z1936 101),(R u57 Z3013 57)⟩,⟨(R u65 Z424 65),Z1199,(R Z2299 u173 173),Z3388⟩,⟨Z644,Z1494,Z2541,Z3935⟩,⟨(R u1 Z823 1),Z1637,Z2758,Z4035⟩⟩,⟨⟨⟨Z179,Z4156,Z179,Z179⟩,(R (R Z1098 u30 30) u150 150),(R u56 (R u36 Z2023 36) 56),(R u121 Z3136 121)⟩,⟨Z467,(R u57 (R u26 Z1244 26) 57),(R Z2351 u48 48),Z3524⟩,⟨Z704,(R Z1547 u90 90),Z2607,(R Z3953 u48 48)⟩,⟨(R u26 Z879 26),(R u101 (R u65 Z1703 65) 101),Z2799,Z4055⟩⟩,⟨⟨Z293,Z1125,(R u121 Z2109 121),Z3193⟩,⟨Z525,(R (R Z1364 u28 28) u155 155),Z2382,Z3823⟩,⟨(R u71 Z746 71),Z1569,(R u56 Z2648 56),Z3975⟩,⟨Z919,Z1765,(R Z2856 u120 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨(R u71 Z362 71),(R u71 Z1175 71),(R u124 (R u108 Z2259 108) 124),Z3322⟩,⟨Z599,(R u124 Z1440 124),(R u57 Z2490 57),Z3918⟩,⟨Z798,Z1597,(R u101 Z2729 101),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u101 Z1940 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z436,Z1209,(R u101 Z2313 101),Z3430⟩,⟨Z656,Z1498,(R (R Z2566 u58 58) u178 178),Z3939⟩,⟨(R u65 Z847 65),Z1653,(R u56 Z2766 56),Z4040⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4167,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1104,(R (R Z2060 u100 100) u120 120),(R u121 Z3143 121)⟩,⟨(R Z490 u90 90),(R u57 Z1253 57),Z2361,Z3663⟩,⟨(R u7 Z714 7),Z1555,(R Z2618 u179 179),Z3959⟩,⟨(R u26 Z884 26),(R u36 Z1724 36),(R u56 Z2807 56),Z4059⟩⟩,⟨⟨(R u71 Z319 71),Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3207 u122 122) u128 128)⟩,⟨Z541,Z1372,(R Z2406 u48 48),Z3868⟩,⟨Z761,Z1577,(R u56 Z2654 56),Z3982⟩,⟨Z926,(R u36 Z1821 36),(R u56 Z2875 56),Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
