import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1688487 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 14832836821) (lf 92369446043676) (lf 141839281831940)) (node (lf 10404224882845128286226) (lf 1071984270166999206) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7449485359) (lf 16980598971) (lf 7449485359) (lf 7449485359)) (node (lf 69823216705567) (lf 3277117) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 1302673) (lf 104576584825608357357961242) (lf 125356540198966) (lf 1302673)) (node (lf 35736342732825) (lf 68726792429645) (lf 35736342732825) (lf 35736342732825)) (node (lf 106114751733905) (lf 14093884496544902398014) (lf 106114751733905) (lf 106114751733905)) (node (lf 35738356260921) (lf 3408215) (lf 35738356260921) (lf 35738356260921))) (node (node (lf 1286291) (lf 1826911) (lf 138552827412566) (lf 1286291)) (node (lf 15369281699) (lf 1007715) (lf 15369281699) (lf 15369281699)) (node (lf 93696104730989123407855654) (lf 3482023) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1753287) (lf 3424615) (lf 1753287) (lf 1753287))) (node (node (lf 819742003801809042) (lf 15772475619) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1384489) (lf 8523800631) (lf 1384489) (lf 1384489)) (node (lf 1126004372998078634) (lf 3522841) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 663569) (lf 3506557) (lf 663569) (lf 663569)))) (node (node (node (lf 872488965) (lf 12618104422856248672278) (lf 125354795368476) (lf 872488965)) (node (lf 1286173) (lf 7047274537) (lf 1286173) (lf 1286173)) (node (lf 12819243183) (lf 16846119099) (lf 12819243183) (lf 12819243183)) (node (lf 106115691372703) (lf 3408193) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 3288473609) (lf 16846151899) (lf 139650191573046) (lf 3288473609)) (node (lf 2214797329) (lf 15906676941) (lf 2214797329) (lf 2214797329)) (node (lf 3959840803) (lf 1153061709118554302) (lf 3959840803) (lf 3959840803)) (node (lf 11806208975238779502624) (lf 3539287) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 1745053) (lf 8523603999) (lf 138553766936676) (lf 1745053)) (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 104465887019174) (lf 3211535) (lf 104465887019174) (lf 104465887019174)) (node (lf 1477237857751449608) (lf 3285391) (lf 1477237857751449608) (lf 1477237857751449608))) (node (node (lf 1261025489527685128) (lf 107598678076771388835266596) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1044928033423917192) (lf 2097368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 68723839311931) (lf 3440925) (lf 68723839311931) (lf 68723839311931)) (node (lf 5704933395) (lf 3408255) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 1613957) (lf 119311441649815) (lf 100066832859176) (lf 1613957)) (node (lf 6375596059) (lf 15638241449) (lf 6375596059) (lf 6375596059)) (node (lf 16040452263) (lf 14020088513050138345532) (lf 16040452263) (lf 16040452263)) (node (lf 105015911309471) (lf 3457353) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 10805715081) (lf 6241820749) (lf 125357211287616) (lf 10805715081)) (node (lf 864779649611399312) (lf 1648378493627318318) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1466515) (lf 17249067201) (lf 1466515) (lf 1466515)) (node (lf 140750441922720) (lf 3408225) (lf 140750441922720) (lf 140750441922720))) (node (node (lf 30238247673875) (lf 139652943790238) (lf 2080894) (lf 30238247673875)) (node (lf 56628540153895) (lf 1859763) (lf 56628540153895) (lf 56628540153895)) (node (lf 35737953558569) (lf 3326223) (lf 35737953558569) (lf 35737953558569)) (node (lf 5436448837) (lf 3252619) (lf 5436448837) (lf 5436448837))) (node (node (lf 1261038684137005064) (lf 1062975421309026468) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 15906250923) (lf 8389615675) (lf 15906250923) (lf 15906250923)) (node (lf 1564735) (lf 3359031) (lf 1564735) (lf 1564735)) (node (lf 14430134419) (lf 92369177608216) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 83572548509828) (lf 999917328870719638) (lf 126455112319016) (lf 83572548509828)) (node (lf 12819095703) (lf 16846282987) (lf 12819095703) (lf 12819095703)) (node (lf 1369121227842846736) (lf 140754468831452) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 140200551833775) (lf 3424597) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1237139) (lf 68725718556701) (lf 1736788) (lf 1237139)) (node (lf 15235063971) (lf 1007733) (lf 15235063971) (lf 15235063971)) (node (lf 12550824099) (lf 3227907) (lf 12550824099) (lf 12550824099)) (node (lf 6778691653) (lf 3514795) (lf 6778691653) (lf 6778691653))) (node (node (lf 10256777044239291965458) (lf 193520221159456) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 127005875298467) (lf 8389566549) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531963) (lf 3408153) (lf 1531963) (lf 1531963)) (node (lf 7315496973) (lf 3375485) (lf 7315496973) (lf 7315496973))) (node (node (lf 10805780617) (lf 128108608643239) (lf 10805780617) (lf 10805780617)) (node (lf 129754184630412) (lf 8255135803) (lf 129754184630412) (lf 129754184630412)) (node (lf 69823350956079) (lf 3506487) (lf 69823350956079) (lf 69823350956079)) (node (lf 1531287651155091538) (lf 117657945423896) (lf 1531287651155091538) (lf 1531287651155091538))))) (node (node (node (node (lf 1335429) (lf 990910679573217476) (lf 100066027552796) (lf 1335429)) (node (lf 10404368998033204142098) (lf 1044962122311188646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7449468971) (lf 17114816747) (lf 7449468971) (lf 7449468971)) (node (lf 106115691405495) (lf 3326269) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1433759) (lf 14967087323) (lf 126456051843126) (lf 1433759)) (node (lf 2214830105) (lf 15906726117) (lf 2214830105) (lf 2214830105)) (node (lf 3959873587) (lf 141304358887615) (lf 3959873587) (lf 3959873587)) (node (lf 35738356228129) (lf 3424599) (lf 35738356228129) (lf 35738356228129))) (node (node (lf 1745043) (lf 6376087639) (lf 139652339056726) (lf 1745043)) (node (lf 1384613) (lf 1007699) (lf 1384613) (lf 1384613)) (node (lf 93696104730989123407855638) (lf 3547567) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1884359) (lf 3457383) (lf 1884359) (lf 1884359))) (node (node (lf 963857191877664914) (lf 15504007331) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 89464347826474012186542088) (lf 7986798647) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1126004372998078618) (lf 3195163) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1712332) (lf 3539325) (lf 1712332) (lf 1712332)))) (node (node (node (lf 4630585349) (lf 12618104419007622332438) (lf 1277980) (lf 4630585349)) (node (lf 10478164998020239958042) (lf 7047258153) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16040468655) (lf 2072701) (lf 16040468655) (lf 16040468655)) (node (lf 140200686117047) (lf 3440961) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 5435957257) (lf 1810525) (lf 1523770) (lf 5435957257)) (node (lf 4362346521) (lf 16980484301) (lf 4362346521) (lf 4362346521)) (node (lf 1499315) (lf 1153061709118423230) (lf 1499315) (lf 1499315)) (node (lf 11806208975238511067168) (lf 3359067) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 1745029) (lf 140202699612375) (lf 139653278580836) (lf 1745029)) (node (lf 1876133) (lf 679987) (lf 1876133) (lf 1876133)) (node (lf 104465887019158) (lf 3244303) (lf 104465887019158) (lf 104465887019158)) (node (lf 181426532859980) (lf 3309935) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1261038684137005078) (lf 107598678076773038304034852) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12550758563) (lf 1900760) (lf 12550758563) (lf 12550758563)) (node (lf 68723570860061) (lf 3522845) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107619411) (lf 3441023) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 22541666164741) (lf 999917878962176198) (lf 116559507521576) (lf 22541666164741)) (node (lf 10805829783) (lf 128108541542568) (lf 10805829783) (lf 10805829783)) (node (lf 16040583343) (lf 14020088509751603462204) (lf 16040583343) (lf 16040583343)) (node (lf 140200551866551) (lf 3195211) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 11879587985) (lf 8389369941) (lf 1572928) (lf 11879587985)) (node (lf 11208532131) (lf 131407344877742) (lf 11208532131) (lf 11208532131)) (node (lf 12550856883) (lf 17249050817) (lf 12550856883) (lf 12550856883)) (node (lf 1153027620231053472) (lf 3440993) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 30238650343447) (lf 193520355475536) (lf 139654889193596) (lf 30238650343447)) (node (lf 100616656707747) (lf 1728691) (lf 100616656707747) (lf 100616656707747)) (node (lf 35737953558553) (lf 3227927) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241787981) (lf 3449251) (lf 6241787981) (lf 6241787981))) (node (node (lf 10805780631) (lf 1892455) (lf 10805780631) (lf 10805780631)) (node (lf 15906201765) (lf 8523833451) (lf 15906201765) (lf 15906201765)) (node (lf 35738356244535) (lf 3408183) (lf 35738356244535) (lf 35738356244535)) (node (lf 1744981) (lf 100065759117336) (lf 1744981) (lf 1744981)))) (node (node (node (lf 92369178402948) (lf 14564384981) (lf 1376296) (lf 92369178402948)) (node (lf 14966579351) (lf 16040943787) (lf 14966579351) (lf 14966579351)) (node (lf 12953460911) (lf 2089087) (lf 12953460911) (lf 12953460911)) (node (lf 140200551833759) (lf 3473749) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 1269907) (lf 139103053766813) (lf 139652204838996) (lf 1269907)) (node (lf 1351717) (lf 958547) (lf 1351717) (lf 1351717)) (node (lf 12550824083) (lf 3252619) (lf 12550824083) (lf 12550824083)) (node (lf 5704818693) (lf 3539297) (lf 5704818693) (lf 5704818693))) (node (node (lf 118209782161559) (lf 6913040483) (lf 118209782161559) (lf 118209782161559)) (node (lf 819750800968704162) (lf 7852564565) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 94905178124558541550665770) (lf 3424537) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906611405) (lf 3391869) (lf 15906611405) (lf 15906611405))) (node (node (lf 14563942553) (lf 131407277777063) (lf 14563942553) (lf 14563942553)) (node (lf 129754184581260) (lf 17114833147) (lf 129754184581260) (lf 129754184581260)) (node (lf 69823350956063) (lf 3522871) (lf 69823350956063) (lf 69823350956063)) (node (lf 1531287650685304900) (lf 1245208) (lf 1531287650685304900) (lf 1531287650685304900))))) (node (node (node (node (lf 1335443) (lf 1761367) (lf 102265050841116) (lf 1335443)) (node (lf 102814874558611) (lf 1071984270166769830) (lf 102814874558611) (lf 102814874558611)) (node (lf 7449468967) (lf 17114816731) (lf 7449468967) (lf 7449468967)) (node (lf 140200686117051) (lf 3350935) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 11678236816) (lf 16846135515) (lf 1490998) (lf 11678236816)) (node (lf 2214830097) (lf 16980484331) (lf 2214830097) (lf 2214830097)) (node (lf 3691405347) (lf 141304358756543) (lf 3691405347) (lf 3691405347)) (node (lf 35738222010401) (lf 3473751) (lf 35738222010401) (lf 35738222010401))) (node (node (lf 1253509) (lf 8523604059) (lf 126459138850916) (lf 1253509)) (node (lf 11342749829) (lf 1007667) (lf 11342749829) (lf 11342749829)) (node (lf 93696104703966975552176150) (lf 3195149) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5436399685) (lf 3506535) (lf 5436399685) (lf 5436399685))) (node (node (lf 1253401) (lf 107598678076773038304280644) (lf 1253401) (lf 1253401)) (node (lf 128104984289447) (lf 7986667575) (lf 128104984289447) (lf 128104984289447)) (node (lf 1126002723126591642) (lf 3277083) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5839167571) (lf 3359103) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1122437) (lf 12618104422856248573974) (lf 138548935098396) (lf 1122437)) (node (lf 10478164998020239958028) (lf 15638257893) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819226795) (lf 14020088513050675347548) (lf 12819226795) (lf 12819226795)) (node (lf 140200686117039) (lf 3506497) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 5436219409) (lf 6241869909) (lf 138550948364346) (lf 5436219409)) (node (lf 4362346513) (lf 69826438324327) (lf 4362346513) (lf 4362346513)) (node (lf 1532083) (lf 1153061708313116862) (lf 1532083) (lf 1532083)) (node (lf 11806208974138999439392) (lf 3318163) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 954848893111255172) (lf 140202699579551) (lf 1884262) (lf 954848893111255172)) (node (lf 30239321546787) (lf 2056371) (lf 30239321546787) (lf 30239321546787)) (node (lf 100617260679318) (lf 3260687) (lf 100617260679318) (lf 100617260679318)) (node (lf 1925339) (lf 3342703) (lf 1925339) (lf 1925339))) (node (node (lf 1261038683667218440) (lf 1062977070778040484) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1053944579064422562) (lf 2056315) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68723839311901) (lf 3457321) (lf 68723839311901) (lf 68723839311901)) (node (lf 14430150867) (lf 3539327) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 22541666230281) (lf 972895731106496662) (lf 117659019165736) (lf 22541666230281)) (node (lf 12819112095) (lf 7449960491) (lf 12819112095) (lf 12819112095)) (node (lf 35737416622121) (lf 140754468946156) (lf 35737416622121) (lf 35737416622121)) (node (lf 140200551866543) (lf 3342667) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 7674638256168252833928) (lf 6241820701) (lf 138551351017536) (lf 7674638256168252833928)) (node (lf 11476967587) (lf 139654017663150) (lf 11476967587) (lf 11476967587)) (node (lf 12282388643) (lf 141304291885248) (lf 12282388643) (lf 12282388643)) (node (lf 140750441808032) (lf 3473761) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 47832447000599) (lf 193520355475488) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617059377319) (lf 137454121795762) (lf 100617059377319) (lf 100617059377319)) (node (lf 31339772715033) (lf 3277079) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315529805) (lf 3187075) (lf 7315529805) (lf 7315529805))) (node (node (lf 14563877015) (lf 108203214782563847118798918) (lf 14563877015) (lf 14563877015)) (node (lf 15906201741) (lf 8523833435) (lf 15906201741) (lf 15906201741)) (node (lf 69823350956091) (lf 3424567) (lf 69823350956091) (lf 69823350956091)) (node (lf 12544308438262509879364) (lf 105563317338136) (lf 12544308438262509879364) (lf 12544308438262509879364)))) (node (node (node (lf 1207006482650996740) (lf 14564384921) (lf 138549740404776) (lf 1207006482650996740)) (node (lf 1318945) (lf 1941613) (lf 1318945) (lf 1318945)) (node (lf 12953460905) (lf 14093884496544902529118) (lf 12953460905) (lf 12953460905)) (node (lf 9371810785588751483038) (lf 3539285) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 1728659) (lf 139103053652125) (lf 125358687682646) (lf 1728659)) (node (lf 11342749859) (lf 1007735) (lf 11342749859) (lf 11342749859)) (node (lf 1458340) (lf 3350935) (lf 1458340) (lf 1458340)) (node (lf 125908377247941) (lf 3424613) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 118209782145171) (lf 15504023779) (lf 118209782145171) (lf 118209782145171)) (node (lf 1035923583082487970) (lf 8523800679) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 94905178124558541550665754) (lf 3473689) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 663629) (lf 3416479) (lf 663629) (lf 663629))) (node (node (lf 1269787) (lf 127008828350631) (lf 1269787) (lf 1269787)) (node (lf 3288719399) (lf 16980599019) (lf 3288719399) (lf 3288719399)) (node (lf 69823216705591) (lf 3359035) (lf 69823216705591) (lf 69823216705591)) (node (lf 1531287651155091524) (lf 138548666662936) (lf 1531287651155091524) (lf 1531287651155091524))))) (node (node (node (node (lf 10872832132) (lf 12618104422856248672326) (lf 117658213859356) (lf 10872832132)) (node (lf 120409073868947) (lf 7047274597) (lf 120409073868947) (lf 120409073868947)) (node (lf 11879702695) (lf 17114816699) (lf 11879702695) (lf 11879702695)) (node (lf 106115691372719) (lf 3375425) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 2214731785) (lf 14832853147) (lf 138550679928886) (lf 2214731785)) (node (lf 4362346525) (lf 16980484325) (lf 4362346525) (lf 4362346525)) (node (lf 3691405331) (lf 1153061709118554334) (lf 3691405331) (lf 3691405331)) (node (lf 11806208975238779568160) (lf 3490135) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 1286277) (lf 8523604055) (lf 1867876) (lf 1286277)) (node (lf 15369314469) (lf 811091) (lf 15369314469) (lf 15369314469)) (node (lf 93696104730988573316399126) (lf 3162383) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5436383241) (lf 3211631) (lf 5436383241) (lf 5436383241))) (node (node (lf 31338296188951) (lf 107598678058756990325784612) (lf 31338296188951) (lf 31338296188951)) (node (lf 792726454291169416) (lf 2097384) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 35738222026781) (lf 3391773) (lf 35738222026781) (lf 35738222026781)) (node (lf 6107603027) (lf 3383707) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1351813) (lf 122610110881943) (lf 139648446742556) (lf 1351813)) (node (lf 4228112411) (lf 15638257833) (lf 4228112411) (lf 4228112411)) (node (lf 12819226791) (lf 14020088513050675216444) (lf 12819226791) (lf 12819226791)) (node (lf 140200686117023) (lf 3522881) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 10805715085) (lf 8389369947) (lf 139650460008506) (lf 10805715085)) (node (lf 864779649745649816) (lf 69826438291503) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1466531) (lf 17249067261) (lf 1466531) (lf 1466531)) (node (lf 140750441922736) (lf 3375457) (lf 140750441922736) (lf 140750441922736))) (node (node (lf 1237015) (lf 122610177982622) (lf 2064508) (lf 1237015)) (node (lf 30239724216359) (lf 1859795) (lf 30239724216359) (lf 30239724216359)) (node (lf 104465886920854) (lf 3293455) (lf 104465886920854) (lf 104465886920854)) (node (lf 15705260236) (lf 3482023) (lf 15705260236) (lf 15705260236))) (node (node (lf 10330428900450345598984) (lf 1044961022799544484) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879669925) (lf 8523849851) (lf 11879669925) (lf 11879669925)) (node (lf 1423205656064114716) (lf 3178801) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 14698602707) (lf 85772107743256) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 2751668233) (lf 999917878962077846) (lf 125355600674856) (lf 2751668233)) (node (lf 14966595743) (lf 16040960235) (lf 14966595743) (lf 14966595743)) (node (lf 35737416572945) (lf 140754468946140) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200551866527) (lf 3391829) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 1204243) (lf 8389369885) (lf 139650862661696) (lf 1204243)) (node (lf 12013838499) (lf 974965) (lf 12013838499) (lf 12013838499)) (node (lf 12282388627) (lf 3195139) (lf 12282388627) (lf 12282388627)) (node (lf 1613893) (lf 3490145) (lf 1613893) (lf 1613893))) (node (node (lf 10256777031044749778962) (lf 193520355377184) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 127005875314855) (lf 8389566565) (lf 127005875314855) (lf 127005875314855)) (node (lf 35737953443865) (lf 3375385) (lf 35737953443865) (lf 35737953443865)) (node (lf 5167947789) (lf 3219847) (lf 5167947789) (lf 5167947789))) (node (node (lf 119307280507017) (lf 108203214755541699262988326) (lf 119307280507017) (lf 119307280507017)) (node (lf 129754184630436) (lf 8523833403) (lf 129754184630436) (lf 129754184630436)) (node (lf 69823350956087) (lf 3473719) (lf 69823350956087) (lf 69823350956087)) (node (lf 1531274456545771588) (lf 116558433779736) (lf 1531274456545771588) (lf 1531274456545771588)))) (node (node (node (lf 148437157003280) (lf 119311374647448) (lf 117659958689846) (lf 148437157003280)) (node (lf 4362346527) (lf 68726792478821) (lf 4362346527) (lf 4362346527)) (node (lf 12953460881) (lf 14093884496544902529086) (lf 12953460881) (lf 12953460881)) (node (lf 1581121) (lf 3359063) (lf 1581121) (lf 1581121))) (node (node (lf 1253523) (lf 995415378645057692) (lf 1753174) (lf 1253523)) (node (lf 1351843) (lf 974931) (lf 1351843) (lf 1351843)) (node (lf 1499191) (lf 3449251) (lf 1499191) (lf 1499191)) (node (lf 6912925767) (lf 3457381) (lf 6912925767) (lf 6912925767))) (node (node (lf 118209782210711) (lf 15369789603) (lf 118209782210711) (lf 118209782210711)) (node (lf 1035927981531652258) (lf 8523800663) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 94905178124557991190806554) (lf 3490073) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5436448785) (lf 3441021) (lf 5436448785) (lf 5436448785))) (node (node (lf 50031738724379) (lf 1071984270166999238) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228259887) (lf 16980599003) (lf 4228259887) (lf 4228259887)) (node (lf 69823216705583) (lf 3391803) (lf 69823216705583) (lf 69823216705583)) (node (lf 119311307530437) (lf 139648178307096) (lf 119311307530437) (lf 119311307530437))))))
set_option maxRecDepth 524288 in
private def p1688487 : Prog := (q (q (ReplayFast.packedGroup 6 0x121e09780c10279034e09780d287a3010c02583d088cf012c02180c5090e001a202c29105cd0efe14b8314876b0cbc174434f869e0ed2145c169080909ae10d846682770b6c0dc828b09560efc13540eb827203aa042c13b010a058a24ac0c303790d16007804c811f04cc24a401d81160234047801d068a0d221bbc09300c1049e1c88376824b04d409b800680030494093800084e309c4008800689fb0d6c1d9440582da0f3c202431d85be091c18e44fb84660b6418783df073212aa277c2d9047213bc1784111850609fc06dc11101b513e60ab80a1094d13de26b840289eb062c19881b089e7134c1ee446185b208cc23044f188ba0c3a03fc07f03cd13be1ef839903ed13b61ef839903e90bc6178816b06a113ae09e8131025e135a274c17d063d139e0c5814a89cb04ac25a44e38262001a066c141019a050a270c12b0316052226fc0ab034d13760b380a7034d136e080831e894308b412a41d383a607440fb42a7854e111a110c4a1003d079e0f3822d048a08820a8c1510835065e0cb8371095d13661e7840087870f0c09884d7808e001a1e1c13d01920f0a26ac16707ba134c200415182a2113a15bc2b7034d134e06480bf078513460ba84b2831306d40d881890235017e02f8214838f05e40bd834a82a305440e344a9846a12a41ac84cf872e12aa266c2f702ea057a265c149029a02641afc03900c505460a883fb06660cbc215835f08490f1e064813c86bf10cc22881750156055c1ee800f094e0d7c1c684b3078e102a264c3b704a9131e0f284af04120e7c1ab42518686129a02fc05f04a2084a262c10f01b9126612e828d04d90f9e10f82ea80070014001804c86770e2c1ad815706750ee60ab83b887bb04ac09e418f863a11ac103415f85be12620a8c151089d047e0da81b1023e063a054c245049211e200ac015015201c20a8c15102bd0f5e0f481f887ab0ccc197843682bf057c0e343cb85560a940e7415f866610ca00fc2f7063e057c0818295003e0f2c15843d381420adc25943d18726001a0a8c151079f011c1e3c3930787010400343b9815606aa19dc0ab094d090e0be82e1024605540cb80cd028105460a883fb048610e215bc38b06b6129a121c42b081602840b984b307160d6c091838708b60e241cb807100d6004c00a8235019a090c0a041c7862e0c6417e82ff0556073a067c1c703ed033606780cc84870adc12140cd819a0cea1d6c35b07a505460a8815307e10eae1708140870b0c1c0b04087844e0c24043813902c9021e1848007010e04ec0b24087810e001a1c1c3850705007e1d6801e86a70f441a9400187ae00021a2c3d706890d1e1ea834686ff0f741bf43a787720e9a1c8c3cf07850d3e1e7839084430f9c1d58220803f0d3c00f4347868e007a1a5c34b003d065e0918196872704bc248434d86da0c3a19bc34d003d000619b800086fb0f9c1be410980660422075c0eb02c1072e0e582b107260f5c1e344c380be052a129c2cd0655089611282230655071612981c5040d0f26177830e869b0f241a644c1844a089c0b144bf83ca07e20c3c189030e009214cc32d06560b3414c814901ae0aca121c2bf03f107ae0f58243040d110e1ef830c87470bbc190433f84aa0cfc1d1442988860b942144079851e0b9a018c11d035d0066018800d00f2006225ec2f1046e0c3a1cac3950395122e0a6814b021e122a24dc0f909360c3a1e9c3b304b103e616c80f886db0b0c0fc433b80a6014419d426583720992069c0d3059d0d8602a82e50285046e08f811b00490d6e1e9835a86870d0c1b043498692007a1a0c34106d912ee06b81488973031c09e44b7859a12d6065813c8967059c05081a684cb096c13244b185f61142257c0ab00d512b611a84ab837207da254c0a3094f005c03844a581a60522251c333086d0d7e1dc835e88af115c1ad44a185c603440a040e381a20a24071439f87ce0e7a0dec12d0279042e0198024816306f40e740af8066042c0124021815e008405840278052009c0d5449f83ca082224ec2f702b5126e1ef839987a60e620cbc2e102fa050a0cac195032e009224cc2470641125e17e82ff039d063e0c6818f004912560c1814a8927032c153826c892302fc09e436787ba0d9a074c0d701d1123e0c58328877f0efc1e7839a891b03540c3814e82130424245c09500490dae1a1836a891302f409e4487825e04f219fc33f07650d8e1eb8362890b04742194483854e0c521dec3d30779120623983ae88ff0b44137447d84360ba223dc17d06410dc61b883e706ad11e600f81cb06920f5c1c942cf8292053404c806283ff0b3c0ff826e88ef0a34173447584aa0e341dbc3b9076d0f6e12a83db07ba0ec2234c1ed04290f9623483e487830f4c1e0437b86860dea239c3e707c911c6095814a88df0c0416a446d87d60dd61e98374856b04ac06b814905060a141308113056911ae1f583d3074511a61f3838688cf07b4109435184720c3a19ec01f067a0d42232c23704a903e611981f881db03ec07c80b501d91186055846088c7117c0d34461834e0c3c22fc38908bb0f741ed445b87ce0dc222cc0390299115e1e9838a8677000400f833707ae0d2219cc00106760ce222ac3cf077d07be0f78218871f0d0c1c7439787ba0e5a0fec0c30279031605e80c5000d07de0fb82bb03f9) (q (ReplayFast.packedGroup 6 0x125405580e3075e0eec1d8845b08e60d0c1cb807103ee07540af40e38156033426f841b084a02ac185811502260cdc1c0816f04c601c4254835d088e0a9c1a0849901c611320afc00b063e040413441138616045419b838102de032c2548446800b0b0c09681fd07ba003c0558113075e0eec1d88473071e0e5c26f81d50606057c18f8241000a040408c411387ba003c05582550482091c06684df083600160ac830b022a0cdc1c0816f011201340028039007a0be41b782af04fa044c21f40cd84b20e241c5839706b60332161c0ab03560ae61c4838b071a0e5c1ad83b7019a0962134c0010691033606780708003109420d80010199098e00b811883ab0ae41b641d183a2136c08c41d185ee0bcc17a816f07060e520a0c1d103aa05020ebc1d7003908de269813c83f314041fd41f5825611c40a4813d007207a6059823c83cb08d420541df866a11f20a1c14107bd015e11982d907920f841db809f07be0e640bb83d908e60f8c1c7845b015a015c16580f882830ef41cc826903e9015e0a080570285027e124809e815b02b40d5802d04b1015e0fc82c300ae0c7c1aa8105066d01160fe80450659072e131813908dd069615881cb079a077c19e40a7814e08dc1b8405783ca07a402b41a3816a001a0d0c2ef034a06840d141a585de0e8c18183e9034a13c21c2c0d1056500ae015825886e305b41b8437982ee10921b8c46307910a0e09684b481b70a0c13f80b301b50abe096846e80b7016c0c784fe855b091425040a9863e0abc15680a886df04cc17c84c5029503a612380a702da03a21a6c045000d071e1a581c7022a06aa04fc09f04a90996177826485fb13741f284cc84c30bf413040af800a02ba1a2c2df087d0c6622982df08810b3616e82e108450b1e21482e105be107a147c28f0385097e11982c6829f08ec18b40d984be0b52057c0d9059d00ce0c584f5035e00cc05782cd0292041c0a740af815e123a0f7c24b03dd0b9621282e5087d080e26081ce80230044101431186ca020a17cc133029908261238208843b0ccc18a4207837e081a10bc21d042d0ace09182b285d70d141ee42db817e0f72154c13909210a8e15182a8841b105420e841108320fc412381bf00aa0832154c2a9039d0b2619782fb03b70c540ed8316856705f41d54219830a0e1200dc1c304310036006801a81cf0e5c22e80e685330cdc1aa8058850b112c0bb842084ef137c1b8838684cf0cd41744265846e029c1238302849f02cc003423d8192001a0fdc2db073a07ea062c28f0189071611982d905de0c3c1ec839f03ca0b7c12383df073207d41f083b7038903360aa80cc81cf0b64073419782a6065a10ac2d904ed047e198811e833705ac25e40978336025a03fc2f900fd049e0aa812683e30a1c13241e785ea079a0e6c3d5062d049e0688289024d06ce1c581aa830f010417884d6829f061c2618024826f08f418c4121884a054c21940d3800a034a089c1f100ba0862062c0c505d503960dc82db04cd035621881530841008e1fd8023059210ca011c28500460062031c2fb06560c9c08980628137026c1af4063877e0aca011c18b05d2008c14c80e505cd008e0c58023091a035416681370656083c03140e58366048407280250136053a0d9c18b05320ba417381b3012e073416683a7042907360c581b3012e0a6403c82e9091e0acc0e68311049d0d1e021804b000d099616d8264850b0fec061831b050a0c4e0a984248333109c0a9843481ab03540cc81488623083c2384135826a12920cec31305720c4206bc0d70299026604c819c855f0b740bc82af063d0c8e0de828a80cf0b7c03342f1825e1222033c24700cd0b06003804108110a06180818c817b100c02080bd025e13da05ec403008204f405e84f680cf07941608067050203e2164c153084a030e06183dc8347068c1bc42c185b208cc16042c785b2126a162c44f065e1142160c25507620e5c25f42b588660ccc227428584ea10ca140c3a1093d09d6198845084230b64178418f826a03640a640e9846e0de2062c0d7051e0a14140821105a2053203bc28f05d601e406b812b029a05240c7807704220a1419182b480ef035c095814d051e0bac1678077018a03a20c7c0d7025611620c6c12d02c504760df82df048e09d416082c7031d039e1b6830c815f062c0d881af012e02ba06fc2c506c100661988079023a047c061813d035e04bc00c818d01be039a08cc34706de0462148c21b05d5031e14880c708fe12e213bc45d072e08cc1a6420b855a11e20a2c21b05d60a3c0e1806081830304275412785c601540df82c904160b2c1638145024e09da164c2e307520e941bd8391028a0b2413b432d825e138a18ec15506390c16055815f00de0d0c1f643038642120412a406183da086c030427b851a0baa10ac2cd06060c140a4824f065a09ec15940978126025c10a43ad875a01c21d3c20f02950de61ed830e86e311cc1d140a381461192142c28f050906761918113033908361d1846b0419094e19882e8842b094c0a54213823606ba030c2150426026c01c806084130de41ba83a707d60822130c26105a909a6163826884130824161815e863b0b2c15f80cc84eb09d41e283c1074e0fac10382c30639030606083c280db05141b8806c87430e5c1d04501872613fe022803f000d) (ReplayFast.packedGroup 6 0x4e405640af814e012c10d831b058e0c4c17780af048e09dc0b68104815f086c21f404b84360c6c16381c102ee05ec0bc8411083e04b400b80ab0096108c146825d04fe036c24c81ff04de02b614b82d5061202c2025c247037e0a24057804b023a07740f0820a814f086c09980ce80df00b418d819f015a01ba051c31b033e02b2037c02d00b60a0c215817502d201bc20980ab02ae0ada037c001057e0bbc12f405980020b84212402d805a040402c802d00de119c20e406f80b2016c220831b0632055c00b806f084e05dc03bc055017e082406f406f805a016c032812b00850166016831b033e029c0ef805900d210f402d824705be0c6c0cf806f050a035413b406f887a016c0168059082e01bc024840880df091c16f80e9014601dc15d83af088a0e7c1034059887a0bbc02d8157002e01bc0b68059017e1082037c05b002e055c21e82df05de02ac12380bf04ee10840b88471009e01bc1ad83b308ca0162053c0a700d2029c016805b01fa040406641138636067c13340cd82da0bbc06681058092055c2018017017d03f6016831b01fa029c0b4842b0266016c01680cf80ca010a057c1eb045e0cfa025c257069e0722021c3dd00860b3c025824e814f00b418d819f03be02bc016805b014e04140cf812106360b1c06780cc820b05dc08240a7833e048416b80e9014e107a057c0af0059029e0bb80a6820b012420140e985de03a2080c31b01fb067c0ef40cf848e09da066c049080d01061548040817f05dc02a8304805b10e4000844f057a0afc170802c817b000421c402d884a13cc016405b8a02016c1e883f6817302e41a340af8096010c16d800680b7000417082df05ba10941fd843f00b61132056c335080902a6166820c802b055c00a409f85be0992041c17505f90206180821c80d704ac057800f04f2132a033c4f908ae134202cc3dd019202fc16040418806010427b404789e6102a01bc45f004d00b616c8447081606e411c84ed004f0b640b68350801f0abc0de803d0479000600080bb027a04c409784d7004e1404007842b07f600dc2054027800202ec0cf81f907ba0482007c001017606f2000c19f03e60004013850107fa00b40078131025a04bc2158007006e011c206400f833e07cc00080270a0200b41fe800f085600dc11b840c801f067c0f98001004e003c24a841c801f067c28081f30002009c01683fd001e10ac01b83cf0819003e0cf81f30002009c0968059046a1034020813d001e0aa40034059833e07cc00080270a020ff401680ab025a12d422484cf00af0d64253402d87fa067c0cc8157025607f420e40278a020fec013823305de0b640a981570156019c0d0824900b201a418783d907c60f7c1f08473071e0d0c1cc83b7063e06a41eb8259020200b414c805680d305b4009828a80b3054c0ab806702e205d4029842a80af033c034402780a2009a029c12d092a04f420a8411001e02fc0a5805d000d01460ba842b025a04f405f800f02e20de40a58039000d009e0cf81f300a60b64053823305de02ac230830302d20924215812d027a003c0658057092a002c00a802707720454028405785520b02029c0010a020ff402b817102ee0fcc09584710292014c0e283f900ba0bac1ee80b30785014e0b6805307dd015e280800107fa0b6405383ef09e60fcc02b8053800a0a2a028c2d904660bbc1a4836300a20ebc1d8839708ba0f5c186808105420a7c0f3847880a30b6411982ef055a09640288479053e06e40a1830c80a30b6415081410885007e09583010502007c0b04037846a05d405582b9096500060fc800102ae0484061841a8057136406180bc803f00ec00f4027871a0edc05580cc80031404000817102ee05d4215812d0502009c044803b078e0132013c12d06020584140803b003e03ac27b401f87ba003c0d1400183f21404000801f002a106c17883c303c900560558015022e0d6c0d9401f8a0207e4000822d046208d4115830b004e0bdc01580e1018602f4091819700a6014401b838708b60df423982b3063e0c8408280a9066e0c4400f40378156137c0d581d107da0dec15980fd023100ae0ac830b0a020542013c42b000a0792009c49500171004002c2a9078500060558001000a009c08980ac800b0e2c1c6835b076e00ac0384001800a10ac05582b903560bdc1818247049200041d783bb0762116c2398343072e0c7c038806b03ee0404005834b06a6004c08c82430849004e027813f02560f7402c814d001e00dc1274001800a10ac05582b909a206ac17b83030492000407080c3002602f2000c0ab04b2001421582b903560bdc1818249013e000420880138232040407e831f08da0aca000c0ab05720bdc1818249015606ac08a833706ca134412284250246065c02880830002004c038835708b60df42398220813f02ac15c84d10356137c17b8303048e092409f84d5022a071c19b835306ca04a402c84af06b20e5c0fb81bb013d04a61ee800f006e13cc026409f86a6091c124824505ee01640418339095e04a41ab835906fa11cc1cb801f03a602a2000c41b015606ac21284d10492091408a833706920d94041812304920bdc000837306ea0dfc1f5801f03ba02a2002c0ab0586027c002802d00520eb2089c4fd00e1027e124809f06060ec4071c39703a900161618159000a))) (q (ReplayFast.packedGroup 6 0xac40d283cd04b2029419e403180e20f2c0354007806210cc0008007008900c60188045808a0fea018c06f00ca061c205806900621014223403180de01940c3840b00d2012c0cf84ad0736115402e81f101760a742428059006101c617f814e80df119c21c406987f6001415a806f07320f7c108806880df0fec00282b5046607dc0db84ad018e111a035c137092e0c5201ac1bd010200d406482ab01e6021c11f4069892a10aa000c451000210ca033c2830855018e25b848280c314041fa405f824605f424e405380a606ba02ec25b050e039202dc07b023d00a60148467087500a602283ff000a10dc0148275080a112a014c1b9008a0ffc002802908a6128c01484530962016c1cd8455062a0a740f8804a8053061c20784ef0051016e0c3840f046a07da02cc0250369015e0c58097042500660618018804b03ec07b802f012a0434012400f85ee003a008c2f70021009e198802680670cc4019400780ca001a009c2e1002500ae170802a80ab05541c24027837a061401380ef035d001e070800680a706c408380930215008e1398022803709cc00d4051831e1132026c2610899012e03c844c809309cc1494043851a1132020c27301b900fe13981c2807711dc226403787f6106c21f8127084900d61808333062d00ae17b847a804f04b410c402385260b9a010c29d0275007601f84870699001e0118006802b01cc01c837680270bdc2744011830205740488320801f05fc0ad8103063d003625881cc801302cc05b8148800f0014004800d000e104a006c009065e0bec03c82c9062a0c5c152800d039d002620d800f00ca004402f847d05220a3c004826a8023113c007849508560044055828b084a05cc09181a7070e116c1b0843e802301940a2400f800a10e2004c325026a0d1a003c32f05f6003c1da4005805a0024032800502a6055c189802b02ce05b4215801d000e064c0084005800a004c004842b02ce102a006c22300c50016000800509620044009801503e6067c032812d065e0c5418b82c9004208fc1138165032a03d407881e3001a00d200ac00503e60194013800109620cbc18a82c9054a01e40e7824b00c5004e002800109620cbc18b823b07960c52005c29d01cd0016227800903e601940b6816908560c1c0968005027e004c0c9800b02c5001600a8005084900560348008800b08cc0558005002a129c1ab835908b60e5c07c81f703760c72004c009005b00042284029892a10ba004c00900ca008c0ab841a801300dc004802d0052106c254804b088d00b601b802d00f100a600280a10052113a01bc009014200140168029089e018c120823508ea069a016c0090142001400082c5005308e40d3802901c60e22014c037034d0026004815700ca008c26c4009881600241978009000212c418b823b0456076c18a8005039e02ac14b81a7064e0e3412084c8803f12c424140098012113a009c12b060e064c0b0808507ba02d426b4009800a02ac00f81a6800b0004228800100ca00140048157003a12c4009401d80461072009c17100230cbc00e40098012004c0084027843e0ed200ec329062e08940ed8315052e073a009c001096208140b88065003a004c0b8820505ca00042588005058a0cac12084c6802701542124011800a113a004c01102e605c40008065002612c4004841f003b0cbc238809b06550026009801102e205cc00084b1084a0cbc0044013800a00440b9844102e2109c095814908e201740f483dc802305c40028007089e10ac096832f02c20ca40ed83170536080a003c2fb060e10b2002c005085605c40fa8006801311c4195820f05d1001e0b98424800b0004004816d000e0c1c002840e80170044064803b0099001e004812d02e2058c01d817101d6001c0648322801302ac16c8171001608e4004815302ae007400983de803b08e416c802705da063403e808b06d2004e1cc84bf00a500260b8800b00260e2400480ff03590026004800a802708e41b3845d0116009c03e82ed0319002611c8009035a0e241cb845d03aa009a004c23900260f8c1ef834306d60e64038808d03ee00a400481d6802708e4013819d03aa0e741a1836b00e20234014800903b20072005c00b02ae004a00fc215071100461ee804080171254005821500ad003e10083168003003c233800f0086125421c819f0002016416e812b089a031425d80790132035a007c41b003e0124016800f00b6019418d801100c2070c025c28d04ba124a008c21b002209ec0e1400f80b600b4024800f0856055c03380c10815003e21c800105ba1134243825d001d012620d805b003e0144016806b0856012c024815707a6102a035c065009607b415780b903da0f7403083470396070a025c447087202ac0ab800103720afc12881fa803f0144016805b003e10ac20d80430092055c21f80830815010e1a280bc803f007c18d8065025a010c21282c70626106c21f801700ed007e032831b003e0b1c05e401f825a007c1ee819109960d7c059836f00d60f9a016c44f005a028c025405f81a60d1a025c04b022500460f6846904d6017c02e822304520044003812501b1012e037802d00b6086c025842b02ea029c20a809f09b1029e0ab816902ea0cec26f404b8436070405380ad00ca012c05780a8815b0a3412e827f01b60444136826f03fe) (q (ReplayFast.packedGroup 4 0x1a006c22b04660034227401180060ba403283d1043d003e00280190051001e20d83d1087212ac1ce8343000a001c0aa845100661092003c00507260f4421c84a9094e027408f83c3081d001621983d1002210e2001c003000a0184016832f07a20022002c3d106660022001c3d10872001415a83d106160022000c0010062102a000c1f306360004003841b011208d40318447006a003c212812b07ba02ec00982eb000600e401e8189029a052c084848b021e00bc020804d004203b2009c2e9000e01d427f802300a1003e031844703f2001c00b841a801310e4227801308a20004004801d084a0304205806705b205ac0cd800f038a10fa007c3d908e600ac120845b02fa048c17080070836003c068803f028e0154027821707f500762728009888e00742128009004e10aa004c183011e06f400480390479009e17784fb02d6011a00ec447000e106c1e7850108160fec00bc1550951004e21c8013008a109400b844704a6001c20d805b07260fec0aa84a90786102a00bc331007600fc003841b008a109406882e3004e0074243842b07f600dc0918155002e01b402781ef096a032c15182d1026209c2022c3310256062c270805309cd004e21c8433002300140fc400f846a048c1ec83e106fa11cc03f83b700be003c0088013052a) (ReplayFast.packedGroup 2 0x28083fb07a2000c21c800500020022002c451000e000c17380050086111a002c06507a2000c00282e908720b9c007811f00ae087c00a809d033e003402480cb096a007c169844f00360904126825502360ec40d7800b0049001e00883d1087200140cf800d001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1688487 : (runProg 5 (evenMask 217) (s1688487,get4 s1688487 0) p1688487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h44 h48 h56 h60 h64 h74 h90 h92 h94 h100 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u86 := (R (R (R Z4013 u22 22) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s1688487 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u74 Z2156 74),Z3960,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z620 u5 5),(R Z2642 u123 123),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u7 Z1139 7),(R u121 Z3138 121),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1569,Z3602,Z1569,Z1569⟩⟩,⟨⟨(R u71 Z320 71),Z2299,Z4044,(R u71 Z320 71)⟩,⟨Z770,Z2770,Z770,Z770⟩,⟨Z1225,(R Z3234 u64 64),Z1225,Z1225⟩,⟨Z1607,Z3718,Z1607,Z1607⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z2382,Z4145,(R u90 (R u74 Z472 74) 90)⟩,⟨(R u90 Z899 90),(R u57 Z2923 57),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1363,Z3335,Z1363,Z1363⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3787,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R Z540 u67 67),(R u121 Z2525 121),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z970,(R u57 Z3012 57),Z970,Z970⟩,⟨(R Z1495 u94 94),Z3439,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R u36 Z2029 36) 48),Z3878,(R u48 (R u36 Z2029 36) 48),(R u48 (R u36 Z2029 36) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2193 u44 44),Z3974,(R u1 Z36 1)⟩,⟨Z652,(R u36 Z2657 36),Z652,Z652⟩,⟨(R u71 Z1163 71),(R u121 Z3150 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1585,Z3615,Z1585,Z1585⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z2316 101),Z4049,(R u7 Z340 7)⟩,⟨(R u48 Z776 48),(R u86 Z2798 86),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u57 Z1253 57),(R Z3259 u123 123),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z1630 u64 64),Z3724,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R u48 Z2392 48),Z4156,(R u90 (R u74 Z485 74) 90)⟩,⟨(R u90 (R u86 Z907 86) 90),(R u57 Z2927 57),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R (R Z1389 u92 92) u123 123),Z3384,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R (R u36 Z1843 36) u44 44),Z3823,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z2566,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,⟨(R Z1020 u92 92),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1504,Z3454,Z1504,Z1504⟩,⟨(R u57 Z2074 57),Z3882,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z2205,Z3982,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z720 7),(R u124 Z2688 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z1174 71),(R Z3182 u64 64),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1591,Z3656,Z1591,Z1591⟩⟩,⟨⟨(R u71 Z365 71),(R u48 Z2340 48),Z4073,(R u71 Z365 71)⟩,⟨(R Z810 u112 112),(R (R Z2829 u39 39) u56 56),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u124 Z3297 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z1655 u92 92) u94 94),Z3759,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩⟩,⟨⟨Z496,(R (R Z2432 u103 103) u112 112),(R (R Z4164 u56 56) u120 120),Z496⟩,⟨Z926,(R u121 Z2943 121),Z926,Z926⟩,⟨Z1399,Z3390,Z1399,Z1399⟩,⟨(R u37 Z1906 37),Z3854,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R (R Z572 u10 10) u44 44),(R Z2592 u122 122),(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,⟨(R u86 Z1106 86),(R u57 Z3112 57),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1553,Z3572,Z1553,Z1553⟩,⟨(R u121 Z2106 121),Z3940,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z2222 u123 123),Z3994,(R (R Z189 u67 67) u100 100)⟩,⟨(R u71 Z748 71),(R u101 Z2740 101),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z3210 u94 94) u122 122),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z1597,Z3710,Z1597,Z1597⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z2348,(R (R Z4136 u56 56) u120 120),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u65 Z847 65),(R u57 Z2915 57),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z1279 121),Z3321,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z1726 36),Z3763,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R Z519 u3 3),(R (R u48 (R Z2461 u44 44) 48) u64 64),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z958,(R u57 Z2952 57),Z958,Z958⟩,⟨Z1447,Z3433,Z1447,Z1447⟩,⟨(R u37 Z1915 37),Z3873,(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨(R u74 Z583 74),Z2624,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u57 Z3124 57),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1562,Z3578,Z1562,Z1562⟩,⟨(R (R Z2140 u10 10) u44 44),Z3952,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2164 u122 122),Z3963,(R u65 Z22 65)⟩,⟨(R Z621 u5 5),(R Z2644 u123 123),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u7 Z1145 7),(R u121 Z3142 121),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1580,Z3604,Z1580,Z1580⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z2304 101),Z4045,(R u71 Z330 71)⟩,⟨(R u48 Z771 48),(R u86 Z2786 86),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u57 Z1248 57),Z3246,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1612,Z3719,Z1612,Z1612⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R u48 Z2383 48),Z4146,(R u90 (R u74 Z476 74) 90)⟩,⟨(R u90 (R u86 Z901 86) 90),(R u57 Z2924 57),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z1364,Z3339,Z1364,Z1364⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3789,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R Z541 u67 67),(R u121 Z2529 121),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z994,(R u57 Z3014 57),Z994,Z994⟩,⟨(R Z1496 u94 94),Z3443,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3879,(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2194 u44 44),(R (R Z3976 u56 56) u120 120),(R u1 Z39 1)⟩,⟨(R Z675 u10 10),(R u36 Z2663 36),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u71 Z1165 71),Z3158,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1586,Z3616,Z1586,Z1586⟩⟩,⟨⟨(R u7 Z341 7),Z2329,(R (R Z4061 u56 56) u120 120),(R u7 Z341 7)⟩,⟨(R u48 Z777 48),(R u86 Z2799 86),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z3260 u123 123),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z1631 u64 64),Z3733,(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z2420,Z4157,(R u90 (R u74 Z486 74) 90)⟩,⟨(R u90 (R u86 Z908 86) 90),(R u57 Z2928 57),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R (R Z1390 u92 92) u123 123),Z3385,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3824,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z2567,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,⟨(R u86 Z1054 86),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1510,Z3458,Z1510,Z1510⟩,⟨(R u57 Z2076 57),Z3883,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨Z155,(R Z2217 u123 123),Z3990,Z155⟩,⟨(R u71 Z736 71),(R (R Z2696 u100 100) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z1175 71),(R Z3184 u64 64),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1592,Z3663,Z1592,Z1592⟩⟩,⟨⟨(R u71 Z368 71),(R u48 Z2341 48),(R (R Z4075 u56 56) u120 120),(R u71 Z368 71)⟩,⟨(R u65 Z840 65),(R (R Z2855 u103 103) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1274 121),(R u124 Z3303 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1657 u92 92),Z3760,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z499,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z4167,Z499⟩,⟨Z945,(R u121 Z2944 121),Z945,Z945⟩,⟨Z1400,Z3425,Z1400,Z1400⟩,⟨(R u37 Z1907 37),Z3861,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u74 Z573 74),Z2594,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u86 Z1109 86),(R u57 Z3116 57),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1554,Z3574,Z1554,Z1554⟩,⟨Z2117,Z3943,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R u124 Z2252 124),(R (R Z3995 u56 56) u120 120),(R (R Z191 u67 67) u100 100)⟩,⟨(R u71 Z749 71),(R u101 Z2742 101),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u86 Z1210 86),Z3211,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1598,Z3712,Z1598,Z1598⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z2365,Z4139,(R u74 (R u65 Z418 65) 74)⟩,⟨Z864,(R u57 Z2917 57),Z864,Z864⟩,⟨(R u121 Z1280 121),Z3322,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z1727 36),Z3764,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨Z529,(R u57 Z2490 57),Z529,Z529⟩,⟨(R Z964 u67 67),(R u57 Z2954 57),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1469,Z3434,Z1469,Z1469⟩,⟨(R u101 Z1939 101),Z3874,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u74 Z585 74),Z2627,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R (R u86 Z1128 86) u94 94),(R u121 Z3132 121),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1563,Z3579,Z1563,Z1563⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z3956 u56 56) u120 120),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2170,Z3964,(R u65 Z31 65)⟩,⟨Z631,(R Z2645 u123 123),Z631,Z631⟩,⟨(R u7 Z1148 7),(R u121 Z3143 121),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1583,Z3613,Z1583,Z1583⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z2310 101),(R (R Z4046 u56 56) u120 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u48 Z773 48),(R u86 Z2788 86),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u57 Z1250 57),Z3247,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1618,Z3721,Z1618,Z1618⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R u48 Z2385 48),Z4153,(R u90 (R u74 Z480 74) 90)⟩,⟨(R u90 Z904 90),(R u57 Z2925 57),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1365,Z3373,Z1365,Z1365⟩,⟨(R u36 Z1819 36),Z3791,(R u36 Z1819 36),(R u36 Z1819 36)⟩⟩,⟨⟨Z546,Z2562,Z546,Z546⟩,⟨Z1003,(R u57 Z3015 57),Z1003,Z1003⟩,⟨(R Z1498 u94 94),Z3446,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2067 57),Z3880,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z2195 u44 44),Z3978,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z678 u10 10),(R u124 Z2675 124),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u71 Z1169 71),(R Z3179 u64 64),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1588,Z3618,Z1588,Z1588⟩⟩,⟨⟨(R u7 Z344 7),(R u48 Z2330 48),Z4063,(R u7 Z344 7)⟩,⟨(R u48 Z778 48),Z2817,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z3262 u123 123),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z1632 u64 64),Z3756,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨(R u74 Z488 74),Z2427,(R (R Z4158 u56 56) u120 120),(R u74 Z488 74)⟩,⟨Z919,(R u121 Z2941 121),Z919,Z919⟩,⟨(R (R Z1391 u92 92) u123 123),Z3386,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u101 Z1901 101),Z3825,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R Z570 u10 10) u44 44),(R Z2589 u122 122),(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,⟨(R Z1075 u69 69),Z3105,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1516,Z3512,Z1516,Z1516⟩,⟨(R u121 Z2093 121),Z3886,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨Z158,(R Z2220 u123 123),Z3991,Z158⟩,⟨(R u71 Z739 71),(R u37 Z2716 37),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1187,(R (R Z3206 u94 94) u122 122),Z1187,Z1187⟩,⟨Z1594,Z3670,Z1594,Z1594⟩⟩,⟨⟨Z386,(R u48 Z2342 48),Z4077,Z386⟩,⟨(R u65 Z843 65),(R (R Z2856 u103 103) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z1276 121),(R (R Z3314 u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1658 u92 92) u94 94),Z3761,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨Z503,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z503,Z503⟩,⟨Z948,(R (R (R u121 Z2945 121) u122 122) u123 123),Z948,Z948⟩,⟨Z1402,Z3427,Z1402,Z1402⟩,⟨(R u37 Z1908 37),Z3866,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u74 Z576 74),Z2615,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u86 Z1112 86),(R u57 Z3117 57),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1557,Z3575,Z1557,Z1557⟩,⟨(R Z2138 u44 44),Z3945,(R Z2138 u44 44),(R Z2138 u44 44)⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R u124 Z2259 124),Z3997,(R (R Z270 u5 5) u22 22)⟩,⟨Z758,Z2753,Z758,Z758⟩,⟨(R u86 Z1219 86),(R Z3232 u64 64),(R u86 Z1219 86),(R u86 Z1219 86)⟩,⟨Z1603,Z3715,Z1603,Z1603⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z2375,Z4141,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u90 Z892 90),(R u57 Z2919 57),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z3328,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z1755,Z3778,Z1755,Z1755⟩⟩,⟨⟨Z535,(R u121 Z2516 121),Z535,Z535⟩,⟨(R Z966 u67 67),(R u57 Z3010 57),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1470,Z3436,Z1470,Z1470⟩,⟨(R u48 (R u36 Z2022 36) 48),Z3875,(R u48 (R u36 Z2022 36) 48),(R u48 (R u36 Z2022 36) 48)⟩⟩,⟨⟨Z599,Z2636,Z599,Z599⟩,⟨(R u7 Z1135 7),(R u121 Z3136 121),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1566,Z3589,Z1566,Z1566⟩,⟨(R (R Z2143 u10 10) u44 44),Z3958,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z2191 u44 44),Z3972,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z644,(R u36 Z2650 36),Z644,Z644⟩,⟨(R u71 Z1161 71),(R u121 Z3144 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1584,Z3614,Z1584,Z1584⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z2311 101),Z4048,(R u7 Z339 7)⟩,⟨(R u48 Z774 48),(R u86 Z2797 86),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u57 Z1251 57),(R Z3258 u123 123),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1629 u64 64),Z3722,(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R u48 Z2388 48),(R (R Z4154 u56 56) u120 120),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u90 Z905 90),(R u57 Z2926 57),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1367,Z3382,Z1367,Z1367⟩,⟨(R u36 Z1831 36),Z3820,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z552,Z2565,Z552,Z552⟩,⟨(R Z1017 u92 92),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1503,Z3452,Z1503,Z1503⟩,⟨(R u57 Z2070 57),Z3881,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z2203,Z3979,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z719 7),(R u124 Z2682 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z1172 71),(R Z3181 u64 64),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1589,Z3619,Z1589,Z1589⟩⟩,⟨⟨(R u71 Z362 71),(R u48 Z2332 48),Z4064,(R u71 Z362 71)⟩,⟨(R Z807 u112 112),Z2824,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u124 Z3291 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z1654 u92 92) u94 94),Z3758,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩⟩,⟨⟨Z493,(R (R Z2430 u103 103) u112 112),(R (R Z4163 u56 56) u120 120),Z493⟩,⟨Z922,(R u121 Z2942 121),Z922,Z922⟩,⟨(R (R Z1392 u92 92) u123 123),Z3388,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3830,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨(R Z571 u44 44),(R Z2591 u122 122),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u86 Z1103 86),(R u57 Z3106 57),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z1525 u22 22) u26 26),Z3545,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u121 Z2102 121),Z3939,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z2221 u123 123),Z3993,(R u36 Z161 36)⟩,⟨(R u71 Z740 71),(R u101 Z2729 101),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1199,(R (R Z3207 u94 94) u122 122),Z1199,Z1199⟩,⟨Z1595,Z3708,Z1595,Z1595⟩⟩,⟨⟨Z387,(R u48 Z2345 48),Z4078,Z387⟩,⟨(R u65 Z845 65),(R u57 Z2914 57),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z1277 121),Z3319,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1712,Z3762,Z1712,Z1712⟩⟩,⟨⟨(R Z515 u3 3),(R (R u48 (R Z2460 u44 44) 48) u64 64),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z952,(R u57 Z2951 57),Z952,Z952⟩,⟨Z1411,Z3432,Z1411,Z1411⟩,⟨(R u37 Z1912 37),Z3868,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨Z581,Z2618,Z581,Z581⟩,⟨(R (R u86 Z1124 86) u94 94),(R u57 Z3118 57),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1560,Z3577,Z1560,Z1560⟩,⟨(R (R Z2139 u10 10) u44 44),Z3951,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z2271 u100 100) u112 112),Z4042,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u48 Z768 48),Z2758,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u86 Z1222 86),(R Z3233 u64 64),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1606,Z3716,Z1606,Z1606⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z2377 u112 112),(R (R Z4143 u56 56) u120 120),(R u90 (R u74 Z469 74) 90)⟩,⟨(R u90 (R u86 Z895 86) 90),(R u57 Z2921 57),(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨Z1341,Z3333,Z1341,Z1341⟩,⟨(R u36 Z1773 36),Z3780,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨Z538,(R u121 Z2523 121),Z538,Z538⟩,⟨(R Z969 u67 67),(R u57 Z3011 57),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1473,Z3437,Z1473,Z1473⟩,⟨(R u48 Z2026 48),Z3876,(R u48 Z2026 48),(R u48 Z2026 48)⟩⟩,⟨⟨Z609,(R Z2641 u123 123),Z609,Z609⟩,⟨(R u7 Z1137 7),(R u121 Z3137 121),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1568,Z3591,Z1568,Z1568⟩,⟨Z2145,Z3959,Z2145,Z2145⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1688487 ok1688487)
