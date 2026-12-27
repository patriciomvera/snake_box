import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560715481146) (lf 155653) (lf 155653)) (lf 2617548835) (lf 12953575585) (lf 68726792429645)) (node (lf 94567664820356) (lf 26391030841380) (lf 7315497029) (lf 3187075)) (node (lf 99516339626131) (lf 26941055115281) (lf 48933972287513) (lf 3178833)) (node (lf 18143888187405) (lf 279255615845777434) (lf 6778806307) (lf 10201194520))) (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (lf 55528894275619) (lf 97926681079912863791333380) (lf 7449976881)) (node (lf 1187857) (lf 102815948431523) (lf 5839167571) (lf 3211535)) (node (lf 7822230218758660702340) (lf 797232803100295312) (lf 1810643) (lf 3244399)) (node (lf 4228128799) (lf 106115557187765) (lf 130307766132933) (lf 117658213859356))) (node (node (node (lf 319495) (lf 14362001487) (lf 319495) (lf 319495)) (lf 125905424130211) (lf 126457260597382) (lf 67076786634802)) (node (lf 1543675923) (lf 130303739125901) (lf 396363501956268052) (lf 3211553)) (node (lf 711652314142883974) (lf 12550824083) (lf 15101304989) (lf 12080701492)) (node (lf 8191210140627843104918) (lf 103915996946589) (lf 1071984270166999238) (lf 125355600674856))) (node (node (node (lf 92919001325701) (lf 15436873830) (lf 92919001325701) (lf 92919001325701)) (lf 2751782947) (lf 128107668906181) (lf 16980476124)) (node (lf 46732801122323) (lf 11879702695) (lf 396364601467912214) (lf 3244351)) (node (lf 1269787) (lf 3422871575) (lf 140202833862815) (lf 1835143)) (node (lf 123708011454623) (lf 106115691405471) (lf 8255299691) (lf 102266661453876)))) (node (node (node (node (lf 548899) (lf 138550948364346) (lf 548899) (lf 548899)) (lf 11208532131) (lf 581699) (lf 139104127590573)) (node (lf 647185) (lf 11342766245) (lf 663631) (lf 3252619)) (node (lf 99516339658901) (lf 3288702993) (lf 119311441764553) (lf 3178845)) (node (lf 88521223397517) (lf 549471593488007194) (lf 15504023779) (lf 125354526933016))) (node (node (node (lf 4630814725) (lf 1835075) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 125907571875973) (lf 70376127037520)) (node (lf 5435957257) (lf 102266259726498) (lf 1745107) (lf 3178773)) (node (lf 17044108140563) (lf 434227) (lf 1728667) (lf 3252619)) (node (lf 6375596055) (lf 103916399665325) (lf 8707908163813707907236) (lf 138548935098396))) (node (node (node (lf 1368199) (lf 16912449615) (lf 1368199) (lf 1368199)) (lf 99517413531813) (lf 44535120453641) (lf 15168323762)) (node (lf 10403094675) (lf 8707709974640019669132) (lf 121510330785989) (lf 3227941)) (node (lf 13745439023113) (lf 29140413874196) (lf 139103322218709) (lf 12886007872)) (node (lf 35736342749209) (lf 7084401006900703232156) (lf 1071983720075411622) (lf 102266124582956))) (node (node (node (lf 110512261177481) (lf 17047519332) (lf 110512261177481) (lf 110512261177481)) (lf 6912598055) (lf 8560262138234951729288) (lf 139104060407996)) (node (lf 29138736029701) (lf 16040452267) (lf 999917878962176150) (lf 3178821)) (node (lf 102815008792731) (lf 3355754518) (lf 123710025212113) (lf 16912449543)) (node (lf 106113677893777) (lf 140200551866543) (lf 7315742821) (lf 12080242740)))) (node (node (node (node (lf 1335429) (lf 12885549120) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 46734412161093) (lf 1957999)) (node (lf 9961593105864873607174) (lf 15637815465) (lf 1712209) (lf 3326211)) (node (lf 117110136316053) (lf 4362477585) (lf 119311441666201) (lf 3211615)) (node (lf 6936696433977169445004) (lf 105015911276699) (lf 59930162520133) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 13422420040) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 125358554259588) (lf 70376126808112)) (node (lf 10805715085) (lf 486415151055323172) (lf 1728659) (lf 3227927)) (node (lf 5838675991) (lf 483379) (lf 51132995575837) (lf 10201653272)) (node (lf 12819112095) (lf 139100906021037) (lf 1892455) (lf 102265856147496))) (node (node (node (lf 40133852209157) (lf 125358553464916) (lf 40133852209157) (lf 40133852209157)) (lf 125906229469349) (lf 396360752573235208) (lf 2072701)) (node (lf 14161240211) (lf 3288719399) (lf 972894631594852500) (lf 3211559)) (node (lf 396334361072549896) (lf 12148170901) (lf 1135030266232471708) (lf 13422878792)) (node (lf 35736342700049) (lf 35738356244527) (lf 128108474212521) (lf 11543371820))) (node (node (lf 7379454313395251101828) (lf 127005338427555) (lf 876621) (lf 17114579134)) (node (lf 46731190509573) (lf 1450033) (lf 1777753) (lf 3227975)) (node (lf 102815008776339) (lf 12148088985) (lf 8302034753247350751392) (lf 85772107743256)) (node (lf 123705863905425) (lf 1581121) (lf 59930565189677) (lf 125356405981236)))) (node (node (node (node (lf 89070240841860) (lf 125357211287616) (lf 89070240841860) (lf 89070240841860)) (lf 29139809902627) (lf 55530236715013) (lf 13503516619794991923246)) (node (lf 1302663) (lf 10994736874783114616866) (lf 123709085524113) (lf 3293449)) (node (lf 117110136283269) (lf 106114751766697) (lf 123709622395033) (lf 3342687)) (node (lf 8117414155484147122316) (lf 855787295844221082) (lf 59380406698020) (lf 10469531676))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 98531217785703672605851654) (lf 1007667)) (node (lf 11879587985) (lf 97318390292621) (lf 46734814781461) (lf 3244315)) (node (lf 84023517438318590189256710) (lf 12550840499) (lf 1567320846287601692) (lf 11275395112)) (node (lf 14966579355) (lf 139101174472885) (lf 60480052543526) (lf 11274936360))) (node (node (node (lf 40134926016521) (lf 125358687682646) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565637) (lf 110514274869385) (lf 70377133785180)) (node (lf 29138736029715) (lf 4228243499) (lf 48934106488855) (lf 3260715)) (node (lf 10268876937) (lf 12148056213) (lf 15101321431) (lf 14228185172)) (node (lf 106113677910173) (lf 4228341807) (lf 7449976939) (lf 125355869110316))) (node (node (lf 9887797112474236461060) (lf 26940786663461) (lf 5436448837) (lf 8658067521)) (node (lf 83418980732527781374738436) (lf 35737416622121) (lf 5973401673) (lf 3244363)) (node (lf 1286173) (lf 12080971928) (lf 1013430876934635680) (lf 102264782405656)) (node (lf 8264866511433774596240) (lf 576496490592469024) (lf 7315693613) (lf 105565599039546))))) (node (node (node (node (node (lf 548869) (lf 117660227125306) (lf 548869) (lf 548869)) (lf 2885984291) (lf 12953460897) (lf 68726792429613)) (node (lf 94568470126724) (lf 22542538801160) (lf 5167947789) (lf 3195139)) (node (lf 117108525670547) (lf 3288703017) (lf 5973385241) (lf 3211601)) (node (lf 51129505521685) (lf 549473243359494186) (lf 7181492323) (lf 116558433779736))) (node (node (node (lf 2483134469) (lf 647235) (lf 2483134469) (lf 2483134469)) (lf 29140078370853) (lf 97926681115943859833552900) (lf 7449747505)) (node (lf 2214731789) (lf 102816082649251) (lf 5704933395) (lf 3244303)) (node (lf 7822230220957683957892) (lf 864788446912544912) (lf 1810587) (lf 3285391)) (node (lf 6375612447) (lf 106115557187757) (lf 130307497435301) (lf 15033663516))) (node (node (node (lf 581639) (lf 1835087) (lf 581639) (lf 581639)) (lf 99517413499043) (lf 126458200121478) (lf 1859795)) (node (lf 1812127763) (lf 6936768500368374268044) (lf 414377900465750036) (lf 3277089)) (node (lf 963857191810515078) (lf 1482805) (lf 16980353237) (lf 12482723847)) (node (lf 1318945) (lf 139100905971885) (lf 1071984270166999206) (lf 138549740404776))) (node (node (node (lf 110511187370117) (lf 16913268860) (lf 110511187370117) (lf 110511187370117)) (lf 3154452519) (lf 128107668971721) (lf 16980476092)) (node (lf 15944596496389) (lf 12819243183) (lf 423386749323493398) (lf 3277119)) (node (lf 32437539397651) (lf 4228177943) (lf 17114587351) (lf 15301640199)) (node (lf 88521223381137) (lf 140200686117051) (lf 7181459499) (lf 105565196386356)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047175226) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 680003) (lf 16913375460)) (node (lf 385055) (lf 92919941079177) (lf 647239) (lf 3260675)) (node (lf 117108525703317) (lf 35737416572945) (lf 119311441764505) (lf 3244381)) (node (lf 121506840682651) (lf 4501284809600976371738) (lf 15369789603) (lf 138548666662936))) (node (node (node (lf 2508919334607006007301) (lf 15301640259) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 55528894308389) (lf 125908377182341) (lf 70376127037488)) (node (lf 3288604689) (lf 1417261) (lf 14295916691) (lf 3227925)) (node (lf 1677910035) (lf 3959857203) (lf 122060556353690) (lf 3187075)) (node (lf 6375858207) (lf 103916399665309) (lf 1044961022799544484) (lf 17046929436))) (node (node (node (lf 1630343) (lf 2080847) (lf 1630343) (lf 1630343)) (lf 95119098552453) (lf 44535120437257) (lf 8389615723)) (node (lf 12013707411) (lf 8707709976289488437388) (lf 119311307415701) (lf 3309861)) (node (lf 18143619751945) (lf 29140413874196) (lf 123709890928797) (lf 548871)) (node (lf 18143888220177) (lf 9298010295745849426076) (lf 128108608659657) (lf 105564659515436))) (node (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 139104060407996)) (node (lf 46730922074117) (lf 12819226791) (lf 972895731106496662) (lf 3227973)) (node (lf 102814874558611) (lf 4161060886) (lf 123710025212065) (lf 16912539772)) (node (lf 123705863938193) (lf 140200551866527) (lf 8389501035) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (lf 8338730055520019054755) (lf 55530505183301) (lf 7449960551)) (node (lf 1187975) (lf 8560081976655523119240) (lf 5436448841) (lf 3350935)) (node (lf 99516339626117) (lf 97318524526761) (lf 123709622493385) (lf 3244383)) (node (lf 8117288054694580748428) (lf 105015911211163) (lf 59930162520101) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 1630279) (lf 70375992590384)) (node (lf 14026940557) (lf 486415151055323148) (lf 1744981) (lf 3277079)) (node (lf 2080563219) (lf 417827) (lf 68725718556701) (lf 10469212167)) (node (lf 14966595743) (lf 139100906021021) (lf 61029808365639) (lf 105564391079976))) (node (node (node (lf 40134925950981) (lf 138552693194836) (lf 40134925950981) (lf 40134925950981)) (lf 125905424130181) (lf 396360752573218824) (lf 68727732019293)) (node (lf 7748434236364146507923) (lf 4228259887) (lf 990909030104334484) (lf 3227943)) (node (lf 396334361072533512) (lf 103915996995733) (lf 1826911) (lf 647175)) (node (lf 10625473221738958618640) (lf 35738356244511) (lf 128108541542568) (lf 116559775957036))) (node (node (lf 1155085) (lf 783718705347707014) (lf 876623) (lf 140203706269886)) (node (lf 46732801187861) (lf 26941189365801) (lf 48934106603593) (lf 3342663)) (node (lf 12550660251) (lf 12953395353) (lf 1013431976714764448) (lf 92369177608216)) (node (lf 123708011454617) (lf 35738356162593) (lf 68726792478765) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 126456722931776) (lf 1089541) (lf 1089541)) (lf 55528088969251) (lf 55531042086981) (lf 140203773452463)) (node (lf 1433735) (lf 10994736881380318601250) (lf 15034097864) (lf 3326217)) (node (lf 6641530511650192507012) (lf 97318390276241) (lf 977398781112287384) (lf 3309923)) (node (lf 8117414157133615890572) (lf 855787295844155546) (lf 55531914428452) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (lf 88255274414894044026257412) (lf 98531217821735768159698950) (lf 811091)) (node (lf 14027071633) (lf 130304007577771) (lf 51132995510293) (lf 3277083)) (node (lf 87421443301523) (lf 12148170915) (lf 12839492372788570325020) (lf 11543085063)) (node (lf 12819095703) (lf 106115557073053) (lf 56631426072614) (lf 116559507521576))) (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (lf 125906229436549) (lf 128107668906183) (lf 68727664902236)) (node (lf 46730922074131) (lf 4228243495) (lf 47834326425623) (lf 3309867)) (node (lf 14563877013) (lf 846776247694688404) (lf 17114603743) (lf 14362001415)) (node (lf 123705863954589) (lf 4228341791) (lf 7315742819) (lf 126455380754476))) (node (node (lf 86321394720901) (lf 22542605918217) (lf 6241787981) (lf 8658067521)) (node (lf 86321931657363) (lf 3288719401) (lf 48934106505241) (lf 3260747)) (node (lf 18143888236565) (lf 12886278296) (lf 1859683) (lf 105563317338136)) (node (lf 8265006124671624773776) (lf 70373106647072) (lf 8389501005) (lf 12482797626))))) (node (node (node (node (node (lf 286727) (lf 15033909306) (lf 286727) (lf 286727)) (lf 6644080675) (lf 869299194305052832) (lf 59930162339885)) (node (lf 253969) (lf 26391030841352) (lf 7315628109) (lf 3219847)) (node (lf 117110136283283) (lf 35737416605713) (lf 5973286937) (lf 3244369)) (node (lf 51129505521677) (lf 549473243359494170) (lf 6913024035) (lf 117657945423896))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 24741763391493) (lf 125908377215173) (lf 7315529777)) (node (lf 2214731785) (lf 95669055742114) (lf 5839151123) (lf 3260687)) (node (lf 7822230220957885309060) (lf 864788446912512144) (lf 1827027) (lf 3309935)) (node (lf 2080595991) (lf 106115557187741) (lf 1062977070778040516) (lf 125354795368476))) (node (node (node (lf 1122439) (lf 15301640271) (lf 1122439) (lf 1122439)) (lf 125905692565667) (lf 1646665) (lf 1859763)) (node (lf 3025491222364862709779) (lf 8707709976289488486564) (lf 414379549934518292) (lf 3178789)) (node (lf 1253401) (lf 3557179428) (lf 14832803997) (lf 12483354682)) (node (lf 18144022470681) (lf 139100905971869) (lf 1044962122311188646) (lf 17047027752))) (node (node (node (lf 92919001391241) (lf 2080992) (lf 92919001391241) (lf 92919001391241)) (lf 6912548903) (lf 8560262142083443769540) (lf 16980345020)) (node (lf 29139004497941) (lf 16040468655) (lf 423386199232135190) (lf 3326271)) (node (lf 1270031589472165906) (lf 4161159206) (lf 17114587295) (lf 15301927012)) (node (lf 106113677893785) (lf 140200686117039) (lf 4501501009324950700074) (lf 12080144436)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 811075) (lf 15906668716)) (node (lf 647199) (lf 11342766217) (lf 778319) (lf 3285391)) (node (lf 99516071190661) (lf 4362477609) (lf 123709622509769) (lf 3277149)) (node (lf 88521223348365) (lf 105016045559987) (lf 15504007331) (lf 17046896664))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 116561655931012) (lf 60480387940400)) (node (lf 5436088337) (lf 59926672416811) (lf 1761491) (lf 3277077)) (node (lf 47830433718291) (lf 3557187619) (lf 1810525) (lf 3219847)) (node (lf 10805829787) (lf 139100906021045) (lf 1062975421309026468) (lf 94569274638376))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 396360752573235268) (lf 8389615675)) (node (lf 10403111059) (lf 1433647) (lf 990910679573217476) (lf 3326245)) (node (lf 396334361072549908) (lf 3557064724) (lf 139103322218653) (lf 1105987)) (node (lf 35736342732825) (lf 1564735) (lf 128108608659625) (lf 11543273516))) (node (node (node (lf 6198790635083801870468) (lf 17047535718) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774371) (lf 8560262142083443753096) (lf 17114710238)) (node (lf 46732801155093) (lf 16040452263) (lf 999917878962077846) (lf 3342661)) (node (lf 10537361555) (lf 12953493673) (lf 123710025179297) (lf 2080775)) (node (lf 123708011454621) (lf 864796144299262110) (lf 7315742765) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 55531042054213) (lf 7449960495)) (node (lf 1302673) (lf 1400875) (lf 5436416017) (lf 3211529)) (node (lf 117108525670533) (lf 106114751783085) (lf 123709622493337) (lf 3277151)) (node (lf 8117414157133615939732) (lf 102816351084699) (lf 59930162274341) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 56630687899719) (lf 1007715)) (node (lf 10805715081) (lf 486415151055273996) (lf 51132995625029) (lf 3326231)) (node (lf 5838659603) (lf 417811) (lf 68725718491165) (lf 10470088732)) (node (lf 10671579287) (lf 106115557138605) (lf 61029808136231) (lf 11274838056))) (node (node (node (lf 22541666230281) (lf 17047388244) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 114912455614661) (lf 576529479968325724)) (node (lf 1220629) (lf 7449485359) (lf 990910679573102740) (lf 3309863)) (node (lf 10268893333) (lf 12685058213) (lf 192420910841886) (lf 1105999)) (node (lf 10625612834976808796176) (lf 4362592303) (lf 128108541313192) (lf 117659287601196))) (node (node (lf 24740957888517) (lf 1035923583082487942) (lf 876611) (lf 140203706269886)) (node (lf 46732801122309) (lf 35737416622125) (lf 5973401685) (lf 3162443)) (node (lf 12550627475) (lf 12886376616) (lf 1013431976714698912) (lf 94568200896536)) (node (lf 123708011454609) (lf 70373106761776) (lf 8389501029) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 138551351017536) (lf 1409359877) (lf 1409359877)) (lf 29140078338083) (lf 55531042021381) (lf 16040902830)) (node (lf 1433759) (lf 96218878664867) (lf 14027391120) (lf 3178765)) (node (lf 7822122132367603810436) (lf 106114751766673) (lf 1008925627905540248) (lf 3342691)) (node (lf 2214846491) (lf 846779546229620890) (lf 59380406452260) (lf 10469629980))) (node (node (node (lf 73735) (lf 17047289928) (lf 73735) (lf 73735)) (lf 95119098552483) (lf 127008023060679) (lf 811059)) (node (lf 7674638256168252833928) (lf 95119232770189) (lf 414379549934633028) (lf 3326235)) (node (lf 118207768879251) (lf 12148170899) (lf 15101305045) (lf 11543830572)) (node (lf 14966579351) (lf 139101174472877) (lf 60480052314150) (lf 117659019165736))) (node (node (node (lf 79790579942186610048679940) (lf 17047404630) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8412490009117514285188) (lf 119311039013061) (lf 70377133670492)) (node (lf 29139004465171) (lf 7449468967) (lf 423386749323591750) (lf 3326251)) (node (lf 14563942553) (lf 4228276263) (lf 15101321375) (lf 14362402902)) (node (lf 106113677910169) (lf 11732417495893935505438) (lf 7315742763) (lf 138550008840236))) (node (node (lf 95118293082253) (lf 26940786663433) (lf 7315529805) (lf 1056833)) (node (lf 99516071190675) (lf 4362477615) (lf 5973401625) (lf 3293515)) (node (lf 51129505521691) (lf 105565197238424) (lf 6913040483) (lf 10201096216)) (node (lf 8265006124671624741008) (lf 12953575613) (lf 8389500973) (lf 109963645616186))))) (node (node (node (node (node (lf 286739) (lf 125356808634426) (lf 286739) (lf 286739)) (lf 2886000675) (lf 565315) (lf 68726792233005)) (node (lf 385041) (lf 26391030824968) (lf 6241755149) (lf 3227907)) (node (lf 86321931657349) (lf 4362477613) (lf 123709622509781) (lf 3342673)) (node (lf 51129237020685) (lf 549473243359428634) (lf 106993846205060452603936802) (lf 15033630744))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (lf 55528357437477) (lf 117111478853765) (lf 8657707057)) (node (lf 3288473609) (lf 102266259734699) (lf 14430150867) (lf 3326223)) (node (lf 1237015) (lf 1466419) (lf 1826971) (lf 3342703)) (node (lf 4228112407) (lf 139101174472891) (lf 1062977070778040484) (lf 126454307012636))) (node (node (node (lf 1237127) (lf 15435874383) (lf 1237127) (lf 1237127)) (lf 125906229436579) (lf 40136939708425) (lf 1728691)) (node (lf 10134659219) (lf 8707709976289488486540) (lf 119311307530437) (lf 3195173)) (node (lf 18143619768341) (lf 3557179412) (lf 16980353181) (lf 12885426183)) (node (lf 35736342749213) (lf 139100905906333) (lf 1071984270166769830) (lf 98967589650476))) (node (node (node (lf 110511187435657) (lf 138553766936676) (lf 110511187435657) (lf 110511187435657)) (lf 6912532515) (lf 7969930299079227113608) (lf 139104060407996)) (node (lf 46731190542357) (lf 12819226795) (lf 999917878962176198) (lf 3350935)) (node (lf 87421711769747) (lf 4161159190) (lf 140202699579551) (lf 15436144742)) (node (lf 123705863938201) (lf 140200686117023) (lf 1941613) (lf 109963242962996)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 12013887651) (lf 1613893) (lf 16913375404)) (node (lf 647215) (lf 15637749925) (lf 909391) (lf 3293443)) (node (lf 117108257235077) (lf 3288670225) (lf 123709622509721) (lf 3342685)) (node (lf 121506572181645) (lf 103916399648923) (lf 1876069) (lf 92369446043676))) (node (node (node (lf 11074117765) (lf 2080835) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 125357748953220) (lf 576521232691363888)) (node (lf 5436219409) (lf 216197523944275980) (lf 14430134419) (lf 3211543)) (node (lf 2080579607) (lf 3557187603) (lf 68725718556749) (lf 10200743943)) (node (lf 10805829783) (lf 103916399599773) (lf 1062977070777794724) (lf 98967321215016))) (node (node (node (lf 22541666164741) (lf 15034122324) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063557) (lf 396356904081195016) (lf 8255266875)) (node (lf 12013756563) (lf 3288719403) (lf 990910679573217428) (lf 3162407)) (node (lf 396330512580509704) (lf 12685058227) (lf 139103053717661) (lf 13422362631)) (node (lf 35736342732817) (lf 4362592315) (lf 128108608430249) (lf 109962706092076))) (node (node (node (lf 7379382255801213173892) (lf 17047715964) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005338443943) (lf 647245) (lf 17114710206)) (node (lf 29139004465157) (lf 16040583343) (lf 999917328870719638) (lf 3211591)) (node (lf 12550643867) (lf 12953493657) (lf 1013431976714764496) (lf 2080903)) (node (lf 106113677861009) (lf 1144019871287591070) (lf 68726792478821) (lf 15033860148)))) (node (node (node (node (lf 1335443) (lf 15033958464) (lf 1335443) (lf 1335443)) (lf 24741763391523) (lf 46734143692805) (lf 7449927727)) (node (lf 1433745) (lf 58827831877675) (lf 12396576851988690042896) (lf 3227913)) (node (lf 117110136348821) (lf 106114751783081) (lf 119311307448473) (lf 3318163)) (node (lf 8117414157133615939724) (lf 855787295844221098) (lf 59380406698052) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 15034024008) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 98530627489893313900199942) (lf 1007699)) (node (lf 14026940553) (lf 97318390292645) (lf 51132995624981) (lf 3195163)) (node (lf 5838725143) (lf 3959840803) (lf 1567303803253391388) (lf 11274616839)) (node (lf 12819095707) (lf 106115557138589) (lf 60480052543558) (lf 109962437656616))) (node (node (node (lf 40133852274697) (lf 15034138710) (lf 40133852274697) (lf 40133852274697)) (lf 125906229502117) (lf 119310502125765) (lf 70377133785196)) (node (lf 15944596496403) (lf 3154468903) (lf 1761367) (lf 3195179)) (node (lf 10805780629) (lf 12685058197) (lf 1576312102153994270) (lf 14227767303)) (node (lf 88521357631641) (lf 4362592287) (lf 128108407095464) (lf 15033794604))) (node (node (lf 42334217805837) (lf 1384489) (lf 1486246156383649858) (lf 1056893)) (node (lf 83417800140907063963435012) (lf 3288719405) (lf 48934106603545) (lf 3195211)) (node (lf 837756402579759250) (lf 12886376600) (lf 1013431976446263456) (lf 98966247473176)) (node (lf 7084274890716363292816) (lf 70373106761760) (lf 7315693645) (lf 17047126068)))) (node (node (node (node (lf 2483101701) (lf 17047224384) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 97926090784102505085681668) (lf 17047609518)) (node (lf 95668115996806) (lf 102816082665643) (lf 1728595) (lf 3162383)) (node (lf 7822230220957885309074) (lf 106114751733905) (lf 1827037) (lf 3211631)) (node (lf 2214846487) (lf 855786745484361882) (lf 130307497681093) (lf 116558702215196))) (node (node (node (lf 188423) (lf 14227767375) (lf 188423) (lf 188423)) (lf 99517145063587) (lf 117661167575174) (lf 679987)) (node (lf 1204243) (lf 130303739125925) (lf 414379549934632980) (lf 3178785)) (node (lf 118208171548823) (lf 12550824099) (lf 16980386013) (lf 12080021511)) (node (lf 14966841503) (lf 139101174472861) (lf 128108608643271) (lf 15033761832))) (node (node (node (lf 79791760533807327459983364) (lf 15302656100) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1368103) (lf 114912455598217) (lf 139104127525053)) (node (lf 46731190509587) (lf 7449600047) (lf 423386749323591702) (lf 3211583)) (node (lf 7969714099905612644488) (lf 4228276247) (lf 140202833862871) (lf 1835015)) (node (lf 123705863954585) (lf 106115691405487) (lf 7449960547) (lf 17047060524))) (node (node (lf 95118293049477) (lf 26940786647049) (lf 6241755205) (lf 3162371)) (node (lf 117108257235091) (lf 35737416605737) (lf 5973385289) (lf 3342667)) (node (lf 51129237069837) (lf 1531963) (lf 7181475939) (lf 109961363914776)) (node (lf 1335331) (lf 12953575601) (lf 7315497005) (lf 12482895930))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1332438c30707e9 0x109441b4873884a 0x215c42784f9099a 0x13e441b487589e2) (w 0x18fc1b3487790ae 0x185c2dc487989be 0x7b4202487b84d2 0x76c04f487d8776)) (q (w 0xe4c163487f83d6 0x4dc1b34881875e 0x221632686569107 0x1be2443c5490cc1) (w 0x2c23b86870e52 0x25404b83ec9113 0x223619483469117 0x1a1a447c4ad09dd))) (q (q (w 0x224600586898d12 0x244341872d0d41 0x12c432448938016 0xb1c10582a8912b) (w 0xcac1a348978596 0x226e11583449133 0xe0c32b82ad07e9 0x7840fa809e913b)) (q (w 0x22861188344913f 0x27a451c2230689 0x1a9a0eec1dd03de 0x1bcc0f7c0910d26) (w 0x229603e82ca8d4f 0xda2453c52d0ca9 0xd6a454c5b90c7a 0x45c1ad48ab8756)))) (q (q (q (w 0x22be2998658915b 0x133a458c42d0b55 0x195a459c0ff0956 0x129c27348b58bce) (w 0x22e627e8834916f 0x192245dc2650b71 0x153c33448bd8952 0x41408c8018917f)) (q (w 0x91c12d80189183 0x23160e683fa9187 0x231e0da80cd0281 0x23262c485cd0b85) (w 0x13aa465c1050031 0x152426748cd894e 0x23462a78664919f 0x133a469c5430cc9))) (q (q (w 0x131c2d548d58a96 0x183c2d644c78c86 0x236639686f691af 0x236e04884770d42) (w 0x1eca46ec58b0c91 0x199246fc36f06e2 0x1c8c36c48e18772 0x1d1400c46d98d76)) (q (w 0x239607f801891c7 0x1f62473c759013d 0x182433448e98492 0x1b5a476c3c311d7) (w 0x182433146d78e5a 0x18241de866a91df 0x1ade39686b68cd7 0x1302478c5330cb9))))) (q (q (q (q (w 0x1342479c4f50942 0x2396321858b11ca 0x198a47ac1f302bd 0x23e630488f7877a) (w 0x19c247dc4a9099d 0xf8c1cc48fd87c6 0xc5e18b809e91ff 0x166a1f0c3e1013d)) (q (w 0xca41a449018afa 0x241621285aa9207 0xe7a483c64d0cb1 0xf3c4024909879a) (w 0x243621e84ea9217 0x234a487c67d07f5 0x6cc33849118762 0x24561a083989227))) (q (q (w 0x245e2f3852d0cc1 0x95c48cc6090b4d 0x2476121835a9237 0x16242d2491f8786) (w 0x248e1de86649243 0x62492c2e7013d 0x15ca493c341067e 0xf341cc49298ab6)) (q (w 0x24b615082c49257 0x24be1f283e7013d 0xe6a498c8d30f51 0x205a499c09f053e) (w 0xefc332493583ce 0x199249cc54f126f 0x24f62a6893b878a 0x199249fc7870f16)))) (q (q (q (w 0x6c449249418766 0x6b4492c399073a 0xf861ef83e09287 0x11dc349c6930dfd) (w 0x251e0f3815e928b 0x25262a784a7099d 0xa841ce494b8216 0x253e2af8572929b)) (q (w 0x27a4a8c5470cd1 0x157c338495382d2 0xfa41f5809e92ab 0x7060b481c092af) (w 0x6cc0d8867110c9 0x79449a41b383be 0x25662b08670926b 0x256e19883cf0709))) (q (q (w 0x14aa4aec6f708ed 0x162c2d341bf837e 0x258614f809e92bf 0x16924b1c5e70cd1) (w 0x14b42694965884a 0x254e14f895292cf 0x19622b3c567013d 0xa841cb49698c72)) (q (w 0x25b628c894692d7 0x25be0f181d7013d 0x25c622780a90899 0x5da4b9c4a109bd) (w 0x15f42cc4975836e 0x25e6195834492ef 0x1bd634086f508ed 0x1ea24bdc67d0f2d)))))) (q (q (q (q (q (w 0x43c268497d8cee 0x260625484cc92ff 0x139a4c1c1c307ed 0x261e2ac8985895a) (w 0x2626129842b0b55 0x162421285cb0b55 0x263625484d29317 0x1cac354498f8a86)) (q (w 0x1aa600580f90cfe 0x1b8a4c8c5f50cad 0x125a371c6a50e46 0x1afc38081d300b6) (w 0xb6c048869f0d02 0x1a060568281050e 0xa0a4c9c0ed0699 0x994140499584ca))) (q (q (w 0x166431a8656932f 0xfc02083689333 0x2676098885c9337 0x17f44cfc67b1109) (w 0x268e13283649343 0x162421e85cb0b89 0x269e19588a2934b 0x113430884330b91)) (q (w 0x18d42cc49a98c62 0x16aa4d6c65b1357 0x14fc33049af8852 0x16c282814e9363) (w 0x26d613285ba9367 0x26de13183d906c9 0x1a0c34286a10122 0xcc4095812f0016)))) (q (q (q (w 0x11dc34686fa8d0b 0xa1a37dc70d0d1b 0xa541c4470d844a 0x13024dcc2c902c2) (w 0x17342d349bb81da 0x26fe02d8152937b 0xc1c1fd49c18a02 0x166c31d84c09387)) (q (w 0x271e20a859c938b 0xfda4e4c57d0b2d 0x1be423b49cb839a 0xcc41e789a2939b) (w 0x274612b835a939f 0x1a124e9c4a1097d 0x27560a9814d00aa 0x244380872b0d3d))) (q (q (w 0x1a86350809093af 0x165a487c307121d 0xc5404f49d98bea 0x10d42dd49db863a) (w 0x277e098836693bb 0xd244f0c63f097d 0x103c2f385ac93c7 0x279e262865513cb)) (q (w 0xa124e4c4151391 0x8ac48149e984ca 0x4bc095889293d7 0x27be194834493db) (w 0x22224f8c637097d 0x22224f9c5830b0a 0x16ec2db82670c26 0x11a24fac41713e6))))) (q (q (q (q (w 0x3ec00c49f780d6 0x3b40a949f9820e 0x1344323835a93f7 0x27fe2a1852a93fb) (w 0xda2500c54f099d 0x8ac1434a038652 0xce41d4835a940b 0x282637f8476940f)) (q (w 0x134c26a84a70a39 0xd1a506c54f1417 0x19924f0c0f313c2 0x16343244a0f8a42) (w 0x1a5e39486969423 0x53a509c12b029d 0xb441b24a158262 0x19c41e68364942f))) (q (q (w 0x1bae39486ea9433 0x286e395867f0015 0x287603e81e30335 0x65250fc969068d) (w 0xa841094a2182d6 0x289615082c29447 0x19c2513c745013d 0x88c4f74a298a3e)) (q (w 0x170a516c7bf1457 0x1382517c26f0c36 0x18dc25e4a318942 0x19405e4a338cb2) (w 0x28d62fe865c80cb 0x1d7404f4a378cee 0x13d42bb855f0ac2 0x24bc3384a3989e2)))) (q (q (q (w 0x28f62968a369477 0xc5a51dc4991475 0x15043c74317863e 0x8c411187c0947f) (w 0x290e1e689a29483 0x15da2b4c5690ce1 0x154251dc55f1476 0x16a2522c1e503e6)) (q (w 0x13a22d4c24d0b12 0x12e42cd4a47827a 0x15043cb4a498c76 0x205c44680f31497) (w 0x128427a84bc949b 0x27c18a8404949f 0xca444d4a51925e 0x28ee2868a3a9137))) (q (q (w 0x11439a896d0e61 0x15043ca4a53808e 0xe8c1f1840494ab 0x29661e6840494af) (w 0xe6252dc07d0321 0x1fc4934a5d8a46 0x148c52e819114bf 0x298627a885694bb)) (q (w 0x1542531c3291345 0x8ac3ec4a6594ba 0x29a6281878694cf 0xb2c535c5e70ca9) (w 0x278c25f82150c6e 0x29b629680d5031e 0x29940c581d91265 0x20140c5c5510776))))))) (q (q (q (q (q (q (w 0x29a4296890714da 0x194425985510776 0x29962f382ca9267 0x268c10689a510c1) (w 0x85411582c310be 0x29843df83291206 0x1944259855114da 0x41c00c837301aa)) (q (w 0x1f4291819101f6 0xeec5228093063a 0x83632884b30aa2 0xf84537c9071009) (w 0xf3410687610a5a 0x291418e8404841b 0x194425985510776 0xd8c2704a71841a))) (q (q (w 0x1a9639186a494e7 0x1b8e1ee86e30121 0x101253ac2fb061e 0x15441dd8a77948a) (w 0x19dc32884b3041a 0x27e40c84a79949a 0x5a41cd82a10572 0x1d8404f8a6f13f3)) (q (w 0x194425985510a5a 0x27e64fc809e94f7 0x29c453c831514f5 0x154433b83bb041a) (w 0x19442598a4d148a 0x9944d287da841b 0x8343eb47db84be 0x148c0c8420d947a)))) (q (q (q (w 0x7a418e807d14da 0x12cc2a883bb14e3 0x1d841f04a798ca2 0x29a42968a7914de) (w 0xeec5348a7094df 0x29c632884b30aa2 0x29bc53887611265 0x29be18c83789267)) (q (w 0x8343eb83431266 0x83651e8a4d0cee 0x291424c851f0aed 0x1cb436349338a32) (w 0x14b4483880a8d8f 0x29ee079888c94e3 0x29f649783e114e1 0x34022812302bd))) (q (q (w 0x150453e8013008e 0x12cc52283431266 0x21f4091c5190ca2 0x1eac079834690fb) (w 0x19442598a769267 0x2784483879494ef 0x1d1451d880294fb 0x29f427a8a71120e)) (q (w 0x48c43e8a770746 0x19442598a450a5a 0x21f630886308247 0x25644994a718922) (w 0x1cd41ff809f0652 0x48c18e831513c2 0x24ca53bc5410a5a 0x15a451c49338652))))) (q (q (q (q (w 0x291418a8a771266 0x15041ff86510966 0x1f7a091c123063a 0x278427a87d51476) (w 0x48c39e85410f22 0x14b42598651148a 0x1e942e885ae8247 0x103c32a85e70bea)) (q (w 0x12fc26282150c6e 0x27843b880ed13c6 0x28e61f189548ad3 0x1dc451dc0f3143d) (w 0x17ec4a24a778a06 0x2c32a86910bd6 0x8a410c86370946 0x1e3c07689e3097e))) (q (q (w 0x1dc439987990f3a 0x150453b89e10ad2 0x19dc10681230a5a 0x1afa091ca3d149a) (w 0xf82106c69f0e56 0x13fc41b456994f2 0x62c0f48a5c928b 0x15441dd8a6d0ad2)) (q (w 0x205c3b086510966 0x27e20c5c123128a 0xc542a883bb0ad2 0x19442598a45063a) (w 0x15a606a815e8aa3 0xde44a287610aa1 0x205c1a1818b0632 0x834048418b8246)))) (q (q (q (w 0x241c0c58804841b 0x28f43eb86770a5a 0x13fc4f08a4a8317 0x62c091852d101e) (w 0xe8c4ac8a508aa3 0x128c444495987c6 0x278c25f82290432 0x101418e895893f3)) (q (w 0x29142a087ab07c6 0x14b44f086510966 0x150439a49598746 0x295429689e112b2) (w 0x241c4f085510316 0x28e441e49598a5a 0x20d627f84f5106a 0x13fc41a89070ff9))) (q (q (w 0x62c091852d12b2 0x67c1ee45518aa2 0x99c4fd814f06ca 0x21ec4fa800b088e) (w 0x1cb43d386870dbe 0x1be437b85cd0e52 0x17ac4fc8477147e 0x1e743cc87330652)) (q (w 0x12fc251863b0052 0x1e942f385af0822 0x854262840f082a 0x195429680ed13c6) (w 0x1e6c07684bf0c6e 0x241c53b89e10ee2 0x1544091818b0a82 0x62a091c6770a5a)))))) (q (q (q (q (q (w 0x29ec3c8418b8a82 0x28f4091818b0823 0x62e07683468247 0x15463b9822b0f11) (w 0x1e1237bc55f0ce9 0x207a37cc4f50a06 0x5bc0ca47a792ae 0x11dc34986dc906b)) (q (w 0x80c16b85dd0532 0x19341c183450cae 0x65c1c982c28d27 0x85448146dd875e) (w 0x1f450e86dd01aa 0x48c3d38959875e 0xd924f0c9350e92 0x14bc4f087f90d26))) (q (q (w 0xca4408880d0556 0x241c3fc4693879a 0x1ae2349c69313c2 0x1a260b2800b0d12) (w 0x80c06181a501ea 0xe0c1c28899068a 0x696326832906ce 0xe72349c6770d25)) (q (w 0xae403f89e1924e 0xebc0d881b7032e 0x27e60b7819693eb 0x27d404f807d0172) (w 0xb8c3a483af13eb 0x27ec0d287f893f7 0x5e440687470246 0x34a349c693079a)))) (q (q (q (w 0x3ec09d89fb8962 0x249c04f801902d2 0xb1403f829f0542 0x20d209dc3af0596) (w 0x1f409d4a3d81aa 0x289209dc3af0596 0x41c4818019042a 0x1f450e80d501f6)) (q (w 0x254c1614a25875e 0xe5a4a9c3af032e 0x1fc1608a3f924e 0xebc09d8953148b) (w 0x1d240918a248277 0x85451e834892a7 0x1d2409189530276 0x25aa09dc3af0652))) (q (q (w 0x3ec0838019124e 0x24d409d4953875e 0x1a44373871c8277 0x27cc2f5800b0b0e) (w 0x190432b8345040a 0x14bc07a80e1096e 0xca448383471322 0x1d1c40688110c9a)) (q (w 0x4ee09d87f90e3b 0x178c512c1650711 0x14bc0d2847707b6 0x1a4437386ff0c9a) (w 0x2c34387290d72 0x3d41948345040a 0x4ea0d2c89901c2 0x254c0cd413b8cee))))) (q (q (q (q (w 0x178e3a483af0246 0xebc15c807f147d 0x1a1c49a85e28d0f 0x190209dc7490276) (w 0xd1c48384b7034a 0x1c720d2c64d0652 0x1a4c09d87f90cee 0x1b7403e87a68277)) (q (w 0x1d240918903042a 0x207a2f1c77b01da 0x178c40b887f07d2 0xb8c4fa45e38e92) (w 0xebc3a481230bc6 0x178e0b5839885c7 0xa8403f8019124e 0x1a4e1d782c50596))) (q (q (w 0x291235cc3af13f1 0x21fc40b46ff875e 0xb0c35c871d853e 0x240c10a86930dfe) (w 0x1dec07687490246 0x5bc1cd4693875e 0x1e9e1d782bb0dff 0x8543d3871d0591)) (q (w 0x1a1c1d780ed1206 0x1a4c34386b90e92 0x1dec3a4812305c6 0x1fe433b81a485c7) (w 0x1d1c0bc813b05c6 0x1e5a09dc811101a 0xd2209dc13b14f6 0x1b12171c5990c7a)))) (q (q (q (w 0x2c11c867f0e56 0xcc0b581208cff 0x1f436e819b032e 0x1a4e0b783988d0f) (w 0x84a35cc63d0b31 0x26e40cb46dd8b16 0x1e9e4ac83e08e3b 0x15ca4a9c8991009)) (q (w 0x354293895302b6 0xeec03e8a1d032e 0x5841c249538f4e 0x202a4acc0d5032a) (w 0x1e9e3d38953125e 0xcac32689591131 0xeec09183cd0f4e 0x154c33a47a78276))) (q (q (w 0x20bc0d2880a92a7 0x1e9c20249599096 0xf823d3c13b0776 0xb0a343c3bb0d0e) (w 0x1a1c20249b98552 0xeec09184b30686 0x2562343c7a70276 0x25660bc83291336)) (q (w 0x484008824b1371 0x1f40cb819b0192 0xd0c4ac892f07ca 0x2a4acc3bb0966) (w 0x236438846838d06 0x256420248d988ee 0x1e9c09d83bb0246 0x1e9c1a183790d0e)))))))) (q (q (q (q (q (q (q (w 0x1e9e09883688d0f 0xcbc19682291121 0x1a1c52b893292b3 0x1a94048413b8276) (w 0x24ce21e89f68d4b 0x12844fac13109bd 0x27e621e85c093ef 0x1e5251dc5331475)) (q (w 0x1ccc3cc879d034a 0x27c432c41a59476 0x28f62be85b89477 0x69251fc499013d) (w 0x15d209dc6870276 0x24bc2b0867314e2 0x1a1e02388c6834b 0x213a463c2e90549))) (q (q (w 0x1241394a4594c2 0x9d6024827484e7 0x50a0a0c0470281 0x1140374143808e) (w 0x1b6022806c80df 0x4e2038c04500e1 0x12342ab4139807e 0x125e24484968aaf)) (q (w 0x10e221bc043086d 0x10c21d44398086 0x17601e805c8877 0x107a02fc03d00bd) (w 0x101c211441f880e 0x155624685548847 0x108230cc48f0c31 0x10342c34421880e)))) (q (q (q (w 0x9ae020826a8b0f 0x27fa48fc33b123d 0x17342d449ff8952 0x27de27b89f68b53) (w 0x264243aca6110e9 0x13d44e94a4b8cee 0x27ce20689f2949b 0x29d24f6c03f13d9)) (q (w 0x12243404a55861a 0x1a46348800a8d03 0x2a345c68b0015 0x1a8c048400b8d1e) (w 0x24634f80908d1f 0x161a23bc6fd08ed 0x1cac36745878e36 0x24639580908d3f))) (q (q (w 0x2572341c72d0d05 0x1ca437846a38e5a 0x1aae39486aa8d9f 0x1b22358c7290d61) (w 0x1ca436946c98e52 0x1a2e391868a8da7 0x2a34cc7170d31 0x1c5c23b400b8e2e)) (q (w 0x1a6e373869a88ef 0x1af235ac6e70d69 0x1b9c36646bd8dce 0x1b9637386e48d9b) (w 0x10da348c6e70d21 0x102421c44378812 0x10ee204843a8873 0x10e221bc48b086d))))) (q (q (q (q (w 0x122c21d44398916 0x1b9e3a680188877 0x62378c04b0031 0x1d5400c46fd8076) (w 0x1c6e39e80188e2f 0x62391c7390031 0x1d9400c47298ede 0x1cb639a80188e57)) (q (w 0x6239ac75d0031 0x1d0400c47598eb2 0x29763a4801892bb 0x62530c7310031) (w 0x1d8400c4a6d8ed6 0x250e04c894294e3 0x1a02342c03f0d09 0x180411c46818342))) (q (q (w 0x286c44886c5139a 0x29de0ba801894eb 0xd9a53cc32906c9 0x8ac3d24a7d8652) (w 0x191c2694a7f8f1e 0x278629189e09503 0x195c29a864b1399 0x5a41cd4a838cba)) (q (w 0x1f02542c3e1013e 0x15fc3204a878bea 0xc5418e8a849513 0x29dc1cc4a858746) (w 0xcb419788909517 0x1e1c2828836951b 0x13e42828784951f 0x2a4445c877e9523)))) (q (q (q (w 0x1e34282883c9173 0x215c27e87869523 0x298427e87349527 0xdc30582ca952b) (w 0x156c2954a978856 0x49c2b44a998952 0x15a61948a7d068e 0x57a54dc3af1149)) (q (w 0x97c1b48127051a 0xbf42f588da851b 0x210c3af8892953b 0x217c1108a9f9052) (w 0x6d406681429543 0xcc413183648287 0x2a8e1138286836b 0x1a9e24586a70875))) (q (q (w 0x2a9613082170505 0x27b413182f30509 0x2aa61818632954f 0x25da555c4170989) (w 0x9844f64aad844e 0x6d61ec81b4955f 0xaa557c263155d 0x1d420b8053044a)) (q (w 0x23843e5402b81e2 0x2ac617f83f481e3 0x54a559c43309d9 0x105c2294ab580aa) (w 0x2ae619d8a6c956f 0xa6255dc30d07e9 0xd1a36cc1650db2 0x27dc4014abd81ca)))))) (q (q (q (q (q (w 0x2b061f8837a957f 0x2b0e40a8955102d 0x2b163ea89550fad 0x2b1e338855313ee) (w 0x2b26251812b0189 0x27b2565c04f0505 0x2b360a9814d00aa 0xe2a567c05b050d)) (q (w 0x6fa1c5c29902ca 0x179c33041bf836e 0x2b4e20a89c495a3 0x2b56132857d0b75) (w 0x2b5e34786cf0871 0x103c56cc4330899 0x179c30885a50b82 0x2b6e2c486330c62))) (q (q (w 0x187a56ec6110c55 0x16244d285c105da 0x7343d1461f887a 0x1fbc4aa87f695bf) (w 0x89c2cc4ae1879a 0x2b962ad867095c7 0x53a56ecadd0cdd 0x299a573c03f007a)) (q (w 0x18443374a678446 0xfd431583cd15d3 0x2bb62bd859895d7 0x2bbe2f4857f0b31) (w 0x62a090c0c90241 0xc1c5754af18656 0x2bd62fb89cc95e7 0xe257bc2570b5d)))) (q (q (q (w 0x106c3514af9881e 0x190257dcaef0b3a 0x75257ec40b081a 0xf441fa4aff841a) (w 0xf4c1fb42f985f2 0x172c30f4b018392 0x102c20384c08c3f 0x2c1634186d09607)) (q (w 0x23cc25f847f0a71 0x1c2438a85570942 0x130229cc0910d4a 0xa1a2abc4bf08fe) (w 0x18aa384c04f0052 0xb6c16f82810b2a 0xc341fc4b0785f6 0x2c2e18683fa9613))) (q (q (w 0x2c361e183c50f21 0x2c3e23d84790989 0xf3c1fa4b118c66 0x2c2258ac30d1627) (w 0x18c258bc3d30392 0x1e5a58cc489091e 0x54258dc3b9078a 0x16ea58ec03f007a)) (q (w 0xcc457e4b1f8b0a 0x2c8e0a582869643 0x2c963eb825710bd 0x224435086151399) (w 0x44c53046158d06 0x7c1424b278202 0x44c471401f8502 0x86c2cc4b298202))))) (q (q (q (q (w 0x2cb654689cc9657 0x201c171c22b05c5 0xa12597c5e70c12 0x98419983690292) (w 0xc0c18687ca9663 0x157c4fb88149667 0x207c40b85750aa6 0x2ccc3198491162a)) (q (w 0x19841dc83c30bce 0xf343374b358cca 0x12442ad8574966f 0xc3457886330fde) (w 0x27dc3f64b398bce 0x15d42a987ef0abe 0x1f1c18186330922 0x179c59c87e3077a))) (q (q (w 0x1fdc3308af10fde 0x2cd659a866515e2 0x253a59cc2f10809 0x72c0a94b3b8a1a) (w 0xc041434b3d80aa 0x2ccc4628794967f 0xee41e183c50ff2 0x201459789b09683)) (q (w 0x3b44c982230f92 0x2cd43328b410fc2 0x255452687849363 0xad41e68181030a) (w 0xbfc3c38ab107f6 0x1dd43b885e7044e 0xf0c1e286610ef6 0x15441a241818772)))) (q (q (q (w 0x163c0c087770656 0x1dec59b8ab08303 0x18ac3bb86110772 0x18243ba8303134e) (w 0x6043c486610bce 0x26c43bc878d0cca 0x61623c84968303 0x24ba2a8c22b12f1)) (q (w 0x73448749b180fa 0x204c3e9879f165f 0x2cd61dc83c3078a 0x198430489a70fa5) (w 0x2cd43f5855110a2 0x60440087830cca 0xb744eb84968303 0x13024ebc62b0c66))) (q (q (w 0x282434884a301b6 0x2cd62fb85e90b2a 0x2bbc57d85f70d45 0x2d061ed836695f7) (w 0x275a588c5ff1621 0xa1c2ce80550836 0x17e41138acf0502 0x98c1b44b438606)) (q (w 0x1a16198868f0d0a 0x2d1614382010509 0x28225a3c1c907ed 0x2d2631b864f0aae) (w 0xa1a5a5c2630509 0x16b25a6c04f045a 0x7443474b4f8b16 0x2d4e57887f496a3))))))) (q (q (q (q (q (q (w 0x2aba5aac1a514a1 0xcc41b38365169a 0x28418e8405079a 0x2d0c3ee83b516aa) (w 0x1dac424882d0ed2 0x1c24227883a9687 0x2abc4d286a7009e 0x216c435825f04c6)) (q (w 0x277c4d1836706ca 0xc7420283cd0662 0x20b43b48b550142 0x146a435c76b1092) (w 0x15d42bc84450abe 0x17b43198491092e 0x1a8404887010d46 0x1bdc42d4b119622))) (q (q (w 0x27c202813105ca 0x1540d2892f029e 0x2c420d2c76b0142 0x1f7419881a5136e) (w 0x20b43b4885310d6 0x218c40e878b1092 0x6d458841a590ce 0xed43d487dd167a)) (q (w 0x214c5a181a5076e 0x1e2c424882d0ed2 0x140c5a98863103a 0x696429878b10de) (w 0x15d441d8491156d 0x2abc4a7855f0a1a 0x277c1b3827d10b6 0x218c1e6833106ca)))) (q (q (q (w 0x212441683b5080a 0xbc440e886f0a06 0x2d4c18187dd061e 0x6963c58853034a) (w 0x68413ec33106cd 0x140c0d2812f029a 0x19ba0d2c8530f16 0x10145aa832105ca)) (q (w 0x1a14050892f10c6 0x20b43b48b311122 0x3ac06d876b1092 0x1fd407387a9076e) (w 0x26c43ee468581da 0x1dac1788303080a 0x21ae0978b408def 0x66c19886f70d0a))) (q (q (w 0x39c3fa87a9076e 0x21bc0d280d501da 0x69640e878b10a6 0xd9a342c6c50475) (w 0xa0237bc365155e 0x1c324d8c21704c2 0x26c4448870d809e 0x202456081a4936f)) (q (w 0x2cbc3c741818302 0x19941e183c50f5a 0x1eba0d2caf10f5e 0x1eec3b988e115e2) (w 0x1dcc3e181a50f66 0x12b432441a58f76 0x2c4618387ac956f 0x6060c081a50f61))))) (q (q (q (q (w 0x2114415876311b5 0x1cec3e688da834b 0x2c0c46d4b418fa2 0x1b2411d4b4395ce) (w 0xa1c02082010d1e 0x2d0c075814b050a 0x17f42fd85eb1632 0xfec0e882f90cae)) (q (w 0x19342818a4b162e 0x17ac3514b4d861a 0xbe432b86a10bf6 0x193458b83fb03a2) (w 0x20fc4128757061a 0x169a58bc343169a 0x2caa5a6c5890b96 0x123c3144b2b8b02))) (q (q (w 0x69c46d4b538912 0xd941b482fb061e 0x282434882611662 0x14bc2fd86549663) (w 0x4040898a7096af 0xf6446d4b598f46 0x15402786f707b6 0x1084260863f16b7)) (q (w 0x140c58186f50dd2 0xed43c84b5d809e 0x1bec29b4b5f876e 0x2d8628288328df7) (w 0x2d6c46d82fb1695 0xbc43154b4b8662 0x2d8e0e883fa96b7 0x20a446d4b658616)))) (q (q (q (w 0x20bc46d4b678ebe 0xcec5304b698eda 0x66c1ad807f067a 0x7fc14c838296d7) (w 0x107411689c496db 0x238c03f819a96df 0xcf419d8b299652 0x354073835b0f2a)) (q (w 0x17ac4e64b7184ae 0x18e4546852f0cae 0xd340c58a1f0452 0x18fc2518a2496e7) (w 0x1ccc3cc88da944b 0x27342c0889096eb 0x16242db884696ef 0x211e247848b0af6))) (q (q (w 0x140c0a989c116b9 0xa1c50d868496bb 0x2cc25bccb450d0b 0x2cc65048691066e) (w 0x27064d9819f1381 0x165a435c33110d5 0xbc452c4b7b8afe 0x7544e0842096fb)) (q (w 0x1bd45ae86c10dd2 0x140c5818ae70d46 0x7540cf814e9383 0x2b9c5ae89c1009e) (w 0x140c58186a30d82 0x2dfe30c86309383 0x6840cec19d0709 0x1b0426081d50c7e)))))) (q (q (q (q (q (w 0x2b9c3518b5d1382 0x253a360c5031606 0x1c74018842d08c2 0x16b42d383311082) (w 0x211c42589f704ae 0x210c3ce87d1108a 0x1302230cb5f091a 0xa6411d8a250e12)) (q (w 0x1541878b45050e 0x1b2c35d8087010a 0x11dc34686c10db6 0xd0c326853308c2) (w 0x17d42f585e707e2 0x140c58185fb0bfa 0xa6612b85ac810b 0x21632680850cb1))) (q (q (w 0xa0a360cb211661 0xf402080050476 0xd0c23b86cb0d82 0x17ac2f384611642) (w 0x3ac06d85fb0bea 0x193404285fd01ce 0x21632688ae800b 0x118616e82d50501)) (q (w 0x6041bd80051109 0x15cc2af8854800b 0x13c427e884f109a 0xcdc2c086408d83) (w 0x44c0808758866f 0x60458b88128e13 0x11ec37d471d800a 0x21ac5a548af8c66)))) (q (q (q (w 0x270459e86fa9383 0x17ac41f88250eae 0xf344aa49c18bf6 0x19344e08658944b) (w 0x16c06b8b789383 0xb2c419879f05e2 0xc400d84290336 0xcf419d85ad0eb2)) (q (w 0x270406a835b0c8a 0x21443e98257076a 0x22142f385f50bfa 0x1b0441287570686) (w 0x160c080050e3a 0x6761e9819d07ed 0x1e34178831d16a9 0x1b0639883cd080a))) (q (q (w 0x2c9c36086db16d9 0x1dc45b5878708ee 0xed419881b5010a 0x17f43c4877504ae) (w 0x195c2fd85eb0bea 0x1e0c3c0877d0c9a 0xde40c0800506f6 0x1b0619a8640800b)) (q (w 0x131238ec43b08a1 0x1804240880716e2 0x154c2af8abe9383 0x2c5e2bf8ae2957f) (w 0x1862598c4a30981 0x184417d86731486 0x15d424886290c66 0x201423b8abf0e4a))))) (q (q (q (q (w 0x18e4325880b0a5e 0x1ffc3fd86570cba 0x229618e88a49487 0x202c4978b3916a9) (w 0x292c4038257114a 0x1e543a28a430bce 0x200432c88050a66 0x2ca40b38a50957f)) (q (w 0x66c0ca81ff00fa 0x36c50487950d22 0x270401380d501ce 0x194c4058a33097e) (w 0x1d1455f86370c96 0x290c3ff87fb0e86 0x1f220b3c8010a06 0x200452181670bfa))) (q (q (w 0x39c2998a3a82cf 0xdec0b383b70f2a 0x1de440085030302 0x1d0c5b94167800a) (w 0x1f8407687ff0ff6 0x14400877902ce 0x210c5b340058302 0x181c2f98a0882cf)) (q (w 0x12c419e86488e8b 0xf6c1ec868e9383 0x177e2ef86409487 0x2312528c4f713a5) (w 0x4041ad4abf861a 0x96c38d4b298782 0x1e4c1dd87c69697 0x59435e8a0896ab)))) (q (q (q (w 0x2d761c183850bba 0x2d9e2cb863b0979 0xbb41394b6b882a 0xbb61db879484e7) (w 0x22da5b6c64309a1 0x16aa5b8c5150abe 0x281a5b9c42516da 0x4c41b54b798222)) (q (w 0xccc19a86829703 0x89c18189969707 0x2e1e2528888970b 0x54a2f8c5f1162d) (w 0x24a258bc04f01c6 0x158451f49298a7a 0x10ba51fc5730af2 0x178a5c4c4cf006a))) (q (q (w 0xcfc4b545e38682 0x2e2e2f18a6d12d7 0x10da5c6c2350691 0x4e25c7c6830dde) (w 0xd9434581a70d66 0x145c2684b9186d2 0x134c2d186689727 0x2e5e215898e972b)) (q (w 0x133a5ccc543099d 0x16242e24b9b8c8e 0x2e7e2a48804973b 0x21ca5d0c53f0cc9) (w 0x4644714ba38952 0x150c3304ba5820a 0x2ea64aa8802974f 0x2eae1e689551015))))))))) (q (q (q (q (q (q (q (q (w 0x18725d6c23113dd 0x156c338866d05de 0x2ec61818ace975f 0x248a5d9c2650f4d) (w 0x151c3324bb58a7e 0x47c0078124976f 0x4962fc862a823f 0x10b25dcc6910dd9)) (q (w 0x18fc37b4bbb806e 0x2efe213897e977b 0x13b25e0c63b0b6d 0x129c2664bc3824e) (w 0x2bd62f48af4978b 0x16925e3c4a109b9 0x31c0a045a59776 0x31e27584e7037a))) (q (q (w 0x19625ddc21506b5 0x103c2cb4bc98c6a 0x2f3631a86549797 0x26e25e7c43508a1) (w 0xd1a4dcc24b00fe 0x195a4acc34d12b2 0x2a7446d8bd18c96 0x17ac5e84bd385fa)) (q (w 0x2f5620784d297a3 0x20125ebc22b0501 0x17bc4e64bd992aa 0x2f765e6859697b7) (w 0xd1a5efc6b90689 0x1a3c3418a8d01b2 0x3a45464be18d42 0x165a5f1c34d068a)))) (q (q (q (w 0x17d42ce4be58c6a 0x994186828097cf 0x2fae13c834497d3 0x42c26a4bed86ca) (w 0xca45f683f497df 0x2fc631c865697db 0xda25f9c3cd07e9 0x3ac3414bf59706)) (q (w 0x2fe60a78bf781b6 0x222246ac11711a9 0x13825fdc5ef0436 0x2e0c3504bfd8c7e) (w 0x3006130836897ff 0x300e19d833d11c5 0x10d4270863f06d1 0x301e09884fb180b))) (q (q (w 0x53a0a0c1bd0281 0x98444941bd84f6 0x6844ef427b84c6 0x1552604c13102a2) (w 0x17ec54e4c0b8e22 0x17cc32b4a9d8622 0x18f42dc4c0d8c96 0x195a607c9a304ca)) (q (w 0x2a43194be597ca 0x150c4704c11814e 0x7a40ec809e9827 0x305e20a88f2982b) (w 0x3743414c1981e6 0x81411a8c1b868e 0x18942cb859d0c7a 0x307e1108890983b))))) (q (q (q (q (w 0x2bc2078c1d0d41 0x137c5d4880a983b 0xf340d381ab0c76 0x19f431283f70b2e) (w 0x1fec3ff8c1d038e 0x2ea620788050e86 0xd1c06e80ef1121 0xd1a60ec63d0b02)) (q (w 0x2a3460d4c2181ba 0x2ea260dc221046a 0x164c5f24ba985fa 0x164431e8677068a) (w 0x164631a86770cae 0xfd431582df0c31 0x129c40184f91752 0x152428a84cf09aa))) (q (q (w 0x1c842bf857d100a 0x30741a2859301aa 0x3943bc87fb0e86 0x18f41a380f31002) (w 0x133a5d4c5911012 0x1ff428b84a9173e 0x39440087791752 0x18f41a380d501e6)) (q (w 0x164633e85911012 0x18a431982d50c31 0x30741a287210b26 0x18f43a187fb0cfa) (w 0x16462c8857d0afe 0x13542078ad10b2d 0x1524194834701aa 0x200c60c88010a2a)))) (q (q (q (w 0x7343bc83f51756 0x201433e859107f6 0x2a0c2f78a748b27 0x1fec3ff80dd1122) (w 0x19f411a82210e86 0x2024446822b0462 0xc4434745938b26 0xb4c3a187ff07ae)) (q (w 0x73c17e86a095a3 0x1a0c56883f7038e 0x164c44680dd1122 0x1d0c3fd87ff0cfa) (w 0x27bc11a82210ffa 0x2b4633b89688b27 0x14b42a489691011 0x166c207851509aa))) (q (q (w 0x3943bc88050cfa 0x16441a2834d01aa 0x2e7e18883fa8b23 0x22443478ba9839e) (w 0xf5c1ea834701ba 0x1d0c3fd87ff0652 0x3944464bab8cfa 0x2eac4c185689833)) (q (w 0x1de403585170cfa 0x8ac3d885931832 0x15a62c88221046a 0x15a62b48a7b1001) (w 0x164611580f30699 0x164e30d83e50cdd 0x260e50d86e9083d 0x1f225d5c89b0f61)))))) (q (q (q (q (q (w 0x3944818231176a 0x2eaa5dac5690ff2 0x15a62b487f906e6 0x15a62b48bb50ef1) (w 0x180c5d5cbf10689 0x14d45ed4bb58462 0x25a44488c1d8cae 0x3740778639065a)) (q (w 0x3072611c34d068a 0x307631c8969151a 0x2244541860117b5 0x8d460e834701ba) (w 0x202433b8c230442 0x1d0c3fd87ff0ad2 0x15fe2bf8b768ad3 0x165a2b4c5691009))) (q (q (w 0x2f6e2608b778c76 0x307632585ef0cad 0x1952611c3c11159 0x6f41b44c2593e2) (w 0xd6c1da837a837b 0x30a61328c06984f 0x30ae25880c90a55 0x1cd43788047111d)) (q (w 0xbac109488f8032 0x1bc42e242eb85ce 0x30b62c482530482 0x30be07980e50f05) (w 0x233a618c53314a1 0x145c26a48cf8a0e 0xcf452e4c338216 0x30de2fa8976986b)))) (q (q (q (w 0xa9261cc5f50f11 0x232c26742e785ce 0x204c18387d29197 0x205418387d49877) (w 0x30fe2968664987b 0x310639581010f49 0x310e0738533097d 0x1ca2622c6110c5d)) (q (w 0x134a623c23f049e 0x262408a8c498c86 0x313621784d09897 0x312e21585451895) (w 0x19c203dc07b0321 0xf1c3e54c4f879a 0x1f8c3cb834b0462 0x184c14b85e48697))) (q (q (w 0x314633d8816852f 0x31063d281131881 0x314e20984191111 0x66262ac57d13b9) (w 0x10fa62bc3af02d6 0x88459a443f8096 0x316e2fa865498b3 0x13a25cec5cd1739)) (q (w 0x2f2a22dc4ef08b6 0x2f042704c5d8bce 0x2b4055862e9783 0x2a2c173839c98bf) (w 0x5d41a08017001e 0x7bc38c855482eb 0x2a2e31b865685cf 0x1342630c3cf07ed))))) (q (q (q (q (w 0x2dc0364c63884a 0x319629684bc80db 0x2ffe02a804f17fd 0x65403f816b0e51) (w 0x1102633c3af0336 0x12c22144418096 0x300e19c8c028887 0x1c22593c109164d)) (q (w 0x2d7c5aa4709822e 0x25604a894296ab 0x2a62353c0430d4d 0x13d44b949438a7a) (w 0x22961dd88a49533 0x2b22594c33d1651 0xcac55e4ac9866a 0x2d7e2e68c2c957b))) (q (q (w 0x2da25bac79d16e9 0x102c5c34b699096 0x2e2e1d78b8a970f 0x260a4dcc0111371) (w 0x12344e64983880e 0x2ef62058bbc985b 0x314a13dc04104f5 0xf45ff4c53880e)) (q (w 0x2a5e0188a9697ff 0x18521a5cb1b0695 0x123429c4615891e 0x275e58c89d68a73) (w 0x171a5e9c31117a5 0x233a634c0490096 0x4c0ba48cf894e 0x2b2606d8ac882eb)))) (q (q (q (w 0x275a584c67d1611 0x19ec5e949d78082 0x31ae0b7852a97a7 0x288a636c3af0731) (w 0x8f619f858d047a 0x288e121825514d9 0x2242106c20d03a5 0x134a637c2290432)) (q (w 0x8ac53a4c71822e 0x291e2578a4698e7 0x54263ac29f0585 0x1fc1654c7780aa) (w 0x31ee123835a98f3 0x31f620a84ff17b5 0xb0a63fc42b1501 0xf7c1cd429d853a))) (q (q (w 0x32061f1839687bf 0xd225b7c0eb16dd 0x31660768b8d18b2 0xebc0b789271299) (w 0x320e0778a8c929b 0x6540cc80b10101 0x321e1218c22990b 0x253600a80111299)) (q (w 0x1efa644c32913bd 0xc343d74c8b861a 0x8f6136823c991b 0x323e010844b1305) (w 0x32463418703092d 0x1382649c63d06c9 0x186264ac4a10262 0x48c4094c9784c6))))))) (q (q (q (q (q (q (w 0x8b420e8be69933 0x9d617082749937 0x198a170c1a70299 0x4ac1b44c9d8c1a) (w 0xc1446d4c9f866a 0x328e06083689943 0x31e2652c22b0505 0x9941b54c798496)) (q (w 0x32a615e839c994f 0xd32655c257140d 0x12ac00c4cad8446 0x17a657c24704b6) (w 0x31bc4e64cb18d2e 0x14e65fb85389967 0x195a641cc830699 0x9ec1b44cb58bfa))) (q (q (w 0x17ec29a865c996f 0x32ee10c88889973 0x32f6089807f0331 0x224a65fc5fb0cb9) (w 0x10d426e48938402 0xfd40ce8bd29983 0x2c36582369987 0x331e18c813a998b)) (q (w 0x332606c80e90d21 0xe02665c6910de5 0x2a43184ccd8406 0x19f41838b12999f) (w 0x334e1d8866899a3 0x335642985450f51 0x335e42c86090fa9 0x10b266cc42509a9)))) (q (q (q (w 0x12b46354cdb8062 0x14244394cdd8a82 0x1406280883699bf 0x33862668035099d) (w 0x1e8a671c3b311a1 0x19c2672c53f0a8e 0x148c0cd4ce78ac6 0xcfc5084ce98322)) (q (w 0x337e2538cde99d7 0x29c20a0c14109cd 0x13242d64ced8682 0x299c3d644c98c86) (w 0xf1c4684a419482 0x33be1e68ae494cf 0x139a678c52d09a9 0x33d62538cf38ac6))) (q (q (w 0x114a67bc3c711dd 0x9342d54cf9881e 0x103c6784cfb8b12 0x33f60d3815099e3) (w 0x1eaa67fc3c7176d 0x1e7a680c8650a9a 0x13aa681c84f0a9a 0xdf2682c0470096)) (q (w 0xf1c4754d078686 0x342e1df8bb69a13 0x7f2686c3b30731 0x6540cc81af0162) (w 0x12cc2a18cd49a1f 0x344623f844c99ab 0x2d8238ec6f30e39 0x19c04f4b618a06))))) (q (q (q (q (w 0x344e2fa87a480cf 0x34561e6861112a5 0x13a268bc0a50509 0x34662af850f095a) (w 0xfd268dc3b10cc5 0x252a68ec3d505fa 0x93448c494b8a16 0x347e2b1866c9233)) (q (w 0x348621582590b59 0x25fa691c56309d1 0x19e4431497f8856 0x1f741dd87a89a4b) (w 0x26162b189849a4f 0x1722b3c5670ce1 0x34a02ec44f12e2 0x151c0ca497182d6))) (q (q (w 0x34ae2548c6a9a53 0x42c07d81070eb1 0x34be03f87589a5b 0xd12698c2ff0501) (w 0x28c43ad4c839906 0x2b5a699c03f0086 0xec44754ad78916 0x34de6378c829a6b)) (q (w 0x34e60e381cf0d1d 0xfea69dc569100d 0x73c0f74d3d85fe 0x303469e8a09038e) (w 0x3f40868a5c9a7f 0x5ac52d809e9a83 0x1140334d438026 0xfc02184e280cf)))) (q (q (q (w 0x351e21a879a9a8b 0x6426a4c0a50419 0x91c53841d783ae 0x93c39a4d4b84b6) (w 0x93c52e4d4d847e 0x3ec5384d4f847e 0x93c5384d51820e 0x3042704d53847e)) (q (w 0x17d432e4d55894a 0x3566185868e9aaf 0x30826adc5430f3d 0x75a610cd37065e) (w 0xea43ee41d782d2 0x357614a82129a6f 0x28026afc3b10f8d 0x17442344a018216))) (q (q (w 0x358e0358d61884a 0x202c4a68cad0fbd 0x12bc4b84d659132 0x34c61328d3092e3) (w 0x2742480c4151201 0x1fc6744d678786 0x35a620e859a99d3 0xd941b3813504f5)) (q (w 0x5ac65481909ad7 0x35b63048d1a9953 0x166a6b7c3390c91 0x2b41064d71842a) (w 0x170410482729ae7 0x5bc69442098b8a 0x34a623c84bc84e7 0x10e26bac52d16d5)))))) (q (q (q (q (q (w 0x4f44b84ccb9996 0xc421749718682 0xfc020836a9aef 0xc2c0e783f89af3) (w 0x35f61328c549af7 0xd924b8c0fb12e1 0x9541ad4d7f85ba 0x360e00f805e9b03)) (q (w 0x24b26b4c22d1ad1 0x99451e492d8486 0x22a42198bc2947b 0x22525e1c2650b7a) (w 0x4fc27648958682 0x18e0318038827f 0x361625084a30271 0x27826c3c33f0c91))) (q (q (w 0x36260c88195057a 0x9ca6c5c31318e9 0x38459842738766 0x363607083469663) (w 0x1a843478c1b1905 0x2e265c48bc49837 0x2e62641c5cd0b55 0xec43324b998952)) (q (w 0x2ac0e38c1a9b1f 0x36461fa83f71a3a 0x35626c9c6ef0871 0x224a6acc3fb1842) (w 0xfdc53c80ab05a2 0xc141fd40ab87ea 0x224e02c827a860b 0x23926c9cd931461)))) (q (q (q (w 0x4343944d95821e 0x32bc2684d9781fa 0x27f621289fd195f 0x32be2128caf1315) (w 0x9453e80c10155 0x11fc242859c8157 0x20944dd877c9b33 0xd124ddc40b080e)) (q (w 0xcbc6c64d9b951a 0x3676375841e9b1b 0x1902596cb2d068d 0x13c0a94d9f8946) (w 0x32866068ca09b43 0x1bda6d1c69b0e0d 0x3ac6d04da59706 0x369e10286409b43))) (q (q (w 0x27ee0b58d0f13f5 0x2d624afc24712bd 0x1a82687c179129a 0x90c3914da983a2) (w 0x1c6a6d5c7ad04aa 0x36ac124823f049e 0x34de1d68d369b57 0x34dc40483c30f91)) (q (w 0x1ec41d5878e9a6f 0x12842798cc09b5b 0x102420685b689e7 0x36c629786a29b5f) (w 0x36ce298841b0979 0xe726dac23f14d9 0x36e66b78db78a52 0x4926ddc0ad03a5))))) (q (q (q (q (w 0x2ddc2614dbd860e 0x2cb65e88b2c8987 0x2dde0ca807d1249 0x315e0b5854118ae) (w 0x36fe01e80410509 0xa1262bc01318ad 0x15040ca4dc180b6 0x101c20685969b87)) (q (w 0x95462b872a9b8b 0x1f644a68c41140e 0x32a2620c3390f4a 0x7245a84c578682) (w 0x32a66db864896a3 0x25026dbc255140d 0x368c24b49418a9a 0xca40c54dc780be))) (q (q (w 0x36a60e48da89b93 0x372e29786010ca9 0x1a4a6a4c03d1a91 0x373e1d58dcd8672) (w 0x1f345a08bd316c5 0x28c25a0cbd10e76 0xc441fc4dd1824e 0x1b3c69c4dd383a2)) (q (w 0x375e5c183669bab 0x125a6ecc1cf07f5 0x376e315863108fa 0x10439b830d0509) (w 0xcbc1a3403d807a 0x357e1d68d5e8083 0x321a48cc5891231 0xf0465e4c878676)))) (q (q (q (w 0x33ee2e68cfa997b 0x2efa496c3a91259 0x10c56b4bbf8a2e 0x320e2c48c8295af) (w 0x24ca6eec67b1575 0x9dc00249338a22 0xa5e3278296800b 0x2c2a633c94d18cd)) (q (w 0xebc6a14b0b8cfa 0x15fe206857e9a87 0x36e26b9c4891ae5 0x19e469f4db98672) (w 0x24ce2e789329a7f 0x315a14bc5ed052d 0xeb46dc4c57875e 0x328617a8ca09b73))) (q (q (w 0x377e1d983b10f21 0x130a48cc5cd1231 0xaca261c41b0bee 0x11c42ff80770536) (w 0x17de6b9863280ef 0x29426f0c249140d 0x166c4154a518a5a 0x2c326f1c407081a)) (q (w 0x2c441fd4de590e2 0x165a588c1cd157e 0x93c6da4de78c02 0x2d762428b5c9b6b) (w 0x37a608c810514c1 0x224a4fdc54513f5 0xdc00c489380a6 0x37b61858dd89bd7)))))))) (q (q (q (q (q (q (q (w 0x17444828d9516e5 0x25343844d95884a 0x338408180189bdf 0x37ce08c872c9be3) (w 0x277a465cce11195 0x288c3ee4bfd97fa 0x40c08a8a709447 0x37de08a819a9beb)) (q (w 0x32aa6f8cdf1099d 0x25626fcc94d0e12 0x2f8c6fdcc6f01b2 0x2ff60988bfc9bfb) (w 0x29c26ffc5830b6d 0x22b2700c119020a 0x121437d4e038756 0x380e19c8e029c0b))) (q (q (w 0x277a343c6870a55 0xeb45d04e078662 0xeac1d487909c13 0x1e4c1d787c69c17) (w 0xf043d64e0d9c16 0x16d41b54e0f8f1e 0x384e124837a9c23 0x27b270ac3ad0cd1)) (q (w 0xd941b3826904ce 0x130431f83469c2f 0x386e0e183fa9c33 0x3876009800d14c1) (w 0x105460b8183149d 0x1fcc21e87ec982f 0x2a3410e83448fe7 0x8bc1a64e1f9122)))) (q (q (q (w 0x387c711c0f51c43 0x16962d285a69c4b 0x389e0be817b097d 0x165a5bbcb770331) (w 0x2fee2bf859b17f6 0x244e882371bc5 0x2d061a18bd31682 0x2d0465fc52f197d)) (q (w 0x24436280eb01aa 0xce41fd8b1d1616 0x2465cf85031c16 0x2d06297841b1465) (w 0x209a048c3d70121 0x25543ad4de392aa 0x2f4a714c76d0ebe 0x2c745818e2b997e))) (q (q (w 0x244716c50307f6 0x246048850305c2 0x14bc717c6010cb9 0x217a718cc1d11b6) (w 0x242620ce0b1882 0xf5c716409187aa 0x246183809101ce 0x1972716c5290c91)) (q (w 0x378c4174e338c0e 0x10243514de39052 0x4c42aa8a310e22 0x38d627b83d713ee) (w 0x18aa048c09107f5 0x149c3384e3785be 0x30346d8865c9c73 0x38a46d485fd1bc6))))) (q (q (q (q (w 0x378e38a85549b63 0x36c46068cbf1c69 0x36c604883cd07aa 0xacc158802300f1) (w 0x178c6c080188047 0x1e63d1876116b2 0x382c19c86930f21 0x25ac67780788563)) (q (w 0x7346d88e0b0562 0x1e619c83cd0122 0x3104394811313a1 0x1eac718896b0bc6) (w 0x1e43b6882f0fbe 0x7440e4833907aa 0x2440e68db11c16 0x14bc7194079879a))) (q (q (w 0x209c3ad88da8123 0x310612d835a8563 0x44c6c04db18226 0x382e29286489b03) (w 0x274a03cc67b00f1 0x373c3ce80e70a66 0x212c4aa884109ee 0x1e61e680791086)) (q (w 0x274e5e98b6311b5 0x19e465f867917a2 0x1ffc3fd83d507ae 0x1e61e780790e86) (w 0x2d8e2458bc71081 0x1fb2158c8410561 0x19c42a989f71b92 0x373e03c83cd12aa)))) (q (q (q (w 0x13dc098855312e5 0x19ec4e949738ce2 0x373c3f749d38c96 0x2cb26e7cdc900f2) (w 0x14bc4c98e190052 0x6841704b2d943e 0x38a62468b6285c3 0x1db428186791659)) (q (w 0x2cb6076882f1096 0x373c03c8dc90fed 0x2554704885a80f3 0x339a6e7c079079a) (w 0x373e6e78857079a 0xf346e78bd91005 0x1fb44aa87ee97b3 0x2f661e783cd17b2))) (q (q (w 0x25ce5ec83cd12e5 0x2e7a5ecc4351075 0x24ea6e7c67d03a2 0xf0c4774e318a8e) (w 0xba6174861c9c6b 0x1922514ca290cc9 0xd6a576c5f915da 0x14b46694e139c26)) (q (w 0x2f7e1188bde9c77 0xd1a4b9cdc912e5 0x38243fb832901ce 0x1e443789410f56) (w 0x21944b983cf1016 0xf14334407992e6 0x32860488ca092e7 0x19e41fb895515bd)))))) (q (q (q (q (q (w 0x373403c87a90f42 0x33762af8cdc9b9b 0x1f44408541032d 0x1d744ab8ca10faa) (w 0x35e466e8841104e 0xbc41fb81c90386 0x3622704c07907ea 0x1f454d8b591102)) (q (w 0x255c3eb894d1b02 0x210c41487611942 0x70c6bc83391c12 0xfd417883f70392) (w 0x3374431488180f2 0x22064408a9b90b6 0x1ea43cc879d1c55 0xfdc1fa81c91102))) (q (q (w 0x373433e80791af2 0xfd40e48e2a9103 0x1d0c3ff8d8987ee 0x1e440486770ff6) (w 0x2dd466e82b09c13 0x18e4325836505a2 0x195c0e481d10a5e 0x1e41fb83f50cba)) (q (w 0x236a66ec67b0bce 0x14bc31c864b142e 0x197432b80a10392 0x1d844ab83f707ea) (w 0x1d7c03c88431052 0x285e2f38cdd0cf2 0x220450b8a9b0f51 0x1b62440ce091b9a)))) (q (q (q (w 0xb4410385dd055a 0xe0c1fa86570256 0x21ac1b38365070a 0x81e198864d00f2) (w 0xdea156c8810cf6 0x5941c246d98522 0x36a40f786b71692 0x4ac0a382d103a2)) (q (w 0xd9443583f707ea 0xcc4281807906ce 0x212441686b78cfa 0xab644082ad0ed2) (w 0x1e41fa8b011c55 0x122c16882e69103 0x4c45fe89f706d6 0x74426b84f71a66))) (q (q (w 0x1e41fb83f50392 0x36a2173c67b055a 0xb440e481d10a72 0xdac1fb83f50666) (w 0x13dc03c8a9913be 0x2124416867d0262 0xab615682e70ed2 0x1e64399879d1b11)) (q (w 0x19e443887c885a3 0x1f4439d888085cf 0xb9c43886790f9a 0xf041d5867900f2) (w 0xb4603c867905a2 0x1e4173c67d10e1 0xb443d483c10fba 0x19ec43842ad855a))))) (q (q (q (q (w 0x1fa43f28e2a85a3 0xfd403c8d791b92 0x19ec1fb81c900f2 0x19c229cc2ad00f2) (w 0x37243fa45658aca 0x1312156c2ad0a72 0x14e620a8c7d122e 0x1e433e8de51741)) (q (w 0x38c41564881855a 0x6c60d883ec922f 0x220644089170f45 0x1f9439f87e90d6d) (w 0xab43c989410fc2 0x372444087ef1102 0x3400a888e855b 0x1e41fb46b78026))) (q (q (w 0x1102447c67d1103 0x220222dc4ef08b6 0x223a48bc1cd0cf2 0x30c2156c2ad039a) (w 0x18e44c8488f81ce 0x18762d8861c942f 0x25346c08b290e51 0xfd465087df0492)) (q (w 0x202c0e483390756 0x1db403c82071102 0x1eac33c882f1096 0x1fda103c2ad122e) (w 0x81e1568207165a 0x19e41038abb0f89 0x1eaa103c2ad00f2 0x220443281cd127a)))) (q (q (q (w 0x19f4156820710de 0xcac4a0880a9103 0x1e44e583470f56 0x2194076820710de) (w 0x19f415688810fee 0x81e6b8835a80f3 0x3092156c52d1849 0x12b469148818bce)) (q (w 0x2a6e19a8cc4922f 0x2cb60cc80b10329 0x125c1b28b830e05 0x2f6c58789d7083a) (w 0xa924ebc63318fa 0x5ac2f1839d07d2 0x179c4eb885e9693 0x1d7c414866911d6))) (q (q (w 0x30c60b7819093af 0x328608981010e51 0x138a60fc235183d 0x8bc5f04cdd8aaa) (w 0x35c64f7821d13de 0xacc15a82030535 0x197432b89d3090e 0x337a14dcc0d0bfa)) (q (w 0x80433f49d38a5a 0xd1c06c8e1e9b13 0x2ec0fb4dcd951a 0x382654e86569bcb) (w 0x27fa4a7c507129d 0xc6c4dc4e2b8ac6 0x25e0d681fd012e 0x27ea0fec5f510a1))))))) (q (q (q (q (q (q (w 0x37d453889b98682 0xe24fdc3af129a 0x2a5e1d7807f152e 0x216a4dcc3af1371) (w 0xf344384e3d8262 0x1b5c14d4e3f92aa 0x72416883d51b52 0x30ec4d0829b87f6)) (q (w 0x20943ab883f07e2 0x1e442987d30cf2 0xf545a8890e9b53 0xd1c0748dcd1912) (w 0x268433c829a9c83 0xf5c0e88d708537 0x35c668e887107f6 0x253c2b781af1bc9))) (q (q (w 0x141c2af84a709d2 0x129c46a853d035f 0xbbc43f48d58a0e 0x253c0d789550cda) (w 0x34142fe865d0a5a 0xfc4283855f094e 0x152c4a741af828a 0x272c1fb87910386)) (q (w 0x1d9a0d7c1af144a 0x642e3860312ee 0xa2446386f10e56 0x93c1cb85e3051e) (w 0xeac10a8251047e 0x137a144c3391c06 0x4c427e86a51bc6 0x181c54587a10f3a)))) (q (q (q (w 0xa3e3998c0d16ea 0xf542e3c2f507e9 0x28962aa84de90ff 0x1d1432b4a8b8c6e) (w 0x7bc38a8a8b0e8b 0x35340988d058d4a 0x35e40b586e70e2e 0xf3411f824f032a)) (q (w 0x45c1448e030756 0xf3c44e42898a96 0x36aa38bc64d0662 0x45c70183ab1442) (w 0xcc41e789de913b 0x152c44e87c91a9b 0x22760e181cd0f22 0x1d0c3ff83070535))) (q (q (w 0x5ac54a429b8ff6 0xa240ca823f049e 0x45c2a583ab1c06 0x1c5c14d887f051e) (w 0x7240e681c3028a 0x3822144c9c303a2 0xf5c35287151516 0x1f3439d83fb07ee)) (q (w 0x373c44e8d1d0fa2 0xa243ea813109fa 0x1382144cda9035e 0x138a147c4090816) (w 0xa6e682848b091a 0x1cfc38bc3291335 0x13f4147887f0536 0x8bc5f1489d8262))))) (q (q (q (q (w 0x35c43f64a8b9b9a 0x1d6c61e8841104e 0x7240e8889d07e2 0x373c5f0489d9386) (w 0x27bc1ea83d70402 0xd1c0748c8906d2 0x1f1c3ea83290262 0x227439d87cd0fa2)) (q (w 0x6be6d481af0512 0xeac70185e31b69 0xa261e683cf1012 0x1b4c2898bd904d5) (w 0xccc2a98b510ae6 0x277c1b5887905ea 0x152c14483f517fa 0x243c0e181cd0f52))) (q (q (w 0x13f409887691092 0xfc40a288d510b6 0xa260d787dd1b52 0xca471f8e4110b5) (w 0x1da43ee82890fea 0x19f40d78849105a 0x380c2f18d52835f 0x20141e68adf0756)) (q (w 0xc1c4d083f507f6 0x6bc6928da90fae 0xbd65458b508513 0xfdc3f788291086) (w 0xbd244ec87f1af2 0x1fbc41488430ebe 0x1f5c44e83d5121e 0xa260d78d250512)))) (q (q (q (w 0x2d1a17ac1d10609 0xa24431430587ae 0x68467e41af835e 0x227633b86588513) (w 0x235633e864d1985 0xe0c32c85dd1c09 0x177632686790cae 0x262c123825b0de1)) (q (w 0x12a42a2852a968f 0x307460687d897b3 0x30f633c8ab097c7 0x1712661c5451275) (w 0x89c3d94cfd8bae 0x29c2682c8190f96 0x180c4cc4d718856 0x373630188849b6b))) (q (q (w 0x206440e87cb0ff2 0x379613b81ae9bc7 0x1dd43c48dcd0ef1 0x373633c8de50f16) (w 0x6bc530833d1692 0xdc412e835504ee 0xdc43c5435584ba 0xd5612e83551bca)) (q (w 0x380c6f28dcd0f15 0x281a1aac37106aa 0x40c4dc4b49820a 0x137409b8ad69373) (w 0x4d46654dcd89be 0x13d42508a9909ba 0x38fe31089969c13 0x39062fa86771755)))))) (q (q (q (q (q (w 0xce40cd809706f5 0x25e6c0807f197a 0xf7a624cc490b59 0xf7e1d78c15053e) (w 0x2f4a65ec32b1141 0x19ec1fa83f7038e 0x37fe3098dfe9c87 0x35ca722ce030ee1)) (q (w 0x391e31586330c2e 0xd941c1825f1ab9 0x45c0cd4d5d8662 0x6846a44e49876e) (w 0xe5c174866e9c97 0x393e37587049c9b 0x394632585ef0ca9 0x394e18782fb11b5))) (q (q (w 0x1e5a72ac64d0ff1 0x3241cc4e578756 0x247619d891c8193 0x138a532c2f114c9) (w 0x4c45fe8bc11a2a 0xda416f8bfe9783 0x2ff61328ca7147a 0x32da555c0eb1555)) (q (w 0x1bba68ac33110d6 0x2b5c21c805517f2 0x98413282630356 0x13844fb836913be) (w 0x19025fcc1310942 0x10ac26a4e598c9a 0x88c1404e5b822a 0x397e18782849cbb)))) (q (q (q (w 0x945f0405980b2 0xad4241859c9cc3 0x226440542b58c0a 0x77c0bb44838fee) (w 0x24a44ff8c2b0236 0xec453384830ab6 0x221c332860d0786 0x12a44398ce101aa)) (q (w 0x207a08dc5490a26 0x2ab440c41df91c2 0x18ca241c7b31036 0x29e2302c3070cfa) (w 0x46c5cc481b84be 0x904378411b8a26 0x36542e88d631312 0x236c5e98dd88de3))) (q (q (w 0x390a6cacbd11972 0x347465c8d9507ae 0x7b44944dd98cf6 0xd940d381389253) (w 0x297c5bb413986d2 0x16920ccc16f0332 0x4f42754a5f8bce 0xc3c352413d895e)) (q (w 0xc42184e6385f6 0x85c11288889ccb 0x261c2b188649ccf 0x27324c3c4ad09ce) (w 0x287a048cc0d0122 0x8d41108a7501ba 0x197430186590c96 0x26f62c489bc94eb))))) (q (q (q (q (w 0x3074702ce050cad 0xcac0c5864d120e 0x39ae5e685989cd3 0x22225e3c4f5178d) (w 0x3640204e6d9b1a 0x19345e88e048083 0x1902702c677120e 0x9943534e6f8bb6)) (q (w 0x32c665887209ce3 0x385a5e0c4351781 0x25dc2cb80291536 0x8fc4564a9b8afa) (w 0x4b46654e738676 0x2352096c4df09ba 0x193433c86570bf6 0x89c6da4ccb8656))) (q (q (w 0x68416d8d489b6b 0x39d61fa8281050e 0x1a82553caa5154d 0xfd41fd8d1d0342) (w 0x27bc10e822f0d06 0x22bc32e4e778cfa 0x30ca457c5fd17a2 0x39ba619c4250a9e)) (q (w 0x19642428e6d096e 0x65a737c8990656 0x2eaa73cc3af07be 0x1fc6fb4e7b8bea) (w 0x2c4c53286569bef 0xd1a532c64d0cf2 0xcc40ce89ef0156 0x30c0be8b5c9cfb)))) (q (q (q (w 0x6741fb86570cb2 0xcc433c8367070a 0x21820bec64d079e 0x2f92430c86d175e) (w 0x1524470486d8c06 0x39fe20e889096bb 0x532740c6770cad 0x2fd2741c12f038a)) (q (w 0x10e456b86ef04c6 0x18fc2528cb697eb 0x53c0278bf509c2 0x4c459e8e831366) (w 0x31de0e58c7697eb 0x53417081a310f1 0x1c5466e41a3825e 0x2b22352c6a515ae))) (q (q (w 0xce4640416382c6 0x2b5e181870c8e2b 0x2e6265bc5fd1551 0xf341b34cdd8222) (w 0x19e443f8d3e9d0b 0x3a1e086835a9a7f 0x3882744c25f0db9 0x142c2674e2181d2)) (q (w 0x624163450b894e 0xb1e60a83df053e 0x159a745c5450329 0xe9c3324567925e) (w 0x3a3e70f80909d1b 0x3d470c80290699 0x2f2e5e5898e9c33 0x1142748c24b1b15)))))))))) (q (q (q (q (q (w 0xf3c6ee4e93814a 0x3a5e06a8b989d2b 0x222274cc3d904d5 0xd1c1a6832d046a) (w 0x3942f786010082 0x180661089cc8bdf 0x231a74dc64d1969 0x149c1cd8399041e)) (q (w 0xe62107c66f0ce2 0x1802463c33f0a4e 0x2fb2300cbd11972 0x14d44444bed8cf6) (w 0x3bc06e8a750442 0x19e460e888d13de 0x68416f8d7294eb 0xfea74ec62b0c66))) (q (q (w 0x3847474e9f9cea 0x39ba750c34701ea 0x19344bc86570432 0x3a3e6c68e8e9d47) (w 0x3a9675182290689 0x4c466850714e1 0x12c00a800d008e 0x38160768e049d4f)) (q (w 0x29c254ac8cd1529 0x3aa600a8013001a 0x23343ae4eab8236 0x11c755875109f2) (w 0x1dba755c4f10096 0x1d743b084ed0abe 0x3aac756c75909ea 0x5400680470026)))) (q (q (q (w 0x3ab2755c4f10096 0x5400680470026 0xd1a756c4f10096 0x7cc0af8eaf81aa) (w 0xca42788045008e 0x3ace3a083751d63 0x29d43a88d630ec9 0x79c3ae872d09f2)) (q (w 0x354394815f16e2 0x29747598277068e 0x4c3a083291d62 0xec00a800d008e) (w 0x12c022874d0eaa 0x3ab4755876b09e2 0x1d5401d8dd894eb 0xdbc52e8b718e9a))) (q (q (w 0x4440af81e70e5a 0x11c2788ead14ea 0x340098015008a 0x4c54a8eab0ed6) (w 0x12c00a800d008e 0x4c5388ead09e2 0x233253ac015001a 0x23ea466c04b008e)) (q (w 0x3a45c645238a46 0x25dc0148596952b 0x358e02d8994971b 0x3aae14080a70505) (w 0x1752756c36f0e81 0x18242d785ad0b12 0x14b44704eb1885a 0x39c44784bf0ed6))))) (q (q (q (q (w 0x1cc2447c4a114ea 0x3aa2447c88f06de 0x4c447872d0a82 0x1d92759c015001a) (w 0x17f42fa871b15ee 0x5400680130bce 0x21841e68e1095ef 0x18a43088c690ce6)) (q (w 0x15d4248845d15ee 0x3400987290ae6 0x154c3a88131002a 0x146c231844513ee) (w 0x24f43b585730aea 0x27dc27085531d66 0x7b47568e1d0262 0x34009888f0e5a))) (q (q (w 0xd0c7548a75002a 0x118e25084d70966 0x540238b2712d9 0x1cb2447c731008a) (w 0x34009888f1bb2 0x1d343aa803b002a 0x300c324488f80f2 0x1d543b3817d0b12)) (q (w 0x4c0068a5d0e9a 0x15ec458493d802a 0x10d42ea8215136a 0x12cc49e85b117d2) (w 0xdc439c888f0ea2 0x297403c87311d52 0x24f600a8013001a 0x33f4601857b040d)))) (q (q (w 0x10546be876702fa 0x1d343aa893d0eca 0x223c3a8804b0092 0x2c9c75483710e72) (w 0x1e43988b710e5a 0x34009846314ba 0x14a46e14049802a 0x1cb459381e70092)) (q (w 0x1e43988ea916e2 0x4c006846314ba 0x2e847544049802a 0x1ce2024c0490ed6) (w 0x238c1e78ab106e2 0xf0c1d6804b8e7a 0x81e00a800d0026 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66498742336049359281455145),(5,14942159955973048942596),(15,26391030841349),(17,663568504858214719061443706896),(21,3136275280045185146885),(30,11274821639),(32,3556974611),(36,6936790997472970989653),(37,30908222444037895652586741977488293953),(44,40134926188561),(46,653658939804252231110171492356),(47,9740205143287027277828),(49,60755754297986471634763909),(50,62870636635070971071570060),(51,905319193217540233),(54,941344691298836612),(55,900803498022609028),(56,900812294115631236),(59,737835537376152736075700518941),(60,5704785945),(61,56825417187140972093513861),(66,576529477484896285),(72,119688379071327845841649709),(74,846779546229547167),(75,37222846487516249086408342955864785029),(85,21269230123935471314627891124072783878),(99,7969961829224420671637),(100,7010609527555859062931),(120,9335043392732400189484),(141,139103322153161),(143,954862087519273109),(144,7822230220408129495172),(145,995364242830393397),(146,576521232221339693),(150,138850825917760837328382043543091323912196),(156,10256777042040805589010),(157,3570132465858263824716229956337717),(158,972895730300821651),(159,8191327264457341788313),(160,65289927305006454142066834),(161,14362566807),(177,382838405865873427),(179,8264618768366909505552),(186,103366643777683),(190,562992838804512827),(192,544757697216952384430357348476),(194,1513254009849815056),(197,46732801359897),(204,66497856896844568011636870),(206,4722915957762272149535),(209,396364598044991508),(210,68912682878179236649353232),(215,77078318934157808504209433),(216,864796144299262113),(217,10805829785),(218,3959808041),(222,26598212890597140163903508),(223,120960373481631),(224,67102393593621030745907350),(235,56826413320329801267052684),(238,869290396399902854),(239,1144053408338452544),(247,15089787958356128956422),(254,1026937271662518356),(259,76471531775120811765006401),(260,8560329705973257404581),(262,193132549993065123368197554182),(263,1148522371202113708),(286,1040434329870999715),(309,10847144907794660253730),(313,1139513520800637076),(314,126455716839591),(317,193138594917351635189179219972),(318,4161232918),(324,396351403905458184),(326,65288230010875998232543282),(327,48384350642198),(331,481941791554625581),(332,8707894651363544965293),(333,174245342836022099240917901240212809449478),(334,56826007564026570526187660),(342,66797874463200464503218196),(344,64681442446477639754694672),(346,454905896783683620),(355,4787126568143371773737453927768198),(360,68723839320109),(368,396351403905458196),(369,486444288650321940),(371,4362584109),(372,16040902827),(373,8338788606713825362083),(374,7121294495048188510236),(378,576496489451429905),(380,576496490391134249),(386,70373106507801),(395,869292046204256390),(411,549494685379813411),(421,626455695291068079911645446164),(426,347129889566141264382194776880616972517441),(453,27223612566436468255424194315369283502206643044370),(495,58337570657900681810362502),(496,869299743993495686),(520,774704903519379500),(527,11953868503918762827780),(528,11953940561512800755716),(529,11953940565911115702276),(539,179226167279687),(540,179227241021511),(541,179227241136199),(543,14362935495),(544,15436677319),(545,15436792007),(557,8597218688323167076502),(560,61026049794084),(571,1824016128436437058),(577,69521647207922283781292077),(587,1513254010118275088),(609,454914145604182036),(611,8560320693827207323812),(612,8707894648615906992292),(633,463922444504834121),(640,1008916273667153945),(645,990910129816936596),(657,118761551257748),(668,9334507413243614011412),(680,55529297059881),(682,23488880670),(683,396363501956341780),(690,17114316959),(691,9408807857626306183302),(692,837725059920863261),(703,30529029751918534737313796),(707,14905446649199623692322),(712,454910295165706269),(713,140203236270255),(722,8707908163813708038344),(724,8707903660212067082409),(739,576496490592460845),(750,2535509197959547492350652630581276),(751,549500184615862322),(753,855787295844049043),(759,2535571101913277950504934182166534),(760,58830650449961),(763,2596415838824706540870240007553030),(768,316950431866909649749791711238),(770,59378997141549),(778,2251535652839837332216208691347460),(780,1648378493627318318),(782,16040444007),(783,1144041314314805449),(821,1139536614571647149),(831,2028404381750012634529708617285636),(832,1643063363824109413170375785938950),(833,14499438098204019703812),(834,136123913954144765874656359839850557390852),(835,999920077649412247),(836,163418362162067680691423854596),(837,14794586003383372529668),(838,1806001729926955074),(839,14610172612439680614406),(840,15089733908562725355524),(841,855787295844221085),(843,3252489),(844,3318025),(845,3350793),(847,3186983),(848,14462598659850004201478),(849,1769972932907991106),(850,16949442013727942272197829169227366406),(851,3763523139640452431888),(852,1703885825068828578298268649308164),(853,3252501),(856,3252503),(858,3350807),(859,14899273814),(860,59380406312996),(862,3350811),(864,67076786634771),(867,3219749),(868,3252517),(870,3350821),(871,3252551),(873,3252519),(875,3219755),(876,128105990987928),(878,8449410519962276364451),(881,193137991266184144307630505990),(882,3350847),(883,89070240825411),(885,3252549),(888,4645231413423842996449994754637958),(890,1751958534398509122),(891,193138595692164431928665178116),(892,117657945448533),(893,32039965692530637859733532),(894,89070240825351),(895,855787295844155549),(900,815240603533221972),(902,216197523877076997),(906,9408708775686597681322),(907,434183),(909,774708206148550700),(910,123314197132847264146464776),(913,756693807639068712),(916,139648849559684),(917,1026909785281298532),(918,729668911339962396),(922,963859390498111574),(930,123315156530192074330882093),(940,954852191243370580),(979,47832111562777),(1005,69218936178207301413707815),(1017,7416487432919978786868),(1037,11207688245),(1050,8117414171977224265876),(1059,15369789519),(1072,1884262),(1077,3959676953),(1078,576529478558711853),(1080,70373106761773),(1081,8449599696438547857609),(1082,8449617713036147703897),(1083,123159665246297),(1084,423386749323427862),(1085,6913015855),(1086,131400230109232),(1087,70373106638893),(1088,71633577741650185109020692),(1089,47832916967455),(1090,70377133670459),(1091,139104060448981),(1092,262466865186185459019685085188),(1093,105565935583377),(1094,434196),(1096,14647012050793696116740),(1097,193140711459882176623574925321),(1098,15168135315),(1099,71333560170801135491588236),(1100,3959857172),(1101,6778429481),(1102,8389607516),(1103,1013416030708703366),(1104,55528894382125),(1105,29140413947945),(1106,8707732492637753811089),(1107,995365894782664812),(1108,60480052051990),(1109,6899897532967468376212),(1110,7859159751647963676829),(1111,316950432088324628977130250268),(1112,70126147164364328548991108),(1113,990910679572750483),(1114,130300718850170),(1115,999917878962200774),(1116,117661167190105),(1117,60480052543529),(1118,15168348338),(1119,1139540462392541341),(1120,959366237305086086),(1121,1031423831544316038),(1122,576496489652789273),(1123,1004407183126257827),(1124,1071983720276500646),(1125,66498890031626628634001542),(1126,118761685950599),(1127,1139534415213011092),(1128,139102516641949),(1129,16980287676),(1130,2535494342074613157980039253737478),(1131,9298190461722250543268),(1132,1580821748558430274),(1133,262466865186185465617560240134),(1134,125908175700131),(1135,99516070494248),(1136,139102986444981),(1137,837758600931737658),(1138,567045152502920110435027959940),(1139,954858789118541908),(1140,8412530542063915925548),(1141,1139536614571606189),(1142,1139536614571548845),(1143,139103590383789),(1144,576529479028613149),(1145,47834460618772),(1146,68010047216041584393093256),(1147,139104060186797),(1148,139103590424749),(1149,120960776315028),(1150,140202632290491),(1151,9408708775686597656730),(1152,463926292661215268),(1153,3557064724),(1154,8560320698775009566884),(1155,70377133539387),(1156,842270998262923327),(1157,123157785092159),(1158,8523368657784919367830),(1159,4362444832),(1160,139102516633773),(1161,140200484544671),(1162,855787295844024467),(1163,140202229817494),(1164,1139537714687090857),(1165,9335097462319832539309),(1166,846776247359135892),(1167,1139510223138218132),(1168,1062977070912282820),(1169,139102986444973),(1170,56826413405900393277423750),(1171,102816350781572),(1172,9408852906269581254813),(1173,846779546229489727),(1174,8707705475438841536675),(1175,1148524020670529670),(1176,959370085192925212),(1177,8523364146487770816665),(1178,88521223381056),(1179,139102986444957),(1180,139102516682909),(1181,139102986346653),(1183,815237854418403352),(1184,139103321940125),(1185,140202833780890),(1186,123158724812885),(1187,68010047053911997807755400),(1188,9335025397028340605076),(1189,1139528917520195737),(1190,102815948365981),(1191,9408852908468738891936),(1192,139104060145821),(1193,140203706007647),(1194,140202833797310),(1195,1148522920890466438),(1196,14647012061240600199174),(1197,67074571853850),(1198,810737003167514676),(1199,1062977070777671843),(1200,6899861500321755955334),(1201,139102986403949),(1202,8707908163813708046537),(1203,959382182505381981),(1204,70377133539379),(1205,855787295844180131),(1207,783714856385847430),(1208,968376734759198867),(1209,1139540462862246045),(1210,860289793879400594),(1211,59380540940324),(1212,3959857188),(1213,105563586306076),(1214,138548935139356),(1215,8449581680390569140357),(1216,120960776315076),(1217,207996898847158477818741964804),(1218,140202229817542),(1219,14497276102),(1220,8560320698775009304709),(1221,1040457422299799716),(1222,120960574849172),(1223,139102516707476),(1224,70377133785189),(1225,46732801245209),(1226,56627600588808),(1227,56628070391844),(1228,576529479028744228),(1229,409607),(1230,139652338229271),(1231,68726725025851),(1232,68723839295533),(1233,56629009989673),(1234,1040457422434017446),(1235,32439150157865),(1236,4685796217516437136666802419957808),(1237,67627213692964),(1238,563009333827960868),(1239,8560320698774203957381),(1240,26391299301411),(1241,328785314464317460),(1242,56631426072617),(1243,982944340239705695252302151686),(1244,554661519984136834711439999123),(1245,954846689792385077),(1246,1062976521021759652),(1247,3246955742287815188500),(1248,15168086163),(1249,70373106622496),(1250,3726638666390345908244),(1251,486444290798067748),(1252,486445391383535689),(1253,576496490592313369),(1254,1783483731790102594),(1255,56629211389993),(1256,8449455562006669402260),(1257,1031442526463664221),(1258,119792354467914365227258770563671429005316),(1259,23112492623236861081388212469855953827859022381072),(1260,68726255534148),(1261,869292046472691846),(1262,463924643527991334),(1263,47832916967449),(1264,8154307660125314269316),(1265,3394597273062567346196),(1266,1031448570488528965),(1267,38053735609996665263455195645187104788),(1268,56628070391816),(1269,55528894308372),(1270,193138595101796555179694358532),(1271,434212),(1272,553993337607725076),(1273,31133492661725849324666884),(1274,423386749323591705),(1275,51682885672985),(1276,8781695141208057897161),(1277,554661519984136834711439999108),(1278,567041827846181658170844414086),(1279,139103120826522),(1280,9335025395928627650713),(1281,3557081110),(1282,454892702644117512),(1283,842272647731773588),(1284,1837526927318548546),(1285,67707963425188350933532820),(1286,626465367583514641421160349844),(1287,16980271292),(1288,127007687327907),(1289,396330512446283784),(1290,396364597642297352),(1291,70377133613107),(1292,140202631118886),(1293,14351864145614343290884),(1294,66497856833785376866992273),(1295,576529477954609172),(1296,66497856896837421186056339),(1297,9297974255401676275756),(1298,12913117216198153715734),(1299,837765198806908986),(1300,140204712640700),(1301,3557138473),(1302,123156577034285),(1303,9408884439714182324393),(1304,396364601669238806),(1305,4722929483406507679812),(1306,70377133539373),(1307,8389361709),(1308,1148541614467588283),(1309,4722929483406507679764),(1310,60480052568105),(1311,631417430230437543553942159494),(1312,1026915284315185189),(1313,14610172621787475607558),(1314,123159665344601),(1315,999917878961709203),(1316,454910297178931221),(1317,8389607525),(1318,50583374045204),(1319,50583374045252),(1320,995343352109146132),(1321,8301940138067320078360),(1322,23576378033474275484352518),(1323,9408708775136103604384),(1324,869298093987987519),(1325,56825896815999337094086801),(1326,864780198695960640),(1327,8560320698774942449773),(1328,729666712316706840),(1329,56629010014249),(1330,56825896834004387807895611),(1331,139102516519069),(1332,123155503587413),(1333,1067423488820592732),(1334,1134996176338190460),(1335,869293696008691864),(1336,123156175143044),(1337,3247018815225137192999),(1338,1106009),(1339,842262201163104388),(1340,4161183782),(1341,5704687645),(1342,4161183766),(1343,8412471988114417819676),(1344,990909029164671124),(1345,119688379071340490225369117),(1346,58337570675921678262050950),(1347,1026913082406707240),(1348,549497985189953586),(1349,14647012061240868675590),(1350,14647012061241271173124),(1351,123158725328985),(1352,139651399745625),(1353,123159664853081),(1354,454892702778204165),(1355,41875002483513201614377615823303934085),(1356,51682885672982),(1357,9866284677848356572777258002830889060517451792390),(1358,309517955927918916181304786950),(1359,67701543152012896275398660),(1360,4624944002790145084021426039685124),(1361,454889953663721480),(1362,24741763375112),(1363,1582191370771944179545430825172996),(1364,576520131300401193),(1365,3394597273063909433349),(1366,486445391383207977),(1367,193138594917351632440735694852),(1368,576496490592444457),(1369,999917878961684551),(1370,3246811622151467204625),(1371,15168364722),(1372,9297974263098257735804),(1373,70373106761769),(1374,32439150026777),(1375,576496489183027225),(1376,11275534401),(1377,1148523470847131712),(1378,1148522370127544364),(1379,9408695256084776321049),(1380,46730989215763),(1381,184668477859241989),(1382,14623090145005148777616864096255377412),(1383,328789163828871193),(1384,8389361715),(1385,3726638666390681452564),(1386,56631627399209),(1387,24741763293189),(1388,896264709727658052),(1389,574474002143684487283191914544),(1390,1148522367174934576),(1391,1008892082800304153),(1392,118209580097588),(1393,486444291670253609),(1394,17114603710),(1395,48380189507591),(1396,17114316911),(1397,1148488280971943984),(1398,945853785061040164),(1399,7181475876),(1400,46733204037657),(1401,1148488280971943981),(1402,1783485382601064514),(1404,6051198665896525602885),(1405,14499595752232551202852),(1406,8187830322),(1407,193137990638882247014594248710),(1408,576496490391003161),(1409,48384216424468),(1410,10883876259756947587076),(1411,4722821384369389035561),(1412,35738288988192),(1413,4362412064),(1414,1139514621720625180),(1415,396363501889232916),(1416,6346436636466590490649),(1417,70373106737200),(1418,70373106737193),(1419,3246811622151735681029),(1420,8590581808),(1421,1139514621720789020),(1422,48380659310599),(1423,56629546762275),(1424,8187830331),(1425,1771072098454263242773),(1426,1008905833407086636),(1428,815246651317002387),(1429,59380406231075),(1430,8117414155484147122321),(1431,35737148039193),(1432,396363501016621075),(1433,105564659392553),(1434,148379895266038473137440870713356099567620),(1435,17114710079),(1436,869299194304921649),(1437,9408852908468738793632),(1438,3246811620502199762961),(1439,202684525636100104),(1440,4722929488354310004813),(1441,17614056006668640199082164189648814096),(1442,26391030816776),(1443,69823915650907828718575762),(1444,7859155248048000762003),(1445,69217681669002059599462444),(1446,1062976521022021796),(1447,1062975419295498403),(1448,119686534126683053747281926),(1449,8590819407),(1450,869298635421351964),(1451,576529479968137293),(1452,1008905833206161436),(1453,97315369893996),(1454,1139534415078629557),(1455,8523427179288354660498),(1456,116561655046169),(1457,963822003210068047),(1458,576496489182994449),(1459,3984951634067068723268),(1460,9371423412789482602512),(1461,3984951634067068723273),(1462,1022435876964696212),(1463,3726638666388533878789),(1464,74225424015389),(1465,70126147119328882098208916),(1466,47152018017013026699575312),(1467,4462595634781988683334969405374598),(1468,7859155248048000762009),(1469,59380809375812),(1470,869298092913451057),(1471,110621435338659080094220334),(1472,47832916869145),(1473,1769950940862922756),(1474,56631627194409),(1475,262469585527588075253608267780),(1476,68916889258322026468884680),(1477,76169337240737896247361660),(1478,486445391383642117),(1479,212947450041573385342862540804),(1480,1744450649112204177523799582883844),(1481,7859258841836089974932),(1482,626466878999102131233380147348),(1483,1139536614101516421),(1484,139102718173332),(1485,990910679572963476),(1486,1040457421292904614),(1487,70373106515985),(1489,1031445275444158665),(1490,7859150744447635071034),(1491,16980476117),(1492,70373106491409),(1493,576529479028351012),(1494,6778429485),(1495,17114644705),(1496,328787514561429529),(1497,463918593730748441),(1498,576529478558588973),(1499,16980082845),(1500,11990680904179520684036),(1501,846776247694557221),(1502,25088088728324772628398084),(1503,959382182840967301),(1504,9408303396737841176601),(1505,8191327264451435749417),(1506,990910679707459780),(1507,51682885673030),(1508,70377133596764),(1509,9335011849388772073570),(1510,576529479028727900),(1511,3800425643785501351944),(1512,8590958699),(1513,309508586679029926510362607622),(1514,990909030103941189),(1515,454892702644117542),(1516,122060086157466),(1517,3984951631867844001812),(1518,4722929492203473174596),(1519,59380406329389),(1520,12961311729172318836749695477174288388),(1521,1026915281631420523),(1522,576529479028744260),(1523,68726255288356),(1524,56629211242532),(1525,238718271330000935),(1526,562985691710398505),(1527,8117540287062857719961),(1528,70377133670451),(1529,105011950919728),(1530,16949442013727942050814381737021440006),(1531,118780098020886115820675078),(1532,1785067472380512948697740647538694),(1533,20771236150650897560981258968944918532),(1534,2089338276640546337849174147645449),(1535,193138595286318047908881178633),(1536,27490542444566),(1537,99517815881786),(1538,3800425643785031303190),(1539,463918595274227737),(1540,3247018797630333591560),(1541,26307452958),(1542,70377133662253),(1543,60480052248617),(1544,70375992074249),(1545,139102516682933),(1546,869290396399935622),(1547,3726634162791054057501),(1548,3557007385),(1549,2048716508564178817836828718137350),(1550,70377133662309),(1551,119989614136321549866778630),(1552,14647012061240600272902),(1553,7859128224800969097373),(1554,38690238400125904175669268),(1555,54710461157667316274757780),(1556,463918595274252313),(1557,122060555853971),(1558,1783483732930953282),(1559,954846687443263509),(1560,6936818032816577216652),(1561,9335083942723179487385),(1562,7084364974254185283648),(1563,68726389776420),(1564,1026904286313685016),(1565,954868685662224433),(1566,562985691710332969),(1567,16980082781),(1568,8449455562006669197445),(1569,4612082381929343852569),(1570,1076430686934138928),(1571,1144013822497169554),(1572,71335072956957909446852756),(1573,8560320691625230835845),(1574,68916741670855888258367620),(1575,17114579007),(1576,123158188269693),(1577,262473816583466763872196771846),(1578,463926292795432998),(1579,56523665383615327406030995),(1580,18112780183842587052910271335418241030),(1581,576529479968268380),(1582,130305349165154),(1583,576521232690978833),(1584,70373106737184),(1585,8449581680390569533588),(1586,995343901865427012),(1587,76774906955189633609343124),(1589,999920077649698973),(1590,7010605019008093888666),(1591,119988322805682997972582406),(1592,8117526774614708363421),(1593,11419197076557505627543567713514617830344218427396),(1594,56826413396900891879309452),(1595,3246811620502199779345),(1596,71333560125763489614766213),(1597,8449455562006669320340),(1598,486444290798067732),(1599,8449599694786998206597),(1600,9408708775686597656746),(1601,1040457421158686884),(1602,66497856829281777306730628),(1603,959366238043398301),(1604,47832916992025),(1605,123156577132593),(1606,810740296265924657),(1607,207998410152006948694886785030),(1608,1643063366544856558554850835611652),(1609,6644285478),(1610,396364601669238809),(1611,13503516619794991620135),(1612,8154415749262129758261),(1613,563005484463104005),(1614,139103523274924),(1615,2550341651),(1616,1144013822027341973),(1617,27490341003283),(1618,454892702174330888),(1619,56629009915926),(1620,1017916882429558954),(1621,1031427131153162388),(1622,29140078370836),(1623,571997517122971441599870042246),(1624,13540234422471194910724),(1625,2150128559605231365870299602108422),(1626,70377133785133),(1627,576529477149237289),(1628,70377133416477),(1629,17613853160286055349209494340472193028),(1630,55529297059885),(1631,70377133482061),(1632,3800452665933491224649),(1633,139102516584605),(1634,1338767792904755849467804898082820),(1635,32071134673644622428334747518272798773),(1636,123615100264523036400721926),(1637,309508586310090539787948040198),(1638,2287662005008273268762),(1639,576521228664315913),(1640,4362559533),(1641,1139540462862295213),(1642,121510330073116),(1643,9335119972063175688236),(1644,8449599696438547783828),(1645,116561655931021),(1646,1139529467276206233),(1647,1031445275377049801),(1648,990910679573217413),(1649,139102516633757),(1650,16980353052),(1651,17114521790),(1652,6936754982421794029701),(1653,127007687401635),(1654,1008909132882002052),(1655,17114603583),(1656,972894627433259077),(1657,1148536666665402566),(1658,1148536666665427142),(1659,139103590260893),(1660,887257510472917000),(1661,1040457421158719657),(1663,16979959965),(1664,139654957080604),(1665,1139532215987372060),(1666,8412580083309285474341),(1667,105564391800885),(1668,1139536614571483293),(1669,16980123805),(1670,9334908288042517373082),(1671,8264983617669610840213),(1672,3431490758462818295878),(1673,1026906485336940572),(1674,1582191375003184548196083315113988),(1675,216195324652560401),(1676,1148541614467260566),(1677,139104060137645),(1678,8590467119),(1679,17114710231),(1680,8707894651364685750405),(1681,1148536666665402518),(1682,138553498542145),(1683,9298028311789867204636),(1684,3394597273064513871949),(1685,999920077851025565),(1686,729669461565677652),(1687,64079451742694310860136532),(1688,463906498767298596),(1689,117653650448391),(1690,1139536614571597997),(1691,851279843697311788),(1692,119686534126683053747314694),(1693,1026922973514604573),(1694,576496489451560992),(1695,2535494342074613157970692196769798),(1696,7084364964907732607040),(1697,463042169349179571497212215443),(1698,51682952798215),(1699,7379400247656378327068),(1700,23575750731575332442406921),(1701,1031447472118210706),(1702,47833118367769),(1703,7084364968756828586048),(1704,1008895387510186133),(1705,1008905833676054674),(1706,396364600662204435),(1707,70377133613148),(1708,174237533175279378289090353553955293995014),(1709,1139532212229275676),(1710,68310876587796746245488699),(1711,1139514622123343916),(1712,69218973125754597615673480),(1713,463910896545333273),(1714,9371680162498933497876),(1715,9335083925129450070164),(1716,454917444138770437),(1717,1764762774113387491315339862605828),(1718,139103590375597),(1719,124258908332213),(1720,8449617709186715762834),(1721,24482445096286304323436550),(1722,8153947324870621306953),(1723,125357748953229),(1724,507911),(1725,4722659250933036458001),(1727,61027056500783),(1728,6936791021115491459205),(1729,653654103178505948025053118473),(1730,10256772556582583205911),(1731,124258908332195),(1732,2028404381750012643538557139468292),(1733,56826413392396192471875724),(1734,5704687635),(1735,139102986395821),(1736,2596398516731838206551840551837702),(1737,118478493854389297538990102),(1738,2596457937853723904796238073274374),(1739,1144013822027309205),(1740,55531578957860),(1741,14647012061240264540164),(1742,14647093138680357363716),(1743,549493036313624595),(1744,3247009785483343634437),(1745,2760969),(1746,7971180112830798600502005077164036),(1747,549484237871685667),(1748,1135023665873166361),(1749,815242252061605928),(1750,6973684503757633945628),(1751,7382818883),(1752,8449455562006669271173),(1753,3726638666391285768221),(1754,576529478558523433),(1755,842272647731642501),(1756,1139534963089514666),(1757,10625689396170474094616),(1758,576521232221478957),(1759,3221561351),(1760,328789163828887577),(1762,7248584771),(1763,24483552076567813023670276),(1764,5704687641),(1765,4722929499900054511693),(1766,252568181017997335090298208272),(1767,4362280977),(1768,680091928083734598),(1769,576496490592280593),(1770,98832563738330700483633158),(1771,14499438113597450928132),(1772,4612037335486568833030),(1773,12396788538763093868560),(1774,68723839320105),(1775,1139514622123278364),(1776,842272647731814548),(1777,76170739215812644142317632),(1778,9408974479267310608409),(1779,563005485335814212),(1780,7859128216003466666008),(1781,887299847174111366),(1782,576496489183027217),(1783,6899897530218219479124),(1784,66498890031626627358892166),(1785,64381978345502597952192540),(1786,1008923425392271509),(1787,66498779238551853317988485),(1788,8449451058406706356308),(1789,119988322805682997972639750),(1790,14647012061240600240134),(1791,7181492294),(1792,1008923426667380885),(1793,959369537115160733),(1794,309508586310063513240300888085),(1795,47832917041177),(1796,2069038538597128882140475176304644),(1797,15168430258),(1798,851283137400242204),(1799,6973684503756694421532),(1801,58035376132523315877314708),(1802,1139540462862295221),(1803,255039224581520290294152691716),(1804,48384216309765),(1805,88519276503088),(1806,89070643503128),(1807,119988322805685195720671236),(1808,29140078239749),(1809,46732801318917),(1810,119989023840511191697997830),(1811,3247009808023399145499),(1812,117653650448463),(1813,1148557007630540954),(1814,15168061595),(1815,576529478558908493),(1816,16980025501),(1817,576529477954805805),(1818,139103590326445),(1819,576520130159575087),(1820,17114316955),(1821,1139540460647587933),(1822,1135024762163240983),(1823,499959488934387748),(1824,68726255165476),(1825,309508586679029926511235014662),(1826,64382199792004273633722392),(1827,2596415855447510347547685997969414),(1828,66498779261074249501352076),(1829,23576377979422282990419977),(1830,9408875409972389175474),(1831,2761029),(1832,576529478961635420),(1833,262466865186185467267565993990),(1834,864793391426134080),(1835,7084401007450525270044),(1836,563003834994483250),(1837,8449599696438547423365),(1838,238717171549937702),(1839,22542538645512),(1840,106179065685379636817495466535520273825798),(1841,14794640054826781884422),(1842,125358554259597),(1843,2150128559605231329841502583144454),(1844,2596457944805490093948872853520409),(1845,4722929492203473174564),(1846,2150145891370613264436328992391172),(1847,1427417854162358279130165917845570188927352836),(1848,25994524766561119477415952),(1849,7859159751647359688861),(1850,2596341567560357974424310780231704),(1851,1582191376817016103071231919652870),(1852,544751954856225219438200324230),(1853,576529478558588964),(1854,2596450510213488192523386717904902),(1855,982954919705794484847643869190),(1856,8389607532),(1857,396333811585196052),(1858,12818202646),(1859,6936791021114887446661),(1860,8449410519962142138407),(1861,7859159740101682217108),(1862,139102986444987),(1863,2596457939969786815487057082761220),(1864,56826413392396192471679109),(1865,3246987285079943028753),(1866,68723839295529),(1867,139102718173205),(1868,88859811161225495891468322),(1869,70377133269037),(1870,316945293378692889575231258630),(1871,316936226508832760549842583576),(1872,2596457939969786815487057418625030),(1873,21270183444232493592496997620139474948),(1874,21270183444232493592496997620743741446),(1875,14430150791),(1876,1835143),(1877,22542538801169),(1879,9999654962),(1880,626466878703895658916564205700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc41038b710ed5 0x12a103c04900f2 0x81c39683ab0782 0x3400980790e62) (w 0x1cb2025c049002a 0xedc471876b010a 0x12c3a483a10772 0x5400680130092)) (q (w 0x1ca42af86b68093 0x1d7400a800d0026 0x239a024c0491d52 0x26c04c80491d4e) (w 0xaf4040404b8126 0x152c0f68e031c92 0x23fa103c093001a 0x300c1f182bd9c72))) (q (q (w 0x26c04c8093144e 0x2ecc39c4463801a 0x541b7836d1c3a 0x387467789de8d6f) (w 0xcc400a8ea906de 0x118c3a8c04b0eba 0x32d439e44638ede 0x137c31b8463076a)) (q (w 0xdbc70e813114ea 0x118e025875d002a 0x19642aa853511b1 0x1cb4326886b181a) (w 0xed41db88e30e7a 0x5400680130742 0x1ca23b3c74d0eaa 0x5400680130ea2)))) (q (q (q (w 0x60e0c181508ea3 0x18f45ff82df0b71 0x68c35b8265194e 0x32ac06a8bf5029e) (w 0x29d43a687550076 0x541b78e1d0262 0xdb439c804b0eba 0x53c0d18bfc8d6f)) (q (w 0x1d343aa803b17ea 0x30020d1c13114ea 0x35c07188890666 0x1adc3b28c1d0346) (w 0x17f438d836d0e72 0x4c32c86570a6a 0x1d343aa803b001a 0x541b78e1d0262))) (q (q (w 0x1d44513804b0eba 0x1cb404c80930136 0x68e0068013002a 0x15541ee86e50e31) (w 0x277c1b481ab05b6 0x4c43a881a30c72 0x1d7400a836f1c3a 0x68e3a484630096)) (q (w 0x289c10387150edd 0xdbc70e84630ece 0x239c0d18749002a 0x24c04d80990092) (w 0x313c39441a39d52 0x154c0d1833113be 0x3874006801308c6 0x1d7400a874906de))))) (q (q (q (q (w 0x2d743b541a38096 0x239c75487490346 0x24c04d80990092 0x81e1d686648347) (w 0x6bc3b744638a92 0x1c24709837b04ee 0x1ade0a283f1002a 0x29c709829b0e79)) (q (w 0xfdc18282d301aa 0x7341fd814d02a2 0x5400986b70e5a 0x5141f8874d0076) (w 0x3460184630ed6 0x1d740988d4d144e 0x12447381a30096 0x3aa4049809b0132))) (q (q (w 0xbd414d40a794ea 0xea4182873d10fe 0x289c231876b014e 0x1d3401d81311a9a) (w 0x26402488e71d52 0x12c3ae80930136 0x23ea025ca750346 0x1cc40888ea90a2a)) (q (w 0x26402488e70096 0x3aa429e80930136 0x26c04c804911ce 0x318452e40498126) (w 0x3540af81c303e6 0x2af439883470a2a 0x5400680470026 0x1d041948ea9008a)))) (q (q (q (w 0x11c4a3404b8092 0x24a439440a7808a 0x29c70e8d4d0e92 0x12c39688cd0eba) (w 0x34009801511c6 0x2b94394404b9d52 0x38743ae8c89079a 0x1d0475485150a0e)) (q (w 0x3400980150092 0xa6e06a88988347 0x1243a081a30096 0x54006801311c6) (w 0x68e06a888c8097 0x1d9438d88f90ed5 0x1ce444d89a71d46 0x372470c873106e6))) (q (q (w 0x1d043a687550076 0x1d644718a750092 0x54009800d0096 0x118e0cf83f68097) (w 0x226435bc0ab14fa 0x1d5401d83cf12f2 0x238c02487410e9a 0x1b9600a800d0026)) (q (w 0x12e372804b0e91 0x239c398851511e9 0x11402380f301ca 0x35404d80990126) (w 0x11e28a80a6808b 0x7b406a854b1069 0xd1c022872d074a 0x3aa402487410652)))))) (q (q (q (q (q (w 0x1d240068013002a 0x32fc4e640a78096 0x1d54758876b17a2 0x4c00687590e9a) (w 0x31bc3b2871b002a 0xdcc39c889b1146 0x37246c6873114a6 0x85402280a70eb2)) (q (w 0x4c1a3834501aa 0x1d3401d8015001a 0x1243a083291d52 0x125431840458e92) (w 0x1b965378404814f 0x1cc428a85231285 0x26453d88e701ca 0x35439480930136))) (q (q (w 0x4c00a872d068e 0x1243a08329001a 0x79c1bb45239d52 0x114754852307e2) (w 0xebc41a47518092 0x1cc402388e68ebb 0xec3b581af1d1e 0x264049874d0eaa)) (q (w 0x1cf445187390136 0x1d443ae89410652 0xd1406a80250e52 0x1142918541068e) (w 0x1243a083290096 0x5400680131d52 0x11633b876a8077 0x19941fe8ae50ec1)))) (q (q (q (w 0x1dbc01d867d0e92 0x11c29f8a70808f 0x3600a800d0026 0x4e19c83a111fd) (w 0x3601d800d0089 0x175200ac3e30cdd 0x16c4220403b8b62 0x11e2d885d2808b)) (q (w 0x2182024c5b10885 0x16fc430404b8b12 0x2662e088608127 0x218204dc5c510c1) (w 0x172443044418b86 0x148e2e588608887 0x21822c4c5cf10c1 0x163443045bf8b9a))) (q (q (w 0x170630d88608b1b 0x218221ec43d10c1 0x9bc430426d84da 0x9c6138886084df) (w 0x21822e1c90d10c1 0x26a443045c5934a 0x172e4c588608b93 0x21822e6ca1110c1)) (q (w 0x28bc43045a98b52 0x174e30f88608b9f 0x21822eacadb10c1 0x2484430461b969a) (w 0x1cc64fc88608c3f 0x21822c9c59310c1 0x2e74430473996be 0x8f611e88608e7b))))) (q (q (q (q (w 0x9d23a0cceb10c1 0x24cc43042758b62 0x1d3667d88608e93 0x21823a8c8c910c1) (w 0x320c43042098412 0x1d7665788608eab 0x116a3b0c91910c1 0x2d1c430445b8b62)) (q (w 0x1d9e2d88e4c8ecb 0x2182241c5b10905 0x16c4174476b937a 0x16c62d88bae85d3) (w 0x13aa00cc00d0031 0x88463941418282 0x25a432e8345152a 0x13ae60e8041176a))) (q (q (w 0x2c0473083d10b8d 0xcac1a2821d068e 0x1d1632687448b8f 0x53a17ac2f50b8d) (w 0x171e59e805b154e 0x271a3b7c437163d 0x37470f4835844e 0x27bc4468a83045e)) (q (w 0x223e71c839a90c3 0x239204fc00d013d 0x341f048c9801a 0x2336006892487c3) (w 0x24ba44fc00d113d 0x344ab48d9801a 0x4ee006813a91c7 0x2782472c00d1509)))) (q (q (q (w 0x3449348e7801a 0x23fe006896091eb 0x29da486c00d13b5 0x3451f4919801a) (w 0x24960068c149243 0x230218bc00d062d 0x340ee48c1801a 0x249e00689fc83bb)) (q (w 0x232a3aec00d0eb9 0x346f848cb801a 0x24be0068b769253 0x1bc2499c00d198d) (w 0x346f546f1801a 0x2506006896e927b 0x6621efc00d07bd 0x344614199801a))) (q (q (w 0x250e0068e789187 0x159a163c00d058d 0x8c44bb400d801a 0xc7e18f80648acf) (w 0x251e59880f50afd 0x34e24abc491196d 0xf544b0cd591842 0x25b66288bed07ae)) (q (w 0x25be1f183a7041d 0x2aa4c5ccf70f45 0x29ec4c540ab88c6 0xecc4a84463909e) (w 0x29ec72385e70f46 0x21c40d0884f00f2 0x25463af830707f6 0x25e407a821d1111))))))) (q (q (q (q (q (q (w 0x17fc4a888051132 0x68453d8e470bda 0xc1c4388d8d07f6 0x20a442184630fae) (w 0x118e42780790ebe 0x20a4421890b0d6d 0x23fc1cb46b78ebe 0x287449788e302d2)) (q (w 0x39d247fc94d1aa2 0x27a497c3fb0446 0x8340b489518142 0x173c4858d1d1a1a) (w 0x5e449787bf0b7e 0xf34025875f1086 0x21c418383fb0342 0x262c53d87a29317))) (q (q (w 0x18ca4c5c86500f2 0x286c2f386bf1b76 0x3cc10a821d0ed6 0xd1c1a287bf01ea) (w 0x6844c583271146 0x20a443883fb1b1a 0x1afe18380790ebe 0x33b240dc3cd1035)) (q (w 0xc0c72e498b867e 0x1e8c49a8272934b 0xfc448180d501e6 0x26a64bc8804926b) (w 0x218c4278787126a 0x217c47c87d6926b 0x218c49a822b0446 0x24d41b987be926b)))) (q (q (q (w 0x372442749358f0e 0xf841cc4935926a 0x1afc33e8462937b 0x213c67b87d70cfa) (w 0x183467f886288c7 0x24d440b886308c6 0x118e42780f30f46 0x1e8c35fc5470cc1)) (q (w 0x218c231884f01e6 0x15f45e54463911a 0x2bcc3eb860910be 0x19f444680d510ca) (w 0x37473b49358bce 0x2a7a4edc307111a 0x73c4ed49e181ba 0x276e3af88291086))) (q (q (w 0x20a44218be10419 0x21dc5e749f98ebe 0x30cc4a5883710ae 0x74405280ad0f0e) (w 0xecc40283d113f2 0x8744ed87a3117e 0xfec0d089ef045e 0x2eb4183887110be)) (q (w 0xf4455048778cfa 0xf4c0e383f69297 0x5ec6668a9e93b7 0x2ea41fa83f705fa) (w 0x16e20bdc9db004a 0x2a7c3088201040a 0x5ec1e683d10cde 0x25e4432802501ba))))) (q (q (q (q (w 0x2ea4402832b1132 0x21dc3eb417b8cfa 0x19820bdc17b1a36 0x346c3eb48778a9e) (w 0x276c1fd8805060e 0x21dc3d1817b038e 0x21920bdc67d126a 0x179c48887d715e6)) (q (w 0xe6243bc67d174e 0xd1249ac98b1232 0x3bc5d489db1296 0x217c44c8d9101ba) (w 0x19f43af88291086 0x8744f040ef8656 0xd1444c83d1045e 0xcac5d4887113b6))) (q (q (w 0x201407787610fae 0x3be0bd867d10ee 0xcac1a286b71131 0x1e8c671867d100a) (w 0x3be231886301de 0xcbc052801d153d 0xa1c16d81a1065a 0x34f445189a5069a)) (q (w 0x20120bdc22310e2 0x258235bc32b1222 0x342440287a305f2 0x20a4421854319a6) (w 0x8ac42f86090ebe 0xfec0d086b7068a 0x322c0bd87d71576 0x218c07787bf0cfa)))) (q (q (q (w 0x24e43d140ef88c6 0x150c491881682f7 0x1ade231886301de 0x54c0a781cb13d9) (w 0x1bc628b86f090ef 0x158c71589750ce1 0x205c74689a88ac7 0x248e3eb82230a86)) (q (w 0x252e21281a3131d 0x1e1c44680e502f5 0x23642b2809e82f7 0x20c0ee831f0acb) (w 0x205c43289390b26 0x355424988888107 0x20c21a8dff089a 0x142c207842b10ae))) (q (q (w 0x87444680d5131e 0x20a44218345045e 0x126c41b85430ebe 0x18344a5832902f6) (w 0x205c49187bf0fae 0x219474685628107 0x13c443a8a011166 0x12a42a1817b0106)) (q (w 0x150c33088170c1a 0x218c23180ef0d6e 0x3be1b687ee8107 0x109428e417b8106) (w 0x23042a188cb09a6 0x20c3f786430b16 0x2b7c1fd431f90c6 0xc1c5cc811708c7)))))) (q (q (q (q (q (w 0x241448d851d0fae 0x19f443180830fde 0x1e1c03c884f063e 0x126e59787a2863f) (w 0x19a41e183c50fae 0x142e43180830fde 0x150c28585a11301 0x147403c884f10c6)) (q (w 0x205c3c3831f0ba2 0x20c3f7825102f6 0xbf41ea83f8863f 0x39cc19e8d708a3b) (w 0x45c1e288ad141a 0x337c47687d70936 0x218c128831f0a86 0x1e442780830fde))) (q (q (w 0xc7e0bd88170f0e 0x354c2b1c16b1909 0x33444028e03049e 0x1fbc08b854f078a) (w 0x1e442788630106 0xaac0bd88170f0e 0x19f43c3830708c6 0x2a6a231c17b102e)) (q (w 0xf342858dd30bce 0x7fc11e896b0a86 0x20a44218a071c02 0x1e442782770ebe) (w 0x9241e1867d0f0e 0x1fbc43184630fae 0x205c18f885f0106 0x242c4e5431f82f6)))) (q (q (q (w 0x1e1c3d1831f0a17 0xc7e0bd88170cfa 0x153c594809714e1 0x92418f8117190e) (w 0x213c23187d70786 0x20c3f7878700f2 0x25e0bd881710c6 0x25c04183710fdd)) (q (w 0x218c1d68c9c812f 0x163c15580830fde 0x20120bdccd1100a 0xce455b431f99a2) (w 0xeb45078d6e88c7 0x12c66888050d6f 0x5ec42f80830fde 0x30fc526487590c6))) (q (q (w 0x34c410a835b01aa 0x1efc43a884f10ae 0x218c1d68339012e 0x1fba476c0830fde) (w 0x3102231c08308c6 0x854698491b821a 0x246c53880fd06b6 0xeb447684630b16)) (q (w 0x218c04187ef0672 0x1e43c3817b10be 0x25c3df8875109e 0x12c324431f863e) (w 0x1efc4858aba88c7 0x2aea43ac67d012e 0x150c5ca48ed8cfa 0x25c0a28ac09247))))) (q (q (q (q (w 0x29c4255892292c3 0x44448d835b048e 0xce41d689610f0e 0x20c3f7831f10ea) (w 0x5ee0bd885f10c6 0x13a40e38a4513ad 0x149c29483f91af6 0x25ac1ce83cd11ce)) (q (w 0x55458988050542 0x3f43d18a710676 0x1efc06a8109021a 0x1fbc1e18c8b0cfa) (w 0x1e1c04b88630106 0x5ec3eb884f00f2 0xf5c1b186a482ab 0x2540fd8b090142))) (q (q (w 0xfc43af88430386 0x37541fc409584c6 0x50c518892b0872 0x215c04a815f024e) (w 0x19f4222875f1086 0xa041318be90672 0x854143804d0f0e 0xf0c6458155140e)) (q (w 0x5ec3eb884f00f2 0x1efc43180830fde 0x4f204ac7a3012e 0x151c47f413d887a) (w 0x29c409e8a45012a 0x281c10a825517d2 0x219404b87bf0672 0x247442780790f0e)))) (q (q (q (w 0x5ec3eb83c302aa 0x25604187ef10c6 0x2540fdcb131009 0x25604b8c8b0cfa) (w 0x29c20fdc67d03f5 0x3604503815d18ae 0x218c1e1894d1a1e 0x57604187ef0672)) (q (w 0xd8c352817112a1 0x8541408be904c6 0x1d7c42180fd140e 0x218c1e1892b07ae) (w 0x5c604187ef0672 0x29c218fc2551d0d 0xa7c0b8831f12d6 0xce41fa83cd072e))) (q (q (w 0x13c4288885710ea 0x1e1c33e8c8b012a 0x25c3df884f00f2 0x218c0bd87d70786) (w 0x25622280830fde 0x218c3eb83c311a5 0x5ec0b8c0830fde 0x19f45894095812a)) (q (w 0x21d604b8c8b0d4b 0x179c5248c651c29 0x85420a89c715a6 0x1fbc6558a0710be) (w 0x5ec3eb88630106 0x23fe04a8945106e 0x213c47f815b02a9 0xfe20aac875100a)))))))) (q (q (q (q (q (q (q (w 0x1e8c44983d7038e 0x31340ae82870502 0x85453880bf0956 0x4445bc891d1956) (w 0x201419c831f02aa 0x20dc414884310ea 0x322c33e87bf012a 0x1fbc0bd87d70786)) (q (w 0x25604b88630106 0x1e1c03c8171109d 0x205a04ac17b012a 0x1fbc43180951826) (w 0x238443141558106 0x25440b80830fde 0x5c61b7881682bb 0x5ee04187ef012a))) (q (q (w 0x205c1dc8a2910c9 0x218c04187ef012a 0x21d625f8bbd079a 0x210c3d180e7167a) (w 0x213c534815d0a5a 0x1efc0bd878702aa 0x218c2a3801b012e 0x151c08e489382ba)) (q (w 0xee44498a71123a 0x20c3f78095102e 0x5ec0ae815510c6 0x151c43148938fae) (w 0x394c14048ff82ba 0x2cf47418aef04f6 0x39c4e2841b083a 0x2c9447f87a31247)))) (q (q (q (w 0x1d7c4148843042a 0x213c53480830fde 0x1efc0bd878702aa 0x24ae44980bf012e) (w 0x185444482d90bc9 0x86c59a86f7153e 0x210c4918b6f0986 0x3a0c59e875f1052)) (q (w 0x12fc31d863f13e2 0xb6447c885e85b3 0x2ca41ad87a301aa 0x224c05f833d1256) (w 0x25440b83b90fae 0x14b443180830fde 0x5544278a6902ba 0x25c3df817b0f0e))) (q (q (w 0x2cf438688748107 0xc0c47f87a301ce 0x5ec3c38a690106 0x1efc421815d0a5a) (w 0x20e0aa884f012e 0x2563b281050eb9 0x25e19d833d14e1 0x243415c81691285)) (q (w 0x131c269415591ca 0x1f5a0aec42516e6 0x121c32e417b945a 0xb5c43082b30046) (w 0x1a74135808705ee 0x3040058a1b0daa 0x17f442188290ebe 0x8741a380830cee))))) (q (q (q (q (w 0x27bc13b8329045e 0x18cc1848e168047 0x3a3c32e847b0d52 0x218432580c11112) (w 0x17f433b8e81068e 0x29e4133832906ce 0x5ec01189ef045e 0x20a43af836714f2)) (q (w 0xca404187d71086 0x18bc6b983fa8047 0x1d7c3378dd90c22 0x20c33b88431052) (w 0xc1c1eb83d510ca 0x20c0a285fd079a 0xb661b9881682f7 0x28ac3df802302f6))) (q (q (w 0x8c4720417b8fae 0x1944307876a85ef 0xbdc42f8a2b0f7e 0x1132184c0830fae) (w 0x215c66f8837151e 0x6ac1b485b509ca 0xf742968629034e 0x21ec32e847f08f6)) (q (w 0x192c4328889035e 0x3a043a286350c6e 0x213c34886e10612 0x2a2c10a822f043a) (w 0x217c4f7818b0082 0x28ac33b87bf05ee 0x194442188290ebe 0x1f5c2fe80230652)))) (q (q (q (w 0x8e0bd87870106 0x1fba0bdc64d1495 0x7ea0d7c02306de 0xaba0fdc7d705fe) (w 0xe5c05182951776 0x21fc1e683d7041a 0xce41d58ab11a7a 0x205c69282ff03f6)) (q (w 0x210c3af8179035e 0x5143eb80830ca2 0x28e01187ef0f7e 0x349469f85351c65) (w 0x194442188290ebe 0x5c43df87d70106 0x8c3f780a30f46 0x20141d088168147))) (q (q (w 0x6be1e685e282e3 0x8c3f783710145 0x7ee1988e588147 0x32d2106c5d1135d) (w 0x19d2184c64d0cee 0xf8c463871505d2 0x28dc3eb44878742 0x213c08487a30a66)) (q (w 0x1fbc05180830222 0x5c41ad40a38046 0x213c08e8079010a 0x28c3c38083120a) (w 0x5e419d8011002e 0x5c62c580230fde 0x20145888487102d 0x148c74088650c9a)))))) (q (q (q (q (q (w 0x28c3c381710ba2 0x8c3f786770bfa 0x36d20b8c7d70106 0x14cc6ce44878cee) (w 0x197465c8a830052 0x195c31a85970b32 0x5c442f84c38cee 0x1f5c2fe88431052)) (q (w 0x2b220b8c4450106 0x222440b801302c2 0xa423f884f1b52 0x165c2cc865d1c06) (w 0x18d4326864b100a 0x20a43af865710ca 0x28c3c386511086 0x19dc0ff87d70bfa))) (q (q (w 0x131e04180230fde 0x1e4272c36d102d 0x162c48285b5909e 0x28c3c384c710be) (w 0x5c43d180230fde 0x5c426387a28bcb 0x131c2e8885e898f 0x1e445744c78bca)) (q (w 0x1a022f2c3030cee 0x36945c1812b037a 0x125c3828703136e 0x18520dec70d015a) (w 0x534043808b0256 0x35458781bd159a 0x1c340ff875f06b6 0x19dc2fe862b196e)))) (q (q (q (w 0x22b442785030606 0x1f5c2f28817076e 0x1e8c41488430106 0x1e1c01187ef0676) (w 0x5c426387bf0146 0x121c3df408b888a 0x5c66a58d5310be 0x5c04187d70116)) (q (w 0x2012045c0230fde 0x20c70181bd910a 0x3544f689b2898f 0x1e440b83b706b6) (w 0x210c41484c7109e 0xb745678225042a 0x17f4315805b050a 0x1e1c65b84950606))) (q (q (w 0x8c3f786770146 0x31230ac0830fae 0x59c0bf81870252 0xacc44486390c6e) (w 0x1e8c51a865717a2 0x124c36e82950c2a 0x18ac12f82dd092a 0x89442f8285196e)) (q (w 0xc0c5678215044e 0x210c414875f00b6 0x1f5c2fe80a30f0e 0xcec0ff80830cee) (w 0x1392094c0230fde 0x28c3c381790936 0x1fbc09487bf0fae 0x131c2da417f8046))))) (q (q (q (q (w 0x1efc6a9817f0f46 0x5c04588370252 0x1f5c2fe80a30f0e 0x20c01187ef0cee) (w 0x205c1db835a8117 0x1fbc051878700f2 0x268440b41298046 0x22b470183b7100a)) (q (w 0x1fbc3eb8129109e 0x6f2094c0830046 0x2d64094817f8672 0x19dc3eb85fd0f46) (w 0x22c04180230fde 0x1f5c2fe817e8253 0x20c01187ef0cee 0x19dc74d87d682ff))) (q (q (w 0x38041ad41878106 0x28d41d08533109e 0x61c4028dd9102e 0x19dc42188290ebe) (w 0x5fc04580230fde 0x4a63eb80830252 0x5c20bfce810105 0x21943d1801302d6)) (q (w 0x18dc3268c43100a 0x20c3eb85fd02fe 0x8c3f785030252 0x28c3c38079102e) (w 0x107c727849682e3 0x14b432e417f88f2 0x109425584d3030f 0x17f4243885f1a96)))) (q (q (q (w 0x22c0b8884f1c02 0x1f5c1818acf106e 0x28c3c38129042a 0x20c01187ef0cee) (w 0xd5443241bd8f7e 0x20c328836d102e 0x93c0b8884f0116 0x1fbc09481bd04a2)) (q (w 0x126c3c3408b8046 0x139404587d70146 0x8e01187ef037a 0x26dc14280550d1d) (w 0x1944692850a8117 0xfda051c0830f46 0x281c700896b079a 0x2b7c3288d250752))) (q (q (w 0x213c01182490106 0x195a051c0a300f2 0x3941a386390bde 0x2a4c4e98a8e8253) (w 0x20c0a2814d143e 0x14d40d38bd282e3 0x5c450f83fb07ee 0x20a4421812910be)) (q (w 0x28c3f780e50ebe 0x19446928adf0f46 0x28e03c884f0106 0x22141e885fb02cd) (w 0x20a43af8ccb1602 0x34945e88dcf1086 0x282a094c0830ca2 0x37d4538842b0a8a))))))) (q (q (q (q (q (q (w 0x4a4402894d1372 0x213c0a283f10046 0x37d4269412980f2 0x16ac321858b0a8a) (w 0x8c12684250ba2 0x201419385dc82e3 0x1fbc7018c231216 0x20a412681710252)) (q (w 0x213c01180831086 0x4a6051817900f2 0x201404b807f14c9 0x20c1e08e031846) (w 0x314c4ec41718046 0x2f4452582210c6a 0x5c43f78e410082 0x213c421875f106e))) (q (q (w 0x20c3288d2500f2 0x6f6094885f0146 0x104275847f1305 0x8d411086350b2e) (w 0x17d403c8e410cae 0xd540b887ee86ab 0x20a43af81bd088a 0x349403c884f1086)) (q (w 0x217c05180830ca2 0x27ec01141718252 0x6f47348804837b 0x5c4124824b0fde) (w 0x28c0bc812910be 0x51403c884f1a4a 0x20c32888431052 0x39f2051c3f10046)))) (q (q (q (w 0x34941b887ef1216 0x1e1c42188290ebe 0x201432686510146 0x2ac1b341298106) (w 0x2ae19489ef068e 0x5c605183710f0d 0x6f62fa8c1f1755 0x1fc6748d8b1281)) (q (w 0x287447185e314e2 0x1e8c4a683af1aa2 0x20c32e88f10a5a 0x8e223cc84f0046) (w 0x27bc07a84b71b4e 0xaac3298329111a 0x16a224dc0230106 0x293c207842113ba))) (q (q (w 0xd1444482010272 0x19644b480f50c6a 0x1bac0518023143e 0x27340de885f0d62) (w 0x36344218bd1197e 0x20c33d81710fde 0x179c24d875f1052 0x6f442f824d08f2)) (q (w 0x2f4465f89cd0d92 0x210c414875f1b1a 0x19ec09482770046 0x28c3c388650106) (w 0x5c642781710fde 0x11e632b8639068d 0x20a43af8dd90f45 0x65224dc0831086))))) (q (q (q (q (w 0x1514263cb2d119a 0x25344c58a7102d6 0x27a272c023075e 0x2a5c0eb8d8b0636) (w 0x1394125806100fe 0x5c424d810b075e 0x194405187870252 0xb64051c0230106)) (q (w 0x24940c6829c8253 0x38141a341718776 0x20a4198836d0fde 0x205c0bc80831086) (w 0x4a609487870146 0x37da0c6c16b1d15 0xb66538829d8a8a 0x4ec4278df5031a))) (q (q (w 0x253440b83bb0632 0x126e04186770046 0x5ac0c48e9114e1 0x25341dd892507be) (w 0x126c3f741898046 0x4a4402818906da 0x1e1a094c0a3102e 0xdcc09487a31832)) (q (w 0x205c07780a3102e 0xc4c04f40a38146 0xf8434940ef8636 0x5f2094c02300fa) (w 0x62604188431052 0x275406d84bb17f5 0x195429680050386 0xdfc2fa8c9b1656)))) (q (q (q (w 0xc4e326867716ae 0x279a0b8c40302e1 0x2d640b880050a5a 0xdfc05187bf01aa) (w 0x21453487a30c9a 0x8c0418677109e 0xf7e674802282e3 0x25c1ef85931249)) (q (w 0x2c94025817113a2 0x1e1c534831310be 0xaac42188290ebe 0x8c0c48817076a) (w 0x28c3df80850f46 0xdbc0418677109e 0x59a0b8c189102e 0x190430984b7156a))) (q (q (w 0x368409589f30b72 0x6d443581c306d2 0x29a400282650662 0x210c3af836f0f0e) (w 0x1efc3268b5706fe 0x213c29686770146 0x1540b343138106 0xa121efc0a30f7e)) (q (w 0x21ac2f583df1ca6 0x1e1c32a8265036a 0x62440b836f0626 0x1d7c33b817116ae) (w 0x28c3df88431052 0x5c6041864d109e 0x1d7c0c4c32b1d49 0x28c3df88431052)))))) (q (q (q (q (q (w 0x5c43f78083109e 0x5c643280830cee 0xb2c03f898b0251 0x1bfa094c0230746) (w 0x8c0b88805057e 0xade15b88e48627 0x1fc1d182c71861 0xc4c0118033056e)) (q (w 0xf8c4b585e314e2 0x201443280230746 0x243463a403382e2 0xade1d181d9124a) (w 0xb1e1d188e50585 0xb1c15b82bb14ad 0x178c538807f0066 0x21941d183e312d6))) (q (q (w 0xaee0b888050046 0x5a400981230fdd 0x2294094809f02aa 0xcc163829f0576) (w 0x213c2f18a7100fe 0xf8c4b583f10106 0x201443280230746 0x293442b403382e2)) (q (w 0x20c2998865001a 0xcc3d1884f01e6 0x21940b98012801b 0x8c4868171100a) (w 0x4a400687ee8253 0x2014011829f063a 0x14044df400d82e2 0xb2c3058429106e)))) (q (q (q (w 0x28c3df86510072 0x8c0b888050746 0x213c0798083001a 0x264a094c0330f46) (w 0x2d40588129042a 0x1e1c08f891303f2 0xf8c52b81c303ba 0x8c14f884f10ca)) (q (w 0x1fbc0068171100a 0x38e4009400d8066 0x201443283e3001a 0x8c1d1888f02e2) (w 0x5c4402886507c6 0x326c7288888801b 0x24d2019c5f51656 0xe8c1f1896b001a))) (q (q (w 0x5c440288650046 0x20a43af8dd8801b 0x3440b80831086 0x3a7c07a8cba8163) (w 0x287c6c68cbf17a2 0x20a43af8cab0fde 0x322c0418c511086 0x25346a880a30f7e)) (q (w 0x5c440280b10f46 0x205c03c87870046 0x18a05ac84f001a 0xcc05f8a7100fe) (w 0x103c20a841b106e 0x18d42cc8597042a 0x210c414875f0caa 0x354462880a30f7e))))) (q (q (q (q (w 0x8c0b88805129a 0x3440b80790f0e 0x217c04185f5109e 0xce05887a3016a) (w 0x29c403f8e1b0335 0x354450e88e30bc6 0x14cc3d1894d075e 0x219401180330a5a)) (q (w 0x20c6288171100a 0x1e43c380a31916 0x36427800d102e 0x256463780f51b35) (w 0x32fc5e88cb28067 0xb62058cd8d13de 0x70c4a683af0bc6 0x2aec1fd8805079a))) (q (q (w 0x322c00680231d2a 0x1efc041896d0f46 0x20a43af83f10146 0xa7427240b59086) (w 0x47e0068023075e 0x2014701825509c9 0x37643d181171626 0x20a43af80b50fde)) (q (w 0x3401180831086 0x196205ac0a31916 0x17ec2f586010df6 0x210c414875f0cae) (w 0x28c3df864d0966 0x26a094c00d0106 0xadc08f41558866 0x37d4272807f04b2)))) (q (q (q (w 0x47e0068023129a 0x5c62fa822b1755 0x217c08f86010f45 0x1d7c094880502e2) (w 0x1efc04188431052 0x47e05a88170146 0x2c94269840f17cd 0x2d242558105042a)) (q (w 0x3401182ab0106 0x2192094c11f0fde 0xed453882a10e2a 0x205c08f87ef0046) (w 0x36da094c129016a 0x17d473541738232 0x281c10a8b2503bb 0x4a429680830556))) (q (q (w 0x3408f87ef02e6 0xa8447341f98046 0x5cc09481f91c02 0x2d440b8023076a) (w 0x4a608f87ef001a 0x59c2128a8f1679 0x217c0da886b169e 0x179c2fa85fb0bd6)) (q (w 0x1e8c3c382430cae 0x35408b81111c02 0x47c3f7800d0046 0x201432680a30f7e) (w 0x29aa051c0830252 0x10ac54085ad0a5a 0x292c42f41678c8a 0x19341ad809702ce))))))))) (q (q (q (q (q (q (q (q (w 0xed40518129100a 0x3405a88170046 0x25e041811f0fde 0x103c25589670ca9) (w 0x2c945f38a710bea 0x247404b821504aa 0x4a4402864d0146 0x205c08f87ef076a)) (q (w 0x8c1558083016a 0x360418677001a 0x8e21285171191 0x20e4a684a91251) (w 0x25e245848f0b6d 0x253a051c4f91981 0x9411c40b58a92 0x212a08fc88d068a))) (q (q (w 0x25a094c00d0b62 0x5c204bc4dd0c76 0x2ee421141718cf6 0x141402d845083f3) (w 0x21240f980b4853b 0x210433e86771022 0xda45f58b18816b 0x13a409380b50652)) (q (w 0x2d642084a70abe 0x13fc006883f1096 0xa743c084f109f2 0x7e215bc4890916) (w 0x12941a2822b0432 0x145405a84dd0c7e 0x122c259884b001a 0x208c2378753091a)))) (q (q (q (w 0x34640938a7c816b 0x344258955079a 0x14c05a883f1c52 0x1e0415b8451089a) (w 0x2d62458489053a 0x103c20a85a91089 0x122c24484ff089a 0xade126876a83f3)) (q (w 0x233c22684f91081 0x22644bc80d50b2a 0x21242a48cd30ffe 0x20fc15b88450bea) (w 0x179c18387d103f2 0x122433e8b531632 0x2d43dc81290916 0x152433341f9801a))) (q (q (w 0x17d43e88849077a 0x221c42442bb8bf2 0x211415b87d10bfa 0x19dc5a942bb8576) (w 0x221c16cc849058f 0x2d43dc81290576 0xaee0fc8811001a 0x1ffc1b98abd0f01)) (q (w 0x1524332879d074e 0x2d4c33b88491272 0x2d43dc82bb0bce 0xaee0fc8811001a) (w 0x22644258a390ffd 0x3424680ed16c6 0x20fc27f81f91022 0xdcc3c042bb8576))))) (q (q (q (q (w 0x1ee40fc88110576 0x10f404d40b5816a 0xaee29f800c83f3 0x20c441f811b0019) (w 0x13c4714411b816a 0x227c29f89211676 0x3408d884b0b26 0xc4e09480b51062)) (q (w 0x321efc5130019 0x152400641ed83da 0x100e28a800c87c3 0x3224dc54d0019) (w 0x79c00641eb83d6 0x13962a5800c83cf 0x32275c55f0019 0x157400645018ab6))) (q (q (w 0x144e2b0800c8a17 0x3228ac56b0019 0x146400644998932 0x1436286800c8a33) (w 0x32287c50f0019 0x15b400645078a0e 0x7ce0f9800c8a7f 0x3229ec53d0019)) (q (w 0x156400645418a82 0x7860f0800c8a93 0x320edc1db0019 0x7c400641f583ea) (w 0x152e2bc800c83e3 0x322a6c56f0019 0x15d400645598ae6 0x15762b8800c8ab7)))) (q (q (q (w 0x340a006c5770019 0x1514695455f87c2 0x4f6288813c8ac3 0x2f022b5c3f11265) (w 0xb4c71b456d89f6 0x130e2fa84c28adf 0x3652058c67b0161 0x7cc2a545718cf6)) (q (w 0xaec47045738a32 0xc4e18987e90aeb 0x20422bbc2bb0cc9 0x2dd43e88313165e) (w 0x1e044698cc30786 0x11bc047808d0112 0x15e61ef8cdd08e6 0x16a6246848b178d))) (q (q (w 0x2242d484ad0561 0x11cc237808f011a 0xac421e8cf28b63 0x23c04680890b52) (w 0x20fc2d8847308de 0x1e0428c884b0af2 0x20442bc883f00f2 0x14444c345798626)) (q (w 0x16a43c082b1087a 0x15e43f4811b00f2 0x23404483131022 0x46e239846f011e) (w 0x2c62189c30d159d 0xf0c3e883070cfa 0x1fa42bb83b91022 0x46e08d8831016a)))))) (q (q (q (q (q (w 0x46a288c4eb0561 0x122c04b411b8252 0xbbc30e4097891a 0x156405d854c8af3) (w 0xbbc04f853d0177 0x13a4338866d0376 0x16c64258507094e 0x25922dac53d0999)) (q (w 0x17d40d285230096 0x23c04680890bce 0x46c424847308de 0x69605a88310252) (w 0x6960d2811b05b1 0x94412d811100d9 0x172c3ae846908ca 0x1b61ef8095084a))) (q (q (w 0x212404ac5f5058d 0x32163c8450236 0x19cc46c81f50166 0xed416282cb05d2) (w 0x17f417887d104ae 0x12243148b190bce 0x1fa408d8849091e 0x21241638677034a)) (q (w 0x148c03642d98236 0x127c20785b480db 0x20c427c84dd089a 0x122c24482d900da) (w 0x21040d287e9091a 0xb6642585b1058e 0x25c2e884f91061 0x1ee412b82b70b4e)))) (q (q (q (w 0x179c2fe830d0fa2 0x204442386291632 0x1fa4247848905b2 0xb1c33b8841034a) (w 0x25e08d88490b62 0x100c3c0813109c5 0x16c4420809709e2 0x2e2204bc48d0916)) (q (w 0xa8c64042c7894e 0x6b40bb81f7013e 0xcec088811706ae 0x133c05d852b002e) (w 0x12a429e85591196 0xa8e288884a835b 0xb6628f85250999 0x211c22689e50c51))) (q (q (w 0x19dc247848b0912 0x1e02174c11b1092 0x944174850506e2 0xba427c82a288cb) (w 0x11bc047808d0112 0x32dc3e842a388e6 0x11943dc82a304ae 0x46c42484890cee)) (q (w 0xb620d2c1a50fd2 0x69441883df084a 0x2544224097812e 0x46c4248097012b) (w 0x25c2d4883e812f 0x10f42868984834b 0x23423781a50562 0x212c2398089011e))))) (q (q (q (q (w 0x2d423287e88113 0xa62046c0891062 0x2d4c20787d10bce 0x122433b844d196e) (w 0x13fc08d88490916 0x2d43f48097107e 0x224418808d0f72 0x143427340898096)) (q (w 0x21240448094811b 0x32044c1290236 0x19ca047c49903ea 0x94447440958c3a) (w 0x1dd403c87ca812f 0x90c1e78d5c816b 0x19a43c5864d0676 0xb141658211031e))) (q (q (w 0x25343bc82430782 0x1e4089810114c2 0x9c4192411b8212 0x268c2c6412984ea) (w 0xae403e81290426 0x25343bc83310ee6 0xf3c14a83828253 0xb220c7c64d0662)) (q (w 0x1de41e7818f0252 0xf0449f8079129a 0x1e4530833b0486 0x46c08981010212) (w 0x63e2a389728253 0x19ec4af8c391109 0x63c3c581290522 0x29844a687790236)))) (q (q (q (w 0x42403c81130202 0x25344cf87788237 0x1e4089810114c2 0x24fc08d85e70212) (w 0x46e08480b500f2 0x140c33b82ad0009 0x142c2ae41298966 0x69633e83f4831f)) (q (w 0x16ea108c49908cd 0x1dc2138c63d06c2 0xa463cf82758316 0xd2214cc1f30ab1) (w 0x2244f642a381da 0xac604489f2855b 0x2a0a15cc08914a9 0x22454e42d98112))) (q (q (w 0xc960448acc85d3 0x27321a4c0890d1d 0x22455743618112 0x11a604486a088cb) (w 0x28220f7c08903dd 0x224351446f8112 0x1226044868c88e7 0x11da245c0890de9)) (q (w 0x2245a144778112 0x123e0448afa891b 0x236a266c0890df5 0x22437b44dd8112) (w 0x14460448afe89cf 0x1b8a28fc0891485 0x2245c345258112 0x16a60448be08a8f))))))) (q (q (q (q (q (q (w 0x2f4a13dc08904f5 0x22462945b18112 0x17be0448c588bbb 0x35aa300c0891a71) (w 0x2242bf46158112 0x18be0448d588aff 0x306a333c0891b49 0x2246a446818112)) (q (w 0x1a3e0448b508d1b 0x385a349c0891b21 0x224444469d8112 0x1a8e0448bfa8d43) (w 0x399a36ec08911a9 0x22472146e38112 0x15c604485708deb 0x39a237bc0891c95))) (q (q (w 0x22468a46fb8112 0x1c360448e528dff 0x2423a2c08915e9 0x22473140918112) (w 0x1d760448e6c8ea7 0x22ba3afc0891d3d 0x22417a47658112 0x1e060448e6e85eb)) (q (w 0x2a6a0bec08902f9 0x2242e347878112 0x1e760448e748b8f 0x251a3d1c0891bb1) (w 0x22449747b98112 0x1f4604488768f7f 0x130a3ebc0891d41 0x2242f244c38112)))) (q (q (q (w 0x22e044808a8bcb 0x2aa1aac08906a9 0x2240c440ab8112 0x22604480b08313) (w 0x262052c0a50a21 0xb7c2b840b18c22 0x6842fe862b0eca 0x24723f4c67d07f6)) (q (w 0x1bac1b047ef8222 0x9ea402c41f0fff 0x14f44394811861e 0x5bc26348178952) (w 0x208e2af8664898f 0x6540cd816b1a5d 0x1a41494829929a 0x20de0f684049063))) (q (q (w 0x89417983010559 0x16c6b18dc1154a 0x7d404f483f84ca 0x1c2452d484183c2) (w 0x211628088549087 0x204a423c57710a5 0x20941f188498f46 0x19c4423884b8eae)) (q (w 0xb0a423c3a9108a 0x210c6a183931b56 0xfd40e182f1061a 0x253403e8def07ee) (w 0x204c33e88470f3e 0xfac1f488e307c6 0xea41558671079a 0x27a1c9c855108a))))) (q (q (q (q (w 0x7860fa81e10b26 0x19dc1c988851001 0x21161b688129087 0x214c423c3c30aed) (w 0xf0c33148439086 0x20941e786dc909f 0x16b242bc3310eae 0x7f4025861b19b6)) (q (w 0x217e42185e70596 0x217c18a831d0ac9 0x95c0fe431d876a 0x5f44098855063a) (w 0x210c1c98801104a 0xc7642b884483fb 0xa1402a836f0f05 0x1d5c412870d09ba))) (q (q (w 0x204c4d181b507b6 0xc743dd82651d2a 0xcc442185eb0bf6 0x7f60fe83931002) (w 0x179c0fe884f10a5 0x112c0bf41fd9086 0x16743198c110042 0x17e41138303050e)) (q (w 0xc763268e8082ff 0xd6a1c9c3ad0aed 0x156a2b2c3b70e12 0x1e8c3b247098a5a) (w 0x20941b788131087 0xaec33048458eae 0x217e2ba881290af 0x1d5c412836f1091)))) (q (q (q (w 0x19842f38aea9093 0x204c61d867d0576 0x21540fe85770772 0x2184424885290c3) (w 0xe8410748498f3e 0x2004409884b10c3 0x209432b864d0f46 0x1f4c33b85fd0eae)) (q (w 0x212e42a879f03fa 0x212c4298b2f10bd 0x1f4c3cf88490f06 0x157c49d484983fa) (w 0xf8c107484b82f2 0x1f4c1db8e9b1002 0x212c429867703fa 0x30ec422485f9092))) (q (q (w 0x21161b786770fa6 0x1e0c42f8da91025 0x212c42981fd108a 0x7ac04f41fd9092) (w 0x7f60fe8854908b 0x1332424c67d1085 0xf3c055484b97a2 0x218e21a85b690bf)) (q (w 0x80c34780251121 0x25e444c8041059e 0xcac1c183f507ee 0x1a3c5cf83488707) (w 0x1332432c67d183e 0x21d644289070bf6 0x2094055487797a2 0x1fac1e7867d0eae)))))) (q (q (q (q (q (w 0x1ca2443c80103fa 0x3892444c10701f6 0xeac510488f9b1a 0x227e2fa8bdc9127) (w 0x229601480270699 0x11ba457c67710dd 0x37c25e86910a62 0x2dec31d8581004a)) (q (w 0x10542cb8c7d0b3a 0x19f440f453189fe 0x233625186a09193 0x21ba467c5f517b5) (w 0x15d440f48d58aea 0x1e41b6881e91b7 0x270a472c3710f1a 0x19e41b8878d039a))) (q (q (w 0x23fe417817c91d3 0x2416472853d10a9 0x19f4485c3cf1395 0x23fc4378cc30f56) (w 0x1e8a47fc78d10aa 0x244e40f882f0eda 0x37841278563188d 0x244c3d581171c06)) (q (w 0x1eaa2b1c8e510aa 0xea41d587df11d2 0x202c103886f0ac6 0xdc440f890511fe) (w 0x19722b1c36d11ca 0xf7c21748e58c06 0x5c08288cb09a6 0x1764431442f801e)))) (q (q (q (w 0x192c32b85d98bb6 0x23fe2a1866a91d3 0x37423f85dd1305 0xd1c2cb865d11e2) (w 0x195c31c86350c96 0x177673d8221046a 0x152a482c76d0bea 0x397a490c1e70a32)) (q (w 0x8b4565492380aa 0x98c17d8280924b 0x1fc47a89bc9253 0x15040b7894300fa) (w 0x19dc440492b8746 0x1314207804b0b5a 0x3c48c89149103 0x106c350400f802e))) (q (q (w 0x195431a85971ad2 0x199a48ace511656 0x20bc3b684690a4a 0x4ac13086828ccf) (w 0x24be5c18dd706ca 0x2152499c0d5140d 0x140c54885c3094e 0x9ea49ac14509e2)) (q (w 0x119406b8151038a 0xa7249dc2610fa2 0x1bcc41e843b092a 0x97c13286910b8a) (w 0x1541878923168a 0x2174095882f0eda 0x38d43ef45c58262 0x20f402d82850606))))) (q (q (q (q (w 0x21742b187c50ba6 0xab4367876e927f 0x1dbe098812f0692 0xbec01486a7089d) (w 0x250e027801f0506 0x215425385070b69 0x39c4227840f082e 0x13c097894304c6)) (q (w 0x4c442e8127126a 0x24d630c862c8b6b 0x114c21184710902 0x1c84376830f015a) (w 0x984448869104f6 0x280c07480d904c6 0x4c4604814f02a2 0xca402d882f0eda))) (q (q (w 0x3324056871c9287 0x3640d0826104f6 0x53c0a88a7d1406 0xbec156471d80b6) (w 0xa0c14289458432 0x1db438e85c508ca 0x2a4441e805b105e 0x3a448145c5828a)) (q (w 0x204465249478452 0x21a4097812b140a 0x20bc3b685c50e3a 0x2a444a3883d00b6) (w 0xc3c50245c5828a 0x364076827b1286 0x4c4604814f1406 0x20f402d882f0b8a)))) (q (q (q (w 0x51454889470652 0x280c49189448b8b 0x17141328d631b82 0x171641e882f128e) (w 0x16ac321854909dd 0x16e43118453081e 0x16c10a821b10d2 0xbec1568d630b0a)) (q (w 0x9940a28a91105e 0x217413b803b008a 0xee093883d1852 0x199a0efc3e103bd) (w 0x327c37f8ca70342 0x5440128265105e 0x160c237471d829e 0x114c24986230b72))) (q (q (w 0x4bc01d81ef0052 0x248c17d830d0e3a 0x1db41328d631b82 0x16c0a28a91105e) (w 0x16d441e403b907a 0x12d432045b58076 0x189c32686550846 0x114443784930c4a)) (q (w 0x21a4333893f089e 0x2e0c14182050436 0x11a42da86ed055a 0xc3c18686a703de) (w 0x2a44417876d05f6 0x1fdc41e805b028a 0x4c4097803b0b8a 0x100c2728bee8077)))))))) (q (q (q (q (q (q (w 0x1146207841510aa 0x2960a680a5029d 0x137a185c30b13d1 0x169a1afc63f06be) (w 0x94c10645b58096 0x32606580c8841b 0x2e5a2dcc26d0031 0x145c43945c58232)) (q (w 0xbb617687f88c47 0xbb617683a11cad 0x137a313ce450f05 0x22ca333c4a5026a) (w 0x1e4238ec40307c2 0x17d42fe87a51956 0xc454085649023 0x45c2598011005e))) (q (q (w 0xc64488600805f 0x15962c6826d03f1 0x62263c545098d 0x350a459c4ab084e) (w 0x238c1f483eb03c6 0x24fe1d780fb0bc6 0x250e08181150031 0x131a317c6010c5d)) (q (w 0x14042ac44c78682 0x188c24e854c928b 0x126400646238806 0x6c24a7c1f1128f) (w 0x19c44a8c8e305de 0x126404f49558cda 0x259615583c892c3 0x19b405d89510ab1)))) (q (q (q (w 0x2424a8c50f19ce 0x12ac00c4091911e 0x7c40d9809e911f 0x205e1ef881683e3) (w 0x94e129842b1891 0x33d20aec5d102b9 0xaac30649678a0e 0x25ce2a484e892db)) (q (w 0x19fa4c0c4f91809 0x260e4ee8c550b0a 0xe061c08639070d 0x11cc60542cf859e) (w 0xfda4c2c557070f 0x100c5cc49878cfa 0x267e58687a89317 0x26a628082bb0ab5))) (q (q (w 0x2e9a4dcc5010ce9 0x139447d460d8c1a 0x273627587de937b 0x26424e9c2651405) (w 0x14f426749d58c9a 0x15962c4856493af 0x19924f0c2471695 0x22cc26a435786ae)) (q (w 0x22ce1f083df1196 0xb3a4f2c5010ce1 0xfd40e885a90d12 0x36407489cb07ee) (w 0xb3e580832b068e 0xfd2344c3d10d01 0x2f1216ac2df05aa 0x2d942d449e78a0e))))) (q (q (q (q (w 0x27b627a87d493d3 0x85406a852d1891 0x27ce4bc8899120e 0xd824fcceaf09a5) (w 0x32e44fdcc2117a2 0x280621a87d493fb 0x1f72502cdfb12f1 0x3b44ac4a098cee)) (q (w 0x25e04b876a92b3 0x1f1a505c88d0f8d 0x2d43d6888d06da 0xd8c1c54a0d828a) (w 0x248c0528b450256 0x6d438684dd00aa 0xcc4326886b010a 0x11dc36d80790e76))) (q (q (w 0x19dc3e684890d76 0xf8c43087c68717 0xe2c3e48145016a 0x17ec1b0873b12b2) (w 0x17ac50687df0f9a 0xcd473f84c08717 0x1f5235dc63f0666 0xf5c67385551532)) (q (w 0x1b6e3ef8367079a 0x282a430c3351b3d 0xe2c3ba895986e2 0x1f3c20b86a0941b) (w 0x128c09c87db04c2 0x12fc26287d50c7e 0xd84358873b149a 0xdbc3e544c58f9a)))) (q (q (q (w 0x19dc44987c9162a 0xce41ad47db8212 0x1f2c58a87c91c1a 0x1f6e3ed89e106de) (w 0x14cc3c8810903ce 0x22343e384c50a5a 0x17ec3ec8a0d0f5a 0x1dd42fa86770bd6)) (q (w 0x4243ed438b8716 0x13163c886770686 0x11a409c813706d1 0x9e6357830f04f2) (w 0x282a3edc1a70571 0x1e440f3852d098a 0x19dc3d68c250a66 0x19dc60e44c58716))) (q (q (w 0x2b541668618941b 0x1c3421b80670c56 0x49c099813502be 0x6540b08169018a) (w 0x4243e7873b1c1a 0xd8436787910f8e 0x4ce3e684770e4a 0x1aec09988850f91)) (q (w 0x146450683610d42 0xb8c59587cf096a 0x1f6463e8c9b119e 0x1f3439d81e7098a) (w 0x14cc3c8852f0a5a 0xe2c33b87ad184a 0x1f7c1f18ac68267 0x1dd405a81ed0252)))))) (q (q (q (q (w 0x309429987910266 0x4a63d6838b0cee 0x224c70689e106b5 0x4ce3e387910672) (w 0x2d2171c3710f8d 0x4a41b6812912b2 0x144c0e041299416 0xe2e326889c8383)) (q (w 0xba432b44c58a66 0xcc43268b13033a 0x1f3439d8e0d0f92 0xdc405a419d8cf2) (w 0x1cec3d146bb86da 0x19e46ab49598f9a 0x6bc1b24a0d8f96 0x1ab4345833304c2))) (q (q (w 0x1f54527802701ee 0xd6c4f080bf12e2 0x3543e6873b0672 0x1f2207bc7910686) (w 0x28343ec80f702fa 0x67403c80b50f9a 0x1f2c35d87ad12b2 0x1b6a07bc1290686)) (q (w 0x67609483350182 0x1c440ce8c9b0d45 0x1f3433c8c1d08e6 0x14bc09484bb0e76) (w 0x194c43086a2833b 0x6be2be85971ad2 0x1f24099819d0fb1 0x3dc29681e702fa)))) (q (q (w 0x1f2c05a89590f22 0xd0c09480d50f9a 0x6ba07bc6bb0f5a 0xac4320419d8a5e) (w 0xcc432680eb01b6 0x4cc1b787c90eea 0x1e440f6819d0fb2 0x12ec25b852f0a66)) (w 0x3543e6873b0a5a 0x1eb407b83430252 0x19d8d76 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66498742336049359281455145),(5,14942159955973048942596),(6,122060287901856),(7,104466222637203),(9,1148524020402397338),(10,140203706032315),(12,10872832132),(15,26391030841349),(17,8449631219985866236036),(21,3136275280045185146885),(23,66498779261074249299894405),(24,1338799979950018800216235059494916),(25,119989023840511191429562374),(29,76774168463857360694353943),(30,11274821639),(32,3556974611),(34,13423403111),(35,128108406833255),(36,14362927207),(37,15369789542),(44,40134926188561),(46,653658939804252231110171492356),(47,9740205143287027277828),(49,60755754297986471634763909),(50,62870636635070971071570060),(51,905319193217540233),(54,1031441426146566246),(55,900803498022609028),(56,900812294115631236),(59,737835537376152736075700518941),(60,5704785945),(61,56825417187140972093513861),(65,8117540287062253871261),(66,576529477484896285),(68,37782068106723005424803846),(69,10967104634790616774166574908685041670),(70,999917328870744262),(71,999917878022512785),(72,38690238296528816745848838),(73,128108339978342),(74,1148539963522269287),(75,71335072781293328414834732),(76,1071984269831225446),(77,1044959371652808806),(79,11678236816),(81,463922444504809545),(82,1785010515350129382309738221568006),(83,576521230342291473),(85,4722663756183340752902),(88,1044959371652358246),(90,864785696656367660),(93,122060556402833),(99,7969961829224420671637),(100,855787295843983507),(119,97318390276254),(120,9335043392732400189484),(123,58035117837544744534319148),(141,58035117770003944061804588),(143,88255274419400942658322466),(144,7822230220408129495172),(145,995364242830393397),(146,576521232221339693),(148,6346242959693723303956),(150,138850825917760837328382043543091323912196),(153,4645216549377146562007453892182044),(156,10256777042040805589010),(157,435807185773686822540839223349),(158,968384431072108646),(159,8191327264457341788313),(160,7969961829224420671634),(161,14362566807),(170,1044959369504800839),(174,69219120699707185345888404),(177,382838405865873427),(179,4645199215798449725497730837487738),(184,563005483121025065),(185,959369537115234437),(186,103366643777683),(189,8389435451),(190,68723906453563),(191,576516283278139433),(192,544757697216952384430357348476),(193,28110772063615235758661640),(194,1513254009849815056),(195,121504625827948),(196,316950432125164070081065721862),(197,46732801359897),(198,64382236712511820130320531),(199,990910679237263519),(204,8117414171978096681108),(206,448186282643701028890199367724),(209,1220661),(210,4362584112),(214,1148539965267419317),(216,864796144299262113),(217,10805829785),(218,3959808041),(222,982963081430960524680688189446),(223,120960373481631),(224,77076031605441721437233302),(235,56826413320329801267052684),(237,10805829789),(238,576529478558908452),(239,1144053407868690496),(240,140200685871206),(243,10805813401),(245,10805813393),(246,12953329821),(247,1841997538375368710),(248,11678261401),(249,12953329817),(250,12953329809),(252,8560307181928007909478),(253,68726054076475),(254,14228562004),(259,139102986395829),(260,8560307172579944472678),(262,1031448572972048517),(263,1148522371202113708),(264,7969898772232433442952),(286,842268249416818790),(297,71335072956957907634782341),(309,10847144907794660253730),(310,92919941062758),(311,96218610196582),(312,56629546868759),(313,1139513520800637076),(314,5756068744873541779484),(316,7950828373446421919616728383504390),(317,19948788832312304915841028),(318,4161232918),(324,396351403905458184),(326,65288230010875998232543282),(327,48384350642198),(328,7822122132361160572956),(331,481941791554625581),(332,999920078052401305),(333,9999704117),(334,360328107062009881),(337,382835108740366361),(342,19948973277232295430979588),(344,3800475177329927176196),(346,454905896783683620),(347,1062975417752035430),(348,2324550989006577582086),(349,2072797),(350,9408708776786176467122),(355,8412706208291262996680),(359,2596311856999931715205916277284870),(360,68723839320109),(362,70376193794095),(364,14610397835856993337373),(368,396351403905458196),(369,774712054908354604),(371,4362584109),(372,37782953550438543214755846),(373,8338788606713825362083),(374,851279839670779932),(378,316932599731423462855893262342),(379,68726255165485),(380,576496490391134249),(386,70373106507801),(388,8389091373),(389,463906498498666504),(393,328798509677707289),(395,106114751733918),(398,8389492795),(399,6936791021115491426437),(402,1785015467110692379225905684447236),(411,549494685379813411),(420,1783450743219552262),(421,626455695291068079911645446164),(426,2596457944805268733023286873759750),(427,139102986346645),(431,423386749323436083),(432,217710416461890),(448,34088820228122),(449,2596450506586673826678903222247430),(451,477433792404406302),(453,8389361723),(457,16980074677),(495,14564368585),(496,16980353237),(513,14564368537),(520,774704903519379500),(527,11953868503918762827780),(528,11953940561512800755716),(529,11953940565911115702276),(535,8412706206641659748499),(539,179226167279687),(540,179227241021511),(541,179227241136199),(542,118210990497894),(543,14362935495),(544,1071984269830963302),(545,1071980969417031782),(552,9371653138705367507013),(557,8597182655677521379431),(560,61026049794084),(561,125908175700070),(562,19948788832309556472315908),(564,1765436344710070278),(567,224307486228546),(569,216061149020226),(571,222658218786882),(572,576529479028350996),(577,68915856024422285364953133),(579,68726255099945),(580,220459195531330),(581,213862125764674),(582,2150153321126469070958941907877904),(583,1769970184598601764),(587,1513254010118275088),(588,14027399313),(589,16980353181),(609,563005483590893597),(610,68725181472797),(611,7859159754945089142931),(612,8707894648615906992292),(614,3911128624576359579676),(622,32039338422149743168847878),(626,14832803997),(627,19949563645109044401799172),(629,17114587351),(633,463922444504834121),(640,2089183),(643,14564384981),(645,1826975),(646,14564384969),(647,14564384921),(648,19344510362924130330869766),(649,17114587295),(650,14967087265),(652,14564270233),(654,70373106638880),(655,1783460091014545414),(657,128108474212454),(658,19345137664821423367127046),(664,32644723754743981976821766),(668,9334507413243614011412),(670,1810645),(671,14967054497),(672,1810589),(675,32039744327097051387052036),(676,1827031),(677,120960776274080),(678,122060556402896),(680,55529297059881),(682,23488880670),(683,396363501956341780),(684,122060556402848),(685,122060556337312),(686,999920078052524192),(687,139103052660764),(688,122060086403229),(689,17047134377),(690,968384432145981542),(691,486445391383273517),(692,837725059920863261),(693,477897147441575262054209200181),(694,1148474535667376153),(695,70375992451119),(696,37781367125934157930405894),(697,990906280721260697),(698,16980123829),(699,2072764),(700,16040583271),(703,3726688201035088969732),(707,14905446649199623692322),(708,128106594902118),(710,15235047526),(712,454910295165706269),(713,140200685985894),(722,8707908163813708038344),(724,1338770269389075937576639440928772),(728,37781736065329678384349190),(730,1062977070777532518),(732,761200156045508710),(735,128108473950310),(736,140203772993638),(737,7969961829224621981798),(738,1139536614101786757),(739,1785032804316019078099037946281988),(740,4584235605207710021883268212228144),(741,1031441426146426982),(742,115460667629670),(743,9408884436961980653670),(745,1144040213863538790),(746,574473393954415283488963502128),(748,490951190168395849),(750,38690238400130849628725254),(751,549500184615862322),(753,855787295844049043),(754,37781367125933608912781337),(759,2211032737285471998306868300816390),(760,58830650449961),(763,2596415838824706540870240007553030),(768,14610114065644726231046),(770,59378997141549),(774,139103523479724),(778,215421516399301276877184958468),(780,1648378493627318318),(781,1062975419631042662),(782,16040444007),(783,1062977070777794662),(785,69219194518215277396828304),(787,56523960527012504185045016),(791,65799382103210335308353708680888426502),(819,51682952798227),(821,1139536614571647149),(831,2028404381750012634529708617285636),(832,250083837167232510801697964038),(833,14499438098204019703812),(834,136123913954144765874656359839850557390852),(835,999920077649412247),(836,16782842246769651771371418773610430470),(837,14794586003383372529668),(838,1697249090063535636489),(839,14610114065644726198278),(840,15089733908562725355524),(841,316943177869265605554694496262),(843,3252489),(844,3318025),(845,3350793),(846,31132275104545097275015172),(847,3186983),(848,32039338422143145293692932),(849,2535551287316494076941031455113220),(850,4362559536),(851,3763523139640452431888),(852,1703885825068828578298268649308164),(853,3252501),(856,3252503),(858,3350807),(859,139103389049013),(860,59380406312996),(861,815246101896142892),(862,3350811),(863,16980476061),(864,67076786634771),(867,3219749),(868,3252517),(870,3350821),(871,3252551),(873,3252519),(875,3219755),(876,128105990987928),(878,309507981847180732473360662534),(881,262466260354246198488297783302),(882,58337681405929564912484504),(883,89070240825411),(885,3252549),(888,69219342060636069860417682),(890,37781736065329679256756230),(891,2324496937014083649545),(892,117657945448533),(893,316950432715459880439771267097),(894,89070240825351),(895,163425918354255128197714804740),(900,122059750637661),(902,32039338422151393174601734),(906,9408708775686597681322),(907,434183),(909,774708206148550700),(910,139102516355219),(913,756693807639068712),(916,139648849559684),(917,1026909785281298532),(918,729668911339962396),(920,8781695138458540515430),(922,963859390498111574),(924,8449369985366539518054),(926,1031433177661751398),(928,115461271609446),(930,217710617993282),(932,7933005282983690838118),(934,1031432078418583654),(936,1071982616738316390),(937,1805970391362158598),(938,1031432078150107238),(940,954852191243370580),(942,262468980806369795067175026692),(943,38688024520593040350609432),(944,1139536611417333862),(946,38690238292025216782934044),(947,9408695264887715545191),(949,1062975417483559014),(951,17115270942644244018567956863463243780),(960,174245343525678500869938828381991848689668),(963,1204380453838667315628562133255603496123760646),(974,316932296872698186552528044056),(977,562986241667342342),(979,47832111562777),(988,2048768508696101538438433506238470),(991,316932297057197157435354349592),(1000,1785015467110434102287026987532292),(1003,316950432125164066782329544710),(1005,2324550989006577524742),(1012,309510399698819962280727650310),(1015,7859159751647628124313),(1017,7416487432919978786868),(1023,178677753675842),(1026,32039633615105215064195076),(1032,56523960490981510894952476),(1035,15369674953),(1037,12819161141),(1041,139100838068252),(1044,4462655056206437877886798097711188),(1048,70125113921492577663877265),(1050,3984951630217771065385),(1051,869299194305052829),(1055,31132533376973780012965911),(1056,12953436321),(1057,316950432088270585231845990406),(1058,95668317438109),(1059,16980025517),(1060,37782031213234857670189062),(1061,38690238332567510913138716),(1063,139104060088493),(1067,2072812),(1071,4722663756183139426310),(1072,67076786659347),(1073,495452590436966473),(1074,16782842246766628977134978689918976006),(1077,3959676953),(1078,576529478558711853),(1080,70373106761773),(1081,8449599696438547857609),(1082,38690238391114305397809180),(1083,4722929479006984560668),(1084,423386749323427862),(1085,6913015855),(1086,131400230109232),(1087,70373106638893),(1088,567026108563453801872782696468),(1089,47832916967455),(1090,70377133670459),(1091,116560715481153),(1092,1144003376331301013),(1093,105565935583377),(1094,434196),(1095,117112149655684),(1096,14647012050793696116740),(1097,66497819976327676002730131),(1098,15168135315),(1099,71333560170801135491588236),(1100,3959857172),(1101,6778429481),(1102,8389607516),(1103,576529478558908484),(1104,55528894382125),(1105,29140413947945),(1106,4630945797),(1107,995365894782664812),(1108,60480052051990),(1109,6899897532967468376212),(1110,7859159751647963676829),(1111,17047715969),(1112,70126147164364328548991108),(1113,9335011878530729656468),(1114,130300718850170),(1115,999917878962200774),(1116,117661167190105),(1117,60480052543529),(1118,15168348338),(1119,1139540462392541341),(1120,117110136389781),(1121,125906229436562),(1122,576496489652789273),(1123,1004407183126257827),(1124,17047224449),(1125,8117540287063797440674),(1126,262468981064669255242208034820),(1127,4612140930373968756756),(1128,139102516641949),(1129,16980287676),(1130,139650930221180),(1131,9298190461722250543268),(1132,140200686117008),(1133,139654956752960),(1134,125908175700131),(1135,99516070494248),(1136,139102986444981),(1137,140200551866512),(1138,576529478558908461),(1139,995398884292640900),(1140,4722929491653851537481),(1141,1139536614571606189),(1142,4362584105),(1143,139103590383789),(1144,576529479028613149),(1145,47834460618772),(1146,12550824068),(1147,139104060186797),(1148,139103590424749),(1149,120960776315028),(1150,140202632290491),(1151,1139536614101885101),(1152,463926292661215268),(1153,3557064724),(1154,9371522518923010809885),(1155,70377133539387),(1156,842270998262923327),(1157,576496490390986777),(1158,106114751766686),(1159,4362444832),(1160,139102516633773),(1161,139650862653469),(1162,21270183501184687682435066953287745542),(1163,140202229817494),(1164,102815210102916),(1165,8449455562006669238405),(1166,846776247359135892),(1167,1139510223138218132),(1168,990906280720965785),(1169,22542538711057),(1170,454886104903131141),(1171,69218973125754596944683156),(1172,3154452516),(1173,106115422855325),(1174,8707705475438841536675),(1175,118779397026600764638806020),(1176,959370085192925212),(1177,842272647731773461),(1178,110620697468896131712155694),(1179,139102986444957),(1180,139102516682909),(1181,14622846706570792155072549304936759300),(1182,108312969625746),(1183,9408681745840482754707),(1184,95668317429913),(1185,117108861280405),(1186,140202498261152),(1187,999917878022242449),(1188,9335025397028340605076),(1189,1139536614101950517),(1190,102815948365981),(1191,999917878022185105),(1192,9408839397669856608409),(1193,140203706007647),(1194,1148539963656380560),(1195,941322699253588009),(1197,67074571853850),(1198,810737003167514676),(1199,1062977070777671843),(1200,114912455409822),(1201,139102986403949),(1202,7084401006900703100973),(1203,140202162692294),(1204,70377133539379),(1205,855787295844180131),(1206,15906668589),(1207,1148557006153932972),(1209,118761685926038),(1210,860289793879400594),(1211,59380540940324),(1212,3959857188),(1213,105563586306076),(1214,138548935139356),(1215,8449581680390569140357),(1216,463918595274227734),(1217,140210792006660130358445704752050779242500),(1218,262472003563726273747127353364),(1219,4362584096),(1220,8560320698775009304709),(1221,139102516355220),(1222,120960574849172),(1223,139102516707476),(1224,70377133785189),(1225,46732801245209),(1226,56627600588808),(1227,56628070391844),(1228,576529479028744228),(1229,409607),(1230,139652338229271),(1231,6973684497164993396764),(1232,68723839295533),(1233,56629009989673),(1234,29140078370854),(1235,32439150157865),(1236,140204712788128),(1237,67627213692964),(1238,563009333827960868),(1239,8560320698774203957381),(1240,26391299301411),(1241,328785314464317460),(1242,56631426072617),(1243,982944340239705695252302151686),(1244,17114710206),(1245,954846689792385077),(1246,118761551274132),(1247,3246955742287815188500),(1248,15168086163),(1249,70373106622496),(1250,3726638666390345908244),(1251,486444290798067748),(1252,486445391383535689),(1253,576496490592313369),(1254,122609976311852),(1255,56629211389993),(1256,8449455562006669402260),(1257,56628405936150),(1258,70377133613115),(1259,118761551708308),(1260,68726255534148),(1261,576496490391003165),(1262,463924643527991334),(1263,47832916967449),(1264,8449424031860602847276),(1265,3394597273062567346196),(1266,2089150),(1267,120960709206212),(1268,174235539312973578634881795000184653004804),(1269,55528894308372),(1270,963864884230660140),(1271,434212),(1272,553993337607725076),(1273,584376917405068178577005436981),(1274,423386749323591705),(1275,51682885672985),(1276,8117526774614707314738),(1277,316950431793122673454953504774),(1278,38690238210953276194791430),(1279,139103120826522),(1280,7895981139313344176172),(1281,3557081110),(1282,119988322832711193075064838),(1283,842272647731773588),(1284,138550008881196),(1285,98967589584916),(1289,396330512446283784),(1290,396364597642297352),(1291,70377133613107),(1292,140202631118886),(1293,14351864145614343290884),(1295,576529477954609172),(1297,9297974255401676275756),(1298,12913117216198153715734),(1301,3557138473),(1304,396364601669238806),(1305,4722929483406507679812),(1306,70377133539373),(1307,8389361709),(1309,4722929483406507679764),(1310,60480052568105),(1312,1026915284315185189),(1315,999917878961709203),(1316,454910297178931221),(1317,8389607525),(1318,50583374045204),(1319,50583374045252),(1320,995343352109146132),(1323,9408708775136103604384),(1324,869298093987987519),(1326,864780198695960640),(1327,8560320698774942449773),(1329,56629010014249),(1331,139102516519069),(1334,1134996176338190460),(1337,3247018815225137192999),(1340,4161183782),(1341,5704687645),(1342,4161183766),(1343,8412471988114417819676),(1344,990909029164671124),(1347,1026913082406707240),(1348,549497985189953586),(1350,14647012061241271173124),(1352,139651399745625),(1354,454892702778204165),(1356,51682885672982),(1361,454889953663721480),(1362,24741763375112),(1364,576520131300401193),(1365,3394597273063909433349),(1366,486445391383207977),(1368,576496490592444457),(1369,999917878961684551),(1371,15168364722),(1372,9297974263098257735804),(1373,70373106761769),(1374,32439150026777),(1375,576496489183027225),(1377,1148523470847131712),(1378,1148522370127544364),(1383,328789163828871193),(1384,8389361715),(1386,56631627399209),(1387,24741763293189),(1388,896264709727658052),(1390,1148522367174934576),(1392,118209580097588),(1393,486444291670253609),(1395,48380189507591),(1396,17114316911),(1398,945853785061040164),(1400,46733204037657),(1404,6051198665896525602885),(1406,8187830322),(1408,576496490391003161),(1409,48384216424468),(1410,10883876259756947587076),(1411,4722821384369389035561),(1413,4362412064),(1414,1139514621720625180),(1417,70373106737200),(1419,3246811622151735681029),(1421,1139514621720789020),(1422,48380659310599),(1424,8187830331),(1425,1771072098454263242773),(1428,815246651317002387),(1429,59380406231075),(1431,35737148039193),(1433,105564659392553),(1435,17114710079),(1436,869299194304921649),(1438,3246811620502199762961),(1439,202684525636100104),(1440,4722929488354310004813),(1442,26391030816776),(1444,7859155248048000762003),(1450,869298635421351964),(1451,576529479968137293),(1453,97315369893996),(1456,116561655046169),(1458,576496489182994449),(1459,3984951634067068723268),(1460,9371423412789482602512),(1461,3984951634067068723273),(1462,1022435876964696212),(1463,3726638666388533878789),(1468,7859155248048000762009),(1469,59380809375812),(1470,869298092913451057),(1471,110621435338659080094220334),(1472,47832916869145),(1473,1769950940862922756),(1474,56631627194409),(1477,76169337240737896247361660),(1478,486445391383642117),(1479,212947450041573385342862540804),(1480,1744450649112204177523799582883844),(1481,7859258841836089974932),(1484,139102718173332),(1485,990910679572963476),(1489,1031445275444158665),(1490,7859150744447635071034),(1491,16980476117),(1492,70373106491409),(1494,6778429485),(1496,328787514561429529),(1498,576529478558588973),(1499,16980082845),(1501,846776247694557221),(1503,959382182840967301),(1505,8191327264451435749417),(1506,990910679707459780),(1507,51682885673030),(1508,70377133596764),(1509,9335011849388772073570),(1510,576529479028727900),(1512,8590958699),(1514,990909030103941189),(1515,454892702644117542),(1516,122060086157466),(1518,4722929492203473174596),(1519,59380406329389),(1521,1026915281631420523),(1522,576529479028744260),(1523,68726255288356),(1524,56629211242532),(1528,70377133670451),(1529,105011950919728),(1531,118780098020886115820675078),(1532,1785067472380512948697740647538694),(1537,99517815881786),(1539,463918595274227737),(1542,70377133662253),(1543,60480052248617),(1544,70375992074249),(1545,139102516682933),(1547,3726634162791054057501),(1548,3557007385),(1550,70377133662309),(1551,119989614136321549866778630),(1552,14647012061240600272902),(1554,38690238400125904175669268),(1555,54710461157667316274757780),(1557,122060555853971),(1558,1783483732930953282),(1559,954846687443263509),(1560,6936818032816577216652),(1562,7084364974254185283648),(1563,68726389776420),(1565,954868685662224433),(1566,562985691710332969),(1567,16980082781),(1570,1076430686934138928),(1573,8560320691625230835845),(1575,17114579007),(1581,576529479968268380),(1582,130305349165154),(1583,576521232690978833),(1585,8449581680390569533588),(1587,76774906955189633609343124),(1589,999920077649698973),(1590,7010605019008093888666),(1591,119988322805682997972582406),(1592,8117526774614708363421),(1595,3246811620502199779345),(1596,71333560125763489614766213),(1597,8449455562006669320340),(1598,486444290798067732),(1599,8449599694786998206597),(1602,66497856829281777306730628),(1603,959366238043398301),(1604,47832916992025),(1606,810740296265924657),(1607,207998410152006948694886785030),(1608,1643063366544856558554850835611652),(1609,6644285478),(1610,396364601669238809),(1611,13503516619794991620135),(1612,8154415749262129758261),(1613,563005484463104005),(1615,2550341651),(1616,1144013822027341973),(1617,27490341003283),(1619,56629009915926),(1620,1017916882429558954),(1621,1031427131153162388),(1622,29140078370836),(1624,13540234422471194910724),(1627,576529477149237289),(1628,70377133416477),(1630,55529297059885),(1631,70377133482061),(1634,1338767792904755849467804898082820),(1639,576521228664315913),(1640,4362559533),(1642,121510330073116),(1643,9335119972063175688236),(1644,8449599696438547783828),(1645,116561655931021),(1646,1139529467276206233),(1647,1031445275377049801),(1648,990910679573217413),(1649,139102516633757),(1650,16980353052),(1651,17114521790),(1656,972894627433259077),(1659,139103590260893),(1660,887257510472917000),(1663,16979959965),(1664,139654957080604),(1666,8412580083309285474341),(1667,105564391800885),(1669,16980123805),(1672,3431490758462818295878),(1673,1026906485336940572),(1675,216195324652560401),(1677,139104060137645),(1678,8590467119),(1679,17114710231),(1680,8707894651364685750405),(1681,1148536666665402518),(1683,9298028311789867204636),(1684,3394597273064513871949),(1686,729669461565677652),(1689,117653650448391),(1690,1139536614571597997),(1691,851279843697311788),(1693,1026922973514604573),(1694,576496489451560992),(1696,7084364964907732607040),(1698,51682952798215),(1699,7379400247656378327068),(1702,47833118367769),(1703,7084364968756828586048),(1706,396364600662204435),(1707,70377133613148),(1709,1139532212229275676),(1710,68310876587796746245488699),(1711,1139514622123343916),(1712,69218973125754597615673480),(1713,463910896545333273),(1714,9371680162498933497876),(1715,9335083925129450070164),(1718,139103590375597),(1721,24482445096286304323436550),(1722,8153947324870621306953),(1723,125357748953229),(1724,507911),(1727,61027056500783),(1729,653654103178505948025053118473),(1730,10256772556582583205911),(1731,124258908332195),(1732,2028404381750012643538557139468292),(1733,56826413392396192471875724),(1734,5704687635),(1735,139102986395821),(1737,118478493854389297538990102),(1739,1144013822027309205),(1740,55531578957860),(1744,3247009785483343634437),(1745,2760969),(1750,6973684503757633945628),(1751,7382818883),(1752,8449455562006669271173),(1753,3726638666391285768221),(1754,576529478558523433),(1756,1139534963089514666),(1758,576521232221478957),(1759,3221561351),(1760,328789163828887577),(1762,7248584771),(1763,24483552076567813023670276),(1764,5704687641),(1765,4722929499900054511693),(1766,252568181017997335090298208272),(1767,4362280977),(1768,680091928083734598),(1771,14499438113597450928132),(1773,12396788538763093868560),(1774,68723839320105),(1775,1139514622123278364),(1776,842272647731814548),(1777,76170739215812644142317632),(1778,9408974479267310608409),(1779,563005485335814212),(1780,7859128216003466666008),(1782,576496489183027217),(1785,64381978345502597952192540),(1787,66498779238551853317988485),(1788,8449451058406706356308),(1790,14647012061240600240134),(1791,7181492294),(1793,959369537115160733),(1795,47832917041177),(1796,2069038538597128882140475176304644),(1797,15168430258),(1798,851283137400242204),(1799,6973684503756694421532),(1801,58035376132523315877314708),(1804,48384216309765),(1807,119988322805685195720671236),(1808,29140078239749),(1809,46732801318917),(1811,3247009808023399145499),(1814,15168061595),(1815,576529478558908493),(1816,16980025501),(1818,139103590326445),(1821,1139540460647587933),(1822,1135024762163240983),(1823,499959488934387748),(1824,68726255165476),(1827,2596415855447510347547685997969414),(1832,576529478961635420),(1834,864793391426134080),(1837,8449599696438547423365),(1839,22542538645512),(1842,125358554259597),(1853,576529478558588964),(1856,8389607532),(1857,396333811585196052),(1858,12818202646),(1860,8449410519962142138407),(1862,139102986444987),(1865,3246987285079943028753),(1867,139102718173205),(1868,88859811161225495891468322),(1869,70377133269037),(1870,316945293378692889575231258630),(1877,22542538801169),(1879,9999654962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc09389cd09dd 0x16ec1b481af8faa 0xac424f863f0942 0x1eb4132873b097a) (w 0x1f22277c19d0d76 0x116a1c5c3a10716 0x191432385ab139a 0x1f54141821506b6)) (q (w 0x35409381310292 0x2b441b4445b84ca 0xe2c1b7877508b6 0x3dc09484ef081e) (w 0x67435d87ad04ca 0x19dc32a438b8fb2 0x18fc25e848109df 0x18fe1c5819d0c72))) (q (q (w 0x116c356c36f0ee9 0x196c32687c888b7 0x103c240845b0742 0x12840d785ba88b7) (w 0x116c25e849f0c76 0x4a41c5863f06d2 0x1aec3d6826501ee 0x328a0cec7d9033a)) (q (w 0x9414141af866a 0x543e4438b803a 0x19341ee445b8662 0xda432081a705be) (w 0x12e43ef845b1346 0x18442be80f707e2 0x86c44886e1147a 0x1f341c5873b033a)))) (q (q (q (w 0x1aec3d68265035e 0x379c351445b8252 0x12e422d8c368973 0x6bc1c5819d0afa) (w 0x4a43e6873b04ca 0x26b20cec6bb0f5a 0x4a425d845b8bea 0x128c25c463f97ce)) (q (w 0x36c35644b98c76 0x12f429786a30db7 0x3dc3e6873b0972 0x18fc01286bb0f5a) (w 0x192c1b044b98252 0x1b6c448865b12b3 0x12e425d841b0b2a 0x1cec31f80250436))) (q (q (w 0x1aec3d681290f9a 0x179c27744b981ee 0x2272277c04b0b5a 0x230a2cac1290976) (w 0x4c324835b01a2 0x1f7c3e483390742 0x652009c04b0c9a 0x34425e852d03da)) (q (w 0x16540258649093e 0x67419e80d50026 0xdbc3ba80e70f22 0x4a407b84b90fb2) (w 0x18fe25c87d913c2 0x196e5aa85331139 0x67400983430c7e 0x1f6409480d501ee))))) (q (q (q (q (w 0x4cc002463f8972 0x1e44259852d03da 0x128424a86a68267 0x21ac25e844f08a6) (w 0x10a43e7805b036a 0x165435d87ad09de 0xdbc3ba819d0026 0x1c6c19c87c901ee)) (q (w 0x3541ad833b067a 0x18fc25c87d90252 0x13bc33b813289df 0x3541b7877501ce) (w 0x1aec3d683430252 0x196c25c87d901ee 0x67425c87d90026 0x4a406a834301ee))) (q (q (w 0x2241d287ca8027 0x1cec33b81890f92 0x1f1c07987910f9a 0xfea07bc1290026) (w 0x16c468e81338bee 0x194c3e483a50f96 0x280c32081a70c9a 0x1a84100820514f2)) (q (w 0x1cec33b834517a2 0x3d407683290f9a 0x1f1c079879101c2 0x14bc09484b70026) (w 0x4e44ee85be833b 0x1bac35885af0842 0x1a841b087d90402 0x32fc20785e70bea)))) (q (q (q (w 0x28cc32e86350c96 0xd1410a86770cb2 0x1cec07b87ad033a 0x38407a83290f9a) (w 0x4a400987c701da 0x260c358813881ef 0x32fc44e820112b2 0xca43e6873b0cfe)) (q (w 0x4a407080f501da 0x57a0cec0130f8e 0x18409387cf0a32 0x4e438d8a0313ba) (w 0x1ac40b581ff0402 0x25643e486a1068a 0x654320864d0c96 0x12dc29781e70562))) (q (q (w 0x3543e6873b0a5a 0x1dd407080f50652 0x12e6079879101da 0x2f44277c7ff0841) (w 0x1f340ce8a33197e 0x4c3e3812901ea 0x12e41a2865d0bea 0x1f1c07b81290652)) (q (w 0x27a07bc2770026 0x347426e80a10382 0x19343e483730f96 0x36142e786411282) (w 0x12c1e681a7024e 0x1f6453c8a030b7e 0x88410082050d62 0x32fc5e886a106c2)))))) (q (q (q (q (q (w 0x3d419487cd0e76 0x1e44076877501c2 0xca407b834501e6 0x3de00987c70252) (w 0x29e450187db0501 0x161c2ed8c10833b 0x36141878641050e 0x4dc56241c18692)) (q (w 0x1a0c357800b0382 0x1f3439d889112b2 0x6ac54c8ac48017 0xca40058a7d07ba) (w 0x1f2404487cb07c6 0x1cec44886e10312 0x34a4314400b8f9a 0x2d5c2fd86190c6e))) (q (q (w 0x7720e0c4710a5e 0x70400586a30976 0x2244390826301da 0x1eb40c4819d04c2) (w 0x1f3407a873b01ee 0x4a400987c701c2 0x1eb40c4819d04ca 0x1f3400987c701ee)) (q (w 0x2f443ae400b8e76 0x1eb40058219197e 0x3d43e6873b01ee 0x1f7c00987c70252) (w 0x4e25b86408017 0x9aa005c6770015 0x277c2b68a0305b6 0x156207bc3290262)))) (q (q (q (w 0x2ec31141298a7a 0x14f416384a70a92 0x13e428287d50eea 0x18a20cec44509e2) (w 0x179c2d0859f0162 0x70620184ce8163 0x11c606a81111415 0x70623884a90381)) (q (w 0x277a238c8c306b5 0x192419384b7989e 0x12e60e087750b16 0x24643e48331096d) (w 0x12a4280852b0972 0x1dd447d85070faa 0x138a25bc42b0382 0x1f542a98131086a))) (q (q (w 0x11438d80c71856 0x674222804b0b16 0x31e25481c10eea 0x32c38d833b1415) (w 0x35426580c70c92 0x31e254842b096e 0x32e6af8c191bbd 0x141c2a4868709d1)) (q (w 0x31c3ef44b78952 0x12e602588d6818f 0x1d0225dc58b1b0d 0x41408c871b0ada) (w 0x27e2265c1c10eea 0x132c3e384e38652 0x12a426989e70faa 0x3a22265c0c70fbe))))) (q (q (q (q (w 0x27419d8c07054e 0x27840bb871b0972 0x134c615852b0232 0x279c3ea84a90a02) (w 0x31c0e087750996 0x27408b898c813b 0x129c638409d818e 0x277c4e587d50f22)) (q (w 0x23843e5867d079e 0x31c0e08775013a 0x27626587c90662 0x1f2c25cc67d10bd) (w 0x1cec55e87911272 0x161e0e087750f9a 0x162e32688b513e5 0x1f1c2c387dd0cee))) (q (q (w 0x132c3e480c7013a 0x141c163409d8fbe 0x132e6a680f0818f 0x1f1c26580c70fa9) (w 0x1dd404e84450b0e 0x32c33240c78382 0x7043ba80c70f92 0x137c0d58554818f)) (q (w 0x1c4409889df0197 0x104c4f384730faa 0x18d431b8597081e 0x1f345f186570c72) (w 0x1dd404e87d9033a 0x132e06387dd0382 0x14602880570559 0xda428880e31275)))) (q (q (q (w 0x53c198886b036a 0x17d4265405782a2 0x31c3ee809d0fb2 0x132e27281c0813b) (w 0x2c344e583710ee9 0xc343d6867d079e 0x217c3e345558d4a 0x1f3439d88d30aaa)) (q (w 0x2ac17145558cfa 0x1eb42aa87d3016a 0x1f3439d867d061a 0x2d635283cf07e2) (w 0x1f3405a817d0fb9 0x195c2fd86dc816b 0x193433c83cf0662 0x1556215871a85c7))) (q (q (w 0x1a022c3c3df10e5 0x1a4c5d48d1d07ae 0x1f246af88d28b2b 0x150c0e045a1816a) (w 0x16840e0cc190eea 0x2d43e48ce30f22 0x29ec6ef45a18fa6 0x360c14245db9abe)) (q (w 0x18fe1eb83668c47 0x21ec13483d51925 0x196e3088b5a84d3 0x1f242d085db0aed) (w 0xf546bf45a1816a 0x177e2f085de8d03 0x1f4c25689ed0015 0x1504280856118d6))))))) (q (q (q (q (q (q (w 0x1cec3d187910fbe 0x1f7405a87c90f9a 0x253c47140b58b42 0x129c28384ce8ac3) (w 0x1aee0e384dc8b43 0x1e4236dc5f517c9 0x2d43e589390382 0x1f3c33b809c8383)) (q (w 0x1e4236ec1c10fba 0x22343ba80e509ca 0x339c500805c8e23 0x514265879113f6) (w 0x1a6c37584230e22 0x17ec237836107c6 0x241c32e87c90bea 0x1f3439d86dd0a5a))) (q (q (w 0x1f7c25980b50f96 0xca41a2888d004a 0x1f3c0ce867717a2 0x15520cec1c10fba) (w 0x19242d687410682 0x17d43ec804b0992 0x241c32e87c90bce 0xd1410a86dd0a5a)) (q (w 0x7043ee83290cee 0x4c44e9419d833a 0x145c3ea87ad0eea 0x336466f815d0383) (w 0x3643ba44238b96 0x1e4423f86a10996 0x1f6426186db0442 0x1f3439d852d0846)))) (q (q (q (w 0x85406a819d088a 0xca41a38345004a 0x14240e0442397a2 0x16b42d78b6d0ba2) (w 0x17d43ec84250b96 0x854211865d0bce 0xca41a380d5068a 0x8541a241c1833a)) (q (w 0x1b6c678865c8847 0x132644680d50bea 0x1dd41a283731481 0x1e44194888d01ca) (w 0x1f2c0e087dd1272 0x7043ee894b016a 0x25820e0ca09033a 0x21042ac854b0a26))) (q (q (w 0x205c30681c08997 0x14040d6419d833a 0x1f7c0ce87c707be 0x6b658b8324833b) (w 0x86c1b48eab0edd 0x24bc3418b8305be 0x2b5464f84370dde 0xda20e0c265147a)) (q (w 0x282210dcb8106be 0x1f3c29e809d018e 0x2d4078409d833a 0x140c35640c78576) (w 0x1f2c06387dd0016 0x31e04e87d3016a 0x140c27582990ee9 0x1f2c091800b09e2))))) (q (q (q (q (w 0x1f1c04e87d3016a 0x23c46c40f1818e 0x67628684eb19ce 0x2d605a8d0b0f95) (w 0x1f4c07887dd0822 0x1f7c06387c7013a 0x31c53d87c681e3 0x1e42063c09d0fa6)) (q (w 0x2c3ee80c7016a 0x1f4c07887d509ea 0x141c4b9400b813a 0x3b463e409d894e) (w 0x167205ac5050bde 0xcec00c40c78462 0x32142d1816d115a 0x153c08b85c5131e))) (q (q (w 0x141c4a440f1917e 0xc962a384e08533 0x113422784930292 0x205407b881e8293) (w 0x35434186d10532 0x87411783470082 0x20343a389a7068a 0x1f8c1d987f90656)) (q (w 0x2c46883bf078a 0x31e2fc80c68533 0xa643bd810b1315 0x204a14cc8d1077e) (w 0xa6614c835f9a16 0xd2a208c8d106bd 0x1fe4195817901aa 0xefc1e287e30766)))) (q (q (q (w 0x20621a5c3df1732 0x203c1df834b102e 0xa641af8411077e 0xddc1a786488533) (w 0x167c47d84a90806 0x19221a5c4a909a6 0xa641e4834f91ea 0x19221afc4a90966)) (q (w 0xd42cf835f06a6 0x197c254834b0c12 0xd4c46e8a5c806b 0x12a41a581050232) (w 0x138c3f1434b8cbe 0x12a432f80350696 0x76c4224035974e 0x1fe471d89e28697))) (q (q (w 0x215a1a9c97901e6 0x233425e435f8c12 0x1046275878c8793 0x138e1d183bd1011) (w 0x1e7a284cabd1a75 0x1e6439980b511a6 0x4c40ce87a08a8f 0x140c2a3879b029a)) (q (w 0x1624418454781da 0xd94050825f0d3a 0x1e6c20283cd11b2 0x8542a380b50386) (w 0xc64469879f0546 0x1ccc65e8a950016 0xdcc3b883310f32 0xdb43c940b58f56)))))) (q (q (q (q (q (w 0x2a05ac7a5016a 0x2c6c1de8793197a 0x2d63d283f1016a 0x193433b89910f49) (w 0x2a05ac0b50f52 0x1b3c1a44547877a 0x15862b086708aab 0x346c00545898a02)) (q (w 0x168e2f385f90b3f 0x19822e2c4910a95 0x183615d85ef92da 0x2a32fc52d0a95) (w 0xc0c20283a38746 0x1e43bb469b85e2 0xab2356c7eb0d3b 0x99445d88a90b0a))) (q (q (w 0x1c46248855a8dbb 0x1c6e06d852f0afd 0x16ec3088b371925 0xe9c46947218b7a) (w 0x7ac24c855c8e77 0x1e4647186748eeb 0x1e443d6c17b0fc1 0x15f42db86110eea)) (q (w 0x1fd42728cdf0fe2 0x16de27588b70866 0x1f9466f84c30fe1 0x1f9c2db87930fea) (w 0x13ac45b87f30a7a 0x1fb428287e709e2 0x1fdc28187eb09fa 0x153622a854c8b6f)))) (q (q (q (w 0xf845e284eb116e 0x1f9c2db87f70eeb 0x140c28287ed0fd6 0x2922dbc4f109fa) (w 0x14cc35080db05c2 0x2f723e3cb6f1b96 0x1344267840f0a5a 0xc1c3d181328f93)) (q (w 0x4ce33c887f0bfa 0x1f8c39f82d107ae 0x1fa2168c1450fca 0x1ebc3e5cc3d05fe) (w 0xb443bb80791bca 0x19443f2873f0fee 0x1ab2168c7e30556 0x1812356c51907be))) (q (q (w 0x29cc4ee47cd9ae6 0x10d427c86350c6e 0x1f4e0568e928f9f 0x132a14bc583052d) (w 0xb9617284cb8576 0x1082265c5190995 0x1bb406a84c10aae 0x4d4026869102be)) (q (w 0x85c1b48285024e 0x13d42508281044a 0x1f9439f87eb170a 0x9940ce87ed088a) (w 0x2c18185190b26 0xcc41b987af077a 0xbbc20283a70fc2 0x2512265c1f30996))))) (q (q (q (q (w 0x14640f984cb07c2 0x18aa172c51905ca 0x2a265c6770bfa 0x614316424d849a) (w 0xbec30b87011b82 0x2cac2cb82ad1436 0x15f4095803f0bea 0x61613289251246)) (q (w 0x155e3c280791099 0x1e22380c58d0031 0x12a463147d580f2 0x916122800a8fb3) (w 0x53e09884f7029d 0x13de0988bf71b25 0x1caa307c2ab0c1d 0x25423edc1150206))) (q (q (w 0x9c27747dd89d6 0x28cc51d864b0902 0x23a013c6590cba 0xb5c1c044ef8a32) (w 0x2a16bc3d914f2 0x19f46de438191d6 0x96c29189ae87b3 0x95e12b800a8fbf)) (q (w 0x1fa62f385fd0b5a 0xe1a3ffc67d1561 0x2e9a270c4e10352 0x211c005483192da) (w 0x19cc2488c44908b 0xb9c0e183cd0ab6 0x21ce33e8307121e 0x2ea434989db0d11)))) (q (q (q (w 0xec43c487710ef2 0x21cc0058609078e 0x198433285e70a02 0x19f4397877d0576) (w 0x2a344c77b0f1a 0x286243dc3bd175a 0x17416b843504d6 0x103c0b086950da2)) (q (w 0x1a0c3c2877f1172 0x16840ae898f13fe 0x35461780dd0ee6 0x269c10a822f043a) (w 0x1e242808979068e 0x2c195878d10f6 0xe9c1de87710ef2 0x1cbc3be8577077e))) (q (q (w 0xb5e3bb82bb0d12 0x15621d3c50118d5 0x211c16b46898a92 0xee4173877a8da3) (w 0x1b4400582d70aee 0xb5e3c689e5079a 0x2aa2335c66b0015 0xc0c09246d18bf2)) (q (w 0x21ee1e1800a824b 0x2f0a456c3030015 0x16f426c87850822 0x104627882651152) (w 0x2f3226cc33b18f5 0x1bb421084810cee 0x12f41c581af0d22 0x18ec397877d097e)))))))) (q (q (q (q (q (q (q (w 0x2ce400f4481888a 0x7b421b81350d42 0x14bc23987710dde 0x1df422284810a66) (w 0x120631e83690e5e 0x8ec169830109b9 0x13042238995050a 0x1b1409c80010182)) (q (w 0x14bc239848b0d5e 0x268c1328369034e 0x6bc5c84447886a 0x111c25f838b0ddb) (w 0x1dc2223c265086a 0xe841db8779098a 0x1df4223877f0902 0x161431d83430e5e))) (q (q (w 0x268c13283cd0b06 0x7bc38344478c7a 0x11ec05782d3092e 0x1fa45e686290c56) (w 0x1cbc22284250cee 0x259c3c640af8af6 0x2bc3bf84350f0a 0x69c21984470f06)) (q (w 0x18f44d183690b7a 0x28f43c484111176 0x2be13282d70f16 0xdea208c68d0509) (w 0x1e2a057c277015e 0x6bc354444785ae 0x1d72240c38b035f 0x161435486590a5e)))) (q (q (q (w 0x22ec1c58bd10c6a 0x19dc4e983470182 0x1cbc3be832904ca 0x2bc16b878b0eee) (w 0x22d633b89fc8d1b 0x1ddc397877d0d1a 0x2be16b878b015e 0x1a366e0801f171d)) (q (w 0x10dc09782fb0aa9 0x22a42c280430d1a 0x327c6d788bb0b7a 0x13722aac2651246) (w 0x1b7401484530926 0x16c6e08d6305f6 0xfc09785830a0a 0x36bc45d89230aaa))) (q (q (w 0xfe05782651152 0xfc13281311151 0x228c005403f815e 0x22b431540af877a) (w 0xd222aac5e70c12 0x7f43f5468d8d2e 0x22b621a85bc8dbb 0x213245bc7ed0fce)) (q (w 0x100c66e484d9202 0x190c5df8022917f 0x223411486ec8047 0x188a376c329068a) (w 0xa1405484490d1a 0x10c1ea830d0c62 0x23cc40b88128d1b 0x22441c58021119b))))) (q (q (q (q (w 0x234618782b90a3e 0x7c2fd80a91921 0x19dc468862b0c62 0xa446648d1901e) (w 0xae428f88910716 0x23441418285061e 0x20644568135101e 0x16146d78a3d102a)) (q (w 0x69c34680431176 0x19dc60785bd1152 0xae6132803f028a 0x233640b836f0fd5) (w 0x22da468c36f0fe1 0x234446688d786de 0x22441c5802911e6 0x28f401f813518de))) (q (q (w 0xae445d85851b5e 0x69c18783490506 0xa1417d8c0f1152 0x23ae13285bd0086) (w 0x8ea041c4e50105 0x4e400080c1111a 0xd2435986c911d6 0xc0c187875305f6)) (q (w 0x18f451e8283050a 0x69c02188bb0b0a 0x51460785bd1152 0x1fb2000c03f04ca) (w 0x18c413f890306de 0x333a475c6770892 0x368c3114903861e 0x18c42fd8449092e)))) (q (q (q (w 0x24be33b89030c56 0x189424b847b1799 0x17ec386493b8cee 0x160c6d7893b0c52) (w 0xbec0f787071176 0x10c01f8145125e 0x22a40d389030b7a 0x18a633b8c0f04ca)) (q (w 0x10d409c80c111d5 0x24bc3a986b30c52 0x10c0d382b90002 0x22ec2de88a90c7a) (w 0xfc0a28265181e 0xae613288ac8003 0x216c40a8cd711ed 0x296460746298016))) (q (q (w 0x1ace01f81f305e2 0xed427189790fe9 0x2c00086b3077a 0x13d41a944e38606) (w 0xd41e188130fc6 0x18243cb86630c12 0x138c40e881919ee 0xc0c13f800b0c52)) (q (w 0x9fe51e8001061a 0x11243118da31bb5 0x9fc2de89030c62 0x9fe01f814504ca) (w 0x1fbc6a08403124d 0x203c40e88190786 0x20ea1a9c7e31026 0x1acc46883bd119a)))))) (q (q (q (q (q (w 0xe2c01488f306a6 0x9e41a48c6f0d06 0x161402181a7026a 0x22ec2de88a90c7a) (w 0x303c01f81451b5e 0x2c17d830f0506 0xc0c18686290572 0x28f4132827f050a)) (q (w 0x3543ec40438002 0x219c53d8853111a 0x349c3fa8519147a 0xfc1de83b51076) (w 0x13ba0d3c00b0002 0x20ec43788d90a02 0x298c51e87f084f3 0xf341b7827911de))) (q (q (w 0xfc0f981a7080a 0xc0c00582f10002 0x28f41af881884ff 0x19f4000827f103a) (w 0x9fe181800b0086 0xef4469822b1099 0x2c45688150c52 0x235c42387e28573)) (q (w 0xae6222800b0572 0x9fc15c88ad10b5 0x401f82650606 0x25213fc0430cfa) (w 0xc5448683ff0a26 0x25413c8404812b 0x99415588ad034e 0x20740f9886f10b6)))) (q (q (q (w 0xfc021867d0002 0x9e613289a4812b 0x2c13c836f0fe9 0x401f881d012a) (w 0x234a000c0430cfa 0x17fc3714095806a 0x1a5431180a90c5a 0x160c1b481350d06)) (q (w 0x26c445688bb0c7a 0x20341ba88470016 0x19f401f814504ee 0xa1402180011b7e) (w 0x99413f801f0502 0x22dc172866e84ff 0xff40d382790fee 0xfc13f836f115a))) (q (q (w 0x42bb800104ca 0xca40578576834f 0x69c40a836f0fda 0xfc021867d0002) (w 0x22ec2c286ec8003 0x514132899b1b5e 0xca401f800109ae 0xf5c34685bc8087)) (q (w 0xd120d3c67d181e 0x9e619486ed0432 0x10c0008ae1181d 0x10c1b7803e8087) (w 0x9fe1e7881e8087 0xfc0a28265034d 0x245a021c043103e 0x339c1e68ca7024e))))) (q (q (q (q (w 0xfc000850f0086 0xdbc0c487f68003 0xcc44d1899b04fe 0x1c82021c64d1642) (w 0x1ad423741a78b66 0x69c32042b99b0a 0xda43098b570572 0x2c84021814504ca)) (q (w 0xcc44d183db0c9a 0x4c43d040438002 0xeec41b41a78ee2 0x13ac289890d034e) (w 0x248c5b442b98ce6 0x430982650f1a 0xb9415c837a85cb 0x10c5ab8e9b0016))) (q (q (w 0x43088277010a 0xf341328369036a 0x193419889a307b6 0x129c2838d228087) (w 0x1372172c813102a 0xb9415c83539972 0x2c09381311246 0x37a466c42e59d36)) (q (w 0x1a843bf81ff07be 0x7c02c8777026a 0x27ec3c287890a5a 0x264432c870d09ba) (w 0xae43398cb909d6 0x2c172877b0f06 0x184413286131d36 0x266c0da89cf0c9a)))) (q (q (q (w 0xda44d183db079a 0x193459082650662 0xec6e0883c80b3 0x13940c2886919be) (w 0xee098885d04ca 0x2f444918cb916d1 0x1e3442a803b0f56 0xda40da800100b2)) (q (w 0xcc44d183db04ca 0xee021864d1642 0x25e41148219035d 0x166198899b1132) (w 0x117c05b802d00e1 0x42c2a584d502be 0x1e4a016c40309ca 0x1b740f9802d06de))) (q (q (w 0x1e5c0f3802c80e3 0x9dc02c80711026 0x5141988369024e 0x16ec26d8640805b) (w 0x8ec00382050272 0xa0400f86af0d9a 0x18844fd847308de 0x195c5e88e9b1972)) (q (w 0xec0a2802d1322 0x43268b210086 0x266c1328369139e 0x2ba4000401f8662) (w 0xb619889a3079a 0xb413f836f0fed 0x234a01dc3311346 0x10e4378855015e))))))) (q (q (q (q (q (q (w 0x147c0af804d1cbd 0x20b44298c210806 0x144c4868405015e 0x9940f980430ce6) (w 0x269c00583cd0662 0x25440c404394f6 0x3540218813103a 0x25e4115888d14f6)) (q (w 0x273c00086110076 0xda4093899b1346 0xee00f82650662 0x10e1e6866f04fd) (w 0x21bc3d58d01126d 0x184401d8043005a 0x7c19889a30002 0xee49c8180805b))) (q (q (w 0x21bc3d58d0103da 0x7b424d803a8087 0xec71e878a8077 0x10c33984eb034e) (w 0x9fc0988ac28077 0x1fda021c3cd0ef6 0x1e344378abd0aea 0xb4021803b1372)) (q (w 0x43088277003e 0x9941b489cf06fe 0xb619889a3079a 0x2a01dc42b0031) (w 0x1d7426640438106 0x1fdc452847f0442 0x130c32e89990eda 0x1662fa8c1d0db6)))) (q (q (q (w 0x29e2038c2c30015 0x2a041c2dd05be 0x15ac0054095853e 0x156a05bc7d7015f) (w 0x13ac2ac4135893a 0x141c27441818a0e 0x6be15d87dc830b 0x1a0a11dc92d0015)) (q (w 0x13dc377814f009e 0x28c419983350872 0x284a14fc13117f2 0xa241a440db81b6) (w 0x329c18082f31122 0x20fc6e08aa5044a 0xa26132805b1ac6 0x10dc4fb81ab07b9))) (q (q (w 0x1e431e83310b76 0x6ae16f86df0dde 0x4bc15683010115 0x1a0c16f81ab06d2) (w 0x85c1328c9f044a 0x16ec09884368117 0x1bbc0458c9306d6 0x327c11282170d06)) (q (w 0x2e0c0d5408b84ca 0x13c3b78ca706d2 0x22c1418eab08c2 0x327c00085030512) (w 0x15459f404f84ca 0x26fc21d87d28117 0x53e281805b029e 0x22aa0d5ce350015))))) (q (q (q (q (w 0x6742e942178672 0x49c5598270833b 0x2a138c9a3194e 0xf040054283876a) (w 0xae61d7800a8513 0x2a161c3bb0015 0xc6c00542498492 0x96612c800a85bb)) (q (w 0x2a12ac2550015 0x92c00542438486 0xb961d4800a8497 0x2a179c3b10015) (w 0xaac1e543018c12 0xb2e165800a8637 0x2a162c2c50015 0x225c00542c98592))) (q (q (w 0xa9e15582a686bf 0xc8a152c2ab0549 0xaac19043238556 0x20615580808643) (w 0x2a12ec2ab04b9 0xf1c00543198632 0xa86150800a86d7 0x2a03fc07f0015)) (q (w 0xc5400542bf857e 0xb06160800a862b 0x2a03ec07d0015 0x281c005437f923e) (w 0xea652b800a8717 0x2a09dc13b0015 0xaac59943af921a 0xed6594800a8763)))) (q (q (q (w 0x2a1ddcb790015 0x23e400543bd9716 0x5d615581748783 0x2a1e1c96b0015) (w 0x321c00543c798ce 0xf6e4e8800a8797 0x2a1ffccab0015 0x33dc0054437929a)) (q (w 0x1126533800a8873 0x2a24dcd670015 0x35b400544db8ec2 0x13a669a800a89c7) (w 0x2a277cc790015 0x362c005451f99fe 0x160e709800a8ad7 0x378a2c2c2ab1a09))) (q (q (w 0x247400545b38556 0x16f65a4800a8b77 0x2a304c2ab1bc9 0x31b400541998332) (w 0x83e155820e8c27 0x2a310cdf70015 0x363c00546298dca 0x8f611e800a8c5b)) (q (w 0x2a331c74d0015 0x3bc00542b7856e 0x1a361558c3a81df 0x2a0b9c1730015) (w 0x2444005431f863e 0x1ace613800a8d5f 0x2a35acd210015 0x20a400546cd91fe)))))) (q (q (q (q (q (w 0x1b8e499800a8dbf 0x2a372c93f0015 0x378400546ed9256 0x1c366fc800a8ddf) (w 0xa62078c2ab01e1 0xaac4b742998556 0x2e427800a8557 0x21bc390c87b11a5)) (q (w 0x1d4e14185768e9b 0x223a3b0c7d51031 0x4446f4476f84aa 0x16ec3b7835a8fa7) (w 0x954121888e8edf 0x2a043b784d28487 0x107407589c484ab 0x95c12487c081d7))) (q (q (w 0x1f663b088508fab 0x1f7617282830ff1 0x12fe25180df097d 0x207a351c4150d45) (w 0x1eca3f7c67d13ca 0x277c3bd83711346 0xfb41778d1f102a 0x34406781b708c6)) (q (w 0xcc43f783cd12ea 0x207c2bb83c50ff2 0x34633e8677103a 0x1274291845d0b55) (w 0xbbc4d485590c3a 0x12c433689551186 0xaec068852b0c86 0x207c2808677103a)))) (q (q (q (w 0x3463f7888b0cfa 0x18763bf80791065 0x1fbe3c5807910a5 0x66a31fc1370c7d) (w 0x202a414c1ed0586 0x19e469e48378dda 0x7041328924907f 0xcf408283da8383)) (q (w 0x1ad432283da908f 0x9ec142484d8232 0x213e41785630f8a 0x225e120826d0525) (w 0x40c3fb8d650e51 0x229606a8115022e 0x22a6121835909a1 0x22ae48c88f50731))) (q (q (w 0x816102857f0cfd 0x144c42083af0751 0x7c22bfc8fd0b26 0x38fc4bb48ad85de) (w 0x15d43c948b78002 0x22de3d288b70456 0x22ee30880150f55 0x1dc41b68dc90f25)) (q (w 0x22de45b878f06e6 0x1eaa461c2bb1d19 0x2c6c2bb48cd87c6 0xdcc3c748d187e2) (w 0x12cc14889a711af 0x22dc1e088d98656 0x230c3ca88d10f26 0x1e0410c878e916f))))) (q (q (q (q (w 0x1e643998885015e 0x226407a89790c9a 0xa440f988d90cee 0x22dc3d484b30656) (w 0x9e409b83dc8f03 0x9944e98a630106 0x31bc37040838002 0x1ccc1948083068a)) (q (w 0x37243c783f10f32 0x69a041c7811b1a 0x1e543d583e319ce 0x70c281814d0f02) (w 0x2bc0f9877101da 0x19dc04188b70f52 0x242041c8b70f52 0x1ccc04182798cee))) (q (q (w 0x20e45b87a90f32 0x25f21eec36d0f1d 0x184400a46e1916e 0x1e3c00f80010f2a) (w 0x22dc3d486e106da 0x20e3d580830f26 0x12d466283330c81 0x165c4308b8d0382)) (q (w 0x7062be89771392 0x2c2c18683d70821 0x1e41328ddd1a3a 0xac400944118cf2) (w 0x38641948d8d111a 0xac61b887928027 0x1ccc208878f0026 0x20c3cb80790ee2)))) (q (q (q (w 0x242009c6530a5e 0x35440844118cf2 0x19643268a3b0f2a 0x4c04187970cf2) (w 0x8044ee8138896b 0x9c4ac86a10d62 0x3d431c8635068a 0x19642fa85fb0bd6)) (q (w 0x12d43c98a1f1b1a 0x1e43cc87330026 0x4e04187970cf2 0x19e41868c6f0ebd) (w 0x13fc2b0879a804f 0x1e843d584f109d6 0x1e43b8801309ea 0x1e52009c0830f2e))) (q (q (w 0x1ccc00984b585c6 0x4e04187970f32 0x1eaa2b0c3710f1d 0x9c4320c3cd0cea) (w 0x1eaa138c0010c22 0x9c42b0465389d6 0x1e43b8850f0ca6 0x9c63c980830f2e)) (q (w 0x6a4297864b070d 0x13cc518865d0cae 0x19e43cc879b1a8e 0x20c3cb84f50026) (w 0xc3468b8b0a8353 0x4132868108d2 0x192c31f84730ac2 0x197432b852f0c72))))))))) (q (q (q (q (q (q (q (q (w 0x1e6439982710f42 0x1e5c33c80790ee2 0x9c63c980130106 0x11ac24885b10c65) (w 0x12428c806b0ba2 0x4e409b84d70352 0x1ac403c87711406 0x8e4100878f0f4a)) (q (w 0x1b24637834701ea 0x19742978959183e 0x1ccc3cc80911b1a 0x4c32b8639068a) (w 0x9c404187970cf2 0x86419683448027 0x4e61c987a88093 0x27bc51584e314fd))) (q (q (w 0x273c3ca81390f26 0x1ea404187970f1e 0xf3c53c41a98026 0x19fc27182670f2a) (w 0x99e2c787990e66 0x9c600982bb0f51 0xcb62f3850110e5 0x1eac13382710cc2)) (q (w 0x6a413b80130f52 0x223407a89ef1b1a 0x1e52133c0830f2e 0xaec42f86650bb6) (w 0x1ea43cc87330cfa 0x228404187970026 0xac419482670f4a 0x1e5c03c87710352)))) (q (q (q (w 0xf5c26e40138106 0x6a63278a888107 0x151c51588d70521 0x1e5419585770966) (w 0x99c25c879684cf 0x99e3ca87990e66 0x19444cf8cd10f29 0x15dc13387931636)) (q (w 0x1e4c194827484cf 0x1e5c1b9879707ba 0xfc40d742718f1e 0x6be3d580790ee2) (w 0xbcc20a8c3f149d 0x6be13381af0f42 0x1eac13385190b11 0x1e4c5d681af0f36))) (q (q (w 0x1e43b8878f06e2 0x18443c841af84e2 0xd2462f80a10a02 0xc1c68e83d707f6) (w 0x22442f3867d05ce 0x1eac10a821d0ed6 0x136c1a28d8d1c46 0x1e4c19481af0f4a)) (q (w 0x9c403c877106e2 0x4c3cc87330f1e 0xf8c10741af84ce 0x28ac35b8792841f) (w 0x4c02581af04ce 0x9c63d2826709c6 0x4e613386510271 0x1e4c0d7889b04e1))))) (q (q (q (q (w 0x2b431841398272 0xf5c2d884dd07f6 0x47c30c820114f2 0x4c19489ef1a3a) (w 0x11dc39286c90122 0x2f4465f8361037a 0x19dc3cc8d8d0e66 0xd8401381390f52)) (q (w 0x1ccc6c68cbf17a2 0x4e43d486770f32 0xcc1b04027828a 0xce6c68cbf17a2) (w 0x19c408fc513075d 0x1e541f181f30276 0x1e643998a2b0312 0x1e5c09c87a90cee))) (q (q (w 0x24405741af804e 0x1e5c0d7878f03e6 0x19dc3cc8733004e 0x1e82013c1390f52) (w 0x19c4673855313ee 0x1e5403c879707c6 0x9c3b880ed1132 0x4f400c40278f56)) (q (w 0xe8410740ed8aca 0x3a6c3ca80270f26 0x4f609c87a90cee 0x74c043861918bd) (w 0x11dc0d086c30e4a 0x2f441fa83fb0912 0x17f433b8307197e 0x6bc09e8796835f)))) (q (q (q (w 0x1ea400987990f56 0x83c3d5413d8272 0x1e43cb82ed037b 0x19dc74d8795027a) (w 0x9c3c981390f52 0x19c408f83a8827b 0x25408fc3e31082 0x2d543c981d38e2a)) (q (w 0x114a133c13d004e 0x16c26e8271892a 0x1dc443581b509fe 0xdbc3c7879b081e) (w 0x95c04b861b0b5a 0x17d42f587a50096 0x4c3cc87330bce 0x2d5c09e80270f26))) (q (q (w 0x4e43d486770c9a 0x78400283dc812f 0x19dc00984b3028a 0x1e4c13381390f52) (w 0xdbc3b841e1804e 0x14b4013879303c2 0x1e5432680970caa 0x4e43d4867704ce)) (q (w 0x1ea43cc817c812f 0x78604b87970272 0x154c3298e090f41 0x99e00987990e66) (w 0x125c13380a10f21 0x224429787050d46 0x2cac3cc8733122a 0x18ac30886331936)))))) (q (q (q (q (q (w 0x1ea433b830d0bea 0x67c0f742758272 0x190405083f906ce 0x199a0cfc7330f22) (w 0x194c13387a109fe 0x1864393819f0aa6 0xcd425186810bbe 0x326c315861104ea)) (q (w 0x1ea433b85f51656 0x7843ca80130272 0x1e4c1b8878f061a 0x1e5c03c8771004e) (w 0x32a209cc7ab012e 0x3f4396819f8542 0x4c02583ff1236 0x9c3c982e50672))) (q (q (w 0x4c09c87a48027 0x1e43b881e10f2a 0x4f43d580970f2e 0x9e30785b48027) (w 0x4e612880978b7e 0x1e7a09ec30d0d49 0x1e520f0c0131262 0x782133c797027a)) (q (w 0xdea13ac26705ca 0x366464742918222 0x18cc5958be703ba 0xffc3d282b18bea) (w 0x1cb414380bf04ea 0xa441c585bb042a 0xc3413382e502e6 0x4c3cf873304ee)))) (q (q (q (w 0x2302133c7970cfa 0x168213ac6ef047a 0x1c0432442918abe 0xa441a881050232) (w 0x35343d487a1094e 0x1dc413a879502fa 0x1e64133878f06e2 0x99e3cb80130f3e)) (q (w 0x4c3d48d5b06ad 0x1e64399884284eb 0xd46183867d0026 0x9d41ad820b1b71) (w 0x1ea41d6858d0676 0x99c668879506a2 0x5fc3d242758f2e 0xd5e33e801304b6))) (q (q (w 0xd5c12e888f08c5 0x976009879f0f1e 0x9444478aed0f49 0xd6c10a825d049e) (w 0xeb413a83391182 0x33443ca83510f52 0x4c3cf879704ce 0xb3c1e8886484bb)) (q (w 0x1e6439984b884cf 0x1e7c254874084eb 0x1e4c13a87950026 0x1aa213ac79704ba) (w 0xa1c00e832f0296 0x88c65688a31a7a 0x2aec74e8b0a8297 0x1cb435a85e7061a))))) (q (q (q (q (w 0x1e6439986a9017e 0x8a410c80130f3e 0x1e4a167c27714fe 0x9d4167825d111a) (w 0x1e4c13b8a7f0096 0xdf2167c79704ba 0x97413b82cf028a 0x1e52167c7970cfa)) (q (w 0x1ea44478885069e 0xadc26d89890bce 0x4c3cf804b0b7e 0x11fc26642b784ea) (w 0xd3e36d832f8cba 0x4c3cc85f5183a 0xbcc49843518cfa 0x4c3cf83578f52))) (q (q (w 0xadc1a887a486fb 0x1e5c167878f0cf2 0xdf442f8794856f 0x1e6439982b70cfa) (w 0xade3cb825d0f26 0x223a167c0131045 0x195c2f386490d6a 0x19e41a283270c72)) (q (w 0x1e7c02584e30f52 0x25e43ca82750026 0x9743c98797056e 0xadc33c8e7a86a3) (w 0x1e9412e87930f2e 0x25e43ca837d06a2 0xade12e8793056e 0x1e7c1a8c4a908c5)))) (q (q (q (w 0x1e4c1a283270026 0xf765d687a486fb 0xd221bec79306fa 0x18ac0d080ad05be) (w 0xc1c17383fb0c66 0x1cb405f88910cfa 0x16fc02585e71312 0x8c43c787a50ed6)) (q (w 0x854111822f043a 0x1e4c13a82b706fa 0x1e7c3cc873304ba 0x1eaa0d0c7970026) (w 0x179c31984911352 0x126024814a84bb 0x1ea412e8ba70f3d 0x1e6400987331092))) (q (q (w 0x19f418383fb0386 0xbfc024414b8f2e 0x133423d8d108093 0x9d6183884884bb) (w 0x211c39686450d69 0x267c1bf849b0602 0xffc3ca82e30f52 0x1e7c3cb87990e66)) (q (w 0xb7e0a582b78026 0x1e7c3d48cd509d1 0x19143b3437d8026 0x684007872d0d6a) (w 0x52c1e180130f3e 0x134c21588aa801f 0x179c32e852d0952 0x1eac1e683c3001e))))))) (q (q (q (q (q (q (w 0x4c3cf837d0156 0x1e6442f87950296 0x1e5c33e82df0f26 0x97444e400f8e66) (w 0x4c3cc8d470f9e 0x141c3d0437d8f36 0x4c3cf84f106fa 0x13e41be43f98342)) (q (w 0xfe426784a70f42 0x4c3cf815d0f36 0xbcc3d48bd1049a 0x217c3ca800f0156) (w 0x1ccc16f87930f32 0x6843cb867d0296 0x8e400380f886fb 0xfec35586c903a2))) (q (q (w 0x17ec174895909ba 0xdf429686590cba 0x1ea41eb802517a2 0xbcc055834713de) (w 0x9a442f8795001e 0x68400987990e66 0x52c3cb867d0b1e 0xb7c3c9832904ee)) (q (w 0x12045b282ac800f 0x274c1ea82190452 0x22344f782650156 0xbe458089e8801f) (w 0x3e64bc82290432 0x6843cc8733001d 0x1c3c7867d0026 0xadc3c940078f2e)))) (q (q (q (w 0x2372003c14b000e 0x230425481d18676 0x1e4a10cc0130f3e 0x1c06a82191132) (w 0x68e0d180068433 0x230411d86d912bd 0x1e540d187930222 0x52c009879f0432)) (q (w 0x12ec3ca41a3800e 0x1e5c33e88c1110a 0x1e7c25485e7000e 0x68c18087a90026) (w 0x11e43c942198296 0x179c18087a90432 0x52c00380d50346 0xd1a003c7970cfa))) (q (q (w 0x1c3d28679142e 0x22643ca83570f2e 0x52e009879f01aa 0x1ea45d385e71795) (w 0x6842be80130f3e 0x1e4c0a580070f4a 0x52c0038d128297 0x68c19785968347)) (q (w 0x6842be80130f32 0x1e5c0a58679183a 0x12d20a5c0070f4a 0x1e5c3cc87330776) (w 0x68e0a580130f3e 0x1e7c3288b0d1261 0x1e1a10cc14b0026 0xf3447182770142))))) (q (q (q (q (w 0x7fc3d583c306f6 0x68c1c587711182 0x25dc44282150f2a 0x1e940d087990e66) (w 0x1ea433c8343000e 0x4c3cf87970432 0x1c3d285f50296 0x1e520d1c2190f52)) (q (w 0x19e40d182e513aa 0x1e5c0a582190f52 0x1120a5c0070f4a 0x68e4b385070eea) (w 0x52c00385f90f49 0x1c2c606853a8433 0x11fc20f88050dd6 0x178425286c08453))) (q (q (w 0x1e8438588631122 0x8a44f384cd0a6e 0x2e3410f840f08fe 0x1e6439985990b2e) (w 0x6842be80130f3e 0x14b40a580070f4a 0x8a63cb82190cfa 0x1e3c2b683710ee1)) (q (w 0x8642b38aad0f26 0x1144b387a10296 0x684009879f088a 0x1dc211dc0070f4a) (w 0x13543ca81111a9a 0x1e4c20783df075a 0x1e842b385970f36 0x208c0d182190476)))) (q (q (q (w 0x25ec47287a90abe 0x15f43cb80130f3e 0x52c00387a50342 0x37ca003c7ab0452) (w 0x416009879f020a 0xa841d188e71745 0x3fc44c872d0f2a 0x1e4c28b80d5021e)) (q (w 0x4c3cf800706de 0x4c254879e821f 0x68674d82ec8297 0x1c1f8879316aa) (w 0x228c04b878e8347 0x133204bc345042a 0x21dc3ca4219890a 0x1e641948097023e))) (q (q (w 0x68c00386510026 0x212a04bc0070b26 0x83c2bf41a3890a 0x19640d18656841f) (w 0x83c3ca864d0f32 0x1eac0098007012e 0x1e6c6a3825c812f 0x1e3c26a815d09e2)) (q (w 0xd1445180d5042a 0x197431c852d068e 0x339c3d085fd0cae 0x1e6418d8c0d07c6) (w 0x25c32880130f3e 0x68e00387ab0f26 0x68c1d1858b0f29 0x1e4c009879f000e)))))) (q (q (q (q (q (w 0x256470f83a28347 0x11f400e87951aaa 0x241c32e8659143e 0x13e412e844d089e) (w 0x259c3d08d4711d2 0x103c212879b008a 0x1ccc3c987ab0346 0x1c009879f0f32)) (q (w 0x684141401d812e 0x7600383f1003a 0x1a022c4cd120d 0x22143ca801d037a) (w 0x13f40a641a18bfa 0x18a43b881a70386 0x134406a8105021e 0x1c21283df0296))) (q (q (w 0x4163d080130f3e 0xdcc5e689b50f1d 0x15b46ff877104ba 0x4143cd8d4709f2) (w 0xf8c67383c30f42 0x7400380130f32 0x4163d580970342 0x1c3c788bb0001)) (q (w 0x21041d487aa821f 0x1e520a5c2c5012a 0x25c3c7801f021e 0x4142f3814a812f) (w 0x68418c824d003a 0x86432b401d800e 0x7443a8794820b 0x2f440098799012e)))) (q (q (q (w 0x1ea41e08006803b 0x1cec0034097803a 0x743d480130f3e 0x52e00e81e0821f) (w 0x6862078ad90161 0x68424888411351 0x2e6427887ab0b26 0x5743cd876b0eaa)) (q (w 0x269c3c7834701aa 0xcac1a28215012e 0x2c6c3c9810f0f2a 0x150c00383f10296) (w 0x743d480130f3e 0x103c0a486a88347 0x351c27c898f1aaa 0x1e6439982910f42))) (q (q (w 0x5743cd821d045e 0x269c3c7834701aa 0xa5c1958345042a 0x43c3ca80970346) (w 0xfc40a58b1b0f26 0x4c3cf8543000e 0x3da00ec01d0f52 0x100c3b88041160a)) (q (w 0x3541488b990f42 0x27bc1a3822f043a 0x205c4d3832b0f36 0x238415587930f2a) (w 0x1e6439987ab0abe 0x1c1e080130f3e 0x1e5200ec01d12fa 0x1c1e683e304fa))))) (q (q (q (q (w 0x1eac15e8006812f 0x7405a87950746 0x743d28bad000e 0x92c30582c481ef) (w 0x1cb44698bad0632 0xd041c7833f072a 0x1e94009879f01ee 0x1c00e80b50f2a)) (q (w 0x25408f87aa81ef 0x2d43ca83a30736 0xf72087c007003a 0x3dc087414b803a) (w 0x2d43ca88cd0296 0x1e9205ac007003a 0x7405a8a7f1c82 0x1c2a382ce816b))) (q (q (w 0x1e945d680b50f52 0x2c6c46940b5803a 0x2d43c9800707e2 0x1a07bc0130f3e) (w 0x43e05a879306da 0x35429f849f0f91 0x29404b840509be 0x1e840d383af09fa)) (q (w 0xfc42a984eb0a26 0x1dc443585f50f3e 0x74c3ca81b506de 0x19dc009817f16aa) (w 0x743d280f70f52 0x2d43c987ab0e66 0x296087878f000e 0x170431588411671)))) (q (q (q (w 0x69a0a5c6730c22 0x52c04b84010302 0xb432a852d014a 0xdbc0e987950c9a) (w 0x43c3c7817f16aa 0x3dc3d486770bea 0x1e9405a87930f56 0x4c3cf8007003a)) (q (w 0x4e2a88568800f 0x15a43d8836d0fc1 0x216c7038808803b 0x14cc48a40978f16) (w 0xf1407840a58bea 0x3c633e817e816b 0x3de2b184b30f8a 0x103c2968bc90b35))) (q (q (w 0x85412188a9099e 0x1db4171880b0776 0x43e33e8111105e 0x3de28b80f70e9a) (w 0x85405f82b1050d 0xf2c70181730032 0x2afc44280071016 0x1db4390886f0bea)) (q (w 0x158c3e2830d0966 0x3c407b878d0cfa 0x3de2b187c50966 0x304430c841d1961) (w 0x1e42fc83d90b3a 0xa1c13185f1044e 0x21542228281132e 0x1f1417f822701ee)))))))) (q (q (q (q (q (w 0x52e434867d0ac6 0x60648c82bf0739 0x68e19c837f0716 0xfbc023809305d5) (w 0x63c23684670786 0x55c0ac8d9706b2 0x179c31984910346 0x146421882bb0cd2)) (q (w 0x202c19c831f07e2 0xc345898d3710de 0x20bc3b687a30cfa 0x1e43c685630f8a) (w 0x52c43480f710aa 0x24e1448bb6808f 0x124403c89210f19 0x1ca403f806282b3))) (q (q (w 0x245410a840f017e 0x56429681dd17ba 0xb8c319880b086e 0x46c049886f0bea) (w 0xc3433e8047000e 0x215403c878d0296 0x20bc3b683f101ee 0x11e2b187c510d2)) (q (w 0x1934031c67718b5 0x1a049c6ed1016 0x20bc04980f78986 0x24e296886f088a) (w 0x24c44783df1195 0x20bc1e580f68237 0x109c12a40f7888a 0xa0c07b811b0232)))) (q (q (q (w 0x1a07bc09310de 0x14042811b83da 0x21542b187c51016 0x12fc052414b8cee) (w 0x52c37680070a66 0x1db43c685030cee 0x21542b187c5105e 0x24c07b815986de)) (q (w 0x24e40f875310de 0x1f1a07bce31000d 0x19dc03184e7055a 0x1e3404585031252) (w 0x20bc3b6841d06de 0x167459585f1103e 0x2b8c31a863d044e 0x24c718886f0c06))) (q (q (w 0x5fa031c5630f8a 0x158c3e2818f8cee 0x38c443780630347 0x18e02388690126) (w 0x89c30185331359 0x23542b187c5034f 0x207c0498063000e 0x77a031c869008e)) (q (w 0x18e0318855008e 0x24c031848710dd 0x158c3e28869008e 0xa0c0c38254808f) (w 0xbec42740638bea 0x4bc09581cb0fa2 0x45c4d989bf000e 0x103c20c806301aa))))) (q (q (q (q (w 0x17d45958677105e 0x68c023883d00b6 0x21a425985630f8a 0x21a43c68a910db6) (w 0xdbc4378677008e 0x24e301883480c7 0x21a45b5852d02b1 0x11c41e885509fe)) (q (w 0x18c42a80930bea 0x21bc023883d10d2 0x227a031c5630f8a 0x1054031881f0cf2) (w 0x21a44378047107a 0x4240f383c68127 0x24c2968533000e 0x19e46da80790f1a))) (q (q (w 0x207c3b682e31016 0x1f14434886f00c6 0x43a049c82f0ac6 0x1f1433c8db50806) (w 0x24c42a837b0ac6 0x21bc4348063103e 0x3c439040638ac6 0x1f14031886910aa)) (q (w 0x4f43e240938ac6 0x81a078c80b0ac6 0x3c4087c5a31aea 0x20f4434809309fe) (w 0x18c46d8063008e 0x2d45978006808f 0x15d440f807910aa 0x18e3c680470356)))) (q (q (q (w 0x18a049c29f10b9 0x3c646480b586de 0xaba09ec4e3008d 0x1a0c14a8075044a) (w 0xf341eb8469072e 0x12fc5588ba91a3a 0x20bc3b6852d1a02 0xf344634075861a)) (q (w 0x55c0ad855d1562 0x5d4394824706b6 0x1d44b186050922 0xeb448d813d1362) (w 0xc34589880b0672 0x207c07887c5008e 0x1d60318563016a 0x2ea430086970c45))) (q (w 0xd6c08480071a7a 0x9a45f4813d042a 0x202c19c83ad061a 0x21742e9802d04ca) (w 0x1d427f84f5107a 0x514023876d01e2 0x158c05a881f0f8a 0x7580c6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7382818857),(2,66498742336049359281455145),(3,1277980),(5,139104060088364),(6,122060287901856),(7,2596403470305384077489935302754310),(9,837725059585220637),(10,140203706032315),(12,10872832132),(14,7121280937511807680541),(15,576529478692855849),(17,1031449123533430937),(19,9298203974168252039213),(21,3136275280045185146885),(22,70375656874025),(23,66498779261074249299894405),(24,1338799979950018800216235059494916),(25,38690238296528816745816070),(26,9335083942722575769664),(29,1031441425877975186),(30,11274821639),(31,83570266529833),(32,3556974611),(33,972894630051029036),(34,316950432900008395316880957468),(35,17047519413),(36,2596356423143688097237916855795718),(37,15369789542),(39,31132976098831549042204678),(40,22065331385368988333826057),(43,14622846751142073809303465279652691974),(44,76773430949924966591168578),(46,653658939804252231110171492356),(47,9740205143287027277828),(49,139654956753048),(50,62870636635070971071570060),(51,905319193217540233),(54,1031441426146566246),(55,900803498022609028),(56,6936768498718703976492),(58,139654956752981),(59,737835537376152736075700518941),(60,5704785945),(61,56825417187140972093513861),(62,86321394720812),(63,86321126219820),(64,79174300631085),(65,262466260354336282576077062150),(66,576529477484896285),(68,37782068106723005424803846),(69,202684525636165649),(70,999917328870744262),(71,999917878022512785),(72,38690238296528816745848838),(73,42207329554392627940686484787370860550),(74,102816082649132),(75,9298122885734654246974),(76,1071984269831225446),(77,1044959371652808806),(78,14430150806),(79,11678236816),(81,463922444504809545),(82,2596457944805748348356007571898374),(83,576521230342291473),(85,4722663756183340752902),(87,477895938183570137258234650668),(88,71637304312773574281445456),(90,139654956851381),(91,32071053521713615375724209199196291078),(93,122060556402833),(99,55529901039661),(100,855787295843983507),(101,12913117216198153986070),(104,1031429880267841665),(109,396363498130661384),(117,3726638666388198334469),(118,7933005268139209949286),(119,97318121750572),(123,16980025372),(124,316932599731423462855624826886),(130,316950433490403294214445613084),(135,76471457988115926470008905),(141,12953329692),(143,1148524020402339884),(144,7822230220408129495172),(145,995364242830393397),(146,576521232221315113),(148,122060287942816),(150,138850825917760837328382043543091323912196),(153,37781367125933608174551046),(154,999920076978389136),(156,9298190436981426405421),(157,435803255584167921488086081580),(159,8191327264457341788313),(160,7969961829224420671634),(161,14362566807),(164,144294346847181938505214521418446631124996),(165,628940038699340768501025669245),(167,807167736358743390123272077329),(170,1044959369504800839),(174,69219120699707185345888404),(177,382838405865873427),(179,4645199215798449725497730837487738),(184,563005483121025065),(185,959369537114906668),(189,8389435451),(190,68723906453563),(191,576516283278139433),(192,586840405034676152895022333996),(193,28110772063615235758661640),(194,999917329072144534),(195,121504625827948),(196,316950432125164070081065721862),(197,46732801359897),(198,64382236712511820130320531),(199,563005484396027945),(204,8117414171977022865452),(206,1031442525658292326),(207,8338775100862946893868),(208,586852796893036869697302822985),(210,4362584112),(211,4612140928722016739357),(212,481940690969255986),(214,1785015467110692379225905952923668),(215,309515840565989007611914321944),(216,864796144299262113),(217,10805829785),(218,3959808041),(223,120960373481631),(224,1360492476208737056433498023257499504000311302),(232,125908175724707),(233,9408708775686597681196),(235,56826413320329801267052684),(237,10805829789),(243,10805813401),(245,10805813393),(246,12953329821),(247,1841997538375368710),(248,11678261401),(249,12953329817),(250,12953329809),(252,8560307181928007909478),(253,68726054076475),(254,14228562004),(258,2008146737596386267056757635334148),(259,139102986395829),(260,8560307172579944472678),(262,1031448572972048517),(264,7969898772232433442952),(267,842272647127736468),(269,3468384250455910457366),(286,842266049990410284),(290,125905155678252),(292,99517145063468),(293,92919806599212),(294,125905424130092),(297,71335072956957907634782341),(298,66498779274588898083373100),(299,125906229436460),(300,125905155432492),(307,1427385177749645408140262750821829000237826054),(309,10847144907794660253730),(310,92919941062758),(311,96218610196582),(312,396356903946559496),(313,1139513520800637076),(314,4612064357084333187078),(316,4612068860683155251206),(317,19948788832312304915841028),(319,139650862145595),(321,106115557138476),(324,103915996815404),(326,65288230010875998232543282),(327,48384350642198),(332,1139497023025184813),(333,9999704117),(334,360328107062009881),(336,102815814148140),(337,382835108740366361),(338,95668988559405),(339,102266259726381),(346,454905896783683620),(348,103916399468588),(349,2072797),(352,130303604662316),(353,106115556941868),(355,8412706208291262996680),(356,8707709972990349377580),(357,8707709976288884260908),(360,864790092890669101),(362,70376193794095),(363,16979787800),(364,14610397835856993337373),(366,97318121644076),(368,396351403905458196),(369,562986241667588102),(370,103916399665196),(371,4362584109),(374,851279839670779932),(377,139100906020908),(378,316932599731423462855893262342),(379,68726255165485),(384,139104127590444),(386,70373106507801),(388,8389091373),(389,463906498498666504),(393,328798509677707289),(394,106114751782956),(395,106114751733918),(396,106114751733804),(398,8389492795),(399,6936791021114149085228),(400,797232802831663149),(401,864788446912315437),(402,2150153321730932088854846373937156),(406,1148548211871850541),(411,549494685379813411),(420,1783450743219552262),(421,11678261405),(423,316950432973894464548624678940),(424,125908377026662),(425,2596457946316204556521453215940614),(426,2596457944805268733023286873759750),(431,71333560170801135491317804),(432,217710416461890),(437,139100905775148),(447,1139510222467006508),(448,1139536614571606060),(449,2596450506586673826678903222247430),(451,477433792404406302),(453,842272647127662636),(457,16980074677),(465,106115557187628),(467,1148538865352925341),(471,106114751643692),(472,105556404969513),(474,815241703044833324),(477,7859155248047396692012),(478,76169337240729098476552236),(480,139103590424620),(481,855787295844098092),(483,76774906955182486582362156),(484,17614137143736810661759566212719755268),(492,60479918055469),(493,8449455562006669197356),(495,14564368585),(496,16980353237),(511,1031427131152957484),(513,14564368537),(520,37782068106723005424836614),(527,11953868503918762827780),(528,11953940561512800755716),(529,11073396786),(535,8412706206641659748499),(539,102815277228076),(540,139103590129708),(541,179227241136199),(542,118210990497894),(543,14362935495),(544,1071984269830963302),(545,1071980969417031782),(547,10201563160),(548,139102516387884),(552,9371653138705367507013),(557,68726255484964),(560,61026049794084),(562,19948788832309556472315908),(564,1765436344710070278),(567,224307486228546),(568,8449455562006669197458),(569,216061149020226),(571,222658218786882),(577,68915856024422285364953133),(581,213862125764674),(582,2150153321126469070958941907877904),(583,1769970184598601764),(587,1513254010118275088),(588,14027399313),(603,120960709206168),(604,297273313494212614),(605,125908175773859),(609,563005483590893597),(610,68725181472797),(611,7859159754945089142931),(612,7969952776940289826869),(613,68726859104301),(614,3911128624576359579676),(620,1031427680908894356),(621,1139536611148349484),(622,32039338422149743168847878),(624,262472003563735280947053510722),(625,139103590375468),(626,14832803997),(627,19949563645109044401799172),(628,1139536614571597868),(629,17114587351),(631,71333560125761289786007596),(635,16949442013730057892472228962055135238),(640,2089183),(643,14564384981),(644,1026922973178863641),(645,1826975),(646,14564384969),(647,14564384921),(648,19344510362924130330869766),(650,14967087265),(652,14564270233),(654,70373106638880),(655,16979828780),(657,128108474212454),(658,19345137664821423367127046),(664,32644723754743981976821766),(668,9334507413243614011412),(670,1810645),(671,14967054497),(672,1810589),(675,139101174472748),(676,1827031),(677,120960776274080),(678,8191345279405808738501),(682,9335119980311392141353),(683,963886878691082305),(684,122060556402848),(685,122060556337312),(686,999920078052524192),(689,17047134377),(690,968384432145981542),(693,56826413392393993112879148),(695,70375992451119),(696,37781367125934157930405894),(697,990906280721260697),(698,16980123829),(699,2072764),(700,16040583271),(705,58035376132523314467995692),(706,8412580081103282741285),(707,1031445275242807497),(712,454910295165706269),(713,140200685985894),(714,38689352767244336011386886),(719,139104060137516),(720,120960709206164),(722,8707908163813708038344),(724,1338770269389075937576639440928772),(728,37781736065329678384349190),(729,76170739215812641189003309),(730,1062977070777532518),(731,98962019614745),(732,761200156045508710),(733,846776246687924268),(734,7859155248047396642860),(735,128108473950310),(736,140203772993638),(737,7969961829224621981798),(738,120960775880785),(739,1785032804316019078099037946281988),(740,4584235605207710021883268212228144),(741,1031441426146426982),(742,115460667629670),(743,9408884436961980653670),(746,574473393954415283488963502128),(748,490951190168395849),(750,38690238400130849628725254),(751,61030076661810),(753,855787295844049043),(754,37781367125933608912781337),(759,139103523536941),(760,58830650449961),(763,2596415838824706540870240007553030),(768,14610114065644726231046),(770,59378997141549),(772,9408974477611063681049),(774,16980410413),(775,16913375277),(777,7010605019007020122156),(778,215421516399301276877184958468),(780,1648378493627318318),(781,1062975419631042662),(782,954873082366459969),(783,1062977070777794662),(784,66498779238544706290884652),(785,79791760641907464358526992),(787,56523960527012504185045016),(788,58337681405929564040003628),(790,139102986395692),(791,65799382103210335308353708680888426502),(799,47833118294047),(813,131403518836844),(815,118761215754333),(817,1031432078149599276),(819,51682952798227),(821,1139536614571647020),(831,2028404381750012634529708617285636),(832,61027257827375),(834,136123913954144765874656359839850557390852),(835,999920077649412247),(836,120960776331424),(837,14794586003383372529668),(838,954868679756357677),(839,14610114065644726198278),(840,15089733908562725355524),(841,316943177869265605554694496262),(843,3252489),(844,3318025),(845,7121298999196162334761),(846,810731501515186228),(847,3186983),(848,32039338422143145293692932),(849,20771236167982058295444023554628173828),(850,4362559536),(851,3763523139640452431888),(854,977391632138117172),(855,139102516633644),(857,54710461135147118309310508),(860,59380406312996),(861,2150123604822722750294883674750982),(862,3350811),(863,16980476061),(867,3219749),(870,1139536614101884972),(871,3252551),(872,576516283009703977),(873,3252519),(875,3219755),(877,70377133613124),(878,14227767348),(879,4462655056206437819338353069948972),(881,842272647126810645),(882,9408681737044121247788),(883,89070240825411),(885,3252549),(886,106115422724140),(887,842272647463206956),(888,69219342060636069860417682),(890,37781736065329679256756230),(891,2324496937014083649545),(892,117657945448533),(893,316950432715459880439771267097),(894,89070240825351),(895,163425918354255128197714804740),(900,122059750637661),(902,8449451058405632016428),(904,122060555944017),(907,434183),(909,2535551294268739962488431715598340),(910,139102516355219),(912,139102516584492),(913,756693807639068712),(916,139648849559684),(917,1026909785281298532),(920,8781695138458540515430),(922,963859390498111574),(924,8449369985366539518054),(926,1031433177661751398),(930,217710617993282),(932,7933005282983690838118),(936,1071982616738316390),(938,1031432078150107238),(940,954852191243370580),(942,262468980806369795067175026692),(943,38688024520593040350609432),(944,1026926278358106197),(946,38690238292025216782934044),(949,1062975417483559014),(951,64383085267254356678443052),(974,316932296872698186552528044056),(977,562986241667342342),(979,47832111562777),(982,837768495126847540),(988,2048768508696101538438433506238470),(991,316932297057197157435354349592),(995,52662423683951131815904025369882411018360705770106661618780913670),(997,37782031213234857468829702),(998,2190661183303794786392191650693126),(1001,959366237305085976),(1002,815242248974598184),(1003,316950432125164066782329544710),(1004,1026937276159164516),(1005,8412674653403164614756),(1006,851279839670779948),(1007,8449626709787826757734),(1012,8449626707039047622765),(1015,1135023664531472449),(1017,7416487432919978786868),(1023,35738289020969),(1035,15369674953),(1037,12819161141),(1041,139100838068252),(1044,8117436673481881255980),(1048,139103523479597),(1050,3984951630217771065385),(1051,1144020418760753196),(1055,562985690569449504),(1056,12953436321),(1058,16980025388),(1059,8449568155845845475372),(1060,37782031213234857670189062),(1062,71335072925418967153025068),(1067,2072812),(1071,4722663756183139426310),(1077,3959676953),(1078,576529478558711853),(1080,70373106761773),(1082,38690238391114305397809180),(1084,423386749323427862),(1085,139100905971756),(1086,131400230109232),(1087,70373106638893),(1088,567026108563453801872782696468),(1089,47832916967455),(1090,70377133670459),(1091,116560715481153),(1092,1144003376331301013),(1093,105565935583377),(1094,434196),(1095,117112149655684),(1096,14647012050793696116740),(1097,66497819976327676002730131),(1098,15168135315),(1099,70126146939160705197211750),(1100,3959857172),(1101,6778429481),(1105,29140413947945),(1106,1144031413877776425),(1107,995365894782664812),(1110,131404458631321),(1111,17047715969),(1112,70126147164364328548991108),(1113,9335011878530729656468),(1114,4611983285142604193798),(1116,117661167190105),(1118,15168348338),(1119,139102516584601),(1120,117110136389781),(1122,576496489652789273),(1127,4612140930373968756756),(1129,16980287676),(1135,99516070494248),(1137,140200551866512),(1139,995398884292640900),(1142,4362584105),(1144,576529479028613149),(1146,12550824068),(1149,120960776315028),(1152,463926292661215268),(1154,9371522518923010809885),(1155,70377133539387),(1156,842270998262923327),(1157,576496490390986777),(1159,4362444832),(1161,139650862653469),(1169,22542538711057),(1178,110620697468896131712155694),(1182,108312969625746),(1184,95668317429913),(1185,117108861280405),(1187,999917878022242449),(1191,999917878022185105),(1193,140203706007647),(1195,941322699253588009),(1196,1783494180170465346),(1197,67074571853850),(1198,810737003167514676),(1201,139102986403949),(1202,7084401006900703100973),(1203,140202162692294),(1204,70377133539379),(1206,15906668589),(1211,59380540940324),(1212,3959857188),(1215,8449581680390569140357),(1216,463918595274227734),(1217,140210792006660130358445704752050779242500),(1218,262472003563726273747127353364),(1219,4362584096),(1220,8560320698775009304709),(1224,70377133785189),(1225,46732801245209),(1227,56628070391844),(1228,576529479028744228),(1229,409607),(1230,139652338229271),(1232,68723839295533),(1235,32439150157865),(1237,67627213692964),(1240,26391299301411),(1241,328785314464317460),(1243,982944340239705695252302151686),(1245,954846689792385077),(1246,118761551274132),(1247,3246955742287815188500),(1248,15168086163),(1249,70373106622496),(1250,3726638666390345908244),(1251,486444290798067748),(1252,486445391383535689),(1253,576496490592313369),(1257,56628405936150),(1258,70377133613115),(1259,118761551708308),(1260,68726255534148),(1263,47832916967449),(1266,2089150),(1267,120960709206212),(1269,55528894308372),(1271,434212),(1272,553993337607725076),(1274,423386749323591705),(1275,51682885672985),(1276,8117526774614707314738),(1278,38690238210953276194791430),(1279,139103120826522),(1281,3557081110),(1282,119988322832711193075064838),(1290,396364597642297352),(1295,576529477954609172),(1297,9297974255401676275756),(1298,12913117216198153715734),(1301,3557138473),(1304,396364601669238806),(1305,4722929483406507679812),(1306,70377133539373),(1307,8389361709),(1309,4722929483406507679764),(1310,60480052568105),(1315,999917878961709203),(1316,454910297178931221),(1317,8389607525),(1318,50583374045204),(1319,50583374045252),(1320,995343352109146132),(1326,864780198695960640),(1327,8560320698774942449773),(1329,56629010014249),(1334,1134996176338190460),(1341,5704687645),(1344,990909029164671124),(1347,1026913082406707240),(1350,14647012061241271173124),(1352,139651399745625),(1356,51682885672982),(1361,454889953663721480),(1365,3394597273063909433349),(1366,486445391383207977),(1368,576496490592444457),(1371,15168364722),(1372,9297974263098257735804),(1373,70373106761769),(1374,32439150026777),(1375,576496489183027225),(1383,328789163828871193),(1387,24741763293189),(1390,1148522367174934576),(1393,486444291670253609),(1395,48380189507591),(1400,46733204037657),(1404,6051198665896525602885),(1406,8187830322),(1408,576496490391003161),(1409,48384216424468),(1411,4722821384369389035561),(1413,4362412064),(1417,70373106737200),(1419,3246811622151735681029),(1422,48380659310599),(1425,1771072098454263242773),(1429,59380406231075),(1431,35737148039193),(1438,3246811620502199762961),(1440,4722929488354310004813),(1442,26391030816776),(1451,576529479968137293),(1456,116561655046169),(1459,3984951634067068723268),(1460,9371423412789482602512),(1463,3726638666388533878789),(1469,59380809375812),(1470,869298092913451057),(1471,110621435338659080094220334),(1473,1769950940862922756),(1478,486445391383642117),(1481,7859258841836089974932),(1484,139102718173332),(1485,990910679572963476),(1490,7859150744447635071034),(1491,16980476117),(1492,70373106491409),(1494,6778429485),(1496,328787514561429529),(1498,576529478558588973),(1499,16980082845),(1501,846776247694557221),(1507,51682885673030),(1512,8590958699),(1514,990909030103941189),(1515,454892702644117542),(1516,122060086157466),(1518,4722929492203473174596),(1519,59380406329389),(1523,68726255288356),(1528,70377133670451),(1529,105011950919728),(1532,1785067472380512948697740647538694),(1537,99517815881786),(1542,70377133662253),(1544,70375992074249),(1545,139102516682933),(1547,3726634162791054057501),(1548,3557007385),(1550,70377133662309),(1551,119989614136321549866778630),(1552,14647012061240600272902),(1554,38690238400125904175669268),(1557,122060555853971),(1558,1783483732930953282),(1559,954846687443263509),(1560,6936818032816577216652),(1562,7084364974254185283648),(1573,8560320691625230835845),(1582,130305349165154),(1591,119988322805682997972582406),(1595,3246811620502199779345),(1598,486444290798067732),(1599,8449599694786998206597),(1604,47832916992025),(1606,810740296265924657),(1610,396364601669238809),(1611,13503516619794991620135),(1612,8154415749262129758261),(1613,563005484463104005),(1615,2550341651),(1616,1144013822027341973),(1622,29140078370836),(1627,576529477149237289),(1628,70377133416477),(1630,55529297059885),(1631,70377133482061),(1634,1338767792904755849467804898082820),(1640,4362559533),(1645,116561655931021),(1648,990910679573217413),(1649,139102516633757),(1650,16980353052),(1660,887257510472917000),(1664,139654957080604),(1667,105564391800885),(1678,8590467119),(1686,729669461565677652),(1689,117653650448391),(1691,851279843697311788),(1694,576496489451560992),(1698,51682952798215),(1703,7084364968756828586048),(1707,70377133613148),(1710,68310876587796746245488699),(1712,69218973125754597615673480),(1721,24482445096286304323436550),(1723,125357748953229),(1724,507911),(1732,2028404381750012643538557139468292),(1734,5704687635),(1744,3247009785483343634437),(1750,6973684503757633945628),(1752,8449455562006669271173),(1753,3726638666391285768221),(1760,328789163828887577),(1762,7248584771),(1763,24483552076567813023670276),(1766,252568181017997335090298208272),(1767,4362280977),(1768,680091928083734598),(1771,14499438113597450928132),(1773,12396788538763093868560),(1774,68723839320105),(1782,576496489183027217),(1790,14647012061240600240134),(1795,47832917041177),(1797,15168430258),(1798,851283137400242204),(1799,6973684503756694421532),(1804,48384216309765),(1808,29140078239749),(1811,3247009808023399145499),(1814,15168061595),(1815,576529478558908493),(1824,68726255165476),(1827,2596415855447510347547685997969414),(1832,576529478961635420),(1834,864793391426134080),(1837,8449599696438547423365),(1842,125358554259597),(1853,576529478558588964),(1856,8389607532),(1857,396333811585196052),(1858,12818202646),(1862,139102986444987),(1867,139102718173205),(1868,88859811161225495891468322),(1869,70377133269037),(1879,9999654962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f4405827f1575 0xf845cd8471075a 0x158c3e2871d0806 0x1d442a80630222) (w 0x18e05a881f008e 0x1db400f804f106d 0x19dc2b187c5105e 0x24a027c06310de)) (q (w 0x20bc3b68445033a 0x140c2b187c5008e 0x1b0c0a781d480eb 0x24e348868b0de6) (w 0x14b40a58ad70dd9 0x36c09780931556 0x20f402d89b3137e 0x7fc281804f00ea))) (q (q (w 0x1db408b8ca110aa 0x18c4378007105e 0xfc42b187c50f1a 0x193429686588127) (w 0x19dc10b880b0296 0x95a05ac06310de 0x20f405a82151762 0x11c42a804f00ea)) (q (w 0x13e3c685630f8a 0x223c4d985871079 0x66c42e802f0262 0x136402784e50b42) (w 0x1f141db81ed0126 0x1e3400380470ac6 0x13e2b1837a805f 0x103c1788b450791)))) (q (q (q (w 0x179c2f587e90596 0x14b45ab805b0caa 0x20a442a883d1522 0x6c03f81670fbe) (w 0x1ca4322864d003e 0x1bb41da83db1016 0x19dc417876d04ae 0x1f143c6806310de)) (q (w 0x11c1db84d90ac6 0x139403a8854803f 0xa04449883d04ca 0x36c410a8729159e) (w 0xc0c4058339042e 0x35426c801f1d36 0x13c1db81ed005e 0x21bc33b8007008e))) (q (q (w 0x158c3e2878d00c6 0xbfc10a879c803f 0x202c1ff8217107e 0x11c417867902fa) (w 0x4240a2806310de 0x158c3e28007003e 0xbc1b7881e805f 0x2fc4db401f803e)) (q (w 0x17f4181872905b2 0x1db412b824704b6 0x19dc00f8047105e 0xdbc3c6806310de) (w 0x325a017c5630f8a 0x26dc38f8c9f04ca 0x2f4416c862b08e6 0x13e2fe83031972))))) (q (q (q (q (w 0x20f425b899d1365 0x1b8c254853d0b0e 0x1e3433b802f009e 0x18c437801f06de) (w 0x20bc2b187c5008e 0x103c138404f8eda 0x1fa402a883d1522 0x2f445b4804b00da)) (q (w 0x6d401688851972 0x11c027880b10d6 0x18c4378677003e 0x158c3e2836f0f1a) (w 0xfc30b848c809f 0x2cf44408b570bd6 0x39c74189f1184a 0x13c42a85030a66))) (q (q (w 0xdbc3c68677005e 0x1f14031886f008e 0x21bc489801f0ac6 0xd8200fc01f00c6) (w 0x202c4428a050bf6 0x1db45158bd10dda 0x1c00f87f7105e 0xfe20189bc805f)) (q (w 0xe02023c03310a9 0x2152027c36b0a9e 0x18e03c80558a8a 0xfec40581c3078d) (w 0xc34417876d01f2 0x7c3fb88a500c6 0x1a031c07910aa 0x1394003407581ca)))) (q (q (q (w 0x1bec11888368127 0x2414720881f000e 0x1fdc417876d06aa 0x8c422440b5803e) (w 0x1c434801f0fee 0x3c66718006817f 0x27ba097c373103d 0x9cc003413d842a)) (q (w 0xfec06a80f30386 0xc1c668880b068e 0x7c3fb8329025e 0x52e42b830110aa) (w 0x52e0a5867d025d 0x52c2018eaf1731 0x52e00f87f70652 0x2eb40a7c437000d))) (q (q (w 0x19f442f880b0b2a 0x7c3fb882f0eda 0x79c44483c682af 0x16545d680071a02) (w 0x19f442f81571016 0x1fdc417876d025e 0x52e0a58869003e 0x7cc00387a3103d)) (q (w 0x21bc417876d03ce 0x12ac5c941578296 0x3fe21286f101fe 0x3b607684290e91) (w 0x19fc1e380e100a9 0x80440580070266 0x280c42f87a307ae 0x49c012881f06ce)))))) (q (q (q (q (q (w 0x3540af834506e6 0xca4417876d068e 0x19dc00f87f7028a 0x55c2c7814b10de) (w 0x2b45bf405584ee 0x13744c1872507f6 0x347410084770b62 0x19fc31f8bd1197e)) (q (w 0x3d407089ef103e 0x215442e80b70122 0x100c2878347107a 0xca4417876d0a32) (w 0x21bc33b801f0fee 0x9dc0ab858f0296 0x1ca415c85e2815b 0x2ac0ff880b079a))) (q (q (w 0x207c003867f10be 0x2dc04880f301c2 0x9413b882f0eda 0x1fdc1948347068a) (w 0x4cc02140b7803e 0x1e8c40583d7000e 0x20bc3b6885f0156 0x2154097801f0fee)) (q (w 0x2b402a8061016e 0x19dc0a2858f02ae 0x16202ac14b10de 0x241436d800708a2) (w 0x20bc33b805510d2 0x7c3fb814b10de 0x27f401f800680ab 0x223406a882f0eda)))) (q (q (q (w 0x1543e2801f0fee 0x1f14417876d008e 0x19dc00f87f700aa 0x217c271880a807f) (w 0x1fdc417876d0cfa 0x1b3440f4047803e 0x28ac01f886f008e 0x1543e2801f0fee)) (q (w 0x11c44d8868808f 0x7c3fb80550f8a 0x15451587c4808f 0x21ba02cc01f0fee) (w 0x2b602c803f0a3e 0x1f1205bc2bb0d11 0x1c079805513d6 0x215400f87f7015a))) (q (q (w 0x12e440f4047808e 0x1db427183c11016 0x21bc00f87f7105e 0x21a201fc059007e) (w 0x16a201fc03f008e 0x32246e783d707aa 0x1684003885d0532 0x9410e80d501ca)) (q (w 0x20bc3b68345111a 0x1fdc01f878d0652 0x11e42a83e1003e 0x4c474086370195) (w 0x1684548885d1912 0x1c38984e502ba 0x87406a80e51122 0x22340208215004a))))) (q (q (q (q (w 0x28ac2fe87c5068a 0x20bc3b6804710de 0x1e3400f87f70652 0x207a023c855007e) (w 0x80433f8063005e 0x168442e81311406 0x354072800709ca 0xd144468041004a)) (q (w 0x1e34194882f0eda 0x21a40238855007e 0x202a017c01f0fee 0x19ac274881f1216) (w 0x21bc02783e1000e 0x1e3442a8047005e 0xca40c58869007e 0xfc3c6801f0fee))) (q (q (w 0xbc15d88ae805f 0xefc55e8006808f 0x11c74686651016 0x7c3fb867d103e) (w 0xfc3c6802f115e 0x11e60c8006805f 0x192c11080d90d41 0x39ec1a380290826)) (q (w 0x2d42fa86db0cae 0x20bc3b6886f115e 0xbc00f87f70652 0x2fa014c03f0f1a) (w 0x163c01f878d01ca 0x7c3fb88550052 0xca41a38345005e 0x15da027c01f0fee)))) (q (q (q (w 0x1e440f80558a8e 0x13c15182310052 0x1fdc194803f0f1a 0x1a00fc02f003e) (w 0xf5c37a40298586 0xbe68e8cb90ae2 0x1a01fc10b000d 0x2edc003404f83ce)) (q (w 0x1c2998a3680b3 0xee41db82830f86 0x14cc51a40638f66 0x3a6c6d640ad8cf2) (w 0x2b60318679015a 0xeb43d88cd100c5 0x212056c0ad0f86 0xb943e187b10cf2))) (q (q (w 0x18c056887b1c1e 0xf144d087c280c7 0xedc3d98e0f1b5a 0x1e8c3e140ad800e) (w 0x2b605687370f6a 0x2b60568cd110f5 0x9d205ac1d10031 0xb9403187370f6a)) (q (w 0x2b43d883ad0f86 0xe8418487b080c7 0x1ecc1dc87c30506 0x45c003406380c6) (w 0x2fe081818c815b 0x15aa065c1d3003d 0xb443fa410b8496 0x3bc1258070822f))))))) (q (q (q (q (q (q (w 0xe341c8807a80e3 0x279400f407b91c6 0x79c00f807b025f 0x140400f407b820e) (w 0x52e287855c8267 0x20720abc671003d 0x620acc7e31932 0x5761a0833f00f6)) (q (w 0x20343a380911025 0x1df404841758fc6 0x6363c5867b0e5e 0x204a0cec5571029) (w 0x9b410941a3910e 0x6f644687ea8357 0x1fd20e5c7ef1039 0x24c2d041d38f5a))) (q (q (w 0x7a0eac0d501ca 0x7541a341dd92ce 0x13ac343818483ab 0x51445c8b61094e) (w 0x6165b0853d003e 0x16aa0efc541000d 0x66c00341e184b2 0x79e37280068337)) (q (w 0x275a0f6cadd003d 0x44608884a90806 0x83e2678b9b0edd 0x35ca10bc6470edd) (w 0xf5c65b802f0bca 0x20ac69e83f510fe 0x219c33c82ff0ec6 0x28ac1c987f08433)))) (q (q (q (w 0x334440342198432 0x19dc0c442198432 0x8963b1882b0313 0x1d8c41580891031) (w 0x5600a801e8113 0x18440448225100e 0x28ac08f40018002 0x201c000801f0b26)) (q (w 0x13ba000c2250112 0xb6c1a4408981de 0xb6c6e08dda823f 0x37f4382868f05aa) (w 0xc3455d8b0b007a 0x8966e7867b04ee 0x209a114c2b90dbd 0x14fc338423b851e))) (q (q (w 0x10c2f180190c42 0x90e27284370572 0x5e403c85f5069d 0x292a123c679183a) (w 0x91c03a42598c72 0x1b6a123c259068e 0x91e33c8247080e 0x10dc15c86210dcd)) (q (w 0x19341958afc84bb 0xae405f825c84d3 0xd1c3128bf0817f 0x70c226814907f6) (w 0x141c05f8821104e 0x102433c804307be 0x101c00480030e96 0x139413487fb08ea))))) (q (q (q (q (w 0x7a021c079104a 0x10c51587b50c12 0x1b1c23440438ca2 0xd3417082d30472) (w 0x2afc4e583fb121e 0x10c00381cd01ca 0x1d2c12386791b9e 0x612001c0090006)) (q (w 0x20ac0018043902e 0xe03c8825048e 0x176421a82010649 0x91c36e40bf9302) (w 0xbcc5db414990a2 0x214c44386dd008e 0x250461841498292 0xae43ac807f0216))) (q (q (w 0x1c11e8d2d0dca 0x1d5c25c85951002 0x42e33e801f104a 0x42c12ec3710fd5) (w 0x16540f388008217 0x7c41287570972 0x42c42841e78cfa 0x972085c1490f06)) (q (w 0x317404441e783ce 0x92c03f81d70072 0x10dc3ac8d2d00c2 0x165440080070572) (w 0x1d5c1b887eb10be 0x19f40f3857d104a 0x21440a487830216 0x42e44d87ea8113)))) (q (q (q (w 0x2243dd885103fa 0x20943ab88488113 0x1b720a4c853060e 0x2260448851175a) (w 0x1daa0ebca2b09c5 0xc1c12686630342 0x8742d441a18baa 0xd1468e830501d2)) (q (w 0x1b740fe8329037a 0x6f633e88250eae 0x2f443d184cd0cb9 0x136c3b588530bce) (w 0x124c24a81bd049a 0x19f404488250eae 0x16fc33e81a11066 0x68641985050112))) (q (q (w 0x22c4003807b156d 0xb8c12687a31002 0x143c05b88530292 0x1e0c0f888250eae) (w 0x16fc02585cf0342 0x133203dc01f0112 0x1e8c5e8865d0926 0x1dac42985e70162)) (q (w 0x1d5c12684db0cc6 0x19f403d843f104a 0x18aa058c8330112 0x1844058868d14be) (w 0x16fc03d843f0132 0xfc4044867d0096 0x71c610811e80f7 0x1efc55882811752)))))) (q (q (q (q (q (w 0x19f411183fb0626 0x20943ab86dd061a 0x10dc6d880188133 0x2004144815d076a) (w 0x1d5c017817d000e 0x26412b867d104a 0x224419807b0f76 0x2c643a8800805f)) (q (w 0x12c32485290c26 0x37741e68bd10132 0x1d5c41289fd000e 0x1eec41980890cfa) (w 0x1e0c01787eb00f6 0x2dc0ae80b0816f 0xbc3f589fd000e 0x2f4441287570f06))) (q (q (w 0xbe33e807b0f76 0x1fac386817d1001 0x209455f8225000e 0xbc33e80890132) (w 0xbe419807b0f76 0x214c180859f110d 0x2244198099005e 0x16d2017c07b0f76)) (q (w 0xd040d1407b8bce 0x9b43ac84b10c92 0x224025820d07e2 0x2e42ae4099805e) (w 0x116422a88970646 0x1d642d5823d08ae 0x382c25885210e72 0xfc444388f50c92)))) (q (q (q (w 0x12c10685230b9e 0x22404c873d005e 0x206c33a4099803e 0x242417340b18882) (w 0x187c49e82450416 0x184431585e70c36 0x148c7058e2d0162 0x1eec186867d005e)) (q (w 0x22402588950132 0x10a40f040b1803e 0x2c419388f51146 0x22401785230096) (w 0x214a058c0990f76 0x186c2f38301110a 0x2244d38979042a 0x2643dd867d005e))) (q (q (w 0xbc0588800805f 0x2661d58006805f 0x1a017c02f0db9 0x18bc00740b18572) (w 0xf5c1ea80c118de 0x298c4f789d3111a 0xbc41287570cf2 0x3c0eb8852801f)) (q (w 0x1b7444380890f76 0xbe06e8030801f 0xbc00383b31045 0xfec4f78025043a) (w 0x1a3433e8d1d111a 0x20943ab83f109c6 0xbe36e88870112 0x150411440318292))))) (q (q (q (q (w 0x1d6403f856b0696 0xf3415c84370bc6 0x2234055800701aa 0x1d5c018824d0f46) (w 0x3c4438089104a 0xbc42986790dba 0x25dc5c68cc4801f 0x9dc0ff823d0afa)) (q (w 0xc61e78364805f 0x22608a810314d9 0x2de007807905ad 0x2e621b89430331) (w 0x142206ec449000d 0xc0422480070d5e 0x5142a182d70cc2 0x9d208fc079001e))) (q (q (w 0x99a0a4c82b0ec6 0x36458089790442 0x91c4168769068e 0x36633e832b023e) (w 0x18841a583e90485 0x202415c80b882bb 0x1e400784e501b2 0x91c08f8c19000e)) (q (w 0x131c0ae872a8173 0x139415c84370fb6 0x1c3a06cc079001e 0xe2429b81650d7a) (w 0x3a433f84850406 0x3e44bc8907110a 0x19341958b011132 0x219c02080d9100e)))) (q (q (q (w 0x2e43b1882b0cfa 0x1c03c801f023e 0x1d8c17a80b99832 0x19a206cc67d1056) (w 0x139440383b312da 0x574424886682bb 0x30640038079001e 0xc1c06c882b0ec6)) (q (w 0x2e605c8bad0172 0x10e03c800f0086 0x14b42728075143d 0x12a41d3801e80eb) (w 0x27e40b6803a81b3 0x18e401dc50117b2 0x5762548657003e 0x13344b4803b003d))) (q (q (w 0x12a45e8815d0bf6 0x1d400180b902f2 0xee03c800f0cf2 0x2f4431c810512d1) (w 0x19fc1838764820b 0xd1407480d90e86 0x89443a8105068e 0x163c01d81ff17a2)) (q (w 0x1d402080030172 0x1c03c800f0cf2 0x8043d340039832 0x2a340ea834510b6) (w 0xee41683490b52 0x7c0728243000d 0x3c1e982e11012 0xf34021800300f2)))))))) (q (q (q (q (q (q (q (w 0x90c0234041823e 0x20241e68079001e 0x7c487811f0006 0xee074803a808f) (w 0x1e400780471132 0xbf458e8dcf0006 0x10408f867d07f6 0xea020c043121e)) (q (w 0x7246e7889907a2 0x1da403c800f0082 0xef201dc003023e 0xec40482b90c42) (w 0x70c1e68003023e 0x1040e6800709ca 0x1daa01dc079001e 0x8bc2f385ff017e))) (q (q (w 0x1cc15782b3042a 0xe7c0c98127052a 0x161c0b5883b01a6 0x216c3b4888f0032) (w 0x11e27288f50b42 0x19f46e78d1d0b51 0x7fc001882d0ed2 0x18444a9801e80e7)) (q (w 0x127c41d862b0146 0x134c1ef85e70b7e 0x396c1298c4b10b6 0x22402385a10856) (w 0x1f0c17a880900e6 0xc05c8769105a 0xfcc0e481c3079a 0x1040e6800709ca)))) (q (q (q (w 0xec7108079001e 0x1afa023c0430cfa 0x1e400784e5065a 0x1c01d8047003e) (w 0x6201dc041039a 0xae40448621098e 0x289442d4041886e 0xe0c0ea81470c6e)) (q (w 0x104404832b1132 0x1da441681ef0e32 0xbf40e181c909ca 0xfd41fb8007023e) (w 0x1e400789cb05ce 0x10c33e8dcf0006 0x12402088088087 0xf4001882d01f2))) (q (q (w 0x139458581c304ee 0x10c01d8abf000e 0xe03c800f0cfa 0x10e465682231645) (w 0x2afc58580070006 0x19f4021803b061a 0x14f400740038172 0xd2c003403b80f2)) (q (w 0x197410a807a8083 0x26846c44043868a 0x30c4ad40318062 0xf3c194803106ce) (w 0x8c07f40318c9a 0xcc40d484dc8047 0x29ec5d48db30fc2 0x19f41b582f3000e))))) (q (q (q (q (w 0x1265ef87e2808f 0x1f84039c8c501e1 0x2eb433e80b70d4a 0x17e416b8049060e) (w 0x13f4098821a8093 0x1ed417187b080eb 0x204a03dc7c30e6e 0x2cc24e4089801e)) (q (w 0x2e628c894e8167 0x26fa05fc04b0fbd 0x12ac21740c38a0a 0x366323847081a7) (w 0x375a074c6770db5 0x19e44cc40f99af2 0x416206820481ff 0x261208fc4ff0a71))) (q (q (w 0x351409641479606 0x5761f1801e825b 0x7a0b2c5c1003d 0xf9c00f419987ca) (w 0x68e1f5801e8343 0x7a0dec3e9003d 0x19bc00f41c98ce6 0x7e336801e83ab)) (q (w 0x1a0b5c16b000d 0x5a4003416d82da 0x5be0b7800682d3 0x1a084c109000d) (w 0x40c00341018202 0x3ee07d80068207 0x1a0ebc3b7000d 0xf1400341e1877e)))) (q (q (q (w 0x8061d2800683cf 0x1a101c3b3000d 0x79400342058a9e 0x78e0f1800683cb) (w 0x1a0f4c1e9000d 0x45400341138226 0x41e0838006822b 0x1a03fc07f000d)) (q (w 0x764003407d80fa 0x7ae0f5800683b3 0x1a0edc1db000d 0xa24003420b86d6) (w 0x6560ca80068437 0x1a0c9c193000d 0x6440034197832e 0x5de0bc8176800f))) (q (q (w 0x7da08ec1790239 0x5e44b2419182f2 0x2ec0ed809e82f3 0x3ec52e41db8ab2) (w 0x15e40ab41f7820e 0x40452e421d803e 0x1f405e42258226 0x7ac034c0690932)) (q (w 0x192429483988453 0x90e30881c8845f 0xe72122c4fb1429 0x91e05882a102de) (w 0x94e01f809309a9 0x23ea12ec53d11f5 0x4cc10e42678126 0x17f412685a6843b)))))) (q (q (q (q (q (w 0x3a5c44642698bce 0x27f413342718806 0x100c138881d0cee 0x223406a880d0e8e) (w 0x2064105838084cf 0xca138c22b0446 0x9c44f740338cee 0x3cc019881d19ca)) (q (w 0x1d1c44682670112 0x24c2674033901a 0x341a079c403007e 0x65a019c2770066) (w 0x239c103426780fa 0x9644ef4271875a 0x9ce20a80e884b3 0x66404f427d9032))) (q (q (w 0x141c0a0427f8342 0x219c41a883a8283 0x13fc3bf42898f86 0x1384051429196c2) (w 0x192c27c84350826 0x152400f40a38c6e 0x86610c8818852b 0x142019c0330f65)) (q (w 0x23040a9814d03fe 0x35dc0cd405181aa 0x54e1e188c0829b 0x2b410d8093041d) (w 0xcec11f835a852f 0x54e0a986ee8533 0x94a101c2030cc9 0x5ac1cc429f829a)))) (q (q (q (w 0xd1c06a828c8547 0x4c4501428d8652 0x172c1458d608557 0x12bc10680188517) (w 0x280c1b687f4855b 0x170c0e58127055f 0xab421e825f0516 0x1434076804b04da)) (q (w 0xabc0e5428b90ce 0xf7c42942af8966 0x97c3c58131055e 0x7c414642b18a32) (w 0xac413783710fea 0x94415587f48563 0x4c415788530b96 0xa2c42d82b10f16))) (q (q (w 0x219c3e1883b04be 0x9444f787f48517 0x28c2155c5cb042a 0xaac429813102aa) (w 0x7e442d878b09fa 0x12c3e1883b0ba2 0x10cc6e8815e82ab 0x13c39e82ab81aa)) (q (w 0x13d428c8a7b111a 0x1ac1b888530fea 0x7e442d81550046 0x219c2e8804b0516) (w 0xe5a011c7c31076 0x41c0cd4095812a 0x16c551415580fe 0x20241e7881c83f3))))) (q (q (q (q (w 0x19341c24097812e 0x21b470681610fc2 0x103c6bb819b0326 0x338454087f10d5a) (w 0x4540e1809318fe 0x191c19389cb07ee 0x19e41f880790112 0x74c3f841618006)) (q (w 0x1964296811518fe 0x2243fa87e10c9a 0xf4439f87e50ae2 0x19e43f081611602) (w 0xfc403c80030fea 0x14ac3d1816e82c3 0x224323853d0266 0x1fd439f87e500f2))) (q (q (w 0x5860b083f10006 0x64e1a0833f12b9 0xa2e39f87e505c5 0x1fd40b081930fc2) (w 0xf8431681618006 0xfc403c808902c2 0x19f41838072855f 0xfc403c8089055e)) (q (w 0x33443f0407382c2 0x222039c0730006 0xfc40b0807907c2 0xac61e6812e855f) (w 0x199410582b39396 0x58403982af0cfa 0x19944b6887a80e7 0x2244608c7f0cc2)))) (q (q (q (w 0xcf400c83f100f2 0x20220b0c0730676 0x3a440342af99a2 0x103c63f82af1342) (w 0xcf400c88c11502 0xfc403c80890676 0xabe0b080730672 0x1d8c15bc82b05c5)) (q (w 0x644608c7f02f6 0x1e4044833b067a 0x66a15cc07307e2 0xaf60e181cd0436) (w 0x327c362869f04d5 0x15f42c08cc5046e 0xc28e89d917ce 0x35dc15e840f0036))) (q (q (w 0x2a0421387fb0e86 0xce44608c7f100e 0x1cc19d833d0032 0xafe1f880790112) (w 0x4c421981411005 0xafc02d8151089e 0x13c419c82b90ffa 0xaf4207864719c2)) (q (w 0x2a042138d77055e 0x51419e801918fe 0xfc403c80891182 0x216a0a0c0730676) (w 0x20241e789df0a0e 0xce419381610282 0xcf400c864719c2 0xcec1f880790112))))))) (q (q (q (q (q (q (w 0x219a039c67d00e6 0xec0394141856e 0x1ce1e788088077 0xc5a0b0c54902ad) (w 0xcf455c42af8a16 0x54e1728152856f 0x4fe287850b027d 0x27a15cc3cd03a9)) (q (w 0x5a41cc42bd80fa 0x2b43ec42bf8162 0x2c43342c38212 0xce41c5831f0302) (w 0xdfc33e8b13100e 0x21ec1b887c1061a 0x22cc41c400b90ce 0xd6c10a87d50626))) (q (q (w 0x2c3c487d90076 0x219c43d83f106fe 0x60639088668017 0x2c4c40382a104e1) (w 0x1cac1b887c1061a 0x6043ec810d01fa 0x19f41f888670016 0x1d8c3d182468017)) (q (w 0x43619c800b1056 0x1e8c0b58bf30731 0x3f41c587d5061a 0x1d8c18f810d0e56) (w 0xce4005867d1056 0x6f404a410d85ca 0x6060d182be812b 0x4361f8810d0fb1)))) (q (q (q (w 0x4340a0c141100d 0x43600586510ec6 0xdea069c09301a5 0xfc4161821701e6) (w 0x1d8c3d1810d0436 0x54a079c00b1056 0x7341fb8153879a 0x43433e83bb0f12)) (q (w 0x1d8c0a080f30492 0x1e22005c00b0ca2 0xb0c1b8835b0076 0x3cc124800b0436) (w 0xdc43c4400b87e2 0x8643e040f38076 0x3ce00583f101e6 0x1f041f882190015))) (q (q (w 0x93c11f872a821b 0x4361b8810c8283 0x4341f880d30fb1 0x816102866481a7) (w 0x219a069c0d30281 0x2640f388071342 0xb0c00580d306b6 0x812069c3f101e6)) (q (w 0x4343ec886703ce 0x1d8c3e540f387e2 0xfc408687611056 0x3cc00580d30f82) (w 0x734487800a81a7 0x2e069810d0f12 0x1caa069c1e9013d 0x98434240f380fe))))) (q (q (q (q (w 0x7b2086c923061e 0x1f0418186770bfa 0x506005881906da 0x24c12a83df0299) (w 0x120a6c0ad052e 0x142c0ab41ed83be 0xa0c102c405075e 0x25210bc00b1032)) (q (w 0x5940ea42198672 0x864403802d047f 0xa0c33b836d0f82 0x85c420800b1032) (w 0xb60a0800b1032 0x140c26285111b41 0x139c093809d10a2 0x1d8c43581b506ce))) (q (q (w 0x2841b687c11056 0xcc44ef885904fe 0xb41e6815d100e 0x1e22016c00b1032) (w 0x2c40c802d06de 0xb42ba8866805b 0x152005c00b1032 0x55a016c85712da)) (q (w 0x4cc2ac405582ba 0x85e13f81568283 0x1c600882a900e1 0x1fc202cc20b00b1) (w 0x91e02c800b14f6 0x9c62ac81b302ed 0xbcc25481330a56 0xf84201871d11a6)))) (q (q (q (w 0x1e2412388510543 0x206400587f10006 0xb63068059005a 0xf54123c3d70bed) (w 0xb0e00180ab07f6 0x46c162c15d0409 0x2262167c0b11032 0x37744f7803101ea)) (q (w 0x1d8c0078031879e 0x1fc401688671056 0xa6c0cd400f8016 0x1fc4014827f00fa) (w 0x6243e0429b8016 0x1fc44158763015e 0x19dc01688670016 0x2be40c802d10ce))) (q (q (w 0x24c201803f053d 0x2144049829a8313 0x46c1678807015e 0xf7c059429b9032) (w 0x66c0dc855b03b6 0xc541a380d5032a 0x24c14d8405075e 0x201c19580af10a2)) (q (w 0x2064014811b059e 0x2aa057c00b0fe2 0x219c33c882b0ec6 0xf3400587f1005a) (w 0x3e00788068373 0x6540cd816b01e5 0x41c39540f38162 0x77c07940c98192)))))) (q (q (q (q (q (w 0x13c05883c30192 0xc3c481b9001e 0x3e00587f1015e 0x32604984030281) (w 0xc3c4804f001e 0x3e00587f1015e 0x219c00083730f81 0x214400587f1005a)) (q (w 0x1d8c20840019032 0xb4433800f1056 0x4428800b0fe2 0x2be0f280c88003) (w 0xb443384b30291 0x3c00080af1032 0xca40c588508003 0x2be00587f10f12))) (q (q (w 0x2c3f88a2b0f81 0x10140b483168193 0x3540ae8201032a 0x3c1848347100e) (w 0x2c3f880031032 0x24c08d802d10ce 0x2c3f880031032 0x181c2f9804481e7)) (q (w 0x3cc0644045910a 0x1e24194800f015e 0x6000800b0fe2 0x4415876313f9) (w 0xb4433800b0fe2 0xb443386770f82 0x20ac3b187a2801f 0xb601688670002)))) (q (q (q (w 0x1fc407283730f11 0x206400780010016 0x2c3f8802d111a 0x2e0ef85588003) (w 0xbbc007c1a3013d 0x41158e40805b 0xaf2064c7b3015f 0x66c19c82190302)) (q (w 0x1974326852d0ff2 0x433b85f50cae 0x13c3f1821b0212 0x57c2a4814281e7) (w 0x32407941498ab2 0x14642e286d08193 0x9f422d880f0a5a 0x3ce000804f0cee))) (q (q (w 0x100c129840f01d1 0x3cc0dcc08902d3 0x43d980c90b0a 0x25415e819a8193) (w 0x9cc3f340f38302 0x271a0f2c00102e2 0x60404f42738bea 0x9cc3fe829b8432)) (q (w 0x221403e807f1806 0x19e422d852d0336 0xda2139c21b0bea 0x304308844104be) (w 0x1a8c315857b0c7a 0xf44ec8dc51392 0x105427f88cf1682 0x3062fa830d0cf2))))) (q (q (q (q (w 0x304442838b0ff9 0x4241398215045a 0x17d433c85d703ca 0x5ac4ae40c18002) (w 0x171431941e5829e 0x18e474281c884e7 0x14b40a186550a92 0x1f4093819b000e)) (q (w 0x604033809f02be 0x146402783390432 0xc2a003c1090436 0x1c7c24b86191822) (w 0x18e434084730e06 0x2f7472886550836 0x17d4319862b1b8a 0x18cc248865f061a))) (q (q (w 0x11142fa830d0cf2 0xa6a0a1c04f0a32 0x50c060429b8436 0x30600080c9009e) (w 0x1ee424586c5046d 0x50e5bd80250b02 0x2a1c4e389d9119e 0x420a87370f6a)) (q (w 0x50c2cb423789fe 0x13fc20a8c7d0b3a 0x13fc5a082368287 0x32433c80010f6e) (w 0x192c3ae42378182 0x8d432e86570a5e 0x1ebc14fce410442 0xaf639b87b50cf2)))) (q (q (q (w 0x2f2167c8a70335 0x1f424c80070cb6 0x86414d818100ce 0xaf410d807b0672) (w 0x2a1c33c8651009e 0x32400080c1046e 0x1d7a003c0010372 0x3fa033c22705fe)) (q (w 0x6ba03dc0010c06 0xb9c4e183d71c8e 0x1cdc3da8603060e 0x32433c800700ce) (w 0x1ea05ec001028a 0x24c2018b9b1776 0x42403180bd0112 0x1c5da80670f5e))) (q (q (w 0x51400080c90cf2 0x19e0b2809e800f 0x199203dc0590f85 0x16440e40bd83ce) (w 0x19f4186875e8183 0x1c06081450456 0x15240a540c98002 0x1724296843f0922)) (q (w 0x97c2bd84bd0136 0x2714140859b1492 0x3fe27f84151202 0x66c03f82b706b5) (w 0x3fc0a5c21503be 0x402785d71076 0x86c084830d0cfa 0x18cc6088dc681ff))))))))) (q (q (q (q (q (q (q (q (w 0x167420d841d050e 0xd6a0dcc30d0cfa 0x1fc06682b71446 0x1340cd819502be) (w 0xc34027828703be 0x14640a5821b0212 0x1fd4084821b01fe 0x1c0608059009e)) (q (w 0x3743fa404d8192 0x222060c403052e 0x1c06480c1009a 0xa22026c00700f6) (w 0x6e203dc0010bf2 0x89c0a2807b088a 0x19f40bf80010bf2 0x40268007103a))) (q (q (w 0x1f8c5d6800080f7 0x7a060cce5017a 0xf64064c6110266 0x13403d80010182) (w 0x2f45d687ae80f7 0x13403d87c319ca 0x1e1bd8001000e 0x1364bb8b2b0259)) (q (w 0x99c0cd811503c9 0x60404f807d03d6 0x1ee3f080b1012a 0x17c427384650f8d) (w 0x22c4d8828108c2 0x140c4d586b916de 0x132c301867708b6 0x55a045c17f044e)))) (q (q (q (w 0x152414a8559115a 0x33601987e28183 0x2e410c800f02ad 0x161440787f90fba) (w 0x19dc22d827d010a 0x1c2998001019a 0x292007c5490112 0x205452680df0cee)) (q (w 0x44068747001e 0x44400380890a66 0x17d4612400f819a 0x14cc07385030cee) (w 0x3e007837a814b 0x2ee2ac80bb0321 0x17c04380a91269 0x123c02fc6950e3e))) (q (q (w 0xa1c2f8859d0042 0x17e411389c7155a 0x143c15d80c08043 0x20340a28020810f) (w 0x2fe2054c8450762 0x89c2fc86b9138e 0x6ec05d40c18a06 0x14340ab84ed0576)) (q (w 0x30440a8549087a 0xb5c4e38aad101e 0x89c40687470152 0x222054c8450bf2) (w 0x30b205dc0a9117e 0x18ec20f812d0dd6 0x17c42ce82b51656 0x13f40fc8ad715c6))))) (q (q (q (q (w 0x89c40688150906 0xb1a060c0010bf2 0x77428389e70a9a 0x2ec16b80c10a92) (w 0xec4054808907c2 0x334007881d108a 0x1562007c001000e 0x55c17781f10576)) (q (w 0x164404440a9803e 0x323415881a48177 0x3c00080070176 0x3062998d568177) (w 0x22400780070cf2 0x2c4c40140cd8002 0x13fc60b885b021e 0x20ea07fc67d061a))) (q (q (w 0x3fc585410f908a 0x373207fc001021e 0x1a5c2a9862304ca 0xc3468e860102ae) (w 0x73c1e687690cfa 0x128427a81a507f6 0x111433e807910b6 0x3fe07f8845061a)) (q (w 0xf6430882b91561 0x3fe33e800101fe 0x3fc2a48bf302ad 0x1c066830d0cfa) (w 0x2ee05d8089001e 0x32e43f28b070d75 0x3a46ee8b0b007a 0x19e460e8ded02e2)))) (q (q (q (w 0x33600780070002 0x33207fc5351c5d 0x1802066c0bb0222 0x30845eb83fb05b6) (w 0xc343fa882d0d26 0x32431541158cfa 0xf408a8ba70bce 0x2ec003830d0cfa)) (q (w 0x444000800f019a 0x142c006400f8176 0x3e007837a801b 0x1e8a01ec17b0ef1) (w 0x1ecc00387370f6a 0x18c2bb40bb801e 0x3242ca87ae8193 0x1c05d87c30cfa))) (q (q (w 0x3c3d987370f6a 0x7dc0ca40078002 0x30743ae400f809e 0x264c5a08221046a) (w 0x5bc007877b0a06 0x22143fc80b1029e 0x20343a387e302b2 0x19dc2fa80890ca2)) (q (w 0x2ee13b88de801f 0x3260a782250ddd 0x6a42be84f7028d 0xcc40fd833710d6) (w 0x5940ed40cd8942 0x7042a4850d052a 0x14b44068747102a 0x45406689f6822b)))))) (q (q (q (q (q (w 0x20343a380c90ff2 0x2ec3bd85030686 0x32472a8089101e 0x17d433b800f0cba) (w 0x224003800104fa 0x2d9c2978142801f 0xce414d40c9882a 0x9f440684c2819b)) (q (w 0x3e044800f0002 0x3c08ac1690001 0x19dc2ee412d86ee 0x1d1c00081438bea) (w 0x1a096c12d0fc6 0x4ac74241478176 0x297401783c3066a 0x1fe43ee81730b7a))) (q (q (w 0xd0c4068747110a 0x1dec33b85f50492 0x4b40078001028e 0x29ec3f1400f800e) (w 0x164007881d108a 0xbe044800f103a 0xf84201871d04e1 0x4ac284877a8257)) (q (w 0x374357813313fe 0x207442287e3005e 0xbdc3f1400f801e 0x1c00780010176) (w 0xbc306881c805f 0xb40ab402f801e 0x1c6a016c549052a 0x31f45b385970466)))) (q (q (q (w 0x10542818603138e 0x47c07380f68177 0x37406387e281bb 0x1d1c20a80bb103a) (w 0x31e0f589468177 0x31c016831d0ff1 0x1952016c5490a1a 0x18e40f584990e12)) (q (w 0x6f40d189df013e 0x1fe42a98157079a 0x180c33b888513ee 0x2074301802d102a) (w 0x1dec04480bb101e 0x3dc000800f005e 0x81c0d88558805b 0xa540ab82ef0576))) (q (q (w 0x17ba063c5490a1a 0x31c40a8a4d0a5a 0x39c00780bb101e 0x31e000802f0ef6) (w 0x1f8c06ec2311325 0xbc3bd8089005a 0x20742618001001e 0x1dec04480bb101a)) (q (w 0x2ee000800f005e 0x3743f180c70059 0x3c00080890176 0x353a016c02f0ef6) (w 0x9641ad83cd0546 0x16841768339102a 0x1f8c05688850b66 0x1dec0038677176a))))) (q (q (q (q (w 0x180c0168093005e 0x2ee000800f103a 0x405d80bd0091 0xb4049802f001e) (w 0x1e9c2b7826a8093 0x1b4c40a82590146 0x256429689e7043e 0x197420786391356)) (q (w 0x130c0748a4b01fe 0x2074301880d0cee 0x3c00382770002 0x124016802f0ef6) (w 0x3e016800f1062 0x371433c8717053d 0x1264032402d8bea 0x254077809f00fa))) (q (q (w 0xbe058804f0302 0x1fc1258af901d1 0x1ac0178193020e 0x1f8427a80c90fce) (w 0x2214016873f0fda 0x17d433c82771b8a 0x60404a809e8093 0xdc402440958162)) (q (w 0x752024c6790182 0xc441fd8d7310fa 0xf341ea83d70692 0x27bc05580e1183e) (w 0x1da403c867d068e 0xdc43fa8329105a 0x17a404183f68147 0x12846d98531182e)))) (q (q (q (w 0x19f468e8ba909ea 0x16541b887f48177 0x20b43b4867d0183 0x12604480490146) (w 0x3340f582dd00d1 0x1ddc3bc861d0147 0x17d401689d50192 0x19e4397877d04ee)) (q (w 0x31e3d18079088e 0x1cbc3be844709ea 0x1242ab808900f2 0xc443a282c28093) (w 0x347431f8c1f0692 0xca42ca89ef1b1a 0x1df406384468193 0x8a2063c0790e5e))) (q (q (w 0x33615f809501de 0x13c2ac852d1aad 0x152428788f10cf2 0x12404485f50cf2) (w 0x304027800a81bb 0x1da42a4850f0cfa 0x3c02480dd105a 0x1de2005c001000e)) (q (w 0xb8c3bb82910146 0x111c01680c70f46 0x22403c872f0efa 0x2c0078001000e) (w 0x2eb41b881168017 0x45a016c0070002 0xb40054049975a 0xf541eb87cc805b))))))) (q (q (q (q (q (q (w 0x1e417387a31386 0x1cbc3be86790c06 0x2c0168079088e 0x2e00780890002) (w 0xf0c03f816b0e69 0xf34401819b032a 0x82c0278ce501aa 0x29ec44680ab0972)) (q (w 0x1c5c03c82d7104e 0x258c6e2402d8cfa 0x29ec064820b19ca 0x4cc2ad40a38cfa) (w 0x28c01640c18166 0xdc43f6402d8e2e 0x194408787e68147 0x3714312844c818f))) (q (q (w 0x305c05d83fb0812 0x2ee33e84f5082a 0x12641088e6500c9 0x1ac28c81f1013e) (w 0xb34023857680cb 0x3bc219813700ca 0x154c2858bc71532 0x34cc05d80c70942)) (q (w 0x1e416b80a309ea 0x40078089000e 0x146405487e50016 0x13d469980bb018e) (w 0xb5c00080070146 0x3c04480790016 0xb5c016805906e2 0x3c044800b00f2)))) (q (q (q (w 0xb5c0438001000e 0x2c007808900f2 0x160a005c00b0c1a 0x2a016c21b015a) (w 0x13240004047822a 0x3c33c800b0806 0x1f9439f87a280b3 0x11e007804700b2)) (q (w 0x1cc06680b10311 0x2e6c33e80ab079a 0x1c027803f0126 0x20b43b4800b0806) (w 0x19f42ca4059801e 0x1da441687f500b2 0x1240078001008e 0xdc400340478002))) (q (q (w 0xbf40414047808e 0x2ac23f864b0622 0x292c6ab87a30586 0x433c85f501d2) (w 0x11c3c5872f0efa 0x189c01e4049801e 0x1ddc12487a30966 0x400580070092)) (q (w 0x11c3c5872f0efa 0x12cc0078275001e 0x1cbc3be878b0016 0xa2c03d4047808e) (w 0xc0a28093005a 0x1f943d140498076 0x1240e68b1d0006 0x54c3fd87a280b3))))) (q (q (q (q (w 0x272c58e83cf00b2 0x19e40c28049039a 0x3a420384c280b3 0x12602c84450092) (w 0x43018dc504e9 0x12cc32b86391336 0x1c02486030cf2 0x11c005800f0002)) (q (w 0x261c0a980728093 0x2c003802d039a 0x1243fa803b028a 0xb600780470006) (w 0x93c2ce888f17a9 0x26414c835b042a 0x168405685f9012e 0x1c0008093015a))) (q (q (w 0x1243fa803b028a 0x2c00780470006 0x11c0168b2f005a 0x1a943f04007801e) (w 0x3c40f38307175a 0xb5a016c8d30416 0x9ca023c2a10566 0xc1c33e89c30386)) (q (w 0xb5a024c3e10806 0xb40238049165e 0x1c5d385e70cfa 0x1e000800f0016) (w 0x152c0ca845f0291 0x100c01f818904a6 0xde404980070236 0x1c08d8029029a)))) (q (q (q (w 0x3e0ae812e8017 0x2a04321820906b5 0x175c21f8d7709a6 0xd6c01b8080805b) (w 0x152c5cd84d50932 0xa0c065403787be 0x1264208404808f 0x60a02cc34306f1)) (q (w 0x196098824509f6 0x1fb419888830c29 0x19dc09d8c9b0fc2 0x76a039c5f51b8a) (w 0x1cc29685490a1e 0x2841bc810b0cba 0x68413f8199075e 0x46c1f883cd02ba))) (q (q (w 0x90a039c5f50cee 0xbc41d7862b0a16 0x17d4039840500f7 0x1ce014811b0cee) (w 0x99c0ad852703b5 0x9fc0cc807d0336 0x814040c0290236 0x1eec3d787730246)) (q (w 0xa408d83f100e6 0x1ce003800b0002 0xf6023836f0079 0x1ce003800100e6) (w 0x4c36e80850fc1 0x7cc16240838cee 0x404183a306f2 0x1eba041c073000e)))))) (q (q (q (q (q (w 0x20c043c7370286 0x1f82041c0730002 0x124400640138026 0x1a6c2028633075e) (w 0xe8c1bc81f30806 0x17d4442801302ba 0x4cc094400d8cee 0x204bc4030027)) (q (w 0x20c0398007001a 0xf40398001010e 0x20201ec0070002 0xa4039c20503be) (w 0x214a040c00703e6 0x1fd40408591012e 0x1f0c22381f306de 0xf60038001007a))) (q (q (w 0x180c1b7831d0fc1 0x4003815d05ee 0x20418e87788103 0x1c000860302ba) (w 0x14b44ab85728103 0x1f9c113867708b6 0x1c51586dd106a 0xdbc0b480010c06)) (q (w 0x17a041c0070002 0x123c14385f11936 0xbc44cb82270c06 0x20d43bb81d7080a) (w 0x89c30187831456 0xb202fc77d0236 0x66c1788037132e 0x75c05684050b42)))) (q (q (q (w 0x17c0498a2b0eee 0x1c08d80810106 0xb6000803d044e 0x63a01bc52d0281) (w 0x401e802d034e 0xdbc17b87ae805b 0x1c000802d0ee6 0x84429402d807a)) (q (w 0x401e8303105a 0x7cc04b802d0f86 0x860168447000e 0xb608d80290809) (w 0x19dc00581870009 0x1c13f81f502ba 0x21e2005c0010bea 0x152440184fd0262))) (q (q (w 0x23c0c2403d8aa6 0x7d4094405f89e2 0x16c0328d568103 0x141c1ef88030ffa) (w 0xf405281fd0102 0x19dc0a2800b110a 0x5741e680010bea 0x5740e9800704fe)) (q (w 0x8405780070002 0x1c03d802c8017 0x6b406a820e807b 0x70c28a853f04c6) (w 0x200c20284fd00ea 0x154c2858549075e 0x122032c0470506 0x18ac51e82f102ca))))) (q (q (q (q (w 0x221403281c90c22 0x341418dc51656 0x29436e85f50cee 0x1c057800b007a) (w 0x42fa86770042 0x101414183788017 0xe8c10c8378801b 0x1ec201ec00d1082)) (q (w 0x19dc0ae8049910a 0x19600080070bea 0x51403d803d0091 0x403285f50cee) (w 0x2e010800b000e 0x5743fd87430115 0x19dc442830307e2 0x49430881d50c06))) (q (q (w 0x2c00080070cee 0x18dc4c840658042 0x4c427e867709be 0x1ee2a985490f7a) (w 0x19dc44280550f61 0x4003807b0c06 0x2e010800b00ca 0x70c4048b170dfd)) (q (w 0xb4006803d18ee 0x4c443c8667079a 0x15241d7885b09fa 0x20b40a285530a16) (w 0x274429403d8f86 0xd9c11680eb024e 0xcc44ef885b09ce 0x9fc40480a100be)))) (q (q (q (w 0x55c41683cd02ba 0x4003803d00ab 0x17e010800b0f86 0x7e42cc863b0099) (w 0x89c18185f915ae 0x154c2a4885b09fa 0x2c3e18001105a 0x1f0a026c05f0042)) (q (w 0x84005804d00aa 0x1012005c0070002 0x14aa010c11b0402 0x12a412e8c2b02ee) (w 0x149c133404d8a7a 0x22145da87e080ab 0xd7a02fc6030cee 0x1f401483170c16))) (q (q (w 0x5740d0827f0332 0x17a032c0070016 0x574000806506da 0x7202fc0070016) (w 0x2c000827702f6 0x4bc02f800702ba 0x17e65e8808803b 0x57402f850900c9)) (q (w 0x1e2c1b687f50002 0x74003800b06e6 0x2e18c802c8003 0x15da000c001025d) (w 0x1c000801d87fa 0x4840cd4001825e 0xabc010400784ce 0x78c04a402182ae)))))))) (q (q (q (q (q (q (w 0x30d41ad405f81e6 0x2e6c02f40658532 0x11a201fc0b1007e 0x34a02fc52501f2) (w 0x132c178840503b2 0x57400a823f0c22 0x1fc0f240158402 0x6203dc19b032a)) (q (w 0x6540cd816b00fe 0x20e2f382ca8103 0x2029c053089d 0x205c00040878b1e) (w 0x95421587228117 0x211c1b680ad09b2 0x1f841e68e06811f 0x51416286290fda))) (q (q (w 0x12dc08d8029011e 0x23e00081450126 0x1f84010c15d0041 0x543d840978f5e) (w 0x23c74d809706da 0x127c4fa408f8cee 0x55c32487ed0aa6 0x1f840ae819302c2)) (q (w 0x16fc4c48269110a 0x19dc02587af0b6e 0x3a6403a409d8002 0x1b540ff833b1aba) (w 0x11dc00c83870f7a 0x17ac43584b7109a 0x195c29685350bce 0x211c3d8864d0cb2)))) (q (q (q (w 0x95c141836d008e 0x433b81450096 0x29609c800080eb 0x17f4052800f0091) (w 0x19dc047809d00ea 0x51413b83788093 0x38c0e2805e80eb 0x91463b805702a2)) (q (w 0x6202bc05b0262 0x30202fc64d02ce 0x75c08d819b00da 0x23e0008093015a) (w 0x300c04ec53d18fd 0xf6c02f800107b6 0x426c8257108e 0x1a8406b85c680bf))) (q (q (w 0x26c465c87430ffa 0xc0c74d8ad7181a 0x2e9460185cc8153 0xd4a057c1190952) (w 0x3a0c05781b517a2 0x17c06a8ae7167a 0x61433b80a90506 0x23c000800f00da)) (q (w 0x16b2024c04900ea 0x22f203ac42b0c1e 0x402587e30076 0x19401d835a811f) (w 0x12c2df898904a2 0x51410d837b0002 0x2941bd4065815a 0x12a44e080b4814b))))) (q (q (q (q (w 0x402585bf1312 0x23c0a2837b0153 0x27453640498092 0x442385bb07b6) (w 0x12a415b8648811f 0xa0c0478119013b 0x23e00087f50096 0x2013c0270001)) (q (w 0x1d415b40ad86a2 0x1d6000804b015a 0x23c03a825b0139 0x1d600087f50096) (w 0x147402880a90d65 0x172c0e681851076 0x51412b80650cfa 0x294000881d0076))) (q (q (w 0x51402487f500ea 0x1f8401b89068093 0x2b4323897f0326 0x420181f30cee) (w 0x1e8c049803e806f 0x45c20182e30fc2 0x1cfc3bb80370fc6 0xce445e40378092)) (q (w 0x1f4c19d88bc807f 0x12c141867700be 0x3c3bc40518002 0xdbc02885fd063a) (w 0x1de2007c0370092 0x1dec025803f02fa 0x12400781110002 0x4443c5400f806e)))) (q (q (q (w 0x3e024800f0fea 0x201bc2510001 0x16b4000403f8b5e 0x14604384208093) (w 0x202fc0870471 0x16ac00040658482 0x23e4c4800080eb 0x204ec97f0001)) (q (w 0x169400040a59162 0x2b63aa80008153 0x2057c5cb0001 0x1cf400040b58a46) (w 0x30630d80008177 0x2025c04b0001 0x1d4400040c78ed6 0x32e2df80008193))) (q (q (w 0x2036c06d0001 0xd400040cd841a 0x34e06c8000806b 0x206bc4bb0001) (w 0x136c00040bf817e 0x37612b800081b3 0x2071c3010001 0xf6c00040e98aaa)) (q (w 0x3c6126800081d7 0x2079c1d10001 0x34400040f789b2 0x10e021800081a3) (w 0x8a018c0870061 0x3b40004023810e 0x3e6156800081db 0x2043c0870219)))))) (q (q (w 0x9bc149400184d2 0x7640f4806f013e 0xa4049816d032a 0x32c18c804b011e) (w 0x1fc0cd406f8206 0x3fe1118bb0813f 0x26a081c60f018d 0x32c047806f0b72)) (w 0x24c25b8379087e 0x37c0af0096 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1044959369706315885),(1,4362510361),(2,66498742336049359281455145),(3,299483711245852860381699629910595715039260),(5,869299193028902940),(6,58337681351879771441791020),(7,1135024210931367988),(9,14497259680),(10,7121285454308527415324),(12,10872832132),(14,16980123839),(15,1949918),(16,106115422822428),(17,1134975282663981096),(19,1135034660452876333),(20,106115556016156),(21,3136275280045185146885),(22,869299193498664988),(23,60755422319652336073801756),(24,37782068106723005827555334),(25,105564391079989),(26,1139527816599543872),(27,12148088997),(29,12013019161),(30,76170554752865607847608345),(31,129757942939812),(32,11678261276),(33,70122420467137396466950194),(34,38690238292025217521131548),(35,106115422920748),(36,129757540286628),(37,1859686),(38,8191327263357024845853),(39,10805780508),(40,1459208065542299652),(41,3246955758233149841413),(42,67405731857672709299601436),(43,14623272704028787670348352150216843270),(44,11275534389),(46,653658939804252231110171492356),(47,10773096719422698307588),(49,103915996905512),(50,11342749859),(51,131402243899494),(52,60755016450745369478135836),(54,117111478722662),(55,527420794047934943408763011100),(56,465521676242143196477459046444),(57,7121289977153030815772),(58,127558517031076),(59,737835537376152736075700518941),(60,5704785945),(61,4462595634782062411759514439483420),(62,79724055724060),(63,77524495597596),(64,544750443698901163204694867996),(65,6936768495418558226476),(66,576529477484896285),(67,10967185759476061707501245469699391492),(68,14228652116),(69,1745097),(70,999917328870744262),(71,1044959372659466373),(72,38690238296528816745848838),(74,842270996517191708),(75,7121253892274140807196),(76,103916399665180),(78,972894631594500229),(79,66497856775233632565821468),(81,963863239258193972),(82,8560307180278673342596),(83,576521230342291473),(84,1062977070576599240),(85,4722663756183340752902),(86,107763482263654),(87,117111478583398),(88,103916398542876),(89,14027391117),(90,15638012006),(91,139102449238081),(92,122059280818321),(93,108862993907814),(94,139102986346524),(95,110513066385510),(96,129755862302822),(97,328785314934104084),(99,129753714819174),(100,130853226463334),(101,15637749862),(102,124258304204933),(104,105565599998081),(105,950362887616102546),(107,14094393507),(108,139099563147308),(109,396363498130661384),(110,12148056108),(113,16980484140),(116,1139541006443462697),(117,846776247694557228),(118,968384432145899622),(119,97318121750572),(120,11342749740),(121,14094344355),(123,103366241050772),(124,8338896711248568983714),(125,84122639949852),(127,328791912876417049),(128,99515802738716),(129,1135000025836601389),(130,245135098992571615198054498308),(131,84122639835164),(132,99516071190556),(137,99515802624028),(139,1135012671293653037),(141,12953329692),(142,7822104116319625445405),(151,190),(153,223),(154,999920076978389136),(158,1351733),(159,118210788843673),(167,102815276302364),(170,66497856775236381344890908),(171,1818814),(174,12953575611),(177,382838405865873427),(178,16040452198),(181,102814740275228),(186,64080152800017960787247149),(187,837756402512576541),(188,7084401006900702191645),(190,68723906453563),(192,842270997523824668),(194,13422501913),(197,46732801359897),(198,76167934828761751721713688),(201,842272098378350644),(203,8117414157133414498332),(206,963886881375977558),(207,8338775100862946893868),(208,12953575583),(210,4362584112),(213,68310876614821645363994726),(215,309515840565989007611914321944),(216,864796144299262113),(217,10805829785),(218,3959808041),(222,12819325103),(223,120960373481631),(229,1135023667216056444),(235,106115557138460),(239,1810460),(240,139101174472732),(246,64079931349030278065889308),(247,1841997538375368710),(248,11678261401),(253,68726054076475),(254,14228562004),(257,139102986395676),(258,869299194304921644),(260,8560307172579944472678),(267,14899749008),(269,103915995889692),(270,103),(279,1017917982008369330),(285,117653650300950),(286,842266049990410284),(287,12752117862),(291,21269838593747095806719680216809275398),(307,66497856775236931906011164),(310,92919941062758),(311,96218610196582),(316,4612068860683155251206),(317,19948788832312304915841028),(319,12953575568),(321,106115557138476),(325,810716656765984820),(326,7969754639999511502901),(327,48384350642198),(328,954873082366599253),(334,360328107062009881),(338,95668988559405),(339,102266259726381),(341,4381493222887074493731671913439253),(344,63),(349,2072797),(352,130303604662316),(353,316945293489449926207612354566),(356,8707709972990349377580),(357,8707709976288884260908),(359,3813489191034506352001449068429340),(363,16979787800),(369,562986241667588102),(370,103916399665196),(388,8389091373),(394,106114751782956),(396,106114751733804),(398,8389492795),(399,6936791021114149085228),(400,797232802831663149),(432,217710416461890),(453,842272647127662636),(457,16980074677),(465,106115557187628),(471,106114751643692),(496,16980353237),(513,14564368537),(529,11073396786),(541,179227241136199),(542,118210990497894),(545,1071980969417031782),(547,10201563160),(564,1765436344710070278),(567,224307486228546),(569,216061149020226),(581,213862125764674),(603,120960709206168),(604,297273313494212614),(622,32039338422149743168847878),(627,19949563645109044401799172),(635,16949442013730057892472228962055135238),(645,1826975),(647,14564384921),(652,14564270233),(670,1810645),(676,1827031),(684,122060556402848),(685,122060556337312),(690,968384432145981542),(698,16980123829),(699,2072764),(728,37781736065329678384349190),(733,846776246687924268),(739,1785032804316019078099037946281988),(751,61030076661810),(768,14610114065644726231046),(770,59378997141549),(775,16913375277),(780,1648378493627318318),(785,79791760641907464358526992),(788,58337681405929564040003628),(799,47833118294047),(843,3252489),(844,3318025),(846,810731501515186228),(851,3763523139640452431888),(871,3252551),(875,3219755),(883,89070240825411),(891,2324496937014083649545),(892,117657945448533),(894,89070240825351),(904,122060555944017),(913,756693807639068712),(920,8781695138458540515430),(977,562986241667342342),(1003,316950432125164066782329544710),(1017,7416487432919978786868),(1023,35738289020969),(1056,12953436321),(1067,2072812),(1077,3959676953),(1080,70373106761773),(1087,70373106638893),(1090,70377133670459),(1093,105565935583377),(1094,434196),(1096,14647012050793696116740),(1098,15168135315),(1114,4611983285142604193798),(1118,15168348338),(1129,16980287676),(1142,4362584105),(1146,12550824068),(1159,4362444832),(1196,1783494180170465346),(1198,810737003167514676),(1212,3959857188),(1229,409607),(1240,26391299301411),(1245,954846689792385077),(1248,15168086163),(1271,434212),(1279,139103120826522),(1301,3557138473),(1305,4722929483406507679812),(1306,70377133539373),(1309,4722929483406507679764),(1315,999917878961709203),(1319,50583374045252),(1320,995343352109146132),(1326,864780198695960640),(1341,5704687645),(1368,576496490592444457),(1373,70373106761769),(1387,24741763293189),(1400,46733204037657),(1417,70373106737200),(1431,35737148039193),(1438,3246811620502199762961),(1470,869298092913451057),(1473,1769950940862922756),(1491,16980476117),(1492,70373106491409),(1512,8590958699),(1532,1785067472380512948697740647538694),(1537,99517815881786),(1545,139102516682933),(1559,954846687443263509),(1610,396364601669238809),(1627,576529477149237289),(1631,70377133482061),(1640,4362559533),(1645,116561655931021),(1650,16980353052),(1660,887257510472917000),(1678,8590467119),(1689,117653650448391),(1691,851279843697311788),(1694,576496489451560992),(1721,24482445096286304323436550),(1766,252568181017997335090298208272),(1773,12396788538763093868560),(1804,48384216309765),(1811,3247009808023399145499),(1814,15168061595),(1862,139102986444987),(1869,70377133269037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2442044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x684049c0cf02ed 0x4cc47a81570a56 0x23c25488bd0a7a 0x1dca04dc04b0196) (w 0x2234072872f116a 0xddc1a1806f0136 0xde2072c00f0686 0x39400783430206)) (q (w 0x42e078837881cb 0x1944007813d01c9 0x23c44a86e681cb 0x16c3da80cb047a) (w 0x6140fd87fb089e 0x102402580af1042 0x23e20684070816 0x37407880590fc9))) (q (q (w 0x166072877d011e 0x1ed2047c05b089d 0x20840c2808f0206 0x101c2048651015e) (w 0x16602c80e50efa 0x20840c2808f0f69 0x4f43f2806d006e 0x1024203877d00b2)) (q (w 0x26c1bc405981ca 0xc40e834300de 0xd0c08580590f16 0x1f0c211810280db) (w 0x22c41d806d01fe 0x1643c5800f0652 0x1f8c0bb81e0801f 0xec1c681b7019e)))) (q (q (q (w 0x4cc45e815713fe 0x2cbc01a403b91a6 0x12c01d8c13017a 0x2e9c07188d307c2) (w 0x27fc0db80928077 0x78409988bd02ae 0xec00180351d1a 0x3c1f082d711a6)) (q (w 0x4c414740038096 0x22c25b8185104e 0xc416877d07c2 0xb040cb400380b2) (w 0x812007c2131c5a 0x6201ac15d0746 0x12a444a80d7013a 0x16613780c88077))) (q (q (w 0xec0d9804d009d 0x12c20180130266 0x82406040038006 0x4e02580b5087a) (w 0xb2400883150551 0x12466d842d0596 0x31a008c0030096 0x59402c403b806e)) (q (w 0x13613b80228093 0x16627b833317f1 0x42013c0b5004d 0xa92008c0dd0bce) (w 0x5ac117839d037a 0x8ba036c0f701a6 0x22e025806f82ba 0x1b2009c60f0025))))) (q (q (q (q (w 0x12c32481090132 0x2c034827e80db 0x22143f0400b8632 0x2094022880080d3) (w 0x23e33b8003008b 0x62c3be872f0fad 0x1a4194808f0127 0x8433b800b0bfa)) (q (w 0x1042228373009a 0x3340c9400b8092 0x1ddc0be87e1005e 0x45c3f287f500f2) (w 0xc044804b0fc6 0x10f407c808c809b 0x222034c04b0a92 0x142046c3290316))) (q (q (w 0x14b42458a4f0dd2 0x3540408cbf17a2 0x2343c283471c32 0x12402084451376) (w 0x2c402683290396 0x2240a780690df2 0xc0e586770006 0x62c0c6877a80a3)) (q (w 0x2241948051011b 0x62028c04d0006 0x53c0178341019a 0x6bc093823a805f) (w 0x5141a380d502be 0x1d6c4138090811f 0x104194808f09ea 0x19dc001808902ea)))) (q (q (q (w 0x1ac076802f0046 0x9dc02580510a32 0xbe0268049088a 0x1df439780310ef1) (w 0xc044818b0ef6 0xca400181cb00a3 0x7ec08289788133 0xd1c29780f501c2)) (q (w 0x205432684a10cb2 0x200a04dc7470ff2 0x2763ad88270062 0xa341a382ab0175) (w 0x9dc04d809d09ea 0xca433b80030112 0x23c27a809c8137 0x8c33b809b02ea))) (q (q (w 0x26428c806b01da 0x224026802f0652 0x111402480410016 0x1a005c2770006) (w 0x9fc03e807103be 0xc01486290342 0x1e01080490082 0x8e3fa8309012d)) (q (w 0x8433b80930089 0x111c5788808805f 0x8c194802f10a6 0x8413b8003000e) (w 0x1a743f1400786e6 0x20429680428043 0x2c4194834701aa 0x104065823d0cee)))))) (q (q (q (q (q (w 0x22401081cb0092 0xca40e580510006 0x23400180890042 0x1c04480210652) (w 0x1f404140238006 0x60404a865701de 0x2c407883270c72 0xe4207805c805f)) (q (w 0x6c03f810700c2 0x152421d8a4712ba 0x51413b84d70a1e 0x6e34b86cf01e2) (w 0x18fc2d880a709b9 0x1864017801b0fda 0x2f441b084730e3e 0x1cfc3f28cbf1a3a))) (q (q (w 0x19e414587e1047a 0x45c3fa87e709fe 0x6e00180890fc6 0x29a017c1df02a9) (w 0x1c7c2d884dd0c32 0x2f44055847307ae 0x1a6436540398cee 0x24203805f00ba)) (q (w 0x347401c40098812 0x55405240398cee 0x77c05880030096 0x12402080cb0087) (w 0x432b404581e2 0x633b87f90c9a 0x1d3c3fe88210061 0x32fc00480388063)))) (q (q (q (w 0xd141a380251336 0x19dc000803109fe 0x9dc02580450652 0x6c0a280890196) (w 0x10c40440018006 0x1da4416881d0972 0x10406580f10002 0x242000c01b0092)) (q (w 0x21c2004c80d0e8e 0x243c4cd887f048e 0xc1c2fe86770652 0xc04486770012) (w 0x35cc67c803e8013 0xf541eb86f70bce 0x27bc05582c3042a 0x13fc33e8307121e))) (q (q (w 0x1da4416881d1076 0x51400d80010012 0x2c00380890046 0x14a000c0030196) (w 0x2df41b24007882e 0x2619982611362 0x1cc409f80b900cd 0x12c3f687f30a92)) (q (w 0x9fc016400b816a 0x46c2858055075e 0x1cc1bc401b8052 0x1f82011c11b0052) (w 0x8c2fe831d002a 0x55407d895c804b 0x77c0a780b100f6 0x8402782e30fc2))))) (q (q (q (q (w 0x1fd401287e3022e 0xc3f587e50e7e 0x6c2ac40258002 0x28ac3dd40298236) (w 0x1ed439b8278805b 0x1f0a016c02d1456 0xc011802d1456 0x41ba80250002)) (q (w 0x8fc42080348003 0x2143f0815d146a 0xc3f585330cee 0x8c3d187e28047) (w 0x43f2873f0fea 0x1d5c45a87ba8047 0x30bc4464025904a 0x29ec001808906e6))) (q (q (w 0xc53d8852805b 0x8c01680008063 0x29ec0018024805b 0x4011802d0062) (w 0xcec136800e8003 0x86c01d80370096 0x64089809e801f 0x86c0ef89c1001e)) (q (w 0x183c02480410096 0xa44519400f8076 0x19dc25680f300d2 0x12c01b8075081e) (w 0xc04485330196 0x3c2998a4f033a 0x12c01b8075081e 0x41b680890196)))) (q (q (q (w 0x3e00083710006 0x12c05f89c10031 0x77c13382168047 0x8c19d8e2d0266) (w 0x960eb811b0096 0x1de4002805914a1 0x34cc3d888030ff6 0x1be44428c030116)) (q (w 0x2fc01285fd0026 0xc0fe8677088a 0x3aa016c1d70236 0xb3a018c33d0202) (w 0x1c8c326811300fe 0x440f680310f62 0x11c08d80030cee 0x38b40cb401183ae))) (q (q (w 0x46c00d855b0166 0x12c008833b03be 0x256432a401183ae 0x14b424980db1122) (w 0x32dc004805b15ae 0x1fec3a18779000a 0x3a6c00a87fd0f62 0xb414880110bfa)) (q (w 0x7f433b811b03ae 0x4742dd40058006 0xc05f8023002e 0x1de40738a3a8013) (w 0x11c0048291010a 0x7f429986770506 0x142998a350006 0xdec001867703fa))))))) (q (q (q (q (q (w 0x2972002c00f0002 0x3e60186e705c6 0x3a008c04f005d 0x3ac2dd80110dfa) (w 0x3e084821b0062 0x463fc87fb035d 0x4200ac33900d9 0x17f40448145063a)) (q (w 0x4002836f001e 0xdbc00780150006 0x62007c001000a 0xe2c18f80fd033e) (w 0x1e8a008c0dd0672 0x2143fc87fb0e86 0xb9400840178cee 0xc044804b002e))) (q (q (w 0x4002836f001e 0x2240078533146a 0x433b800506de 0xdc40e540058006) (w 0x21a007c00306da 0x36c22986a7082e 0x146c02d829d09ae 0x156c014883b0922)) (q (w 0xd0c08d81df004a 0xf4281882d0ed2 0xdbc22381b510d6 0x11c404800310a6) (w 0x14000800f0f86 0xa14178800c802f 0x1c273827b079a 0x16c02b81c30d4e)))) (q (q (q (w 0x58c59e883b0186 0x6d400b800901ce 0x2024281833110d6 0xdbc1418047088e) (w 0x20b43b4885307e2 0x400787c30006 0x34dc0084007800a 0x19f41868b131012)) (q (w 0x1f0c003881d0396 0x14000804b001e 0x10cc64a40078006 0x9c009820910b6) (w 0x214c281804b016a 0xce403740098006 0x594221400d8096 0xa7420284330642))) (q (q (w 0x9ec050849504fe 0x97c006880910d6 0x20ec02d80db050a 0x12c08d81d70012) (w 0x2b5c2818303105a 0xc00787c310a6 0x171c004883a801b 0x140c56b800d01ce)) (q (w 0x1f0c0018853105a 0xdbc3c54009801e 0x177c30c40098012 0x363118ddb06ba) (w 0xa142f6844b0c09 0x314260836308de 0x389c4488b8301be 0x1dc00684ff0056))))) (q (q (q (q (w 0x1a5c36b87070e4e 0x71c300846903de 0x34f45588ba91a3a 0xce4324849f002a) (w 0x19f466889b11012 0x2440e81cb00f2 0x1c00787c30606 0x144298769105a)) (q (w 0x6001804b0002 0x4ba002c56500d1 0x80a003c001003a 0x154c6e6400999ca) (w 0xf341ea81cf02ae 0x128427a81a507f6 0x28c33e8307001b 0xc04487e30042))) (q (q (w 0xc0448a7b01b2 0x1600284450012 0xaec09987110c09 0x179c3f1802103e2) (w 0x12c00280a914f6 0x32c06c80030112 0x2b2002c0090092 0x33422e801900ca)) (q (w 0x156c2ac84b1093a 0x6c428582bb037e 0x1409783ed1116 0x2a002c04b0092) (w 0x84181867d001a 0xc04487af0fc6 0xc0448a7b088a 0x19f41588aba8017)))) (q (q (q (w 0x2453d87af0fc6 0x2600280030112 0x363d788ed0fc5 0x1562007c0e310ad) (w 0x2dc0998519009e 0x340058ce50066 0x14007812f079a 0x2e0008003000e)) (q (w 0x363d787ff0fc5 0x2dc099804f0ab5 0xe0018ce50066 0x3400181790aed) (w 0x222c007800b093a 0x14004812f079a 0x6aa001c001000e 0x1601b804b0676))) (q (q (w 0x55c44581b10269 0x6405f82bb0266 0xe4c15380051382 0x15d402580d90092) (w 0x3a2002c0010006 0x344330801f0c22 0x1ecc1c982bb0266 0x18c1e68aba800f)) (q (w 0xaec099866502ae 0x15d400280070cfa 0x10e80010006 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h48 h52 h56 h58 h59 h60 h63 h92 h109 h120 h122 h123 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z814 1),(R u92 Z1638 92),Z2770⟩,⟨(R (R Z296 u69 69) u102 102),(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z3318⟩,⟨Z472,Z1194,Z2238,Z3689⟩,⟨Z663,(R (R Z1468 u30 30) u157 157),(R u57 Z2497 57),Z3949⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,Z873,Z1735,(R u56 Z2863 56)⟩,⟨Z334,Z1054,(R u57 Z2067 57),Z3384⟩,⟨Z490,(R Z1231 u120 120),(R u109 (R u101 Z2307 101) 109),Z3821⟩,⟨(R u7 Z713 7),Z1527,Z2579,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z894,(R (R Z1814 u97 97) u103 103),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z389 1),Z1112,(R (R Z2141 u58 58) u170 170),Z3470⟩,⟨(R Z540 u91 91),(R u121 Z1280 121),(R u109 Z2359 109),Z3904⟩,⟨Z754,Z1543,(R Z2641 u123 123),Z3993⟩⟩,⟨⟨⟨Z181,(R Z4148 u48 48),Z181,Z181⟩,(R u27 Z919 27),Z1858,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z450,(R u71 Z1161 71),(R (R Z2194 u59 59) u171 171),Z3609⟩,⟨Z599,(R u27 Z1355 27),Z2418,(R Z3926 u48 48)⟩,⟨Z794,Z1582,(R u37 Z2714 37),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4063,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),Z2797⟩,⟨(R u7 Z306 7),(R u92 Z998 92),(R u37 (R u7 Z1962 7) 37),Z3322⟩,⟨Z478,(R u56 Z1198 56),Z2251,Z3742⟩,⟨Z680,(R (R Z1472 u30 30) u157 157),(R u121 Z2516 121),Z3954⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4089 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,Z878,Z1754,(R (R u56 (R Z2880 u52 52) 56) u184 184)⟩,⟨(R u7 Z341 7),(R (R Z1075 u69 69) u117 117),(R u121 (R u109 Z2096 109) 121),Z3412⟩,⟨Z494,(R u57 (R u27 Z1239 27) 57),(R u109 (R u101 Z2320 101) 109),Z3854⟩,⟨(R u7 Z723 7),Z1531,Z2590,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4128,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z901,Z1825,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z418 65),Z1127,Z2148,Z3491⟩,⟨Z548,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2367,Z3910⟩,⟨Z764,Z1547,(R Z2646 u123 123),Z4001⟩⟩,⟨⟨⟨Z186,(R Z4157 u63 63),Z186,Z186⟩,(R u27 Z935 27),Z1868,(R (R Z3209 u122 122) u125 125)⟩,⟨Z454,(R u71 Z1171 71),(R Z2219 u123 123),Z3632⟩,⟨Z628,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2463,Z3935⟩,⟨Z798,Z1594,(R u56 Z2754 56),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z856 65),Z1723,Z2806⟩,⟨(R u7 (R Z317 u5 5) 7),(R u92 Z1014 92),Z2011,Z3327⟩,⟨Z482,(R u56 Z1202 56),Z2258,Z3752⟩,⟨Z699,Z1485,Z2547,Z3961⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,(R (R Z1763 u97 97) u102 102),(R (R u56 (R Z2884 u52 52) 56) u184 184)⟩,⟨(R u71 Z362 71),(R (R Z1098 u30 30) u150 150),(R u121 (R u109 Z2109 109) 121),Z3425⟩,⟨(R u27 Z503 27),(R u57 (R u27 Z1248 27) 57),Z2347,Z3896⟩,⟨(R u71 Z739 71),Z1535,Z2594,Z3983⟩⟩,⟨⟨⟨Z156,Z4134,Z156,Z156⟩,Z905,(R (R Z1843 u52 52) u164 164),Z3158⟩,⟨(R u65 Z431 65),(R u7 Z1135 7),(R Z2167 u122 122),Z3500⟩,⟨(R (R Z571 u28 28) u140 140),(R u92 Z1317 92),(R Z2381 u102 102),Z3916⟩,⟨Z775,Z1555,Z2689,Z4006⟩⟩,⟨⟨Z190,Z956,(R u37 Z1876 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z458,Z1182,Z2223,Z3645⟩,⟨Z637,(R u92 Z1434 92),Z2483,Z3939⟩,⟨Z802,Z1606,Z2760,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4073,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z866,Z1728,(R Z2832 u63 63)⟩,⟨(R u71 Z327 71),(R Z1046 u5 5),Z2055,Z3357⟩,⟨Z486,Z1219,Z2267,Z3757⟩,⟨Z703,(R Z1496 u125 125),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3966⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,Z887,Z1788,(R u57 Z2925 57)⟩,⟨(R u71 Z368 71),Z1105,Z2126,Z3445⟩,⟨Z515,(R u121 Z1268 121),(R (R Z2353 u45 45) u48 48),Z3900⟩,⟨(R u71 Z746 71),Z1539,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3988⟩⟩,⟨⟨⟨Z160,Z4141,Z160,Z160⟩,Z909,Z1848,(R (R (R Z3181 u30 30) u58 58) u190 190)⟩,⟨Z443,(R u7 Z1143 7),Z2179,Z3522⟩,⟨(R u92 Z586 92),(R u92 Z1328 92),(R u109 Z2409 109),Z3922⟩,⟨Z787,(R u27 Z1564 27),(R u37 Z2703 37),Z4011⟩⟩,⟨⟨(R Z269 u5 5),Z971,(R u37 Z1906 37),(R u60 Z3277 60)⟩,⟨Z462,Z1187,(R u60 Z2231 60),Z3665⟩,⟨Z652,(R (R u92 (R Z1444 u91 91) 92) u124 124),(R Z2487 u128 128),Z3944⟩,⟨Z806,(R (R Z1631 u28 28) u160 160),(R u56 Z2766 56),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4057,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z817 1),(R u92 Z1649 92),Z2771⟩,⟨(R (R Z298 u69 69) u102 102),(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1912 37),Z3319⟩,⟨Z473,(R u56 Z1195 56),(R u60 Z2239 60),Z3690⟩,⟨Z665,(R (R Z1469 u30 30) u157 157),(R u57 Z2499 57),Z3951⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4081,(R u1 Z41 1),(R u1 Z41 1)⟩,Z875,Z1737,(R u56 Z2869 56)⟩,⟨(R u7 Z336 7),Z1060,(R u57 Z2074 57),Z3385⟩,⟨Z491,(R Z1232 u120 120),(R u109 (R u101 Z2311 101) 109),Z3823⟩,⟨(R u7 Z714 7),Z1528,Z2586,(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4118 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z895,(R (R Z1817 u97 97) u103 103),(R u121 Z2942 121)⟩,⟨(R u1 Z398 1),Z1123,(R (R Z2142 u58 58) u170 170),Z3472⟩,⟨(R Z545 u91 91),Z1288,(R u109 Z2361 109),Z3907⟩,⟨Z758,Z1544,(R Z2642 u123 123),Z3997⟩⟩,⟨⟨⟨Z182,(R Z4151 u48 48),Z182,Z182⟩,(R u27 Z922 27),Z1861,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z451,(R u71 Z1163 71),(R (R Z2195 u59 59) u171 171),Z3610⟩,⟨Z605,(R u27 Z1358 27),(R u109 Z2420 109),Z3927⟩,⟨Z795,Z1583,(R u37 Z2719 37),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4064 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨(R u7 Z314 7),Z999,(R u37 (R u7 Z1971 7) 37),Z3323⟩,⟨Z479,Z1199,Z2253,Z3745⟩,⟨Z682,(R Z1473 u157 157),(R u121 Z2523 121),Z3958⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4091,(R Z61 u130 130),(R Z61 u130 130)⟩,Z879,Z1758,(R (R u56 (R Z2881 u52 52) 56) u184 184)⟩,⟨(R u7 Z342 7),Z1076,(R u121 Z2100 121),Z3415⟩,⟨(R u27 Z496 27),(R u57 Z1242 57),(R (R u109 Z2325 109) u125 125),Z3866⟩,⟨(R u7 Z725 7),Z1532,(R Z2591 u122 122),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4130 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z902,Z1831,(R u57 Z3110 57)⟩,⟨(R u65 Z421 65),Z1128,Z2158,Z3495⟩,⟨Z557,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2368,Z3911⟩,⟨Z769,Z1551,Z2676,Z4002⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,Z940,Z1869,(R (R Z3210 u122 122) u128 128)⟩,⟨Z455,(R u71 Z1172 71),(R Z2220 u123 123),Z3635⟩,⟨Z631,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2465,Z3936⟩,⟨Z799,Z1595,(R u56 Z2755 56),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,Z859,Z1724,(R u56 Z2807 56)⟩,⟨(R u71 Z319 71),Z1019,(R u56 Z2023 56),Z3328⟩,⟨Z483,Z1209,Z2260,Z3753⟩,⟨Z700,Z1487,Z2548,Z3962⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4105,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1765,(R (R u56 (R Z2885 u52 52) 56) u184 184)⟩,⟨(R u71 Z364 71),(R (R Z1100 u30 30) u150 150),Z2117,Z3427⟩,⟨(R u27 Z505 27),(R u57 (R u27 Z1250 27) 57),Z2348,Z3897⟩,⟨(R u71 Z740 71),Z1536,Z2606,Z3984⟩⟩,⟨⟨⟨Z157,Z4138,Z157,Z157⟩,Z906,(R (R Z1844 u52 52) u164 164),Z3166⟩,⟨Z436,(R u7 Z1137 7),(R Z2168 u122 122),Z3501⟩,⟨(R (R Z572 u28 28) u140 140),Z1320,Z2382,Z3917⟩,⟨(R Z780 u48 48),Z1556,(R (R Z2695 u120 120) u124 124),Z4008⟩⟩,⟨⟨Z247,(R Z964 u91 91),(R u37 Z1880 37),(R (R Z3262 u123 123) u128 128)⟩,⟨Z459,Z1183,Z2225,Z3651⟩,⟨(R u109 Z641 109),(R u92 Z1437 92),(R Z2484 u128 128),Z3940⟩,⟨Z803,Z1614,Z2762,Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,Z4074,Z35,Z35⟩,Z868,Z1729,Z2850⟩,⟨(R u71 Z328 71),(R Z1049 u5 5),(R (R (R Z2058 u102 102) u103 103) u120 120),Z3359⟩,⟨Z487,Z1220,(R Z2273 u124 124),Z3773⟩,⟨Z704,(R Z1497 u125 125),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3968⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,Z889,Z1791,(R u57 Z2926 57)⟩,⟨(R u71 Z369 71),Z1106,Z2135,Z3446⟩,⟨Z520,(R u121 Z1270 121),(R Z2354 u45 45),Z3901⟩,⟨(R u71 Z748 71),Z1540,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3990⟩⟩,⟨⟨⟨Z161,Z4145,Z161,Z161⟩,Z910,Z1852,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z444,(R u7 Z1146 7),Z2185,Z3524⟩,⟨(R u92 Z588 92),(R Z1339 u122 122),(R u109 Z2411 109),Z3923⟩,⟨Z788,(R u27 Z1565 27),(R u37 Z2706 37),Z4012⟩⟩,⟨⟨Z284,Z973,(R u37 Z1907 37),(R u56 Z3279 56)⟩,⟨Z467,(R u56 Z1189 56),Z2232,Z3666⟩,⟨Z653,(R (R u92 (R Z1445 u91 91) 92) u124 124),Z2488,Z3945⟩,⟨Z808,(R (R (R Z1632 u28 28) u30 30) u160 160),(R u56 Z2767 56),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4058 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u1 Z821 1),(R Z1656 u128 128),Z2772⟩,⟨(R u7 Z304 7),(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z3320⟩,⟨Z476,Z1196,(R u60 Z2243 60),Z3691⟩,⟨Z667,(R (R Z1470 u30 30) u157 157),(R u57 Z2503 57),Z3952⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,Z876,Z1752,(R u56 Z2875 56)⟩,⟨(R u7 Z339 7),(R (R Z1072 u69 69) u117 117),(R u57 Z2080 57),Z3386⟩,⟨Z492,(R Z1233 u120 120),(R u109 (R u101 Z2313 101) 109),Z3824⟩,⟨(R u7 Z716 7),Z1529,(R Z2588 u122 122),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4120,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z897,Z1818,(R u121 Z2943 121)⟩,⟨(R Z410 u137 137),Z1124,(R (R Z2143 u58 58) u170 170),Z3488⟩,⟨Z546,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u109 Z2362 109),Z3908⟩,⟨Z759,Z1545,(R Z2644 u123 123),(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z184,(R (R Z4152 u48 48) u63 63),Z184,Z184⟩,(R u27 Z926 27),Z1865,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z452,(R u71 Z1165 71),(R (R Z2196 u59 59) u171 171),Z3612⟩,⟨(R (R Z621 u5 5) u45 45),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u109 Z2424 109),Z3928⟩,⟨Z796,Z1588,(R Z2722 u181 181),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨(R u7 Z315 7),(R u92 Z1004 92),(R u37 (R u7 Z1973 7) 37),Z3324⟩,⟨Z480,(R u56 Z1200 56),Z2254,Z3746⟩,⟨Z689,Z1474,(R u121 Z2529 121),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,Z880,(R (R Z1760 u97 97) u102 102),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨(R u7 Z343 7),Z1080,(R u121 (R u109 Z2102 109) 121),Z3417⟩,⟨Z497,(R u57 Z1244 57),Z2329,Z3868⟩,⟨(R u71 Z733 71),Z1533,(R Z2592 u122 122),Z3980⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z903,(R (R Z1839 u52 52) u164 164),(R u57 Z3112 57)⟩,⟨(R u65 Z424 65),Z1129,(R Z2164 u122 122),Z3496⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2371,Z3913⟩,⟨Z770,Z1553,Z2677,Z4003⟩⟩,⟨⟨⟨Z188,(R Z4161 u63 63),Z188,Z188⟩,Z947,Z1870,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z456,(R u71 Z1174 71),(R Z2221 u123 123),Z3641⟩,⟨(R u109 Z632 109),(R u92 Z1431 92),Z2468,(R Z3937 u63 63)⟩,⟨Z800,(R Z1600 u91 91),(R u56 Z2757 56),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,Z1726,(R u56 Z2810 56)⟩,⟨(R u71 Z320 71),Z1023,(R u56 Z2030 56),Z3352⟩,⟨Z484,Z1210,Z2262,Z3754⟩,⟨Z701,Z1490,Z2560,Z3964⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4106,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,Z1773,(R u57 Z2923 57)⟩,⟨(R u71 Z365 71),(R (R Z1102 u30 30) u150 150),Z2122,Z3430⟩,⟨(R u27 Z509 27),(R u57 (R u27 Z1251 27) 57),Z2349,Z3898⟩,⟨(R u71 Z742 71),Z1537,Z2613,Z3985⟩⟩,⟨⟨⟨Z158,(R Z4139 u63 63),Z158,Z158⟩,Z907,Z1845,(R (R Z3179 u58 58) u190 190)⟩,⟨Z440,(R u7 Z1139 7),(R Z2169 u122 122),Z3505⟩,⟨(R u92 Z575 92),(R u92 Z1325 92),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3919⟩,⟨(R Z782 u48 48),(R u27 Z1558 27),(R (R Z2698 u120 120) u124 124),Z4009⟩⟩,⟨⟨Z264,(R Z968 u91 91),(R u37 Z1883 37),(R (R Z3263 u123 123) u125 125)⟩,⟨Z460,Z1184,(R u60 Z2226 60),Z3661⟩,⟨(R u109 Z644 109),(R (R u92 (R Z1442 u91 91) 92) u124 124),(R Z2485 u128 128),Z3941⟩,⟨Z804,(R (R (R Z1628 u28 28) u30 30) u160 160),(R u56 Z2764 56),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4077,(R u1 Z37 1),(R u1 Z37 1)⟩,Z869,Z1732,(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨(R u71 Z330 71),Z1050,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3372⟩,⟨Z488,Z1222,(R Z2274 u124 124),Z3774⟩,⟨(R u7 Z707 7),(R Z1498 u125 125),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4113 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z891,Z1799,(R u57 Z2927 57)⟩,⟨Z386,Z1108,(R (R Z2138 u58 58) u170 170),Z3449⟩,⟨Z523,(R u121 Z1271 121),(R u109 Z2356 109),Z3902⟩,⟨(R u71 Z749 71),Z1541,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨Z162,(R Z4146 u63 63),Z162,Z162⟩,Z913,Z1855,(R (R (R Z3184 u30 30) u58 58) u190 190)⟩,⟨Z446,(R u7 Z1148 7),(R (R Z2191 u59 59) u171 171),Z3525⟩,⟨(R u92 Z591 92),(R u27 Z1352 27),(R u109 Z2412 109),Z3924⟩,⟨Z790,(R Z1577 u63 63),(R u37 Z2710 37),Z4015⟩⟩,⟨⟨Z287,Z976,(R u37 Z1908 37),(R u60 (R u56 Z3282 56) 60)⟩,⟨Z469,(R u56 Z1191 56),(R u60 Z2233 60),Z3668⟩,⟨Z656,(R (R u92 Z1446 92) u124 124),(R u57 Z2490 57),Z3946⟩,⟨Z809,(R u92 Z1633 92),(R u56 Z2768 56),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4059,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),Z2773⟩,⟨(R u7 Z305 7),(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1914 37),Z3321⟩,⟨Z477,(R u56 Z1197 56),Z2250,Z3696⟩,⟨Z670,(R (R Z1471 u30 30) u157 157),Z2511,(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,Z877,Z1753,(R u56 Z2879 56)⟩,⟨(R u7 Z340 7),(R (R Z1073 u69 69) u117 117),(R u121 Z2093 121),Z3390⟩,⟨Z493,Z1235,(R u109 (R u101 Z2317 101) 109),Z3825⟩,⟨(R u7 Z722 7),Z1530,(R Z2589 u122 122),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z899,Z1822,(R u121 Z2944 121)⟩,⟨(R u65 Z415 65),Z1126,Z2145,Z3489⟩,⟨Z547,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u109 Z2365 109),Z3909⟩,⟨Z761,Z1546,(R Z2645 u123 123),Z3999⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,(R u27 Z932 27),Z1866,(R (R Z3208 u125 125) u128 128)⟩,⟨Z453,(R u71 Z1169 71),(R Z2217 u123 123),Z3613⟩,⟨Z626,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2427,Z3930⟩,⟨Z797,Z1589,Z2753,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z854 65),Z1712,(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨(R u7 Z316 7),(R u92 Z1011 92),(R u37 (R u7 Z1974 7) 37),Z3325⟩,⟨Z481,(R u56 Z1201 56),Z2256,Z3749⟩,⟨Z696,Z1479,Z2541,Z3960⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4101 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,(R (R Z1761 u97 97) u102 102),(R (R u56 Z2883 56) u184 184)⟩,⟨(R u7 Z344 7),(R (R Z1097 u30 30) u150 150),(R u121 Z2106 121),Z3424⟩,⟨(R u27 Z499 27),(R u57 Z1245 57),Z2346,Z3895⟩,⟨(R u71 Z736 71),Z1534,(R Z2593 u122 122),Z3981⟩⟩,⟨⟨⟨Z155,(R Z4133 u48 48),Z155,Z155⟩,Z904,(R (R Z1842 u52 52) u164 164),(R u57 Z3123 57)⟩,⟨(R u65 Z430 65),(R u7 Z1132 7),(R Z2166 u122 122),Z3498⟩,⟨(R (R Z570 u28 28) u140 140),(R u92 Z1315 92),Z2374,Z3915⟩,⟨Z772,(R u27 Z1554 27),Z2683,Z4005⟩⟩,⟨⟨⟨Z189,(R Z4167 u63 63),Z189,Z189⟩,Z950,(R u37 Z1873 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z457,(R u71 Z1175 71),(R Z2222 u123 123),Z3644⟩,⟨(R u109 Z635 109),(R u92 Z1432 92),(R Z2482 u128 128),(R Z3938 u63 63)⟩,⟨Z801,(R Z1604 u91 91),Z2758,(R Z4027 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4072 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z865,Z1727,(R u56 Z2813 56)⟩,⟨(R u71 Z321 71),Z1032,(R Z2033 u48 48),Z3353⟩,⟨Z485,Z1213,Z2264,Z3756⟩,⟨Z702,(R Z1495 u125 125),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3965⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4107 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,Z885,Z1787,(R u57 Z2924 57)⟩,⟨(R u71 Z367 71),Z1103,Z2124,Z3443⟩,⟨(R u27 Z512 27),(R u57 Z1253 57),(R (R Z2351 u45 45) u48 48),Z3899⟩,⟨(R u71 Z745 71),Z1538,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3987⟩⟩,⟨⟨⟨Z159,(R Z4140 u48 48),Z159,Z159⟩,Z908,Z1846,(R (R (R Z3180 u30 30) u58 58) u190 190)⟩,⟨Z441,(R u7 Z1141 7),Z2170,Z3519⟩,⟨(R u92 Z584 92),(R u92 Z1326 92),(R (R Z2407 u48 48) u63 63),Z3921⟩,⟨Z785,(R u27 Z1559 27),(R (R Z2699 u120 120) u124 124),(R Z4010 u48 48)⟩⟩,⟨⟨Z267,Z970,(R (R u37 (R Z1888 u5 5) 37) u45 45),(R u60 (R u56 Z3275 56) 60)⟩,⟨Z461,(R u56 Z1186 56),Z2227,Z3663⟩,⟨(R Z646 u69 69),(R (R u92 (R Z1443 u91 91) 92) u124 124),(R Z2486 u128 128),Z3942⟩,⟨Z805,(R (R (R Z1629 u28 28) u30 30) u160 160),(R u56 Z2765 56),(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4078 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,Z1734,(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1051,Z2064,Z3382⟩,⟨Z489,Z1225,(R u109 (R u101 Z2304 101) 109),Z3820⟩,⟨(R u7 Z710 7),(R Z1499 u125 125),Z2573,Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z892,(R (R Z1813 u97 97) u103 103),(R u57 Z2928 57)⟩,⟨Z387,Z1109,(R (R Z2140 u58 58) u170 170),Z3469⟩,⟨Z526,(R u121 Z1279 121),(R u109 Z2358 109),Z3903⟩,⟨(R u71 Z751 71),Z1542,Z2623,(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z163,(R Z4147 u48 48),Z163,Z163⟩,Z917,Z1857,Z3204⟩,⟨Z447,(R u7 Z1149 7),(R (R Z2193 u59 59) u171 171),Z3608⟩,⟨Z594,(R u27 Z1353 27),Z2414,(R Z3925 u48 48)⟩,⟨Z791,Z1581,(R u37 Z2712 37),(R Z4016 u63 63)⟩⟩,⟨⟨Z290,Z982,(R u37 Z1910 37),Z3317⟩,⟨Z470,Z1193,(R u60 Z2237 60),Z3670⟩,⟨Z661,Z1447,(R u57 Z2493 57),Z3948⟩,⟨Z811,(R u92 Z1637 92),(R u56 Z2769 56),Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
