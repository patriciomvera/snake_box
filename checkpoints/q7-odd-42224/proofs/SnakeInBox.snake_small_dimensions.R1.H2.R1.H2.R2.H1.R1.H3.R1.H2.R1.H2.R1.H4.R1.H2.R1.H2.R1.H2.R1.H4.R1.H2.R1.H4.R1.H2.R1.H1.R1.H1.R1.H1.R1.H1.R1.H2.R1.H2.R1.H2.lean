import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044908) (lf 57349) (lf 57349)) (lf 34638307680279) (lf 6376087579) (lf 3227907)) (node (node (lf 1237141) (lf 14362001487) (lf 1237141) (lf 1237141)) (lf 106115691405487) (lf 15705358563) (lf 3522861)) (node (lf 51129237069845) (lf 119311039013063) (lf 62129722662989) (lf 3178845)) (node (lf 1400875) (lf 12470404365078758056002) (lf 17114783927) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 139650191573046) (lf 13745036271621) (lf 13745036271621)) (lf 35737953558553) (lf 53332555767885) (lf 3326217)) (node (node (lf 1745045) (lf 14227898452) (lf 1745045) (lf 1745045)) (lf 35738356228145) (lf 13208337187768711561254) (lf 3506491)) (node (lf 4228112407) (lf 1794253) (lf 69826438324271) (lf 3539297)) (node (lf 11068532865974057410602) (lf 990910679573217476) (lf 8523833451) (lf 16107044871))) (node (node (node (lf 9887797112474236461060) (lf 12885549120) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35738222026797) (lf 69825498701915) (lf 3293463)) (node (node (lf 100615985504407) (lf 15435874404) (lf 100615985504407) (lf 100615985504407)) (lf 55530505183301) (lf 62129454243913) (lf 3195205)) (node (lf 123705863954585) (lf 14027432133) (lf 62129856913457) (lf 3211631)) (node (lf 11745452199) (lf 9076770979996205891734) (lf 1941693) (lf 126454038577176))) (node (node (node (lf 1695919) (lf 15435874371) (lf 1695919) (lf 1695919)) (lf 35738356244527) (lf 1585320401457348688) (lf 3490077)) (node (lf 972861642219094152) (lf 98531217821735768159698950) (lf 8255283307) (lf 3211601)) (node (lf 1368103) (lf 53331750395977) (lf 811059) (lf 3506547)) (node (lf 12953460911) (lf 119311307448473) (lf 2089185) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 105565330604086) (lf 872488965) (lf 872488965)) (lf 11437260579666835947542) (lf 16846135515) (lf 3326211)) (node (node (lf 1728667) (lf 819279) (lf 1728667) (lf 1728667)) (lf 106115691372703) (lf 1603338648727339076) (lf 3326257)) (node (lf 10478164980977407000588) (lf 7969930299079227113608) (lf 13429734148749316948012) (lf 3211615)) (node (lf 58826892337187) (lf 14698602707) (lf 9372063017957162926262) (lf 10469212167))) (node (node (node (lf 9739988966106397196292) (lf 12482895930) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1405158271937331224) (lf 12839366271999406604316) (lf 3211535)) (node (node (lf 14295474325) (lf 139652204838996) (lf 14295474325) (lf 14295474325)) (lf 1441187619047702576) (lf 135805189808295) (lf 3277117)) (node (lf 10805829787) (lf 1925339) (lf 110621361574202983892762670) (lf 3457381)) (node (lf 11068532865974057410572) (lf 990910679573102740) (lf 8255135803) (lf 10200907800))) (node (node (node (lf 253969) (lf 123158187999296) (lf 253969) (lf 253969)) (lf 1423171021246398492) (lf 69825498701855) (lf 3424537)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (lf 55531042086981) (lf 66527500738633) (lf 3293511)) (node (lf 123705863938201) (lf 13758931085) (lf 13577312605488510992464) (lf 3342703)) (node (lf 16040583343) (lf 119311441764553) (lf 69827243663455) (lf 10469343260))) (node (node (node (lf 5435957261) (lf 13422420040) (lf 5435957261) (lf 5435957261)) (lf 35738356211743) (lf 193520556802128) (lf 3457315)) (node (lf 32437673631771) (lf 126458200178887) (lf 7449960491) (lf 3391829)) (node (lf 10847144907794593103878) (lf 62128917192777) (lf 2023651) (lf 3424633)) (node (lf 16174686353) (lf 136904298930329) (lf 2040049) (lf 12214255660)))) (node (node (node (node (lf 4630618117) (lf 13893025846) (lf 4630618117) (lf 4630618117)) (lf 105015642742935) (lf 14967070875) (lf 3449251)) (node (node (lf 46731190542357) (lf 16107044943) (lf 46731190542357) (lf 46731190542357)) (lf 140200551833775) (lf 57731273482311) (lf 3473719)) (node (lf 10478164998020038557708) (lf 8560262142083443753096) (lf 1957999) (lf 3318163)) (node (lf 10994736881380318601250) (lf 46734814781461) (lf 25233924152) (lf 12885426183))) (node (node (node (lf 13490069641) (lf 123157785346106) (lf 13490069641) (lf 13490069641)) (lf 67624193450011) (lf 15101305045) (lf 3326223)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 12953575585) (lf 9076843046387410583718) (lf 3375425)) (node (lf 12819095707) (lf 6241787981) (lf 140203773485287) (lf 3424615)) (node (lf 7449485359) (lf 1540282755446358038) (lf 2056379) (lf 10201096216))) (node (node (node (lf 647199) (lf 136352327729216) (lf 647199) (lf 647199)) (lf 12685107357) (lf 105785658228184424664121374) (lf 3195163)) (node (node (lf 1261038683667218452) (lf 139654083887216) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 97926681079912863791333380) (lf 136904835915977) (lf 3490121)) (node (lf 123708011454617) (lf 647239) (lf 13577312604388730732592) (lf 3457393)) (node (lf 62126769446959) (lf 123709622509721) (lf 1720444884832075838) (lf 10469531676))) (node (node (node (lf 10035389090457605734408) (lf 123158724870216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 34638576148511) (lf 1859683) (lf 3260711)) (node (lf 10671595675) (lf 44535120453641) (lf 16040943843) (lf 3539285)) (node (lf 15503646887) (lf 101553901283135817486237712) (lf 1859795) (lf 3539321)) (node (lf 3959840803) (lf 9150593986187843240088) (lf 1974465) (lf 13422362668)))) (node (node (node (node (lf 188423) (lf 12214632502) (lf 188423) (lf 188423)) (lf 135252682399910) (lf 1810525) (lf 3547567)) (node (node (lf 10537345173) (lf 17046683727) (lf 10537345173) (lf 10537345173)) (lf 9371806279240076607646) (lf 61029808365639) (lf 3309881)) (node (lf 8117414155484147122316) (lf 876623) (lf 69826572574823) (lf 3440993)) (node (lf 59926672416811) (lf 1531270608053633044) (lf 16712130777) (lf 14362001415))) (node (node (node (lf 24740152582149) (lf 136351925076026) (lf 24740152582149) (lf 24740152582149)) (lf 1126004373065261226) (lf 14832803997) (lf 3326229)) (node (node (lf 10256777044239291965446) (lf 126458870415456) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 680003) (lf 62129454243941) (lf 3506497)) (node (lf 14966841503) (lf 7315497029) (lf 1974385) (lf 3359083)) (node (lf 7449600047) (lf 119311441649815) (lf 16846119099) (lf 116558433779736))) (node (node (node (lf 1433745) (lf 14227767363) (lf 1433745) (lf 1433745)) (lf 1581245) (lf 8265145767599913156766) (lf 3375389)) (node (lf 88520954912905) (lf 1630279) (lf 16175145161) (lf 3260747)) (node (lf 2886000675) (lf 1695943) (lf 1007715) (lf 3359091)) (node (lf 62126769446929) (lf 123709622493385) (lf 17114718399) (lf 116558702215196))) (node (node (node (lf 14026940553) (lf 136352864600136) (lf 14026940553) (lf 14026940553)) (lf 69823216672815) (lf 7181492323) (lf 3309867)) (node (lf 12550660251) (lf 12101532526851584983048) (lf 1941613) (lf 3490135)) (node (lf 1908903) (lf 1728595) (lf 16712130775) (lf 3359103)) (node (lf 31339772796951) (lf 6241869907) (lf 1144050660901912768) (lf 14362001452))))) (node (node (node (node (node (lf 286725) (lf 16643981356) (lf 286725) (lf 286725)) (lf 30239992635415) (lf 6107586587) (lf 3252619)) (node (node (lf 1269909) (lf 14362992726) (lf 1269909) (lf 1269909)) (lf 106115691405471) (lf 57731139264581) (lf 3457327)) (node (lf 51131384569877) (lf 119310502125705) (lf 62129722662957) (lf 3277149)) (node (lf 32438747504683) (lf 14430150867) (lf 16577781975) (lf 3506559))) (node (node (node (lf 40133315338245) (lf 105565599039546) (lf 40133315338245) (lf 40133315338245)) (lf 66524816023607) (lf 53332555767837) (lf 3178765)) (node (node (lf 10537345173) (lf 126458065109076) (lf 10537345173) (lf 10537345173)) (lf 11806208975238779568176) (lf 13208364209916567142438) (lf 3522875)) (node (lf 6375596055) (lf 1925325) (lf 69826438291503) (lf 3375461)) (node (lf 11068532859376786292748) (lf 990910679573217428) (lf 8523833435) (lf 16643981319))) (node (node (node (lf 9887797121270329483268) (lf 13893107776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35738222026781) (lf 53332690034719) (lf 3326231)) (node (node (lf 118209782161559) (lf 16107044964) (lf 118209782161559) (lf 118209782161559)) (lf 42336097181701) (lf 66527500755017) (lf 3211591)) (node (lf 123708011454623) (lf 14832771277) (lf 62129856716849) (lf 3244399)) (node (lf 12819226795) (lf 9076798002144061472918) (lf 1810621) (lf 131951596797976))) (node (node (node (lf 113261375897744) (lf 16107044931) (lf 113261375897744) (lf 113261375897744)) (lf 35738356244511) (lf 193520556818524) (lf 3522845)) (node (lf 972865490711134344) (lf 127008023060679) (lf 7315742763) (lf 3342673)) (node (lf 56628540137507) (lf 62127843418185) (lf 679987) (lf 3252619)) (node (lf 16174686383) (lf 136903762026649) (lf 2089153) (lf 131951865233436)))) (node (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (lf 11437233557518980268054) (lf 14832853147) (lf 3350935)) (node (node (lf 115459056910484) (lf 1695844) (lf 115459056910484) (lf 115459056910484)) (lf 140200686117047) (lf 1603340847750594628) (lf 3359031)) (node (lf 10478164998020038606868) (lf 8560226109437932765320) (lf 16175177963) (lf 3244383)) (node (lf 58827831877675) (lf 1761491) (lf 2039929) (lf 360455))) (node (node (node (lf 9740205138888510980100) (lf 13893058618) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1405189058262908952) (lf 12839352759550854397980) (lf 3244303)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 1441187619047669808) (lf 9076870068535266394310) (lf 3326269)) (node (lf 10805829783) (lf 128657491869900) (lf 132507192090855) (lf 3506533)) (node (lf 1433647) (lf 1761367) (lf 2089211) (lf 100065759117336))) (node (node (node (lf 385041) (lf 12885721152) (lf 385041) (lf 385041)) (lf 1423172670715166748) (lf 69825364451415) (lf 3473689)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 46734412128261) (lf 66528037642313) (lf 3342663)) (node (lf 106113677893777) (lf 15906611405) (lf 13577312605488510992432) (lf 3375473)) (node (lf 1450033) (lf 136903762043093) (lf 69827243663423) (lf 100066027552796))) (node (node (node (lf 3288473609) (lf 13893173320) (lf 3288473609) (lf 3288473609)) (lf 69823350956087) (lf 15101321437) (lf 3522851)) (node (lf 50031738724379) (lf 1646665) (lf 109412288176133265261609002) (lf 3424597)) (node (lf 10847144912193109417990) (lf 53331750363153) (lf 2023635) (lf 3449251)) (node (lf 1080969475564880016) (lf 136903761928345) (lf 2040033) (lf 12482723884)))) (node (node (node (node (lf 4630683653) (lf 116560447045686) (lf 4630683653) (lf 4630683653)) (lf 135802505322663) (lf 14698569883) (lf 3482023)) (node (node (lf 46730922074117) (lf 16107823216) (lf 46730922074117) (lf 46730922074117)) (lf 140200551833759) (lf 61029942616135) (lf 3506487)) (node (lf 103914654638235) (lf 647245) (lf 62129856929895) (lf 3342687)) (node (lf 15704899755) (lf 51132995510293) (lf 206716307046456) (lf 13422362631))) (node (node (node (lf 13490135177) (lf 12483067962) (lf 13490135177) (lf 13490135177)) (lf 94905178124558541550665770) (lf 123709890928797) (lf 3457297)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 869299194305052832) (lf 9076870068535266164902) (lf 3408193)) (node (lf 14966579355) (lf 7315529805) (lf 8855513644349823500462) (lf 3457383)) (node (lf 7449468971) (lf 1540278906820018198) (lf 17114816747) (lf 109961363914776))) (node (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (lf 1548475) (lf 105785658223678075989245982) (lf 3244315)) (node (node (lf 10330428896601853558792) (lf 139654620758136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 117111747322053) (lf 16712016103) (lf 3162443)) (node (lf 123708011454609) (lf 778319) (lf 16175177961) (lf 3482023)) (node (lf 35737416605713) (lf 136903762043081) (lf 1720444884831944766) (lf 109961632350236))) (node (node (node (lf 10805715085) (lf 13422592072) (lf 10805715085) (lf 10805715085)) (lf 69823216705591) (lf 6913040483) (lf 3309863)) (node (lf 102815008792731) (lf 44535120437257) (lf 16846282987) (lf 3359063)) (node (lf 126456052433063) (lf 132506252353737) (lf 137455464104146) (lf 3187075)) (node (lf 1548437) (lf 9150593986187843141784) (lf 1843393) (lf 647212)))) (node (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (lf 135252682399894) (lf 53332555817045) (lf 3178761)) (node (node (lf 1253525) (lf 17047347326) (lf 1253525) (lf 1253525)) (lf 1581121) (lf 61029808136231) (lf 3359035)) (node (lf 2080595991) (lf 876635) (lf 62129856897071) (lf 3473761)) (node (lf 59927477755949) (lf 12544200348022960848916) (lf 16712016089) (lf 15033171975))) (node (node (node (lf 24740957921293) (lf 139650460008506) (lf 24740957921293) (lf 24740957921293)) (lf 1126004373065261210) (lf 8265136760400524181660) (lf 3211543)) (node (node (lf 10671562903) (lf 131956428636256) (lf 10671562903) (lf 10671562903)) (lf 811075) (lf 66527500755045) (lf 3522881)) (node (lf 88521357631641) (lf 5167947789) (lf 62129856946257) (lf 3457387)) (node (lf 91277957943850287122169894) (lf 9076798002144061571270) (lf 2056429) (lf 117657945423896))) (node (node (node (lf 1695889) (lf 14362001475) (lf 1695889) (lf 1695889)) (lf 1548445) (lf 9371954918371161129118) (lf 3391773)) (node (lf 119307817394313) (lf 56630687899719) (lf 16712016073) (lf 3293515)) (node (lf 3422871587) (lf 1827023) (lf 1007699) (lf 3391859)) (node (lf 11215908654132681342992) (lf 136904298930389) (lf 9408965512754617893054) (lf 117658213859356))) (node (node (node (lf 14027071633) (lf 139651399532616) (lf 14027071633) (lf 14027071633)) (lf 69823216672799) (lf 6913024035) (lf 3391789)) (node (lf 14698373275) (lf 12101532530700077023240) (lf 62129722712165) (lf 3539287)) (node (lf 1908913) (lf 5839167571) (lf 16712130743) (lf 3383707)) (node (lf 34638441930791) (lf 8255152219) (lf 3187075) (lf 15033172012))))) (node (node (node (node (node (lf 548869) (lf 17046683692) (lf 548869) (lf 548869)) (lf 34638307581975) (lf 104576584825608357357961242) (lf 3285391)) (node (node (lf 1728661) (lf 15033172047) (lf 1728661) (lf 1728661)) (lf 140200686117051) (lf 13134568226422340206660) (lf 3178801)) (node (lf 51131384569869) (lf 128107668906181) (lf 62129722466349) (lf 3342685)) (node (lf 58827026571307) (lf 14698586323) (lf 16577781943) (lf 3539327))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (lf 66524279136281) (lf 53332555702301) (lf 3195149)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 11806208975238779568176) (lf 13208364209366475784230) (lf 3195197)) (node (lf 6375858207) (lf 1794255) (lf 110620845065368920025317422) (lf 3391845)) (node (lf 90673421238059478307651596) (lf 972894631594852500) (lf 8523833403) (lf 17046683655))) (node (node (node (lf 13691388045) (lf 116561118134336) (lf 13691388045) (lf 13691388045)) (lf 33539064438813) (lf 69825498701911) (lf 3375385)) (node (node (lf 12282224791) (lf 16643981412) (lf 12282224791) (lf 12282224791)) (lf 55531042054213) (lf 66528037642341) (lf 3227975)) (node (lf 88521223381137) (lf 14832738501) (lf 62129722499121) (lf 3285391)) (node (lf 16040452267) (lf 9076798001593970114710) (lf 137454792966332) (lf 136349643374616))) (node (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 69823350956091) (lf 1585320401457348688) (lf 3522847)) (node (lf 972865490711117960) (lf 117661570236615) (lf 7449960547) (lf 3277139)) (node (lf 56628540203047) (lf 62128917192781) (lf 1666398938913718322) (lf 3375481)) (node (lf 12953460881) (lf 136904298930377) (lf 17114800369) (lf 136349911810076)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 11437260579666835849238) (lf 14967070931) (lf 3416479)) (node (node (lf 1220629) (lf 15435874383) (lf 1220629) (lf 1220629)) (lf 105015911309487) (lf 1603340847951945796) (lf 3408183)) (node (lf 10478164998020038606860) (lf 8560262138234951729288) (lf 16175177933) (lf 3277151)) (node (lf 10994520702001000833058) (lf 1744981) (lf 25233924200) (lf 12214255623))) (node (node (node (lf 10268844169) (lf 116560715481146) (lf 10268844169) (lf 10268844169)) (lf 1531963) (lf 14832853205) (lf 3260687)) (node (node (lf 30238650343447) (lf 14362116182) (lf 30238650343447) (lf 30238650343447)) (lf 1441187618913452080) (lf 9076870068535266394278) (lf 3277119)) (node (lf 12819112095) (lf 1679437) (lf 140203907735783) (lf 3359079)) (node (lf 3288719399) (lf 52232641372183) (lf 2056427) (lf 102264782405656))) (node (node (node (lf 647185) (lf 126456722931776) (lf 647185) (lf 647185)) (lf 12953559227) (lf 69825364418591) (lf 3490073)) (node (node (lf 31337759301653) (lf 139653412798566) (lf 31337759301653) (lf 31337759301653)) (lf 55531042021381) (lf 132506789404873) (lf 3424585)) (node (lf 106113677861009) (lf 15906480269) (lf 13577312605488510795824) (lf 3408241)) (node (lf 35737416622125) (lf 119311441764505) (lf 69826438225983) (lf 102265050841116))) (node (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (lf 69823350956079) (lf 15101305049) (lf 3211559)) (node (lf 1270064574955225115) (lf 44535120453701) (lf 15906726115) (lf 3473749)) (node (lf 12282355879) (lf 62127843385361) (lf 2056419) (lf 3473785)) (node (lf 3959873587) (lf 9150593986187843240136) (lf 2040001) (lf 12885426220)))) (node (node (node (node (lf 9592613174099549683717) (lf 117659958689846) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 135802505322647) (lf 16846119067) (lf 3514795)) (node (node (lf 46731190509573) (lf 16643981391) (lf 46731190509573) (lf 46731190509573)) (lf 9371810785588751483038) (lf 61029942616103) (lf 3522871)) (node (lf 121508719763613) (lf 876621) (lf 69826572574827) (lf 3375457)) (node (lf 33538393350187) (lf 1531274456545771588) (lf 206716307046456) (lf 1695751))) (node (node (node (lf 109961364504713) (lf 126456320278586) (lf 109961364504713) (lf 109961364504713)) (lf 94905178124558541550665754) (lf 15101304989) (lf 3490065)) (node (node (lf 10256632915856673923078) (lf 139652339056726) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 565315) (lf 9076870067985174806694) (lf 3440961)) (node (lf 12819095703) (lf 5436448781) (lf 9372026984762365821102) (lf 3506535)) (node (lf 4228243495) (lf 1540282755446259734) (lf 17114816699) (lf 10201194520))) (node (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685107357) (lf 140202833862871) (lf 3277083)) (node (lf 1261038683667218440) (lf 13691846853) (lf 15638257865) (lf 3195211)) (node (lf 8264866511433774596240) (lf 909391) (lf 16175177905) (lf 3506545)) (node (lf 62126769446957) (lf 119311441666201) (lf 1720444884026638398) (lf 10469629980))) (node (node (node (lf 10805715081) (lf 126457259802696) (lf 10805715081) (lf 10805715081)) (lf 69823216705583) (lf 7181475939) (lf 3326247)) (node (lf 12550643867) (lf 57729796874249) (lf 16040943787) (lf 3408215)) (node (lf 1450151) (lf 132505178546321) (lf 17114800375) (lf 3219847)) (node (lf 1540244) (lf 9150593986187708924056) (lf 16712081633) (lf 1695788)))) (node (node (node (node (lf 581639) (lf 131953610063926) (lf 581639) (lf 581639)) (lf 135252212498582) (lf 53332555816989) (lf 3211529)) (node (node (lf 14295441557) (lf 117661971955796) (lf 14295441557) (lf 14295441557)) (lf 35738356260921) (lf 13208364209916567371846) (lf 3391803)) (node (lf 4228112411) (lf 12175328519692063703106) (lf 69826572574767) (lf 3490145)) (node (lf 59926672416781) (lf 1531274456545656852) (lf 136905708339416) (lf 819207))) (node (node (node (lf 24740957888517) (lf 12885450816) (lf 24740957888517) (lf 24740957888517)) (lf 1126003273486385306) (lf 1826911) (lf 3227927)) (node (node (lf 12282175639) (lf 136354475212896) (lf 12282175639) (lf 12282175639)) (lf 1613893) (lf 57731273498697) (lf 3547567)) (node (lf 106113677910173) (lf 6241755149) (lf 62129856946225) (lf 3539307)) (node (lf 11879702699) (lf 8191327264458147414166) (lf 2056381) (lf 123155503644696))) (node (node (node (lf 1433759) (lf 15033172035) (lf 1433759) (lf 1433759)) (lf 1564735) (lf 1843297) (lf 3440925)) (node (lf 720660063086346376) (lf 98530627489893313900199942) (lf 1925227) (lf 3342667)) (node (lf 6644097059) (lf 1958095) (lf 1007667) (lf 3424627)) (node (lf 11216124826914795126800) (lf 123709622493337) (lf 2089209) (lf 123155772080156))) (node (node (node (lf 14027202705) (lf 14227767375) (lf 14027202705) (lf 14027202705)) (lf 96111964126363120197550110) (lf 7181459491) (lf 3440941)) (node (lf 981886983952629915) (lf 12101532530700077006856) (lf 62129722712109) (lf 3359067)) (node (lf 1908873) (lf 6107603027) (lf 17114783975) (lf 3408255)) (node (lf 34638441930775) (lf 6241869851) (lf 3195139) (lf 819244))))) (node (node (node (node (node (lf 1161964990027055108) (lf 102266795671606) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 11437260579666835947558) (lf 14967087323) (lf 3318163)) (node (node (lf 1728663) (lf 15034081376) (lf 1728663) (lf 1728663)) (lf 106115691372719) (lf 1603340847951945826) (lf 3309873)) (node (lf 10478020865789331144716) (lf 119310502109321) (lf 59930162339885) (lf 3162463)) (node (lf 32438613270563) (lf 1745107) (lf 16577650871) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 109963645616186) (lf 40133852274697) (lf 40133852274697)) (lf 66524816023577) (lf 51132995575837) (lf 3162383)) (node (node (lf 14295441557) (lf 136353669906516) (lf 14295441557) (lf 14295441557)) (lf 1441187619047702584) (lf 131407143526599) (lf 3244349)) (node (lf 10551960982613777399830) (lf 1925327) (lf 110621361578709332567638062) (lf 3424613)) (node (lf 11068532865973856059404) (lf 990909030104334484) (lf 8255266875) (lf 85772107743256))) (node (node (node (lf 13691486349) (lf 117660629778496) (lf 13691486349) (lf 13691486349)) (lf 35738221912093) (lf 53332690001951) (lf 3408153)) (node (node (lf 14429905047) (lf 17046683748) (lf 14429905047) (lf 14429905047)) (lf 55530236715013) (lf 62129454227529) (lf 3260743)) (node (lf 106113677893785) (lf 15906480325) (lf 62129454063665) (lf 3309935)) (node (lf 12819226791) (lf 123709622509781) (lf 2089087) (lf 139648178307096))) (node (node (node (lf 1140957193) (lf 17046683715) (lf 1140957193) (lf 1140957193)) (lf 35738356211759) (lf 193520556818512) (lf 3359011)) (node (lf 1269787) (lf 126457663258823) (lf 8255299691) (lf 3375445)) (node (lf 10846928735012479320070) (lf 53331750395921) (lf 2056439) (lf 3408249)) (node (lf 16174817457) (lf 123709622395033) (lf 17114734817) (lf 139648446742556)))) (node (node (node (node (lf 1409392645) (lf 12214460470) (lf 1409392645) (lf 1409392645)) (lf 11437260579116744491030) (lf 16846151899) (lf 3424517)) (node (node (lf 15944596496389) (lf 15436734566) (lf 15944596496389) (lf 15944596496389)) (lf 140200551866551) (lf 1892455) (lf 3424567)) (node (lf 85837127663780156267462668) (lf 8560262142083443769480) (lf 131957302051020) (lf 3293535)) (node (lf 10994736874783114616866) (lf 51132995624981) (lf 206716307046456) (lf 12482723847))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 34638576050203) (lf 14832853149) (lf 3293455)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 12953575613) (lf 8781695141208057757862) (lf 3350935)) (node (lf 14966595743) (lf 5436448837) (lf 132507192058031) (lf 3408231)) (node (lf 4228259887) (lf 1540282755446358086) (lf 2056411) (lf 105563317338136))) (node (node (node (lf 385055) (lf 131954281152576) (lf 385055) (lf 385055)) (lf 12953559227) (lf 105784551419033653416149022) (lf 3522841)) (node (node (lf 1261021641035644936) (lf 136355548954736) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 97926090784102505085681668) (lf 16175145191) (lf 3457353)) (node (lf 123705863905425) (lf 663631) (lf 13577312605488242360368) (lf 3441009)) (node (lf 62125695688749) (lf 123709622509769) (lf 1720444884832075870) (lf 105563585773596))) (node (node (node (lf 5436219409) (lf 117661166649416) (lf 5436219409) (lf 5436219409)) (lf 69823350956063) (lf 15101206689) (lf 3227943)) (node (lf 1270064576834289691) (lf 40136939708425) (lf 15906726059) (lf 3490133)) (node (lf 15503581351) (lf 62128917192721) (lf 2056403) (lf 3506553)) (node (lf 3691405347) (lf 8265118743802991411352) (lf 1974497) (lf 548908)))) (node (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (lf 104465886920854) (lf 9224371956933029675162) (lf 3522821)) (node (node (lf 1243039678253408260) (lf 16644694136) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 9371810785588483047582) (lf 57731273252903) (lf 3211577)) (node (lf 8117414157133615939732) (lf 745551) (lf 62129856929839) (lf 3408225)) (node (lf 26941055131661) (lf 1531274456545771540) (lf 16712130793) (lf 14227767303))) (node (node (node (lf 1155085) (lf 131953878499386) (lf 1155085) (lf 1155085)) (lf 94905178124558541550600218) (lf 14832804045) (lf 3227925)) (node (node (lf 10256777031044749778950) (lf 15033204832) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 581699) (lf 1908841) (lf 3473729)) (node (lf 14966579351) (lf 6241755205) (lf 9372022478413690945710) (lf 3539303)) (node (lf 7449468967) (lf 12617996332616565440534) (lf 16846250171) (lf 13892780056))) (node (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 12953559197) (lf 140202699612375) (lf 3326235)) (node (lf 1261038683667202056) (lf 14228750533) (lf 16712081641) (lf 3244363)) (node (lf 8265006124671624773776) (lf 1712335) (lf 8892402629997261095088) (lf 3539313)) (node (lf 62125695672337) (lf 136903762043033) (lf 17114783935) (lf 13892812828))) (node (node (node (lf 11879456905) (lf 131954818023496) (lf 11879456905) (lf 11879456905)) (lf 69823216705567) (lf 6778806307) (lf 3195179)) (node (lf 120409073885339) (lf 12101532530700077023300) (lf 15772442795) (lf 3424599)) (node (lf 1368201) (lf 8855446076609906966672) (lf 16712130791) (lf 3416479)) (node (lf 1499191) (lf 6376104027) (lf 16711950529) (lf 14227767340)))) (node (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 1107989974220062870) (lf 51133398294557) (lf 3227913)) (node (node (lf 1286293) (lf 123159530176596) (lf 1286293) (lf 1286293)) (lf 35738356260913) (lf 13208364209916567371814) (lf 3440955)) (node (lf 6375596059) (lf 1695949) (lf 69826438324327) (lf 3514795)) (node (lf 11068316686594672508940) (lf 121510599237843) (lf 2056315) (lf 15435874311))) (node (node (node (lf 42334217805837) (lf 109964048269376) (lf 42334217805837) (lf 42334217805837)) (lf 1548349) (lf 53332690034775) (lf 3277079)) (node (node (lf 14429659287) (lf 139653010145376) (lf 14429659287) (lf 14429659287)) (lf 46734412161093) (lf 66528037642343) (lf 3178821)) (node (lf 106113677910169) (lf 7315496973) (lf 62129856913489) (lf 3309933)) (node (lf 12819243183) (lf 9076798002144061571222) (lf 1941725) (lf 10201366552))) (node (node (node (lf 1695903) (lf 819267) (lf 1695903) (lf 1695903)) (lf 35738356244535) (lf 53332690051153) (lf 3473693)) (node (lf 972865490711134356) (lf 98531217785703672605851654) (lf 7449976939) (lf 3178833)) (node (lf 10699552943005631823907) (lf 1712209) (lf 811091) (lf 3473779)) (node (lf 11216124835161333678096) (lf 136903762026697) (lf 2089201) (lf 10469802012))) (node (node (node (lf 7674638256168252833928) (lf 14228774996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115691405495) (lf 15772475619) (lf 3457325)) (node (lf 1286173) (lf 119310502125765) (lf 59930565189677) (lf 3440987)) (node (lf 127555161342088) (lf 6107619411) (lf 17114783959) (lf 3441023)) (node (lf 31339772698647) (lf 8255168603) (lf 3219847) (lf 15435874348))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ac424492b9332041a1fec19f0352138c0c8439b80420ff405580e712561e9c0358009136a1ee41cd86e90dd6183430886b30cfa27ec11f825104ae1eb43d487af033e08bc15449fd84b627ee04f81f487fb27241fe440384ba0aa21fec01f004601b4055892b13f6008402487d312f61f641cd86e90c1a1c5c20183fd044619464d687ce87fb02ac00080b50c7617fc32880ed07fa1f741f3898c93f725f44e4c25b11a925f63eb87d30fca0fac26d897b13d911962d685af06550ff620083fd08c925ae3e7897d0fb9100e4e4839b92560084024800b001a00044df80b70c7617fc32880ed08060ff41cd472d92d61cb24fcc16d00c527c60f1817e93431ddc32d492b80460084006892b0f66268425b84d509b61f043df89e70f8926864d080e7015626d24eec2470f5126864958021001a002c03689a113e21f143dc89c50f7a01ac032801f13ba088c3d585ef053602ac3e189f9042e05fc0df81ea93f31edc055817102da1f0403184bf13e61f1c28c854f13ef1d3c4fac6110ed216324f9c5810526086a4eec92b004226844f887c513ba1ea24f8c0211256008c3d980e7015601b4005800d003e26d44f7c7b70f7227b41f289c50f7927b62ce8979138d27ae1f383d5113e26fc455499993320ab24f4c9790b39279e23989e58912261e4f287248d8f1d1436349738156007c4c6492b9256039c0558023003e261c4c689b510da25cc3f849e58c1a1d9c2c649739342091c011806d00d60084024800b001a002400089c510e20f44437837b07321ba4375860d0c221acc32e867d0222067c21389730bfe18ec46a80b504a6088c41389e384be0a8a4f0c2e30b060f024efc92709192776123806b13b5261e49589a101ce02ac036806b00ca002c006801f131a0f9c4bd829b01fe026c46a80dd011608fc0ab83790ad604b410d89dd1026088c1568917130d277611f89c50732205c37482230c1a1acc12982a304be20c24edc2ad13a31ad44c9c6110ed2164235dc6bb055925e62bb857905d124ae00f8009001a002c01180ab01ce268449587f110f225e4123809b01c2022c1f4837913a221c2495c92b048e264c4c683eb07ce25dc45e837b13a3108c4e88398936f1bac3b5865c88df11bc0ab49a181ce02ac0368021001600344d087af12ff26dc4e2897e93b311cc25d848885070a0c03147298e521d4c37649d582da27524ebc12d00c52756143821693a70d5c1ac830e8c8319044dd49d18de20444331c6190cc5268601189a1136123ee47d8724939f078403149a18156002c0068009003e26824e6c74d13971ddc39249a7934e26ea4e4c99b0b2126864d089a3935a268a4d0c0e711aa026c11f80e101160f9c1bc83990dd6184432e81110846096442446418dd6108c4d046078c0e19024e3c30f061a0d0416b49c59376108c4d449c388d227063088718937f0dec1cc492b9356200a35dc6bb1256163a4dec2e3096126ee211839c937318ec3ba86508cf71ddc33d49b78f7226d605089829367157c1cc49b1935a20fa4d7c25903e926b612c88d493570fac4c649a988d225764ae86e8934f266c2c949a593360e72493c9270e49268e4bd8844934318444cfc65d022126763ba86769337242c3b34999924e196a4cbc7250c1a1d342a8497592f6229a4b9c04b000619dc4ba8972932b17a43e14993931626324c8c4bb0b1d263e1b9830e92f325e4436498d813603824c5c3eb07c2229a4c4c4bf0b1d261e1f583e10b22229a4c2c0a713070e1c04547278ed61c9a4c0c5e1109125fe2f987bc92fb0f9c0a880e292f7029c1f080e092f325e41f1887892f3029c070497787d60f544594975863603ac0c849738daa19440268049000a03bc4b8c18b063919c63a2867092df1de4154496d92aa1c524b5c77b0e9525a613985d28d171a2c3bd864492cf015418e862912cb1dd436a443388660e8a4b1c4310745258635c871d8e3e1c724afc3e30b3925763bb871692b70e0c1e0493592aa1d2a3bcc9350ef11cc63b587308d2b186434a49598fa6255e211846292ab1dec3bc4953814207d24a8c7310ed61dfa4a7c5b10ae525363b5876892970e1c2b9494992421d924a3c5190a9525162228462928710f42e749418872171249fc77f0d1f1dac347493d82e2086425884b308fe072429a493b876224e63bf89378ed61bda49ac77b0d6124ce1c183ba92631ddc323492f813a24b61c383a28eb3053c03146318eb2159230dc0550056189c3b9861a8c171b2c0a9c0550c1618c20a1c14302a6018a495c6190ee124a60f4802d02fd1bbe30a86ee924f1ddc359492584be246a491c47304462402490c77b0e59247e358891d8ef61a2a48dc59312330a9c48bc769122b1dac35a4913800e01542fe87750c51244600386030c01243e3a98728921b186435d490b8eee1ba2484c4bb10e5241e2398486920b001c18e86010ec61b5a481c473097624062c788ff8ece23f63068725090d23ee3bb876691f301540ee88f78c4e1dcc34248f5899e05c40bf48f3904e20cc41682c5072923c62b0820691df02c41d948ed82ca146c24f48eb8166111c13488e98762158c10448e786ca2396212846891c7107421f846291c3206c25f881c91bf237446084bf1185237626284bb1191236e40c84c51039236641c8803119e090412f88d783aa0a9246ac09b03e9) (q (ReplayFast.packedGroup 6 0xeca53bc3690aa129d627a819294e707a4538c03102fd29be1bf843f075d29b6262858c94d705c4534c03302fd1da63b4876b0e9d187e3b1861e94cf266c1ca4a658afa14b425549c181620ec423186f793821bda531c3c107860e2422d4a618fce297e12388048dbb1b7418e4a5d89f217124d5c3c91355296e21c83a28c9b193438f876f0b2129661d18307074d295e1c183c90745275e10e821b038e275a52ac177042d294e2b884b493870da42ca89c30ed1294638c8468949f0dec16283990e521212526c3eb09b6292e019830c949311e423d8904923f088412f81ed0546247c5204a478ab60e5a522c0ad1225290e0b0821c94570b145154a418162082247bc2db0941193e0ed88f700a919263b586488c3318643274a3f844e1aea314c62900a9287611381d50d7526ce16d872588e61272378c0a703e91ba612d8601815207d22d7c5ab0dd2214c300887b0b6220ec2b385af11a6136c4d989fd0b3a02343f385e90bd60f4c12188d1117e22d4211837b100a02041cb81d5143a1bc4306c90d055116be2d588c70b5e1832308c7650b2516be2d586e90b5e214a306c5ab0dd2214c2d8883b0c1a12ec46686110e49282e2f788be923305c450547258b561ba442985b11076201412086d392321642308c5670da518362d586e910a616c441d8567100a09042c987670c1a1c942de8611120e246c46686d384ba097c410865b82e20862308c5ab0dd2214c2d8883b0c22234440282410bde22fc0fa85950ece183432d808d013e1f9c21189db033a0442308c5ab0b2a1d9c3b4860d0c221c9435a874f144e16ac37488530c0221ec2d8883b120e233426a88050ada159c12081d5054a152c12f85110da62082374c5ab04b228fc46389fd0fce07d404688050bda234c46a87c7104208942f885f30b22234445f8767098a140c211860d0dd21c9451d8396947f09642d581f5010220144638567043a05c446685ed11a612ec2f888d10a0628f62c688fb120d28ee2af848694730dec2c9899b072d28de04081f48c0316ac30088c69467258423446018b56180426484c711a617a446846019466180251ac5eb117d28ce04689b38b7a07d248ac36905fa0aac48a86cc8c030b144d9860d0e2e16ac30088d30b5627f42f485eb0fce234445f842314630da42344a2f818e0872516c243054d180616285ab1136119419688670f4a22644fe87e70b1a1d9c30686008b5f089c11187c7104223544fe85b10b5e15bc2b381f3017a086c0458603826203f2300c7250dd226cc24480950abe11d423b8007072a180420f86030daf1b5c18e49b38dd21c944d9493192621ba2515c473090928a64688a278a062012512c2f7072a117c1d74a2389b628861f5859c943f0b14263848c943b159c12e825f0436208250dc423142928662398503090d26ce4d98488942f0b144df4a15858a0e72509c1d505592846061821a8db3130c2c94605863a181436c4a0f82c21282506c59501a21dbc38f864c9417087410c80ab04ba03441518a07922a19223acc1410eb127be061821c938b10b44e249eb8a3211142a783af0e961bce3bd86f293c709fc11d46ad8c5a1d1435649c5870a0e9a4dbc26b054913ce27985729363078c03149a3898a1f7a369c171095917ee2fd86d30639263628c84450ba925fe0ec897586de15424b9c2e909aa0b924b8c06b055525ae26f84e5090904ce099841108b51bae1bd83b08cff0be403682f68cef11cc24f46618b4a08ca32fc55d0ba5194645285ef113d184e3b586ea88df04ac23745ff84e60822010c22313c500161bc83be80030084002800d001601b405580010f5e09644fe81f50f4e020c4bf43fd8a3215221cdc5870435012617183c480030084002800113fa27743d340238daa0c72000c0050042002c004839b0002041c32040018cbe184c33f865b0c1a1acc0108005003e0024005806b0736008c3d9800d00da02ac32887c5009601240018001055a0aa4111825d016a1eac31d821b0bfe160433b87c704ca0ff43d4465189b619443dc83df12a616742ba857b0f8e1eac13589fd047e0aa43d386b9020e185630a86608ca3136c1c689ef0c8327f43d34005873602ac011800b001a002400f8005139226c450089a312f626344b586410ca125ae4b589eb136e041a002c39b015601b4011806500160034004801f000a28044e4829b0fa6041c32e86110dd625c443680a7136a0374070812907ba055a4b8c9c5137e21c443783d1131900164e480049257096c0fa467d8dd2097430686b305510016500897307aa0f9c00f80ab12f625d41cd806d00d600840268049001600340048005000224ac3ec87dd0fb626fc4ed86e90dd6088c306861111aa02d438b867d04a618ec23384690f9a1f242ff83f70842067c36a897092570f541f381070cb6197430686110d661c5c3758a07113e2274233892b05521114111825d1152204c504c5810435281e4e289ea940b088c4ed49ab88720e0c1d1428385020a0a4bec4450ba525d61cd806b0046002c0068009003e27240558975136226ac4d6885092eb02ac4be897510f2235411f81070cb6183435980ab12560aa412e81fd101a280e2bd821a92eb02ac4be89ab12ea2804083865d0c221bac4c683e7073a108c45e4a01847e23524f6c9d313d927fe147821a851b05b414682169333) (ReplayFast.packedGroup 6 0x27a62a889e906de18a2214c33708512cd620d84629667006400b80d49663096412d87ce965f110c2314b2d8bc617cc45f49819302214a505cb2b14162342595c5e10bbe22ea594c34f06aa153a593c331065e0e72592c25b0f911c3e36e85fb000e1afc0f8870f05a12c8e1a7835308cd2c861b2842108c10cde1cb8337073110a6302870308511c06588861708161c04386844f06f626fc1cb833708512c7e2f985f111752c761d6849c96372c442274b1985720ad41cc4b17910a17bc4484b15962a214c2ef884e962b178c2f888d09627048c0684b1186fa0fdc1cb463386fa106c220863295c316940918ae0961f0d541a985ce961b0ae415d8630961716942248ae093d315442a5836513d12c262d28275160f14742e84b0587320b342fe4b0395d2123416480229603144425646698cd21dfa55fc0b1088a2afa57fc5a504be07b415386b1123a1a6c4aa85ff040e198411a8af90ba6174405681b702b2100407681690ce2195257ec5010dad2bee13285d295f309945574a5388460da45294af7956a153a578c3e515e12bd612e8a02855f086410e82af146d2bce26883d30b392bc6268859c95df14642e74aed88ce2bae2a185d495d313ec23a848695cf02ac0684ae586fa106c1cb4ae38a2a13ec2a54ae184ee174a56fc471090d2b7649a854a95b709741554ad98302069256bc26514592b3e45c8acf115d2b563e487fb159e1fe2569c41f072d2b46421832a959f0dec5594acd8aea15ec41040d38032005c0694ab7956e0f02565c26d04de183a564c3710bf61b7a563c18b12cd2b162d2826512f92b0e040821c9583242c5594abf86f62af606883b10de6191255dc487157327342a54ab78192116c1dd4a5394a6153a55ac71d0ea92ace0488423072d2ac62d2897c955f16944bc4aad92fa2052555c5cf12720eba554c41b08421b72553c5a504ca0a94552c77912f10d861b583611225294e3aa871d08d127a628a802292f314642e849738c1e1b1416f493d88e61282489c4410892259a3bdca53078911ee0c3847b0c5d1dde2f685dd10a51dd62818a1e8ee70d944b3476b887a0b641de47638ae20eea3b0c2fd072611a23afc43d08c51d762f689988eb7060c489475386a2182c170475183aa154239ec73b0f9209043e6473b8486091c3f547398a061542313c03b06d6189a298c57d0a6212aa146c1530e2503e604e80bd01f20374146802d00c5105e2dc84168e670ef41df858305cd0d2e1a58347074d1c7e2dc80fb04751c4623a86308703110422286dd0c0a0e04003870f88ee18c207cc387017603e404544af895e15a425947078b0a24f237fc35913d11bf61ac89728d5f0d644bc42e986b20ba2172c35905c90b9e1ac82e685c30d4417042df86a20b7a16ec35105b90b8615b82e085bf0adc16f42dd856e0b72003c6af000d1aae35786aa8d131abc34446758d5e19d232bc6af0cad190e35786428c731abc31c46218d5e188218ec7110639015638880548df31c4438746c98e221b22337c7630cdd18f63b1863c8c6f1d8c31b46c58ec61b12011c775004517f63ba85fc8d831dd436046a58eea1a92312c7750c49185e3b986168d7b1dcc383415f8d7a057a093c6bd024d005635e80148d031af434046698ed619a2304c76b0c111b363b586cc8ccf1ddc333469d8eee1a72313c71f0c4d1b9638f86f88da31c7c36846358ea618d20ddc753037518ae3a9862a80e31d4c03846db8ea61d42367c7530e651a0e3a986ce89d71dec27546338ef618ca317c77b0c5d15963af85648cd71d842b246698eba1592333c75b0ac913ae39c84ea8ccb1cf427546358e7613aa202c6ff080918ce37e840487031b941c0431d8db60c720ddc6830375057e335815e8c5f199c0af462b8cd2057a093c665024d01c631980708c4f18d403840558c5e015230bc62700a9183e3158054802b185c00a46098c1e0052003c609000d291600c8a448dab0d5436a4a49857629224e1c4cb138529d61238a1c8c37005c30d4a7389b229ca483c4bb120d11be03d846e8bff07b42ff41678036059a05ac019016905a600d816882d7006c0b5438185720e02293c3550a4d0dc61a7837085a30ad4168452586aa1492294c3550a51114e1a98452889f0d4c227445186a61142167c2b5059d00ae00b802a8053005c01442e1803a0b8216fc01d05bd0b7600e82dc8173006405c40b7803202da1bbc35706ed14ce1ae853288b70d6c22d453586ba14d222cc35b08b114de1ae8536838b071453a413386b604ca551c5190ced2a8641a84c3104d2a7e2c182e30955292e1bd80b1076118b61718a4a8817102c02a427d8c5a09f24b2c31d12ca1c222fec5fd000d2a7621e85da921f1db4487848c8d471af4351469b8ef61a6a54dc0c704352a66261858c8c631dec3184a978b6e08e236ac31d0a4a1b543ba8740952b25543b24a938b0e032410d4a9181860ef2547c03301c92a3625f858c95170b8c4264a898992164a543c44d0896259a3a2c39107291ab623082ed075d0f0e2bf85da877b0ef42b583c28c5b1ab402a440b8e8a18b2204c409081608ea542c831107611144174a6786f6299c2c843918abe0e442444a8386f60e5a4fcc21b043203044fc4a81817a03724a1c511128529fe144828700c5273e0f289ce94fb0a44149806294f71bcc3b24a7986f6))) (q (q (ReplayFast.packedGroup 6 0x131c419438f85562e5c2a6421f8192166c2f585ed104617a42ee8203107620dc418821f071d1c6e21082bf1642182e4ae8394871f1e3c4128829071e0da41b78365104e0fac1e983df0f5a20bc416837b15fa1ac438a8ba308c6106c521860b126e1dfc38d826f15d60aaa38dc71b12ce0b7c2d085151555182e41383d3105e0f7c41683eb0f5a1e3c41489150dd60b7c057860a94871e3c41288290a322e9c3c187810dca1b3c52586eb100e02ac057896708f2290c24f4ba78a3226345be826f0b42259a57ec369104e0f4c41783df105a0fac3d6836506de1e3c41288290de6255448a86eb015e1c6c16f8519131a2df41368af78b422f4a38dc6cb0d8a054c565851d0ba90e3e23387150e32247437989550d9a0e3c2888519106a1c6c25782d91066245441382e505ee0f2c162882c922b0f4c1ef882f105a1d861bd83ae8e3705840b8880704d6197c103438f88ce0e3c38d421f819217ac2ee8a8507a60f2c413882d15ee20a4412878f0bd620c42f488370bba20ec0648a8507a6209c1e5882d0bda208c1eb87ad04061d8448a83690882112457e821f071f1b6c5d3421f86d21e3c41288290d6e1c6c3c08ba308d2183c31484210cde008c5ec85a108f209741358807043e127c490874b174d087e325816102ce087c0ad80ab0aca0e3c0684afd905220943c7891506d211242228afd0d6e2e8c3a982f70d9a1d3c5d3cbbb0a9d2e8e13681d105552bf634186db05ee153c0e88752922b0da422484450a32147428a87531226108415f846917460bda3b0c36903b2009c3b0854f0b9a245457bc2c510651d863ab874f0eaa1864366871d0ec2035a064c5eb0bda208c2f485dd040616740648ba68d1b13ec57e40c98bba17ac2f688230bd2080c2ce8bab05d6177441d85ed10462f44136825d0d1a201c2f585e90406167425b8837106220ac3c788251052123c28c82e715ee10f45428b95077a20b4064821902c205b4419806317ae11cc16280651226127c27d872f13962d9257bc51906d209b413784b70f1e209441487730b9e16842d18af712ce2f5c4194af783b22bdc2334bd58e3a119a5e8c5dd0bd617b441185e90406167425b883b106e20c43c788251052134c26d8835104e20cc28c847306d22f345ea81d903a22f5c5ec87830f021c7436d854909f62f4448982bd058a1184416841907430e0c1d04bd98a3225e42ea85a112252f5e1b484730a020b041fe89cd09092f5641383690a32153c3ab890d05552f4e2d1896691e70b0417b468d8bba17ac2f688230bd2080c2ce84d30d191cde05181f48d1b17742f688230bd617a4101859d09b617a441b85dd107620d428c85ed104609ac2f582030b3a12dc418882705ce0da45e687370d1a2e5421e85d50ee725b423347378a321cdc39886950efe25e42ea855d087a082405583bc8d1b20b441383690ee6146413584b70f1e209441488ed10660b145e889790baa15742ad85a1087a0ef405582090d1a1a4448e890b0d061ac447982fd084225c44894bd18efa2f3e4e58488979b20ec28c8831105e2a144c682db0f061e0437286cf075e157c24e4bcb88fe15ca5e4c42d07452f1e2d185ce8ee711cc419449786de1dca101c83b0af615dc2bc86af0b2e16644038835105e2a141358831106e26343c286950f061b945e187ad0f021b6c367851911d2080c1038497075e157c5e2849c892f058416d8497104e00cc187817f06be072c2a74203906e14642b08203093e2f1625c8832978702c4520856307612f062af848a977f0ec42ad897c977b0b641da4bbb83aa1faa5dcc93513191cb6396854e976f140c2a54bb592160e5a5d9c44508c11cb6396849c9763127439a87310dca1dfc1d78baf8ab62df24d4c3690122108c4d44bad8e520e525d5c4d310692ea61bd838d11e52e9e26d8826956b108c1b48469156a15425d2c5c303e92e8e341871a97431c1c4034b9f87460d1416a4b9d815610f4399400f88020434085800f00852e6e26d859c97330aa42a88b978db61ada5cac579079624ca0e0c1c1032526c607a823a83d307a44d84b9385b6111424e84670e3a1cd2527c2c508e60b6c52789bf0dce1bb44908683093a14ec17b4b91857a0c225c7ca03043a09740b082ab093e1b3c35b411d8216044408e8b8d808618943144b8b85ba2e2636286d6935326a450a4b878aba17425c2c1ef0bf92e0e2b183ae9703173c49a854896ff192438c4b7d888a173a5bdc4850abe0e52271c233046a138c07686570db92de64fd87c896ef15ec2ce4b75818e0e2c4f04b7384e607b4558893f148118ce075863296e3027c3f04b6f952a174a5b6c12308c52dae321871296d3098c1534b6783e211dc3334b6588ea12125b1c51f093909c60f680ad04e12d86049891096bf1b5c23b891096bb1e243e88966960f008c59c8b0712cd1cfe13985d0863b0c7439f45218a4217425adc7a510ce259a5acc5150ba128261458a0896af095c3e44b55823608d25a9c09f0fb92d461a7835308c12d3e15c82b507292d361a783550a912d2e3f9878b0fde259a5a4c88910be1e744b34b47922e0a92024c58300912d16289849c9687241c574852884e309c41044b0395d22c0c2808022968316041458218967f10f42e94b3d9186222c286832a967702ac10d4b3984f609e43144b3782422832232c7b708c9) (ReplayFast.packedGroup 6 0x311462784d10eba07543fd4c4f908e31360ea87f889a30dec2684c45988a07543bb4c458bba2012268c445188a14640b084d0989721140ea87f6989321340ea87fe988f212c0ea87fc988b146460f8c230e6202ac3bf821b04ba2632181c4db0af616740b8817f060613cc2574c418bda17a44274c39859a186a61bcc2b186e30e462183df1881310e2f688449883136c2ce856b187f30ec61ec0a1174930ee05083a2987330ac26d8c39186e16742bc89c0987330ac1e989c1186f17a460d49c18eba17b4423837b0bda1ddc404844513fa27043e74c1b8442306a61ac85304422082619c4f71863070c0c94c2f89de064a2a0c4450a812ce659c86290892174a616c4730972121a615c5ed0bd21ebc60e87c29487290c2314c29888a1bcc4aa86eb03fa25f2613c5a517a530962118bd29383108c4e04c23888a146460f87350e621b943bf8baf076130860f68273041d307e23984b9093d30760ea87a898371fa40ea881c983315ec2bc881504421eea60bc4970a8613aa60ac25304b220e41328850982716042c388d3182311144594963878e258a279c2190392176410e8087182213cc29a4c1188fe08642ec8534981f05c453183b90439302e0b88219043a04d4269859d018e0abc2ee8c0302fe30345318c0b14a5303618182e4981705c410e8c098102301e12981f4980b0bb42444c0382e2086410e8135037e02040fa825305292ec63eb832a8c17182c230421f8aee087a555c2db088a2ec42ac855f15552dbe111859104d62dba4dbc221136d300644b850d0a160caa259c58309aa0b8c2594bff848a08d25fec3990abe1212480c56112012fee20e844108c52d7e23a8b5e97f302f44bd4bf78186161c1e6895a8207040c2344bf5883a1104230412b81ca04ac0704bf38cde183a0a5c1710b0a086209ec14b027914ae295847f153d2fc6295847f09592fb65f689fd0e792fbe2f8883697db208c0648839106617c42628836827b04f40314beb819220e4262883297d301ac036855097cf01b42334be580620c2a5f1c3cb0b392f860e5817e97bf0e0c1e583a297bb1de41534af38aee2bca5edc6190f092f5e2b183b297a7174c4b6846297a302c416d8a78886702a42194add95ba17425e6c77d139612125e2c0930bf92efe4bc851915b92eee28c895516f92ed62bc8950975725544bc4ba78a3220da251c51909451bde37b84609743111c21f89668ddb1b3c3764b938156087257ec57b17352bd6136826f12cd2bae26d83df0b392b6e28e851512cd2a8e1b484c107f9249e49382a894c7134c2594a538bb2072414a4a43976a1c5a4a8c3d31735128e4bc8951094527ae26082db05f51ab638e86ad07291bde37b83ae936712e428c872492bb12e4551493b8a3226ca48ac2df14dd1d56111858e8e370c2415e84848d1f0da4233459781020f022a6c9790ab212722a3c543092e16842e8437f8d261a3c372877f177d080e4b084668193177441d85e9106e17b441185eb01920dfc2bd85770af21abc2cb85990406201c41a8a850a9a088413585190baa209c3d6878100661b6c18787eb06be07542a7437f8192177441d85e9106e17b441185eb10620dfc41a8547096e1c6c41382e706d215343aa880704d620cc3f5851903aa140c2a7874b0e9a25544e585d5145610f45ca882c8eab17ac2f688230bba17a441b80c906fe20d42a3871b104e1534173859b1056031c1de8a6302722a4a38dc4db0a8f0dfc41a859d0a8e209c2f488370982177441d8519019217b441185eb106227f43e6854d079620b45dd8a528a9b13044188369107614644178bcd05b62e4c150855f13d5151e2ee85eb10620fac1e983df0f5a20bc542882d06f627f43e6854188462acc4ae846289a3086410e825d015624ec2ea437f819217742f485ed10460dfc41384d10b3a0fac3d682210a82201c181817102fe086410e81bf026a0a521bfc21f10661fac2f48837098e0dfa2a0c82b04422e821bfc5e9106e17b441181d50bd620c41b485dd0a0615443a6875513961c741bf8a1f10590dfe41883cb150a119a020c6170c46010210fc4d30b39080e2f488370aee2f1441a40c98bba20ec2f488370bda208c2f588310192087c101837f122a09bc224854108ce151c57e86b10555150638a872112aa24342ea854105550dfe10f80c90bd617a42ee883706fe2b6c542437f8bd620c42f4883706ca119c10f80c90bd220dc1bf882d07be15321bfc7171216087c06485eb0bd220dc4188adb105e0dec38d8337104e02341f587ad156624ac3e64203843e03242f585ed104617a42ee8203107620dc41884411486119c38a837f105e2b6e1e9854d8a9a209a1bfc37f0882168c3798955076225f4055825d04d6086c4034a4388820da457e88270e2a0f7c59a882c922b087c06485eb0bda208c2f485dd040620ec41b88311486209c1f583d307be1eb44178a85105a245428c8aeb0b422df43c28783121a1b9438e86eb1496119c05588070a8e2b6c10d4aeb8f1e20944148ba70dd6292c055880715d6119c38a895515ea2632575c78f104a20a457e84970d622e8a48ac82707be20b41e9882f06f61e3c412882915d61b5c36282df122a2e9e37d86f3121a1c545d1849708cd2bae2d0851516fa2aac3c2878305be243438e86c51746119c1b7860e9487087c2f488370a9b)) (q (ReplayFast.packedGroup 6 0x14ae266852a93032cb44c0453188fe14c2512c7f5065524c6415832a9073225c19545f79542166606488388aeb0df400386cb0dba0b745a241fb986215d42cc88a90af222d451280cb0aee233456685f703f621ec5e888c68bef15d456088530b3222a42bc88b5144a2b341bd82570fce17dc45f8ba512622aca12bc25713f530c62ba8ac110a628942cc88a9011a02440fa82570fcd2b065668a25044215d42cc88a90af222d4058837b13fa1f9c04880d10bd6191c56088be944b15d43e38599115215e445a8577119a289461884db18851bb6239837b05b60b1425086ed073130c662785750f8e28942cc86af1861313e2ba87c7144a15e445a8599115215dc4668c4390f6231c17cc2db06f611cc25e82c509121c8c39586f30da21bbc1d982f9073202ac00f808d01c130fe0b0893c944b15d42bb88cd0af222d43e383eb10f60b6c1f488bf0b3222a41bd88c708e612f416284890e461cac37986d10dde2892618c033138d11be01980e5061e11bc0704ba5816203422ccc9530aea30ac2bc88b5159a0964129880510a620ec2cc85e911a2075448f87c7014e15ac5d283a2940f281c0684c2b847e254a60bc89b06552e2e4398a5111592a4e2a28c16937b229c1c188b28e3f11cc25e848681f703ec194871f186208f2140c23d0502064a2b4c27f043107862c2856903ca0784549456982e213542b489bc957711142208b8a8ad315a40b884d51575306e2cf85c49807140c0e7854a8e631cc43bf8aae952729fc549806297bf02041d14a518982146455547738122286a3aec47102c212c2394c22f0bba17a460d87ed045e300c2f48c810eba0da42ee8c351012313c26385030e52170c1298b31019216941398a51185602845ef8c3f088a1dcc4be4a518846310c528472983ea27ec4a9808d18fe30ac50d8729143d306e60182211902313c60d87e9098e140c62f8c830bd630da641c221190230d45cc826518c6032455a825312a630aa640c81d0442213a5f1c57917c531fe3e582210f9d24f625e893c98fb062c2754c7b85aa0e9a63cc32305a931de1c580c7043a086c045816d02620a5259fcb3f078931d61c580c70789303e2bd8c0f0b3931ce1b5846898e30dac23348f7897a11cc47b41ff83fe128262fc23f048e317a637c2c1058e24125e8c473097a0b145e88c230911319e42187b70442204262cc2c50911314e222897d0ab60eba066c2db058a12f423980cd09411cd610e813504310336397873512161b944df80cd14f1313e42582211031310e3938613058a02445fe466b87661b943354c3f908e088440a4c37902e08844244c2b902608844224c238dca1caa5ccc36917312e7e5cf83a498331d342ac88fc980720fc110880c977705b41488218977305c410e4abb843205fc0188a7e953f05c42568219043a04d4529494385c62a7c4a183ba948705640b3452384da148c2e849c1818a27ca117cbb503f61eec61585dd0f8e17ac3de8445045e07d404f87a7011a1ef43dd80a10f720dec181c423148508be12c8c6d0f5d07ee117877709b607ec5bb83e50af62bac1178c53176a17b4423884510923164222857b1662094c2118c0b0192118c42685a517761c520fdc22f0eee08bc5da81fb15d6270462141fb98a608bc1818c2b0bda2ed42bb8847109a1fb405885191332212c25c8c230a0607ec5dc854a949309cc55843038bda2022117cc531856088411783030ad615ec40983df187d0c0e57588130606228c2ee88a90fee146445084730972140c55d464b939a121a181c29b0a720c0c2ee8c02845f314c5da8c2b045e306461b864b0bba292445a464b83ea22b43fc808113f6140c50187db18160974123864b115d292611f82530192302c2d28265154a22ba117c5dd045d19f612881f4846330b445b422f8442314c615822f046219f411f8a4917360f9412988170192302c2d2826511722a9655282a894930884524467d8cfa29262bd85eb102d19f65cd83e5102e07d45a988b70ff6091c04085031816280c45c825d0c97249c6164231959a22fc1f28b9a845f0dec110829b18a630ac1758c67159a30d411781f5100a027c04087e714062acc123867c845f226411f825304b603243f38c0b100a024421188cd18de09741318261043602ac117865d134219243098717019e0e74234800d189d08be3d2889902160444075822f046200ec01f803d16b6186c524851309fa18d432580ce98df0dec1548ac10d65319e6298c2b18ce3164636c23f04a60324562826512dd31662bd81f518b231ac2688c0b16e131ae04f87de98b3111462c4c6984ba2f4a633c445044231646314c658b62094c11d4c638f96096c62fc9fb0f9519a62d28ac503da19a2629cc4118be265426d822118a62ddc62dc5e91039314e26d822118c6314462d844507be314c2f48c6503ea027c3f18c5988463162632c25304b603243f185a504ca3092631c5f507ca2ddc40e4c5b976a3182627c06d0c3530de1108c1912a22052615cc2b186e15ec4a88c4f18b631862f488b098b7316c62fc5e918bb17744684c5b8af62bac26d8b7707ca314422285e918a6316421189fd0fc5316623187150e2e1bcc48586eb019a2a0a62bc557061631561a382d698a717a44524c518bd222ea627c4db186e2ddc1f2857b12a22bac0e58539060617b46238c491896) (ReplayFast.packedGroup 6 0x17ac443865b0b3a226c43583d315d608bc441887f174611145be898d0dd6119c2d085a30242125a44dc17d09820da464d854e8cb7320c0be88570f2a12dc26d888b10d60da4347854f0a920c960ec81d109f61404489420f8502225c107831f8bda210a107c281112e320c2d2876512aa24740be835906b60d741328af91942174c4478b8f14c6134c4088161095607b4107857101560f142f58883088a221a140c281064a0c7a201c1d504820082193c00d0c350c7e0be8539064e0c7c201882b0b62094c28785c4880705f442187f503aa1dc448682410cb50c960be828110861dc4486876512aa0c9418f8403194620ac3fa81d5048200844088ca7113617842e189fb0875329e415884302fa018402f85c715f20a540a5888e9947094c2d88061064e07d40c98c9d810608f2201c17d108610e43eb8c9d0b62094c2014c9d8fae05f441582430cb6326e0ea87f48cb70084154865b1021100e3fa8a9903aa091c2014c95994e05f2649c2bd0615324628a863494330764156465b84ba0994649889a85030a0464d42af86de11a214cc22514810a0632d85c7055e220c030805f064e096450c82990b6207d4041828094330d641ad8aa0855f05f432d825d0eca255450c881104fe20ac557888f0b0a05c41574a1980be196c2e3806103ee0a642d88c908cb7196c2b385e3113628644418c9184b21dbc38e8767121607d4648808d192a171250cc65b0ece272c0be8583111e12fc4458a190fe932460be8539064e0c7c287477b8156085a32dc65b1056093c648465b9946196c408876512aa24740be835906b60d740f68c9d135a1edc1128a410412220c05583c50ef615bc44785db155e226a651c65b0eca24744d6816110220c9c3db8225195620ac2d8824f194532ae0f68c9d040d196e0be8c931136196c44785190eca248410c8161183e222a654c387173d329e262888a994b11cc25c84849947070411c4ca182fa15dc0fd8979111d1d562628754993f0b6c1d74b8f82e2134c5c7477b86b20d6c1ae877a993b09cc64dc5e31135297620c8a5c8c87190c5544c9989f2068a64bc4450dd5325620c8a8310fe10c44a2888699270d6c1ae85ab0b02176a648c5b11531323e2ad8aee99130de41d84c6f86b20d6c1eb8a9092df25bc5574a1186f61114181489381560ed20becc8f02f9154e05e821c82fb0d741ab8553112605f42ab88970be2177c2f78843142231bc11388d50f6d31be44b817d0aa6224c1ab835d0aae17c42ef889b1086072c644882b18de09043fa4c89912e05f42a9889306ae0d742ab85f10bbe17bc5088843039616c42c88771121a0aac12e8a989423221c42181cb047e28444ed4c6f84ca27441524a11847e226c421806100be088c11388110f6e094c415829504ca0aa43588955158a220c498c587142105f644985ef02f9248e12f8a2c82fb225c25b8923112616343b7871d0ee2221c14d8553064a018402f8327063e1fd40be823f048224c42d885c50bbe106444d8463088a220c54c82970b0e05e46484a9980c20c9c54c417d9116224c44b8923110e0a6c25b8325064e0c7c6378223044e20443db84d910d616343b3890b02fa023405180a71762286c43f417d80be016c0fa825b02fa055c5404c6f92462434449832500c20c9c18f82a704ba177c44d8265126216c41298a99832608e23b1c76309690c161d383a3060a0b52491c8930be2210a2ddc2c513b115560f68c6e8aa7224c4918c8f112e17c442185530aaa322427c8325064e2cf42ef85bb0b82324c54c859093a700cc4e94a9986b20d5c1ae822704461edc4088171111e07d454c8177014e315a649c8430eca1d9c48e89cb1926088c4088171120e223a649c161192605c4481888e9927226c421832500c2017c193831f10220a5c135820703da08e44984c8f8bd2224a643c2270549248e4498c87111e0c941938b3d0be2323c408884309f217a444b84bb1245323e2e08c87111e13e46478c91958607d2647c57b112e323625d8a3c99171d9c4e58906991301841938192990f133c5c74a99953221aa3bdc5830ef532162b883c4932f131c1b48996971723045c588b69907177444d4c8186d2152255ccab9185923be1bd88ee98eb23ec4ec4aad8896174a08ccaad102d045e1eb83eb05c901ce46988bd0bce233a022c117023201cc0224c6f84e6081a47fc8ff0b192ae628c8ab898bf2aec24e4c4f89761632621c2c517f930c602a87468b7316e407b823a952f13bc54b4c13850208ea607c26b04ca16c44034c0b881618fc05c4bdf814619f2345c0d50d1608325e8c3830b2e2e7a580c1611601105e07b8416961b00b406e4381961a0e022a3c34f0a8d2bfe1108afe95770adc55d4bbb89a6303a4b1c38312c52e862c28c0a971f0d641ae84ae87030d4c1c04b0f8af62e3a387c2b50e1d2c1e5878b0695270d3c549470186a61c024a1c58312852d7615a8c6e86c30d4c1b044f38b0a13ca56dc35515b5125e1a7849696b70d4c5d04a8786a62a1a489c35312252aee1a98aba968b15c45ef4a4f8982293a596c89916b52afe3ea8b5c956f088455f493b8b0e2ada319c4b9127516a62d4863288f707c423d40fb8b7203ea515c4bd14552bc62c08bba8e53032c3944a638aee298a566c57715e11d4e00e8752958315ec6094a2f8b0e28ba550c58718e9)))) (q (q (q (ReplayFast.packedGroup 6 0xe3405381f51006260c07389c916aa094c60a8599156216943c287830d461b945c18bfe8267026c09945f7946a17dc31c83e100661c7c45188af088a32042c684b7142a20d41098ac517121f8238fc03307c228d42fb82e90e3e111444e8a15150a09945ed82130fb6108c1218bb104ca16943b287710ede2554486871d15f217441548469116214440e5835f18ad2ec62c684bb11591c7e01983e11902163425b84bb142a084c38f87df114227e45c4c96d12ad1c7e38f882f17121c52109c0a3028a037409d88830e0e084c5d84c818eca1dbc4aa871d142a272438f8897158a255c416471f913a255c3ed46398bee28d406583ed071a029c0fa823f194627246558c8106a61104222885b10de1fe445687db070e260c073858d0ee21d9c33189cb13b21c7c15e82c1058e13fc1d386dd083218e404b810a995722bc2c6876512aa2b141298834990328d4651858d0bee1d94379892112aa32ac640825d04ca085c41788271066058447b4cab8bee0fb4653c0a7180d328e484887509922302484c4c3121117de51a8587079a0f5410d82e7190617dc650c43d154117de12e85f7114621b4261858d0eca25542e985a512b3285441645f78bee1f842118bd30b4a285441a45f78bee1e0c3bf871d129a163426189588bef174c2d28a150f9a17dc64dc423192b2a642c64c83814604ca341c6f312420ebc2ad855f0ba61a0c25049f5898627d2640c5d30b4a209c41782db18a50516016814501b92e264aa8b8898df1bac633ca7b0b212f6e25b858d0eca255426c8ba7088a2a1457c88b08e0f1c1c10b4bb1852a06fe0df817e974f12dc26c858d0eca25542e985d50b4a2e9a5d6c7150e321bcc4aa894d075e1754249858c967f0de42ad8b3e971f1744291851f12252e262d28afa96ef11cc1628bad091127d64fa877e96eb164454a889696ab1f941f187d895a322cc1f1889c85730adc15c885b088a0eba54cc76f0e3a118a53fcc970ff129f600c801d0769299e54a859094cb18f45654a358b0a05c42a94a1584a623524fccac5106527ce41f89d78992212a4e9c94d14d91c16382874908560c6c29246c98d9219ca4e7c46302fa106c01149cd84de0a9a4dcc4450ec125ce1a88972931b255437982b718a6216a49dc019003a29e43cc489b8ede1c743b289550de611144be8c5314ce11842d085a305be0cbc5c448978fb62b143e6439f885a10dc1cf85ad0655223e4aa8ac48e8b0b144e5890b0e8a2852445c34b0a1d1ab61bd877d0f06242c37286ac910f28b43bcc7791589220e0a283c482670e2c063808b02662a82271cb5509c516b62d68bca90ff10dc19540c1818227ca435c5b5136104fe0a6813f00c5215e05f80e09087051404c80dc907307a447a482b880e0f4a408c05902ad00be01780628feb134c26d82e68faf12d437e84ac8f6f133c29684ae8f2b132c640476b81561daa17fc3a305fe0e9a3acc7591186132443b475989961314439470782da018a266c4cd14c91a4e17383ba8d2322fc21a87e68d070584334c25d042d196e2ee8a348c171774454459b886e2b42101c203054d07863898452806b00d40f04417806a273a09ec035027907a601a81e8865700d419540f9806a03e2207c03514fd101e01a8a7c87a700d44fc43c5806a275a1c4c0350eb1050e01a8142850700d4141435d806a1c1a031c03500c50d661e78b7486af10b421b883880f301e403e817e86630ac410d42818712105a107c0ed137202e202fc8cb1166207c4de88a710f20b8c02f89331276103c2b941eb914e10e43f2417d88c60cc42334061887210b421b8bb080bf15c417183c913c224cc49d8407168900d601a8897041e32542c64035806a17ac4434035806a320c0be85ed1086171c1ac806100be0d742228281111e2e3c2bb84d30956222c408829708e215b41ab87b703d60d6c435887f06d20b141bd860b0cd2108c41587d706ff09544d843578502223c5c78811006a02c41ab435b89a615dc4af43578bda210c6418281111e2e3c408826b06b20d745318161006a0c7c1e98c2110550c7e222837e850300d42f68843190605f41ac835714a221ac26d81eb0f6e08bc140887f07be0c3c5bb801f102202c413580d517b62632140c17d190617b4421803514a221ac0f587b7050220442bd84d111150a06222826b149624e44c641eb89b60fac4e94035990605f41ac835b11062e542bc887f006a0f5c5da859d10d617ac44584b709a6221c44783690a32016c28187f480b728ac4e68548806b220c2f5888706b20d6c5da886b0502123c550838b0bda2ed42bc817d0a720d64030805b06b60eec2cd803502e607ac0bf428182fa0da43db835906b6220c5ca887f0bda210c2bc8c8306ba223c5c78a6309a6222c4088c6702c212ac16284c704d615c41e280ab041a1a2c3488693123a009c341871d0d620bdc3478ba308921d4a107c281112e083c415831f111e2e3c2f683d38b62320c2e3806100be0a5c1298a98863f05f41408897190614643b686db0cb6221c18f8883176a21ac2f6889b10850c7e1408897190605f432d888707a620443b28955131a09ac18f465b850217ac44b43d38502225c2bd83d318de220c2f58c8302fa221c5288a2310d50f4e1408897190605f42f688430af614643b686db0ede1c743b8890d0eca255437988570f2a) (ReplayFast.packedGroup 6 0xaac03784688c2b1a1c30a88450f2e2164453826b0446235411f825b04a61f6441687f70b4a07b44438a2d113a1ac435a86b907aa247434d8955129a1c7443685550cc2174c2e8859517f606dc0c5849509961b541b088e48c2b1a1c30a885111aa2cc4129842310461a8413985a5108e25de2228bd28d430f5441f86a11662108c4258745899216343a287668d431a844258767113713242c646a193f61f3c211884b0d3f13243a246158d0e09ac44d8223100627f43f2842311aa094c2cc85a50c2a30445e9461591aa094c2cc81ed0b4a27f43f2842304d60f5443c88c5058a091c0f9838b017e022c0738bff0d3e1a8434d86130e4e18543588395021a0aa42af819d091525860ea8a3112c20aa244dc68704d6328c1f682eb113625dc401844513fa1f94657896112ad226e13585910ee2243444d87f913fa32bc3ed489b8b221d944aa86f3123a09ac222889b1372175432f849b040d328e343826b01960f5465b88950f46200c43c89fd0fca108c65786b10d661ae448e895512161c744ab8c730892231416283950ac6156c1038ca3041132de13588d5196b08fc3694ca39946174431f81b7081532c61aa83530ba91a1e0968809102632c450a8c6301922e442f4881d0d0e07543f446878486108c15486b112aa16a45858686932f140c0ea89970ee932ce2bc838b017e16743fa83c0996304b44048813196228546318b91100e108c2d28bd3087a111440a873381360e2c05f80e100661cca658c12d0fd204b440f880910161e346318423048e28545c888070b4a2f4c222881507aa203440c84c9058a16343b287710ece1dbc4aa890d13961c742e882a912d611a40e68360995f091c1534b9d973a174a62fc9d910992dbe222822304d616445b787650ede15742ad85a10b46247437989550e3a081c47583af0baa119c0db849b0e0f125c29286d50e920d9c0a9456f84b61c1c21c856f070a317a3b1c9e105c61d8a181c42317a6156c1814cad95b62bdc2e84cab8baa174c2d18ada99532bb41554ca386f602da343c5a510161e3415486b10d72255438e85d11612145424b84688a8f2d7c24441ad835a06c45c3820683bb01bc02a85470d0e077262fc5c5180330042fc431d88e612ec22085910ece272c3b8890d0eca255449089d9058a0b2462f85d112f22e3c28f831d03a60aaa62fc5a10b92317a650c5a50b311d8e0558583041a08240b0855d0cbe174421e85110ec514260368468863b240c4ec82c9063a1422080c1010729323e1398c83942a208a181c5a506060324640c08d180d316600c801b0419315e19783948ebb07b42d285550eba199a5edc51102c212ba44dc3ab0b221d943798955131a26e44be835105be16842d1889b0d8610840114bb18ea623ca5d6c7fd058a1fc25d3c6670b96127a5c8c26b04ca201a36cc6d9058a31d25c4c1d513b52e0e1af8b90967f14641b4850300b52ab64a48a858066296e0538ca8825b296c016812d150a15ac04d80bd0116037c0fa81290226055a542ca5b005a04b404d80bd078a037a52dc12d1293026c05e80e091272f3c3b34883991e0ec2408c58d152a2bba109c4c305b6084a34cc4c30d311c1e0528a5a8deb2524250469985b61114109c58d04261d92334c6690ffd1a0e42584d1108d084e3798893042519a63fc87f114a220022cdc42d0b35181e04d80748acb05f4471896680eb161c06180e101be01d41e2413b80de119a002c005072d04ce2208b34825b28d409988bf119a159445a812d01360f8c454837b07d621ec46384bd16ee04ec301c4230fcd04ee1f5887b05b60f8c454813b015629e437a89cb118e0cd623984bd18b104ee2bd813b02ee087209dc57b027504b604d80bd0266234c51a88cd0aca22fc30183e1115200cc17588b51132219c06e89c90fce108c096856b03ea08fc40288c7011612ec07381290b1a055c3b887670ede019433189cb0e3a0434483846911c60cd428184ff159104b64e4812d0435180e46988b5117e2264433887b09860b6c40288c708e616343b287670de624844e58a6f11ee12742448907036e0b0428184ff004617de3a085268acb233445f83d7079a0f5446988a905ce21ec261858d0ede1c7464187e71942255a19cc8bb045311cc31986cf0ac904ce099809b0af602f4501821d02ee037409d812d942a04b209dc88301b904b60968811052904ce05e809b027628d4424813307aa22ac1f0889f06f622f4175879b110a22e43fd88b7097616343b2876712aa272c48389d9067213fc16681f504a620c42d28265155a1c3a099c8bd11720b9c43884c3026622ac1f682db014e07d445b89830b1a1d943b38921139624f44ec8161057a085c4e48253138a180a109c9550d0504ee05e85f710a228d44268a85108e1114334809b07c221141bd844503ee032c09d87cf0846118c38a8719175a1bcc4a686eb0b22048411480b50c0e1a6209dc03301ba05145ef813b0e0e084c12e8ba68cd3211c428883f09860b6c4fa858d0eca1bcc490884b075e24f42ad81610cd2174a542ca35109a161c1e683d504362114173883f04ba320c26187cf0b1a108c3b2876712aa242c59f8395058a212a2fbc0bd0bed18e638e876e8bef28d42fb8639131625dc22289c90fca255c38a8955158a1c7e50a85988c73232c1738879026622cc1f6844505b6)) (q (ReplayFast.packedGroup 6 0xc0c2208449088a1eec5da87b314621c54390871712aa243448582ab17460e740ec82bf195919ae31080710f7a1efc60380c903ea096c3d387a9110e265c3dd8bb50f65188629c85f88b3b30741524577836a127a2b7c5150dad15361ce846901ae01b459382f306e200ac31086e28453174411485d289b72f9c06a44d7971e197a255c19d020d0fae164839c87af10841b2846886ef2b6c656837719550e3e28c8bd90baa0dde0e8845f071d0ce65d182ab195a1124576422988922b6a0b9c1dd0ba1045e2d184410ba501c609680711042214c45f811703f605cc45483e312be029c65389c9096e20ec2f487e704be090c46888c711aa170c4028c450752140c0ffc2a9057a277a0b9c1fb11aa17a411f825b04a623443f3880510760754211825f05521ae438e8a31144621ea08bc071025a208442988d30446235412d82530fce20ec052c25f016d01c6038812d022e02940b988bc825f146449089550a99045e0388849025a205c1358117025e17a435688bb043e22e41bb88710982285441888b70b4a25dc3fd411780e221240968817025e0f5c1f581171156285441888d5047e1fec45b8871113e0dec2d281ed06720b14135822903fe22e42bb8c5103aa131c2818add0a2212ac23886310e4612120ffc2db097a11cc333866b0e5e07fa114c1ed0b4a227c1bd8871116e0ce462881ed0b4a09ac0ea8229054a22e435886b30aee24743ae433989a6135c19c88b888df0754553412f80e222f4052c071109204b40528a151061029640b82230b221dc4486826b139228b43ee407180e2029446a823f014e0e1c09688091662301c41187ed04e607b4237812f0746211c20c8445184d11be2d28791107a21041e683e1108e20fc2228ab10f0a1e0c351871d17fe198463880e90306062c2b24385870a2f221adc4c912d504560fa8b9f074600cc26d846f022a0392052c071025a02940b9c3e306b617a4356817314b504662d28a2d110e1ac44578bab11610296038812d0e3e24ac053811904d604bc60380a50446225443287a30ade22cc3f28599088a16940f68ac510061e143c1890d0d461c741548661046a074c0e686fe814b01c40538c070e3e04bc096892b023209ac052859d194622cc44385988b3b2dd43f2412f814e0e0c1d1842d0b3a1ccc097845a8b3b029c54280e48233029c50a8b91100e16943438815023211142ce878317a600cc4bd86e5083202ac64483a28d0f029c1c183a30832285440385a517221a1c5e9492b847e1bc238fc071071a04b41e683e10b3a09ac54584451256280438f8223112a21943d1887911aa094c40185990b4a07b45628bd30f0a1e0c212841d121a1a8c38e82a917fe198463881cd01d22b1a38fc26b110e0a9c358891d12aa263462c8cb116de1c7a495c12d00e20f341f0859d071a24ac5aa8223014e301c5ba492b80e20296052892a95172b44437822314020a9c35a894d0b2a1324456459d903e20544068a15100e0c3e562859d0efd05ce1f1803309b6293418782d302e527ce3568579176a2e544ad813708b60e86190842d05aa0e824f6c4db00660fac4f649d78e4e184c5e083948d0f10f4399459d929a1634264881880e31a1c2ce884504d601c446a823f13ae17a4452821f1146094c0648c4b12dd275e11f826b10fa21643cb83d7113a111412d82530fb203243fb85a503da2b1463687850f06074c0e686a30e3a198411a86ff831603a42b246ad8fea1bfa2cec0710d0e167441e879111aa08fc35685e9109e087c42682531662208c3f685a504e607b44bc87850f061a8c38e8661046a060c0c580e901d6125c3a8c42308d11ab646a859d00e21a1c1eb83eb108e20fc22282531662208c2118c8f0d5a2ac21bbc03309b62934187834102e70ddc02c817300f1167646a823f0d0e09ac038859d0ea217a410f8cb30606094c22280c90ff222c445781d512dd25de0ea88978a062efa3a8c26b084608fc1eb83eb060611143fc886f12c231822cec8d500e217a42ce825b0fb61f8c59281d518d9167603888d50ea217a410f8579176a167425b825b0fa61f8c3f087df167e2c923a8c3d707d6096c1298b250fa6225c3c086db0bd21f7c3f18615898e140c1b4875085971f4c5da87da80e301c44228687114e088c13588d504b6094c3ec882d016f274451640718c2a1a1c038885111aa2cc4129842310461694139897711aa094c41187ed1662211c05b87650b1a275c41f8033096e212c4e384bb151502de42381ed04e6169411f8791107a2104065891d0d3625542d48661161617440c18187031632a438b8719121625342c689f3184202dc31d85fd0046025416589ba93e714440b08495109a12cc4f94ca99616211c13985a508461e4441e8841019632a461080b70c7618fc011840b06ce11a2654c5d10a22174c3c8883d02c232a441f8033096621344bc884f09b205fc0f481f3025532a6211836108d101c630a868700e2088c4fe88d50fca094c6548598996f07cc42b4ca98b4a108c1358bd3087a111439988b280e309ac06588d5047e096c1298cb7112a21943d187e50b32200c0f68887145a1ac435b891d0d3625542d485ff0cc22c2c0c18187031602dc31d863f004617f4205803f06ce00040e98070994709ac3694c118892118a0eec2ab08d206c40ee48e58842175465486d48d43) (ReplayFast.packedGroup 6 0x69e2248c1117a61c5c4858a46832f1a1c2d8819503ea1fa455b87f9010602142bc8c65047a30cc4a741958b6215ec0fa80810106021410e823d129e13dc0e0406988d204cc35886b30d6a2554485864900d105ce00c801700361a2a034cb331962035c1ce8a47164e0ad42174041863a05cc12e82650082089c0c4404182e6099412e831d0c4206540348419084601042cc87e50b6231942e280f7180101062108423083209b4137826504ba16443b8876f0c321a0438e8b23032e0a7c0e9868701ae01040d389fb0f99069e2d882390b8a060427c81a6832f16443b886810c32106412e89db032e07d404680d700ce064c04f873c832f276c2c8876f0e3a2c8c3b886810c321084211841904da09bc12e868701ae01040c989fb0e7901060048040832716c411c85c503023262034c195063a05cc132825d00d206262cc816b98ca020c60340698c4209b4137826504d609742c887650ee21d9c3b7876d12421864340890b0e3a2d3c591813308c611a422285cd06be065c639836703a601b403489db01ae035404980b90c7618fc3608023178a19c436384dd031211f416e81a309f213fc16883950ac618ac0c9849d02d5064e25b8bed0b6208e42fc81c5032606f42ab41978b221dbc38e84630b9a11142348b230ece242c5a787710c321d94490876d04da09bc1358acb0c5218f433780b901a203540498bc50c360bcc1b082f105ea0e540c4847d093a158c0b5862a832b200c0b98265032a10642fc853908361084211831d0c4209b413785910ee21d9c3b7861913961c745918333032e01ac06b809307261fbc3f585b103b9065e18e817304ca09bc1368621032a108c2fc85390b221dbc38e8b2306661d9c4e587710c3209ac4ed82490d4e18f40cb80d101ae2f9c22280b8832f10645918421083618840498393032e2fb42d8862e8667102c47c86a90492276a0cbc7ef0a8e1ff20cac31d0c4205cc401800b84de09ac2c887710ede186438e8b2308c611a4222800b0122034406b80b900da2992005c5910ede1c74231844508d21dc430c826f04ca09ac005806d00de03544ed80b904921a9431d400b8b221dbc38e8b2304da09bc132840b0d5209244ed800b11f105ce18e89fb02e6225443287a30fca024421181950442207c4018247118a28444598a2f02c205c4465847306661e143be87830f022434331890b0e3a0aa40888397182207340e9803d032e158c314862b0bf90cce123842306660aa435986b91342242c38e8111073a291c4ab833b00762e3a199c2470846074c19987210e2e198c4858111073a291c19d8b8f17a50cce0e981d5048e108c0998957182211a421e8aa105ce0bac320803f0666267a0cac9fb02e61f94211831d01221e8c4328895032a091c65786b10d661ad435c89551342242c324871d02220e7452380d702663044234833b007610be17982290c810c9e518832686731864485871d01ae10bc1ce4195900605ce4fd831d044e1b4c2c886210eca1dc43b78955121a1c741558195067205cc12381d50fc50ce60998cb1084610843e883390fc505ce11385910ede1c74099876512aa32c43b3890b0ee224345a7846902e60d9419c4195863a089c2c8876f0e3a04cc3b8890d05561d944aa8cb10ece272c30c86210da627ec3268247033607340e987d1032a10643ef866b0d3e168423a85d3090e1124264848a8d3f108448988e4832b14e411385910eca25543b7871d0ee224343b381950d3e1f7a326c539063a089c31089fb02e6108c3e44173844e16443b7871d02661d944aa8cb10ece242c3b88619121a2d3c0b98c1108d21a8404889bb164e035c179864082e7089c2c8876f0e3a11a4608876712162d3c3b8890d02661d944aa8cb10da605cc5a7855b18ae1932245c48b07260b3430d80d68d0f02340fa462f8fde07762e287fd09f22d7c24541958d420aac1538463088a11a46088133196216443b287710ece18644858b4f0c820c541978b27072a024c2b1855b0abe17440d881dd0c1e1c1c30d81950c7a244406a862f02c602e2326c5a50b42168c12486ab0db90cce197833313ad19061b886e10dbe008c30b85a10a4118863d1864d1665002e137826b044e16443b8890d17461dbc38e861908c611a44e1844506de2b2c31e80b901aa0344005861a86730aac0ec8338885f00342a64281885e0a0218ec0710f7a0c7431087c50c8202342f489fd045e1f0c3d387b3084628c438b890b14361efa320c6870f7a17a44fe822f03ea1f0c3d387b3047e108c4b087a88c430c7403887bd04461eac310808d013e1e9c2118a110c821eec12e85870102086a320c7a9011a027c3df87a7048e28443dd8a2f02e21f0425d858d0ee21d9c486866313960aa4088819d120d188660381f50f5a096c2d282650f4e108c5e984450f76161c63b431d80e218843e185e900e21ef43e286ad063a097413287ad0106319218ec31d0846190218ec08d0b221d9c485876512aa24743c387b10f6a0e5c2b1855b06f61efc2e985d10f761a7c18e85110f661f04259816102e2081c3d546ad80e21ab41328c070f591ab665a81f48cd716443b389cb0eca2554483831d09f2306c2e94641813e1e9a310c0710f7a1884343866b08461902343c25d04d609943d580c91812280a335c62100e21ef43c387b10f6a19ac046809f0f4e))) (q (q (ReplayFast.packedGroup 6 0x113c05a8643146a0a6c00586530c0e1e7c446886110ea0ba445783e7006618f446088dd119216343b3876d1216272c36d89c90fc21ffc62485470a062e0c2a84653946a232c43a83e915f9183630687708c9b091c306464791662b344374643857e002c3038a350f3e223443088c1115e0b1426489c90b1a1f843b3862f9216272c2a3c37b137e0e5404a8427083e151a15fc00b0bd628d446540b5889e0a8c1df80b5057d14264bc8a9515190afe005862f0c0e0afc2d2862b0a11190628189068c7f094c2e284f9120d142650a8826857f002c4e4862b10aa1e4c439886f0fa61fc425d837b0b1a1d943b8876712aa243448585d10a46174c28f8213150e08ae21382c90729084e123863e816b113c151800b0456181c261858d0eca248437981f71276142410982db016a15642e4849c816b113422582db06f6130c2c687650de60ecc4aa8cb10ede1b443b389cb0ba2148c28f82db098616ec42f82bf016918fe0e982a88a13130c2c6876713961422115c3bf089e07dc005822b13921a5c3f286070c7e22ca303c3d10c0d18fe46282c5097a11cc44a886506f60b6c2448b770e46109c20f892116c6008a15fc63b0c7e008c20582bf0cfd18f626c898e8c5f21e4315c3e700662522284c5bb1159122e1bd8c9e889f002c2e383bf0f8a1ea422787c10bde1f0c3df858502e20874055853909161ecc26a835d05b20b8c3dd8a6d14f629e2245c4c508fb16343b389cb0ee9113e00583bf089e11be2f787c2889f1f143d484bf0f7e0754181442f858a1232214c2c513cd0efe2f5800a871f253c0428c0686ef12f437642a384d60a8c1b3cb91142a1eaa151c26504ba002c18e88d504ba07cc05e821702ee05b4151431d82d61eb2181c50315710a8e1c480dc852f23543d44229923a25542aa8b010ba107764b6868e834f13a436a400b8b8e0a6c00540198032302a0cbc9390cbd03261c580c7077d01a64d0864680170c740058069032e06fc0d38c370bd22e8445d87fb1172075412382a90d621acc4aa867b155e032412981dc834f1fec0d381d518a1069e12382a70d62255434d891d034e205c2f488bb052e094c1144297848e0a9c359867b0d62255434d891d03ba08a641885a503da15541388661123e2be458482350ba6061c0758169041f113c37c867283bb16c46038083116e08f428181810341069e5d085e90ff622e445d824703aa0a8c35989cb0462140c45b4197801627f43ee4195940e0aaa034c00b063a22f411385910ee22434034825b04a61f7456b883080d3002c45e831d044e16443b8890d00d22b5c41887fb048e05ce15380ed84ba05aa034c00b16a607d2020c429148d002e18e80710082094c00580c90b4a0994076809108462f4c21e8353088211140348729034e17a41178ba110021fc43ff8a3112da25e2034c423012209940348a2c81db094c06482650b4a096c11f8b2501da31fc2f48ba10fc61f840ea8aa481db096c3c487d10faa2c9412980c904ca169411f82a70d621ae448e869b12aa1c7458585d1026605cc3e581ed0aaa198411a81b702b2062c07686530caa195c488840b1552024c178417384a6032411f8b2504b617a45d087e308de1f82005c04104a6096c11f831d02e6108c0058221044e207c60a85990b4a2f4c2228ac11166064e0f98c76801708fc12d825302e6108c048800b032609741328c15172216445088771105e18642c38b3b01a1002e310880300161b4a0b9c7e50f9a089c13286d280830c74038804102e61ca40fa808d032e0204501825d060610f41a98441088a0654064820f034f069c2f4822f1742077445841a78486169421181a703aa258415486b10d661ad435c89551342242c324871d161204441ce83d7007a00ec15a82290c360064067420f845e2e843fc81dd85ce2a820cbc1f516f2065c06481dd0482099439481f503aa0aa4358895515f22e845b8419783ea0774603822f18d6027c4cb87d282e7010418e819702e606fe12e826502d603220b9c173032702442118caf00d30bc4034417382e603242d28241054e1ac435986b50d721a6c4aa890b0c921c746588b0b156204cc0c981f703ea0234068820f046a08dc2b1818b06660e5c32180b88327090415386b90e3a04cc35a86491666169435889550ba22ac45858cb10d3624740c98c5b03da15543308235036e062c34380ed01ae195432b840b05e2009c554885b176a21520c9c24115fe318a0b9cc0703ba301c046836703ee16c40ea82ab0d661ad435b867b0c921b6c06b801f02e6071403384190326171427c897f034612dc0c0823d02620a5c0e381be82e7023435a864901a202b435c871d07ae04cc3588955196205cc2d880690832171427c833306ed0d9e603836703bb17a40ee4367980e02342d881d505561acc35a867b0c92035c1b381c500ce10642e284f90346060464e4367811a1ad432480d101561ae438e83d716661ac44aa8cb10b6201a420c85c509f20ccc631838f0af608740b88b7080d31ae438e81a700d1065e020819704ba09940648c65037b020c0fa4197863a01040de81968667027c3e841bd88462de20cbc1970d0e0bc44b881bd0d410bc635a86b90c921c7428480d6838b07641b78a330555065e0cb80c9038a2b5c5bc41dd813e1f8a0e2c5a517a6112435c871d0d0e01a20decb7f01ad) (ReplayFast.packedGroup 6 0x171407a89b1038708f40e18c2e875b063c058837b04d6088404881950dba2af40ec81d10c8a1134227431d854a0efc40f818f116602c411088cb063a0edc2cc431d854a0efc40f800b031e0884058826b1196146415f86450dba1f9421a825b0e4616c42e284f9185a231215fc91d12aa2e1c52042a5877e27f43f28189100607542e3829b03c6002c15282ab11661ac42c38955057e05c45618c0718ed0afe46585190baa10f455080c9079e0b9a152c18f077e062440181d50122091c0ca82ab0d6224844aa82a51196161448c42a58a3217541d689b31189062612e82650311063e0f1818f054a1ad44a68591077e1012152c939031e0afc18e83bf03c6249c495873703c60c7449c82a50f5124ae11f82a6854b0754152823f048223543d649278fca1f2c3e684030f9110164fe87e4831f078c202818f0e76274418e81e3054d1b1e3b28590871307b42d283890aa9063e20282bf063a0efc0f1881f0b321e8c432889503da169412186c70d621acc48e869b12aa26842aa8233046a2c2457c85d102b213a407581690cda26742fe8023031e00f4213809502211cbe4aa891d023e046c32f8208834b16c408881070832039c2e2823d09f22b620c8c3150a0a00fc0c881a48e3f23543e242bf924e0afc38f86b5129a0efc0f185910e5d1c7e49c89270e3e24aa2b6c1710b0a15b44f787d6925724e4493831d077e078c15281d51006299c49582a492732854493472f93921f9238fc9c90e790afe49384050e5e1ac435a8955129a1c7c2cc8af9057d1cbe4938539080a1cec18e81e3054a072c363872f03c6163c3b28955125707543f58af9146a1ffa363c4050e76078c18e82a503aa1b1a493c31d077e078c3e2892712561a7c2c7492b8f5a1dc448682a704821ea2493c4050dfe1e9a2bac37b0ae9239601988e490571604415462d89aa18b22b2cb230ac924466588cac81bf12f406f470786aa1c1a478cb23139d239655689c6910f161454f411984ca046202dc4c100b521d65928b7890ab0f2c4f942bb85762d7a3c9c265110d18b61ea862c8ebb00744b9414d829a2c32064c58701911cce2c089fe8dff027c6034405880a285437f472f896e237c53587588e3f078c2c846ff877e1a7c3e24405863a2854202459d8b0a232a202c9dd03c60efc3e2858f0ee224342ce431d880a0c7413287ad13921f32202c26b04ca1014376c7ab142a201a202c0ff0dfe099412e81e3063a052c3f5873d106a075425f86ba863b099412e8a1506390cfe205870d0dda2c6c2e7840515b6109c5938109067e1542087c40b0e1a1bb458d85cf080a2b6c213810f073910161be841f08091bfe1df86ff0f89043e19d810e8ddb156c37646ff982a2352345c5d316261a2a37dcb8504111be60f186d50016117404886dd174602c4056840b0e1a2c6c2e98cab084e291a376c33715ed1b7604880d08dab076415546c7877e200a356c97908e62f32355c1d510051a7e26287be808316842d180408d1717442e9851d0e0101062ad80408caf161c4f743b7876e2be20cac0910329194e27684808c9b24744aa820d0ba205842888a628c8f0b142638bfd090a024c5af4643890a2d9423b88f1004619b40b4463d8fbe091c3fe453d889a183a227c60f123a19bc520820d03de05a21dbc93f0bfd0e26119815902d10c0e15a82bb0909078e00585ef077e02d411381e310f2088440f88030016171c46781d50606232c2c2817109aa0d741ac8219043a2b0c16c88b304ba02ac0fa825b14f21f9432686fa8607089c40181d5118a140c151c4b91571078e05a8227077e002c3388227100607540f181f5047e305446289270ee9078e1138221103e02340f18ac30b0e161445988cb149e23120f1c2270442207c40181d502e2232c2278303118906ae132824312dd03c606280f1011504062c38a9a81bf0b142398bce816b002c15180b50c8618f432b810104461e8c432800b071a23144fe88d50fca08fc1298599100616940f6868b0cd60f9c26a8033071205fc4e381f3196e072c16c80df01c2039432381ab03c602ac29e837b119e1ac435985030de618c433d81a9076e11d401f803b150d0e2601983e702de0e24329468b80161a7c2f7868a81bf0e2407280df005a02ec031469f8202088c46a82530b3207b4401823f13fa1f9446287a310ca131c0ea850305520db62d28add0d621adc34d89550db62ffc2e9855101d6047c1b6836315b5194e04d80e48a7b0e24154816f17c1040634f86ab0cd614e41c6881f101e1e34005881911b6285463188070b4a090c356865314da04043b2877112aa243429e85d08d5b00cc26a83e705c6271a080c5a506f629b43b287670d36255448589cb0ba2174c080851508960b24166870e8d57207c50a8c63100e2064265858d0eca25542d285d104861d9c4e5890b0ee2243434d82c5020214f629e82a8820312145fe85610abe040411a4657801602d4321863d07d2087a321c0b50546190c1df86570d43206c11188ca8caf195c34fc68b0d2f17bc005468b919e088c40e46718bde233a32bc6710446231446a84b90cad19c628c8539103e206446d8a15100e2abc3c086db0a8e1fa2335c80d044621e232bc80303aa140c5df82531941194e45982231029190e05a800b0c7b1eac11185eb0f89151e0ea8bb6889f232c25e88c4816b)) (q (ReplayFast.packedGroup 6 0x17ac42a85e9037d080e1b08b5d05ed06fe08783250bd606fc10188771162230c45d8445076e16642d2863f158a2f4c00e877d0832272c0508387074e0af45d088c908e612f42444203864a17ac0df810f076e1664101886f10e22b143c2890d0fe209040ea82a8840717ac172829b06ba1ca41f7848f054a11e43c98203115911e614d872918c62bfc5b9823f0c021f6a101c3690b4a1e4c1218a2d1102216c3cc881504061ac435c86690882255438e82e10ba2239c362856e854b134c14d87291156205c09686b1145a1f7415289fa86bb0b942e383ef09a60d721f7c5a5171611e426382410a06075444b8b9911710c960df810f0b8e0a6c2f583ef0bd2191c2ce85990b4a0efc450879710fa216444f88a506d20c9445184a70e52204c32682d913fa1f64334c1ed098e0da42d28a2d04861ac435a8203123a1a6c4aa86cd0882155433085d105ee056428a8b5c8c9b19344fe87d88c9b134c2d28579145a090c35882030c9a08a421e80ab1909129e2698bbb06ba129c4434325898e0da428c89790f061e0438e86db0d1e2a8c192854e8b3b0a6c60383bf1142227c45287f7013e131c62585030fb2091c5cc43ef821e032c2ce83ef0bd2087c27b831d113a228c528889e89df13bc11e464790da001443b463f916222ec3c986e90fc518265ee8ac48beb0efc44f459d877e21b227bc3bf114911e633487fa88db028463b446b820222ca227c47909390fa6058891d0de60fa200ec29b0e51005e00e801705f5109e4aa891d0b4a2e742ff43e997ae29020eec2510c0104b6058891d057e2f6c10641158d3624844aa823311ee148c521410f821e171c14d81dd022a229c053807107ba10c4496411583ba04b41f1829b022a2bac52d411587c6029c2b586af02290e260198b9e825b043c0ee812d0b8e0a6c409826b00e20fa446a85f5043e229445088a30972094c2cc87f71896169444b41dd821e171c3dc87c503ba087c3e085e913fa0edc3e187a70f5a17ac3de885502321eec117838883bb0f6c1e583df0f7a1eec3d98445076e1eb456281dd13290ede0508c06825b043c2e3829b076e109c4538aad07ba04b2213c3b70536171c2f5812c876f043c2e387b90f8a15ec57587b30bd217ac3e18ba10f7a21543e08a510f750e2652887b2867f15ec2ce433787ce13644724333803a006c25041c183da19840c381830d621ad448e85ff071219b433985fd00aa025401e82cd000218220c7c1ed123a1a6c4aa85550cc217440db84e90712149433a874882370014338410f877e001434b88ce8083046c00c4005800a063c1138591021e07041078041011a1dc448681f5054b08fc46b8b24841f09944fe87cc8383043c002818f044e16443b8890d15ae1fac39d8a12821f00140e0810f190201060c782270b221d9c48587710c32034c58c818f044e16443b8890d0daa1d944aa8cb10ece242c30c800b08ba0104345410f8382043c12985b104ba09ac0a589b10f9507060878005031e089c2c8876712161dc430c890d0eca255404886dd16662c6405580ed19620aac37c81d50fd206962c28bb8821f094c002818f044e16443b3890b0eca2554005845d021e03b465881f5011a2dc419980410a11065627b8480821f00140c782270b221d9c48587710c3224343b2895501222ccc58c810f04d632c437c410f800a063c11385910ece242c0488771121a272c14d810f055607540d28c490832291c284410f832a0eac0c78005044e16443b886190dba02ac3b3890b01222c6406b8b33121a2e8c3b686db0cc61d944aa800b08ba253429c825d04de3194073839b101e238440d8519021e153c036833e821f09bc0c782270b221d9c485809116321dc430c8b33121a2e8c331876512aa002c22e894d03b20a7c0874195831e001411385910ee202443b389cb1216243414d8195055607540e081a58b621ffc31f8c46832b063c00282270b221dc430c86dd0156024406b8b33121a2e8c12985b10cc609741378c650472039c0d281d9053e0754083810b0012106421385c500862a5c3118195101e185a0d2c5b104a609740c78005044e16443b886190dba02ac048876d0db61d9c485890d055a091c0d285c50383106454187f8834b16c412982390a7213e454b819511c2251c40d41958382085a002c3bf080a0cdc247831d07560a941df881f00161174135818f044200142cc81ed0b4a28b412186b1123a1a6c4aa8271046a2c242e980eb041e0e22002c18f054a0efc40f826b04421aac15586b112aa231412985b1031e024418e83370b060a941df881f001609ac1108195055602ac359890b034a171420c846b08da00120d2c3bf09f2200c0c782a5077e207c110809104d60aac35a864901ae1acc4e5890b0cf626840ca80ad04a60c741d5800b08ba225443287a3048e069401d803f007a32ac5888b1b0c8e0eb6385861f00550cde15283bf103e232c0c782210a720cdc2cc8af90f0a243446c4337877e002c19b87e5086a096c46585b10b8a200c0ea84f90546231219bc2a5077e0c741d5881f1196225443286ab031e024428c800b08ba09ac1108195055602b435886b312aa242c4bc85d50ab616842d18b1b066e259218ec2a5077e207c005818f044222543d18539116602c418e848f075a1f9421a83b70b3217fc48e86b111b10ede3f2825b0b62) (ReplayFast.packedGroup 6 0x2b94035840b0c2e259c47c870d0dbe13fc229846706e20bd4621425182420494637415d978a2e140ae8666832722040c9420f94261fa20f8c5e51039046e0f4811a83d722140e1cb2313261c620decc670ec1064e42d879912cd047608e8193037a08ea0c9c2510fce05ce2ee87e4803b089c110801d103d04762da811d013e1f9a0aec15d041504762da867d0fcd046640285dd100503be30b86230816195408e8043083e03bc0834005800a010411385910ee2243408c8173041e0a9a0c8c1f1030e19820b9c119000a010411385910ece272c48587710c3224340488ad70dba0a9c1568b3301ae2c6441480ab04ba09bc1368b91034a0e6c4198835105e05cc25d862e82e701ac2dd8c388233001402082270b221dc44868172800b002c0028119048e17bc40041198232002c00285ef106e0904400411b806201fa08cc00b000a04642f787e2823308fc00580f5086a0b2c2d881c318c904562db84ee821f02d43dc810f13921f62087c0b50f72046c0878a010fee228408a81190bde229208cc041098a07545a3858e822b1e5c43e80410446204c30387f7113a2354129882d0b4a28d445182e90322229408c83370eca1dc44368955121a04542e98523042619bc29e4191808212ec4bb411592aa2484291811511ee07c40b341198082088c409889b0c5621b205ac1191402046c05a86d3008106264e880408237099408d89590f71046e132810f0232285400285ef106d0466002846f021f171c14d807100161ee2020c1190082231202fc11900be207c135810f0442065a020c1191006046c0208119021e017c40f822104d6062421888bd032e22cc1e4838d137a07ac20c8247195e1ac4359891d12aa26844e5819311960c1c088810d011a039c1d282bd08e6022c055819109110c1e08c804102360e3402f881f021e08841358431117a065c45983c903d632bc358891d12aa064c46588950f46219401d803d007e0a942ae84d6854b081c104816502c629120c4c11b02320104087805f103e08841358189117a065c45983c9071a26f461d4191841208342ae84950ba1062608d804102320f640c4819103570a943f24191870e10ca0c4c1191006046c02081190bde233c1ec805f103e09ac0878221071a07544db86b10d6e24744aa86db0322232c0e08193075602c415f8189041a14443f281610fae15ac2194193916626f43b14191897206fa0c4c10f0232017c40f81d5136e1acc33d86b112aa24741358221112a2194058891f057e290410685150a3a14640f7865f02d2112c336899d0322008a02fc1190236017c37487e480bf046446281890232200c02f8119117a06ac08d81190b8e0a6c4a98c1504a616642d28193116611145e9841905a70e1c61d41ab8232046c02083c9116611141238539112a21941758953182a094c16985990396074c2d28ac517a61e0c3c081f30832109420e871d070e119c1d38371060e1b8447a8023119611d427f818b0a3e18d202fc1191006046c1238953023222f446785c7063a1aac0fb811b071a0104175825305a6166445981ab0b0e017a18ec1191006046408d8041079222cc355824712a60b4e08c8c1504a60aa43bc859883130464338804102360f64218811903121aac4a9823f04a60aa42cc86b10b4a06ac4aa85d111960cfc28881c102e20d643eb42cb8b62094c2e2411b8232229c005811902350a961238802823301045da8118832f02c40cb41198232254c15283bf0082043c065822f1026227413580b10bd617d40cbc445032d0a965d080410af62bac08780cb045e046414d83bf114617a427b851903ea2284625808108e612e4587420385a60caa0e0c571187504660208bb5023106fe28c854682330efc020810f019608bc11f82eb04a6096c2cc81bf063a227416583df0bd2087c08c41bf821e17ac1298599037e0efc02080cb045e08fc455889f102e1fec48f85e903aa18fa0dfc041021e032c11785eb047e2bf42f483df09ee17d40028253113a0c742cc40df89721ab2020c04112a6037c0df800b114d063e2d280e90892197c5ff4019803202e40c1863b046607c42fe4041837e096c3f2880304a6166460a823f10f2037c45e82a5112a1e8c43285c705362314020831f195e1ac435a86b70d721b3436d871d17f618540e0818f103d07062c3846c831f16944aa85d10ba624740c78555097a148c24d851f02c6080a020c1bf04b61f9440182530b32305411f88a703c6010206fc2a5075606fc2f788cf000a229c4de8431078e30ea020c10f145a1ad432486b312161ac44aa869b037e23142d282a5075621e444a87a310ca229c16280910dba035c1cc80270ac608cc11a80df15c207040c18040863f094c15281bf021e171c14d8221103e064e2c38192863b099430442a5837e231443c810f11660b943d1886501960a9445e83f3001611144538953047e3054129825b0b32200c3f285a5158a0c943c98bd30f0a1e0c467822108322434372871d103e084c15481cd063a232c19f84cf034a05c45a284b0863b111425e82db15560ed428f80af0ac9065e18f8a41032e2f0a152c5ef063a0a942cc81bf119e254c192c1bf04ca21e446284c70f46219411f825b10061f940ea850305520db4359856111f90c760df811b8236229a152c1bf04a617bc467831d12a6229a0dfc3250b8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10120b9c42107d5042603389fd0da605ca083c28f043103365e28b0480d31b4c033c067000a01a452f810680cf019c002806904ba032c08481fb030200745d0822f0432233443d8161019a231a0c0c10702120014034825d0bd23174076883b04be20144108a1314061ad405586490db90426083806700d20014469822706f616443b3890b156620145c48a0a820f01a400280ef93fa1f9a033c0ef000a01a4530800500d2019c2e088b504ba040403480050b5e0974410825f136220ea077c00500d222d412e80ef0cb617a462e81070202108c048800500d2226412e829b186a208412f826704d2063463280e7063d041e002806900ce17044fd87e681df001403488b504ba0424080809100d20014469822711321e9412e882104be099c1348a050b2220ec3b88c650c32198c07380d7020e042c18e806b067a00245058b8901dd0426034800500ce170445a85af04ba04043f388d3044e13e412e882104be164441d87710b721a0411c8a970302305c286880511a207540d0406780d2001445a825d00ce0cdc002806904ba094411f882104be20ec53085af1361019e002825d00d216bc128830708ba08fc2e288b5020201a400288d308320a7411f85af11321e9412e838d1042097c13382690b2220ec3b88c650812186433180e713621f9c21d8091048e042419680d700ce00245c6430794be0c1a128c069000a22d412e8251064a0cde0638a02864b0014128865b00d217a462e85af1132097414d8c351042097c1338269031a319416580e708320dfc3f38091063d09460348251000a0cdc45a43078fce1a4415bc25b0b890946034800511a6089c2d7825d1042097c2c8883b0ee2319412982cb0cc6039c20c810b13621f9a085c0910215083e2f0845880d30014034801d0b020a74113825d043627f451b82530b32046413082630bba07c62c0821b015600142d787e5112a21943d1809102962bc446581f1084611ac2ef88cf041e1c5439087170de61864331890b14f2033c088839d05b6003401d861a841f108c4ab88e308d210f424b85db09ba14ca0f8c5e1117902e60488423147101a605c80690bba07c4128825d041e0dec0d585910ece242c559828d82d61f32128c22d0e79083e2f087dd048e1fea0f8c06902bb08fc4fd40b982ba01a405c87db048e1fe205cc25d020202e206ac379156502e60ae80690172090c12f87ca8173057400280690bc216bc11f81f1017220c43e688290f1e201c5f6809104ce09a42ca85df0ece1dbc3b6883712161c7436d8ae512ae083c06a40b980d200142f0815d03e209442ca87710ece1dbc30c890b0e3a0a3440b87cb01221b744ab8b3715ca02e45b58452851b01a4002825d0bc2057414f81f118ca094411f80e70b5e177c2ca87710c32198c3b3890b0ede1c7414682b70eda1b6c5948b3304ce09a43fd820f0c52054c3528713049202444ab8ae508a50ade2ca876d0db60a7c59487710c322ccc3b7871d0ece272c00285af047e091c3e587dd04ce09a410781530e921f7c2818b430a8d0a36599800506b22cac3f1889104ce09a455980910846255c1be80d70212114c033828c84a3177c12884c50c7909463f18247100107c62ee81aa82bb01a40ae824104be09743fc81010fd1057612e8069047e05742bf886b105d0576034815d105e2fb42ef81f1106d083e1b7897f14ba11a20f8c5990b221d9c4e580050b5e1fac419838b0a062b7c2b9415d84ba01a411f886a81ab0a342294093811a2832034c1f1075601a404980d50b221d9c48585e1073103561bd85df16560c1c3f1409380d2096c12e80930b221dc430c83250d0e0342049c0690bc216443b88767121a242c1b6839b01fe083c1ae83ab0b221d94379893b0eda1b6c3b7871d0ee2186448e876704a2162c1bd800504ce02c40f58a4b14f218a40a982b70e260efc1eb80d101aa2d6c049815d0c3613842738794877f02c4485837b0e02114404983ff02b90e6e2c8876712160eac1ccc9db03aa2b521b6c5df06f60974595881d1566097c3f1883704b621aa19fc0b118dd01a61b685dd0d560ab435a8649067e097403483258b022cea034c25d064a17742f0881f117a097c2cc8c6504a6039c034886b0fc901a604886dd00d20c72192c0b106490db600285df18ba233a1aec1d913b50c1e2c8899b156507c60f885df116217744598c4d13b507c6183825d04be07c41ae825d020214e446d8a1d0fd10d7612e825f02020d662ef881c83e307c419285dd0d560ab435a8649073602ac19fc9fd0dba1f92192c5dd103d07c608081f1103d0a0622b8280860f0c1c076859917d628743f5418d8b3216443b8890d14261faa001c0550cf2102c386860f0c3e035c572832508a60634347800300550cde12e8100864f1774459432588161c3457280d71632114c233868f0c3600341cc855b0abe2a4a18fc31d0cba268432486130d661c5c06b839d14320c9a183c25d060e177c08088b0863b108c085430784ba178400285df103a20dc133826918ba094c63288bb103a233c183809110d61f8a183c5910ede1c743b3890b0ee21864502889110c61e8400280d715ca01ac20586290e1a114c4ab846311e21f8c20c84dd01ee0b2c1838b3c83d707ac44a4307860e164421082c913490c1e0028a050b221dc43b3876f0c32242c4e5871d01ae) (ReplayFast.packedGroup 6 0x1dbc4aa861912161c7406b80d113762b9452384630ea20bcc03680ad001a0cbc16886bf0d7a185c2fd845304f2148202ec8d50f82254c45180cd0032206c446805d027a050c3f088b90122108c3ff85ed119608942c887710ece1dbc30c890b0e3a035c0688773073a11a403680ad059a186c2a681cf0191017646a80cd13f6017402c85f302a903364a988a30566072c064c01910362234430879f0bda178c2f985f11196233445c88c901921f0446088df0b1a1d943b686db12aa047406687e117be20d43ff82730b4a2c2c28185d3088227a2066c4230199047628e8c030ffd03362c6876f0e3a11a4464836506de21843cf88dd0b1a1dbc3b6871d0db62b8c48984628193232400c881b044a16443b287670eda255448589cb0db603241b788c90032206c44688610f3e230446f87ff0a06121c2a585590abe11dc28e80cd1671032646488c111be1ce43ff407f844a164200cc11d04b2254c20587c1023a09640fa85e3119a00644518b710be622bc45c8acf0846011e3098306803304744d78587023a0064219883480332dc404682770816113c2c3811d1536031c517825d05120a2c2078287119a169420b817902ee1ffc46082450662006401bc5f31171006646588cd071603fc451858708ba108c5e9843d00320324550830100fe00dc023834d02220c8c32e8537129a155c53688c8889f047421ac25912a510ce13f8a9a881726b408e43ef81362a0208ec11d109a0fbc00188a3014209dc4658227119a102c3f08c070b2220d4213c771121a2b5a205c84d07de000c37488a287df23341f788b9109a1f04205810e883f000c05a440b87ba2ab21f7c84d04ee232c1f785c708ba01c43e082270016228c050845d0016228c37487e10ffe301c41a840984ca09421f7c8cd023b213408e88a30dd21f842c082771196177c2d587ff119202840fa83870b86237c2b983a3074e29d424087c106460f8416a411d8b022134204823f0bbe232462480030f8209dc46580bd1182086c12e811d055109de1f78277114617b4204c84d00060ffe46a87c084ef0fbc4a9418f84ee063a1f7c58b04b20fae42680410bba23321dfc2470ffd0eb605e814510550e6e1118590873302a405188a300061f021bfc01305a106162be818486fb1324263836d988221421aec033018625ea1acc5a5031632421a4c34905ad02fe1c580bf078103a62d282350cc203a43ad433d81422e7a19dc7fd03761ffa19cc50703520cec2464337874e0d2c16a43258de62554441431f84e6109a18ec5a50e7d0c1e38c894485eb0b0c39487ae85e3020c11d42c38bd6177403842b78b6e15ca156c3831875041e2c08106853b10b443f42818a26113a13ac24705590946020824993a232ba121c581043229cc20341f197e605a20d9c275046606cc2e841ef87620ebc059875c835f173c2ea81af15ed07ae02088030bda1fb20ecc3e317362e7a0e2c5ab056d06ee63a85908357317c425419b93b220ca0c2c5b3179505760a7813f00e1009601282c305f904764e986b48233066c4834109848e2e22077c3551862149a034c1ed04be0a62033c3cb17362f8c3fa8bd0802305c43db4009857a1232002ca13172e1852001c003001200144fe8a608007002411f80050006089c00e80110486166451b8732802300442cc824110e90046147811c8007002400180110e79010e0f682988007000c147816a800701a411680430bc2042403380ef000a1e2c3fd87c90fe61fa421189d1012216440e282ab0eca1dc43b3876f03a21864485871d0dba2e94056800281df075407741098bc201a4021800902121fec3e4810b884602442c887710ece0ce43b74109848e033e2ef87e280d301a407f822d0086019c06780ef93a20aaa067c00900ce07540e881d90f161fbc3f982490fd21a9c354859108161d943b880ad123a186410480d103de2d82034c04300ce0d642c88771121a0aac640800500121784021858b00ce18840f585910ee21d9c3b7890d0c32242c4e5871d01ae034458c8971015a02c42ef8801116222ec0cd81cd05022b94314840b0c2e1c3436f845308c6119c0be88f108320dc426e82cb05ea310c59e40438bba00240d5801182ba002600280cb00220024113801d11a617a411788d110f627f440287e71742075446684c1118e00ae2818ab50cb5002603480050022042445f80cf11a203bc03382a70d721c741eb86b50c921acc48589a10d620014008886711320244211831d0222255c06b8b13038a28c41ce8a4708020024015861b0c3a1894360802300860b4423a84ff030a145c275410988ba0044002865b11a5033e00280110bd2234a00cc3f50d2500462ee8011044e01a2008c1090122019c002838d01961e8c44a886504a207dc2f088bd0846177c46781190d56258415488790d621acc35a86b90d36268448586490e3a042c088839d148e255c23480e7023e100401d8011057a10f41af81bb051e101c2cc803100320eac1f883110dfa0c2200cc01908a60eb406741bb80ce0aa435b80050b5e160407f8c650432176c2cc81610a2207c40c181ba84a302440338005003a207c15386b30d6a1ae44d0890b0c921c742ef88cf0bc222f436e80d712ae108c5d282f1063a048c0888a31073a100422980110759063635989cb1859060615e84b70615042608482270bba)) (q (ReplayFast.packedGroup 6 0x2264407822314ce13ca0c9c1930a7a0d744208537071221f42b28385070e0e9425682028a7b064c1c480a110f90e261ae8841037b0e3420f419386ba21041a98351069e0e2443e80030f6a06f40c983e707aa22041bd86f7084627243ea41bd86ba21041c4887d0006026c3da419391320e2443e81930b5615cc238888911320d7442085370fe606f4253c5df112106f626285690a06192a0c9c35d1082000c3da853706320c5c189805300a201342b8853d037a064c17184a7112222242b4874f129a1d5403a880e8ad313141aa85470fe506f61a98351037914f6111880f08af02f40d2438991320d7442085370aca14f4053838508ae0e24440445785c60e0c22b8568871314dc1ae88410aca029c1a98351069e15bc23387150de60ebc1da837901560e24070456f86ba210429b85650adb10c4497453d91321ed4295835d108214f429b456984060e922b2c3e107b21ed429ec227038514de1ae88410a67225402085318bba22621aec35d08bb17b444a435d8be222441ae85210b1a1dbc22e85178e3a10645a8435d86320c5c189805300a201341ae445d8be2224412c876508ba255427c85170b89117618c83170626014c028804d0eda1b6c5a6835d898a2d2201bcb4d006d079e122835c836716940d9411b80ae046a0aec4d903cd02fe1ea80be80b301640ae43ed88ba0fb21fac45d07e90fc622e83f082af11740ab443b88ba10ea1f9c45d07e5116e22e85f8829f117422d4071829e01c20a0c14100e105460a88070878f0f1c03843d187a201c21e7c3cf00e10f9e1f3807086e70dcc038445588aa01c2297c5e700e105260a4807087bb0f740384431886201c2296c5ef00e114ae2f0807087b70f6c03845238bd601c2290c5f300e10f661ec80708a2f0d4c1aa859f0b56173c44c430187fe0b8c18044f7899627dc5a643e587ca01c2277c6f312420ebc2af84ee83cf079c53444f384d632c2277c35106aa1272275c46908c601bc5ad422984e608a223fc5cd08c5116623f845889c30ffc171859689af02f439944d3873215a224ac55911fd0d36288834c884f0f3452d414d877e125209fc9d5029a04fc2078a5501b90d160dc852686870d141a1831080e301c445e84271092010432d442780e217b445e40bf85c602fa118c3cd00e901c61188849084e235412988310ff622dc269881700e2100c26ac9170ea901c61188427165601c2269c8b7084e23543fd823f0462212405e81a5097601c42c0821b04ba2cac267c1d50c1a1632213c7fb084e22dc262823110921ef4267823110921ef400186e9113d133e53a87dc84cf074413382aa899b0f2422844bd844e02da213c23110921ef4001889f12a6096c3ee825310622cac3de8227117e109c2c8423184b2235458f88b70462140c3fd423184b208c440b87bd044a13142c987671396242c4a9889f135e2d4c0468bfd059a0b243cd885d110a2ba4243855f08ee2b4c482423184b207d43fd88b70102140c0d28a6d11f608c21aec19101d10a0e1ae81f117ed095612a894084770a0c11d44b5952a2622259c57907962f8c3fa895a891f0e0c1ff857281d30914074436387920eea0cac4d906ea2f92012c3630049061624781948017061400541ab891e06aa19dc48f06750046008800a845308a4005412d825a002a258c56d001512be2478652834b0694005414b8296002a10fc21f00150e7e1cf800a895b16b400544a99072002a253c4cd0015125e316800a806b00d400540498092002a24ac94300151206259800a88ff13cc00544799742002a237caf3001511b6295800a88d72fc4005445994c6002a22bc531001511464f0800a82df05bc00542e385c6002a227c52f001505c60b8800a886712a4005440b8afa002a1ffc58300150fae267800a877f135400543998b0a002a1a6c4b500150cc6257800a860f12b400543018962002a179c48f11b90ba624788de85cf14b400542d1891e1202143c47f001509de24782e883e3123c17341af891e16220aac2df0d9205a20a1c4c50a9d04f60538018816b132c2c6404586d21114233403795b606bc2a5401987060f341d1400b806e213413b88cb0016006440d86a10ffe16445c48771119224342ef82a704d62332005c037109a04f400584390169002e09e800b006e213416581430fc20e64022838706950116005825302861f8401b884d073203d40224143806e0efc426413d806e213445180030f821ffc12389c90fc102d61df87e08017002c465803707d5002e01b884d106a002c45c813d1146000c05a85e1119904f601b884d0032206c218825f03da04f405387c102861d9448e8299115e0f1c15641438032206c01b839b109904f601b884d0032206c111825f03da258c457813d0f82290448e86c6827b10c41ee892e801700dc4268019103620d4111825f016e00dc426845d0032206c111813d1146002c2c888cd0ee2243401b884d0032206c41a85df1192100c3ff413d8dd21f8208ec5a512d1045605680d0806f096401b405d97c61fd45ca4037918200dc2f688ca806f1ffc1ff80370032206c112805d04ba2234430879f0be2178c2c888c911ba23343b287670eda140c480891d12aa272c36d84870412081c08e855908ee02b42e9844113d2075c0f840cd822a304a02ec05d118103262118225012216443b287710ece) (ReplayFast.packedGroup 6 0x1c742908b1504ae13143f38091174a108c3a8811515ca22d406b846306be017c171801f077e0c2a079c41703ca03cc11d40b780121f1c0018776814700243e380031042028c3b3877700fe234a051c0090f8e000c48580a30fce02441ce84231301028e00487c70006095c4294009918e02dc454800911a6028c1c8887a82470b6c23982c50eca1d9c3b786f31242272c368848b14f223dc24e8a2b0cfe0bdc09181b712d614ec07740a38146159c2b5800911a6231c05b88a900660dcc1f383d5116a0dec1e984bb04ee06bc4e4858d0fce1d9c3b784231216272c38e839508d20af41af830b09b228a42b743d393921f9c04d80a30732178441043738066028c46a823f0012234c05b8373077e0e644e38821086605fc0f981cb0256105c502885286e700240a88033014625240d7430986be14ec38d4151813616e2051c5b510f600cc00488d3118e028c48587670b1a29b42c884bb11a212a44108223135a214a051c5b510f600cc2f38309014605443f340a3814616ca0a8c09b0012234c2da887b0bce173c2c68771121a00cc2db82bd06120dcc46880e500b205444298c0710761cec4028403099e208412e83d286e713641b98310861302dc45485b510f6179c2e789c90fce108c2db82bd0066002446988c7135a23544298253100a20ec2c687650ee21dbc490890d0e3a11a41af8311061213641df82d90dfa234423984a1080605844f788208bcf16d443d8033016e22a41f383d5116a27243f38423150602342f08821017a037402c83c48bc3002446989ad180e214c41d873b0bb3088c12f86d28b6f16d443d80b7115216dc2e783e707aa22d41bd89c90c060e522e7c033096e231c00488d309761314468816f013604ac2ddc0e500b2018a0b7c16f13e112a60b88735095116de2da887b0b6e231c2468009130e234a2dcc0330b7116de01980b7115227243f385b7072a0e741bd808d116a16e61ea88568b6f02dc45488c70846289c50545b58012234c05b88a9118e0e4616284c907221d9c4e588d504b620143f3842f0a0623440ec84230a5910be264842e87230024469889b118d08c61f5817108d5076648589cb072a0e441ce41459216272c5bd400991aa002412c88528013201405b89ed001102de0538387016e234c0fd81d8816f201405388c710ce02dc0788aad046202f442983dd07c222d40d2887b097611cc16d889b0eca1d9c3b686f31242272c36d8a6f11ee12744838615036e141c26f813f804617da05bc8d5104226b4429825304b620ec3f3825f044602da078c09b017a04fa04cc0bd013205140788062818b0a2406282168b67052407245ad84ba12f22cec8450b2f26b43dc458987fa24d455745858c2a2e5c1544583951a15f62818c8a8aeb03ac27b443b865210ea173c44f05ce0a522b7c487120e11c40f34569953216522b2c2270da514f638c84608a6f0e642a945338bb2155a25ac4b512f10f8e0208227021d00ae208814e801317a4463887b11a2131c281865b0c2a27f43a687e7139600ac45488d5014e0f8c2e18009075100ae2f488d103aa131c01541e7873215ca066c5b104b20332028c3ff07060142026c04d03cd032602680c88a63013434640e9809a03a228bc04d159113de0268904854b013415244f3809a2bd2277c04d0c85138e02688f8894f013457b42bb809a0aea13ec04d04f91296026857488bb01343274453809a2ce220ac04d17b1104e02684e2871301344f44363809a2b2a1aec04d12cd0d56026870e86a701345814351809a17ea1a7c04d0c09008e026802282a701340a94319809a18a202ac04d00a90c5e02686168627013436b4281809a183a101c04d0c35078e12e85088387104c20a857283271ea400187ec80bf114c026870b0e121b1401182dd0501014e1e5821e80a30b8c1b1404d86ba2104299805f162e064c1ae884106320c5c189805300a201341aa8351069e12fc3f981d504061cb202fc05f1082117402f884104b20c6418b831300a60144026834f12a627ec43e8abf0ea218e427b405f8a66017c0c98319062e0c4c0298051009a0d4c1aa83510386088c113880f0f6a161c14189c90cae21f455f816103c6255c1c585af0e2a15cc49084710949017e44084ef094e22542ee889900be0e22253c881032613cc253876509ef1634279c19306320c5c189805300a2013427944ef910213bc290884089e712ec5a444ef89de064c1a9835109e621f41bd83af0de61d945468b1689e7064c58b84bf09e60f7427b82270f6913ce0c984f309ef129c30844f38446089c27944ef8a462252253c35306a213ba101c4731691064e1018899094e14c43da819310d213dc129882904b221043f9823f0406226428b81d509962ca43a587570de62434010880f06a60d440b881a50cae02ac1da88808a63064c43484f704b221043f9823f0a6214dc44884cb143914de10185df113114c610188990a2f177444a44f78a2e13dc44a4517840614c227bc203113216ac0c988690bbe14ac44884cb09ee163427c876f0a2e1712279c80f155a1ed2101c203112a01041c4c5ed1081080e0c9886904060e24448889b0eca2554658825d0296203c13585f110810e26264835306aa0d3c3f98503170230642a4420386320c5c189805300a201345a4419384060efc0c9420386ba210429b840b0732))) (q (q (ReplayFast.packedGroup 6 0xf720efc40f0516084410a8a7311a6134446741a385b629e4611833481d30644074415f80660f9c07141478b1a2a54558414180e20504031410585b21c92012c007004a14843e74025820a1e9c05882250b221d9448e876f0da21dc448686f30f121f44003826b07d20afc10688e905b2126c0db844d089604b429684b70fc61b5418c8adb0eba009437d4105800e032c4d687cf021e03961ee856c81670f9c5474045844a0cfa01cc7b90f5a07743d3400780be09ac1398045007202cc641805f04ba09ac1398045000e16343b7871d007202cc0fc844508c617c412785b101ca1f8c21180f392a62292072c14701e60aca059c7af011317c43e14039800e16343b686db0ede1c74044805f04f209ec13984450b8e162c29c81ef033a118c1b784190aa2116c27c80390b62093c2e240398fd6140c4194007808a017c139826b04ba111400381fd01661c5401c819b04c502ce22286f30dd600e60b580b2800f022402f827904f611141d585910eca1dbc37989550e3a0ae453e800716fa156c2d185a1075e00e463882df0d8605f4011403982fa129a003c5910ede1c74222805f04f609e40448007007214fc2334039888a1d943798a7d07560ae4292803917aa1dba01cc74902a61d0c362870706d62452003c4450b221dbc38e846300be09ac13d82790b221dbc38e84450eca1bcc53e851503be172c072876709ca199c1bd84e9011212dc28882010ee2057c26f831507560ae434082050342068c082870502a600e400341df833a0c5c34281de840b20042f887ec840305841028bbd066107be22287650de629f41d582b90ede1c744aa82010eba07bc5378baf02fa2b6a100c4450ede1c743474045888a02c403f87650de60ed416c891d044a017c072820b02c202244aa83b10ab62df4288833104f209ec53e876f0e3a1dc430c84db00aa1d1c3ae855f0ece272c02284b70a4a137c24383eb118503962b18201076102262e3858b03ee0eac0d7805f04e609ac12e80e50eca02242c640e581ca0dec2e3858b03ee0eac0d7805f04e609ac12e84450de624844aa86eb137207f410082050b221d9c1268ba7011312ec0448832849b156424c8b7c83f32fbc41140e580be09ac13985c70b1607dc1d581af04ba02cc044c5b10336319411c8185011215ca059c1e51059017e07280b3044a088c02f85a50b3a07964a9819b84a60964411415d8be2212a02fc0e500be02cc112822312fa1e143be877f13ea1a544e5894d0b1a12ec3df84bb10e612ec01982e91142212c0ae80a707c225ec0b08387074a02ac4a982bd184209340cd40e58166088c11280e504b20dec02f844503ca1c543b2858d06e61df43c186e50dd626e40fc84910cce1694131437384b21114524826392ae08ea0f2c0b304460894072825900be11143798955137229242ea823b0926326a02fc2630b4a079402f837b0166088c11280e504b208ec21185f10eb216343b3890b072e32045d4426383ca017c0598223044a30a43b2858d01ca17c43ac41e58166088c112805f01ca0bac1c6844507560efc0f286f312aa30a415c89b9149217542d185a105b20b7c28882590d860cc411d802308460cb40fa808d02ee2a0c16b830b0c260d7c29e41e58dce02cc111822500be03941bd825903ca169411d84230d0e0e5a11dc8d50f4e1bfc3d641e58166088c112805f01ca09643b2858d0e2a1b9c175837b088a0eac4be877d0f061b9415c86eb137207e416f86670d861b040f2841b0842008c23a88d50f7d07961cb839508c2120c197837e81cb11143d788d51662094c2118c27104502ee01983e101c9017e0598225044616744a9805f04b21eba02fc0b30142254c11f83870446171c21a884b04a6208c2d281ed14921e143bf86a3129a08d42c68a6d1136039c25b884f107e022c01983e10176017a059c0b30d8d06ee0c5818306b902ce222895512fa16443b7871d0b46247462c83ab0de60ae42ea85a111d202cc32f8207036e156c1d7849b0e0e119a0cec445027505be2d2858d0eca25544be87db0ba611042e8851116161dbc36887890fa214240b88b090a2a24443a98707090223cc3e9410d8bc61f9c290858d0eca248437985f10fc602dc2c383990fb6257422281610ef61baa05bc0a312ba058410c40a382e20862033c17109a5017e0b785ba80130024463401f814230ec1d383d905a9002603380090f8e000c45489fd0fce0edc41d880512a608fc02f80a3070e007c46982270976164c35d8903037612f43b881cd03a613fc283819d057a098c3318b2d074e03ac20c810c803f00243e38067000622a400f838700be20144a9823f03f617a457588d110f60cf426381d50a060f2c1ed8a77173222d43a5825d05b6248461f8218814700243e380670006028a02fc01f08f2052c469825d00121f1c033800311520edc41d89fd00bd019e42982570fce214c00f80090f8e10d412c88a903ea16bc0428081034a260403388b50b0e15cc25782d10b8a0c8c21d406786f62acc48587670eee2c5454688d2803f00243e3801f115210d461a88531042254c1db825b10761f9c12f81ed145a1ac448e8a41116a019c25e88d280cf07ec03340a3814222a202fc4bd0fcd007e46380a3058a21ec16482bd00121f1c00188531042219c05b88d3044a01fc3b287710ece1dbc49086191216) (ReplayFast.packedGroup 6 0x272c38e89d9120e0af41d283a707b2106451686bb16d211a4130806f0a8a138a094c0e10b5a052a017c7ed01c20e340c98129083e201406081570522101c017815f0422026c4a480dd07aa1ff403d817102f209dc25d830b0b1a0af463a415f8fda0e3420f88050b02154c0c941578fda064c1c6841f100a160409cc0bd043504a60c9838d0fda03842c5802b075606f44028af1105600b446a81f3129202f41f6814101b9046e44d87fc820f30ec21b842d144a0a1c0f340f9850e0ada074c137029d038e5ab8b7881c3200c2ee81eb100901f607887a880e700f401d81ed01d101c628f818b0cca1a8c330401180e6148403e8073002201c407082771166058412c88c502ee05e44a981f5114e0fc404689c706ee21e2070c0e111a601f40b080730022038c2cc85a5080a096446289530202229c12e842311a62f4c21e8aa105b217c446784b90945038e039827f020103862f1807281b3103c1588375023503161e083bd081a053a03ec07300fa10d4453407d80e62d04469807d0ace095c3f2825903ea0204041821713c609742cc85a50a422b04612407d80e628bc45988c50022086410e80ab034621e40ef852080e701f403988510082234c03887c50006229c4a981f3145e0e1c5cf80c387e614aa03ec8510082234c4e080710f8a214400188a712a60104469801103e601de1c386e90b0216ac603857305a20ca427880fd136a0844063820f0bb501ce03887c510a201044698af10006229c4a9858100e6004439a8063006205fc0f983870b5615cc16883230b860c12039c01100e21f140e5807310f2030c42880410006234c453858102ea254c1218af10e6a086411f88cf00c60974401807700fa231428184b902f628bc13b81ff061501ce03980c3882e05d4062407390a20104469858102ea1cd403981e9119d01ce0e588510082234c03887c50006229c4a988030b02086412e8011098208fc46285030185004603887c502e20e64008807310a2010400188d3114e06940a589530e6a041c12e823f01c2072c40188c50a06038c06c887881c70efc0f98087095a0d5c17f8a5306610386428804111a6052c203817101c221e41df8a7081c31f144288003114e254c11f814b04ba010446986ab1006231428180d9898e030e5cc852a80e702940398878814b0e640b883bf04320276144840f082e29c2039c8c5086a01c43e288a70022200c0b8807301221012039c7750e561bbc50b8a2f116500464678171034a020451789af10a20104469801104860b92038c071119e01cc0b883eb018501ce03888cf00e621e426c80c302da029401583ab04ee03c4428804111a61604060809d03d2018c1ba8195017a3154299821a80e701c403980a500560eac46282eb013a229c1f682f8813b03c4428804111a603042c0809d0dd20e1c05e89830b5603f42b9832905a101ce0788851008201ca061c0f110a201044698929105501c605280f110a2166402088d30b0200ac415802d017a154c10d817104ba231405e88430fca010446985810aa60584401824103aa1e8c43285030972026c06e807105521ac435986b9124211ec33d89cb0e3a307c0d4833911c6144c01e84f6814b03c4428804109ae234a007c41d001e118a045c223047e094c12d807501161aec2628b890ff9022e129823f0446075462387eb098a249203ac2230fc6029441b405985b209dc53c83991725015e02c81568057015c061858700ea0f5401581f102e20872015c057011628bc0b6809b005501d602b80e100ea03644a440e18116015c06180e3006600b432b816d02e2038403140998116015c2c380c307a2195c0b6817101320f14031815f01c304e40f88a90813300b403880e2811724c402b407985b21bd2015c07507a2030c1c5809901162a84098841100561ccc07e405781c216042a9807901c220ac01680f906820d1c0328581017a086c0b8827702c21fe445680f1108e05e40ba853300ae288445888b3097207542818129151903e616a8bf905ad01e603c817901f104a6175847310b61e643b287670ede1db449089cb0e3a1b6c60f84a1090a1544289851b05ba0c2419786c30d960f841f3802302a6227420d8b2e81f303842c0855280f301e402bc0f901c20c9c070882b00ae22b43fc8129116207a42c5802d0b0202f426b89490136086c1d680dd00e201ec1f68533130612bc0e180fc825300b443780f1108e044c03883ee82272a343b4861481f30384073c58101f101e6070882b01ce22c445680e10b0201e407cc1710aa501e6032803305d6216c3cc827708e612e4526830d061622cc1f083e706be01e4546889d02c21d943b3876f1242272c38e849f0942146c16e86c30d960d4c0a9844308cd039e070882b0486065413b817081c303c442388b50082032c08788ad014e1bc4556823f07c221bc3fc80bd1306132450a81a501ce163441787650ee21d9c2d282650d3624344e582370552066448340db81e220fc48480cb01c200b4415887b021e0a0c556886f01b60f742c680f90eca223c41340e181e220fc48480cb01c2043c43d882b10da02f42c581f11292026c06e83ad0b1a01c43e9876f07da108c38e875f154103864848873017a03c404e898301ba038409483dd0b1a1d9c4e589530226055c02c89d909ae0af44e280fc83df0f845564147828e)) (q (ReplayFast.packedGroup 6 0x1fb42f888010bc620143f7878b083221d4082c4c5044a16443b7871d0ece242c3b886190eca2554048875111ce2fec08a8a47020a0dbc27d8b06823707b413985a5161209c411a8233063a0474557840109d21c1c23441058b26040e3b3890b139628ec55940e381c21fc45d684c9134d031e00585210fd902ee00587ed04b20a5a056c00b135a1fb2049c2251385015600584350fd9007e1c183c70745002e005829b0326015450a87ea801700bc3f480e10fee002c400852d0bbe201400387f90706007c05383cd00320e941c28437144a2e7c15e802f0fd20384111833b08d9007e3fb800b100214b402a87eb005e1fa42ef880504d607743e480e104461e2c3d485910eca1dc43b7891d12aa243430c871d055606b400784e305560a9c4b8806f0206035a007c0ad0e5e1124093400b8fee002c37487c8801701543f587f70016170427c802f0fd203843fe87550ece272c3b2891d098a16c446a87a9001e121c01787e901c211c42b084730532123c3fc400f805e1fa407082230ffa1d543b8890d04ce14e43fb800b003e143c19685bf012613e43b686db0ede1c743b389cb0cc61864262878b04d609a4402852b12fe0c640a986250d821d240098b65018e2d2c2a5829f001d004e1678013001a035a00fc00b01c214e402a87eb0536162c27683230b7e170454b8387129e175c22d801e801700bc3f480e10ffa1d543b7871d0ee224343b28921098a14e402a87eb0b62088c14d858b0fde1e2c12a87c9059610642168431086e116c5128267138613743f880bb055611a447384630a8613ac21e87f9070615fc1e4800b020a24ca05dc0550fd61e2c3f7802f0fd2038411187fd0eaa1dc42d882550f920b2c2168437144a1374486843104ce162c29c829b08b61064129876f0e3a097411c84f508d2239c231836f16b610f41e187f880ab038401787e900aa1ad44a6839a80d3029c05d4055805e1fa4070822312461f2407180e1005e1fa411180550f5216443b2811b123a01a43fc411b815210e44d583830fe20e9c63c809280ab10e41c6805481c7038401787e90446248c3e4829b0fee27240c940d98b2607643b3405580aa1fc41f087f7015210e449640c5823a1554013831c813b19bc1404093813a038401787e900aa1ea411287fd15121dc43f582530b621714486876509920bac2c580c50ff202c406c88050bbe14ac28783f3068e024c1d440d9805e1fa43d480b112aa1bcc48e80e1044a1fbc3c580070a4214b43f688010a1e09ac36a832d11d20afc106844b089a06dc48840c5813a1fac12985b10b8a0bac1c180a1066d027601787e901c201543d482250ffa2a243b786d10ece272c3b28955123a0bac3f7878b04e201a43fc8383013a20142aa831d023a0c7c1e38027057a02841d34027836e13241ad836105fa0bdc013849b0ea50276070802f0fd2178c3f6825f097a1f2405481c50bbe222a034c02f0fd2038411280b100d217fc045880480ab1ff4062880500aa022e2f187ec80ab027402a802f0fd2038414d808a80ab031440285ab01c2027440084cb027a1fe4065802f0fd21fbc3c585c50a56178c27c889b06d21fb43b287670ede1db4111891d0de6272c36886db11d625fc53b854903a20a0418c80550c3e1d1c05380c7057a0b1c1d38b8500520de44f5852909ce1c42063c48516ca11cc29440c581c20bac09e87f9005e1fa4003807c813b04f43fc80e1005e1fa429680070bbe201203ec3dd14b500c62a581570a9100be0bd802f0062201403c8a08806301f405580310fe205dc08d8765018e1bcc53f407d805e01f42e3803102ee0e34070858b04360874144809d0ff203c40b883f503e2031204ec0e100621fc434c817080fb00c43f880e10732161c34c87f8806300bc03e817700621fe41bd817b005e027450488050a82038a04ec02f00f302044d74031820200bc145880504fe1fac2d280e1081e09740bb838d013a142440083750ffa05d406c803109b229cc239858d06920c2c0b08078813b0274017417b8a4200ba0bbc7f7086a00ba08dc11b01c105d604e84bb0ff902760b883bf0139055e037845c828f058433b8170825311cc28c89b3090a0bb42a44107893a12840db816681870af4060c387074d00be09487f1005e1fdc3f680e1018216ac2d888050ffa1fac264826512a62c9425e87a9155a051c01540c1805e1fdc1c387ed005e1fdc09487f101c2030440280c30732161c26187f9020e1ea411385950eca25540ab83b70fd5041e08380e081871fb401787f70252030440287f101c2030c3d484570056041e34c80e4818700bc3fb85730fda04a406088050fe2030c05080e10fda089c09487f1098616543b8890d005e1fdc257810708721f2456b8c070fd5041e07082270b8a0b2c0ba8b2481870384113857308e2041c050839f0ffa0e9c2648176818303842c5817b0182041c22b80c2818316040bf87a9014e030403b855282ff03840bd858b019614ac1f9833c82f71fc40bd80a1138201dc517417b8b0215cc23880e1020e02841e6839f0ffa1ea41d384c9044e05de54482bd112504a63f6802f0fee07bc094417595ae1faa0b6c43107b20b4a0afc5d10baa156458e415795f22b142968800825303843d4822712a608fc1298b250fd602841c387fd0252038425d878b0b261dc43b3876f121a) (ReplayFast.packedGroup 6 0x11cc071849d05da119c08f80e9062618dc04b84ab120d038e264858d018a073406882c1056a1dbc38e87671396044c07182ed08ce1124074813e81c7044c264858d0ece034415a82c1018a07343b8890d0072038465782270446272c3b289550de61a6c07480230e82149c0c78c53021e1bb401583b70f59038606281cd0072091c264858d0ee2243406882c1056a1dbc38e876713961d94490811308e60a8407080ef139a049423382ed093a241c27f80230e820d12070c4c90b1a1dbc38e8765124211cc06b80e101c503be23984c90b1a1d94490833301a20ad406281cd03a60b043b389cb018f03a41ae40c58072091c264858d0ee2243406884730eca2484199876f0e3a044c15480cd018a24f447b849f05da0bbc07084670c4e04942e680fa818b1324239858d0eca248401c82470ee2243415480cd140a034416082b506661dbc38e876713961a04089890709fe0314011866d0e82031c0ac819f00760d742798125068a119c071c2ed093900e6264858d0ee2243406882c501c600e40e684730eca248406680ef055500e606882c1058a0ad423984c90b1a1d94490876f0e3a1d9c4e58039093a0bb423480d708561c0c074834e81af035c23440f588822f1a01cc0d101c60b1401c80ef01a213242c6876713961dc4486811301c20aac08c82a681df088c1138c6300561ee437487a681c313242c6876f0e3a038418d84730eca248419980f50cde041407785cd0b9609ac231846707f20bb4318893d02b6041a082c4c90b1a1dbc38e8765124211cc221810508c6119c1fd83f905da18c40ad893c81eb1d0c1b1852681c331cc1b580d787ee119a01cc113099216343b380d1056a0b0407182c508e61d9449083330ede1c744e58771121a03841208119007203d4011834f0e821c0c29382ab0856035a082c12504d2119c176810681f7054c0f04039844600e2070c1130992163406882b505820b14239876512420ccc3b7871d0ee2243407080f589fe132451e4039844e00e463140e180460d3c07087410e06074c293842b18220d72071c4c90b1a1d9c4e581130eca1bcc4aa876f0e3a11cc49080d1056a0b1416082db093a29bc47b81b701c603a627f890681c7008c1a787410e06149c215847f18a50386011834f0e821c0c293842b0552035e63984f281a311cc26489e4807300ac01c40cd837215da063c1b502cd031620e84c90b1a1dbc38e8c7308e61d9449087671396044c2348463018a0ad424440c58a0e13fc23984c9180a02ee2398333127a12740db89130a4e03bc3a08443004502b61e3831e8033212c2de85c30016066c05080190a0613141c383a7057a022e487858c80df15bc4e5876714d901561c3856e8033213c58a852d0032202402a84c9097620fc1cc838714b212a202ac0191012169402a80c1057a06ac244839908e2252a02ac9cb0ece01544238a57107e01b61be858c80ab272c3b3872312aa25f42c6825d0976052a00cc83d0f22001c4238a570706006441f83a70f5e0df42c682bd044a1d943b887670ede24744aa800f13961b44062404b83ae25d2018c7c7000e1eea017c51905ba1b2c362802f07fa152c037836502a609ec20a402f89fa141455d8bc706250046374825710890036008881e8017031c3fe80bb01ea01543fb804b0f92002c02a87f7015a1ea404880c701c61ff2005c00d0ff2002c3f6802f0fd2038406380070199003601883cf07920f543fb87a9001a1ff4025c0e1005e1fa403f876f0e3a1d9c4e5800b0fda178c40285f11002012c07f824b0d521fbc262813307ae2ba41a7400d805e1fa4070803107aa1ea411283c90fee0f3c17587ef0f92108c048808b100a01fc3b287710ece1dbc48e800f0c32242c38e80d101ae2acc4dd846308d202ac00683790ac610f40368049040609e4152408b8016022a018c00b0fda00c4066c5e3100900c600587ed006217c4400403181c2012c11f802f0fd2033401887eb022a00c43f585a5024e038401787e907fe16443b2891d045217fc2b881048063171c063804b047e00c417183ff071603ec22880e9077500c601787e901c212fc0188611097e046a018c0e1018e0eac175800b005e1fa43f7878b04f609e43fe84bf0a32163c3b2876d1242255436d80311365049e07080c707560bac005802f0fd21fbc3c584b7077e1ff428c847301ea163c3b2876d1242255436d88ed023626cc13d803185ba00c436284fb0a0214c455d85a315dd046e4aa891d0a3212d42ae812f04121dac2ea4115809608fc070802f0fd209cc2d280cd09690416055845081eb012c11f802f0fd20384066c225052d012e07080550fee002c3f6802f0fd21fbc3c580bb044a031c2f185f10b22201440087650ee21d9c3b7876d123a255430c89cb0e3a1b6c3fe84c5019a108420d80f50096003c56d803708be1522007c27b001d012e1b7804b08cd03d602a80bb018e1fdc06684230836108408a802f0fd2038411285910eca1a6c48e800b0fda178c40282590fde13e42e282cb0b3e1fac0f68273082617fa025c36f0096106c2108be907fa152406b85cd072613ba066c1150ffa01543fb802f0fd2038405d8225018e16443b7871d0eca255434d891d00161fb42f888010bc620143f7878b020a046c3e487eb059603d406641158ffa01543fb802f0fd2038405d80c70016)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc3f181270f86089c00580770812234203bc0a10b0203d446780f30fc6270425e825d029601dc10c412781ea233c55683e110ee002c05e80390349048607a88cf1186213c07987e301ca22940018423083e1f0c468807511aa20742c0802b10560eac01681f30e8a02f42a98877034a03740bc827705d211cc08ac07b130e324c24440e581ca2294427841f1415039607287c31416213c07987e301ea233c113883704ca28b435a894d01ea164446740f393921f0c12b884f0006096c07940f58bda213c2c5804118b9038e4d687c281c31cc44ae40bf87fe02fa066c02b101102262208c9480d716845ac402f82a61b8a008c7bf014617c42f185ed0f861f1c3e2802f002101964a78185047900c62b38126805f0bac26281190f0e04543d780310a3211cc01781f700ca161c3dd8a6d088a04bc3b2876f0eda24844aa83250e3a1b6c0af812101c6033413e4031822a1ebc2e3811900d61eac01883ff024e02243d6824f01830e3c60382870106304a035c39900c900be26281190f56001c14d87870f622a34014c4730a321d943b6892112aa1b6c4d988ed01ea0b7401786cb0d8a1a2429885490a960dbc0ed401182321ecc05a876d0db600440708aa280231ecc08c87ab016a1db436d876f0e3a1b441b484c5000e0a6c3d8806b005211045fa84610f4e106c008402986d200a42e6846680d704643d580b50eda1b6c3b7871d0da21d944aa8369098a001c3d88117018200a42e48466805315242a785310d8a187c17082f705f60b1c035802881831eac08c80b50eca255408b876d0db61dbc3688369098a001c3d885d30ba2112428e813b05ee0bf4170875301822fa209dc2c5086a1ee2044c00b01461eac08c87870f6210d43dc808904e6140c262813b0b1a0b2448741278be21f0c3df800b01461eac2d887ad0b561f1c1398465065a04643c387b10276049c3e2413b8a0613142c687650eda255436d8b091616045c48881d7071104ce48e89550aaa17440b0834c824f17742f687c7023704543d740a380ca1f1405185dd0f8d028e03287c5022a17b43d7406582321e1c3d8811b0f5e04943dc81330f86025c3d6813b0d3e16343b2876712aa272c09387c716122c2c3df80a304ba103c08b806506a60c6209dc11b0f5e04ec2f187c6827704cc3e18119151a1d944aa811b0f5e025c3d6812f155e1eec12e8a9a8267046c2f887ae825f12fc22285a51021049e08d85e30f5d049608d84350f5d048e0ea84c50d75046e08a87c70b56046c3d68253180e0a3c178411b822a1f1c091811b04ba002c12087bf098a133a091c5df0f85046e54d814b022a1f1c2ef87c3097e086c10c85ab151a1d9437989210236176c28881470f7d046e3dd80ab087a04dc375808100ee1ee208cc52b0a421f1c08d87ae822b046408d85c704b61e9c08a87be823f142c286832a82371efc08d852d0f85046e0058503008213142c687671396043c218848d01870284061411992a6043a08ac7c70082043c14d811504461eac12981190b1a12dc25d84c509920e640b8814b0f861ecc235873505ce028414e8331070e0bfa08cc041022a094c3d682650b4a002c11187ab047e043c3c387b10eca1dc43b78955121a1c7455885d30ba20aa410987bb0362072c0ea87c3023217042c383830a22170c2ab85bd06be15cc23484251226147c0e08171034a0ee4198411989b20fac01c87b2822b010411f85910ee22434153826504a61eb2089c3d9086231ea086c55103621522083c0030f7d04162c5857903f6010442340fb832e09e413d80b1088a14645258325126e191438a877f1642136c2538b7c81df239c1ae40e985861eba071c36f0276050a057c1ed04e6198201bc0af006d009e01385ed0fc90386281800a81af11cc16282c90949009e3ef80270bc61f9a063c225018d009e0138520815b0e0c05640c59396287a013c0c50f96009c063c9ad0f4d009e01287db04e616940f687d10f12089403f84b50eca1dc43b3876f123a255400789cb0da2081c08e831d02c2144428a84810fa6009c16282c705820e02062c4c505362cc42f1852112a61f9c3ec810d098a0974207806502dd030636285308133178c004409784fe05aa00fc89b0ece272c4ec82bd003e226c3b289210992025c04c8039014210c406040bb8afa226a04cc039013214ac4544099807218cc328409788e61d944908333071a107c091401f899210a401c84c905d616343b8861901321aec48d81d5012e007c29688b0803f075401c82eb03e2007c2bf845501ae0f1c499401f83aa0314004825d00720bac132865103e20f1c0b588070b0e10c44ad801f011a2b9a04bc1f1012e02ec06380e100fa2272070c3d10afe115449980d78a5e2292063c0c506ce2082062c26b001102ee3d587c304d614bc3e340998446089c05d8097812e02643dc83c70f7502ee3d58815084e204a04bc0990f721eec1c1833c804713fc283802280731324089858d0eca1d9c3b7892113961c7406882b5058200e406281cd03a6025c07080c70636035c17680ba818f11cc2648333018d038623984c90b1a1d94490833305820ad43b7871d0ece272c231841d018d025e01c84c90b1a1dbc38e8097083a2cba04bc4c90b1a1dc4486803901c232bc11380c5048e034416382c1058a0ad43b7871d0ece272c33187651242) (ReplayFast.packedGroup 6 0x53a02dc0751662212c02d80fb107e057c1f2821e82bf03a4048805b08461ddc023846f108d03ee07d80e880eb016c0fa807502b702040d24075909607d4074801d1012023404f852300b603a462089a9084620fc237877700ea211a07dcc411352266202dc77701f615ec4cc805b18822ed434140fb93323104074805b107a1e44404801d01f60416423810512a1016e3bb883f18821464005884b0a06016c1b4899882b30b6417188ef108d03fe18184ee81fb03fc07e401384b6004a04fc09f002503de07b801282af171c22d41538b8e0a520a7c5c7029d05262e385348013176c0044147852200220a1c293001104fe147800882771774004413388160022097c57f001104b62c08008825716ac004403f848a00fa039c24500e501c62d3807080b30eac02c412793b60102079c42301e5033e2d380ce804300840fd412589fa0d6208ac597022d007600e81148243107c076411781da211208ac8090e52089442841138a5a017a088c511153a0022087c52b001103ce0488110813b02740b440ed81da03cc30588a681e703cc02f80ed020f177c00440f381e603e64fe801281e7002c0ea88a1098a091c07c80f3147e1ee207cc00b048e2284111812281e7002c45084c5102603b40048581048e133c12e813881db03cc41686ff0026002c07683e304a103b607980ed105903ce0798241001503ce02082650aca043a044c41b011103c6112807f025a1d92073c0bf1165037622781c7066100be0178370819f13fc63e403f8352068401f81ba815315ac2b885a50265010e1398042812f061c0c584f6810b212c20f88a081070b1416482cd06a901a623a84ff090d0186054801280af184c4a6839503021632013c5ed058500960a480128043162c020883f14a20412009c0250fb2004c14d8b3112a5004e3e787df01061f9c00580f10fca009c009802109761db436d81bf0a5a1f8a009c0f10fca009c3b389cb0fbe008423984bb090e1f3c02b87a701e21f9400587df004200e43e98061004e1d9c4e587710c320094283806900262762034c7df001613fc28387cf01061f9c013876512aa1f4435f83510b46110408b8afb04ba0a3202bc7df004203c43f287cf0016009401c87d30fb2020c05383e100d200cc0958056810703c43f287df004211cc25d80270ece272c243800b0fbe140c0674061804a1f6407887e5044e088c3d381ef0f95009e07887e50fbe313c010c0250fb2254c12987cf004a1f6401087e307d61f3401387cb0732052c0b881a5046212a409a82e700c20c1c19881c107723032033c3830999009e01287d912a608fc07885d90fc900863ef80270f9e03c43f280250fb2254c11f8b2504a6140c0ea87cd00421f2c1cc814b02e2097403386b5190e14dc0924067834a04d41cc80250fb21f3c07887e50e4e253402a85910b56089c14a8125039212c2010c4d50041009e07889a30fc9009604b80250f96009c04180670f9d020e0138003142a1e9a012c027045a041c01380970f9e093c2d880f10fca301c178808501060a1460987e701f200941ff87da818f169c388402781ba1f3c06387cd01ba009c3e740dd81e21f941c6841f0fce025c2ef87e300061e9c3e680e70f960e6c3b8890d0225025e04b87cf01ba1cf404b87cf000608b407940f5887e2cd206ec115012e1f3c06e800304be03d208ac0970f9e03c43f280dd04461b4a089c4030015041e00180f281eb1f34079c2530475037604b87cf071a107c3f380dd0f96025c3e780030f4e2bc44158141005a0fba06ec7cb012e1f3c00187a7071a107c3f3858101e21f94015800b075620ac13b802d0fbe12ec2398039013602f42a987d301ba05e408a4097812e031e2f887e2812f025c01387cc812f1f7c2f187e701e21f9425d85210b1a0a6c3e88789012e1f2c06380070db200a2078c5ed0f9e162c02085dd0fcd038e29c8c410bca162c0208008808f011c54140d79012204c00187aa80cb019445040a5859a035a03ac94516fe2e92032c1071095017e071805f00ca01d44278067103a093c2d880f5119e301c0528007010602144588c1307fe12b2071c0750a42213a03ac0e300ea1f0a072c43107460d2c089406580ca1f0c071ca1500bd029605288d080ef091c005406580be16c407a8075109e025c127881d00ee229460380a50106021403281af0756048429040a58bc6213a03bc075086a213a03ac05f00060edc452405f80ea10d4078807700ea017c2f188d080ef029441b405f80ee20dc13980f5119e017c2d288a501e61f8c21180e303da01d443187a1135a1f0c048807f01922f4c3b2876708821a6c4aa890b015e06cc18e8173034d038e41b807701ea233c452807501ca234413980f100be038c090c0f5119e03cc3f1842310c61e84048822500fe03243b887670ede0bcc30c890b0e3a269c166854c81e3148403a40e58bc601d203bc0e501ea233c4528075103a01dc461812102c2178c23980f5119e03cc3f1807501e21f0c04888d10a42108c2c687450eca1d9c3b7892112161c7424f84a102e6118c28f8aba8243229440e883700ea2d0446885a501e61f8c51788b1135e020429082170846111463440e580ea207403cc0790349029607987e3048a002a03bc75905d2029203ac84f01e6039407a88cf106e048403b8075103901de07a88cf1186)) (q (ReplayFast.packedGroup 6 0xc02085f106d9008621180910a990026210850700c5000e04c810f0026002c07c8003007220fc03b803f00421d9c4e58008804301b40164009825600b401787af1352045c09983690a061324010805510120074049807f0832107421287650ede1db448e871d0db6119c2a4810d087a1444004825d018603fa017c02d0a0602d43b389cb085e00ba01fc83f005a02ec0094039800603e4005810f002601dc0028133005a131428180210f2204ac01c87af007e045c024884714da1dc43b3876f0c32272c38e805511ce238c404801d174a121c04782ba80930e0c1e48067055900fe01680390f5e04ac00284c50a06008401f801d034a021c037403f8122108c01680b90ad216545068847087a1d9c05580491216035201cc005005a13142818027005f045c00c88d4804f00b43c884230b1a1d9c3b789cb028a1c7415e82c9059a125c423848711c60aea002c5830059000e07c800b021e004c1238003004e01dc00284c5048e00bc01c8223007e203430a874f129a02d201fc14b04ba133a01cc1d5098a091c35d402f8b1600e406d866b0245009e001801301f2002c1238077004e00160028122804f00cc03b800301f2002c08780130256008c09983bf004e045c05383e1070e0e144978343095a0caa013c133048e108c26284cf0b1a09743b7876d0e3a1b6c231811100e9008e2c18012800b162c11380610039000e07c800b048e043c009802300ae000c09d800d0f8a21e411080048007002c07c802300ae004c09d87c50006045c0138599180e008c09d87c50006028408b40278f8a0034110824714261acc4e5800303aa140c48f89bd116604bc1e480a114ae0e941ab82bd194a12b2011c0f90016091c087801300ae07540178023022e029c0138c07001a21e42cc825f0b09008e017800b00ae0754009850301f2043c09d853900462ad443c402f8016015c08780f9005e045c4c5811e805f07540098503048e0e3421189ed001a21943d188d504a6166412f82a90d621acc35c86f30cf61c7401780e700ca03d4157803e805f0754123825f005e0aa202dc31100b60c2a03dc15b03e901de083805e80cb2db422386ea80c70b240a24061825a028a02bc13b020e233a01ac013098a017a017c50303190096012809b016500b60108850805711245e940138026212c290802b0026212c63589ae8057004c425825900562314016890b0ece00bc46188d50f7e00d403f8818806b00ac4628013109626bc0408a8d034900b6016802f80260572016c013109609640168013109600bc04689ae805f00bc01588c511862a34211801310962a0c45683ff016a164443989af02a2038a017c02b118a230c009884b10be1e743b7871d00ae00bc45080610f7e02445188a83148e21cc45680c9103200d408081e30131018600989ad1095015e21188a1005f004c21a884a805b254c450402b802617b4425401380262314020813a80270a6c01780650026285441940138026002c01588190446097c124402b853600bc0428065025a04e4009802f01da0a6c0328085028e050c031802b0d6a0974005824705520754030402b805a00ac1bd83ab129a163405e83ef034a050403d82771212108c02b402f805e007c030402f802600bc084800a80c3041c461402f803e30f4009829b044603ec40c80a7070e07bc09683a705aa0c8405e898500c200bc10d4061825a04fc10d402f826203f2009c29b0026026c030806480471d6402f88c5098e21e200fc12100820a6c00f822712a6046c053838700460f8407b40238242010414d82270236296c090804112a6094c005802f0862106414d822702360f34011802b088a118c05e8715034a255406d803913f100be02081210536089c08d80a7070e04f41d383a3057a0f74011802b017a069406d80d113ea27e2011c0410446162c3358807061e205200fc01f026e0482009c01303e9007e03b8121026e0994135802f0082007c40688190f1a202c37684c915121d9c3b789cb0e3a002c1238a750d76017c0e9852d17f609bc1368319004601042648069091a0b04279401f84ca0974020800b0296091c0b58827003e20ca017c04102420414017800b12a608fc129801304a209b4137826510661e3c4128991024e1dbc0e9871d06322fec011890280ef062403b82a6805f0414090814f053600bc08d83e1023f029c4a9838701ef170c1d1402f85d601042c5829b0b221dc43b7890d0c321c74599815f04ba09ac6078b9118ca0144129800b102a11144a2846702fa10642e28157023e14e401780f682bf01042c88771121a30ac153414f8242002c0a5825d04a204de009806103e904160b68120805f09d4657819d039a09bc01740518792014206cc4c9058a036200ec01d0f5e1eac11187c481f71efc113884a81d3096438f40e38022089404081a5103101d6262854680bb05c4517405b87aa09da029c43d01560122010c77700b6045c620852300ba0bac02981f114a2008442383cb17a1014e02e82eb0a4603a43bb805b022e014c42382e501c6202417a807481c7038c0b8845880a7016c029811680cf12b42cd405d80b6045c41f83df00ba087a028c38300ce01442708137070a053a02ec05b022e0f7c29180e905861ddc082805d045e202403acb7303c9017602d811718822bf441f8a51108e017425981370742) (ReplayFast.packedGroup 5 0x34003802b0082254c44e404184b201044a98796808f14746014041803200340098503191a0064001800d0a7200d4009850307fe004403f82250eca1dc43b3876d123a255400789cb0db6121c025847108ee0e3c020882700a220b2020c55516120272015c029007e096400680190a7200d42c687710c3200ac3c382250d0e034a01fc9ad0053000c0068007003e006429c8035002620f43c8883f108e00fc08d807f005201440158116807f001405f403b9226119a01cc3cf07160532011c00d00460062016c0190006004c23a81248057003400980190a0614e401a80030b1a1d9c4e5830301121db436d804b00121d944aa849515d20d4c583804f08a5003600180390019006e0098019000609cc070801b005500360018041005a10d4001803b008200b445380e9001a148201ec91d0d361bcc61080af03220ecc0c181548057004c00c84b908e607b400185a50a062abc07080df0efa1e040b186670d9e0292006c091000600343d18865008200b400c80130846011c459803d07fe00fc2cc85a504e609140158bd30882012432c86e70e2a03cc0b982af00e62b6c34e877d063901262d2842304e62f4c220802b048a1a6c4aa8073063a2c2403580f30e0e268438b8750807f09642d880c0807b108c0018019008200b412c800d0f4621940098503007a16642d88c07054630b417881cf03ae1c8c395825d12aa1bbc0b98414807b004c00c84b908e6000c28185a504e607b412280710b1203845e9836f06ca0594489403b880a000c01cc0410bda00b2017c2c50115008603e81168033044c02f85f10042000c00f802f022e00644a940218be203e4024802f0196162c01c8021021601ec00e402180060e34090802f0846004c0488047108e032c01f858b08e612ec2c687650ee21d9c3b789210c32242c4e580090e3a26ec23182cd004200740348abb141e28ba01cc003071a0484009802f01f200fc41f84d90092108c0488047108e032c11f8253033600ec1718039034a052c09a80dd02a500e61c6858b003a00e406b403b802600bc001838d024220f43c8803f084611cc25d858d0eca1dc43b3876f0d3616a4331890b00121c740798ab30ea2118c01e803b0ac6013428b85cd019d0126001811b11aa000c1c68121005e03e40cd823f00060e340908013007e20fc26c8033009202fc423800710120e64254404980060e340908013107a1e4401f883f084612ec2c687650ece1dbc34d85a91396002438e81ab057a0b3402d809706be02bc5d980cc807f108c3a2403980060e340908007108e108c00980d90b2220fc3b282e312aa2474139811d0bfe02a4029402f80be))) (q (q (ReplayFast.packedGroup 4 0x6009800d0032000c29c80350b1607dc000801d0b1e1db436d87650de6001408c801f107e140c01183bf02b200244238045016203c422685cd14f209e42a581d70eb9002600680190a7200d42c7876713961d944aa80190006003429c80350026140c243849508e200e2000c003003e20fc00283e7000215b408b40018006007c46a819b04e607b42d2823f107e00cc00283e7004a1e4441e8019001a14e401a8013071a006c1df80bf108e0dec4e3858d05b21d943b887670d361bcc4aa803d018e242c5b38bff036601cc3b0822b01d615d45438083012a000400a40058052001400c800d0026140c0048011135e32340ad401184b2254c409400980260064281800d0a7200d412c88d50b1a1d9c4e5800900221eac018856b0add0026004809f135d002600680190a7200d4009850302061632002c0290006007c00c800d0a7200d40098503107a1e4441f8809000a046c2c687650ede1db434d89550e3a1b6c0258009022e254c598819b031e00b45848bfb01dd002600c80130a0614e40068035000616343b686db00961d944aa89210de61d9c00f8791107a02240048027108e111401b8c96804f000c00f883d0032004c1d58587016e097403583130d8a0b744d9805c800b140c0f788d5022e2cc40028026805300fc01482590006) (ReplayFast.packedGroup 3 0x7c0028503001204642c68015022e1d94175858b1012007401080a10045009600c8003001a14e401a80470025008e218882305960e1c0724021923a010c056884680371db436d876713961d9449080190006003429c80350026140c0944015801a004c00c8539006a11f4000400985d600bc0104005800600342c580190a72055a000c001000a1482000c0050006007c41f800110120024001801f001a006429c801314da1d943b386f3139600540a581a5077e05c41cc81350036211c5618059180e0cc40e4815280370efc1808481050e07240a440158032003432080128003000c00f883f000a0004004c16d022d)) (q (ReplayFast.packedGroup 2 0x140c000889b0ece031400d8115000601e400840038026006428183690a72003401a800311361db436d85490a2a0094025876713960c0c3b7871d0da21d9400d8771000e08940078bb10075001600c800d0a7200d400985030b1a1d9c4e58015022e001402a85bd12a50016001800d0026006429c80350002) (ReplayFast.packedGroup 1 0x580050a4200140008019001a14e401a801311360da43b786d1002e10d400680130032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h44 h58 h59 h62 h64 h73 h82 h84 h90 h92 h122 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4013 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1353,(R u37 Z2291 37),Z3321⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z4116,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1581,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3534⟩,⟨Z659,Z1849,Z2765,Z3742⟩,⟨Z1023,(R Z2086 u9 9),(R u121 Z3038 121),Z3884⟩⟩,⟨⟨⟨Z152,Z4049,Z152,Z152⟩,Z1400,Z2340,Z3359⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R Z4134 u114 114),(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1611,(R Z2618 u59 59),Z3595⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),Z2821,Z3764⟩,⟨(R Z1098 u18 18),(R Z2164 u122 122),(R u57 Z3116 57),Z3931⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4068,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1502,Z2385,Z3428⟩,⟨⟨Z525,(R Z4153 u114 114),Z525,Z525⟩,Z1724,Z2653,Z3633⟩,⟨Z791,(R u101 Z1932 101),Z2866,Z3820⟩,⟨(R u71 Z1167 71),Z2220,(R u128 (R u126 Z3199 126) 128),Z3955⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4093,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1555,(R (R Z2456 u44 44) u64 64),Z3456⟩,⟨(R Z596 u92 92),Z1791,(R u37 Z2708 37),Z3690⟩,⟨Z917,Z2022,(R u57 Z2927 57),Z3840⟩,⟨(R u84 Z1213 84),Z2264,(R u128 (R u126 Z3293 126) 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4035,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1364 u59 59),(R u101 Z2310 101),Z3327⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R Z4120 u114 114),(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1585,(R (R Z2565 u18 18) u58 58),Z3551⟩,⟨(R Z674 u16 16),Z1866,(R Z2777 u62 62),Z3752⟩,⟨Z1030,(R u121 Z2102 121),Z3050,Z3897⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4054,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1415 u20 20) u26 26),(R Z2353 u62 62),Z3384⟩,⟨⟨(R u90 Z485 90),Z4139,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R Z1630 u16 16) u64 64),Z2640,Z3602⟩,⟨(R u71 Z733 71),(R u101 Z1901 101),Z2832,Z3780⟩,⟨(R Z1102 u18 18),(R Z2169 u122 122),(R u57 Z3124 57),(R Z3941 u86 86)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4072,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1525 u26 26) u62 62),Z2392,Z3434⟩,⟨⟨Z538,Z4158,Z538,Z538⟩,Z1729,Z2661,Z3649⟩,⟨Z797,(R u101 Z1938 101),(R Z2880 u64 64),Z3825⟩,⟨(R u71 Z1175 71),Z2251,Z3225,(R Z3961 u86 86)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4103,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1559,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3483⟩,⟨Z602,(R (R Z1817 u67 67) u97 97),(R u37 Z2716 37),Z3708⟩,⟨(R Z940 u20 20),Z2028,(R u121 Z2936 121),Z3860⟩,⟨(R u84 Z1227 84),Z2268,(R u128 (R u126 Z3301 126) 128),(R Z4000 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4040,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1384,(R u101 Z2317 101),Z3333⟩,⟨⟨Z453,Z4124,Z453,Z453⟩,Z1597,Z2597,Z3577⟩,⟨(R Z678 u16 16),Z1870,Z2806,Z3756⟩,⟨(R Z1049 u5 5),Z2126,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3909⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4058,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1463,(R u126 Z2367 126),Z3390⟩,⟨⟨Z503,Z4143,Z503,Z503⟩,(R u128 Z1642 128),Z2644,Z3614⟩,⟨(R u71 Z745 71),(R u37 Z1907 37),Z2843,Z3787⟩,⟨(R u7 Z1139 7),(R (R Z2193 u44 44) u59 59),(R u126 (R u121 Z3138 121) 126),Z3946⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4076,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u90 Z1532 90),Z2406,Z3443⟩,⟨⟨(R (R Z569 u16 16) u44 44),Z4164,(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,Z1735,Z2681,Z3658⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),(R Z2885 u64 64),Z3829⟩,⟨Z1191,Z2256,(R (R Z3233 u59 59) u64 64),Z3966⟩⟩,⟨⟨⟨(R Z360 u16 16),Z4107,(R Z360 u16 16),(R Z360 u16 16)⟩,Z1565,Z2488,Z3503⟩,⟨(R u73 Z626 73),Z1825,(R u101 Z2738 101),Z3715⟩,⟨(R u84 Z952 84),Z2034,(R u121 Z2942 121),Z3864⟩,⟨(R u57 Z1253 57),Z2272,(R u128 (R u126 Z3305 126) 128),(R Z4005 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4044 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1389 u89 89) u92 92),Z2329,Z3339⟩,⟨⟨(R u73 Z467 73),Z4130,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1605,Z2606,Z3586⟩,⟨Z703,(R u37 Z1880 37),Z2811,Z3760⟩,⟨Z1080,(R (R Z2141 u44 44) u58 58),(R u128 Z3084 128),Z3923⟩⟩,⟨⟨⟨Z259,Z4062,Z259,Z259⟩,(R Z1495 u89 89),(R u126 Z2374 126),Z3420⟩,⟨⟨(R Z519 u9 9),Z4148,(R Z519 u9 9),(R Z519 u9 9)⟩,(R u37 (R u1 Z1677 1) 37),Z2648,Z3618⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),Z2859,Z3801⟩,⟨(R u7 Z1149 7),Z2205,(R u121 Z3150 121),Z3951⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4085,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 (R u90 Z1539 90) 126),Z2430,Z3451⟩,⟨Z583,Z1765,(R u84 Z2692 84),Z3666⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57),Z3833⟩,⟨Z1202,Z2260,(R u128 Z3246 128),Z3971⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4111,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1571,(R u57 Z2499 57),Z3524⟩,⟨(R u73 Z637 73),(R Z1842 u44 44),Z2753,Z3722⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2064,(R u121 Z3028 121),Z3880⟩,⟨Z1344,(R u37 Z2281 37),(R u128 Z3315 128),(R Z4009 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1355,(R u37 Z2294 37),Z3322⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z4117,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1582,Z2544,Z3540⟩,⟨Z671,Z1853,Z2766,Z3746⟩,⟨Z1025,(R u121 Z2093 121),(R u121 Z3039 121),Z3885⟩⟩,⟨⟨⟨Z154,Z4050,Z154,Z154⟩,Z1401,Z2342,Z3372⟩,⟨⟨(R u90 Z478 90),Z4135,(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1627 u16 16),(R Z2619 u59 59),Z3596⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z2824,Z3775⟩,⟨(R Z1099 u18 18),(R Z2166 u122 122),(R u57 Z3117 57),Z3933⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4069,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1503,Z2386,Z3430⟩,⟨⟨Z529,(R Z4154 u114 114),Z529,Z529⟩,Z1725,Z2655,Z3644⟩,⟨Z794,(R u101 Z1933 101),Z2869,Z3821⟩,⟨(R u71 Z1169 71),Z2221,(R u128 (R u126 Z3200 126) 128),Z3956⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4095,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1556,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3458⟩,⟨(R Z597 u92 92),Z1799,(R u37 Z2710 37),Z3696⟩,⟨Z932,Z2023,(R u57 Z2928 57),Z3854⟩,⟨(R u84 Z1215 84),Z2265,(R u128 (R u126 Z3294 126) 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1365 u59 59),(R u101 Z2311 101),Z3328⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R Z4121 u114 114),(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1586,(R (R Z2566 u18 18) u58 58),Z3572⟩,⟨(R Z675 u16 16),Z1867,(R u126 Z2781 126),Z3753⟩,⟨Z1032,(R u121 (R u73 Z2106 73) 121),Z3052,(R Z3901 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4055,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1418 u20 20) u26 26),(R Z2354 u62 62),Z3385⟩,⟨⟨Z493,Z4140,Z493,Z493⟩,(R (R Z1631 u16 16) u64 64),Z2641,Z3604⟩,⟨(R u71 Z736 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2833,Z3782⟩,⟨Z1129,Z2170,(R u126 (R u121 Z3132 121) 126),Z3943⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4073 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1526 u26 26) u62 62),Z2394,Z3436⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,Z1730,Z2664,Z3651⟩,⟨Z798,(R u101 Z1939 101),(R Z2881 u64 64),Z3826⟩,⟨Z1182,Z2252,Z3226,Z3963⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4104,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1560,(R u128 Z2464 128),Z3486⟩,⟨Z609,Z1818,Z2722,Z3710⟩,⟨(R Z942 u20 20),Z2029,(R u121 Z2937 121),Z3861⟩,⟨(R Z1232 u86 86),Z2269,(R u128 (R u126 Z3302 126) 128),(R Z4001 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4041,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1385,(R u101 Z2320 101),Z3335⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,Z1598,Z2600,Z3578⟩,⟨Z681,(R u37 Z1873 37),Z2807,Z3757⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2135,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3915⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4059 u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1469,Z2368,Z3395⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,(R Z1653 u92 92),Z2645,Z3615⟩,⟨(R u71 Z746 71),(R u37 Z1908 37),Z2855,Z3789⟩,⟨(R u7 Z1145 7),(R (R Z2194 u44 44) u59 59),(R u121 Z3142 121),Z3948⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u126 (R u90 Z1533 90) 126),Z2408,Z3445⟩,⟨⟨(R Z570 u44 44),Z4166,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1749,(R u84 Z2682 84),Z3661⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R u128 Z2896 128),Z3830⟩,⟨Z1196,Z2257,(R (R Z3234 u59 59) u64 64),Z3968⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4108 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1566,(R u57 Z2490 57),Z3505⟩,⟨Z628,Z1831,(R u101 Z2740 101),Z3716⟩,⟨(R (R Z969 u67 67) u81 81),Z2054,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3866⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2274,(R u128 (R u126 Z3306 126) 128),(R Z4006 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1390 u89 89) u92 92),Z2330,Z3351⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4131,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1606,Z2613,Z3589⟩,⟨(R u7 Z716 7),(R u37 Z1885 37),Z2813,Z3761⟩,⟨Z1091,(R Z2142 u58 58),(R u128 Z3095 128),Z3925⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,(R Z1496 u89 89),Z2377,Z3424⟩,⟨⟨(R u73 Z520 73),Z4149,(R u73 Z520 73),(R u73 Z520 73)⟩,(R u37 (R u1 Z1678 1) 37),Z2649,Z3619⟩,⟨Z785,(R u37 Z1912 37),Z2862,Z3806⟩,⟨Z1151,Z2217,(R u128 (R u126 Z3186 126) 128),Z3952⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4087,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 (R u90 Z1545 90) 126),Z2432,Z3452⟩,⟨Z590,Z1773,(R u84 Z2693 84),Z3668⟩,⟨(R u1 Z825 1),(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),Z3835⟩,⟨(R Z1203 u20 20),Z2261,Z3263,Z3972⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4113,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1572,(R u57 Z2503 57),Z3528⟩,⟨(R u73 Z644 73),(R Z1843 u44 44),Z2754,Z3724⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u57 Z2067 57),(R u121 Z3029 121),Z3881⟩,⟨Z1346,(R u37 Z2284 37),Z3318,(R Z4010 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4016 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1358,Z2299,Z3324⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z4118,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1583,(R Z2562 u58 58),Z3545⟩,⟨Z672,Z1858,Z2769,Z3749⟩,⟨Z1027,(R u121 Z2096 121),(R u121 Z3040 121),Z3886⟩⟩,⟨⟨⟨Z156,Z4051,Z156,Z156⟩,Z1404,Z2344,Z3373⟩,⟨⟨Z479,Z4136,Z479,Z479⟩,(R Z1628 u64 64),(R Z2620 u59 59),Z3599⟩,⟨(R u7 Z725 7),(R u101 Z1895 101),Z2829,Z3776⟩,⟨Z1100,(R Z2167 u122 122),(R u57 Z3118 57),Z3937⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4070,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1508,Z2388,Z3432⟩,⟨⟨(R u73 Z531 73),(R Z4155 u114 114),(R u73 Z531 73),(R u73 Z531 73)⟩,Z1726,Z2658,Z3645⟩,⟨Z795,(R u101 Z1936 101),Z2875,Z3823⟩,⟨(R u71 Z1171 71),Z2222,(R u126 (R Z3209 u122 122) 126),Z3957⟩⟩,⟨⟨⟨Z334,Z4097,Z334,Z334⟩,Z1557,(R (R Z2459 u16 16) u64 64),Z3467⟩,⟨(R Z598 u92 92),(R (R Z1813 u67 67) u97 97),(R u37 Z2712 37),Z3703⟩,⟨Z935,Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3858⟩,⟨(R u84 Z1225 84),Z2266,(R u128 Z3295 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1366 u59 59),(R u101 Z2313 101),Z3331⟩,⟨⟨Z440,Z4122,Z440,Z440⟩,Z1590,(R (R Z2567 u18 18) u58 58),Z3574⟩,⟨(R Z676 u16 16),Z1868,(R u126 Z2793 126),Z3754⟩,⟨(R Z1044 u5 5),Z2117,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3905⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4056,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1447,(R u126 Z2361 126),Z3386⟩,⟨⟨Z499,(R Z4141 u114 114),Z499,Z499⟩,(R (R Z1632 u16 16) u64 64),Z2642,Z3610⟩,⟨(R u71 Z739 71),Z1905,Z2837,Z3784⟩,⟨(R u7 Z1135 7),Z2188,(R u126 (R u121 Z3136 121) 126),Z3944⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4074,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u90 Z1527 90),Z2401,Z3437⟩,⟨⟨Z549,Z4161,Z549,Z549⟩,Z1732,Z2679,Z3654⟩,⟨Z801,(R u101 Z1941 101),(R Z2883 u64 64),Z3827⟩,⟨Z1184,Z2253,Z3231,Z3964⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4105,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1562,(R u128 Z2473 128),Z3500⟩,⟨(R (R Z621 u5 5) u9 9),Z1819,(R u101 Z2732 101),Z3712⟩,⟨(R u84 Z948 84),Z2030,(R u121 Z2939 121),Z3862⟩,⟨(R u57 Z1248 57),Z2270,(R u128 (R u126 Z3303 126) 128),(R Z4002 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z4042,(R Z61 u18 18),(R Z61 u18 18)⟩,Z1386,(R u101 Z2322 101),Z3337⟩,⟨⟨Z458,Z4126,Z458,Z458⟩,Z1603,Z2601,Z3579⟩,⟨Z694,(R u37 Z1876 37),Z2808,Z3758⟩,⟨Z1078,(R (R Z2138 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3918⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4060,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1470,(R u126 Z2371 126),Z3397⟩,⟨⟨(R Z514 u9 9),Z4146,(R Z514 u9 9),(R Z514 u9 9)⟩,(R u37 (R u1 Z1666 1) 37),Z2646,Z3616⟩,⟨(R u71 Z748 71),(R u37 Z1909 37),Z2856,Z3791⟩,⟨(R u7 Z1146 7),(R (R Z2195 u44 44) u59 59),(R u121 Z3144 121),Z3949⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u126 Z1536 126),Z2414,Z3446⟩,⟨(R (R Z571 u16 16) u44 44),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u84 Z2683 84),Z3663⟩,⟨Z806,(R u37 (R u7 Z1974 7) 37),(R u128 Z2900 128),Z3831⟩,⟨Z1197,Z2258,(R (R Z3236 u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4109,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1568,(R u57 Z2493 57),Z3506⟩,⟨(R u73 Z631 73),Z1837,(R u101 Z2742 101),Z3718⟩,⟨(R u84 (R u82 Z997 82) 84),Z2056,(R u121 Z3026 121),Z3868⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2275,(R u128 Z3307 128),(R Z4007 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1391 u89 89) u92 92),Z2333,Z3352⟩,⟨⟨(R u73 Z470 73),Z4132,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1607,(R Z2615 u59 59),Z3591⟩,⟨(R u7 Z719 7),(R u37 (R Z1888 u5 5) 37),Z2815,Z3762⟩,⟨Z1092,(R (R Z2143 u44 44) u58 58),(R (R Z3102 u92 92) u122 122),(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z264,Z4065,Z264,Z264⟩,(R Z1498 u89 89),Z2382,Z3425⟩,⟨⟨(R u73 Z522 73),Z4150,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1712,Z2650,Z3620⟩,⟨Z787,(R u37 Z1914 37),Z2863,Z3809⟩,⟨(R u71 Z1158 71),Z2218,(R u128 (R u126 Z3188 126) 128),Z3953⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4089,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1553,Z2435,Z3454⟩,⟨(R Z593 u92 92),Z1787,Z2700,Z3670⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),Z3837⟩,⟨(R Z1205 u20 20),Z2262,(R u128 (R u126 Z3291 126) 128),Z3973⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1574,(R u57 Z2506 57),Z3530⟩,⟨(R Z649 u69 69),(R Z1844 u44 44),Z2757,Z3733⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u57 Z2070 57),(R u121 Z3036 121),Z3882⟩,⟨Z1347,(R u37 Z2285 37),Z3319,(R (R Z4011 u86 86) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4034,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R Z1363 u59 59),(R u101 Z2304 101),Z3326⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4119,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1584,(R (R Z2563 u18 18) u58 58),Z3550⟩,⟨(R Z673 u16 16),Z1859,Z2772,Z3750⟩,⟨Z1028,(R u121 (R u73 Z2100 73) 121),(R u121 Z3041 121),Z3895⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,Z1413,Z2347,Z3382⟩,⟨⟨(R u90 Z482 90),Z4137,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R Z1629 u16 16) u64 64),Z2632,Z3601⟩,⟨(R Z728 u16 16),(R u101 Z1896 101),Z2830,Z3778⟩,⟨(R Z1101 u18 18),(R Z2168 u122 122),(R u57 Z3123 57),Z3939⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4071,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1514,Z2389,Z3433⟩,⟨⟨(R u73 Z535 73),(R Z4157 u114 114),(R u73 Z535 73),(R u73 Z535 73)⟩,Z1728,Z2659,Z3647⟩,⟨Z796,(R u101 Z1937 101),Z2878,Z3824⟩,⟨(R u71 Z1172 71),Z2250,Z3211,Z3959⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4101,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1558,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3477⟩,⟨Z599,(R (R Z1814 u67 67) u97 97),(R u37 Z2714 37),Z3707⟩,⟨(R Z938 u20 20),Z2026,(R u121 Z2935 121),Z3859⟩,⟨(R u84 Z1226 84),Z2267,(R u128 Z3298 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4039,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1367 u59 59),(R u101 Z2316 101),Z3332⟩,⟨⟨Z451,Z4123,Z451,Z451⟩,Z1592,Z2594,Z3575⟩,⟨Z677,Z1869,(R (R Z2802 u86 86) u114 114),Z3755⟩,⟨(R Z1046 u5 5),Z2124,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3907⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,Z1461,(R u126 Z2365 126),Z3388⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R u128 Z1636 128),Z2643,Z3613⟩,⟨(R u71 Z740 71),(R u37 Z1906 37),Z2839,Z3786⟩,⟨(R u7 Z1137 7),(R (R Z2191 u44 44) u59 59),(R u126 (R u121 Z3137 121) 126),Z3945⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4075,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u126 Z1530 126),Z2404,Z3439⟩,⟨⟨(R (R Z568 u16 16) u44 44),Z4162,(R (R Z568 u16 16) u44 44),(R (R Z568 u16 16) u44 44)⟩,Z1734,(R u84 Z2680 84),Z3656⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),(R Z2884 u64 64),Z3828⟩,⟨Z1186,Z2254,(R (R Z3232 u59 59) u64 64),Z3965⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4106,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1563,(R u128 Z2481 128),Z3501⟩,⟨(R (R Z625 u5 5) u9 9),Z1822,(R u101 Z2736 101),Z3713⟩,⟨(R u84 Z950 84),Z2031,(R u121 Z2940 121),Z3863⟩,⟨(R u57 Z1250 57),Z2271,(R u128 (R u126 Z3304 126) 128),(R Z4003 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1388 u89 89) u92 92),Z2325,Z3338⟩,⟨⟨(R (R Z464 u9 9) u26 26),Z4127,(R (R Z464 u9 9) u26 26),(R (R Z464 u9 9) u26 26)⟩,Z1604,Z2604,Z3582⟩,⟨Z701,(R u37 Z1879 37),Z2810,Z3759⟩,⟨Z1079,(R (R Z2140 u44 44) u58 58),(R u128 Z3083 128),Z3921⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,Z1471,(R u126 Z2372 126),Z3415⟩,⟨⟨(R Z515 u9 9),(R Z4147 u114 114),(R Z515 u9 9),(R Z515 u9 9)⟩,(R u37 (R u1 Z1672 1) 37),Z2647,Z3617⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),Z2858,Z3792⟩,⟨(R u7 Z1148 7),(R Z2196 u59 59),(R u121 Z3149 121),Z3950⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 Z1538 90),Z2420,Z3449⟩,⟨(R (R Z572 u16 16) u44 44),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u84 Z2691 84),Z3665⟩,⟨Z808,(R u101 (R u71 Z1988 71) 101),Z2908,Z3832⟩,⟨Z1198,Z2259,(R u128 Z3244 128),Z3970⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4110,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1569,(R u57 Z2497 57),Z3519⟩,⟨Z635,(R Z1839 u44 44),(R u101 Z2745 101),Z3719⟩,⟨(R u84 (R u82 Z999 82) 84),Z2061,(R u121 Z3027 121),Z3875⟩,⟨Z1341,(R u37 Z2278 37),(R u128 Z3309 128),(R Z4008 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R Z1392 u92 92),Z2336,Z3353⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4133,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1608,(R Z2616 u59 59),Z3593⟩,⟨(R u7 Z720 7),(R u101 Z1889 101),Z2817,Z3763⟩,⟨(R Z1097 u18 18),Z2144,Z3105,Z3929⟩⟩,⟨⟨⟨Z267,Z4067,Z267,Z267⟩,Z1500,Z2383,Z3427⟩,⟨⟨(R u73 Z523 73),Z4152,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1723,Z2652,Z3632⟩,⟨Z790,(R u37 Z1915 37),Z2865,Z3816⟩,⟨(R u71 Z1163 71),Z2219,(R u128 (R u126 Z3198 126) 128),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4091 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1554,Z2437,Z3455⟩,⟨(R Z595 u92 92),Z1788,(R u37 Z2703 37),Z3689⟩,⟨(R Z833 u18 18),Z2011,(R u57 Z2926 57),Z3839⟩,⟨(R Z1207 u20 20),Z2263,(R u128 (R u126 Z3292 126) 128),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z386,Z4115,Z386,Z386⟩,Z1580,(R u121 Z2525 121),Z3531⟩,⟨Z652,Z1846,Z2760,Z3737⟩,⟨(R (R u84 Z1021 84) u92 92),(R u57 Z2076 57),(R u121 Z3037 121),Z3883⟩,⟨Z1349,(R u37 Z2290 37),Z3320,(R Z4012 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
