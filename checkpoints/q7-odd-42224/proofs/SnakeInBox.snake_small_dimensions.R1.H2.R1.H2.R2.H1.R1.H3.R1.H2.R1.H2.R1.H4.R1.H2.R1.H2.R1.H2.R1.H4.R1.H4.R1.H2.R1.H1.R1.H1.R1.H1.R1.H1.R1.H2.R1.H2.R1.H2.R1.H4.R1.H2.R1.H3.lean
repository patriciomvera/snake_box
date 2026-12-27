import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 286725) (lf 127005875364007) (lf 7315628109) (lf 3211535)) (node (lf 385031) (lf 16040452267) (lf 8523603999) (lf 3424585)) (node (lf 101715094462613) (lf 855784546461073558) (lf 139104127639725) (lf 3441023)) (node (lf 35736342732817) (lf 140200686117051) (lf 16846119099) (lf 100067101294636))) (node (node (lf 2483200005) (lf 128105521160357) (lf 1712335) (lf 3277083)) (node (lf 1543675923) (lf 91880723694654925561987088) (lf 15772442787) (lf 3318163)) (node (lf 120409073885339) (lf 94905178124557991190806554) (lf 1144045712696787118) (lf 12885426183)) (node (lf 2617548835) (lf 35738356162593) (lf 139104127525053) (lf 126456051843126))) (node (node (lf 1122439) (lf 102816082649251) (lf 14899789974) (lf 3309867)) (node (lf 10182728842672787832836) (lf 417811) (lf 128108608413863) (lf 3424615)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 13651140118577370775602) (lf 102264782405656)) (node (lf 2751766563) (lf 1597507) (lf 14093884494345342271550) (lf 138551351017536))) (node (node (lf 756683911430455428) (lf 8707655931444491223180) (lf 68725718605853) (lf 3359035)) (node (lf 100615582834835) (lf 169328146415636) (lf 15906726059) (lf 3424627)) (node (lf 10805829783) (lf 35738356211743) (lf 8523849851) (lf 10469629980)) (node (lf 94569074278532) (lf 1035941177349128326) (lf 3195139) (lf 94569074278532)))) (node (node (node (lf 1597573) (lf 1384489) (lf 14832771277) (lf 3326223)) (node (lf 1433759) (lf 35737416622121) (lf 1144036915530023070) (lf 3162443)) (node (lf 828750302635278484) (lf 101717107875993) (lf 130307833036972) (lf 10200743943)) (node (lf 2214797329) (lf 140200686117039) (lf 1711436586065690716) (lf 13087637548))) (node (node (lf 10000375941) (lf 8560118009301034123428) (lf 14027440332) (lf 3490077)) (node (lf 82814444134824463330082835) (lf 106114751766697) (lf 7315431461) (lf 3440993)) (node (lf 981886983952621714) (lf 105015911211163) (lf 202317522370608) (lf 1597575)) (node (lf 11208532131) (lf 1441187619047604256) (lf 1139548160517701820) (lf 12482797626))) (node (node (lf 1122313) (lf 1053937981860438178) (lf 6241869851) (lf 3178801)) (node (lf 86321931657349) (lf 3959840803) (lf 1044962122311188646) (lf 3211631)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 16779067570) (lf 10201194520)) (node (lf 3020234789) (lf 811075) (lf 141304358756543) (lf 16912449603))) (node (node (lf 42333143932933) (lf 1433647) (lf 12839492372788972978204) (lf 3350935)) (node (lf 12282175639) (lf 65425170161703) (lf 893035) (lf 3187075)) (node (lf 12819095707) (lf 34638576148527) (lf 8523833451) (lf 139648446742556)) (node (lf 56627600613411) (lf 22012264456) (lf 3293443) (lf 56627600613411)))) (node (node (node (lf 1597603) (lf 1333088032240467976) (lf 13758931085) (lf 3211543)) (node (lf 3288473613) (lf 26941055115281) (lf 193520355475488) (lf 3293515)) (node (lf 1269787) (lf 12953526441) (lf 8523735143) (lf 11274616839)) (node (lf 106113677910173) (lf 140200551866551) (lf 208915598770268) (lf 138550008840236))) (node (node (lf 13221666949) (lf 32438613270563) (lf 1605780) (lf 3309863)) (node (lf 10403111059) (lf 864788446912544936) (lf 195720318058532) (lf 3539297)) (node (lf 51129505521685) (lf 9224227824150620029098) (lf 974947) (lf 16912449543)) (node (lf 11476983971) (lf 141300197744817) (lf 69827243532351) (lf 126456320278586))) (node (node (lf 1677860873) (lf 11068532859376786292772) (lf 14967087323) (lf 3473717)) (node (lf 702645114753925252) (lf 12282388627) (lf 1925227) (lf 3375473)) (node (lf 4228128799) (lf 1135011022429847708) (lf 1684415537855905846) (lf 139648178307096)) (node (lf 335909) (lf 1613893) (lf 1148555359906676926) (lf 15435874383))) (node (node (lf 86321394720901) (lf 7449468971) (lf 16980353229) (lf 3473729)) (node (lf 1253401) (lf 11437512784544503578646) (lf 1024109) (lf 3416479)) (node (lf 14966841503) (lf 69823216705567) (lf 17114833147) (lf 105564391079976)) (node (lf 88858040197222780681601030) (lf 1925325) (lf 3449251) (lf 88858040197222780681601030)))) (node (node (node (lf 2483101701) (lf 92919941079177) (lf 8707854109071898083468) (lf 3473689)) (node (lf 11879456909) (lf 35737416572945) (lf 876643) (lf 3359067)) (node (lf 50031738740763) (lf 1531963) (lf 140203773485231) (lf 12214255623)) (node (lf 106113677893777) (lf 140200551833759) (lf 139105067180221) (lf 12214362166))) (node (node (lf 73735) (lf 10994736881380318601250) (lf 1818822) (lf 3457321)) (node (lf 1946329107) (lf 1466419) (lf 13208400238163494748198) (lf 3457381)) (node (lf 88521223397517) (lf 9224227823600260169882) (lf 1007667) (lf 85772107743256)) (node (lf 15235113123) (lf 9445602264933595545776) (lf 14093884496544902529118) (lf 13087801408))) (node (node (lf 92918464454789) (lf 103915460059301) (lf 1126021967399051418) (lf 3408183)) (node (lf 30238650327059) (lf 169328146415636) (lf 7449960491) (lf 3482023)) (node (lf 6375596059) (lf 35738356244527) (lf 2097336) (lf 102265050841116)) (node (lf 95119098552483) (lf 13758931077) (lf 17249050817) (lf 17047347326))) (node (node (lf 112710479093893) (lf 12819243183) (lf 1135028616763637916) (lf 3227975)) (node (lf 1261021641035644936) (lf 855785096552530086) (lf 8389500973) (lf 3539325)) (node (lf 2214846489) (lf 96114251522628260181950494) (lf 17114816747) (lf 13892911144)) (node (lf 100616656707747) (lf 1053962173398220994) (lf 3383707) (lf 100616656707747))))) (node (node (node (node (lf 9518817198302440767492) (lf 6715398561535624495238) (lf 7315496973) (lf 3244303)) (node (lf 9961593105864873607174) (lf 16040452263) (lf 12913288357382577569822) (lf 3457353)) (node (lf 88520954929289) (lf 106115288719529) (lf 139104127393965) (lf 3473791)) (node (lf 2214830097) (lf 106115691372719) (lf 9372081034554964132026) (lf 102266124582956))) (node (node (lf 10000343173) (lf 128104447385737) (lf 1695943) (lf 3326235)) (node (lf 1812111379) (lf 97318524526761) (lf 1053968771877191842) (lf 3342687)) (node (lf 102815008776339) (lf 105016045559987) (lf 7449976881) (lf 12886007872)) (node (lf 2885984291) (lf 1441187619047604256) (lf 1153060609606910172) (lf 138550679928886))) (node (node (lf 1237127) (lf 129204361715875) (lf 1794139) (lf 3440941)) (node (lf 86321931657363) (lf 3959873587) (lf 127008828350631) (lf 3457383)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 2056419) (lf 105563317338136)) (node (lf 2751766563) (lf 565315) (lf 141304358985967) (lf 139650862661696))) (node (node (lf 1155085) (lf 8707709976289488486540) (lf 8389369933) (lf 3391803)) (node (lf 10268893331) (lf 20669825044) (lf 16040943787) (lf 3228023)) (node (lf 12819112095) (lf 69823350956087) (lf 8389615723) (lf 13892812828)) (node (lf 94569275629700) (lf 4765294601) (lf 3227907) (lf 94569275629700)))) (node (node (node (lf 1335431) (lf 26940786663461) (lf 15906513101) (lf 3490065)) (node (lf 927837191354318982) (lf 3288719401) (lf 6376103969) (lf 3195211)) (node (lf 828746454143238280) (lf 12416639145) (lf 138554371571884) (lf 10201653272)) (node (lf 4362346521) (lf 140200686117023) (lf 208915598884972) (lf 11543371820))) (node (node (lf 11074117765) (lf 8560118009301034123400) (lf 14832672917) (lf 3522845)) (node (lf 10134659219) (lf 97318390276241) (lf 195720318304324) (lf 3473761)) (node (lf 1286173) (lf 138001528610971) (lf 24696963120) (lf 1695879)) (node (lf 11476967587) (lf 175926222913568) (lf 1153060608667254972) (lf 13087752250))) (node (node (lf 22541666164741) (lf 1053944579064422562) (lf 6376087635) (lf 3375413)) (node (lf 10537345173) (lf 3959840787) (lf 1071983720075411622) (lf 3285391)) (node (lf 1302559) (lf 139101174472861) (lf 8523800679) (lf 13892780056)) (node (lf 24741763391493) (lf 1614019) (lf 1153061709118554334) (lf 16913031292))) (node (node (lf 42334217805837) (lf 3288719399) (lf 16980353243) (lf 3375425)) (node (lf 12282159251) (lf 65425170161687) (lf 8389501035) (lf 3219847)) (node (lf 14966579355) (lf 34638576148511) (lf 8523833435) (lf 94569274638376)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 3326211) (lf 30239724216359)))) (node (node (node (lf 873787397950718084) (lf 1333091880732508168) (lf 15906611405) (lf 3227927)) (node (lf 3288473609) (lf 3288703017) (lf 23623090208) (lf 3342667)) (node (lf 32437673631771) (lf 12953526425) (lf 8523735087) (lf 11275395112)) (node (lf 106113677910169) (lf 140200551866543) (lf 141304224768237) (lf 139649520484396))) (node (node (lf 13221798021) (lf 58827831877675) (lf 14765555860) (lf 3375401)) (node (lf 801725406134829203) (lf 797232803100295312) (lf 1892455) (lf 3375461)) (node (lf 10478164982626875818004) (lf 9224227824150620029082) (lf 974899) (lf 16912539772)) (node (lf 12013854883) (lf 141300197744801) (lf 69826975227967) (lf 138550948364346))) (node (node (lf 2751602697) (lf 11068532859376786243596) (lf 16846135515) (lf 3506485)) (node (lf 1237015) (lf 12550824099) (lf 7315742763) (lf 3408241)) (node (lf 6375612447) (lf 1135012671898615964) (lf 17248886969) (lf 92369446043676)) (node (lf 2751766533) (lf 630853) (lf 17249067261) (lf 16912449615))) (node (node (lf 95117487743109) (lf 7449468967) (lf 14832738461) (lf 3506497)) (node (lf 13745439023113) (lf 11437512780695877238806) (lf 893005) (lf 3441021)) (node (lf 1318945) (lf 69823216672815) (lf 16980599019) (lf 11274838056)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 3482023) (lf 88859811084653856798556166)))) (node (node (node (lf 4630585349) (lf 101716705222823) (lf 647239) (lf 3490073)) (node (lf 11879587985) (lf 4362477609) (lf 811043) (lf 3178845)) (node (lf 10404368998033204142098) (lf 11585104751532957909034) (lf 140203773452463) (lf 12214919222)) (node (lf 106113677861009) (lf 7084410014100092207262) (lf 141304224653533) (lf 13087719478))) (node (node (lf 188423) (lf 102816082665643) (lf 1818774) (lf 3506473)) (node (lf 1946361877) (lf 450611) (lf 131407277777123) (lf 3539301)) (node (lf 121506840682651) (lf 106115557187757) (lf 811091) (lf 92369177608216)) (node (lf 8338730055520019054755) (lf 9445602264933595545760) (lf 14093884496544902529086) (lf 12885549120))) (node (node (lf 92919001325701) (lf 130303739125925) (lf 1810525) (lf 3424567)) (node (lf 10256524826167014998022) (lf 20669939748) (lf 109412288176133265261609002) (lf 3506545)) (node (lf 4228112407) (lf 35738356244511) (lf 1900728) (lf 105563585773596)) (node (lf 95119098552453) (lf 112163408068740) (lf 141304291885248) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 16040468655) (lf 1826911) (lf 3342663)) (node (lf 1261025489527685128) (lf 855785096552530070) (lf 7315497005) (lf 3359103)) (node (lf 4362346527) (lf 106115691405495) (lf 17114816731) (lf 126455112319016)) (node (lf 127004935774371) (lf 1679437) (lf 3178765) (lf 127004935774371))))) (node (node (node (node (lf 1204357) (lf 8486285992611741450374) (lf 12249124504285601103884) (lf 3260687)) (node (lf 1302673) (lf 8781505959783715651750) (lf 17114587355) (lf 3490121)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 138554371817676) (lf 3506559)) (node (lf 4362346525) (lf 106115691372703) (lf 2072701) (lf 105564659515436))) (node (node (lf 11074084997) (lf 128104984289417) (lf 1827023) (lf 3375389)) (node (lf 5570207763) (lf 106114751783085) (lf 7315677253) (lf 3375457)) (node (lf 120409073868947) (lf 105016045559979) (lf 24696963180) (lf 1597447)) (node (lf 2886000675) (lf 175926223028272) (lf 1153060609606910140) (lf 139650191573046))) (node (node (lf 1368199) (lf 129205167055019) (lf 6376104027) (lf 3457325)) (node (lf 10268876947) (lf 3691405347) (lf 1071984270166999238) (lf 3539303)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 2056371) (lf 10201096216)) (node (lf 3020202019) (lf 581699) (lf 141304358985951) (lf 15435874371))) (node (node (lf 24740957921293) (lf 8707709974640019669132) (lf 6241755165) (lf 3440955)) (node (lf 100615985504407) (lf 1499191) (lf 9224444023324234498218) (lf 3252619)) (node (lf 14966595743) (lf 69823350956079) (lf 8389615707) (lf 126454307012636)) (node (lf 1368103) (lf 22012280900) (lf 3252619) (lf 1368103)))) (node (node (node (lf 1335443) (lf 26940786663433) (lf 14832738501) (lf 3358995)) (node (lf 1187857) (lf 4362477615) (lf 23623090268) (lf 3244363)) (node (lf 828750302635278472) (lf 12416639129) (lf 1957999) (lf 10469212167)) (node (lf 4362346513) (lf 105015911309487) (lf 208915598884956) (lf 13892943916))) (node (node (lf 13221601413) (lf 1400875) (lf 1802436) (lf 3211559)) (node (lf 10403094675) (lf 106114751766673) (lf 195720318304292) (lf 3490145)) (node (lf 18143888236557) (lf 102816351084699) (lf 24696946736) (lf 15435874311)) (node (lf 12013838499) (lf 106115691421881) (lf 2089087) (lf 12482895930))) (node (node (lf 1677795333) (lf 1417261) (lf 6376087579) (lf 3391797)) (node (lf 10268876933) (lf 12550856883) (lf 15638257833) (lf 3309935)) (node (lf 2214846491) (lf 139100905906333) (lf 8523800631) (lf 126454038577176)) (node (lf 3020234789) (lf 1630403) (lf 1153061709118554302) (lf 17046683715))) (node (node (lf 9887797112474236461060) (lf 4228259887) (lf 14832853149) (lf 3408193)) (node (lf 12282224791) (lf 11437260579116744491030) (lf 7315742765) (lf 3375485)) (node (lf 12819095703) (lf 69823216705591) (lf 8523833403) (lf 100066832859176)) (node (lf 56628003282983) (lf 1679555) (lf 3350935) (lf 56628003282983)))) (node (node (node (lf 1089541) (lf 1333091880732491784) (lf 14832738445) (lf 3408153)) (node (lf 10035244966473436856328) (lf 4362477613) (lf 23623073824) (lf 3457357)) (node (lf 32437539397651) (lf 12416524441) (lf 110621361574202983892762670) (lf 11543085063)) (node (lf 88521223381137) (lf 140200551866527) (lf 141304224768221) (lf 102266795671606))) (node (node (lf 7231862348606289805445) (lf 10994520702001000833058) (lf 14765555860) (lf 3408169)) (node (lf 1220629) (lf 864788446912512144) (lf 13208400242012121219142) (lf 3391845)) (node (lf 10478164982626875768844) (lf 9224227824150619963546) (lf 1007715) (lf 17046683655)) (node (lf 15235080355) (lf 106115288670369) (lf 69826975096895) (lf 139650460008506))) (node (node (lf 2751668233) (lf 97318390292645) (lf 14832853147) (lf 3522869)) (node (lf 30238247673875) (lf 12550824083) (lf 7449960547) (lf 3441009)) (node (lf 2080595991) (lf 1564735) (lf 2097384) (lf 94568469331996)) (node (lf 368677) (lf 565253) (lf 141304359002305) (lf 16913129596))) (node (node (lf 95118293082253) (lf 7449600047) (lf 16980353181) (lf 3522881)) (node (lf 10330320810210796666888) (lf 11437512784544503480342) (lf 892973) (lf 3473789)) (node (lf 35736342749213) (lf 69823216672799) (lf 16980599003) (lf 13087604776)) (node (lf 88859811120685952352403462) (lf 1925315) (lf 3514795) (lf 88859811120685952352403462)))) (node (node (node (lf 1409392645) (lf 97318121824393) (lf 778319) (lf 3522841)) (node (lf 7674638256168252833928) (lf 3288670225) (lf 15772475619) (lf 3277149)) (node (lf 102815008792731) (lf 11585104751532957909018) (lf 1144045712696983758) (lf 12482723847)) (node (lf 864779649745617040) (lf 9371810785588751483038) (lf 141304224653501) (lf 12214460470))) (node (node (lf 319495) (lf 102815948431523) (lf 1622166) (lf 3522857)) (node (lf 1677893637) (lf 483379) (lf 128108608643271) (lf 3359079)) (node (lf 121506572230805) (lf 106115557187741) (lf 811059) (lf 94568200896536)) (node (lf 1351717) (lf 9445602264933595480224) (lf 14093884496544902398014) (lf 13893107776))) (node (node (lf 92919001391241) (lf 6936768500368374268044) (lf 8389369947) (lf 3473719)) (node (lf 10256632915856606773254) (lf 20669939732) (lf 16040960235) (lf 3539313)) (node (lf 6375596055) (lf 69823350956091) (lf 17181769912) (lf 10469531676)) (node (lf 94569275629730) (lf 1630279) (lf 3162371) (lf 139653412798566))) (node (node (lf 918820095555379332) (lf 11745452199) (lf 8523604059) (lf 3375433)) (node (lf 1261025489527668744) (lf 828762948696850582) (lf 8389500973) (lf 3383707)) (node (lf 35736342732825) (lf 106115691405487) (lf 17114816699) (lf 138549740404776)) (node (lf 100617059377319) (lf 6241755205) (lf 3244301) (lf 100617059377319))))) (node (node (node (node (lf 1335429) (lf 8486322024707295297670) (lf 14027432133) (lf 3293455)) (node (lf 1433745) (lf 1450033) (lf 17114587295) (lf 3539273)) (node (lf 720660063086346376) (lf 12953526455) (lf 138554371817644) (lf 3539327)) (node (lf 35736342700049) (lf 140200686117047) (lf 68727732019293) (lf 11543273516))) (node (node (lf 13221568645) (lf 6789194545579406164104) (lf 1958095) (lf 3440925)) (node (lf 1812127763) (lf 106114751783081) (lf 7315677221) (lf 3408225)) (node (lf 981871590655615122) (lf 105015911276699) (lf 202317522370608) (lf 1105987)) (node (lf 6644097059) (lf 175926223028256) (lf 1153060609606779068) (lf 105565599039546))) (node (node (lf 1630343) (lf 837765199746654370) (lf 6241869907) (lf 3522861)) (node (lf 10537312403) (lf 3691405331) (lf 1071984270166999206) (lf 3359083)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 1859763) (lf 13087473688)) (node (lf 303139) (lf 680003) (lf 141304358887647) (lf 15436636262))) (node (node (lf 24740957888517) (lf 8707709976289488437388) (lf 8389369885) (lf 3277119)) (node (lf 10671562903) (lf 34638307581975) (lf 1941613) (lf 3449251)) (node (lf 10671579287) (lf 69823350956063) (lf 8389615675) (lf 138548935098396)) (node (lf 30239321546787) (lf 22012280840) (lf 3285391) (lf 30239321546787)))) (node (node (node (lf 1597587) (lf 1333091880732508196) (lf 15906480325) (lf 3178773)) (node (lf 1140957193) (lf 35737416605737) (lf 193520355475488) (lf 3260747)) (node (lf 828750302635262088) (lf 106115288604825) (lf 8523735147) (lf 10470088732)) (node (lf 88521357631641) (lf 105015911309471) (lf 1711436586065690716) (lf 126455380754476))) (node (node (lf 11074183301) (lf 32438747504683) (lf 1802388) (lf 3227943)) (node (lf 12013707411) (lf 106114751733905) (lf 195719646969892) (lf 3514795)) (node (lf 51129237069845) (lf 7010609527555859234970) (lf 1007735) (lf 15436144742)) (node (lf 15235063971) (lf 106115691389089) (lf 69827243663455) (lf 13893058618))) (node (node (lf 22541666230281) (lf 11068262641749675245580) (lf 104576584825608357357961242) (lf 3424565)) (node (lf 10537312389) (lf 12282388643) (lf 15638249640) (lf 3342703)) (node (lf 2214846487) (lf 864795044787617948) (lf 7986798647) (lf 138548666662936)) (node (lf 2751766533) (lf 1859779) (lf 1153061709118423230) (lf 17047249022))) (node (node (lf 9887797121270329483268) (lf 7449485359) (lf 139103053766813) (lf 3440961)) (node (lf 6715326495144419672198) (lf 11437512784544503578662) (lf 7315742765) (lf 3391869)) (node (lf 14966579351) (lf 69823216705583) (lf 8255135803) (lf 102265856147496)) (node (lf 56628540153895) (lf 1794253) (lf 3416479) (lf 56628540153895)))) (node (node (node (lf 872488965) (lf 101716168335525) (lf 15906480269) (lf 3424537)) (node (lf 10805715085) (lf 3288702993) (lf 843875) (lf 3539277)) (node (lf 50031738724379) (lf 864792845495894168) (lf 140203773485287) (lf 11543830572)) (node (lf 106113677893785) (lf 140200551833775) (lf 141304224768189) (lf 105565330604086))) (node (node (lf 1105927) (lf 10994736874783114616866) (lf 14966907031) (lf 3424553)) (node (lf 1677893651) (lf 864788446778294416) (lf 13208400242012121219110) (lf 3424613)) (node (lf 88521223397525) (lf 9224218816401005428890) (lf 1007699) (lf 17046757502)) (node (lf 12013887651) (lf 7121298999747529801888) (lf 69826438225983) (lf 12885450816))) (node (node (lf 84122371432581) (lf 97318390292621) (lf 14967070875) (lf 3359031)) (node (lf 30238650343447) (lf 837769598262853778) (lf 8255299691) (lf 3457393)) (node (lf 4228112411) (lf 35738356244535) (lf 17181769912) (lf 100066027552796)) (node (lf 303109) (lf 5167947781) (lf 17249067201) (lf 17046683727))) (node (node (lf 95118293049477) (lf 11879702699) (lf 139103053652125) (lf 3547567)) (node (lf 1261025489527685140) (lf 100617327796375) (lf 8389501005) (lf 3506557)) (node (lf 35736342749209) (lf 96111964126363120197550110) (lf 16980598971) (lf 11274936360)) (node (lf 96218610196643) (lf 1925339) (lf 3547567) (lf 96218610196643)))) (node (node (node (lf 2483134469) (lf 128104984289447) (lf 909391) (lf 3244315)) (node (lf 1204243) (lf 4362477585) (lf 15504007331) (lf 3277151)) (node (lf 102814874558611) (lf 11585104749883086422042) (lf 1076488969238724782) (lf 12483354682)) (node (lf 1335331) (lf 1581121) (lf 141304224522429) (lf 13893025846))) (node (node (lf 581639) (lf 129205167038635) (lf 14899789974) (lf 3195179)) (node (lf 1946329093) (lf 417827) (lf 131407277777095) (lf 3408231)) (node (lf 121508719763613) (lf 139101174472891) (lf 679987) (lf 100065759117336)) (node (lf 24741763391523) (lf 9445602263833815416992) (lf 14093884496544365527102) (lf 126456722931776))) (node (node (lf 684626317392527492) (lf 8707709976289488486564) (lf 6241869853) (lf 3522871)) (node (lf 87421443301523) (lf 169328146415636) (lf 15906726115) (lf 3359091)) (node (lf 6375858207) (lf 35738356211759) (lf 2056315) (lf 13087506460)) (node (lf 92370051022980) (lf 12027736546106338197510) (lf 3187075) (lf 139654889193596))) (node (node (lf 139271) (lf 12819226795) (lf 6376087583) (lf 3408201)) (node (lf 84122774184073) (lf 855785096552431766) (lf 7315497005) (lf 3408255)) (node (lf 2214830105) (lf 106115691405471) (lf 16846250171) (lf 139649252048936)) (node (lf 127005875314855) (lf 5167947789) (lf 3162383) (lf 127005875314855))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb74325864d0bf217bc33086150cda17dc3a880cb018a1da400988f7050e0a5414d87930efe076413345f7831603dc1d580d311e50b662fb861c856715c416c877f05661f642b987cf0fe615dc3da842f0ab20c2c18889110f4a1f0c32683570bde19b41d346018ae21f3c3ec85730fe610b21d1c60101050b662b883a30ea20acc3ec85730f9e1fcc45085770f6a0b64207861a85b315c41d18751056615dc3da805505b202d42b887cf0fb2218c1d187510ae61fcc45085770f6a157c0e880bb0cc61da42f787e5069a18d43e189070f25186e21980550c3524563f5867e85b3015415e81d105b221d641380fc8c3702d407e861b057a21d416e46578cae17e433583a6874715c41d188fd0f85244e24b84b4874715dc2b887b5056623bc3bf81d111a619342ac830d0bde1e94336829b074523be18a85588b331fe417042b38ab215c4159877f062a0c442cc4663857a193433182dd05b602ec0de81d511dd244605a8812856715c415987a5060e15c415987a5061a16663a8818b0f850ace104857105ca0acc3a885990ed2061418987c28b3315c43e787d90ae61fcc20bc0cb085d0ace2b887d90ae61f3c07882b30b32105c0bf8768882f1f9418b42b381e205cc2b887d90ae61f3c3f988a10aee15d443184170a06103c219817f0ed2031c0a2831702520214044816905660ef2487c16b02512436337865b11c9242e03d82648be717cc31c490983fe0be2400c801042918de3738636920f0a3c10a4845908a1252400c8010c6d1a3634683ea920b03f431c86d90c31240e4338634920303a421e48f38abe0a1c14d82950efe1e4c479831b074e08b40c2826300f61da2479c54506aa0d5c3d2830b05f523be3c988f30ed102c605888ee91ff0c542ad47e58fca0d2c2d548fd8626156247dc17f11f3015407e48f7830a0eaa47ac3490bb216aa479c34d00f6051c1328111045a0c7a081c103044d1a3e0fc82f88397072c10a45e787d6179c34748f180f6099a1b4c1eb06d20bba477c167025123b6357861a91d7200430b45f18c9e19442f885f30de61ae42c78535095923a61a1823f04c9239e07482fc91cb153c0f782ee901f159c1ab858b101e0e92377c03b007a0bca35ac6b50dde238e25685350b1523860f7820e905314e4299882891bf20141d248dd86620cbc2c08167024d236e0f7821091b3062c424858a83c70b341bd833283bb077400381e291af1154093437981060de4307c6050d96199a2eec1650136022a060c00301821774374860e91ab0394045482586c60e92344c8250cc109ee04d827b0115177e2ef868907d5234e15e82da91a3125c25648cf8dd61782466c29f0a59232e2b0858a91930af417088c7902a162a462c6e70de517060b58457091116fe2e0852f0b7d230e2b6831a918314cc29c85bc917f14d429c88bd895e22ee3fc82da917315341b682f0916f14e42c648b58c52022c08e838f066518a611d862891671444292484b8baa212a345c68b07d522c61618357063918a61c683308beb17d431448af8ba6169a456c393072a022a455c23d066d22a606588a788ea10ba449c5770afa1f7a439c37d10e5058e199833702c6224a452c3450b4d228e1c882fa849f093c12984d3047122862b9857507f1227e23a834b0b4d113622684490921227641a86ec91370e241c5808a90af17642ab46bd90ae1af244cc37b05f5225e0fe808a912b174c2aa489384fe022a448c4af111f1ae42f9865105c522361d5885f05c520fe32685ef107d222e1cc82fa9113103c20685a2910f15c42d143a386ae0e8a442c56109fa162a441c5670b19220636c86f490ff07e416782fc90fb195416f487b8bb2156243cc3870b9921de16f87f9095d21d62fa865290e70dfc045487183fa0e0c17f427984f2058c045486f8be61942315c5f70c55191636c864490db0a9c045486b8a5a12c4434c6d310cf1bc435a486587020cca431c5a50b5615cc3f9486188ce04d242fc7eb0cd918fe375863e8d6f1b9c35b47ab8f561c7c009482990520e9242ec5b9106a1a9242dc2f3100618ca42cc4a10a91215e37e86d090ab0db42de485381060fac30086eb0d1521461fb8478909f0f44218484d88ea169a425c5710b49212640783aa908f123c422c6730d5b1abc3564843891e210637786f10d4d20fe33683aa907b2034369483b8b7220e641a86d0905316ec37dc8290df51b0637386c08cbf17dc32f48378d6620d637e86fa90671b043738700906315dc2a4482f82fa0eaa416c4750b5120ae380865b8dce196a414c6fd0cd519562fb8654904f19343788614904b1bf43764823818a10ba36fc6df0a81182633d85ed810617b4304482183920b6a40fc1d505b5081e0d88206903b074416d481b83160e9a40cc2bd0b1e205e16e88158fde1bca409c2bd05b920461d3880f8cda203637886ee90170c342ac48098d66201e37e86bc900b19ac401c6fd0cad2006373866e8fff04d40998067022a044c3fec00301061784375860080df04d4099806f022a17f42f2c0030bc717942f147fb895a1fe632887f78db21ae23fac2bb05b919d62fb86748fe711ac23883f88fe3000c1f585e30dca1a323f7c5f10c9d1fb62b3858a8fd71bc432647e98bfe1ba432443f587ea004a3f3c1ef096e14f417747e588de11dc1fc47e388ca12523f0c2950749) (q (ReplayFast.packedGroup 6 0x26c60768489087126be35686da935b15b44d249ab852613d443549a98d5a12524d3c3d107ba0f924d2c54b0a2216ea4d1c6810da925c60e882de8c4300244b8433581060cd43208621046e046c19049a188fa1204429499f809e062407e499d80aa08524cdc04b042126662868524932f0a440328252932b02ec47d4979801225e248ac2df122a0fa24c9c5d90ba61f0a4c8c011001e002434c498f8c7a1a1a36bc5a70aea16ac28185010f7a25ec00886d6931b25fc07e498b8a9a07ac28982ef105616ea4b9c7af12e526264bb866d0fd620824c3c0bb05b9261616e87eb130719b440d498185360e924bfc6070c3125ce4bd897289b313644bec0030c8208da4bdc5a70b5615cc2ba8503001125e600780110d0925de14783a492eb004400786ae92e7169c2d585730aea140c4b8c011001e1eaa479c011001e1a52474c3dd119301541f3486583d6219245cc47b0b9d22d611787fc90cb079c3f947cf852614b2304c41b0c120f7a3e5c2950a591f1e47580fc8f73073410a479b8a9a0bba3c4c51709891dd6233818502651d7e3bb87730ff91d1e14684eb10a51cce28b849d09c90e3616681d903f20bf417c80e5071a022c02e82ab044d1cae1bd833b060a0edc32680e50c511ca6154830f076d1c9e019850504cd187e11e861f00211c9616a893f08e6047c007857f06651c8e3f5865888b3160422c471b85aa0b4c1f94717857e0b042f2470f8826103c219470b859a0e442be833080b3016404e42ad8afa2192091c33b054a0ab437e40df85aa037c09180b28dfb21cc045811d065d049622a8581024a1bae16983368dd307443a946e785760bc2372c2bb05dd04962c083f3024a0b5419b4125824a0fca371c3cb08651b86016807c8db31ef411f80090f7a08f411f86d7801e1a62363c34111691b0e2b388c880271ccc00946af8e161aba350c71b0d411a6639186988d2f1cbc34b46958e1e1a52348c7370d211a2e389868a8d0b1c5c34246698aea23ca1fcc72b07f100de01b8668879b011c1e643c18e4e0f02103c045040d0f8621183e087bf106c1e283de87f31ca41fc401180220fe2004c00907f1003e00783f880271f2c00946af8e8e004a350c79b00251a663dc80128d2f1f1c00946958ebe004a348c7cf00251a2e3ba80128d0b1e2400946698e4a004a1f9c3f300250f361e6801287830f0400943ed87da004a1e5c3cb00250f3e1e780128bd719a42f546238cd2188a1f5c6a107d5020e350808280071a8400145518dca1542317c6e50c5d184e37286128cf31b9433c46778dd61a2a2f0c6eb0bc117fe37485fe8c7b19dc31e46478cee191a2a0c6e70a811a063738680812b1abc04a46838d5e1a12301c6d90c05183636c86d68c171b6436146078db21a0a26dc6fd09b5113e37e844e81531bf405445518dc615422a0c6e10a81136e36384da889f1a6422744058d2e1012301c69508090fae34883ea8153183405440958c160252041c607010517fe2ff80828bd3180c04140038bd2000a2f5c5eb0005225e18488968fe700ec3f948b5859a22d2314c2cd05f5177628088e88a2b0b343144483858622e20fac03d03e907c601e81f083e700f40f94429883e1452213c41d09050f7e01f83de81bb00ec06e40db8076036a13dc42704f5018621285dc80830104030405f8082017a210c421085103be02180ee840f09f41034205808a081228fc4270a3d080e02282028913109424443db87960f6a28ec4270a391486213852089470f3c25143e1879a0f82495c2811255170621285c092df14444b6c497096d0cd619a8082919f000c467861092d70b0415f81cf0bc918162dd8527051616e4293815f053a18141bb45e18bc2000a4b4c059044d259e292852d0a1e0a7442946618dfa198213cc09b04f1259629e84ac92c703ac17d49618a7a0b7a36fc6fd0dbd257e11e83308c3f15fc19845e38236000c2f1861e92bb0ca412e495b88f610e24acc0ed05f5255e2a285ce88a7114c22885ce92ab104c20a826292a72054171494f859a0d044a74951859a253e2bf823f066125360e8873a929715fc26e85cc836706d40d985489293049c1994947816a041a4a2c5110f61250e28b85cc8d971434295460f8ac21632302c60f01050cd63658604865f0cd42a2832e92830aec472493f88a61154199493d81c610ea44bc2fb05f2039444b493b83fa0be2327c5610c9d24e6228843887070e141c1808a926f0aec4104935855e21b21ccc3970732022a499c0b505b924c602e809c918b034c21d464f8c9e23142c6492f81a624b623d843a9257138c124492983b208f412e4927847a06ea492c5610b79248e03a81950291248624f854890e30c0c438491f8fba153c3d2491d85520ee248dc4670b19244605d89108d271a4c1f5491985ba209c07a49178bb61562481c1d10429238607d88eb07551bc624b88e1120612b235ac6f10d69244607e882705b9241e15d82f291e711ac22c48a18afe078a440c5390a7a163c437c5f90959218e15d82da8fe7035c06a87fc8fd307443f2c2bb05bd18e643786388d73162c331c83d0a59193615682a50115187615087e90105186e2c585f90955185e0bf84948c0316242fcc8810d7117de278858a8bdf1b9c30b45978ae20acc2ec87c30aee1ed43e787d91142180420883d9057a02d42cb85930e6e) (ReplayFast.packedGroup 6 0x1eb455d85bd090211f44f68ab901a61b9a4f6c54d0d0e1b7429684f313da2afe34680530cf22af61ef83e69577143c289829b06c6153438e87a90f5a14e42d7856b05e2034c55c86b10dba124c296817b031a13cc4294ab98cea195454f83a90e8205cc0848ab7816a1fa255ac7b506c6153429585bf0b761b4423d85391006231646282f0956325142e987b50f62144454787a706c61c7c1f08ab095671bfc382870310ce1a0c30684af07d214ac0de8049050e089a558c9450ba61ed42a6843d0872034c23d85bf0e0e197c3734aaf893a1522556c0cd0862009c0854a9988d610ba538c2870a5529b605d8a9894bb074446849458ab22a3c3d38945052a1e0c538876f062a1d040c5871f14da15541a684cd0eb20f8405d843d01a629724a2ca710ede2514477874094df13342ab494594e21dbc54787a7031629bc1d586730d5a125422d8aad09ce168c1598555099a25142954aad951e1e9c0c5852d14df2a3c53787a695570ea440286e6935f26bc2494a5f8b96173423d835514bd2a7623d85ca950713d42934a7195062a3c3d38a710f2a0a6c54e834d0eb220fe5548185107d2a763c184f515392aa615d881c954f062c0c28741154b105c3ac4a83951e1e9c5368a8309ce2a72550c57508d6169a54ec783053614b436e86d30caa219c4da853d104125ce4b9878294e32a7454787a7031629c414d8aa1075619b43f584f50f060d343ac81d1154702ec1714aa194e2139c5414a71953a2a3c53887a694871b4c4338a4294e3062c14d8a70953f062c1d44a9d90161d02542c52d150a1b7254dc6bd09692a66171882711f52a5e1c4851e951f176454788fd0e812a3e2ec8a8f0ede28e6188855890db0c4454a8a390706064443683b8952b066415783be951f17645478a590f292a3e5478a93816a02ec548c8a70eb12a3e3d487ad0fd2074402a86530ca223b434185f301f2267c1f4821107aa2192546c0f90c2a1fac3f44a8b85262672544c1d505c52a1e25886bb150b18f44ce490d85360d8c486882494db2a0c4b9850114d92a0e2d285ab0ae629b2540c18b0536015407e86190bde183433786a90a560ea42db849294db1ebc2358a6c94ff15c42a44a7d82fe03da53dc8e5100a0ea253cc5d30b9929de2e9855894eb181c3554a7385362672538c52d14df1f1c1d5480190020eaa536c4710c4115062a086f294d729a440286e494d30d840bd83a694cf05cc0874a658a5a1f1e3068670803302f444683ab00321f1a531c1d705bd257e169895e94c30b5408f833294bf0ea4500ca010ce5297621c847b01ee296e51f849294b30c1c2ac4a5785760d8c1784899859a226252ac4b3099d294e16f865314a323b435680f7125e123a527c42d085e293601883da946f10c4206842e91ab0c141c182f905f6080446a44ef89de28da525c2cf05a20f2a524c1cd052613d437842c5858a0b1c2f0484990921642523c5b910721492522c5190b99290e0e884ac9483232c41e8526947f17bc354469389e21642311c7f70dea162a269c58b107a1492262c4f103a2162c40a82da85072054441420389921314141820282370c74053831b063a134c08d86230d2528f641c852a90bb2174246482f853620ba26ac4d50dbd27be2c486f30dea1bdc340860d0d5a0f9c2968525091a0a2c14e851113dd28ee2eb855694730c1c1c183ba90570b0c1b688e5105626b251bc499136905361ad814d074d28d6139826f041d05360a6831c94671264255436985860da250ac2c301ae2852518c31f02ae0c6a517c68d09361792516c70d0eba214a4f6c677141627b4429428985120d941d24a2b8c7e0e8a190c2c3064128a61b685ba86430db41904a2782f2035c07d4a258a1e16ea0aac1550639288e14e852c8ddf1bbc38c4a21883e14920e1c49b0385287e14a876a8397014407e404b8096072a0dfc1bf03ce083a50ec2ef10ca0bc250dc1870bd1286602581d30429285e10a81a1042528561b582f08d931b242144a138faa0044004800f002528461ae898092eb0d3439c474b8aea15cc3a5800912e9283e2b985750f790a4614882148daf1b5c3c24a0d85260a6c3c24a0b86ea0dcc1d141c3838612b2504c56b0b7925d63a585730aea25d20c1c1830929281e0c283a6940b00ec01c80fa9407107c2954a018d5a124a4ffc3cf0a9127f620e849293f7178431648cf82ee0d6c1d340dd919e03724fcc15102a616f24fbc41f083a16e21e3c3c707921b7a15ac56d09020ad24fac56d06de27b628985ba8ef31de44f649f38a1a131a4f8c5410e0127be240860893db0024008800f0d1527ae32a81d505c127a627a852c935f26bc29549bb853626ea4f3c62f03e92796306865093c714442a585b893c313a424c84ac93bf034c07b42b586e216f2044c089010a0ad24eec85f05b5276e1aa850d0b99276605d817d138d275e14d818b075619b43f589d583a2234a4e9c115063d2746129825100da08cc2ef85fa939f0c1c1df83bb070a19324c8c6510be626723dec7bd13212736409835d138923ce00488f2939718e410a49c9839226724e3c83f1025271642f83a6936326c421e49c380aa240a4e0c60b0ca126fe0e4888c937b0d941b385e8920b241448149bb90261fac33689b983160eaa4dbc8670cfd26d60e684ac8f3f1e7c0088009001e1a824d9c8690a4d))) (q (ReplayFast.packedGroup 6 0x2b8e23184f70b210bbe2c6858b08021174346420b85de082c16d4ae18a9a158415d8ae305de082c16d864b0fde20d43798ae095c7158432c865b101a1c04570c58d0916249256fc5830f2a08d43d9871d0f521eb42788ad495bb19b43f58aa895ab14b433186b90dba117423185630cea2b52553c5830f2a08d43d981d1155219443fb8aa709e217c256dc54f03de236c1f184b8954f2a9c11a87b315b313c42584ad38ac22b4a56bc5610b1220f641e88b295ab0e941d58a6906be06344294ad385761312568c6bb0caa2aa2486c299031a0eaa414c363121a144414d8828959f0a4c331487590ea0b8a566c0b51597116c2174ac985c60b6c05e8716958f0e8c2f485e10e2e02dc16e4ac590ce2aee4b282da8b072aec3d3858306161dbc186874115870a6c0c589c3875619bc31b89c28b07160c2ac4abf89e214b255dc58314b11c160b081650e0916c60cc8191070616c2331c6630b212ae627c8590956b13c42564a4387a210ca4f7c18b0929210e275884291d70a343a388531087158c2c5483b8a26143c42947ab90861632309c3a711d603ea270c1db00ee099c12e84e10495160e11a87b314861e9c2eb87b50ac20c1c38f855b0b0613343d883e109e214442a58439116611ec41d458394861e9c2eb83070ab608d430987410ede01543b787b30f6a158438f871d099e13c44f7845b08ce10b42178759019e031c1ed8a4b0f560fbc1f8849f0b061522559c4f10d7125ae16e896b05c5290e521861315661d02420c8410b212ace0c582350f6613c42ad830b0ede0a6c0e883ab11b219b429c87eb05b5290e30987410316290c5554ab189e22972555c7b1046a1ecc38f83e109e2125c21c847b09261a9c433880d09561644553c3d115812a96278889d1195184e186855b0c261e9c521871f07c22402521c2350f6613343b784f10536290c35c461381d20c343d7871f087a184c26082fd05fe0b4416783b307061eac02b810c95271624420848c948708d43d984f10a6a15843da85d70f4e0a6c521852c952308d427887b2951f116c2338aa49227152c288891294f707442584a3d8b9210ea504c2dd135f02d421749578ac217da4a3c42f08b616324a2c5d70ab11c164ab82fa8c271c7c1f0843c8b6319341dc4235928a174c3da8a8f0f4e26bc3ca83630a9a08d45048741062a1dbc14d85b101a604045558185152116c64a2823514121d0418a876f151e1e9c14d85d30f6a1c144d7879506c6154c38e8a3d02e605ec0c2818d0eb20d342d886590cba1fac303860d0a561444289860907ce01244a387e88b6305cc3a082bb0f6a153438f871d0f5a1b9437388e503ca07ac3d885e90c26036c04f892d0b621434263849f08760f3c2e080770192050251ec29b05761ed41b1854d0e3a1ea43d68a7b075219ac3378673100620d431b86810d5a1b9455a849303d6143c481848100a62a7a504c9af0f2a0aec4a285d30f6a2a3c3d38363152626124f6c43d087205bc05580ee935f2a3c3d389450ba608d43da830b061a1dbc3a08a9315011c163c18295062a0c343b787950576208442f88248bff28041d545fb8bfe17ec03646db80620fbc1ed45b1947a16fa254c5691571129e0e8820e887f29d41f24235887e25142e98a8f0f4e156c3da87050f6213343b7829b046a129c0c6805309261ac435486ab0c7a1a04306821507d212a429644a7928a174c3da8a8f0f4e156c21f87050f6213343b78235094e1a9c26dc493091a116c55344a7951e1e9c4a285d30f6a1c7421f87ad137a156c38287b1099a1dbc4f6829b06ca1fac43384db0a5a129c2ad87050f6213343b7871d0f52074425782db07aa1c5a253c62f0cf2126c25284a703ea083c31d868307be0f9226dca8f0f4e25142e987b50e3a10fc3d689bd0cf2156c38287b1099a1dbc11a86d50db61a04356849302e6062c0c2874115621d6211ac29b06ca0d9c38e87a90f5a16c42db852b0da21b7436986d50c7a219c340823500a6240a11ac3a3153e18fc24c84ef09d2136c0e182348e0b25142e987b5151e1e9c21f871f09660f844ad854b0a220d941b3871d0f521eb438285b90ad215ac4d78abb10a526be0c6829f135d1c1638287030d5a183424983a10a5510fe4a285d3151e1e9c2ad87b50e3e1c743d487ad087e1dbc26687b107c214442a5849714120a7c1468abb157e1c1438186ad0c16183425b852503ca13a455989a107a21234560c45b08592afe28889a50b7e15a44d04abb892e13cc1e988b310d212aa504c5110a561b4441a895b0b7d10fe54787a7128a0a6c4f687950ba61ed438e87a90f5a282421f85110a26143c55d83a90cde19c433986810c1a1ab42968495092613cc2228481157e2a7a55dc9450ba62a3c3d387b513da1e54504843f0a22144c14d871d0f5a05cc0bd818b030a06343a087590bd219e41d2866f0d022ac61ef8ab0957315ac429487d8d0e02d443e4ab187ce0124065810e953f268430483d307c910fe14d87b50b7e11ec29586dd0daa19d43408a9f07521d040b980e9087e04341ee804907cd282614d87070cea0e924f6c9450ba62a3c3d3855b0f6a2ac425984cd0ede0a6c4f687070cea20924f6c29b0f6a0d8c2a6871d0f521eb455a85130a1e27b432e88030c1a19ac29683a909e605ec0c689a11412214a4f6c50f05360d8c2a6871d0f52) (q (ReplayFast.packedGroup 6 0xd0409085810e3622aa5adc29d051626825acc37d065d26ce28889b296af16f413a85b896ab062402780fa8dd715fc3754b5388e611b43cf4b51847609725a7c581169b04841994b4b8fde19bc5a4c29b13712d1e0e781c10bc92c862a285cb097e10e256dc8c111c9249e169849f03b2249a52bc42f16422c72077c43913da05bc58e800501dd27ce0e884970576153c0f782f31383196432e88670be6182c56d84ae9357153452b44b9892e153c0f787e9138212e2393c1e513e5116609084588af70acc23585a28a1707344d5450787b21c9a26dc57b09b50e36005838c856f141c1f8850a85630ac404382b68c0b27dc30248eb853e23aa4b3ca2112cd1c9e0168726964b0f0c59244db87ee136a2d8c3470b6120ee20f883a8ffb00f43fe47e78a9e1f9a4d0c41d1341059e181816689c3001c2704a2d8ec228b21c6c30907191d7e388875e8c3f0b4c30f49798616156a4b4c2ab12d125161858aea8c1300fc30447af86262512399c5790e651e2624e87888f1b1e344bc46218f5e188206fc0c501bd2c0e0228b0295fb15fc57e46e188221b821f0c04707c11f661a08149028601dc08f8690840b0e941d58359031a17a2039c7d9001201ca0d8c1b104092d1614d820f168718e416d4b4187560124533484f816a213a59fc23f066d2cf64c985a6965314042d246578cae1b9220cc8150b2109661ea81d7095d095627c8b2880e71f64008800f0d21009603980050066009412c825504b60ccc04e84190276049a54fc37b059a0be24b4c1db12d1269e2b084f10b122a4c37986f50dee1204340860d0d5a149424a850f0a26062454f46db8db6269c21646db885e26c436d842c88830bdc2204b3b89ea2cdc434c8691165092e125826092b30e0c4ac808a967310b4217803101560f3a59bc1d509ea2342436c5d9069621b248ec34912392cd62ad84cd07c22cce21c89b116630fbc2288a4e965f0ee41dd82a70e092cb623d885c9657127c0fd84c6965320342c84b2790860bba592c3d307aa1fc254ec50d1539166627a81d50b322342038c07102812c8e297858a95372a6c292484188ce06144204b2188e611b40044b1f886210bc1e8845b095617e42c84b1d886210bc20683da85fb010c02282fc962705fc233884190821252450c1fd072e0be237ec4f10c462c3a347c229004a08aa124c2cf0d1d059e166837b067a0bec17c81fd03f22c4c15482af01161bf40b388a104912c6e0c28738948313c45204b198f22174c3c94b178f7e0a543c74b1589e224645874b13867a1c141db4b118ba6155a587c4f111a12c362a68a0b074612042de496f8a9625ba585c54b0a221bb4403896c9613062c47c4b07817a013407e4b0580820432084c10900460432581c4c107c128f651e82fe938b27141714b01859e0f3257fc005001a077a48dc561123523ce3f5880d05b614e42c747638ec623ca57ec5770b02284a572c01115c92b9e3c081c90ed92b96007800907f20b5c4ff4adf83a20b0405b82de945f12645174aab861e0abc153838301162a9e07282fe88c31a342308ae4952f117c23e848c92c310b421783d1016a25842574a8f821e05840854891885e10b405a83d11121205e31785e88f53071c0eb87170bc21d1e05c82dc8e3f0b6c29e84ae8e3b071c2f24705833206440454093812614b22c1c38707760ee4382827a89b711442298a970b9508d611a871f0f4d08d62c1879505761eb43d4871d046a1ecc2c1879515be136c0498a8f03162a9c3a38aab102e1a7a555c985151d2a9e32c8803101a19ac34f83a68e8f2a3c0c58adf0e8e1bdc3568acd0929251e0d082da8e8f2a3c26d80f3016a08d43d980930b061e5438e87a90f5a1a7c178852f128d1a7e1b0869f08ba118c475469f8b1a16442b2874689b71eb43d482350f66160c3ca8a8f09b61c7c3d3818b075619cc356866f0bde19b440687eb05760b7457c80b50ac2158c2b2842f08b6212427b85e70926289c34f84268e3f2a9c3b78311151e03c42c1871f155524662fc88ca89b71c7c2c18a8f01e22a9c3b784db12321e9c555c5590ab6175c26683e115e1246626d8a8f03162aaa26dcafd1232034c21d847b09b51bee49286fb1035136e553876f046a1ecc18887a70e3a1ea43d6829f051a136c57f8ae70e8d136e37b86ad09b52bfe2c5859110861594231885289b72a9c3b7831109b61e9a48cca8f154e1dbc18887a70b061e5415d818b15fa246405a842f08b62bfc30a80fa95ff160c3ca82bb046a1ecc38e87a90f5a1fac4068af90b22159414f874789ee1d1a57ecaa70ede2a3c2c18795046a1ecc06b8afd06221e9c1b082bb14d219ac33688030fd62034373852f15f12bf6547817915572a9c3b7855b099a2aaa3fec1eb03ce1ff257dc16f01dd2be616e8acd0b192bde1e8842c95eb200c40382f309722bce06983dd08792bc621c843d13da05bc2178aef88a21222576c2c505e5082e15d86750caa197c10583a495af032c21a4a9183a21bc244ec89d13492a3e3a08aa70ede0c542c18795046a1ecc38f871d0f521eb456b88ef0bae1e9c2ad84cd15221ec41f08ad50a9e2a3c21e84390b22034c23d86ed0dee200c35686e7074212424dbc4ab136e0f9256bc3150ab61ed411a87b3099a1ec42788a8f15ad2bae266855a95d3065c065810895cf1174572c5650b19) (ReplayFast.packedGroup 6 0x1a2c0908507001211cc21a42eb94ae0ea4175830b0f4a153c3ee8bb3899a1552175c53307520bac3c9877f104219443fb8bb294af0ea452b83110f860bac3c9818b052a07544ee4a5787520bac3c9877f177607243e1828f03162772175c3a914ae0c2c3d2854f0fba13342aa83a905d616545de42eb85d62ef652b83110bb52ede16b854885d70ea452b83110f86062c18587a5175e1da405d87f50ca61fbc476866f01ee0bac1d34baf869a11d42d48911085a140c1ed4a5787521dfc5db8bbb14ae0d241598bae94af0ea452b4bbb87521dfc29785330bb213143ef4bb989e2109252bc5b50fbd16562cb8595085d108e2118a56926b108c49a432b88460caa09ec42302792aae2118aaa90db108c4364ae588462b920b3c42302cd256621189588b63108c2d8470588461c124e7c423139d235621188d48013108c004400f8846003a4bdc42312f51c9621187248c9b108c326438d88460e32091c4230245004621180108e57108c395438388460e0a1ccc423073122b621188ac9137108c44d48978846225a0b1c42302c51b1e21186c690e7108c439408b8846022a5dbc3a90f861dfc5dac18b053607444ee4baf8a6214cc2d284e703a22e463fd82da956b145c24e823f1722131a529c7970a9e1efa528c50100e529362be82d31241292e0a0814908aa04a2516c1d11569255603d825d12aa00bc0a443d9819e0f6421a493f884624fc007800907f227fa30fc3450c3d26c607b892f092524462168889806210ba43ec42d085e222452643a9936215341d4876d0a961e84266855b06221e5c2aa887d08b616b429985db031616145d480bb122126c643e85ad145a0f8421c8451136128b64a2887d08b60ea42a585330eee1dcc38889a70efa11d44b8c753017605fc488ca510ca60b7243ec54b0a9a0ea4216887d0f421db426685550a9a0ea43b6854b0f4213342ad83110f2e10bc01880b50b5a176c0c589cd046a0f6c20786db174e07541a1878091f702bc16986a090fb16b42a583a910fa1dec1f0830b087a010c59a487d875210bc21680310b5a0f6c1f789b1008e292c1ee840f07a202d429886db03aa21f426684bd0a920f944db868709e219543be857710261dba43ec3a9085e02d42d6855b0aaa25e418385db0ee21dac0c589cd0ede21de1a18ba6904f209c47d464f8c9e0b6a36dc5310a6610bc21680b507a221da1d4c5b501e216b42a680550db60ea45788ba907ba02ec47d897f11910ea602a83a90db614cc52c85d903a224443e4845b0b5a14c45d78ba5136213441ee88c90d0e19fc340863d10ce1aa44ce84af091a0a7414583d314591b6e299842f085a02d41e883e90d0e19544b843a98b5a15341d485330f2e1f040e886db08b611d43ad80bb02fe294a36dc5330db621f42174bb38a6213d44da4bb18bb615525a1c533168608525d7c3f708d62e921d4c1d107512a0605a8a80975b19bc2f78b08975721141d54ba98f4611d43ab43a9875229ca4eec53313ba0eaa2dac52f0a6613121d4c18b053618ec31b86ad0cde0ea42da8492904f209c16f4ba78aee16a2516c47d0902268451684750e612e963b3847308da284a5d1c47508d611c43b14ba1899a23fa5cfc4a30a912e7619f8a4106f6215c10f83b89737071c5634b99831a0a7c1d54b97832e1ca25cac4f11727158428884d29723086c12e4b8f851a2b1a5c6c4f116452d765ae82e2902f205c0fa4a8785362a1a2ffc18b053617fa488c17f12212e2e0e482e297130d5c5034b8783de0bb23cdc2c30f352e165a382ee970707441084b7b81420bca114c30b0451209616380d505e51fe63fc88d2884b074445d8a5c837706ec41284238846109421c482596f620945c0c2d30aee21625bdc3450aee11dc2d48b2f881e10b254ac29516f5209609e83450aee004423785090b511f5659b81d5117506ee0dd8a950f8106ee0dd87db0faa04f43c88b370d7619540ea82d3073e218c3d1830b03f20be41c887c1052a13d43ef851110492a563ea813d0f2206ec3ed800b06222a542eb8b3b0fbd2a5619e8a9510e62cba5bdc4f5104b149c36981fb90ce2cda0ddc49f111e07ec26684c716f62bac1858b7f0f221f043d1829503760b4c2a441bb85a6224c2908825048206f40dd4b7f893e2df6169883096f70c445754b7982b603da5bbc4cf0ab52dd617187ef16e71bcc2fb49b3936623425a2c85f0fe90bd60f782bb16890bb617a853305d92dc632887ef0fee1bcc4714b6f904e03da5b6c6f316d714f435b84ac96d30d545b24a8786c62d92520c307153d28de40388351226278c1ee895a8a4315fc2be8520924f200c41a89ab11cf24bc2de48ab861a239a447c1fb124d1bae2888a408c3f15dc426432b8a06140400842798afe152209ec61f047a002c00388ab06822c7413c842d08e604f4375801084f308f41a082d30016001c1ed840f081a10444858263035e09e40a2832b0a91187e11e800b000e22ac1a0895f0c3e0cbc2bb8a3708e601ec08e80b5019610b41e8840f1216098c0de81d9050e1934543888f0efa1d3c53986350fd6219c4b0488f911e2b62543c7430f821dc42788a8696cf02ec0be888c904b0aec4ee882496cb2b741d24b638ba615c45b0c5a50826169a3cdc36d0f3522de3f5880d116e0b72428c3f110a12d7e23584710f3d2d7605f87169157)))) (q (q (ReplayFast.packedGroup 6 0x1f0425dcad11459096629884bb03a22aa445e865107a21fdc25686db08e210c427380470f7a0334062849d0e660fd40db8a7e825f16cc2a8812f0a6214cc12c89af0ef9109e3068bd484b316cc25985ad03a20962174c23f0e65096614d853305b62d0c4ee86510fde00e4029817b0be61834337820f0a56280c1d28a3505d22f0a097c4bb17a21db438887730ae2174c2d685310a5e14cc39b823506ae276c590834d0ea60614503866b0cda19cc33087eb10ce1ab418e831b05ba0b6c12c80a3022e044c09781a30bd6109c2484b218ae2174c5b185a50a022b924edc53316e61dac16d829513b51cde2b885d317b22dcc1a18b630e6e169225dc8950ae2174c2428b210b9612ec53f4bd98ae214c429982db0ca2276c3fb8295095a1dac2738bd386861692502c753140a1daa5e8c1d10ae2174c2998bd897530c5c5d44a798ae229e25d4ca7717a52b5e23a8ad6924715f41a089228aa316cc2a8830b0ab225e42e9897585d614c429989af0e9d0bf617e8399112d15462d982eb0aa225d458d874292eb25d458d8bd292eb0bac29985d30ae22ea439d874d129a109427385a505d60a6c27a8bd112ea1cf25d4c30d14ed154617585510e8628f61868bc88aa316cc2a88ba917a60c342ac80e9061a24042608a3c9753174c4058ba88aa30b942d985ad0966154444a8bdd05d614bc29987490e8a1d3c4a682db102a2c9a5eec30d0ab52f6e2788766917b14c429988bc975315c4175853317521cea5ecc2db0536276a5ebc057021d2f5614d852a97a70bac39d85b50e9d2ea614d89db129a0b6a2d9c5b3123e0bac5e58ba117522f4a48fc91f0a9615343d04bd38f8615343cb4ba985d62f2c5d4877f03a20a6c2da8bd10fbe22a43b44ba98a9a1db42a681d10b6a0a6c5e88ba90db52f460c289dc979f116c23384170ead2f2e3a8854d0e7d16ce2d98bcb12f303a421e8979179b13341f04bcb85d6251454f468f8cea26022d9c68f101616ca347c68f16ee1a3c2d98bc981d22f242ad45b385d614cc39d87510e86253414d82db0ca21fbc306866f0a5616cc4c04bc992022ab42608b011155248e49186c6963703a41f0843c953f1d442a5874c8d1f176c175830d0e860bac186873b0536253436d89dd08ea2c6a1d4c5d50ae20ea20b3cb9b05b501161818167008a2a7a264c54703fe13243478b00845b08b412e4ba597462e925e2c143028e058404b819c978311c45dac46b00e52c061688b00970b210c5c24b35801e0044549c0090d2d28b62988a2c87b311cc1ec48a3859a228a4e7cb7105b521e62be82cd0a91160e5e2877a808f010c023843c8753160c43c42eb85d60ea42ac45b18b62273a529c2b31099155e2678556940b11bc39bc5010ef10ea61d48737140a2a4c52985d7123d2a4e1758aeb17691cde59a8bb505d61cdc50285d70a5e25141f08439087a11ec2e480eb049213c434c8a9308b62442502c18b166a14c4297853309e22acc59184d3053e0a3437c86f30dee107c33a865505b21adc35683a705b6281458384ab0926071c1e1815f158d1cde5da82eb07521cda59acbb505d60ea459a8bc10ba62bac21f4bc18f4a153c57587dc966b2ed417583a90e6e174c59a85d70f812cd61d482eb176a1cdc2e989450fb60f8421c85c9049210f4075801312220054069847b0fa61f2439885310316124c35886a70cea195416c886701ee03ec59b80b50176014458c84310ece2e941e8894f095e08d40e388cf140226e41368ac68e6f1cdc59a4bb597822ed25e3c5b50efd2ed65da85d30bae1f04561877c93870a6c4e14bb587521dfc3ef8bb513252f0e2a885e893cf0a544dc45fd93ce17f221fc7db0a9e1e8a175c43f01e22f0c1754bc58a9e1db2175c43f0aaa0bac267497188e21ef2175cbc1087e0bac2998bc50efa15c443e847508b625c25e2c4b30a6601545e2818902f2074416d8b430ca60a2c34186098c1223225e2c0550a66074416d8b430ca60a7414588ed0d061ab407d88c9092605743044bc386162efa5e0c5310a6626ba4edc6510fde1834337852b13b60e92500c18b14020e9a5dfc555177b13341f080ef81de10f25c6c571069a21325b9c1d503a21daa45cc8b90925295e2d1847b08b6124221fc2eb0bae174c2988533087e1f044d7c4f116461be432a82dd0d4702d458f443f887e062c52b830b05d6174c29989af0bde1fbc16e80b516e62efc5c686f90dee1ab433a86a3083a2b2c24846a3851a0a7c0c583a914d228145de44278d46109a57dcafb08712efe29784f111b12dce29989af0fde0b6c0de82dd016e02ec05e818b0a5e1e743cc87190eae13c440f81c711b22c8c3c085e1050e0a7c14686ed0df20e8c3308675029a0e9c11a83550afa04f41a08a610d4201dc12e8267047e14145a983d8935f14bc5b9443f8316295c18582eb0ba60ea429987a30e621f243e9854f177e0b7416d80b5017a02dc4d781c7086217ac22d83d10cf612541ef843e977f194c3f786ad0cde29a45cc83ab051a2ef62f686a309261254222842694af0bac2eb85d30a5e14cc52b8771177713143e04a5785d6175c07883170ba614bc2998bb50eee1dcc388877d031613c446c8b23050e0a7c14a828d0dda1be43b586610cea19541d382dd05b60d5405a80bd01761ba40e38ac7029a08d4166857d027a253c1a08a610666) (q (ReplayFast.packedGroup 6 0x10bc2f0846b0c22036c0a580408d1f0e8c2f487a9123117e627a87ca8b5f107c20e85be8a270d144ed40df85462d42000c0010ee2037c289458d89e216242fc8a7a8a2728ac3cb8ad30f81137e40a87f4895310bc19cc3e1087210f40b78aee8383031458140df80021dc4515879703820d541b687a70aee037c05a80c5019a1a641698b7d16fe06e43df8339097217041ee843881bf1dc4217843108d611c43de8b8109521a6406f8489127912a61e88033005a17742858784838300043b88a2b0f2e070405a80c5019a1a6426f8b7f0f7e144c25441c180021dc451587970382137e3d3856d049e100e3258aa8849f200c41a88e70dcd0706217846b08e21ef45158797049e192c5c082bb10421e1421881c10f7e250c16a84030d31093e2188a2b0f2e200c28986e70f7e034c4a18b7f08760b54244869902ca009c0834041891210ea000ca2b00021db41b180410efa093c2d78752849f000402080cb0efa1584515876d085e116c05380958dda1632000c04114560004127836314560104000824f15ba281c04a8766849f1c643cc879d0f46093c3ab4095874a2b841d34001819604ac0208a2b01e210bc22d809506aa0d8c1ae836706ca2ea43d18b530ac216342bf86f90cea19540008341047e0cc415c881c80031e743cc87190f022b9c410800116ba0b8a04ac0cb085e11b423980411456025434784df046a15b4053866b1421137e0658431008e2f1c1a0813d079601dc0048033160208fc132825d09be0a1c04485490912237c462468f85761a3c335866d014e1fac2b088210f211a3e4bb83a5074e2b843c8409588b61e8c307868f0df1010651580950eda22a40208752824f0cc409383368cbb103c284465b8ada239c241451390062b6c4978b86814f0d8c49340959456025415d8363131220a40208513014d01061b18185074e19ac33688030fd626ac3fa80d3016a10ec217843108a212240428165020e009c020451391521d543b28b7f0a26031406686948a272dfc2178431123e2e8c16a8695080700b401985dc812b22a43ab81850f3a1e6438c801d0d7602545d481d108061e8414d83ab111a19b405a87eb085e0b6c5af82b91095100e0e88577092e12bc44883d116be10c406280cd11f6216435040958e321e7445487570f32007436e8185074e19b433987eb05120a6c32d847d090214ac28785130a5a1a342f4840300a6025232dc1d1118116be0c28467179d07060e08bd28953192c3f44169907612a42dd412782d2049a0e0c1c10b5e14e447245af8a2226940e088330fcd070632d87010cba182c0f785af1349029e11a856d04161c1c2dd856d06c60aec4c48a11117a262c287866b0382073c4018661078e0bb4241831d0636029c4be4bd985aa047c59f800e97a72504288865b0e0216fa5e8c1ef12d92d165a283a6918b0ae44624bc781862f1a5e7c8110c1d0bb601d803d05d92f2601683da978f0b54071881693b704844ed4bc384e607ca56dc803106a2b6a5d4c36306ba1e525c8cb1d006610c2568c30d17922b425aec2bf058203025a1c8130f6a04f45c5879296432f342ad4b03819a1a6254ac511152914d629c853517212c062bf842291830e9c335866d106a1fac46082da95a30c345bb4a2b861a2f2458d49bf8e2e2c9a4bac29b156525c618689169287212c217888588d625c2127c91b0df2007633a8655049d00060e4828f137e06341d1863f00021be4442400180021954323801d05c5247e4258ba3085d1d1e08e8a2a849f093c144c91f05821d1a127c28912860e9c4ba83aa803b00741274aaf853217a2556cb0112012a7e57e816294a70f441f2425983b2089c15182ab011507c62f0862d03e1063e0c782588b5f14d42d784b6946b15dc5e949cd939a08d213ec2cd06620be40d8c27d036128b62888bd49457063c0a049dd830a26fa4edc46f028526fe14783aa935f0d3452944998cc21b7c18e831f09320d64515823692eb0a644de494382ea06042f4491f968e24665ae82da80f311dc03c8148917b284442f88d29157030c064801282ab0a3c4df411b82aa046a425c573155d205e08f80b28ff703a44808aad07991b6e23885b48c471e441a387668b6b002400886da8abb00f440b455192220f32298c1ff155514be2bc8942897713ec0358252845707fc555822a875b15f453042eb8336064c045412f825e14bc1d682eb0f5e15421d6c2eb075a29642da43ad8aba1ebc2ac82eb06220c1c39d873f075a12ec3a743ad8aba225417583110e760c1c39f894d0a6203bc25f8a79075a212c27387fb155116ce31184ac8abb0bac2a8c5510ab114be09782eb0bae14bc54f8b1b123d14be09782eb0bae15442ec855b099a16cc2ae88ab0aba14bc2a68bc6915703a421e8b0311560bfc58083b30211157617587510aba1cea300c431004e2c72297c52f179e1db4278860114591cde07488988b670bac3ef874f0a9a2f243d1455d945a13c448c455186260c1c5e5453382e20e6a21fc357046904be2a885b305d604bc2ae85b5062a156429885330ba626bc21f45b58e7e153c3a6455d825e13342a885b30b6a1cdc18a855c8e6f16d45df46db801e1aba2dac4cd0ba623fc4ba458386be0a341d24259832a022a097c5510b6604bc2c182590b6a10fa12cc4cf112904be2d98551025e2ea43b8879704b2) (ReplayFast.packedGroup 6 0x4f434b40a78bca1c5c0e282da813f246c05d8952809b2dfc0bb401d803a03c402683630b5a052c1858af107c22f34023809f094208d42b6812f103619ac41a80a70b760d942868475165616d2250c4a103160d945bf8577025e0d9a1b2c79d0f321c641b2875686cf0e9c500866b0ce611ec40186ad0876231424a854908b6010a1b1c01d009a027c1b1818b0ee61c443bb83650ea6229c25080b513990d96097818b0176244c1d28a01130a075c358870708fa14e438b87e3105216ea1b1c01d009a229454088a686bb072443a41cb83a2272c4ea409f809a00741ae809f046905de41882d50799027e1b180f10b5a05dc0a5830b01de0f845bf84a10eae0d8c180878103161c643cc879d06ca0d9c26181bd03ae071c0e583ab17320a1c4de86930bca2d7c04f8550839702ec336866f0fd617bc0e5868e898702ec43a82e300a2194c32886ad0fee124c3f189e113410c0614a873482ef0d941b183550b5a12840bb83008943011c2bb8475175e1282180c8a50aee1db43b582cd16660d0c4af883106660f8426185c1060217ec07688d70085229614d805503160eac400866f0dd217bc05d8b0882ef011c2bb824d02ee11d4250c3450b6a16a42168b7d094219720bbc1d5052a2d9c3a9870d0eba1d843ab8055114a29cc166828f0eca18d448f81770fd602d44b5428f839a0a3a45fc95d02811c9e2a687268c272b245a380b712d5013600e804d0c261df407885ad073e22fc2d6839f0616245a437c17d01762d1237dc1e512dd184e561801c8b6b21bc2174095819e0522026c01d012a03c42d6839f009a03bc2da86fb0ed901362b0801d0b5a16d44938b3307c225143bb87110ee6206c309866d009a1fac40689bf15f1249e2da801d124e071c0eb892e8c2704bc309403f807e00e41f3492f86ca0d9c2b0812f09e22e5446586ed0df21bcc41a86550d6e27dc48c892f158e1cb44a28710925f0a7c559492789e2232c5b689ce922705f405d89c48cb720d4401865a851f0a3c40046138316184a45fc6fb01dd21be2168911018e0f2a37dcbcd1761184e37d892f0c251b9620883db081e0982362c03307951b0642f88628b7f03345eb401d873e16b4020801c8b6b07444374041825e000200ec5b50e9e007439d88bd0b7e16b439f83630e921d1438486c108ea1ce40c28a070cae19ac33688030fd6010437346c186c604bc217842d122202d41e883db124e22fc1fd85690ad6071c34686770c5e1b922dfc8bd0e7e0d8c45e873f0b5a2bc41ee851112261b14360865f0e021b9c49785be917b16b4185814a8b6b00742da873f012b158445e80a708b6025245ec561025e10bc05a89268b6b1cec4a28b950e9900764ba874f003a2a1c39f401d841225344d988bd0e820b3400e847108d6212c2da401d8412253445e87410aee0a6c00e8739068a16a4273852d0dba1b4c32a8ac4803b0a6c3a487450e12061400e83ab0dba27fc2968a1f0e7926ce3a487450e121d344d984750e72007436e8a2c936708244a6829b152a22f44d9873d0e82287e273887690df158426284f10a7a21bc4654a1b818e033c35749758ac225d2059c0b3142711cc508c46d11c9281602d8b1c93ff13d453249db81d21d3a4d5c17d105e287c1d549a5801200444ff499f94c21a5a0a7c14f13f201f629c82f080531774014807c93170d141a18754804b0fbc01248a58526229200bc039002d16be2a78bd082d316bc0b4424f825e093a053c12f014d0096042802484570c0c1154657825e195a1b9c373131501f61f8807c802f023c00b47d9879228ba12cc13d0fb1002e0058258902f0b5440b42fd86120bf24c4c413140911de1a684768d270d0c34948e58682239239bc3050e6d010e0218b388dcf04bc37345958b2a0aca208c411179125de02e822685830b0416e4973808603b40454181853e06041d542c5858a0bc24a4c3150e99249e1b189270fe91f9e5798912874b19d432a83a5074e0a7c14687e6928713c42b084d28f3f140c3cf493d869a16aa493c24f0c9505de0bb8a1a92330f0c1e484aa91f713dc42448e795fa2d3450948e597b215fc0074187830e014447048df852a2a0a454c3f70afe2522452c1cd09ea26ca393c803106a1e6c39385ba8167047c5e280b28bf703ac21d4017802e17ea42cc5a70aee25ca41fc5030f7920a6287868c8f9b2cdc3df47a98aee2292304c99f0c111cd60ea8b668e4b21644f346938a0208fc12f4229899a07fc114447788ee184628185a889fb15ac23e85bc84170ff420084b0800328ac00087a50f8618443d4877f0fae1f3439a82bb09fa1be433a8655041629a43fa881f06aa0d7c1ab80b50f261ed43498769030a20a2349c13d068210c4217840d08da1c940398691047e009c197813b1552043c18a877e89fb184400087df0d26119c3b480010c22032c56586930fbd106640f84fd0831184651580010c221dfc3d287c3053622a441f876891830d5c5b246e58dca0a3414f81f314d60e8a372c3a50cd619c4401860d0dca2f0c29547e18fc2216633687eb1067075443148298cea19541d58289155d1f9e0ba868e80fb14041a1823f0bba097c155807c8f53176c4774001800223bc3d485da8f97059424447a98002184618a814b964210e421e816f09120fbc06dc46b149d010606988630fea068405a80b9017e))) (q (ReplayFast.packedGroup 6 0x18b4318863f010608dc2c387c10ace28c22c3c475109a16ac195c575065508163b8812f016a1c843db8205019604f43a187a7057a0b7c3258651106a17cc3fb899d13c2161c23a85070ada170c279852316b616e22e1caf70961161e1fe87c0840b04bc068830d0f2e0aec1028217912a00020d5c089005e02d40de831504420c2c10b87970fca19443fb855103561d6a2a8c02f037a031c34c81d9035e06b43c284f5166e12c43df83d1098e10b42a48bb308ea170c2ed41ab816a1e5c3f286530d5a1d0c09580d1015605fc4968492811306f404480b50355141e2cb8b3c83572bac3df819d0ff21f020ceca77029504a605680af06c902263b8802f037a07740ef8aff035606bc0d68507019604f42a4855f0aa215cc2ba832b08ea1ef403d8263011204a40ce81448aa31e9c15e8bba898b159c2624507816a03442a4812f0abe0d7c5ba87c089472dac17043fd89e22dc21afc571000108163e084f1139d061e2bf812682fb0a4c39a4157819e031c34c40eb87fa0fa2059c0c70165029e0fc800a812300742ec878480b315dc2ba812880870e441bd87df003a1f0200fc15d0dcd00562d680a7002a15c42e98043135e1d4c0be8059068608d405d82bd003d01662e9857116c616942d3850108d61de2021c0150ba61a742c38014803f0b7432987ef0d5a19bc40d83551171005600a877d003e08d42b385f70df219d446786550e221dcc3bb82bd10260b6c05e80b7038e17941028b99171d007e02183910afa00543be87110ee61ddc38980a7031613c402c87530176119c2a885911092007c37c4059859a04f41a0894f0b6a11cc49f4043802a1df43b687110ee61ddc278891306be260a00ac043046a0af4136830b0ab2156c5e6843d0872034c075847b0b92092402c87d30f921cc4009818b1402061c00a849306b20d6c0ab86b080b30c2c2ac855b179a10e42e4824908f610f40758235014e0e7c078856700b2062c3d5845b08ce244434a4059861615642ad8bcd08721724124843d008e16d422d866b016a2e442188b1d0822009c048813f00b20bdc4b48227054625ca021c26d014e0c2c1c88249059a242445188790086128c4a7885081670d0416a80b2830f0a7c0c344a1868201dc01a8507047e0972136c26d046a21d40c584a1016a02f4217845b0bf61e8c1ab880501a6211c21d45fb825e159c44186ed0df2200c1e386750caa1bbc1d388cf07560b6c1ab83590f3a0a7c5cd44a1831604bc16e864b0fde200c33786ef074e233c1ab87990f3a12843d144e18fea1d5a136c0f1014e13840c5857d01e203bc1f0888f04da1e8c3b38367817617ea136c12f04da17ec05d875d0e1a1d84278835f06cd17ee3fa80ed8ca623b407644e183fe011c09e85b508e628442368341177e154c07783cd07c2076c0048077156911062ad847b179a10e2136c4ed0ead07fe5de855a82cf19bc33985ef01db1ab44d8409180ee0c2c0b380910bf6121c076888b05fe07fc1f0844082cf0b444b141578caa059a048c0870556138200fc26d0176195431582e305ba21843ba82bf003e02440ab8ac68e4b2dbc3fa44a1902619ac4e387ef08c611742504445816a290a12ac0bb0fe9029e05382550ba61114392879109db13c4589425584aa029c2ac830b0ea61dac0be84ed0efa15c414a89e70ce2183436544ed84aa156418584ed0ed51fe617186510fee2c3a335c883102a204a12ac2550cd61df42e9839f01e20c5c2ac46cb8d96297a335c0a704aa1d4c3b584f9135619b440684670b21095612a858781e22ef444a4255814e062c22282550f22279c33786730bde1ab405d89b084ab119c12a878108ce09543c587870e2a0aec05d886f05ba22dc3f7866d0de6235a222c7670eba1c343b080190ea901f61d3866b0cda200c4068b2300fa162a053c0a7088a1fe42c3876a8ff3174c34ec30b0ab113ee0ea87f9166d1116222879109e211143c880a70ed60c2c2ad876b099a1e3c24b8bcd0616156421c843d163e172407580cf04921a12276c7110ee61ddc00c44458d3a04ac27c89e709da13ec3e987c90ce61ab4222472593ce1f1c2fc469d852a29944f344458316124c24a84450bce1a7423442ef8d1a159417740a7814e15c42e9847510f9161e2e9861f046a075446288d2814f161c3d187810f3a1c643cc80198316279c27c82950cda212446c80190fd6118c22e85390ac61a3416e80b7014d161e0c587250f220aec48b83a7100a19b406987eb101a244c21d8af90b0e211a48bc7250f221e2c3c3871509e20d7e1af866d0fd620343fa8863108617dc2c880bd016e071c2b284630fe10d7e1b0835f1732235c37c86550fea218c05e8b9a92271fac40687f5159a164246bc9b917321a7a462c7ef0cde279a12ac9e704aa19b2452c1d511a120161d388050dcd1c760eb871c834f069c0d084ac9143051c04b8142908f11ec42383a68aa315441d34453868a0e44166845290eb0aec15e879490230e4417c451f9022162a0cec09b0339138e1ab87a288a717342d3845316c2169426e88288503138c140851e90631b54294482987f2003c4d24735839a083a2fdc19d1495154645b866c89431bcc475424b82a22de202cc007114225cc15580590842102c1f8824a85930b2411888c286cb15fc59f4363828e050c03d8075153d071609e878082ef) (q (ReplayFast.packedGroup 6 0xf6e3bd839983a2133a1c6c34d10590a0614d88f684830c24397805b00ba1a5c1cc824883f304dc1104177860e16c2061c0c3019205da0fbc4f9159d052e2ec85d3000100c601887b1057a02d40fb87bf03f20b7432586530fde198441a88ed0d061bcc0a585d714b20f844f6414b8e9a0af409787dd0ada06ac15a86090ef60c440a585f70fb507e601887b103ee1efc05a80cb11fa1d942ec81f90fb507de05a801d0fba07dc065876510261fbc3378a0716360d5c3d041f988ce19aa0fbc74d13761e620aacb490f5502b63df87ab175a20ba018c1f90f4202b43c781550fb607dc3a687d10f8a1cb400c87bf060e2264055824100621a5a120c30706f609245bb41f9815a1e3c0aa87db09f207dc3a680b50fa21f1439687f5003209043f787bf0eca1bcc06780c7067a232c2c586970fba211c16985d7050105560fb874d015a1e3c05a837d0f7e062c0aa87aa83ef02b43c780b501960314066876503f21e8412087db03ee1dec0e482e30fde19bc1be89dd0f7d0df62bb833f0bb2169a0fbc31503ed090626f871283ef1e8415d8697025e1cbc53b8001067e0df40fb41f9819a031434b80cb0eca02d4120877b061207e2120c29303920b8c3f7866f0de61c4c3ed880b0bb223dc3df41f985a604bc0fc8811148200020fbc78f0eca1cbc0fb893503260eec2ec87db0e2627ac37c41f785a60edc175819303ee0904454851d05090df61be887305d60abc21683db080e104449840ad91161d940978031015a034415687db08ce1a5c05a84f10b221be432a82e30fea07441c642ad849a0c641a187cd10b102b600680ac806300c42164129855a1efa056c88b0eca02d4062874d015a1efc09487db08ce0ab63d588b70cda20ba094c2d5068615dc0948b9e815b222c3b280ab015a0b541268319016a0cec15687dd0c521f6c2ec88588c53246c37c86550fea1e841bd83070c51222e06780c702ed091e09e83470e5e284c239846d0d2e2cd403b824690df0c3c0cd470580ea01dc03d88730d2e1fec53042f38e0a088411d813904c503e651382bb025e2d5407c82f3017a02dc3fe4861857a0c7a42ac56508ba1622025c293009521362b68854908f159c2b087b107021f7241fc3bf07760e1449a481586120b3c0fc897705f91a2618e86890b15025603b8094900b13c426747ff868208840a247fb8b0215fc59a438d8ef60e343d047cd8bb216ec00047ab803a00543ee4799802a1d321d6c13d06820e44166894f075a2d3c549477589e212aa096c53d025e04b4000453d89ea14f44da86bb0c7a072454587428a7b13d40e4853d0eea273c3e0477585261d0c0e489910a7a1d0c0e482df016a06bc21a83d10a150b0605b82c0890b04bc21c84850001115e22b890e8e6b038c21e471388ce2ae20cdc3bf0772066c439470f8ada0c744618113022a22d21b1c1091609051e090814706c601dc38d45bb8ae222ba0d0c1ab00420db4241879b118616ec05081a109b106b657f81ad0d891bbe43a82da8db715e452246cb89721e121fcc3f90022002400783cb08590ffe27f825307fe12c232dc0f1002a17ee1a9877e839701540e545bd8aea15cc219870f00120f6a2d9c2db05c60af405d87a7068a1d6a267c9cf0a6a14f42d94213853a084a1fec04107c22bc2121c36d0cb507862b68a28833f0c3407488a2825b07441048ad10f2e0aec0cf80b503c2225426788bb0259078658e8005000e078418687fa83c307443e0843107a22b6435d865515521e5a0cfc2e503a21f941f186510fde1efc3fb86f303c204b60e885710ba621f4442884b0a5e145c2e5812d08622c741e88005000e12c416b84e706461692096c1d1085623bc3b8812f090a121c39087bb0f6e156421684311016155422d80b50196040406680c50f2e133c3f2875b087a1a6415d84bf0c96194c32884bd033e293440186610bea19143d3836907fa1f042b88a79110a0d541cd824309ca139c25c85350f0a283418e89970ffe04b412944c5857a131207dc051031203ea25cc501107d0f8e3f486510fee17cc0e884970972236c1f184ae8b730a741458852850315f419882810b99161e0c586ca8aa304f439e44c386de169a0acc371063a05642de436f88d61b6a1a9c69d177d0c9615e881e848f08fc091826284430d04382823b16b102ce09e80b3019e1a6210bc475127907763c28a0d139106be05d84750eb506a6192827f048d06760ce8089025e00bc0de81dd15fe06bc2d68001035106be0ce802f03be06bc0d687c314fe02d40de87c107fa0b8a102c0d3087906a605a80d105c60d343f787c10de6255a0cec1a9033a07643c280b5037a0b8c32887f7099a1f320d4c19d001a00bc097808903b2081406880b5037a06a417186510fee1542102c0cb042e0d4a0cec0b5037a0b8c32887ef0fee1bcc0ce81e18f8213c4471419d811200bc34c81e106861e9c0de820504420672102c555016a0b8c3258835018e1d6c0628743025e1c843db899313ea05fc26141e1805e07820d5c36f063609c42dd4089811200bc05a81bd03561dc40ee81df15fe06b410284cf0aa612cc2c380d1061a1e5c3f483fd0f820cac238846b10961ef2195c5ab0656169a2c3c19f049a1dc405a87210f76032c09e8743062e1e9c02a82e5057a0b7c32586510cc217cc3fb899d0422278414e828b03ea) (ReplayFast.packedGroup 6 0x48c28b8257023a16d2397c20900291cb61818b9c8e530174086472787061282371c25f0dc51c6e3cd848303e603544fd46e3859e1522363c19f12010e6e1a2882c82eb0d6c0ba83a684ff09fc1cd46c581160cca304c33f0c110ec618783b1154e14c234bc4fb04690f8618883e083f707ec35f464d83920a4c4c88b8a8c43125453a88c887cf01441f3460f8ab62f3421e4127801a08f409e812689bf02ec26f891a856f093415b4047808e20fa061c047018507e602381f882ef011c0bb4609808e21ba179c04705e516d602387fe828f011c0a34221808e08820d6c0470359063e023818e8b63011c3624587808e16d21d4c0470751130602384c08aaf011c49142eb808e0baa115c047045514c602389348a5f011c555452b808e21b228ec04712b10f6e02383da8a37011c38d4517808e19321e5c04707950f3e02383ce87e7011c1f943f5808e0fd2091c04702450fb602383ec8707011c1c14505808e22b2259c04711351286023889684f7011c13d4061808e01820b1c04702c50c1602386c68117011c4394033808e022a013c047019e00cc01382b70c9a1282084caad01d20c1408441c58f2a07143ab40dd80760372247c48113f2123a1fcc0bb14f90d7602383f9002603c41e5801d0d220d7423a80d108610fe6023801d0d2203c41e783ed07960fcc1fa83cd08620fe405a845b0cd6188443c83fc86bb011c07885850ba6141434c801509661b8c0688b8d00aa062c1ae86848a0b011c2e988870b760fb41fa83490a1112ce02383f5016a02ec5d286e287fb2bec21e404d89660ff200cc04d003113e65d9801889d71c9c00c44db96560062266c9090031132e5758018845308a400c44c996fe0062263c84b00311306298801885d30ba400c44bf8992006225ec52f003108ae1158018895328f400c449f9742006224ec88f003111864a28018885712cc26d43e194de0062101c20300310f6e46a8018875b1ccc00c43398f12006217ec92100310806100801885c3130400c42898a36006213ec5170031097e24f801884b712fc00c4247899a0062103c4b3040d0906265801883ef131c00c41e3897a00620d8c49d0031067e25983e0833704ec1974155817a298a0a5c5d914b104a62c387c71371030e187833f03360eec1578872806322045b882e0803300c422d812f0fa21f14397872d00321d34061877b025205543d0830d02961f6c0fb878f03621efc000829b0afa0e44331827d033e0d043b2414b818604bc00c874d029605543d0830d0aad0556061815505fa1f6a0cfc4eb09ee0a0433687eb101a0a24230415580321d34094812f02aa00042be80c30ef61efc14d803108b6052c23a87650502061433886730c1a1ab42958a9d0921055615d80190e9a0c4c05680190e9a00c422d87db02aa1fbc379860f0f5e1f720aac0190e9a0b7405a87af095104a6061877b00321d34018845b025e1f1439687b1057a04a43ed88830ace19ac37686f91006198441a86750caa208416d815503421f740cf87af0f7d067e1ab898082ab00643a68b1b0f4104a63d880190e9a04bc0a5812911fa1efa094c0c30ef60a6c09488c10f4104a609780190e9a052c40540f98ada0682061c0c30fb600643a6812f01f2000418a8a76824b207c0ea84f512c903e600c874d061e030c05687da81ef10ac08740c3806200643a6845b01861ec433580b511060c5437b86ad140a03e2061c0c301ee00c422d878f09f2164437a860d00321d3409285f90f7d0496018846d062a1ebc0928ae902de122207bc03108b61e3c27c85910df219d400c874d0eca03dc3d78338824b0f8421c40f78f7e2c5c47b40c3818603dc00c8948818704bc00c874d018600042be87bf0062116c3e887c50e5e1cb4120805b00ba1e8445684f10b22198c37c8125053e0a3433a86550eca29a43474125868204f44cf40f7818604bc00c874d000200c422d84f10b221be437b86550d5a03dc16e80b501f3299c24a40f78576067c3d040c38b0a00643a680f7018606f440240c385520cec18780310e5e099c061825f082a11e411d87fb08aa0bac0f18729040e25dc43940f7867600643a685850062104c07b80c310a21412061c2a90676065c5cb80c307b622fa07bc03108261cbc12d81db03b21414092869711ca2142056c12f0296156200cc5b1003200c422d80ad0c121f6c2eb87dd0c1e1bdc356803108b60f844ad848c815b0064018845b0bb2175c3ed87dd116e19ac30786150f621be432a87f50f420c1c1bd889901a603dc0bf876508e60cf402287fb04f900662ac803108b602b43ed80190eca02ec0bf8129116e0c4430a88f90ef5006601880ad0fb61564239801906221dec22d81f70f1e091c37c82d90dda200c02a83e1060e1e843e887c5087a034c07c401981e21f443e2872d0f7e006400e87ab02aa1e3c3ee82090cda0c5c28e83ad0f61182605d8608815b00c43048559015a0c443bd80310e57116c382c17f092a28fc4ca462986922ca2056c03108ea1d9405d80ac8c1311d43b245b18f7e062c018845b0f560a6c5d541298062116c05d8128848f116c44185910f62139c123451d8ace1fac40682c1170a234a203c4f903aa133a1edc13d0e5e1c1217ec4f107b500c6018842e83630c4c520889906f60b34395833b036203840cb88dc8483017412082d105f9))))) (q (q (q (ReplayFast.packedGroup 6 0x10f421c81f9890a16e20e7c9930ed2061424f84610ea20d9c3d241cb8bf213d436e86d30caa219c41988a508c21e92091c595175d02ae4c980ab024617e43c98343069a1ed43b489d510be0a02091c1d10dba1b4c33a865510ce0a04469812513161ed2055c595132604bc14d80ab0ea21f3422d84750ed206145d540ab83a20a6c2ff8b670396167c23d87690f6a1e4c05580b080e7073c05e87e4805f034c37340278be22aa2011c13d00460fc41fb88e50d2208fc03b81230b6200bc2184023867617ec399802703f2008c0398581024216d403a80770a361b12011c13d00f6051408f811d0d2200bc4aa802304ce08ec205809d0065009e2fd8733027a0cec12c822105e6047c090869100e6140c01345fb88e611b4039404d856601342d245ed8f86264c15986291782169a0e9c1d3133517a609789068427013c109451d870624ec28e45e781aa1162234c727059e0b443484379916620e44d6427584ea06aa08ac115022e12d21adc469061e1a6a182c2bb025e216c5c14177868e05da08cc5671031023e2be83048037074429a89d5057a192c32886610be619143fb890304a2094c53d83ff003608bc00b808f06b60de408c831c8bbf119c32741438b0204840a145b981ce12222cfc1c90526267431b86d513d1165e05d864c8abb26744c788c88a8714043cf45158d5a1242177c01d05360a5400a87928003000417744eb80021572264c0010b7112e6000870e896b00043f843a580020e9224cc0010d1d005e000801688b300043ec445780021262228c0010c39107e0008b26883b0004592441b8002269a1f7c00116190fae00088ea874f000456a43a380021ff21cdc0010d3d046e000811a8733000450e438f8002282a1c2c00110a50de600089d0866b00041f5430f8002177a180c0010bcd0ba60008676855700042f6427780020e8a041c001010509b60008864842f000434641f1800217a20f0c0010669077e00087f2835700041bc40d1825603420c3c3bb077e0e1428b416788a210b20acc5a70b560cac2b9865c81f3153407c41518ace1a220a7c56d0355051e2b68158826305440a7412d807a07c2081c30f020501662c2805881db15340f040db8a9a2132023c303008d02ae2368458800303b43a4800101b60c1c076874901561ddc20d88c901561ddc0e8879d01da1d24343867f0caa219c3f480b5017610c43b083d1114e2b643e940db81da1d2405587770836156406d87d309e223244d18a2081db03b409680ad0fa503b607687d3025b02ac151877681db0c4c3dd801d0fae02ac3bb841f0ba60a6c5ea86dd0cea195447b89d50ec2187c11a40ab8156091c07687d300b20c54096874880b32c4442b8058825b082418887bb003a00543eb40ed84121614076831506220c2c3a487bb003a09b43eb40ed8156132a000c7bb0002005414d8b490f8e280a055c0ab025e107c20d84f1092e2a6a055c0ed0d4a201c0978497015503b63e980db083a12344fe845b025a03b415e82350f520df43b081850f7504b620e848d08b6106c329868314a610b2076c41d091a27f406d845b01da1d8409882dc81db107420f812f0f521eb4192878b135e085c2b684e7148d036e2ec85d3000102ae20d841f0969026e3d989d50ef9022628082e88053091c151877e800300a400e812f000201642c285db005617ea031c3ef149d0166014801d025e00043a88059003a062c4e1865a80b300a400e87df00b204bc00087510316026c3b480bb0b2a02241808b1900c60d7458e80ab087611ec2ff84930efe1ac423086550fea1e92059c0af1639018e05d818b1222116c238846b0b36167c03984c705720b7432987ef0bea19bc09a82811372018c3bf828703b6099a04dc029003a1f7c02c812f00021d4423a809b085d02c61c6847714a1026e00e87df016a165c06780c70d22022600e818b09921b8c11a87a506ae059c1d34059825e00040cf8b3315e101365b085a70a022ed2015c2a30fbd00a601487c1054600a42ed87710d3a013427c40298f8604bc00080290a86157c2bb823500560c9429e864b0ca21dc43fb8b37048e132c18580950f2d00ae0978001005215dc11a80890aea1e141a6805880531f0c0978001005208d415e856d011211d44538587016a0b74325802b146e1b8a044c75b0e8605fc05d82bd05ba194c47686ad13621d0a015c56d0f2e0db412740298b0a04bc000802908ea0d1401585870f0a06ec0968770805300a43ad808901331e14365850301b500a6014878507361d6c044c12f00021d0c0bf80bb03aa03b4171402986860e340144059825e00043c2802b08ea1b2c1c68a0f00f610bc04480c711e2242c13b8059013205140588457087502663e581610875016602c803301360512015c4750b0a02cc5d38147097100a643b847108d6221436c80290d26098c0ce802b163900a6097800110ee11ac23886d9110a116c3a1875b02fe02ec01480991352194a04cc57705be1f9415c8797024e0cc40c38515071e00140d0803303be02642ee4029837a07442ee877101321b840148430812b0db427540278e6602540c882f3004e10ca151c4f10731048e19d812304b9068615582a30065040e17581fd020621c20b1c2bd0ace04bc441866b0c9e1bb44018661106a06820a1c8a102c6050a373c8030dcd1d3612280328e67) (q (ReplayFast.packedGroup 6 0xd04000414388de050a027c04f05210d261be8234847708ec00042c3885a208c48883ca8187030c304401f82be007a12ec25d00010ace2b48a2480cb15cc1b782b3000213d42b8875106921ce40b4873f0aee1d041b6874b07f62f2c2af87090e8a05d4161873b039a01942e1434985660e7c0ab42c386f20f82159c74b0a0615cc1b788f482d3052c0b44297869218a426141698e8605d400e82b30ea205a439d82970536061414086710ce618343568bd50a5a14342738a570b950a5e14d801d05661d443a2873908a62e343a08001003713d400d41758ba617643a8801d0e8505a6185816914ee1d420b4c30b003a21ec3a1414f85262a0a0a3c3830771019616186b30d76198441a8647063a051c0a78065022e05a414b8252820705d408142e389e221020d1c083070a190422f81170ade04cc31286270cc21fbc43082e3034608da137c52d04de14920b1c3db11a6058c22e83cc87b70aec2ef43cd8fde1bcc325866110060aec2b0836d11061fb4241846302350ec60088009001e0f32141c28311a50ea62a78af4874b090c11a43a3892e27c44f1438f802a1cea1bac3ed07e611e21b3c2c306da230a1b1c57d0a0a17420bbc17702ad0cee2a68375071e0e8c57642138bae296407741df867600020e9c2e70426074c0ef4085810a064e5988488810b02140c9816f06c50d8651b86d086b3139c27a8351946a00021a7c467030a21220b3c311092e13c43f686f30d6e12ac1e8819f0c1e10e40b7816709110c261a487d5000103e61a48000812f025c3b385d91471025e18c8585012e0d4407c822d8ed2175c51c40f9849a13c415e875d0e1a255c37686f90dea200c33088350caa183429288d305ba144407c84610ead025e27887ed0dea183437c86550dda20d433088030ace0af43ae870d080e234c16e8001037a025c3b480f90a4a1d5c2888460812f0aa418885d706120ee41aa84b30636025c116430987760efc1c5853085ff169c3148ba284330c0c1d482190a561da210cc05d06060ea43a882f70f6a0e7c05d85d90bda039410c42f78bb21cb2179c0bb151106360bd818d04ed0bbe14b852c837713d43e74157800206ec0ab41cf89ea073a0ddc34b068a1e9c23a81d509ea0c9432887f70b85055e0ab81bb0bb211d42d585bd113d06ee0ab84750bb216ac44f85730aea06ec59780108377031c06783ed0a11055e00088a702ae032c23a85850a0e13d429e8b3b0ee2091c0dd84db0f4e143419289e50a49073e0ea84b0812b15b404a40c3839e030a168c4d709a90b3e3f4844514f5060632a8675074a06042c1836109310b2628980c90a350b1e13e85d0855f18bc0f842a7895628cc24b8428853303e446942798ac6159410b4161858e2dea0acc161006504b626686fb05f104a6160812d057e251a081c359093102460d88278800304a408180910f2208643c387150f0a176c0c582ef002a26e433687eb101a184c421800108c623ea094c129062205620fec8c90d0e1954039863d00aa15743f28211053a02dc1d1412983fa040c078812903fe1daa142c19f01dd08a60f78ab1101225ba0fec0910f22040c3c3871504521e140fe876b169219b43f5880d050a118c309884300010a161148785020607f43b58b490ce61ab44f7422981221e4410c85d70f26158427882a31566133c269876b050e06f42888228843304a43b5821914721e12136c3a3016e09b4546422b89e21fac433880d15be070c53d89e110aa107210ec1ef0bd1086608181fd02b31dac094c2190123040c0ac878503fa1dac2c28091003a0acc3c98a0d025105660ac87810b0a024452c4159843a1d541a58585012211d42c381590859087608180bb043a1dac10fc7e90ca623b44ca421d8b0a024451c421985461e420d4c46b0aea21f2081c73d043e202c3c082190ed608743c888fd0f0a283400e879316e6040c27381a90de22d8c2848b690979040e15987930b4a221c2bd84710f1a0bd4081421d843a1cf210fc73d0122087610c82a30ed502463c880911631086624f821d0f2623bc10c8b1909e2087c2788223892e2c7a10fc785019621043aa421d893e23fc5e68315003a1e14288854b10f61e44278856112b6291a10cc5d711dd07f600e872f0f2506a62d0859d09ce07f40d48af70ca21fdc53d41fd83a2139c4c587550f060d2c4ea86510be61fdc0fe8a7b07a22b5a0fec78514e61cf20d4caa90f02074417180bb10161cf2081c5a10ae612f41d681a9036e0bf2032c06700ca0b0c08141fb9616255a089c11702260e12086c49709e2159c30d410989ea229435b86d50bf103a617583b30509039615e859880bb0c24074887100ba0bac086405d81ca0c2410c805d07060bfa081c2c90971039647e810303fa0394175830901d21ca428e410386120ec4113805d07061284072c30902120394113810305ee0432082c0cd00250396184852f043e28ec298819302120c240728105019a14bc0f282af05520b3c16882230d0a11a4097851103f625b2084c109043a14ba084c1030211088e260822909820c24115805d044612fc1ed422b848e08aa12cc24d069d08863a087390aa2286a0e7c2a705d5072e02982991205048e3ef80ab8bb2264c055877f03961e4c0918769030a073c0cf82210f4a1b1c21e84390ea2034c23d8a5b07f108860cf82e501de) (ReplayFast.packedGroup 6 0xb5a0a1c19f040a27ca096c01d024b1e9c201812386da15b4127410d93ca24da074c2ad01222212026c023003a01343b883151642183c0fc8044809b0c4c43d802b0efa0c4c307804501ce064a015c02b0046007402688fd01570a8c3b8402b804600ac254804d004613c42b080ab0b121bcc35b89190dee1ab437a860d0df2195437680e902e62afc2698491090211f42db810c81d316142ed804d00460c4c2b080ab09e2162437a860d0de61adc37c86550dda03a409784f1123220d42b08abf09a60a1c1db8355124a13f4240810d821a093c3b6410d955229ec14e871907a620ea074c5850bb601340118561015613c42c486f30d6e1bb427880e903a229ec427803081d304bc3b6840703be0e92058c2eb047603a2055c45b082e119c039404d804600ac24f4045964210e2015c49709e2158445986d310ce20343ba858907a2116c23384350053032c039402380520b94011802b073e011410483170ab202ac2ed40458efe0114026812309f1013601480230ea201143ef82bb092e1f5402680230ea200ac01487f50fde19bc40d864b03160aec39282e7075101362ca80b501762a640588072808b008c3a8802b073e1614022402b80461d443e1804d13261f7c015877f0622132c2788b13080e059c26b402b804601344c9802a809b1f0c3a8855906221dfc01587c302ae01cc2cb80f90099008e01480230efe0a8c3ef8125021a2b74140410d80522aa4328860d03760432092c7c3132623f2011c029057623bc24f84970246161427885db0faa059c3da802300e6119c2c886f90caa1a8c3fa40d787060d7202ec34100e5010653481f0805301043a880d7005225c43d2404181ae00a43e18041008b176c32d402980821e943bf805d0ea2035c3ef84ed00e601143da816701ae1f7c02087a50efe0c0c014855a81af01043bf87a5061616140918558818714fc29b88c705b901063d280c301ae01043a881250ea201540c5828e824b01cc0158b4b069a275426a87b5059a050c2bb80b0821b01cc015834d025e12cc23a87cc8083035c1cf804081af030c03987a500561f0c4c9817681871e9415187df0186052c3e140c385360e7c0e88b6700821d4204bc293039212ea044c9d5046901ce03980890ece17642e98769003a1d6a039c0730ab102262c280c280e701cc189875b003a1da404485d30185022603983130eb600743b4812f012e1d4c14d830d0eae030c2c280d7021a0d6429686dd0caa20cc156808917490436460823481af01cc04b86e90ea60c4c3ad830d05ea1d5a039c073060e035a06ec8670249035e39c875b05ca025c3a98b490cde18dc2f7818b05361d7402a85ff1612238450b8b07016e057406e40c3812e1d4c151876680e7025c3a98739018601543ab875d0e1a1ba4039830501ae03bc1ee81fc80e7043456f807300aa079c2f5867b025a186451383df03f904b6086807315be079c2f5867b00aa181c55e410d80aa194c32888ed0d0617cc51383e91706240c1ea829d04d9030e3ab80c3012e1d4c18b85d7021a04b43b385710b4e2d84215876314920a5a096c7570576025c5dc8752821b1d5c04b83170576025c3a9830917b61092061c769003a1d6c18382850ed200743ad83070eae1ce404b87530dd2030c3b385d90b3e03e414b82ff174615d41e68383068e1d8a061c0970ea61d7438682bb0ac20dcc27880550456106c30a86d308ba118c5138966812f025c18a83110e721d6c397801d0ed1025e04b875b003a1da43978739093e025c3ad801d0ed21cbc39c8a770ece13c424b8109025a030c08684ab0eb21adc37986d50b2214b422d828710462b040ec80070585076625f823d0d2904b604b875b003a1da4397873903b2076c34a80c51639030e1e8876709e2125c0618ac10b221be432a842d163e02d406280cd06ea205427040c3850e2b043314097812e1d6409687670bb2030c17b828507c104b604b875909e208b43ab805d08c20dec16682130ed204b435e88b28427067c109422d845a13c42b085070e72127c1b088b28a0f0b9407881fe8a070c4c1db450183a208aa26bc7b500461da226ac0b5019e031c5a18690883f0a5c5af421f8176087a13cc41f15c609e21aec01106b9055e0ab84b289830e0c442440f892a28fc47c435d801e00241ae86ae852f15cc260424d881e104c2164001852e00020abc24d02ad0bfe17f80008047008c00044cd8a860002261c611000101360268000811f023c000408981120002093c127000102c60588000871b0e3400041a1834200020c3c1870001127624e8000898318a400042ad855a00020eec24d03b9029e053800086570cac00040df81be00021b2c365000112fe3728000897b21dc000447788ee000225cc6930001002e0058000896726bc00044a18aae000209ec13d000112664af8000804b009400042b1849a0ac2237c91d000111a61268a0c88a71b64000444592f60002205c51700010fee494800087ef093449543f392a200021f6c5dd00010f3647a800080eb01d4000425784ae0002152c2a5000108fe11f800087071404000436f849a142203bc077000108f611e8000869b0d3400042a985520002132c26500010986130800084c7098c000407b80f600021a3c5030001099e133800086870d0c00041db83b600020ecc1d900010d061a380008523))) (q (ReplayFast.packedGroup 6 0x1dc4078821f0a7a0a3c0d141ed932603d41a941e98512169a0aec98702b9068e2ca89930dae13042d240f5862a02b2037c1a301ea116c03787050e8507260bf840e80df125c0e881a300de219c25783d102de1e5c1f180b50861068e24b808c82bb0a3c14183250f4d03d60e884971121023614481d1112101be31a865903a21edc39080f50a1a14444c98595004608dc1aa817112821e5c0b781d9040a1d0c3d38089006602ec15e80e50ca6023421285f509ce13cc29185a3041e28640bf845b03d201ba07ac6350d7e07442d7879702de1d0c4ce86bf0b5e1e5c0b78743092e04bc25b81c909e613a427381ed0da6053c37f86a70f6e1c8414e820d01ea057425e845b02fe2d6c248415d825e125c3db87210f4e022415e856d135a192c36f89e306e2112c26440f581761a9c30a87b70e42264c2ca85a306a205fc22d87a701ea12440ae81a283931e5c0b7874301761b4c0a786ff03a204bc3908a5d0d76195404488d306860b7c29c86051326076442c83f3110905be18680ac82cf10f40b78244827b072409e863902cd06e608f8364836f0a8c3e0419d851210bc14486d7019e031c0ce869904ce09740dc81b70b261522095c12b04b10506095847880e705040394145828a01ca147c34d00e506460c8807280eb01d4039407780ee01ca067c0cf00e504de09b8072833306640394195832a01ca0cbc19700e50a2623a807285070d14039427d867a01ca138c34b00e5031e063807280f701ec039426d88e601ca090c12100e504ee09d8072823b04740394139827201ca08fc11f00e509962d685da84c316b41ce42458b5a1222011c5cb0045090e2e78022846f1734011422d84fa008a115c3930045084e1ca802284230e2c01142078712008a102c39700450806243802283fb0a2401141f98702008a0eec3870045076e2e4802283b30e4401141af8b8a008a0cdc5d50045064e2eb8022831f15e4011418b8afa008a0bbc54b0745059e08985b282b30bb4162415785a60bf2059c005016504f608981dc824f03e417f411b85a6049a048c2cd0121038608981ae81af03e4311402b8f5e00aa020c8630fde1bcc325866110060aec09783570ace0a0c45887ed05e2112427b811a806b09c426c40218b06010200ac01d004600d42358015046a0d0c2dd40158042007401189d70029008601a846b08861c2400e80230b76174c0b4834d0686168c39f80730e82139c0c28b890cda19cc3f588670d5a1fd437780b5004202e421983d10fc611642554035806a0d741a3847101ae168a01ac0e1006a08d40398383003a008c0c2813d0ba605a42d1873f08b621145c4413d803a008c00a829b13b103861a1807106ba0e0c1a880d7803a023e2e9802280e311c42614035871a11dc06b402580e6007409e88ab01c2004c03b80710046224c04784a10e160e4402b88e7081200942068034826b04cc09a8067022900ee01d803d0bd21c62070c0e1102d052e103826082930a44039413f855e07ca06ec5f90dba1b4c32a80dc82630754092c4f50bf21ad436941178b22198c37b83a10a29044e00e802301e21cbc561838e821f04bc2b382bd078d03de2a0858a81d300e401e821080370a6c00d40e383e20e142f282330596274a069c14900e5032e55487230f350326236807281630aec14c8812809b0c6c18e8237022e013204ec2f905f608040ac408586360c74117811280e30b5416980710796032c21840798f721df2038c079010a00ac08785d7019202c403882cd0a8a0ae41ec8421085e10c415b8601084600b407b8107062a034c15881d5013a0b6c32887f70c1a04941b182c70a1a03a446f80e2824b15142a385c702de1d34272410f819202c4015807100f2021416985450b9a0fdc4778555056e29541d6842280e31414191807080f300ac05880c90a8a0d1416480790ba600242d2894b0a0a01c61938070810b03245c8808481cf2aa4213865081c727cc3cb4085852201dc06480b10292050422a832d0e8e0434166826504ba139c209828700120fb40988087005602140738601021e041c2a984370672049407187a28263032403b82910e8e00cc02b803507a202c40a0832d021a09940a48455082600241f6825d050e139c098877d03a221aa098c0c900ee0a440588141065a09940a4825d050e139c092c45b0cc504360d081db04b902c605880c9084504061d4863281d32c3c3be40b1831e09140ca80c900561414058842e81cf141436d40df83b6037a071ca910ef902c609f819a810b14641b1404d866a190200fc12f003e04c4249402b8056008c00e80e30f820c4c2ac802b01c6008c0268209003a1f041898085025e03c405882350876276c3d18aa90486192a058c02b01c6008c0268209003a1f0418980850ab610ec21c80e70e6e2954069825b05c21e8c08682bb025e102c0ef80b10a060d5404582f10b7e196458e87eb156d038e097804d0412008c00e80e310f615642ad835f14aa050c092812d02020ab4074847108d622142cd854708a6139412d8438824b00740924143803a0434092c4a90f2d043608681ba81c7008c00e804d06260c343cb8143057604bc071843b024a040440f89e5037504062e08023003a0ab41a1847108d6114c2448171065d038e189830d0202038c5c8842f163a10c44428007005a0f44263850b07da) (q (ReplayFast.packedGroup 6 0xa5c572415796c22b92042c4f5039a024429a86650c860c6c04b82330109052e0c7822d046d034606b87a28167052406880b30065051e1c18778815302e4054412b825600ca02fc18b00bd050e0c983ba828307641f9413d863e11342f140d780ba0c1c06b412b8316126411d80b3065e0b5409d8139026e033621985b104b9029e1dd82110815009e08e802680c300740478595014d017e16980cc808f07742ca80c500be0c0c023821903fa01841dc412383f208da070c26d00f6034a06bc18703220664205814681a3062c10980d08167062c11580b281a3052408e8332818b077411b40c389c61eca059c23b066102be29082d5023e0cca03bc0d700ea01dc045849900260b5408f86c48157047c00940a785120a0c2d34005800a2c72048c7ef0121026637c86f30caa024635b8aba80df00241d88011001e0f3c120406b8422081c019405f83ba090a016c4ff08ca01ac1e9860280330df400c4027828a095c197400d804e2b04006805f00321f0427880b500620744016405f804e10c2016c5910ee21be4230865500bd009e01383d100321f04278806f08b610343de80c9005a1642037c88900321f0427883d1001a0264048825f085e029c0e0806e8123003400c87c101561e9c0488771080e12740538549005a255c0c540ab857a00643e084f1001a02ac3b882470fda1bd4016860d014e266426d40ab83a222ec53d409980321f04278842f015e02d434c82d30f4e02562b388c71025009e1f8802708b6293a048c019036d00b600c87c109e2003437c86f30caa1adc53d8771093e11843a182550f2d009e00681b107a202642a482b900321f04278809501220b4c16a87970b621a6401680270ee213e413280aa804f074401340ab801a08b40d880190f82132c24f82470e8607dc2768419043608fc0a4825c812b00643e084f1001a06c43d385670b1e1bb437c8655012a08b415c800d05b607443b88461048e136c05982d6812b00643e08567001a025204cc00d036200643e0855f0afe063c3d382bd0bee1bb437c86551412116c04ac58d0ee2118412380950f2d021e064842e80bf1fd43cb400d80321f0405580190f8213c424b800d00be033c58f405f80321f042788497163e006404c87c0801b00643e084f1001a1a640538b1d018a01ba006c08700be067c00c87c109e2125c00680c301c2162c37e86f30dea06f40ea86b70c1a2c74255852d01a20f441438315085a121421e814101fe093420a814b044d038602f80870186067c00c87c109e2157c23384ed0b22198c3a186f3050e0c5435b8b0f087a06f42a48b1d01fe06d411340c38f2e0aec00c87c109e2125c09780c301ee157c2b387a7080e03360a480cc81872c7405a80c2819b08f408d8121066d029e34c80c71639021e00c87c109e2125c58f80af014e159c3d382d3010e1a62053c0190f82125c2788b1f016a017c3cb82bb025e030c07b4099819a01be589874280bf00643e084f1092e2c7c0cf80190f8202d43fc81d50132017c062806f018d017e185855900be1a6204cc0190f82021e06680cf00df13b43a1405f8616001c43f824902da068405380ff01a2017c21c808700ea076c130814907f5006600c812b00de1dc445e80f50509023628880ed0e0e1c0c32f860b0fce120a00cc09900b200643b880f506161d0c04687a7024619f435280ef07ba0f941e88157085902360a18577011a04f42bb809900b200643b8830b0f2e0aec07a874308b60a24238846b110a03840bf881f03621f9424a84530d9606f435584e5097218342868a70828700643b880f50e86194c356814302af116c30b8288828715dc046813d8b5204b61268a4e811b026402c80190ee20c2c3cb82bb01ea1d0c095815d0c96048c04687a68247026402c80190ee20c2c3cb81230255023615d815d0ca21fdc32986ad11da1c841a1828303aa13d40e78a9707f212b41e983d50bcd0066104812b013204bc046874302de050c3cb812d0aee0ab40ab88850362080c00c80cd02e102360e8812b0f6e1c8402a859f027a068c05681ed033a0a1c4ce863b0c6e1a0c36a83e90a5a129404641ed80f6293a056c05503a202ec0bf8995120a103c30a85ef08ca219c35489e116b6124a04cc2470ee202b40b787430b3e02641238771015a05bc3a1805503a204f425e87a703930af40d4c42f085a02d41e88914827b116c14480e1039102b609e846b03521b2c05641a98256091c3b881430a7902b609e88850f2e091c3b880ad0fd2022405a817188622e4420883ec815b04f4144812b048e1e5c3b8864b0ca6048c47687a7132a0d443a18553015904f609582470f2e1dc42178a4f085a02d412683d10fd2142c32584bd02461e9a095c1ed02561e5c0b787430ee207440b8813d034729b4147417182561e5c0b781ed0ee214f40d1412b857607b43b8859513261edc390806f03a204ac2d385a503460a2444284e708d2207c26884dd0a6a192c32882370cc217cc32287f70c1a0d540df817d07fe265c1288529010a07ac10782388257264c0f6877100de08143a181a905ca165455486510fee083409583430d96168c44281b1045a008c11b84e502e209fa095c1d1155219443fb89e10c1a19142f984f508d206fc095817d04a20c640f582390a52083e31f86c8841b0a24014828f086a0f440e7420583da) (ReplayFast.packedGroup 6 0x24cc0394007800e0a8c0024007800a001c233801500060e7c005870909e2164437a86f70c1a1ab40c1848d04de198c24a815308a100be0fc805d03220664095402d83f201741de82870a4e143400b4007802a000c012819300ba001c00d82a90e75009618983110e75001e00d8197014d0016012800300561d3c01681d114da0094001802b002a00b40c980d101ae1d3c0178041016a015415d81d101de06a42aa8b1d000a078c12d8ba5000e005c0c78bb680831d3c3f486530d0623241ee80ee805f0aec0e8849703de0f8c017821d01e604045c1402f892e2702016c02b03260d4c3be4025802a000c0cd8595001600040cd8595024e0a5c07c8aa100e202ec41482b9004a015c0e88826804b03e42ca819b008e0c4423781f902b9008e1888058802f062c0914015804a005c00a800b09ea075404c87130b2e1d3a00ac5950006064c00b802503aa04bc00a84f50526024429a8643012e265c129825100ce00b411a8089057a08c4119822f0c9619441e385f30fee05f4256803d0a76008c042811509d607d40ad862d01521782016c0030b2a066c19f816d0245008e27a81d5126e19443fb84ad0a7617cc0be81eb09de0a4c0df864b05760244321825300ce025c4cb86650a6a021408a835506d6090c071847b08be113a00bc02503aa000c011800b0326005c11a818b0246143427a82a305261d3c4ce86371061005e00a80250046002c262829309ea08240ea812f0e9e0c94048864b0ca2190c40185f30fee070c129825107fe01e40be804b009e08bc00b806d142a17f2012c02503aa00b43be84f5099d00b600a800303260f82012c0030336002c01185590006066c00a83e10e7602ec0bf87110ee613d42ca81d5060e0bcc32986510bea1fdc07784ad10fa155401689e10936116c12d8135024608d2011c0030b2a066c13881e880430c44001401b87720efc0cc806a802b000c00a8193166e1adc36a84fb046a062c091850d029d00560ea801b09ea0054267877c802b006c59b86bb0caa000c0c9800b0e7607542ca802102da09c419f80148043031409186ee8037075400580030036008459b86bb0d6e1954379871315461d3a010c19306221a5c0c581f904fa048c12183bb0772059413d401b8016000c0cd8352802b02ec0728234801700ac001c00d0036002c08981d500060a5400a81690041005601286c111ed000e00580150005006e00680230016044c00d81690e7e1f84030843e8037006c011402582261cfa011c00d0016000c08981d5002a0086092874e802b042424f400b801a002c2ca80150016006e07a800280170034089801b001a1d3c001802100461f2439881810d620c542ad8bcd11de009402287350c1e06bc100810501fe06cc00540218042008e4bc87a280430c542ad80290046001401086b1004b0c54217804508b611ec3008a670921008e0d08225151d008615d82e5025e1f2439886750caa197c5cc80210fea218c0de871d0142058417881e50186089c02f805b0025006e00682e3001a13c4001820900361d143848041046a088401280230e7d00960a4818b02820b34012882904da10ba011c4f1099e071c09782bb074e0a3414f802f00461bb437c86f5100619d432a860d14d2008416e852504ee020c317871d02c21b3405281f3054e0b4424b83d301ee1594174401b800600a4278801a805f0a7c14684f110aa2b8c13c884307360ba41f5871d031a036403e40238d761adc33a86f314d2215457183ea8037088c24f4003805e1dc4089802f0ee203740178771003616540478049030a1cec0b7876d00ae0d0c11a83570cae1dcc38882bb0aaa2e2433687eb05ba234c05a80b9017e071c54c80030c62021c2d184710ef229540f9822d029609a42998022810f0d1c0a3405780e21694550814680930a3c2d289890b4d00be0178039839a13d404886d5037500be00d800d005e07440c2829b05022234400866d0cde19c433980b9017e00e43f588670c6e024430686ad0e3e20744f084a709e60f0c15f8717096a072c5ea849304e611fc0f8402f8b2a0a3c144808f0b4d00960ec80248037006c089800c804b0484199401b803600343be84f1004a119c2c886f50c1a233438887730df2060432a8675069e281c14681030356057c08b402580361df4006813100361cec01480870efa13c400687110ee6009401782350083133c0eb81c7008100be0a4802e808304bc15e85670fda1bb437c86610cea19540a68b9905ba030405280a308ad00be01481d9059a0fcc0b880e10ef10096278876d005e1dbc0a48024805f04bc38887730ace0d5c40780410fda147c146829f03ae071c37686f902f6063440186550ebe056405087f4804b00a404384f10e221dcc012842f086209b420881ad0ef208fc12e8287074d009602f818b005205c405980e100ea1de4069823f03720fd422d833100ae16441aa8107005e1bb200dc00d0546039c17281d10e9e1f24398830d0536012401284f50036024433786d5121a26041d5814f02f609d2024c29b03a21d3c0c2888d100202d402489db0215009614d830d03a200a4012809b0ca21fbc2f9866f16820852012c04302920fcc01240e78f462aa43f7866f0ca21fdc0e8873114d2243417a89e10b060aac367842901cd05c60ca80b280b3091c02c416d8b4a2d8426e836e82bb)))) (q (q (ReplayFast.packedGroup 6 0x1a1c33f83b70cc220d432a886706aa2b7c0e184fd03c1004e00b802900360014097802d000e1df402a81d100061cc427384f309d2004c11a856d057a06a401a83dd0aba148c5ad885c80270174021801307e62e92003c003060e001c01982350a2215b45968044805b006c00b8003005a00e43be81d1007e011e43488d0807f001400d8017005a00e43be81d108b600a402e8055150a0a1c01381c90469009e1838043059a009a01cc12f00060c1c00382350ada00cc2888441148d00ce18384ca805b116c002801b002e00a400184e7080213a41ad856b08fa111c016877d002608d415e81d100aa06a2009c043002500b60018307000e08d415e81770995005e1518016804f0edc0cc809c802f04bc00b84f1000615842c486f70d5a1bd430686f30d021bb441a8029073e123c00fc005092a09bc2968189007e114200bc01f0006005c28789430005005e014801b08c6117418780170c92009a00bc003154a005a013c4f1000615841cf800500fe020415086b8802f11742318217002e02dc38e8804802f118c22e83010cce000c278812f0ac2005c4928b57012a0b941cf837702f2296c1254017842e19e41838003025e120424583df002e00b41c2401784de27d436e823505b2277c44c401380ba011c00b80d3004e004c11e82628037000c00d80390f461df401d8007011a08d2003c311000a0aa402e8047000e0fec009804f032206641d980330476037c055832e809f0014154805d07f60c4403a83b700e62e941bf811f065204341fa403b8efa0c4426540398052006c001803b00161db427884cb00721e543f68b15009307ec37586f903ae09ac32a812880730014154805d0632001c0e28039009206440cc83b3006608ec1978139023e037c350404989e2000c2b0800500ba01d41db845b06aa22742c4403b803e001400184f1009208d43f686ed0df2200c33088350caa00ec0584049800a017402481910332022c019823b065e04dc02d4049809e033c0638049000a01742168411025a0f2c0a2823d023a102c131404989e200a400185610091013e278802900061584002805d00ea012622d85890dda200c01d841a803700a400d81d100061e8c024856d06da093c325867d0d66258447480348093001402e8235009e01240c88199011600cc11d832f00b704ec217404f8f4603c405a804080930014023805d009201cc0648ba5023a047c11f804f081609742d884308037016c001854b092e1584014839f03a201a438c84f10036131428884ad106e1812034c2290005005e02e81910332102c04580330476005c131405b8052001402e84c5046a016c38c81c5007201a422d8075032206642058033011608ec1978139023e0332034c41b0005016e00184f10036288c0e8856105760dcc02d845d08c601a43f48067816a019a034c0030ac2192c03488030075016e27881d100b623cc31a80e880d3000c3258651106a1fdc1f789e105d1016e001856105760dcc0e884f10a9a016c2c488f3016e02f437986590c6a1adc1cc833b0386074a014c071005200ac3a780030ac20014278883d0b121fb422d8221085d00a6034806b005205a2035c06900561d3c183806b09e200140e88077016a1b0c110407780061584033406980e201a2014c289000a01740cb802900eb034c208843280e3001402e802b02ea01940f4406980d201b6012802b00d7132c39d406980d200ac3844069800a0184001805f03a2058c01580030ac200141108067885e10c422d83d10b190186015873e80a70a7451180530dba18f4481405f80561d3a02dc0030ac213c42c486f90de61954251402780ba009c205404780f6011a026c1d113c2000c2b6812f000a0db4241879b06ce0da406a81e712fa013427983d7041601a42024051879a2a84266404f8afe046a006c01d0019012e26f80028093034c070804795fa01da009c0c7019e004a01cc0c7019e1a8201ac939005f059c21c402d80a206244c683e6804301440c480fd12fe0fa200fc4f11726000a00ac79b13ea04fa002c039080e000c00e800d000a002c00f80150ef9007e001801d001a0014005887a800b000c00e800d000a1df418880159676132a002c003003a003401585d916760f843b987110e76000c59d82bb03aa153427a82db012214d432586530ca21aa436a8701100623b43fb82ef04de007c25884ad07de0f5424d80050bc1002e1838020800f0efc1dc81990115001641280d503e603ec1574003800e001400a8003001602ec0bf846709e2164437c86550c5604cc088811905ba08d415c818b03f2077c199402186221db200bc139065d002e00a8003002e001c0058005002a000c27884c5046a064c183801b004200b200dc6d10da6200c01d850080170054001800b002f017400b81430322102c0c983b8802f0174108840b0326006a005c0150006001c00284f100160c1c01a8235002e00861da802e802f005402f818b000601740108193077a090c00b840b054a05ac057832f0d16095c0678072806b001415e84f10fda1be432a82db038e0b040aa86f70d5a1bd430686ed021e1984401856700060054097803b008e05cc188876d142a149401a813c808f001427887ed0dea18340018015001601740c983bd050e2afa005c05d06aa07e40ee806b075e08d443a80750fda054437c81110caa) (q (ReplayFast.packedGroup 4 0xdb4003856d057602ec16e824f0c95007e00b801f0006003400281df0bb215dc0118056803f000c01d800c802f000c003891b0df219545548255000601b40064007800600340028007002e006e3e484f107920f0c1e289b6802f017414485d9079a2a841958445052e0d1c009c00f0781001e00280070026176406b4013800e001402e8289002600562ec80508027000c0038013000a005c144805d105600542738347070600b432586b3059d005600283cc8027001c002805d0036004c01384cc8027001c00b801b09ce005400980230e210056001836d06f1004e0028007002e000c1b6802900360e0c1a384e7057a04bc2c2839f002a192c33e86a50d661b440aa826f003e1c1c32f8012803f000c292850f0a5a09bc00282b509fa007c228835b012603aa00ac00306da15b400288030cc220d450a879b090627d406d80ed09fa0acc0f280d508f61434037866902220c840d2897d002a107405e8020805b200c41a879b01da0794286806f004f1764550401b800e001414483cc802f0a241a440138f36069c38d40078006006c00b812f005a001c3be81d1004e004c0234027800a006c00b8029025e00b4003877d03a2000c183873100ba01540098053150a0a1c1458027046a15b415e81a9174a00d426883dd0c4223240b981790cfa) (ReplayFast.packedGroup 3 0xc00680050056002c00c8007000607441ed874f01760f8a005c003001a00ac002800b0033176407c8aa1052e005c1d8800f07f9005e001800d000a0d1c23883cc8017000c00680070016017c48d84f11079002e001800d0056001c025877d062207fa000c003001a001c000871900c202b4001800d0eda002c26540018006003400380050576005c00f802b0042176407c8aa1052e0004044823502ae192c32886550196019440186610fee00f40264001800a000c00685d900560074003857700321cac00040218006003401580070e9e02ec020401f8006005c006801f046a00ac010802500be016439d40218006))) (q (ReplayFast.packedGroup 2 0x1584233806700610056001800100160744003809f0e6202b2005c00b0006067c01a8063005d002e001800d00560014019873b00161df42ec80f9002e2a8414b8778801713b4003400180060034000800b00c200543d182a300310056001800d000a176407c841f0029006600380031236012404f400b8002) (q (ReplayFast.packedGroup 1 0x1e00d80018002002c0028003001a001c01580150bb203e400b816915420a5c0088009001e00dc056401580060034000800b03a2001c00a805f09e2) (ReplayFast.packedGroup 0 0x600140068001000e176407c801715420a5c00880090025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h44 h48 h50 h56 h58 h64 h90 h100 h106 h107 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u124 (R u107 (R u106 Z2252 106) 107) 124)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z961,(R u37 Z1913 37),Z3384⟩,⟨(R u7 Z312 7),(R u71 Z1171 71),(R u48 Z2392 48),Z3654⟩,⟨Z575,(R Z1393 u123 123),Z2788,Z3883⟩,⟨Z772,Z1583,(R u121 Z3150 121),Z4000⟩⟩,⟨⟨(R u1 Z43 1),Z1011,(R u101 (R u71 Z1988 71) 101),Z3446⟩,⟨(R u1 Z389 1),Z1203,(R u121 Z2532 121),Z3756⟩,⟨Z635,Z1473,(R Z2856 u120 120),Z3909⟩,⟨(R u1 Z814 1),Z1614,Z3204,Z4045⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1060,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3524⟩,⟨(R Z462 u42 42),(R u57 (R u26 Z1245 26) 57),Z2630,Z3787⟩,⟨Z699,Z1534,(R (R u57 Z2929 57) u58 58),Z3944⟩,⟨(R u26 Z866 26),Z1659,(R Z3236 u64 64),Z4077⟩⟩,⟨⟨(R Z190 u100 100),Z1125,Z2339,Z3589⟩,⟨Z522,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u101 Z2736 101),Z3837⟩,⟨(R u71 Z736 71),Z1559,(R u57 Z3106 57),Z3969⟩,⟨(R (R Z915 u90 90) u114 114),(R Z1814 u100 100),Z3319,(R (R Z915 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z970,(R u101 Z1933 101),Z3390⟩,⟨(R u71 Z330 71),Z1187,(R Z2432 u112 112),Z3661⟩,⟨(R Z595 u108 108),Z1428,(R (R Z2802 u114 114) u120 120),Z3895⟩,⟨(R u48 Z776 48),Z1588,(R (R Z3179 u58 58) u64 64),Z4004⟩⟩,⟨⟨(R u65 Z66 65),Z1018,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3456⟩,⟨Z410,Z1219,(R u50 Z2560 50),Z3760⟩,⟨(R Z651 u69 69),Z1487,(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3914⟩,⟨(R u65 Z840 65),(R (R Z1631 u28 28) u64 64),(R Z3209 u122 122),Z4051⟩⟩,⟨⟨Z141,(R Z1072 u69 69),(R u37 Z2285 37),Z3545⟩,⟨Z477,(R u57 Z1253 57),(R Z2644 u123 123),Z3820⟩,⟨Z704,Z1541,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z3949⟩,⟨(R u26 Z875 26),(R u37 (R u1 Z1678 1) 37),Z3247,Z4099⟩⟩,⟨⟨Z265,Z1129,(R Z2354 u42 42),Z3613⟩,⟨(R u107 Z529 107),Z1359,(R u56 (R u50 Z2754 50) 56),Z3866⟩,⟨(R u71 Z745 71),Z1564,(R u57 Z3116 57),Z3979⟩,⟨Z921,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z3325,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z994 u28 28) u52 52),(R u101 Z1938 101),Z3424⟩,⟨(R u7 Z337 7),Z1194,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3668⟩,⟨Z599,(R u124 Z1438 124),(R u56 Z2811 56),Z3899⟩,⟨Z787,Z1592,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4015⟩⟩,⟨⟨(R u65 Z70 65),Z1028,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3505⟩,⟨(R u65 Z424 65),(R Z1230 u120 120),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3764⟩,⟨Z665,Z1495,(R u57 Z2920 57),Z3935⟩,⟨(R u65 Z849 65),Z1641,Z3227,Z4060⟩⟩,⟨⟨(R u36 Z159 36),(R Z1098 u30 30),(R u101 Z2304 101),Z3568⟩,⟨(R Z487 u90 90),(R u121 Z1277 121),Z2700,Z3826⟩,⟨(R u7 Z713 7),(R Z1551 u90 90),(R (R Z3024 u43 43) u60 60),Z3959⟩,⟨(R u50 (R u26 Z879 26) 50),Z1712,(R Z3263 u123 123),Z4122⟩⟩,⟨⟨Z284,(R u7 Z1145 7),(R u106 Z2372 106),Z3617⟩,⟨Z546,(R Z1364 u28 28),(R u56 (R u50 Z2764 50) 56),Z3875⟩,⟨(R u71 Z751 71),Z1569,(R u121 Z3132 121),Z3984⟩,⟨Z938,(R u101 Z1892 101),Z3333,Z938⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z999,Z1957,Z3436⟩,⟨(R u71 Z363 71),Z1199,(R u57 (R u50 Z2493 50) 57),Z3733⟩,⟨Z615,Z1447,Z2847,Z3905⟩,⟨Z798,Z1598,Z3193,Z4036⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1049 u5 5),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3512⟩,⟨(R u26 Z446 26),Z1235,(R Z2618 u52 52),Z3780⟩,⟨Z680,Z1499,(R u57 Z2925 57),Z3939⟩,⟨(R u65 Z856 65),Z1654,(R Z3232 u64 64),Z4066⟩⟩,⟨⟨Z179,Z1107,(R Z2325 u105 105),Z3574⟩,⟨Z505,(R (R (R u26 Z1309 26) u28 28) u30 30),(R u37 Z2716 37),Z3830⟩,⟨(R u7 Z720 7),Z1555,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z3964⟩,⟨Z891,(R u106 Z1756 106),(R u124 Z3303 124),Z4131⟩⟩,⟨⟨Z291,(R u71 Z1163 71),(R Z2379 u112 112),Z3645⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1389 u123 123),(R u56 Z2768 56),Z3879⟩,⟨(R u48 Z765 48),Z1579,(R u121 Z3142 121),Z3989⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z3341,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z964,(R u37 Z1915 37),Z3385⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1174 71),(R Z2408 u43 43),Z3656⟩,⟨Z577,Z1425,Z2799,Z3884⟩,⟨(R u48 Z773 48),Z1584,Z3155,Z4001⟩⟩,⟨⟨(R u65 Z63 65),Z1012,(R u101 (R u71 Z1997 71) 101),Z3449⟩,⟨(R u1 Z392 1),Z1209,(R Z2537 u114 114),Z3757⟩,⟨Z637,Z1474,(R u56 Z2863 56),Z3910⟩,⟨(R u1 Z817 1),(R (R Z1627 u28 28) u30 30),(R Z3205 u122 122),Z4048⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1062,Z2276,Z3530⟩,⟨Z467,(R u57 Z1248 57),Z2636,Z3789⟩,⟨Z701,Z1535,(R u121 Z2939 121),Z3945⟩,⟨(R u50 Z868 50),(R u37 (R u1 Z1666 1) 37),Z3239,Z4078⟩⟩,⟨⟨Z247,Z1126,(R u48 Z2343 48),Z3591⟩,⟨(R u107 Z523 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u101 Z2742 101),Z3853⟩,⟨(R u71 Z739 71),Z1560,(R u57 Z3110 57),Z3970⟩,⟨(R (R Z916 u90 90) u114 114),(R u36 Z1822 36),Z3321,(R (R Z916 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z971,(R u101 Z1934 101),Z3397⟩,⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1189 56),(R u48 Z2439 48),Z3663⟩,⟨(R Z596 u108 108),(R u124 Z1429 124),(R (R Z2805 u114 114) u120 120),Z3896⟩,⟨(R u48 Z777 48),Z1589,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4006⟩⟩,⟨⟨(R u65 Z67 65),Z1021,(R u106 Z2161 106),Z3458⟩,⟨(R u65 Z415 65),Z1220,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3761⟩,⟨Z652,Z1489,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3920⟩,⟨(R u65 Z843 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3210 u122 122),Z4052⟩⟩,⟨⟨Z155,(R Z1075 u69 69),(R u37 Z2287 37),Z3563⟩,⟨(R u106 Z479 106),(R u57 Z1254 57),(R Z2646 u123 123),Z3823⟩,⟨Z705,Z1542,(R u57 Z3010 57),Z3950⟩,⟨Z876,(R u101 (R u65 Z1692 65) 101),(R Z3258 u123 123),Z4100⟩⟩,⟨⟨Z267,(R u7 Z1135 7),(R u106 Z2361 106),Z3614⟩,⟨(R u107 Z535 107),Z1360,(R u56 Z2755 56),Z3868⟩,⟨(R u71 Z746 71),Z1565,(R u57 Z3117 57),Z3980⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),Z3327,Z922⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z995 u28 28) u52 52),(R u101 Z1939 101),Z3425⟩,⟨(R u7 Z340 7),(R u56 Z1195 56),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3670⟩,⟨Z602,(R u124 Z1439 124),(R u56 Z2815 56),Z3900⟩,⟨Z790,Z1594,Z3186,Z4016⟩⟩,⟨⟨(R u65 Z71 65),Z1032,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3508⟩,⟨(R Z436 u105 105),(R Z1231 u120 120),Z2594,Z3775⟩,⟨(R Z675 u30 30),Z1496,(R u57 Z2922 57),Z3936⟩,⟨(R u65 Z851 65),Z1642,Z3229,Z4063⟩⟩,⟨⟨(R u36 Z160 36),(R Z1102 u30 30),(R u101 Z2310 101),Z3569⟩,⟨Z493,(R u121 Z1279 121),(R u37 Z2710 37),Z3827⟩,⟨(R u7 Z714 7),(R Z1552 u90 90),(R u124 Z3096 124),Z3960⟩,⟨(R u50 Z880 50),(R u50 (R u36 Z1724 36) 50),(R u124 Z3291 124),Z4128⟩⟩,⟨⟨Z285,(R u7 Z1148 7),(R u106 Z2373 106),Z3618⟩,⟨Z548,(R Z1365 u28 28),(R u56 (R u50 Z2765 50) 56),Z3876⟩,⟨Z758,Z1571,(R u121 Z3136 121),Z3985⟩,⟨Z940,(R u101 Z1898 101),Z3335,Z940⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1001,(R u37 (R u7 Z1971 7) 37),Z3437⟩,⟨(R u71 Z368 71),(R u56 Z1200 56),(R u57 (R u50 Z2497 50) 57),Z3742⟩,⟨(R Z621 u5 5),(R Z1469 u30 30),Z2850,Z3906⟩,⟨Z801,Z1600,Z3198,Z4037⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1051,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3514⟩,⟨(R u26 Z452 26),(R u57 (R u26 Z1239 26) 57),Z2621,Z3783⟩,⟨Z682,Z1528,(R u57 Z2926 57),Z3940⟩,⟨Z859,Z1655,(R Z3233 u64 64),Z4068⟩⟩,⟨⟨Z181,Z1109,Z2329,Z3575⟩,⟨(R Z515 u43 43),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2722,Z3831⟩,⟨(R u7 Z722 7),Z1556,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z3965⟩,⟨Z902,(R (R Z1761 u100 100) u114 114),(R (R Z3314 u112 112) u120 120),Z4160⟩⟩,⟨⟨Z293,(R u71 Z1165 71),Z2382,Z3651⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1390 u123 123),(R u56 Z2769 56),Z3880⟩,⟨(R u48 Z768 48),Z1580,(R u121 Z3143 121),Z3994⟩,⟨Z947,Z1905,Z3372,Z947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z966,(R Z1931 u40 40),Z3386⟩,⟨(R u71 Z320 71),Z1177,(R u107 Z2420 107),Z3658⟩,⟨Z593,Z1426,(R (R Z2800 u114 114) u120 120),Z3885⟩,⟨(R u48 Z774 48),Z1585,Z3158,Z4002⟩⟩,⟨⟨(R u65 Z64 65),Z1015,(R u101 (R u71 Z1999 71) 101),Z3451⟩,⟨(R u1 Z396 1),Z1210,(R u50 Z2547 50),Z3758⟩,⟨Z644,Z1475,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3912⟩,⟨(R u1 Z823 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3206 u122 122),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1064,(R u37 Z2278 37),Z3531⟩,⟨(R u106 Z470 106),(R u57 Z1250 57),(R Z2641 u123 123),Z3792⟩,⟨Z702,Z1536,(R u121 Z2941 121),Z3946⟩,⟨(R u26 Z869 26),(R u37 (R u1 Z1672 1) 37),Z3240,Z4093⟩⟩,⟨⟨Z261,Z1127,(R u48 Z2344 48),Z3593⟩,⟨Z525,Z1341,Z2748,Z3854⟩,⟨(R u71 Z740 71),Z1562,(R u57 Z3111 57),Z3975⟩,⟨Z917,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3322,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z976,(R u101 Z1936 101),Z3401⟩,⟨Z334,(R u56 Z1191 56),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3665⟩,⟨(R Z597 u108 108),(R u124 Z1430 124),Z2806,Z3897⟩,⟨(R u48 Z778 48),Z1590,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4007⟩⟩,⟨⟨(R u65 Z68 65),Z1023,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3500⟩,⟨(R u65 Z418 65),Z1222,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3762⟩,⟨Z654,Z1490,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3929⟩,⟨(R u65 Z845 65),Z1633,Z3211,Z4054⟩⟩,⟨⟨(R u36 Z156 36),Z1076,(R u37 Z2291 37),Z3564⟩,⟨(R u106 Z481 106),(R u121 Z1274 121),(R u124 Z2682 124),Z3824⟩,⟨(R u7 Z707 7),Z1546,(R u57 Z3012 57),Z3955⟩,⟨(R u50 Z877 50),(R u101 (R u65 Z1698 65) 101),(R Z3259 u123 123),Z4101⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1137 7),(R u106 Z2362 106),Z3615⟩,⟨(R u107 Z538 107),(R Z1362 u28 28),(R u56 Z2757 56),Z3873⟩,⟨(R u71 Z748 71),Z1566,(R u57 Z3118 57),Z3982⟩,⟨Z924,(R u101 Z1890 101),Z3328,Z924⟩⟩⟩,⟨⟨⟨Z35,(R (R Z996 u28 28) u52 52),(R u101 Z1940 101),Z3433⟩,⟨(R Z360 u40 40),(R u56 Z1197 56),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3675⟩,⟨Z605,(R u124 Z1440 124),Z2832,Z3901⟩,⟨Z795,Z1595,Z3187,Z4034⟩⟩,⟨⟨Z87,(R Z1044 u5 5),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3509⟩,⟨Z440,(R Z1233 u120 120),(R Z2615 u52 52),Z3776⟩,⟨(R Z678 u30 30),Z1497,(R u57 Z2923 57),Z3937⟩,⟨(R u65 Z853 65),Z1649,Z3230,Z4064⟩⟩,⟨⟨(R u36 Z161 36),Z1103,(R u101 Z2311 101),Z3570⟩,⟨Z496,(R u121 Z1280 121),(R u37 Z2712 37),Z3828⟩,⟨(R u7 Z716 7),Z1553,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z3961⟩,⟨(R u50 (R u26 Z882 26) 50),(R u50 (R u36 Z1728 36) 50),Z3294,Z4129⟩⟩,⟨⟨Z287,(R u7 Z1149 7),(R u106 Z2374 106),Z3619⟩,⟨(R Z567 u28 28),(R Z1366 u28 28),(R u56 (R u50 Z2766 50) 56),Z3877⟩,⟨Z761,Z1572,(R u121 Z3137 121),Z3986⟩,⟨Z943,(R u101 Z1899 101),Z3337,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1002,(R u37 (R u7 Z1973 7) 37),Z3439⟩,⟨Z386,(R u56 Z1201 56),(R u121 Z2525 121),Z3746⟩,⟨Z628,(R Z1470 u30 30),(R Z2853 u120 120),Z3907⟩,⟨(R Z809 u112 112),Z1603,Z3199,Z4039⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1054,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3515⟩,⟨(R u26 Z454 26),(R u57 (R u26 Z1242 26) 57),Z2623,Z3784⟩,⟨Z685,Z1529,(R u57 Z2927 57),Z3941⟩,⟨Z864,Z1656,(R Z3234 u64 64),Z4069⟩⟩,⟨⟨Z184,Z1123,(R u48 Z2332 48),Z3577⟩,⟨(R Z519 u43 43),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u101 Z2729 101),Z3832⟩,⟨(R u7 Z723 7),Z1557,(R u124 (R (R Z3103 u108 108) u123 123) 124),Z3966⟩,⟨(R (R Z912 u90 90) u114 114),Z1765,Z3317,Z4161⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1167 71),(R u48 Z2385 48),Z3652⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1391 u123 123),(R u50 Z2771 50),Z3881⟩,⟨Z770,Z1581,(R u121 Z3144 121),Z3997⟩,⟨Z948,(R u37 Z1910 37),Z3375,Z948⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z969,(R u101 Z1932 101),Z3388⟩,⟨(R u71 Z321 71),Z1182,(R u107 Z2427 107),Z3660⟩,⟨(R Z594 u108 108),(R u124 Z1427 124),(R (R Z2801 u114 114) u120 120),Z3886⟩,⟨Z775,Z1586,Z3166,Z4003⟩⟩,⟨⟨(R u65 Z65 65),Z1017,(R u101 (R u71 Z2000 71) 101),Z3454⟩,⟨(R u1 Z398 1),Z1213,(R u50 Z2548 50),Z3759⟩,⟨(R Z647 u69 69),Z1485,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3913⟩,⟨(R u1 Z827 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3207 u122 122),Z4050⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1070 u69 69),(R u37 Z2281 37),Z3534⟩,⟨(R u106 Z473 106),(R u57 Z1251 57),(R Z2642 u123 123),Z3801⟩,⟨Z703,Z1540,(R u121 Z2943 121),Z3947⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 (R u1 Z1677 1) 37),Z3245,Z4094⟩⟩,⟨⟨Z264,Z1128,(R u48 Z2345 48),Z3610⟩,⟨(R u107 Z526 107),Z1358,Z2753,Z3861⟩,⟨(R u71 Z742 71),Z1563,(R u57 Z3112 57),Z3978⟩,⟨Z919,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z3324,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z992 u28 28) u52 52),(R u101 Z1937 101),Z3412⟩,⟨(R u7 Z335 7),Z1193,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3666⟩,⟨(R Z598 u108 108),Z1437,(R u56 Z2808 56),Z3898⟩,⟨Z785,Z1591,(R (R Z3183 u30 30) u58 58),Z4012⟩⟩,⟨⟨(R u65 Z69 65),Z1025,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3501⟩,⟨(R u65 Z421 65),Z1225,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨Z659,Z1494,(R u57 Z2919 57),Z3930⟩,⟨(R u65 Z847 65),Z1638,Z3225,Z4055⟩⟩,⟨⟨Z158,(R Z1097 u30 30),Z2299,Z3566⟩,⟨(R u106 Z484 106),(R u121 Z1276 121),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3825⟩,⟨(R u7 Z710 7),(R Z1547 u90 90),(R u57 Z3014 57),Z3958⟩,⟨(R u26 Z878 26),(R u101 (R u65 Z1704 65) 101),(R Z3260 u123 123),Z4102⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1139 7),Z2365,Z3616⟩,⟨Z540,(R Z1363 u28 28),(R u50 Z2760 50),Z3874⟩,⟨(R u71 Z749 71),Z1568,(R u57 Z3124 57),Z3983⟩,⟨Z926,(R u101 Z1891 101),Z3331,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z998,(R u101 Z1941 101),Z3434⟩,⟨(R u71 Z362 71),(R u56 Z1198 56),(R u57 (R u50 Z2490 50) 57),Z3679⟩,⟨Z609,(R Z1441 u90 90),Z2843,Z3902⟩,⟨Z796,Z1597,Z3188,Z4035⟩⟩,⟨⟨Z88,(R Z1046 u5 5),(R u107 Z2214 107),Z3510⟩,⟨(R u26 Z443 26),(R Z1234 u120 120),(R Z2616 u52 52),Z3778⟩,⟨Z679,Z1498,(R u57 Z2924 57),Z3938⟩,⟨(R u65 Z854 65),Z1653,Z3231,Z4065⟩⟩,⟨⟨Z178,Z1105,(R u101 Z2317 101),Z3572⟩,⟨Z499,(R Z1282 u90 90),(R u37 Z2714 37),Z3829⟩,⟨(R u7 Z719 7),Z1554,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3963⟩,⟨(R u50 (R u26 Z884 26) 50),(R u50 Z1731 50),(R u124 Z3297 124),Z4130⟩⟩,⟨⟨Z290,(R u71 Z1158 71),Z2375,Z3620⟩,⟨(R (R Z569 u28 28) u44 44),Z1381,(R u56 Z2767 56),Z3878⟩,⟨Z764,Z1574,(R u121 Z3138 121),Z3988⟩,⟨Z944,(R u101 Z1901 101),Z3339,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1003,(R u37 (R u7 Z1974 7) 37),Z3445⟩,⟨Z387,(R u56 Z1202 56),(R u121 Z2529 121),Z3754⟩,⟨Z631,(R Z1472 u30 30),(R Z2855 u120 120),Z3908⟩,⟨Z811,Z1606,Z3200,Z4040⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1058,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3519⟩,⟨(R u26 Z457 26),(R u57 (R u26 Z1244 26) 57),Z2626,Z3786⟩,⟨Z694,Z1530,(R u57 Z2928 57),Z3943⟩,⟨Z865,Z1658,(R Z3235 u64 64),Z4074⟩⟩,⟨⟨(R Z189 u100 100),Z1124,(R u48 Z2333 48),Z3579⟩,⟨Z520,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u101 Z2732 101),Z3833⟩,⟨(R u7 Z725 7),Z1558,Z3105,Z3967⟩,⟨(R (R Z914 u90 90) u114 114),(R Z1791 u43 43),Z3318,Z4167⟩⟩,⟨⟨(R u7 Z303 7),(R u71 Z1169 71),(R u48 Z2386 48),Z3653⟩,⟨Z574,(R Z1392 u123 123),(R u50 Z2772 50),Z3882⟩,⟨(R u48 Z771 48),Z1582,(R u121 Z3149 121),Z3998⟩,⟨Z952,(R u37 Z1912 37),Z3382,Z952⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
