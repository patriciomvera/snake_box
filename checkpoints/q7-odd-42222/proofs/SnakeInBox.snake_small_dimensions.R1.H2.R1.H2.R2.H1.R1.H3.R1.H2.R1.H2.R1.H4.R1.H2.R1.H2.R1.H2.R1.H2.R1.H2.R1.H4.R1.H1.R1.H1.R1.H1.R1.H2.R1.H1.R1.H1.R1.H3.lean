import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 94568469331996) (lf 286725) (lf 286725)) (lf 1335331) (lf 106115691405495) (lf 7449927727)) (node (node (lf 1302673) (lf 12482797626) (lf 1302673) (lf 1302673)) (lf 127005338443943) (lf 1486246156383649858) (lf 3326211)) (node (lf 117110136348821) (lf 7449468967) (lf 14564384921) (lf 3391797)) (node (lf 18143888236557) (lf 103366241173652) (lf 1876069) (lf 3211631))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 7084410014100092207262) (lf 974899)) (node (node (lf 10805715085) (lf 17047224384) (lf 10805715085) (lf 10805715085)) (lf 1333091880732508168) (lf 15101206673) (lf 3162383)) (node (lf 84023517546408279781031942) (lf 4362477615) (lf 1728667) (lf 3350935)) (node (lf 1302559) (lf 104465886920854) (lf 13208400242012121219110) (lf 3391869))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (lf 55528894275589) (lf 106115624206496) (lf 16712007896)) (node (node (lf 10403111059) (lf 2080847) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 12544182333624451366932) (lf 3195163)) (node (lf 48929945346057) (lf 106114751733905) (lf 123709890928797) (lf 3260747)) (node (lf 14966579351) (lf 106115557187741) (lf 136904835899561) (lf 12483354682))) (node (node (node (lf 11342651529) (lf 126455917625396) (lf 11342651529) (lf 11342651529)) (lf 125906229502117) (lf 1630279) (lf 16980476092)) (node (node (lf 46732801187861) (lf 2031840) (lf 46732801187861) (lf 46732801187861)) (lf 130304812884133) (lf 122610110881943) (lf 3309863)) (node (lf 972865490711117960) (lf 12550840499) (lf 1013431976714764496) (lf 3211609)) (node (lf 106113677910169) (lf 139100905971869) (lf 7315693645) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 106115691372719) (lf 8657952877)) (node (node (lf 1433759) (lf 15033909306) (lf 1433759) (lf 1433759)) (lf 127005875298467) (lf 6241755205) (lf 3490053)) (node (lf 7822230220957885309074) (lf 12819243183) (lf 123709622493337) (lf 3522869)) (node (lf 51129237020685) (lf 1499191) (lf 13134568224772871192612) (lf 3441009))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 29140078338083) (lf 70922862583841) (lf 811091)) (node (node (lf 14026940553) (lf 15301640259) (lf 14026940553) (lf 14026940553)) (lf 792726454291169416) (lf 14430150867) (lf 3326223)) (node (lf 118208171548823) (lf 35737416605713) (lf 51132995575837) (lf 3473729)) (node (lf 2080595991) (lf 11584834533905444192282) (lf 131407143297191) (lf 3506557))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063587) (lf 680003) (lf 16712007896)) (node (node (lf 29138736029715) (lf 126458065109076) (lf 29138736029715) (lf 29138736029715)) (lf 95669055742114) (lf 121510330671253) (lf 3391773)) (node (lf 10330320810210796666888) (lf 864788446778294416) (lf 192420910841886) (lf 3211601)) (node (lf 35736342749213) (lf 139100906021045) (lf 7315742763) (lf 14362001415))) (node (node (node (lf 24740957888517) (lf 102266795671606) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113556504708) (lf 126458200121478) (lf 17114710238)) (node (node (lf 117108257235091) (lf 16644866148) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488486564) (lf 999917878962077846) (lf 3457321)) (node (lf 1270031589472165906) (lf 12282388643) (lf 1013431976446263456) (lf 3318163)) (node (lf 106113677893785) (lf 9298023808194401632412) (lf 7315497005) (lf 102264782405656)))) (node (node (node (node (lf 89070240841860) (lf 15033663516) (lf 89070240841860) (lf 89070240841860)) (lf 11476967587) (lf 140200686117023) (lf 1657395038999380016)) (node (node (lf 2214731789) (lf 138550948364346) (lf 2214731789) (lf 2214731789)) (lf 1384489) (lf 6241755149) (lf 3178761)) (node (lf 17044108140563) (lf 16040452267) (lf 16711950553) (lf 3506487)) (node (lf 88521223397517) (lf 11437512784544503578646) (lf 1062977070778040516) (lf 3359091))) (node (node (node (lf 13221798021) (lf 16644374568) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 11806492703664705503264) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 2080835) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044931881915957384) (lf 14430134419) (lf 3522835)) (node (lf 118209782210711) (lf 3288670225) (lf 1567320846287601692) (lf 3227973)) (node (lf 6375596055) (lf 105016045559963) (lf 1071983720075411622) (lf 11274616839))) (node (node (node (lf 84122371432581) (lf 100067638165556) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436579) (lf 55531042021381) (lf 2072701)) (node (node (lf 46732801122323) (lf 15034138710) (lf 46732801122323) (lf 46732801122323)) (lf 11068262641749675245580) (lf 990909030104334484) (lf 3178785)) (node (lf 10330573015638421438472) (lf 3557187619) (lf 140202833862871) (lf 3424597)) (node (lf 35736342732817) (lf 106115557138605) (lf 1941613) (lf 15301640199))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 30239724216359) (lf 15638077639) (lf 8658067521)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 1433647) (lf 189121973354520) (lf 3309867)) (node (lf 10671595675) (lf 1482805) (lf 7181475939) (lf 3391845)) (node (lf 123708011454621) (lf 35738356244527) (lf 68726792233005) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 12013854883) (lf 140200551866543) (lf 1657395038864932912)) (node (node (lf 3288473609) (lf 15033958464) (lf 3288473609) (lf 3288473609)) (lf 10920688686960707141640) (lf 778319) (lf 3178765)) (node (lf 47830836387863) (lf 1450033) (lf 1827037) (lf 3440955)) (node (lf 8117288054694580748428) (lf 855784546461073558) (lf 1062977070777794724) (lf 3449251))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (lf 55528088969221) (lf 869299194305052832) (lf 7986798679)) (node (node (lf 82814444134824463330082835) (lf 15301640271) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 58827026571307) (lf 51133264076869) (lf 3424537)) (node (lf 7896026205551422750854) (lf 106114751783081) (lf 16980353237) (lf 3342663)) (node (lf 14966595743) (lf 846779546229620890) (lf 16712016103) (lf 12080021511))) (node (node (node (lf 11342520453) (lf 116560312827956) (lf 11342520453) (lf 11342520453)) (lf 99517145063557) (lf 14295801989) (lf 1711438235534573660)) (node (node (lf 46730922074117) (lf 138552827412566) (lf 46730922074117) (lf 46730922074117)) (lf 97318390292645) (lf 103367511432038939215151174) (lf 3424547)) (node (lf 720660063086346376) (lf 3691405331) (lf 17114587295) (lf 3359063)) (node (lf 10625612834976808763408) (lf 139101174472877) (lf 68726792478821) (lf 2031751))) (node (node (node (lf 94568470126724) (lf 16644489270) (lf 94568470126724) (lf 94568470126724)) (lf 88859811120685952352403462) (lf 972891882010476680) (lf 3227907)) (node (node (lf 117108257235077) (lf 17047715964) (lf 117108257235077) (lf 117108257235077)) (lf 3154468903) (lf 15101272279) (lf 3440941)) (node (lf 12550660251) (lf 1387137825643986964) (lf 15504023779) (lf 3539301)) (node (lf 123708011454609) (lf 34638576148527) (lf 16913375404) (lf 16644243480))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966515908636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 106115691405487) (lf 13503516619794991923246)) (node (node (lf 1433745) (lf 12482895930) (lf 1433745) (lf 1433745)) (lf 127005875314855) (lf 5436448837) (lf 3350935)) (node (lf 117110136283269) (lf 7449600047) (lf 136903762043033) (lf 3424565)) (node (lf 15944730714125) (lf 99517749035156) (lf 1603340847750594628) (lf 3285391))) (node (node (node (lf 78582687194285503361908741) (lf 11274838056) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 24741763391523) (lf 9371810785588751483038) (lf 1007715)) (node (node (lf 11879456909) (lf 14227767363) (lf 11879456909) (lf 11879456909)) (lf 1333091880732491784) (lf 5839167571) (lf 3211535)) (node (lf 100615582834835) (lf 35737416605737) (lf 122060556353690) (lf 3375425)) (node (lf 2214846491) (lf 855784546461073558) (lf 13208400238163494748198) (lf 3416479))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (lf 88253503491431971867082756) (lf 106115489988768) (lf 2040040)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (lf 96218878664867) (lf 12544200348022960848916) (lf 3244315)) (node (lf 18143619751945) (lf 864788446912544936) (lf 139103322218653) (lf 3293515)) (node (lf 8191210140627843104918) (lf 139101174472891) (lf 15638241449) (lf 1105987))) (node (node (node (lf 1155085) (lf 16644472884) (lf 1155085) (lf 1155085)) (lf 125905692565637) (lf 12027664488512300269574) (lf 16980345020)) (node (node (lf 46732801122309) (lf 16913268860) (lf 46732801122309) (lf 46732801122309)) (lf 130303739076749) (lf 999917878962176198) (lf 3375401)) (node (lf 1269787) (lf 12148170915) (lf 8302034753247350751392) (lf 3277149)) (node (lf 123705863954585) (lf 139100905906333) (lf 7315693613) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 6644129827) (lf 106115691372703) (lf 7449976913)) (node (node (lf 95668115996806) (lf 125356808634426) (lf 95668115996806) (lf 95668115996806)) (lf 127005875364007) (lf 7315497029) (lf 3514795)) (node (lf 7822230220957683957892) (lf 16040468655) (lf 16711885013) (lf 3359031)) (node (lf 10478164982626875818004) (lf 34638307581975) (lf 1603340847750348836) (lf 3457393))) (node (node (node (lf 11074117765) (lf 15033761832) (lf 11074117765) (lf 11074117765)) (lf 55528357404707) (lf 1441187619047604256) (lf 811059)) (node (node (lf 11879587985) (lf 15435874371) (lf 11879587985) (lf 11879587985)) (lf 1044931881915957412) (lf 1745107) (lf 3457297)) (node (lf 118209782161559) (lf 4362477613) (lf 68725718556701) (lf 3522881)) (node (lf 4228112411) (lf 11585104751532957909034) (lf 1071984270166999238) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 16644407340) (lf 22541666230281) (lf 22541666230281)) (lf 125905424130211) (lf 811075) (lf 8389615723)) (node (node (lf 46730922074131) (lf 16644735060) (lf 46730922074131) (lf 46730922074131)) (lf 102266259734699) (lf 990910679573217476) (lf 3440925)) (node (lf 10330573015638421454868) (lf 1466419) (lf 15101321431) (lf 3244369)) (node (lf 35736342749209) (lf 103916399599773) (lf 7449960491) (lf 14362402902))) (node (node (node (lf 42334217805837) (lf 12214362166) (lf 42334217805837) (lf 42334217805837)) (lf 1368103) (lf 14027382981) (lf 17114710206)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486540) (lf 999917328870719638) (lf 3522857)) (node (lf 1270046982769172498) (lf 12282388627) (lf 1013430876934635680) (lf 3342687)) (node (lf 123705863938201) (lf 9298010295745849426076) (lf 68726792429645) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 12013838499) (lf 105015911309487) (lf 1657385143260282928)) (node (node (lf 3288473613) (lf 17047175226) (lf 3288473613) (lf 3288473613)) (lf 26940786663461) (lf 7315496973) (lf 3211529)) (node (lf 30238247673875) (lf 12819226791) (lf 15101272217) (lf 3522871)) (node (lf 103914654638229) (lf 11437512780695877238806) (lf 1062977070778040484) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357437477) (lf 11806492703664705503264) (lf 1859763)) (node (node (lf 1204243) (lf 14227767375) (lf 1204243) (lf 1204243)) (lf 1044931881915941000) (lf 1728659) (lf 3227927)) (node (lf 6715326495144419672198) (lf 4362477585) (lf 15101305045) (lf 3342661)) (node (lf 6375858207) (lf 855787295844221098) (lf 136904835916005) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 102266661453876) (lf 92918464454789) (lf 92918464454789)) (lf 99517413531813) (lf 11953868503918561476612) (lf 68727732019293)) (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786292772) (lf 990910679573102740) (lf 3277089)) (node (lf 88520954929301) (lf 3557187603) (lf 123710025162911) (lf 3473749)) (node (lf 35736342700049) (lf 106115557138589) (lf 7315742821) (lf 15301927012))) (node (node (node (lf 95118293082253) (lf 15033876534) (lf 95118293082253) (lf 95118293082253)) (lf 56628003282983) (lf 14027366537) (lf 3162371)) (node (node (lf 99516339658901) (lf 17047535718) (lf 99516339658901) (lf 99516339658901)) (lf 3288719403) (lf 123709622509781) (lf 3326251)) (node (lf 102814874558611) (lf 1387137825643986964) (lf 6778806307) (lf 3424613)) (node (lf 106113677861009) (lf 35738356244511) (lf 139104127590573) (lf 15033630744)))) (node (node (node (node (lf 4630585349) (lf 17046929436) (lf 4630585349) (lf 4630585349)) (lf 15235080355) (lf 140200551866527) (lf 1007735)) (node (node (lf 5435957257) (lf 125357211287616) (lf 5435957257) (lf 5435957257)) (lf 1333091880732508196) (lf 909391) (lf 3195149)) (node (lf 47832447000599) (lf 35737416622125) (lf 1810587) (lf 3244351)) (node (lf 8117414157133615939732) (lf 104465887019174) (lf 1892455) (lf 3187075))) (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (lf 29140078338053) (lf 106115624304816) (lf 7986798647)) (node (node (lf 10134659219) (lf 15435874383) (lf 10134659219) (lf 10134659219)) (lf 32438613270563) (lf 51132995510293) (lf 3473689)) (node (lf 1253401) (lf 106114751766697) (lf 14832803997) (lf 3162443)) (node (lf 10671579287) (lf 855786745484361882) (lf 136904835915945) (lf 12214255623))) (node (node (node (lf 92919001391241) (lf 117659824472116) (lf 92919001391241) (lf 92919001391241)) (lf 125906229469349) (lf 15369543813) (lf 1711436586065690716)) (node (node (lf 46732801155093) (lf 17047404630) (lf 46732801155093) (lf 46732801155093)) (lf 130304007577771) (lf 103367511432038939215151126) (lf 3178789)) (node (lf 972865490711134356) (lf 3959840803) (lf 140202699579551) (lf 3408215)) (node (lf 88521357631641) (lf 139101174472861) (lf 59930565189677) (lf 16912449543))) (node (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 100616656707747) (lf 1044953874094915720) (lf 3252619)) (node (lf 117110136316053) (lf 4228243499) (lf 136904298930391) (lf 3457325)) (node (lf 12550627475) (lf 1387137825643986964) (lf 15369789603) (lf 3359079)) (node (lf 7084274890716363292816) (lf 34638576148511) (lf 1957999) (lf 138548666662936))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 2885984291) (lf 106115691405471) (lf 140203773452463)) (node (node (lf 1302663) (lf 116560715481146) (lf 1302663) (lf 1302663)) (lf 100617059360931) (lf 6241787981) (lf 3449251)) (node (lf 6641530511650192507012) (lf 11879702699) (lf 15101272277) (lf 3473717)) (node (lf 51129237069837) (lf 846776247694688404) (lf 1603340847750594596) (lf 3309935))) (node (node (node (lf 10000343173) (lf 11274936360) (lf 10000343173) (lf 10000343173)) (lf 29139809902627) (lf 1581121) (lf 1007699)) (node (node (lf 10805715081) (lf 14362001475) (lf 10805715081) (lf 10805715081)) (lf 92919941079177) (lf 5704933395) (lf 3244303)) (node (lf 118207768879251) (lf 26941055115281) (lf 1810525) (lf 3408193)) (node (lf 2214846487) (lf 1531963) (lf 131407277777095) (lf 3441021))) (node (node (node (lf 1630343) (lf 15033794604) (lf 1630343) (lf 1630343)) (lf 88255274378863047984037892) (lf 565315) (lf 2040024)) (node (node (lf 7748434236364146507923) (lf 15034122324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082665643) (lf 12544200349672429617172) (lf 3277083)) (node (lf 48929945329673) (lf 797232803100295312) (lf 139103053717661) (lf 3342667)) (node (lf 1318945) (lf 103916399665325) (lf 16712016041) (lf 14227767303))) (node (node (node (lf 24740957921293) (lf 138550545711156) (lf 24740957921293) (lf 24740957921293)) (lf 125906229436549) (lf 12027736546106338197510) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 2080992) (lf 86321931657363) (lf 86321931657363)) (lf 130304812884109) (lf 999917878962176150) (lf 3408169)) (node (lf 32437673631771) (lf 12148170899) (lf 1013431976714764448) (lf 3211615)) (node (lf 123708011454623) (lf 7084401006900703232156) (lf 8389501005) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 87650737709102135901454371) (lf 140200686117047) (lf 8657952817)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 6715398561535624495238) (lf 5167947789) (lf 3547567)) (node (lf 7822230220957885309060) (lf 11745452199) (lf 14564368537) (lf 3408183)) (node (lf 10478164980977407000588) (lf 11437260579116744491030) (lf 125909316706469) (lf 3482023))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 55528894275619) (lf 1441222253865320496) (lf 679987)) (node (node (lf 14027071633) (lf 2031683) (lf 14027071633) (lf 14027071633)) (lf 8560081976655523119240) (lf 14295916691) (lf 3358995)) (node (lf 100615985488019) (lf 35737416572945) (lf 68725718491165) (lf 3547567)) (node (lf 6375596059) (lf 11585104751532957909018) (lf 1071984270166999206) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 138550008840236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 99517413499043) (lf 1613893) (lf 8389615675)) (node (node (lf 29139004465171) (lf 138552693194836) (lf 29139004465171) (lf 29139004465171)) (lf 102266259726498) (lf 990910679573217428) (lf 3490077)) (node (lf 10330573011789929414664) (lf 3691421747) (lf 17114603743) (lf 3375445)) (node (lf 18143888220177) (lf 139100906021037) (lf 7181459499) (lf 1835015))) (node (node (node (lf 9887797112474236461060) (lf 12214460470) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239321546787) (lf 14564253893) (lf 17114579134)) (node (node (lf 117108525670547) (lf 17047519332) (lf 117108525670547) (lf 117108525670547)) (lf 8707709974640019669132) (lf 1777753) (lf 3195179)) (node (lf 87421711769747) (lf 12550824099) (lf 1859683) (lf 3514795)) (node (lf 106113677893777) (lf 1564735) (lf 68726792429613) (lf 10201096216)))) (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (lf 15235063971) (lf 105015911309471) (lf 13577380159482921353264)) (node (node (lf 5435957261) (lf 116561118134336) (lf 5435957261) (lf 5435957261)) (lf 22542605918217) (lf 663631) (lf 3227913)) (node (lf 47830433718291) (lf 16040452263) (lf 136904298930329) (lf 3359035)) (node (lf 121508719730837) (lf 11437512784544503480342) (lf 1044961022799544484) (lf 3228023))) (node (node (node (lf 1105927) (lf 17047027752) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 1441222253865205792) (lf 1728691)) (node (node (lf 1812111379) (lf 14362001487) (lf 1812111379) (lf 1812111379)) (lf 1400875) (lf 1744981) (lf 3375385)) (node (lf 7895918115861830975622) (lf 97318524526761) (lf 16980386013) (lf 3211591)) (node (lf 10805829783) (lf 855787295844221082) (lf 15638257893) (lf 11543085063))) (node (node (node (lf 92919001325701) (lf 12080144436) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552453) (lf 11953940561512599404548) (lf 14020102025499227553884)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 11068532859376786292748) (lf 1761367) (lf 3326241)) (node (lf 84122774184073) (lf 3959873587) (lf 140202833862815) (lf 3490133)) (node (lf 10625473221738958618640) (lf 139101174472885) (lf 8389501035) (lf 15436144742))) (node (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 56628540153895) (lf 15638143173) (lf 3187075)) (node (node (lf 117108525703317) (lf 16913465468) (lf 117108525703317) (lf 117108525703317)) (lf 3288719399) (lf 14564384981) (lf 3375405)) (node (lf 10537361555) (lf 169328347856932) (lf 7181492323) (lf 3457381)) (node (lf 123705863905425) (lf 35738356211759) (lf 16913375460) (lf 125354526933016)))) (node (node (node (node (lf 2483134469) (lf 94569274638376) (lf 2483134469) (lf 2483134469)) (lf 12013887651) (lf 140200551833775) (lf 974947)) (node (node (lf 5436088337) (lf 126456722931776) (lf 5436088337) (lf 5436088337)) (lf 10920688686960707141640) (lf 1712209) (lf 3244301)) (node (lf 47830836371475) (lf 35737416622121) (lf 1827027) (lf 3277119)) (node (lf 8117414155484147122316) (lf 104465887019158) (lf 61029808365607) (lf 3219847))) (node (node (node (lf 581639) (lf 11543273516) (lf 581639) (lf 581639)) (lf 55528894341157) (lf 106115624304800) (lf 7986667575)) (node (node (lf 10403094675) (lf 2031695) (lf 10403094675) (lf 10403094675)) (lf 58827831877675) (lf 12544200349672429731908) (lf 3490073)) (node (lf 18143619768341) (lf 97318390276241) (lf 16980353181) (lf 3195211)) (node (lf 12819095707) (lf 106115557187765) (lf 15638257833) (lf 12214919222))) (node (node (node (lf 10268844169) (lf 15033860148) (lf 10268844169) (lf 10268844169)) (lf 125905424130181) (lf 125908377182341) (lf 1711438235534458972)) (node (node (lf 29139004465157) (lf 15302656100) (lf 29139004465157) (lf 29139004465157)) (lf 130303739125925) (lf 103367511405016791359471638) (lf 3309861)) (node (lf 972861642219094152) (lf 3959840787) (lf 123709890961617) (lf 3490135)) (node (lf 106113677910173) (lf 103915996946589) (lf 68726792478765) (lf 2080775))) (node (node (node (lf 385041) (lf 17047142454) (lf 385041) (lf 385041)) (lf 127004935774371) (lf 1044953874766020744) (lf 3285391)) (node (lf 99516339626117) (lf 7449468971) (lf 123709622509721) (lf 3522861)) (node (lf 837756402579759250) (lf 169328347742228) (lf 15504007331) (lf 3359083)) (node (lf 8264866511433774596240) (lf 11732417495893935505438) (lf 7449960551) (lf 17046896664))))) (node (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (lf 3422855203) (lf 140200686117051) (lf 16040902830)) (node (node (lf 1433735) (lf 117660227125306) (lf 1433735) (lf 1433735)) (lf 127005338427555) (lf 5436448781) (lf 3482023)) (node (lf 7822122132367603810436) (lf 11879702695) (lf 136904298930389) (lf 3506485)) (node (lf 51129505521677) (lf 103366241058964) (lf 1603336999258325028) (lf 3408241))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 55528088969251) (lf 35738356162593) (lf 1007667)) (node (node (lf 11879456905) (lf 1835075) (lf 11879456905) (lf 11879456905)) (lf 128104447402149) (lf 5839151123) (lf 3260687)) (node (lf 100615985504407) (lf 3288703017) (lf 68725718556749) (lf 3440961)) (node (lf 4228128799) (lf 34638576050203) (lf 131407277777063) (lf 3473789))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 95119098552483) (lf 581699) (lf 16712007896)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 102815948431523) (lf 119311307530437) (lf 3326235)) (node (lf 48930482233353) (lf 864788446912544912) (lf 1826911) (lf 3178833)) (node (lf 18144022470681) (lf 103916399665309) (lf 1117020816129425576) (lf 14228185172))) (node (node (node (lf 42334217707533) (lf 17047126068) (lf 42334217707533) (lf 42334217707533)) (lf 8412490009117514285188) (lf 15503909063) (lf 140203773386943)) (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 6936768500368374268044) (lf 972895731106496662) (lf 3424553)) (node (lf 32437539397651) (lf 12550856883) (lf 1013431976714698912) (lf 3277151)) (node (lf 88521223381137) (lf 9298023808194401697964) (lf 8389500973) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 11208532131) (lf 140200686117039) (lf 8657936433)) (node (node (lf 1140957193) (lf 16644522042) (lf 1140957193) (lf 1140957193)) (lf 8486285992611741450374) (lf 7315628109) (lf 3383707)) (node (lf 1237015) (lf 12819226795) (lf 136903762026649) (lf 3424567)) (node (lf 10478164982626875768844) (lf 11437512784544503578662) (lf 130307766132933) (lf 3539313))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 1441222253865320480) (lf 13651140118577370775602)) (node (node (lf 14027202705) (lf 16912449603) (lf 14027202705) (lf 14027202705)) (lf 1044928033423917192) (lf 1761491) (lf 3490067)) (node (lf 118209782145171) (lf 4362477609) (lf 1567303803253391388) (lf 3178821)) (node (lf 4228112407) (lf 11585104751532957843482) (lf 1044962122311188646) (lf 10469212167))) (node (node (node (lf 9740061023700435124228) (lf 17047060524) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125905692565667) (lf 55531042086981) (lf 8255266875)) (node (node (lf 46731190509587) (lf 17047388244) (lf 46731190509587) (lf 46731190509587)) (lf 1417261) (lf 972894631594852500) (lf 3522845)) (node (lf 10330573015638421454856) (lf 3959857203) (lf 15101321375) (lf 3391829)) (node (lf 35736342732825) (lf 139100906021021) (lf 109412288176133265261609002) (lf 1835143))) (node (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56627600613411) (lf 14564335815) (lf 140203706269886)) (node (node (lf 117110136283283) (lf 16644882534) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488437388) (lf 48934106603545) (lf 3244331)) (node (lf 102815008792731) (lf 12550824083) (lf 6913040483) (lf 3375461)) (node (lf 123705863938193) (lf 35738356244535) (lf 59930162339885) (lf 116558433779736)))) (node (node (node (node (lf 1409359877) (lf 16644276252) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 140200551866551) (lf 1657395038999150640)) (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (lf 26940786663433) (lf 647239) (lf 3293449)) (node (lf 30238650343447) (lf 16040583343) (lf 16711884953) (lf 3391803)) (node (lf 6936696433977169445004) (lf 93696104730988573316399126) (lf 1062975421309026468) (lf 3252619))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (lf 55528894308389) (lf 106115691421857) (lf 15168323762)) (node (node (lf 1812127763) (lf 1835087) (lf 1812127763) (lf 1812127763)) (lf 32438747504683) (lf 51132995624981) (lf 3408153)) (node (lf 7896026205551489900678) (lf 106114751783085) (lf 15101304989) (lf 3227975)) (node (lf 12819112095) (lf 855787295844155546) (lf 128108608659625) (lf 11543830572))) (node (node (node (lf 10268778629) (lf 12080242740) (lf 10268778629) (lf 10268778629)) (lf 125905692598437) (lf 15369674949) (lf 1711438235534573676)) (node (node (lf 29138736029701) (lf 16644751446) (lf 29138736029701) (lf 29138736029701)) (lf 11068532859376786243596) (lf 48934106587159) (lf 3359011)) (node (lf 119307280507029) (lf 3691405347) (lf 17114587351) (lf 3539285)) (node (lf 10625612834976808796176) (lf 106115557073053) (lf 7315742765) (lf 2031623))) (node (node (node (lf 94567664820356) (lf 126456051843126) (lf 94567664820356) (lf 94567664820356)) (lf 56628540137507) (lf 14564237449) (lf 3195139)) (node (node (lf 99516071190661) (lf 2081016) (lf 99516071190661) (lf 99516071190661)) (lf 4228259887) (lf 136903762043093) (lf 3391789)) (node (lf 12550643867) (lf 169328347856916) (lf 6913024035) (lf 3506533)) (node (lf 123708011454617) (lf 35738356211743) (lf 15906668716) (lf 126454038577176)))) (node (node (node (node (lf 4630618117) (lf 98967321215016) (lf 4630618117) (lf 4630618117)) (lf 8338730055520019054755) (lf 140200551833759) (lf 974931)) (node (node (lf 82209907429036952849055752) (lf 16644571200) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1333088032240467976) (lf 1513254010252525584) (lf 3326221)) (node (lf 47832447049751) (lf 3288719401) (lf 1826971) (lf 3326271)) (node (lf 8117414157133615890572) (lf 100617260679318) (lf 13208400242012121219142) (lf 3375485))) (node (node (node (lf 1122439) (lf 11543371820) (lf 1122439) (lf 1122439)) (lf 55528357404677) (lf 869299194305052832) (lf 1684411688424226870)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 10994736874783114616866) (lf 12544200349672429731860) (lf 3522841)) (node (lf 18143619768329) (lf 106114751766673) (lf 139103322218709) (lf 3244363)) (node (lf 12819095703) (lf 106115557187757) (lf 16712016101) (lf 12482723847))) (node (node (node (lf 11342585993) (lf 125356405981236) (lf 11342585993) (lf 11342585993)) (lf 99517413499013) (lf 125358554259588) (lf 16980476124)) (node (node (lf 46731190509573) (lf 15436873830) (lf 46731190509573) (lf 46731190509573)) (lf 130304812884139) (lf 103367511432038389123694614) (lf 3211559)) (node (lf 972865490711134344) (lf 12282405043) (lf 123709890961569) (lf 3539287)) (node (lf 123705863954589) (lf 139100905971885) (lf 8389501029) (lf 2080903))) (node (node (node (lf 9961593105864873607174) (lf 105565599039546) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617059377319) (lf 1044953874766004360) (lf 3293443)) (node (lf 117108525670533) (lf 4228243495) (lf 16711885015) (lf 3375413)) (node (lf 1286173) (lf 103366241173668) (lf 126459139874978) (lf 3441003)) (node (lf 8265006124671624741008) (lf 11732412989545260630046) (lf 7449960495) (lf 92369446043676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132a47dc32b0859 0x96400848fd88ae 0x77c04548ff8492 0x1e8c380490183de) (w 0x241638583909207 0x1c0a483c64d0cad 0x14fc32f49098d0a 0x19e43cb873e9217)) (q (w 0x1d3a486c0030902 0x105c1f2490f8f46 0x1a343954911881a 0x244e1a683768e57) (w 0x1c1448ac78d0ee9 0x19e248cc585122f 0x19ee00186798cf6 0x1fc33b879d0d45))) (q (q (w 0x59c0b2891b8006 0x63c0c58069123b 0x24863cc8726923f 0x99a491c2150afd) (w 0x1c2a492c007001e 0x24a639189278f5a 0xc8c13a842b071e 0x1eb43bd492b8c76)) (q (w 0x143e28786448ef7 0x1c943d0c7a30f41 0xdda497c42f125b 0x1a2c3aa4931869e) (w 0x24d648487a49267 0xd3c49bc65b06ee 0x24ee11b83749273 0x24f60f281f90115)))) (q (q (q (w 0xdd249fc23d06e9 0x7cc0454941845e 0x1a0c35441e183c2 0x1aa639c868380fe) (w 0xe124a1c07305dd 0x1e6c34849458202 0x1a4603f804f0d42 0x22a3c8c7910c5d)) (q (w 0x14ac32c494783ea 0x3a425684cc9293 0x253649987069297 0x1ada4a7c7ad0f3d) (w 0x1c0638089518f46 0x1a343844953829a 0x255625586368e13 0x42387c7990e1d))) (q (q (w 0x424abc0ef0206 0x10d24acc25104ca 0x16dc2d6495b839e 0x12b431b495d8af2) (w 0x25861af839c92bf 0xeb24b1c02d0021 0x1a34389496582c6 0x259e091839c8e27)) (q (w 0xe024b4c0ef0021 0x1e1a4b5c36501de 0x24b421a496d8f42 0x25c62d9864292df) (w 0x198a4b9c53f0999 0x14e433149758a8a 0x25e62a084cc92ef 0xe6c1cf81bf0269))))) (q (q (q (q (w 0x1a8c3ce873c92f7 0x1ad24bec07f0902 0x1912385c70b0f5a 0x15ec31b497f89ee) (w 0x1b8e49386e29303 0x19224c1c3ef1255 0x16cc32049858b82 0x26262a88668930f)) (q (w 0x23b646e88ed11a6 0x23824c5c54d0cd1 0x140446b498d83ee 0xf54331498f8a2e) (w 0x264e2df86489323 0x232a3b9c7990ee5 0x23824cac5170a1a 0x145c32449978a26))) (q (q (w 0x1bb63ce86ec9333 0x1be24cdc9030e49 0x39c1c0499d8f32 0x17144cc499f86ca) (w 0x26764ce87029343 0x1b0237bc7a30ded 0x119c2d746c18f3a 0x2696295865a9347)) (q (w 0x264a4d3c55109c9 0x128c26049a98a2e 0x26b622f847a9357 0xdfa4d7c5c50c91) (w 0x101c1da49b186c6 0x26d6124837e9367 0x1dc24dbc2b50771 0xce404547718f46)))) (q (q (q (w 0x1bee3c686fa9373 0x1a3436749bb8f4e 0x26f634387048d9f 0x26fe13d8369073d) (w 0xc244e0c1b70115 0x27163b687a89387 0xdf2202c4050115 0x13043aa868b0e0e)) (q (w 0x272648b8586938f 0xde24e5c40d0cd5 0x115c2ca49cd869a 0x27462858648939f) (w 0x195a4e9c78d0f4d 0x19224ddc2d71376 0x189432c46498a22 0x193432c49d58986))) (q (q (w 0x2766295867113af 0x139a4edc3ef1111 0xfbc21549dd88ce 0x27861e6897693bf) (w 0x19b24f1c67111e9 0x14443f949e58372 0x27a61ef837e93cf 0xdf24f5c41f0739)) (q (w 0x1b224f6c4351336 0x9344f446c98f46 0x27c6126838493df 0x198a4f9c5790b21) (w 0x1c141be49f587b2 0x10d24fbc7750d0e 0x92c15749f99336 0x27f6187808a93f7)))))) (q (q (q (q (q (w 0x27fe1b7836d0021 0xba2500c54d0ac9 0x25342604a03858e 0x281e13f808a940b) (w 0x22a504c4010739 0x10f4505c40f0822 0x283e0f58898941b 0x198a508c3db0cc5)) (q (w 0x28562a18a1387c2 0x20ca50bc5430cc5 0x105c1ce4a198ce2 0x28761e786629437) (w 0xed41dc81b713f9 0x1016201840493fb 0x159250fc2c70771 0x91c1544a218aa2))) (q (q (w 0x28962a8866c9447 0x289e20c841b0115 0x2392514c34f06f5 0x78c0dc81b70cda) (w 0x7a60f48a0e9457 0xeca366c68b0d99 0xf141da4a0f8826 0xd541f783ac945b)) (q (w 0x1cf639e8480945f 0x1642518c5c50c85 0xb145074a3388ae 0x5bc20a83b4941f) (w 0x283e507808b082b 0xeca51ac6270cb1 0x1d544ea4a37858e 0x1c1c342868b0f4a)))) (q (q (q (w 0x1e643a8468b8e06 0x23a23aac7a50ea3 0xdd24eac863046e 0x28ee2c38a39922e) (w 0x76e0f381db0115 0x5f251ec4a309b5 0x1e643d24a3f837a 0xdec49a86569483)) (q (w 0x16f42344a43869e 0x291e2b78584948b 0x2772524c34f06e9 0x1cec2404a4b8256) (w 0xc2c045473b8cea 0x1034336430b8156 0x293e07c84ce949b 0x1c52528c4ab0995))) (q (q (w 0x49c045494f929e 0x152c25784e294a7 0x97422e859494ab 0x115c2da859494af) (w 0x12ac2684a598af2 0x6e4055808a94b7 0x297612e82ae8373 0x297e35387830e39)) (q (w 0x127a530c07f07fe 0x1fc35086750e8e 0x27414d82ff0ceb 0x29961b0837e94c7) (w 0x299e0f983410881 0xdf23acc7ad0eb1 0x141c2694a6981b6 0x9d414d4a6b8a7e))))) (q (q (q (q (w 0x29be311865694db 0xec1c94a718b0a 0x24b42164a738072 0x19341f78a758cae) (w 0x21242dd881c94ef 0x162c2b7823d046e 0x19c453b4a798b06 0xe3a53dc32b0bce)) (q (w 0xe7a53ec63b04ea 0x78c4a34a7f8256 0x251e1a7894083c7 0x2a0632d86230b09) (w 0x1a1434387a50eea 0x1ae2342c7030e0a 0x52c21589219242 0xe7c1cd810f07da))) (q (q (w 0x2a1622d85949507 0xe3a543c76d0d79 0x1d02544c27107f2 0x1d8c33ec4810cfa) (w 0x2a2e11882a28e83 0x1302546c27b0735 0x16dc2c94a8f81b6 0x2a4e095839c9523)) (q (w 0x191254ac5150c89 0xcac21a45038a06 0x15bc2f18584952f 0x16142b788f29533) (w 0x4ac2734a9b8b72 0x2a7e3b886e4953b 0x10ba3a7c9510e9d 0x1cfc2404951839e)))) (q (q (q (w 0x2a8613083848e7f 0xe6a373c7990dcd 0xc141654aa38506 0x1a1e34386e8860b) (w 0x1902552c5110c89 0x1c3c53e4aa78b72 0x46c4824aa98e4e 0xe02347c68f0c7a)) (q (w 0x245c1bd49058202 0x1a8e351807e9557 0x1ae2346c68d0d7d 0x177c32b46b98f32) (w 0x1af64e286bc8d7f 0x1dd24e2c3d106fd 0x195c2c1877593a6 0xcfc19b808a93a7))) (q (q (w 0x46c31e8390955b 0x2ac613d897a955f 0x195c559c96d0c31 0x2ade27d8644956b) (w 0x196c3aac755097d 0x1ba64de86e89573 0x27324dec62d097d 0x44c48d49cd846e)) (q (w 0xd341ba4abb822e 0x2afe31284be957b 0x2aba560c46714a9 0xfbc1aa842b1252) (w 0x2b16030847a9587 0x196c563c7750b09 0x312564c6270c56 0xc4c4e04acb8962))))))) (q (q (q (q (q (q (w 0x148a4e0c39f073a 0xd341c94acd8a72 0x2b463808376959f 0x2a7c2c24ad382a2) (w 0x10d254fc56f14da 0xe8a56ac14f1242 0x8dc1514ad784d6 0xd841e2838495b3)) (q (w 0x2abc494842e95b7 0x1d163a2848095bb 0xddc4a6c94d097d 0x1a563cb869495bf) (w 0xa398c7970e61 0xac2570c79b0ce6 0x5cc0cd4ae380be 0x2b9e163821e95cb))) (q (q (w 0x1c0e3818a410cb1 0xdda3e0c7c10115 0x187c56f47038e06 0x16452e4a418c42) (w 0x146628c866c94bb 0x2c2574c4a309b9 0x4ac0af4aeb80b6 0x107420f808a95db)) (q (w 0x26e61a089b895df 0x20b2578c34d1281 0xdd2579c23d045e 0x22a57acac90d0a) (w 0x22a204c40b0812 0xb40854af7837e 0x2bee091815895f3 0xe741cd8127140d)))) (q (q (q (w 0x2bfe25184be95fb 0x1392580c5d10b31 0x1ba414d4b03824a 0x101c21f4b0586f2) (w 0x146c1da443f877e 0x65c03a89fe960f 0x29f2583c51b160e 0x8dc4234b09869a)) (q (w 0x1a9e3c186a69617 0xcc41fe8a5f00fd 0x119c27443fd863e 0x297e07087028f07) (w 0x1fc350879b0da1 0x86610c86368da3 0x283e1e58367141d 0x1022586c06102c1))) (q (q (w 0xe62587c40d0fbe 0xd9c1ccc0410086 0x13a23e0c7c10116 0x1d5432c4b118256) (w 0x2c4e18a86068eab 0xe724dec9bd06ed 0x19e43614b158262 0x31233cc1690006)) (q (w 0x1eb43c846c38966 0x2c5e0b983b48f23 0x1b6a58cc177076d 0xc12286730f36) (w 0x2c6e097839c8ce7 0x161258ec1770769 0x15ec10f4b1f8c56 0x270e05589c29643))))) (q (q (q (q (w 0x1bfc38ac7ad0e29 0x14c1544b23875a 0x2c9e16682e6964b 0x19ea33bc6770005) (w 0x2ca61a98351046a 0x1fa52fc52b14bd 0x119c56246a78d4e 0x128c08d84da958b)) (q (w 0x2cb62b785a09657 0xb22597c4a10115 0x10c1464b318622 0xa3e021828e851b) (w 0x4ca09bc041026d 0x10409c41338082 0x4d602081348273 0x4824f7c36313dd))) (q (q (w 0x125424f41218072 0x118e01e8462893f 0x132232c03d08c9 0xdc027404d806e) (w 0x114e2228452809f 0x180a2a4c4990a91 0x111422a46038936 0x9e601d827888ab)) (q (w 0x2caa566c4ab1599 0xdc3484b2b89de 0x2aee01c8aba8d23 0x298a1fec32f07f9) (w 0x1a040014a63892a 0xe33f80028d03 0x1fa011c6890045 0x1a8403f467f8d4a)))) (q (q (q (w 0x27e355809e80ff 0x2e2344c6af0171 0x1ac405c46a18d5a 0x1a9636c820c8173) (w 0x1202106c6d70419 0x1df42e744818e86 0x173e3bf85ce8d57 0x18fa317c7930c5d)) (q (w 0x1eb4350463f8f2a 0x8363d6820c8d43 0x1e2a355c7ad0d55 0x1e3404f46ad8f1a) (w 0x1abe3b6875c813f 0x1a22011c76d0045 0x1e8c38b46898eda 0x1a963cc86a48d63))) (q (q (w 0x1baa36bc72d0df9 0x1cb405c46d98e5a 0x1fe3cd807e8173 0x19da34dc79d0d35) (w 0x1e7439e46778f3a 0x1bf63cb87368dd7 0x18fa359c7970d65 0x1da434b463f8f2e)) (q (w 0xe3b480028d2f 0x1a7a240c7690901 0x1c84363469f8e42 0x1b5639086d48d8f) (w 0x1c7a379c7210de5 0x1c8434047178e42 0x118e22384628d03 0x118a232c44708c9)))))) (q (q (q (q (q (w 0x125c2324463892e 0x1c7e3e1801088cb 0x42390c0450021 0x1ecc008472d8f6e) (w 0x1cf63ef80108e6f 0x423a1c7d30021 0x1f2c008475d8faa 0x1db63e380108ed3)) (q (w 0x423bec7bd0021 0x1f3c008477f8fb2 0x1e3631e8b2a8f17 0x290a3c9c3551305) (w 0xf2c58347958c9a 0x1e660d38a628f2f 0x1b6c39f85eb0489 0x42122cae10cf6))) (q (q (w 0xd341c7417b82f6 0x1e6e1a683908db7 0x1cfa3cec63509a1 0x197432b852d0c96) (w 0x22c0b783b68f47 0x15c43c847ad880a 0xcdc19f87ac8f67 0x105c1d947ad877e)) (q (w 0xd4c33d47b786ce 0x105c1dd435186a2 0x240c38647c386ce 0xd343cd83770f8f) (w 0x12ac2a685228fa7 0xc842ea897c8fab 0x22dc3e6891a8fbf 0x186c1d54983914e)))) (q (q (q (w 0xd5413882b7071e 0x230c27d88c49487 0x298e0e783231586 0x1862583c0810689) (w 0x261c24e87f50bc6 0x1fdc3f987f58ad6 0x1ca449386ad14fa 0xd541f7842d0e46)) (q (w 0x1f943f48323130f 0x2cce49081509657 0x193c25f85290e89 0x2aec15b83ab0c4a) (w 0x44c06a83550d02 0x22ec4558aba966b 0x1a92455c6410b72 0x88c15d838f0c3a))) (q (q (w 0x1e4c52188ab04da 0x1c8c38a892706aa 0x54402580490296 0xc8c21a87270d72) (w 0x2232352c1cf01aa 0x22ae0e7892b154e 0x8cc15c85db05a5 0x130429484550e7e)) (q (w 0x1cbc455862d097e 0x35455d867b15c2 0x220c44081130646 0xae41ab88aa8573) (w 0x1c9448786f70d4a 0x5440258049006e 0x10d439386b90296 0xae606a81cf0646))))) (q (q (q (q (w 0x220c55d82230535 0xfbc1fa838b1102 0x12c02486e70572 0x1c9c35c814b02a2) (w 0x3540e78323086a 0x29f455388488573 0x8cc47346a5924e 0x19042dc85bf0546)) (q (w 0x17442c241418282 0x264c32f85b911ce 0x52430e82950c82 0x3540a08391071a) (w 0x2a9c478414186aa 0x154447b41418282 0x235c4708565052b 0x13bc1f787930282))) (q (q (w 0x1c943b88723124e 0x10d439386e70d72 0x29b20a0c323039e 0x16e4445888d0466) (w 0x50444786411326 0x73c21a87270dce 0x261c3fc47938646 0x1e4e19187930fd2)) (q (w 0x2544352c6a50e45 0x20ec3f2835507de 0x2a623c9c7931096 0x21d443b88818466) (w 0x1dc432089930b72 0xc8c0e784350e4a 0x22ee19386189157 0x21fc448899110a5)))) (q (q (q (w 0x23d44c8886291cf 0x291a495c645113e 0x46c46849878466 0x10d439386b90296) (w 0x204419180d5039e 0x2b86276851109fe 0x2cde46b84f911c1 0x223c40b81cf1586)) (q (w 0x217259cc32315c2 0x19b259dc8991322 0x2abc3c683ed0a8e 0x2cfe4938759167b) (w 0x238a59dc5111675 0x2cee59d8b418a22 0x21125a1c51110e5 0xf7c3314b458a22))) (q (q (w 0x1f9a5a4c853168f 0x2d363fd8b4b968e 0x2ec46b89dd11dd 0xe045578a7d017e) (w 0x1dfc3918365124e 0xfbc1ef89ef12a2 0x223c40b886306aa 0x2d3e32288f50ff2)) (q (w 0xf7c5a8c4ff10b5 0x1c8c4938aaf0cc6 0x2d4e1f7835512a2 0x2d245a98b471005) (w 0x2abc27f88d8968f 0xfbc2178723124e 0x206444881cf06aa 0x2cda5a3cb4d168e)))))))) (q (q (q (q (q (q (q (w 0x25443918927155e 0x223c40b835507de 0x2cde5a78b470ff2 0x138a5a3c3230859) (w 0x284c3f34b4d8c62 0x214e5098852969f 0x17442b5849d0c31 0x2d4c2dc88de96a7)) (q (w 0x1ca435683230c82 0x2d1c391892714fa 0x2d5632f83ef06aa 0x2d545708a631019) (w 0x25445a286a494c7 0xfbc1aa8a631002 0x1a944f38b2a8d4b 0x2ce43c982b88d4b))) (q (q (w 0x201c41d88850fd2 0x13fc32242b98d4a 0x198c1f0885b0d4b 0x2d1c3918927155e) (w 0x20da3c9c3ef06aa 0x214c5a787931426 0x2abc5a842b98572 0x200c4a88723124e)) (q (w 0xae4322866307be 0xae45a583ef06aa 0xe023c9c2b91692 0x1e2c401c36501d6) (w 0x298e1f1866290a7 0xdfa15cc2b90f26 0x23623c9c363049a 0x15942a385510f1a)))) (q (q (q (w 0x1c4435788f911c6 0x154447c4ae18ff6 0x2abc46c88e30aca 0xfbc1aa87fb15c2) (w 0x1902570c8cd1682 0x2d262dc8b2b89fe 0xae615c8ae11121 0x1c94570c32f0859)) (q (w 0x3841bb8b4b9206 0xd343f78a630fc2 0xfbc5a547e187de 0x2d4606d8376969f) (w 0x2d4440680d306ed 0xd343f08a63169e 0x1c9448189408fc3 0x21025aac7e5168e))) (q (q (w 0x2d545a78b511282 0x1f861a683ef0fc2 0x10bc21a83f707f9 0x201c48181cf0e4a) (w 0xd3433183e316a2 0x221a441c8830f7e 0x19b451285470f1a 0x10b444483ed1126)) (q (w 0x1bfc48187590e4a 0x220c41d8b510646 0xd343f088850fd2 0x220e5a589308fc3) (w 0x1fec44880db07de 0xae615c87e1119a 0x1f8607e80eb0efd 0xe1c0cf82e30cc9))))) (q (q (q (q (w 0xb8e4f783df0fc2 0xa34183830d05cd 0xcbc30885fb0b62 0x174446b88ef08ce) (w 0x1ab43328aaf14fa 0x1ca43198029124e 0x25444f483870e46 0xb8c59b881704be)) (q (w 0xe243fc83df13de 0x218c44783ef06aa 0x13a2171c2b911ea 0x119c08788e1052a) (w 0x73c06a81410296 0x23bc5098b39102e 0x1ae45578a7d11ae 0x2d1c3918727124e))) (q (q (w 0x23d443182e31096 0xfbc1aa87f91196 0x220a0a0c2b9111e 0x223c1f7814101b6) (w 0x50615c88cb0ff2 0x1fcc19385110fe9 0x1bfc4938a7d0fee 0xd544a087050d5a)) (q (w 0xa563f389f50fca 0x17442fd83270c21 0xfb43fe865f0cd6 0x250438286ad052a) (w 0x27d43f287e706aa 0x24aa14ac7eb1322 0x13fc44b42b99676 0x2d4437f8927155e)))) (q (q (q (w 0xb8e1aa88950c8a 0xdcc50880d31019 0x13ec51046659206 0x213c42188450fcb) (w 0x1f9440747e7955e 0x2d4a3f5c8111036 0x59c4c187f58a22 0x22d459a488382ca)) (q (w 0x2d4c27684fb114a 0x29cc08981171306 0x220c1d6861b0fa6 0xaec3f5806500d2) (w 0x174419382d705a6 0x1bec383893301b6 0x8bc55787050d5a 0x1bfc49387151486))) (q (q (w 0xb5a441c35516a2 0x1f9a495c32500ca 0x2d4437f89271106 0x198c1ed83d906aa) (w 0x24741d647e78cbe 0xaec55d879b0c36 0xb5c169806500d2 0x1c1437d86ff0e2a)) (q (w 0x220e1aa80d306e6 0x1bfc38a8a43064e 0x34c33283730e1a 0x22cc420880d045e) (w 0x17443f387c51146 0x198c32f83d907b6 0x2262171c35505c6 0x151c3c68897144a)))))) (q (q (q (q (q (w 0x2112332c8a10cda 0x1e343f3c843144a 0x2286427866d0a8e 0x19b42a3878d0fd5) (w 0x44c35047eb9036 0x1f2448d46a1894a 0x2d4c27d88a5116a 0x12fc0c3814a923b)) (q (w 0x254627784a30236 0x1a43508983123a 0xe9c15d87eb00ca 0xd5419382d705a6) (w 0x17441fc83fb07da 0x12414f43a78eb2 0xaec2bb820c8fd7 0x53414b82d68aef))) (q (q (w 0x13bc08d89510726 0x8bc1d342978c7a 0x19941ec83db1142 0x2a1c49986fb0d5a) (w 0x1bfc38387050eb2 0xfb41aa80db16a2 0x1d121d3c65f0cc6 0xb5c169806b057a)) (q (w 0xc9c1fd83f90d06 0xdcc38286fb1256 0xf6c117880d01a6 0x22cc44a89f51082) (w 0x17441d387c51146 0xae417186630cbe 0xa561aa8141052a 0xb8e221833f1419)))) (q (q (q (w 0x220c1b9c5d10cbd 0x1bfc49387151486 0x218c40b822f128e 0xc9c33183d507b6) (w 0x1fe445e87d7115a 0xe9e44f89f51096 0xb442e4848b0e89 0x52c0e686830632)) (q (w 0x46c4a88297151e 0x289446b84ef0946 0x249c54389330df6 0x1bfc383870511c2) (w 0x36c11789470882 0xf541ed8863102e 0x23dc4fa884b0cc6 0xe9c1f683fb07f2))) (q (q (w 0x232c3fc87d7117a 0xd5414a889f115a 0x1f9444442958282 0x2abc4438893052f) (w 0x36c1bc86ff124e 0x27d441d822f069a 0x1e3414b888685a3 0xfb4449866d0a8e)) (q (w 0xde437f875905a2 0x20ec1a680db045e 0x22143f489f511ce 0x50414a887f111e) (w 0xa5e10a8636852b 0x1192168c4ff1325 0x12c1d3c67f0dfa 0x5341fd83f904ea))))) (q (q (q (q (w 0x2a1c557839309ba 0x1bfc38389270eb2 0x122e08d863d06aa 0x236427784a316a2) (w 0x36c47c88e30fca 0x224447a83550572 0x23343ed88bf0ff6 0x159a0a0c141052a)) (q (w 0x279c3224295893a 0x19962fd86108573 0xdfa3f4c44d0b0d 0x24083480d86be) (w 0x16cc2c94883801e 0xc4c14748858af2 0x1ad63ac86b49143 0x20e44028b431155))) (q (q (w 0x214433183df07c2 0x239e0e788109157 0x6fc47cc0bb0269 0x2c4a48ec39b073e) (w 0xe6c40d866b0b4e 0x10b421a83ed039e 0x279e119858492a3 0x200440a89871025)) (q (w 0xa3c4418382930f 0xe7414d83130442 0x52c541810f04d6 0x16e42df898701aa) (w 0x1444276835f11ce 0x1ae4373865f0ba2 0x254439287270ee2 0xf7c1f086450c86)))) (q (q (q (w 0x220e331832f06be 0x21744a8c54d0cd9 0xcbc21683ed10ce 0x18442fd898a93eb) (w 0x2174433865f0ba2 0x220c4fa87290d5a 0x220e15c832f1156 0x1914455c5111131)) (q (w 0x220e441866307aa 0x27d6322851110b9 0x27b20a0c1411106 0x284641d8883845e) (w 0x197a521c9f91261 0x290c5088b138be6 0x7c246806c9423 0x1fd44684b35951e))) (q (q (w 0x1a6c2778b348feb 0x2114351822f05ae 0x190428887cd116e 0xb4459bc7f50946) (w 0xfc432f85d10be6 0x1bec3568725085a 0x1c1c38289031266 0x2ce619780db1262)) (q (w 0x2ce459dc6491111 0x28440e581d3039e 0x27b2508c32f01b6 0x2ce6521888b046e) (w 0x199640d86650cd5 0x19941f18b2b166d 0xfc4331865f0ba2 0x1ab4392842d07da))))))) (q (q (q (q (q (q (w 0x1c1448189330df6 0xcbc06d89310e0e 0x72c0e981cf1676 0xcbc06d8a111672) (w 0x19ac11b8a9a8ccb 0x532476c4d511da 0x1fc508c039006e 0x2a3c241849f0e8e)) (q (w 0x23b43fa84ef0946 0x186430884950bf6 0xfb41f8865f0ba2 0x24543568725085a) (w 0x1c144818a871266 0xcbc06d89310e0e 0x10b424687988feb 0x1c9416b8a790c32))) (q (q (w 0x1a1c37d89150d5a 0x29a42f187051206 0x201c11b8a631076 0x73c3fa87bf1116) (w 0x16fc59c81cb03a6 0x199606d832f0cca 0x19023dfc22f1615 0x1fd633183d91156)) (q (w 0x15bc403c3730b09 0x8dc44ec5b9113a 0x1c1448a889c9157 0x226c1a7823716a2) (w 0x2c4c33183d910fe 0x44434447f58fea 0x19ec34184a502ce 0xadc15e873f0e8a)))) (q (q (q (w 0x44606d834f0576 0x21fe135810f0745 0xb5c169806b0221 0x16fc321489d8076) (w 0x226e455889a91db 0x1674455c5851151 0x261c24a88df113a 0x21143df86190c22)) (q (w 0x16742f188dc8b3b 0x16e43228511108a 0xa6c44d866307b6 0x1efc151804b0092) (w 0x16e42b7888c8b3b 0x222c41d85e30b0a 0x1a1c38386430b3a 0x1c1435689150df6))) (q (q (w 0x1fd447687bf06fa 0x167615c80db0cca 0xc9c41dcb450c89 0xae433287f50b3a) (w 0x10f42058aac8573 0x1cec34c459d8886 0xb5c169806d057a 0x1ac03481108ccb)) (q (w 0x1c1c49582d705a6 0x8bc53487050df6 0xde43168a8e8223 0x1de43bb87091266) (w 0xae40a047f58b0e 0x191428888c48283 0x222e4cd83748573 0x16b20a0c1410571))))) (q (q (q (q (w 0x161414d856d04d6 0x19a42a688e0911b 0x174430888f70bf6 0x10d439486ad0cbe) (w 0x205c44f832f039e 0x1fe433183d507c2 0x174c2b885849137 0x22b42e881108ba7)) (q (w 0xc9c32f88bd0fae 0xf641ed884b102e 0x218c3fc88cb0cc6 0x2cd41b982d68223) (w 0x1a6c46b84ef0946 0x23dc351822f144a 0xf8c1f683f11096 0x23843318817085a))) (q (q (w 0x73c49986fb0e4a 0x1c1448181cb03a6 0xcbc4988a430e0e 0x22f43eb8111113e) (w 0x1fe4465886301b6 0xdce1f188168223 0x504447889b0221 0x5061a78b508223)) (q (w 0x2a9a44dc5111325 0x3c09a489d8a22 0x2d043224987851e 0x44608888f51487) (w 0x20aa2cec3d90b39 0xe1a531c6450a22 0x298c4184a9b84be 0x1baa088c11114c7)))) (q (q (q (w 0x2c2e2e9858b089e 0x1152589c6d103ad 0x129425f84c10912 0x1fc351872f0cee) (w 0x72c0d8814a9657 0xc741f8842c966b 0x72c1f9842e863b 0x112422284c0966f)) (q (w 0x19f43b185309673 0x12fc24484c09677 0xa8a5a0c6eb0983 0x13125a1c0490042) (w 0x185a5a2c4850906 0xe025a5c4950936 0x17fc39f4b4f86be 0x17fe33b867b0d46))) (q (q (w 0x2d4e14d80190541 0x5425aac4c11675 0x2b5a5abc04b03a6 0x89c2c24ad787da) (w 0x2d661a8873e844f 0x159a5adc3ed0cd5 0x289445a4b5d8a9a 0x2d8627c8a2096bf)) (q (w 0x165a192c3250545 0xc0433a4b63889a 0xe725b2c6110c32 0x10341cd4b67881a) (w 0x17843754b6986be 0xe42585c5d31616 0x21fc1504b6b87f6 0xa8c10182a090ff)))))) (q (q (q (q (q (w 0x12411c82a296db 0x2dc623185a296df 0x10f25b9c1d30cfd 0x1245454b75881a) (w 0x13763ac84dc9517 0x18da5bbc5fd0b3d 0xcac40e4b79895e 0x22a43e8897c96f7)) (q (w 0x20f44be47d19172 0x25f23dac83f0f6a 0x164a41eca111672 0x89a41fc5790b6a) (w 0x29cc3dd42278ae6 0x149c2f286549173 0x3ac07e878a96fb 0x6a41d64b7f9022))) (q (q (w 0x14be3a0852e8353 0x1d0640883dd1089 0xcb45c0c1d30869 0x1f34453897c9707) (w 0x1f74458897c970b 0x271613089c4970f 0x25f25c4c38b0541 0x19ea5c5c7af1012)) (q (w 0x2daa5c6c73f0ae6 0x2a225b5c355022e 0x68c1d64a8986aa 0x2e463268948971f) (w 0x2e4e07e80eb0ed9 0x2e3e1f98b8f085d 0x250a5cac57113cd 0x3ac3ae4943867e)))) (q (q (q (w 0x22dc5c24b97902a 0x2e6627c8ac0970b 0x2e6e2f885dd0e89 0x2e7625983650c6d) (w 0x2e7e1fd83f90cfd 0x62a5d0c33f0885 0x2bfa0e3c165038e 0xd8c3bf4aff89de)) (q (w 0xcbc4ad4ba386ca 0x2e961af838292b7 0x2e9e1ee80eb0709 0x1df24d5c4ef1355) (w 0x2e5a5d4c80501fa 0x1cb25cbc81501fa 0x20425d5c8011006 0x1c425d6c84507ae))) (q (q (w 0xf441714baf8d5e 0x1b1e363874485c7 0xeac1d685c902d2 0x2ece1d680b71763) (w 0xa325dac4fb0c81 0xa362d785ab062a 0x279a2d5c3d30701 0x24d44eb49e78bda)) (q (w 0x24d41ba4bb78282 0x177c11b8bb98cae 0x24543d386569777 0x25b64b68610977b) (w 0x133a5dfc96f0cb9 0x2f0622b85950c62 0x8cc19385e3153d 0x46408a891a9787))))) (q (q (q (q (w 0x129e253890c8233 0x2e525e2c35f073d 0xa2c5294b958bb6 0x1024529c39b073a) (w 0x2f262998a00978f 0x15942b58555165d 0x2f2e0da8132965f 0x167c13986a908c5)) (q (w 0x8dc3fa45a18b42 0x13bc55b88d88d53 0x1bc34d86a28feb 0x1be0c5818f0356) (w 0x18a4502ca0506f1 0x1aa611b86a90c56 0x11e2504c3671411 0xf141bf4bcd889a))) (q (q (w 0xb225e7c25306c2 0x2ebc3c64bd1842e 0xdbc58b4baf955e 0x28de1b68a36962f) (w 0x281600c801b1409 0x243c1bc8021151d 0x28140a886b71206 0xc345e84a0581ae)) (q (w 0x10d400c8b32861b 0x118a599c0d713da 0x12942d186770e6a 0x19aa5e8c61f0946) (w 0x195a18ac313062a 0x1ab43944bd3925a 0x21a4326887a97ab 0x2f6631a84cc97af)))) (q (q (q (w 0x190a5edc5350cc5 0xd8c5584bdd8b82 0x2f8625588fc97bf 0x2f8e26d86b50295) (w 0x197a5f2c5070c89 0x1e4437f4be78a72 0x12fc3a7814a97d3 0x36c354474f839e)) (q (w 0x2fae06d87d28d53 0x2fb633483170c0d 0x2fc62a68bef8cda 0x1d6a5f9c5070c81) (w 0x12fc5fac4d9121e 0x14f43314bf78946 0x2fee1a0844297f3 0x42608480070219))) (q (q (w 0x2a9a086c41d0c0d 0xd3449d4bfd8a16 0x2ffe2f186109277 0x1cce22a86810e65) (w 0x291a600c5bb0c85 0xbec5304c03846e 0x116622c8a4e980b 0x1362527c4a90995)) (q (w 0x2ec09c4c078946 0x1a640364c0982c2 0x94c4f4407f80fe 0x302e552888893d3) (w 0x10340ee8aad0875 0x8841c24b7596ea 0x11e42268582981b 0x43c0e2815e981f))))))))) (q (q (q (q (q (q (q (q (w 0x304e27f89ae9823 0x2c9e12a8075164d 0x30560138031055d 0x305e012802d055d) (w 0x2ca61be8b2906ed 0x25f460cc64b0cad 0x306260dc3210fbe 0x17144e84c198baa)) (q (w 0x3076300861693a3 0x271a2d5c35f0b55 0x20fc2c88221089a 0x8dc14d49c78af2) (w 0x30865128888983f 0x19645a886251299 0x26f24a6c0db146a 0x1eac3d287090ea2))) (q (q (w 0x19524a6c0db129a 0x2acc32e46558c46 0x2ace2ef8c02937b 0x1dc458fcb1f06e9) (w 0x8dc56c86e51206 0x3241bb4c238bbe 0x1a8c33f867706a2 0x309e2a08564984b)) (q (w 0xdf41ba80d706a1 0x30ae2ef858a9853 0x1a12616c6710cad 0xcbc14d4c2f8bbe) (w 0xe3c14983749863 0x30ce2dd86468527 0x191261ac1c5177d 0xa4c2164c378a2e)))) (q (q (q (w 0xd3439587090e26 0x30e631386568527 0x30ee06580d90ced 0x6fc3364c3d829a) (w 0x138c27484b10266 0x9b448d4c3f8aa2 0x1d942a4491b84e2 0x310e2dc86429883)) (q (w 0x1f7a622c4ed0c89 0x2d423efc3330bca 0x46c1a680db12a6 0x177432b495389de) (w 0x188c32d45dd8c96 0x223e605888e988f 0x10f421d89e50615 0x7740454c49881a))) (q (q (w 0x8dc2c541ed83da 0x3136116867a9897 0x19dc627c0cd06ed 0x8b6116824106a2) (w 0x31460b081b502b9 0x10d2629c12702bd 0x19aa62ac1d10666 0xdd262bc605081e)) (q (w 0x316611e85ed1872 0x160a5c6c5711719 0x176432b4c5b8c52 0xf744a24c5d8c96) (w 0x26c612889b098bf 0x16ba516c3611459 0x15e412e824b0e42 0xaac05382ae98c3))))) (q (q (q (q (w 0x318e1b487208557 0x57a632c52b15fd 0x25ca633c15b004a 0x6ec09a497389e6) (w 0x31a627788d08377 0xe1a635c7f3118a 0x177c5234c6d87ba 0xfc02182b098df)) (q (w 0x25a64b484cc98e3 0x225644a832b1081 0x225e44b832b1085 0x198a639cb310f85) (w 0x9641c34c758a4a 0xd841e483b498ef 0x1d0c075881298f3 0x31f6295875498f7))) (q (q (w 0x31da63fca4711b9 0xd8c4da4c7781fa 0x200c63b8769136b 0x19262e286489903) (w 0x1022641c64d1815 0x31c41cd82b100be 0x30606081ba98e3 0xaca0ddc3691519)) (q (w 0xcf40298a8d84aa 0x2ac61b48ab080a7 0x2ef62ef8bbd18dd 0x321613f841d0735) (w 0x18da643c0c10f85 0x3ac1c14c898afe 0x10c1cf4c8b86ca 0x320c32b4c8d8082)))) (q (q (q (w 0x23fc31a83829907 0x14dc29148ff895a 0x32462d28668991f 0x19b2649c23d06f5) (w 0xdac09a4c9587da 0x10402183a0992f 0x8f45558a469933 0x181c3344a478bc6)) (q (w 0x326e01382a89557 0x19b4086c10d0cd1 0x327e2ab8bee993b 0x128c29580d51571) (w 0x10ec20781ec9573 0xaf42e74ca18886 0xf1c64145cf8bfa 0x320e33888988bfb))) (q (q (w 0x328e40980fd18f5 0x32961cf81bf0735 0x329e1e581730339 0x2a62558c00f1561) (w 0x1b6414e4a99847a 0x9fc209839a9953 0x2c54045441386ce 0x32344bd44098812)) (q (w 0x32ae319840892f7 0x31c2656c5e711d5 0x31c631982830b7a 0x268a52ec5c314b9) (w 0x268e14185bd18e2 0x16bc1a083391955 0x16f414184671346 0x2c9612a8b249347)))))) (q (q (q (q (q (w 0x31c620083670735 0x1dfa655c23d1095 0xdac3bf4caf81fe 0x32ce52e839b1963) (w 0x32d646584a911ad 0x1dae341876b0a91 0x57a568cad10295 0x32de040805b0272)) (q (w 0x196a65cc9350cb9 0xfbc3e947758eea 0x3dc12c83829977 0x32a60238ca8997b) (w 0xdd265fc6d90535 0x14ac3a746e98dd2 0x18be389862e8e9f 0x118c5bb4cc1955e))) (q (q (w 0x129434087390e8a 0x11a6022846888c7 0x2e4a340c0451489 0x14cc3ea47398202) (w 0x250e1eb89428fab 0x2c92522c365174d 0xd643504b25867a 0x15de1ad85768d43)) (q (w 0x2ac25bbc31f1839 0x16dc6304ab1801a 0x292e2808a4a9727 0x2e2a4e0cc8d1381) (w 0x23045c34b8b9016 0x129e22484a6970f 0x2dd25d3c00f17bd 0x245934b7587ae)))) (q (q (q (w 0x46601c8118964f 0x17fa48dc03b1235 0x18a45e8449b8936 0x2d965a58b648bff) (w 0x2caa4e3c5b5138d 0xccc60d4b2b9672 0xd0c041834897a3 0xd2625489728687)) (q (w 0x2e9a350c0cb0d41 0x3543a74973801a 0x17fe22485fe8e9f 0x2d925d3c0830c0d) (w 0x19c45e84b658076 0x2f7e02d815897a3 0x148a2c8c6310b21 0xf2c1da4c1b82ee))) (q (q (w 0x1c2e3858390983b 0x752630c3cb1639 0x13f42b246d18da2 0x89433d4cc38aa2) (w 0x12c45814cc5846a 0x2a45054b038aa2 0x331e01f85510ad2 0x10f418480a715ed)) (q (w 0xb9a184c03f0886 0x24d432d4af7858a 0x53a664c64d1452 0x9441c2414f8096) (w 0x324e1a78c929997 0x1e72187c30f05cd 0x14dc5ae4ccd88ba 0x100e20183b696bb))))) (q (q (q (q (w 0x2d72667c4070765 0x328421e8a0b015e 0x21cc43e87bd03e2 0x12fe06d84be96bb) (w 0x287a668c50b11f9 0x27fe1e5817713fe 0xe0206ec0dd06a1 0x186c32b4a1f86c2)) (q (w 0x34c0e789ec99a7 0x3400489fe99ab 0x335e1a68aae93ff 0x207a66cc32f1055) (w 0x16b42344cdb865e 0x177c47a4cdd88e2 0x15f410f4cdf91d2 0x29b43718b0899c3))) (q (q (w 0x338e06d87f88dc7 0xe6a380c7010295 0x1e945384ce58512 0x339e3828909122a) (w 0xe361ca86210719 0xe5611c84511855 0x244a674c13f0541 0x6bc0a54ceb9336)) (q (w 0x33be2fb866099db 0x33c654c823d1471 0x28e46014cf3869a 0x245c5244cf5846e) (w 0xc8c11782d299ef 0x33ee0e78ac299f3 0xa7a67ec32912f9 0x43c275429f846e)))) (q (q (q (w 0x16ae08085aa99ff 0xe32680c02905dd 0x11d42664d0384ea 0x1a5433f447589a2) (w 0xf241c04d05809a 0x3426117837c9a0f 0x185a685c123073d 0x331439f461797aa)) (q (w 0x34360798b4e97ab 0x195a06ec0dd06f9 0x246c1c94d0f8bce 0xa8602382a09237) (w 0x1794688c52d0cb9 0x34562f2865c9a27 0x2f0268bc7df0859 0x1b741214d198a16))) (q (q (w 0x46c5f540038006 0x1b7627684bc8487 0x2a62686c3e11a19 0x185c2194d1b8ee2) (w 0x185e1b3839e8867 0x232c40b854511e9 0x222e44584349a3b 0x1ba631086e90545)) (q (w 0x23ba68fc45b0021 0x306a690c8d71732 0x13d447e4d23895e 0x2a405782b09a4b) (w 0x132c01784cc9a4f 0x34ae1e789749a53 0x31c0698979102d 0x14d429e881092f3))))))) (q (q (q (q (q (q (w 0x34be20b8b1c9a5b 0x67a698c5570cd9 0xdd228dc1970a36 0x16446684d339232) (w 0x1794297459188ae 0x334632b86591832 0x20721b7c36f0f15 0x25d23dfcaf30f7e)) (q (w 0xfb44a8497587c6 0x237c31c88d095e7 0x15440868a249a6b 0x1cec3978454821b) (w 0x187c5478b391686 0xbe44be472f81b6 0x13fc2888d349687 0x18843388bba9a6f))) (q (q (w 0x30643974d398c36 0x34ee31d88728e5f 0x2fe269ec0c10769 0x310c69b4bf987c6) (w 0x31244e54d3f8c8a 0x350657789509893 0x19c435f4d438942 0x2e9c0454d458c36)) (q (w 0x10402284e6974f 0x352669f88f69a8f 0x2ee26a5cd3f11c1 0x296451982210ba2) (w 0x186c31085b50af2 0x149406387029a9b 0x32d427a8d25099e 0x3534477863911ae)))) (q (q (q (w 0x12d430d862108ae 0x32c61b48cb08e07 0xec44a08b23111d 0x2b3442583ed02c6) (w 0x198c2f989510a9a 0x186c310853f1216 0x19941e7888e9647 0x10ac00f8187102e)) (q (w 0x212c1f6822f05ae 0x17442f9832f12a2 0x197c5ab8a8f0982 0x187c52085250cc6) (w 0x2a1c06d88ad117a 0x1c1437d87071266 0x232c5a889090e4e 0x7e3108d3f1646))) (q (q (w 0xc5c303859b1a41 0x235c2a88a250cd2 0x2c8c465801f09de 0x352469f889f1062) (w 0x174448c401f9a96 0x1874310890b06ea 0x149430e8806830f 0x187c3838933097e)) (q (w 0x36c1bc8705122a 0x188447481871196 0x352c1b8801f13aa 0x10aa25fcd3f1062) (w 0x1a1c1978ad9028e 0xde448487270e0a 0x235c51283ed0c42 0x232c06d84bf09de))))) (q (q (q (q (w 0x7c47489d5030e 0x20c46a58d4906e2 0x1c0a00fcd3f113e 0x23d469f88cb0ce2) (w 0x61e69f889f003e 0x1604338832f0e5d 0x1c143438a410a4e 0x24cc06d89090f4a)) (q (w 0x61c3108b510e0e 0x7c47a8831117a 0x23a20c3cd3f113e 0x23d441881871a72) (w 0x61e69f889f003e 0x19c469c870311d1 0x23d44188d3f1196 0xde669f889f003e))) (q (q (w 0xfd424e8b770c7d 0x7144be873f0ac6 0x196421a81a70a4a 0x2df45708c191706) (w 0x22f430d8671065e 0x1ab469f87d7115a 0x24243d287270e0a 0x235c2a8862116a2)) (q (w 0x61c276837909de 0x20c444f801f11ea 0x7e6a58d491a7e 0x159405d81930209) (w 0xd242728d290cc6 0x154425484f30a7e 0x61e6738374820b 0x1dfa0c9c3671435)))) (q (q (q (w 0x14ac56f434993fe 0x21e4206895086f3 0x30fa25fcd3f0c7a 0x24f45e4463f88ce) (w 0x13cc6a38a25081e 0x232c25f88d7196a 0x12bc29144bf9a7e 0x13b431f47038aa2)) (q (w 0x58c381852515be 0x235c37f8715075a 0x18ec31e893111de 0x10342038879111e) (w 0x186c310895107da 0x12fc06d813b0c3e 0x12fe6a58d491a7e 0xdac631401f803e))) (q (q (w 0x2e4c658895e8c7f 0xa0c2bc8a5914ae 0xf3c1da47038b7a 0x6d405081fe8e5f) (w 0x13920ffc19b033a 0x5dc39748078ab6 0x23ba397c41706ce 0x1d72485c8d70c72)) (q (w 0x158248cc00b000a 0x14fc28284a10a9a 0x32ba49ec7d915de 0x24f44a840ed81da) (w 0x352a49ecd3f1a96 0xab250dcd4912a2 0x7bc4e1891105c2 0x12844c586670ace)))))) (q (q (q (q (q (w 0x2bbc14185bd00be 0x286c331865f0fb2 0x36c2778a410a4a 0xdc446b893d1196) (w 0x34fc6a58d49003e 0x16ba49ecd4b1732 0x13e42de8467169a 0x141425589789437)) (q (w 0x29066a288e892f3 0xddc48487a50e06 0x352c69f862112f2 0x1c0e69f88f5003e) (w 0x186c4e385d11859 0x235c2778a410c3e 0x24243d280db1a7e 0x352c5cc862116a2))) (q (q (w 0x227c47a87031196 0x16b2381c93d1a7e 0x352a49ec5b10d02 0x119c27149799312) (w 0x23dc2a884b5196a 0x18f446b8d4b09e6 0x138e69f870310f2 0x32541c684af19fd)) (q (w 0x235c4bc85a90aa2 0x249c6a58d3f0c7a 0x9ac3108b510dfe 0x18f446b85511436) (w 0x352c00f88791196 0x138c69f870311ee 0x23dc086890a803f 0x23bc31d88791a96)))) (q (q (q (w 0x23f200fcd3f003e 0x12fc00f410d8a66 0xa0c0dd8cb2803f 0x138e00f87f2897f) (w 0x7c32285150ff9 0x2b5c14c470391ca 0x1c0c47b4979885a 0x270c01682a88e07)) (q (w 0x271e02a8c6702ba 0x58250dc96d0cad 0x1740454a4183ce 0x290602e8a4094af) (w 0x294e6468aef14a5 0x187630e86211475 0x1fda271c50309c5 0x34d231cc7f10c72))) (q (q (w 0x2274271cc4309c6 0x1fc454a86388fe3 0x10aa31cc4e3003e 0x2adc31c47f19336) (w 0x9ec4fd44e389c6 0x32345778afc8c73 0x48c04b89788fef 0x1b54658801103aa)) (q (w 0x1d1422d8221049e 0x179c4f9883f1096 0x2df460c81a70ba2 0x1e9457084350cae) (w 0x1c1448486870e4e 0x1fe43ec88ad117a 0x186c3108a5f003e 0xa242d741d5865e))))) (q (q (q (q (w 0x12cc2358011049f 0x153429b86370ac6 0x8842ca845b1962 0x1f6428981d506ea) (w 0x205c47081eb0af2 0x1fe430d862114be 0x32c44aa41d5803e 0x29422b1c57908ba)) (q (w 0x14242b189558a66 0x2384485801f0ff2 0x25e62fd86128ac7 0x19a42e889f3893a) (w 0x14d42a6865f0ace 0x2f6a4fdc7050d5a 0x24c442580e106e6 0x223c0f189fb128e))) (q (q (w 0xcbc4a88417083a 0x238400f87f90fb2 0x19c42da81d486e7 0x158c465837311ea) (w 0x350a0eac90b1062 0x16944c543738fb2 0x144c1b9847908fe 0x1874374844d008e)) (q (w 0x238400f87f9065e 0x7544ea88e91216 0x227c38183711062 0x12bc27241d589c6) (w 0x1c0c470855109fa 0x138c3fc81d50256 0x288c3bf41d5803e 0x24f21b9cb25067a)))) (q (q (q (w 0x22c31985638c0a 0x32c230ec2830fee 0x1f641cf83a1138e 0x16dc11e88e88dd3) (w 0x16c1b982ab1096 0x1f6409381230c3a 0x23a2155c2210506 0x2bbc52e8b251956)) (q (w 0xaac1cf83a11962 0x1ba2155c2830fb2 0x262e48582830a26 0x305c2a1853f0215) (w 0xdc40b085bd165e 0xa0c09181f50106 0x262c093861d00b6 0x1f6400f87f91216))) (q (q (w 0x238400f87f90a26 0x31c28981609447 0x195c3d5870906f6 0xdcc42586710bce) (w 0x48c30e805b03ea 0x288c47a898b024e 0x242c14182ab11c2 0x1fe43ec861b0c42)) (q (w 0x13f447042ab803e 0x201a374c6e90c3b 0x4ac3fb808b0c6a 0x57c0fa88e0900f) (w 0x1dfa403c80700b6 0x5644c5c0f101ca 0x187415541e783ce 0x9fc403801f0ff2)))))))) (q (q (q (q (q (q (q (w 0x1fe4155812b0fb2 0xaac09586e9003e 0x138c3fc889f03aa 0x20a20eac703003e) (w 0x1982155c8210c7a 0x2fb451246e9879a 0xc8421648078aa2 0x155c6914a2387ea)) (q (w 0x974125877e9477 0x29662ab86688497 0x18140f185351985 0x29762a887d90cd2) (w 0x18f446b898911c1 0x138c38181d510f2 0x205c52f88ca9313 0x78c66185371792))) (q (q (w 0x188433889890c0a 0x23d444f87d90c36 0x18f446b88e114ba 0x75443c863b11de) (w 0x138c381801f0ff2 0x21e431e88d70c3a 0x7c0ea84e30ff2 0x78e051819883ab)) (q (w 0x32c414581e118cd 0x26263ec839d0742 0x2a566588ce50efd 0x2382563cac70cad) (w 0x8bc063837b13f6 0x26e4028883102c2 0x48c0938a950116 0x212c62b86211312)))) (q (q (q (w 0x103422083190b3a 0x235c52e88e080a3 0xb5a2cec8790c7a 0x1dfa035c5e900d6) (w 0x78402845e9805a 0x7c3fc870318ae 0x265c27181d50fb2 0x1674271801f0ff2)) (q (w 0x138c00f87f90e06 0x167669888d680a3 0x27aa381c4e311c1 0x25443814989824e) (w 0x18f443c840d132f 0x138c0ea88f711ae 0x27ee4a888e093d7 0x23da52eca2111c1))) (q (q (w 0x23824cbc4e3132e 0x265c4f58ad7998e 0x2bf627181d511ee 0x1c0c51084c912a9) (w 0x23dc4f58afd02c2 0x1326271801f0ff2 0x7544cb8ad702bd 0x7c3fc88f713d6)) (q (w 0x174449b470389c6 0x98c01785a50b32 0x65408583eb14aa 0x14940b08669018e) (w 0x23842a88a21198e 0x110c2648703024a 0x1fe41b8861b0c42 0x265c20389eb003e))))) (q (q (q (q (w 0x14447a81d511ee 0x149452e419589c6 0x8bc2f380c71992 0x29c425883102c2) (w 0x1fe40ca8aad1372 0x282c20889eb003e 0x265c203888f0fb2 0x14447a81d511ee)) (q (w 0x7c3fc861d09c6 0x23da053c9eb09c6 0x305c41841959a62 0x27542d485a50216) (w 0x332452a8bc90a6e 0x14940b08669018e 0x15445818a21198e 0x265c203888f11c2))) (q (q (w 0x1fe40ea83710bbe 0x23dc02888f5003e 0x138c05388e913d6 0x7c3fc89eb0c3a) (w 0x1fe40ea898d09c6 0x22a028c01f09c6 0xc54147855b14ce 0xe741d083690cda)) (q (w 0x23dc43c840d0256 0x14448588ef0c76 0x75427187d90ff2 0x12bc525401f803e) (w 0x103464c8c4880a3 0x7562be824e814f 0x26d41c085e906fd 0x6a60d48bb2849f)))) (q (q (q (w 0x132612482590efd 0x1dfa271c3231105 0xdd22adc0e701ee 0x2ba43e440dd81ba) (w 0xe9a2ccc039007a 0x331406e43a7892e 0x7240e8867e8b53 0x187619184348bd3)) (q (w 0x1b4201fc03f14ad 0x2fa45244621812e 0x220e4508bc48e07 0x228664c8a070741) (w 0x1db2477c0f70705 0x1e2a485c24904b2 0xaa2072c0f101ca 0xcf4045493784fe))) (q (q (w 0x91e12382a9066a 0x18fe31a863f1539 0xdfa4aac32d0cfd 0x15bc4f3498d8792) (w 0x16a41a98c4e932f 0x189c3118d328b53 0x1c0e1a7870293d7 0x21c64c86170845)) (q (w 0x10e0208043010a 0x347a042c0f90efd 0x23a42e1847b0c72 0x48c0ae40878fb2) (w 0x92400840f981ce 0x5741c18cbd0082 0xd7c03080f901f6 0x3e611e837c8083)))))) (q (q (q (q (q (w 0x108e13282510e6d 0x185e34a84510099 0x18da31cc4510b0d 0x2743684a0786c2) (w 0x28861b08d06813b 0xe12525c0e11225 0x9943bf4a5584be 0x8e431c4a5784a2)) (q (w 0x2976675842e8c73 0x2cb2501c24d1405 0x16e44cc4a6784ea 0x13a609484e89333) (w 0x2bda54dc0f71535 0x2e8c1c14a9d866a 0x19fc11680dc95af 0xf3433140dd8d46))) (q (q (w 0xd940738382845b 0x2c0e0e480dc95fb 0x2552591c73508c9 0x1cac38484350b52) (w 0x2c8e5918ae892ab 0x32e24e4c9c91579 0x31b2597c93f0bda 0x2a3c3f64b4d81e6)) (q (w 0x112622484451146 0x2caa5bec35106e9 0x36c11b804b044a 0x130429840198032) (w 0x5a625281688a63 0x12964818b5906ed 0x33f2595c04902a1 0x112c4554b598bba)))) (q (q (q (w 0x27a61af89e89157 0x2afa5c9c01500fd 0x3f439b4bb3921e 0x1ffc40e89ff01d6) (w 0x3ac07e871e97d3 0x844008471f9012 0x10e4068043005a 0x10a5f6ca371751)) (q (w 0x2afa021cb4f017a 0x2dfc1c04b5596aa 0x214a621c35f136a 0xb4a429c9b518ee) (w 0x27fc3f04c49856a 0x12c409784e4989f 0x2cae06c8b2a98af 0x318e1e2826106fd))) (q (q (w 0x313e4258c4f102d 0x205a636c9ff1751 0xd844c64cab8fc2 0x32be1aa888e931b) (w 0xb405d820f0f15 0x20344b08b4f0736 0x5cc0ff86c29967 0x1b0e0e986a283ff)) (q (w 0x97c12689670efd 0x259a65cc35f1096 0x85c008496786be 0xe1c07b839b0766) (w 0x85e4b38c9906be 0x207412f824d0e6d 0x92412c872c8e6f 0x108a124c73704a6))))) (q (q (q (q (w 0x1324418442384b6 0x288405f89628e5b 0x1baa39bca07131a 0x156c1c049638a4e) (w 0x26361ef89ef12cf 0xca60e883290861 0x281e12f824d0efd 0x130a510c32b17fd)) (q (w 0x5b40624c5b98b6 0x9415440c5825a 0x5b64968948825b 0x12963d08c190949) (w 0x2b6a35ec6bd0295 0x32664028a451752 0x329c0cd807313f9 0x1d74653c1730a6e))) (q (q (w 0x24645cb8adb04be 0x12c33a475d93fe 0x24660058ca68ceb 0x18525cbc02106a1) (w 0x14dc0cd4ca7893e 0x2d1433a4cbd82e6 0x50e01b81470286 0x2d3c12f824d18f5)) (q (w 0x19d640983dd101a 0x2b6c12f89190e85 0x204c42389ff1946 0x2fa456d474386c2) (w 0x266c5344919903a 0x72c5b94b4595c2 0x35435e894896e7 0x1d7442446bd839e)))) (q (q (q (w 0x30f23aec361102a 0x2e0c5b686a30232 0x466395868d0db2 0x92429b84b31835) (w 0x137240ac7ff1232 0x137637f84a309de 0x300a424c5431439 0xc8458149198ba2)) (q (w 0x1c24216842f0666 0xd345a84b038e56 0x1b0e0e586c296db 0x67c5f4c0750efd) (w 0xa562928294987b 0x2c72310c0370c41 0x328e1e38c7b86c2 0x20f25aac62516a9))) (q (q (w 0x3540a54b35966a 0x74421a4cc3839e 0xd4e1a98376998f 0x263443140d181a2) (w 0x18a42614cc99096 0x33fe02d82a899fb 0x1e6a36dc01f0db5 0x7cc5ef479b803e)) (q (w 0x2d761e98b5c97bf 0x1642672c36919c9 0xf1450145918b7e 0x116628684589407) (w 0xe9a20ac3670829 0xdac062403d807a 0xe9e00f8bea818b 0x32ea5f5c67115c1))))))) (q (q (q (q (q (q (w 0x18f41214cbb803e 0x2b162808ac48487 0x32ca123c00d048d 0xf2c65e4cb386be) (w 0x1f4e00f87d2997b 0x271a2e7c64f0b9d 0x112c5c649c7800a 0x2e4e0478b92971b)) (q (w 0x1c0a04ec4950139 0x7c1494495803e 0x1c0e31e8cc08527 0x118a00cc0370031) (w 0xd8463144638c3e 0x2b162de8ac498c7 0x173a533c63b14cd 0xdc5c945cf8bae))) (q (q (w 0x2d6618d8b588baf 0x218a231c4a308c5 0x316a5c9c8171a1a 0x30f262dc44f0bc2) (w 0x189c1c84c3d9316 0x27604e86189983 0x200c3f0872d070d 0x330a683c831136a)) (q (w 0x94c56d470b8e16 0x347e4258c4f1a1b 0x73c4ad8b7b0869 0xf1465c821696f7) (w 0x32f450342179096 0x34861f68b469973 0x99607b82650705 0x1864292849d0ac1)))) (q (q (q (w 0x18bc53e4d238cba 0x266c2d4462f8ade 0x23ec4cd8abc9a4b 0x7560ea877e9337) (w 0x331a699c0310021 0x3a40424d35865a 0xdfc1b18738810b 0x1ce61ee80e9870e)) (q (w 0x25a269cc3c71209 0x3fc0cf49699a52 0x73c0698a5c81ff 0x34fe06987d294bb) (w 0x93a4a2c3c71289 0xd9c69c424f92d6 0x1b6443f814c92d7 0x32f45f4487f8d1a))) (q (q (w 0x2fa64ff83cb033e 0x34e608180ef0efd 0xe8a4a2c3611289 0x8dc5244d43861a) (w 0x2f6e1e48bda9a8b 0x31dc40189b50ed9 0x5cc264476d87c2 0x351e08089450336)) (q (w 0x2fa2127c35f049d 0xf144004be981da 0x1fa423d4d49878e 0xc4c47c89608fd3) (w 0xc4e1af891d0112 0xdf220ac4150269 0x15ec4ab4d4b846e 0xd7c401897a9a9b))))) (q (q (q (q (w 0x29a401089aa92f7 0x354613d877e9a9f 0x96c2ca8d4d1781 0x4325e0c4570b86) (w 0x212a086c5050c62 0xcbc195883113d2 0x14fc2828be08c63 0x266e11e899a93d3)) (q (w 0x2f8644383c7101d 0xdd26a6c0e106f9 0x354e33d83510452 0x354c071823b06f9) (w 0x355e58e87fe9aab 0xb5411185cb0581 0x2e5c53445cb85ae 0x34562938d14972f))) (q (q (w 0x355e6a483611aad 0xa661c58c0d0531 0x19d6550867510e9 0x2e14606ca251149) (w 0x1f225c3c97d170e 0x35663ee87cd144a 0x287a6adc32f0869 0x35760638a1f9a92)) (q (w 0x2e0a6afcd1517a1 0x2002490cb571242 0x2f3c4da8bab18ee 0x345441e49b59a92) (w 0x243c3d086b91832 0xcbc21a87250e4e 0x13044be4bab9242 0x26d45d58d56979f)))) (q (q (q (w 0x5225d5cd5d07da 0x1c9c35c86e70532 0xa665c1804b065a 0x2e1a6b0c1631459) (w 0x1c943d08c191a2a 0xd8414c832f086a 0x26d46ab8d5d1a92 0xfb45d584ef1ab2)) (q (w 0x1b9c5c481488533 0x12c19687270d72 0xfb44da8d571706 0x149c2f5865c865b) (w 0x23725c3cc5d12fa 0x1c7a3a1cd490e86 0x1ed44be8b8b13fe 0x1c943d08c191a2a))) (q (q (w 0xa64196832f086a 0x35644da8d571aba 0xa661f68bab09de 0x2cc41c8c6d1009) (w 0x524087812112c2 0x12c35987270d72 0x287c530871b1706 0x13bc6ac829907fe)) (q (w 0x355c6ae83a51756 0x2012059c3ed136a 0x4864068c9913fe 0x52c35c87271ab5) (w 0x1d0c2ef8a708533 0x3524090822104c2 0xcb63f3884e8243 0x1c943b887a10242)))))) (q (q (q (q (q (w 0xa64277832f086a 0x355c05983f7035e 0x2ce1f68d5d136a 0xa3a090c1211071) (w 0xe6c659820f113a 0x287c6278121101a 0x1c943b887a1136a 0xbc417b83f5086a)) (q (w 0x35241b083ed0166 0x1af4312874e8167 0x54249806e8243 0x1b3c0a8818f0132) (w 0x197455f87570d1a 0xe429580d51292 0x123403742998242 0x63c2628099002a))) (q (q (w 0x1a34367875102a2 0x35414c87ab0f4a 0x5609080390a56 0x243c3d08abf1291) (w 0x35400a84350e4a 0xf1455040158a56 0x34542ef87b50fa2 0x19741fb83610666)) (q (w 0x2cc4a4864b0a56 0x41c1248d008243 0x41e1e28a2d017a 0x54642589af1039) (w 0x197409085d1020d 0x5fc1f684b50276 0x13b40a883190a56 0x62a083c0b3002a)))) (q (q (q (w 0x41c3d586cf1ac2 0x14ac06a83ed02a2 0xff4059801509da 0x2cc00a84ef1ab2) (w 0x41e1fb83ed074a 0x62c0b18a2d0659 0x13a090c52b0d92 0x1ec0d781490036)) (q (w 0x1cfc38e869507fe 0x1d4426184450cfa 0x34540b1818b0d96 0xe941f68151145a) (w 0x192c197852b01aa 0x1adc27689490c4a 0x4843928435020e 0x2cc06a801509de))) (q (q (w 0x24c530401b87da 0x1b3c0c5818f0356 0x10d4083801b0f56 0x13bc6ac81210e4a) (w 0x14ac06a83ed002a 0x48200ac3a50166 0x14ac06a890f15fe 0x5417b84348037)) (q (w 0xfb4059801b0e4a 0x20aa00dc32b002b 0x17c432e404f90a6 0x2ce65988728127) (w 0x21c2021c04310f9 0x289446b4107944a 0x5464b0886a8243 0x1ee03e807b07fd))))) (q (q (q (q (w 0x6ae29385f1177d 0x2042124c3c71639 0xf1c5f0881b144a 0x25430c4299874a) (w 0x1ab41fa83f700fe 0xb4c00e8d590e52 0xa641d982b505aa 0x1c9437b836107da)) (q (w 0x2adc4524095886a 0x1ec036432d915a 0x1d1403dc69f0e2e 0xe9404a80b3065a) (w 0xad416a82d3003a 0xd841f682990766 0x25621a87250dee 0xcb64538c0d1161))) (q (q (w 0x2ba43b284470dd5 0xfdc3c6811b0a92 0x7403d43fd89de 0x54416a82d30e8a) (w 0xed41d980c1056a 0x1ee1b083a507da 0x43c33685471479 0xf1c40d880512c2)) (q (w 0x135427783fd00f6 0x6ac2f38cd3012a 0x1d6437b87a10bba 0x6c21a87230e4a) (w 0x25600a83ed0276 0x5400d85e7177d 0x184200ac0950a56 0xc0c653401b8606)))) (q (q (q (w 0xc341cd409580fa 0x124e28f866c8357 0x19ec16a801d05a5 0x1e7c3d586a10dae) (w 0x17744b1865c8be3 0x121c4de45f18be2 0x1b5c16a807f0a4e 0x600085e70f56)) (q (w 0x42ee8d150dd5 0xecc0b182b50be2 0xd8414c832d076a 0x2dcc3618d590bce) (w 0x73c0e981cb1ab2 0x1e342cc876a8003 0x74c0e5879f0eb2 0x18f427784d507ea))) (q (q (w 0xb5406c807e8be3 0x243c15a883d14e6 0xecc34687130dae 0x189c1e3875f0eb6) (w 0x345432b8b8b07fa 0x18f42f385f10bba 0xfb41fa800109de 0x109c0e981cb06c2)) (q (w 0x252000c015039e 0x121c036869b0e92 0xb541698615003a 0x1eac3d386d70d5a) (w 0x1fe17d83030bce 0xb54169801d00d9 0x1bdc3c3801a803b 0x25639d8699003a)))))))))) (q (q (q (q (w 0xbec03f85dd1a2a 0xe946ac832d14c2 0x4203fc3ed0bce 0xf1c58b81bb18ee) (w 0xd43d787bb0f62 0xc0c2f3896c806b 0x25617d80948607 0x5441e38b170829)) (q (w 0x345404a880910d6 0xd453083030bba 0x42f3807f09aa 0x73c1d283ed0276) (w 0x5421381d30396 0x1fe12487ae806b 0x2cc02181ab020d 0xfb414c83b50766))) (q (q (w 0x1fa04ac2cf06c2 0x11544d5407f86c2 0x1a74398867b0196 0x123425e410780da) (w 0x88c08381ab8a4e 0xb5416982330462 0x1eac3d286d70ea2 0x136a083c4ef0946)) (q (w 0x15243ac86e719d2 0x1ec3b286f50df2 0x334c32e85270dd6 0x13bc25181070bba) (w 0x1fc53082fb05fe 0xed40608151074a 0xfb409d84d506c2 0xeea03dc0950bce)))) (q (q (q (w 0x25841cd80c1061a 0x135403d83c7100a 0xb3c01a8001012a 0xd841f684250276) (w 0x109c0e981cb039e 0x29540084001802a 0x20443e78b7f162e 0x28dc1b08a25006b)) (q (w 0x1ec58e880e80f7 0x1ee1b08d490fce 0xd8403d8b1d1035 0x3044b0407b9a92) (w 0xe240598043144a 0xd846a483b3076a 0xd8458e88008087 0x2bcc01a407f9a92))) (w 0x46a4807f146e 0xd841f68015039e 0x6b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31074375834561101606691341062335995929),(1,1338767792904755849467804898082820),(10,31074375834561101606691341062335889433),(12,462798642244627895361276308359814018441225),(13,13577380158380389564463),(14,6085386449600359341903236829511696),(15,974901),(17,129659803073003585993244677),(26,42372935624413060770782323110530506777),(30,459406197741830160),(31,95668116070537),(32,7969952807180618244249),(33,475426405961924262262246572060),(38,1188963496839159812),(39,1008909682771992616),(40,127008022913177),(41,1044930232648343685),(53,11068393247788337758237),(55,25942680003083386629978382538154258800297690316804),(61,7010605020651521933340),(66,1117009816449130645),(67,614083548785542711164722544740),(73,14020102025497214033965),(78,61147084221944954860115995012903403526),(79,128451320029296518781566984),(83,140200686092471),(89,1008910782753579062),(92,130869245464505973024653331),(96,117658147291287),(98,7748456757111532191891),(104,169330495365139),(110,51177326554227825285614408649511403526),(114,1008895387510186133),(116,846776246755106900),(118,1117009816449163413),(124,1387164214124453908),(127,66498779238544706290942085),(130,77078356066362034874646680),(132,954862087519273109),(134,125909316935893),(136,544757697216952384430357348476),(140,21744665114953751135644652706352470804633155165840346940751876),(144,1148554259522371670),(150,6494015113553259962501),(153,819742003801809042),(154,963857191877664914),(155,963870386419859607),(156,963870386419851410),(160,1387155418434150425),(161,56493914026245097105397045890795118601),(167,84628054184646193696653329),(180,10404346509172259651611),(182,11843386224801500274717),(189,842262201163104388),(195,38690238400130849628897316),(201,140200283398294),(202,16644759742),(212,427414925790610218493246707676404628291607),(213,102763306749625409194270733),(220,1004400035360940166),(221,104465886945443),(227,85837127659277656353087508),(234,74961961145797587919585412),(237,783714856385847430),(240,869290396399902854),(241,66497450946868960168149137),(243,74959378268336154930716808),(244,88521223381056),(246,869290396399935622),(255,37222846487516249307791789838516256915),(262,124825206662251983023669283),(267,74960411421128766241579052),(268,124258908168355),(275,1603340847750127651),(278,139102986395821),(289,3210116308882340356121),(290,1393944955633994611036657415230009262867529732),(291,6383334649110935617672),(292,855786745685754013),(293,1117018613012013202),(295,9150544430646942933161),(306,1031423832416788613),(316,10847144912193109418018),(326,70126220951332925597876386),(327,1035923583082487970),(329,130870942632534542138122281),(330,1013431972687224913),(331,115460667646115),(335,10920927384338228887560),(336,1333140809469730854),(341,963870387090677800),(348,16711843924),(360,16711983319),(369,9408708771837367287942),(386,102266461061291),(388,869298092914172041),(389,1076457628526428294),(391,57733144655100011179442316),(393,7896030721797044502677),(394,17114194087),(398,11806492703664504168489),(402,10920675176161690656776),(404,96718788228421267281387537),(406,12751388739),(417,105564995944616),(420,9150427328808548974724),(424,14647012061241271173124),(425,169328347611155),(439,1008909132882002052),(441,74959784150756118626443400),(444,309511609325692407407106564116),(454,1396149973036613654),(458,13134644785965663854597),(460,104465887019143),(467,3136225745947647483926),(513,7121289991997915218074),(514,869299743993495686),(516,64986884071755370049175686),(521,102816619552937),(529,1031423831544315944),(537,38689684871688058170638368),(543,9408708775136103604384),(548,12544740816812287483957),(553,1459212463857246212),(556,117112082473093),(561,487301465229116226524047081940668576219140),(562,21878325319),(564,15436792007),(570,1049459673752289428),(576,1824016128436437058),(581,420603628787006256175701531918310716899334),(585,17114316955),(586,4501446951832549498916),(589,2251535652839837332216208691347460),(591,184723389906960),(594,69288605738226593967955128176624058372),(595,262469585527588075253608267780),(607,9150625517980693749929),(608,12544182333624451440660),(612,1116992224732946578),(622,93393873388691400723472406),(625,38688024543113237846294548),(628,8191327264457341788313),(641,16711868569),(647,16711852185),(652,17114570942),(653,846764701413179532),(663,32039965692530637859733532),(664,7059120378777627264935291200438292),(676,23488880670),(685,1116992224263086229),(689,77077544414125838975705254),(699,124825391170226766032961571),(712,1121526064957063381),(716,12618536781614682906631),(718,140204377096278),(720,487303957775041808860310075809663834783750),(724,119997251088368065889673222),(725,959372835784401053),(741,49852094274851565290201627680928243724),(743,15495746963707577983021),(745,195720251220004),(747,23576857594766550171230217),(750,1711438235534450733),(756,119686534126683053747314694),(760,7727813486250673739346717926760473),(766,940909692462844517304478179436),(767,886396201104507665721719832580),(769,1648378493627318318),(779,119989614221898738007408649),(782,11806492703663564595232),(784,23575750731575332442406921),(791,2474746156628341608175289424560169),(792,9335169494622082179121),(796,13134536697925339521029),(799,7969961814379738636420),(804,16711950505),(810,14020102025498287956060),(818,3345258794723617902105299819091628498043928580),(825,2028404381750012634529708617285636),(826,465520165232460639678933418012),(827,14499438098204019703812),(828,163418362162067680691423854596),(829,14647012050793696116740),(830,1806001729926955074),(831,14610172612439680614406),(832,128107467563177),(833,15089787958356128956422),(834,11400650846886330859556),(835,3481897),(836,129660319644891343849947155),(837,93394242494713510052266004),(838,3547417),(839,15237402452140222726169),(840,23575750763100529028571140),(843,3318025),(845,3219725),(848,15237393441090730926099),(849,14462598659850004201478),(850,2040023),(851,14794640053176776130566),(852,30528623955069714821357593),(853,124826092376219787239112746),(854,3481969),(855,3514711),(856,3416379),(858,2810137),(860,3449113),(863,1711438235534573669),(864,3219739),(865,118477608307068424572575750),(867,1274576973897236546),(868,3416349),(870,3514653),(871,3547421),(872,193132549993065123368197554182),(874,3350817),(875,3547437),(876,3547433),(877,1396149973036736550),(878,12544763301824874299460),(881,31132127499068961018159140),(883,3449129),(884,139104060137645),(885,1769972932907991106),(886,3219755),(889,3350827),(891,3416365),(893,3481901),(894,3252551),(896,11400484171913575448596),(897,302086991478316143573624832025),(900,3547445),(901,19607898000342084483055836563415179286),(903,3449143),(906,3383611),(907,3350847),(912,109412279795844),(917,3547457),(918,1116992224464355368),(919,1148557005751247005),(920,3252549),(921,247610979993596671374374518788),(923,9335070417629304078470),(924,815246651317002324),(925,1751958534398509122),(926,139648849559684),(927,1783483731790102594),(928,1008910232526880796),(929,8412557570254387380252),(930,1837526927318548546),(936,3449173),(938,316950433490340241070950596628),(940,3383639),(942,569520427085446293702431834140),(948,963859390498111574),(949,3505232680066530541574),(950,9335007363935180660820),(952,3416421),(953,3449189),(954,1607853794636169308),(957,3383655),(958,819744202422255670),(959,136350314676356),(961,1040453574210543766),(965,123156175143044),(966,12617996332616766644249),(968,15237560108916392214578),(969,103366241132707),(970,38690238400107759884599316),(971,547226928240431270665586376838),(972,6003793811939173755719486280048646),(973,1396149973036736534),(974,990909029164671124),(976,3416445),(977,980563363789814059693632929821),(982,58337570675921678262050950),(985,124826092412248034099478578),(987,1148521271623344298),(991,1026915284315185189),(992,7010587002409554411578),(993,1148520721598988442),(995,2548021),(1001,279253417023684628),(1002,140202833780890),(1007,309517955927918916181304786950),(1008,1116992224263118997),(1010,9408960997608910413984),(1011,1148522370127544364),(1012,881483433638613631562624548900),(1013,10920657160113913798661),(1016,1391648023146528800),(1018,76171514127648437215862809),(1019,9408663734191557648528),(1025,103366241001619),(1027,140203169423575),(1030,103366375415972),(1034,557140119961307263085658308636),(1053,16711516204),(1054,3791507817615213391808791284992709226062315536),(1055,129757876101284),(1060,139103321940125),(1087,71948319382823120262564291023433007112),(1088,1603338098971090985),(1089,69520282108335583481053334),(1090,1121526065091354788),(1093,38688024543115987095158816),(1094,59156649995001022158925768255099707428),(1095,1523770),(1098,954868685662224433),(1099,963875884916981809),(1101,16711983329),(1102,16711999713),(1104,7010586999660775391376),(1109,1603406818917769252),(1116,1396215947962236935),(1117,13577380158381530390569),(1139,1008892082800304153),(1142,2040037),(1143,815249400096039045),(1148,963857191877664917),(1149,1441222253865320493),(1150,1031445275444158674),(1151,7859263334438789087366),(1152,1013405584475791494),(1153,3416373),(1154,959370086871089309),(1155,1711438235534458939),(1156,3449141),(1157,7822234731705210650708),(1158,262466865186185459019685085188),(1159,3416405),(1160,77076068507949713904205980),(1161,169328482099220),(1162,3481957),(1163,2924853),(1164,13135149190224514818089),(1165,3456776132010745004018079223040450416768843780),(1166,7896030720147173081237),(1167,25942680003081725013854013281011702741382419578886),(1168,38688873147381623917019153),(1169,126459139874981),(1170,1026915284316102803),(1171,3383607),(1172,2629943),(1173,90673421170501635002310673),(1174,3121473),(1175,1715941831134920736),(1176,169328750534676),(1177,3514709),(1178,3121461),(1179,6752301060730723270792),(1180,37783433354950488090910740),(1181,1387164214258737193),(1182,8781690634858845773990),(1183,1387164214124494893),(1184,1387137825644060713),(1185,8707732492637753811089),(1186,959369537115160733),(1187,1387141124380270633),(1188,14020102025499227365405),(1189,990910679572750483),(1190,38690238328066110912897049),(1191,3121467),(1192,17114603710),(1193,3210116305033915211784),(1194,4828285573015055189520772096381924221338755078),(1195,959366237305086086),(1196,1031423831544316038),(1197,11806492703663296061465),(1198,1071983720276500646),(1199,124259109585043),(1200,104465887043734),(1202,11585253403306211369010),(1203,9150431836807632273561),(1204,66498890031626628634001542),(1205,959369537249517725),(1207,1715941831134806048),(1208,16711999717),(1209,7896030721796641939608),(1210,139102516519069),(1211,16980287676),(1212,1657456061760274480),(1213,64684468149412624390660248),(1214,262466865186185465617560240134),(1215,16711868629),(1216,125908175700131),(1217,67701543152012896275398660),(1218,136904567357609),(1219,569517102022847943322591494295),(1220,1148518522240098457),(1221,1116981778567078037),(1222,9335169493522370109593),(1223,14563876950),(1224,139102986444981),(1225,16711983320),(1226,14563876948),(1227,13134644787066249257001),(1228,16711999641),(1229,38689352762739087250989101),(1230,2531629),(1231,103366240968851),(1232,16711491737),(1233,8523364142088851890310),(1234,14020088513050138288157),(1235,9408852906269715611798),(1236,16711983257),(1237,12544177830023884120084),(1238,70126110225840184721735812),(1239,16711876777),(1240,125906699329699),(1241,9408708775686597656730),(1243,846779546229489707),(1244,869292046204256390),(1245,316950433490412276672071237644),(1246,4722929492202869096496),(1247,100616656674966),(1248,824256599149428880),(1249,105015240040582),(1250,1031430429688086701),(1251,65289041676625739242455173),(1252,3726683693039898501156),(1253,140203706032311),(1254,11363649243207575085076),(1255,1044961022799683748),(1256,16711852201),(1257,38690238463185095924400196),(1258,1117018063993380901),(1259,1711438235534327867),(1260,14020088492706287280157),(1261,1008908575474966583),(1262,1040450275608510614),(1263,11806208973589176516640),(1264,139102516633773),(1265,138555109154881),(1266,140200484544671),(1267,13134644785966536302633),(1268,139103590686933),(1269,554002134572900388),(1270,38688024543114886778191892),(1271,139100369035427),(1272,6936791021115491508372),(1273,1657456068538499120),(1274,16711581748),(1275,196266382622740),(1276,1391682657964130336),(1277,17114792126),(1278,56826413405900393277423750),(1279,102815948365981),(1280,1148541614803320992),(1281,8707705475438841536675),(1282,217903139613398485610763853829),(1283,1116992225001382034),(1284,106115422937238),(1285,1148524020670529670),(1286,9408708775684785438854),(1287,6899906537417474179206),(1288,1261056275853246471),(1289,139102986346653),(1290,139103321890973),(1291,139103321948317),(1292,1134999473731674152),(1293,4722929499900658679856),(1294,139102986395805),(1295,842272646053068828),(1296,13577380159482451468333),(1297,1441222253865263151),(1298,140202833797310),(1299,1148522920890466438),(1300,1387141124380196884),(1301,10805829785),(1303,11585104753182225391642),(1304,2039977),(1305,1062977070778040533),(1306,1711438235534327859),(1307,855787295844180131),(1308,196266382737444),(1309,1148538865688469661),(1310,103367511432038939215175702),(1311,860289793879400594),(1312,972863841443676305),(1313,16913473660),(1314,815246651317002387),(1315,3800484171886946000916),(1316,169328750534692),(1317,1387155418165714973),(1318,140202632290487),(1319,990910679707459780),(1320,120960776315076),(1321,9408879909723054481552),(1322,6936791021115491385477),(1323,1117018613817319570),(1324,17114710231),(1325,120960574849172),(1326,38688024583651132856049689),(1327,38690238463172448319062045),(1328,193137688850243785514731831302),(1329,1376296),(1330,103366643851428),(1331,13208364209366676987945),(1332,1387155418031357977),(1333,9335174021313602289812),(1334,10920936392637465042980),(1335,1711438235534458979),(1336,114861087521699731826581540),(1338,38690238463185093508186160),(1339,38690238400111058822291504),(1340,881488572200419183259267137589),(1341,562985691509088301),(1342,11437445230550093021225),(1343,968374537145335961),(1344,114861087508179586625798180),(1345,3712121714295909716684660910792724),(1346,1044961022799282309),(1347,3514649),(1348,11437512782895236112425),(1349,10920688689159931633669),(1350,8560081978854747472005),(1351,102761941677051505598177305),(1352,8707903660214080315556),(1353,968378385771675801),(1354,9150625496539746943108),(1355,1441222253865181216),(1356,1603338098971156525),(1357,846776247359053957),(1358,56826413392396192471875724),(1359,32644797613767974040444964),(1360,8449455562006669402260),(1361,1040435979809603753),(1362,2040033),(1363,16711999704),(1364,11843273600171703156777),(1365,140203169398958),(1366,869292046472691846),(1367,11437373172956055093273),(1368,963870936913961112),(1369,13134644787066249322537),(1370,4722929499900524232752),(1371,16711950551),(1372,309521886043736399437541646361),(1373,1582191373794443236556237485244420),(1374,169328482099236),(1376,127008694272215),(1377,26296534919090384597680153),(1378,1040449724577292441),(1379,38690238463185095924400164),(1380,4612172462718655553572),(1381,7932901677101242024083),(1382,139103120826522),(1383,11437512780696078565398),(1384,26598323611591230288478228),(1385,26598323611591230288461832),(1386,316939248823381792174238777352),(1387,1116992224397262980),(1388,10920927384338698674184),(1389,842272647731773588),(1390,316938946591989951557789810713),(1391,27808540860944495759736852),(1392,1441222253865320489),(1393,1044931881915957393),(1394,66497856896837421186056339),(1395,68311208692245968312369315),(1397,62870636635070971071570060),(1398,7969961814378463568008),(1399,1148522920622030982),(1400,1387138925357015081),(1401,17114603583),(1402,4612172462718655569956),(1403,56826413396900891879309452),(1404,7822230225905956069522),(1405,6752228991040648011912),(1406,99516809420947),(1407,12544200349122673451028),(1408,1044961020786016365),(1409,71947061670375303459125108978225487878),(1410,16020112000496532172603412),(1411,797232803100295327),(1412,11437445230550093045801),(1413,118790096313828094459265060),(1414,972870438983245972),(1415,106115691372688),(1416,8191327264457341984921),(1417,193137990638882247014594248710),(1418,968378385771675807),(1419,855787295844049043),(1420,855787295844155549),(1421,968378385771675795),(1422,855787295844221085),(1423,13135468948546837192740),(1424,8449410519962276364451),(1425,970648358311206203257147531286),(1426,779215655408902277),(1427,465521676315952699018717667461),(1428,119997251088368065889599494),(1429,84628054382809525573066757),(1430,13208400242012121243686),(1431,38690238368600704434978861),(1432,131403183644834),(1433,316939248823404318968938438661),(1434,31060032041904991241058490585123943496039901855760),(1435,11806492703664504037401),(1436,1531272257522393108),(1437,37480611536674782240587804),(1438,846844688030451579284428832793),(1439,124830999106547954676547609),(1440,7971828805501601764793900708937748),(1441,2150128559605231320833203346997254),(1442,316938342129080143143086882841),(1443,11806492703664705478697),(1444,16711999703),(1445,202318730092592),(1446,815246651317002393),(1447,103366375415956),(1448,1387155418031472665),(1449,1333091880732508165),(1450,56494705144215066850977510645978857492),(1451,84628054292737532555853841),(1452,517250467903253365192909022182143655395334),(1453,17114710079),(1454,869294795788623926),(1455,1148541612788990031),(1456,1148541614803312800),(1457,1062975421308764229),(1458,911162558525106570343185891344),(1459,1148524020133937302),(1460,1148524020133961894),(1461,11437512782895235981337),(1462,1387155418165714969),(1463,10920927381589449711621),(1464,108210888664126757219778598),(1465,119686534126683053747281926),(1466,9408708772936878891142),(1467,13577380155632751337513),(1468,15168364722),(1469,96720412005806800566984729),(1470,119997251088368065553940484),(1471,1008905833206161436),(1472,11806492703663765790737),(1473,11806492703663296028689),(1474,8264618768366909505552),(1475,517250467903310313155241970167423040618502),(1478,30529029751918534737313796),(1479,792376530542399082087926087711),(1480,14020102025496744124445),(1481,9335169494620203024412),(1482,1603340297994346537),(1483,8052879209406132567316154389045254),(1484,15503990999),(1485,15053106174029034176557),(1486,15168086163),(1487,119686534117683002794442758),(1488,869298093786661009),(1489,136351590015108),(1490,100617461989524),(1491,1076486766456979590),(1492,55012803243485373355442204),(1494,1008912432087007260),(1495,28412966877252667945926681),(1496,3501383072076678909896677029285106715099103250),(1497,15385138550811373772820),(1498,136904768757975),(1499,38690238328064459900624921),(1500,38690238463185092702781476),(1501,38690238463181244412084265),(1502,4722929499900188860452),(1503,38690238400125902631862304),(1504,8449581680388623114374),(1505,463926290647719977),(1506,100617462005910),(1507,69822587350213885338714246),(1508,1148541614534860960),(1509,819743653069250706),(1510,972891882009985093),(1511,3791270978097012573465708502573935864081154054),(1512,7707625157974313791026465851293702),(1513,1445725857519714412),(1514,2150128559605231365870299602108422),(1515,1135009372893569078),(1516,990910679572963476),(1517,139103321940149),(1518,16711983273),(1519,7121204404911619604625),(1520,7896057743388835266588),(1521,2393557092557860895820887300947988),(1522,16711950549),(1523,16980476117),(1524,5030594721222071920310876749693085),(1525,1441220604597878825),(1526,31572978455941825991530367546428932124),(1527,17114644702),(1528,17114644705),(1529,136904768757973),(1530,103065279977135281921474630),(1531,292182262422707962826025648148),(1532,16979959965),(1533,869298093518225553),(1534,16711999701),(1535,13577380159482451329069),(1536,16711999657),(1537,13134568225872584024105),(1538,193137688850243783865464389638),(1539,103367511432038939215175750),(1540,534854781217969167059612000392),(1541,16711630906),(1543,881478597640187267867042685026),(1544,972861641278627863),(1545,16711868585),(1546,1044943426788049029),(1547,1044928033423794309),(1548,208915800236139),(1549,999920077649698973),(1550,7010605019008093888666),(1551,10920927384338698674214),(1552,1148536115231670330),(1553,4612140911130032021512),(1554,419240837358325359305714266051415610802180),(1555,8302034751048125776029),(1556,119997251088368065554096134),(1557,1603350193599184932),(1558,1711436586065690689),(1559,1391681011112968228),(1560,1333101226581344292),(1561,136904701575337),(1562,48663987168981027150897200),(1563,2039961),(1564,1711438235534458931),(1565,118780098020886115820675078),(1566,5030582332148796657468059751227538),(1567,77077323008161509486805144),(1568,26307452958),(1569,8264988122369286807580),(1570,2039897),(1571,1711436585126092892),(1572,11068816619138860818468),(1573,13134568224770857803817),(1574,982954919004746136508650536964),(1575,9150427333206057779228),(1576,972864940955304072),(1577,7969817686545936883848),(1578,1441222253865050129),(1579,999917878961954963),(1580,114859316634268655239471149),(1581,107606942186586264648130580),(1582,1711438235534450789),(1583,7859128224800969097373),(1584,855786745484386461),(1585,125906632220845),(1586,102763306745121806009704468),(1587,972865490711134341),(1588,1008923970248548377),(1589,1008923978503487577),(1591,1603350193733672996),(1592,106115422937254),(1593,77077839386373590229467290),(1594,16980082781),(1596,1139515171880214682),(1597,855787295844245661),(1598,316950433490322225022971912212),(1599,13135108724348792135716),(1600,7896053239794778742870),(1601,123158188269693),(1602,1148518522240229545),(1603,77076917049169904617586839),(1604,1035953272715100322),(1605,99516809453715),(1606,12282380423),(1607,1013431976043192474),(1608,1148546013588078791),(1609,11363649245406598373396),(1610,17114579007),(1611,7896030720696392024215),(1613,7268809891495854506117),(1614,140203169398967),(1615,17114644695),(1616,9408708775685859287174),(1617,104466155479197),(1618,100617260679327),(1620,15975497387372452298788),(1621,1116992224263053340),(1622,1135032457738616877),(1623,12482699315),(1624,136351724232836),(1626,136353602519124),(1627,534854781218009700555769921681),(1628,5030594711247253253814675683123348),(1629,2398342472200383283220),(1630,68008977214817165452148883),(1631,1950085029682266148),(1632,11437535333329435811862),(1633,84628054382822719511273494),(1634,119988322805682997972582406),(1635,11806492703663765823505),(1636,9335169491871423954988),(1637,8449455562006669320340),(1638,8449599694786998206597),(1639,9408708775686597656746),(1640,940873120095352180823575511068),(1641,1711438235534549100),(1642,38688024543114886778167321),(1643,11437373172956055117849),(1644,123156577132593),(1645,810740296265924657),(1646,8781668110263303856294),(1647,138555109965933),(1648,8523197496257114570915),(1649,1116976276176281621),(1650,127006345191587),(1651,11400664367031531642916),(1653,176475307679764),(1654,84628054283725385901482004),(1655,139103523274924),(1656,463926290513543213),(1657,463926290647785517),(1658,3984960646211776692265),(1659,196266785415204),(1660,90673421260580225223573545),(1661,26296534919090384597655577),(1662,12544231877068844466196),(1663,6494015113553259995281),(1665,11437445230550092947478),(1666,193132549882357630730099539972),(1667,1116996073828884520),(1668,1387137825308483604),(1669,824256599484997779),(1670,842272647731814548),(1671,1711438235534573613),(1672,14020102025498287775773),(1673,1711438235534204957),(1674,1711438235534270541),(1675,53171716289343858257885463841555595270),(1676,9187523509729283571860),(1677,1878057676240756781),(1678,1117014211944939548),(1679,9150427333207399956508),(1680,11806776465076047421481),(1681,7708226841266817481521796007952432),(1682,119997730703713982338015238),(1683,1044950023857815697),(1684,990910679573217413),(1685,139102516633757),(1686,16980353052),(1687,9408686257138436554909),(1688,17114521790),(1689,887299847174111366),(1690,11806492703663296061457),(1691,136904634474615),(1692,1117009817724272789),(1693,123157517099111),(1694,64684541958910216705867927),(1695,2287643992258494275606),(1696,1148541612319703174),(1697,7010587004609517412502),(1698,1387164214527172649),(1699,5030582339705136544983239741407389),(1700,851283146057285660),(1701,1387164214124421140),(1702,1387155418031357981),(1703,841892317212285217310381342725),(1704,9150409312211687325828),(1705,983017480915911197966488092676),(1706,983017481616946023962465419270),(1708,12751388679),(1711,63140926257723473749746329017737527302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0c39e80fd1541 0x206c5c38a37162e 0xd43ee88b1109e 0x72c1b083f50be2) (w 0x403d8d4903a6 0xd61f68015039e 0x287c41c80bd17d9 0x35241da8043006a)) (q (w 0xfb4212813b0002 0x600a81cf06c2 0x25f200ac5270125 0x4201ac8a50f92) (w 0x10e07e8ba90732 0x18da03dc0fd14a9 0x19c4000407f8a3a 0x31f430d8bf68003))) (q (q (w 0x328c40580d50a56 0x289445a84a309de 0x22dc4608499092e 0x61f680010ce2) (w 0x1cb44b98cab070d 0x30ec5e740939062 0x7204ac2bd0576 0x1a6c04a82d50356)) (q (w 0x1eac36b81d30d86 0x193432b87a50ea2 0x179c195865712de 0x289446b84a309de) (w 0x1f5c456864d1096 0xe1a083c17f117a 0x20c4049825301d6 0x25f2049c3dd02fe)))) (q (q (q (w 0x175455080c71242 0x22b43288cdf0bca 0x4620a8c8bd0fae 0x2ad40a1887f01b2) (w 0x10d43d2875109de 0xcbc32b87ab0e56 0x235c277809302a2 0x4ec08383dd144a)) (q (w 0x1f5c456888f0c9a 0x238443c835f117a 0x1d4457f859c8127 0x3545c8852b0f4a) (w 0x24e4478093102e 0xfbc06cc95110e5 0x191208cc3ed020f 0x50e4b0866d09c2))) (q (q (w 0x4402182591749 0x5fc1af83990376 0xc542d386068087 0xd7c1cd866b0c86) (w 0x18dc12d857e82a3 0x6ec02180c31916 0x10e4b0835f1546 0xfb408c81510125)) (q (w 0x223c1f783f307e2 0x23da000c6710002 0x30e4728093954a 0x2f445c040018002) (w 0x306468a811992fa 0x125c60388b48357 0x155447c8ba48463 0x966321866d054e))))) (q (q (q (q (w 0x265c1198cbf0ef1 0xc0e27d8c3e8533 0x1d643c68b6d10b5 0xc363d587090f3e) (w 0xe6637f87590f19 0x2db4277811b0e01 0x22d401a43bb81b6 0x2db40e989f8806b)) (q (w 0x216c45a80350fbe 0xd63388d59065a 0x1f7c1fec6c30869 0x215c3dc88550dd6) (w 0x1d7c395870916da 0x345432b80350f1a 0x19b42a3830d1832 0x46201ac671144a))) (q (q (w 0x19c460c894d0a4e 0xfd41fb8034882b 0x1c9201ac00107da 0xccc5998435094a) (w 0x253429380db03a6 0x6bc5f144558ce2 0x18ac5a84497834e 0x1e7c3d586ab0e12)) (q (w 0x26aa25ecc190baa 0x1c243a88b51172e 0x138606d87ab0f4a 0x147635f889b10e9) (w 0xbec25e873f09c2 0x149c22a849714c2 0x17ec25184ef129a 0x19b433588710a8e)))) (q (q (q (w 0x1eec00f80db144a 0x214443c886d10d6 0x19c400083ed006a 0x1cac37583fc806b) (w 0xc343af8d1517a2 0x13bc08d8547147a 0x2154512885b0cda 0xc3633888570f72)) (q (w 0x36c32584551079 0xff609d84b50892 0xff424c8a250461 0x19c408c43fd8c36) (w 0xcb45af81198c96 0x22e468a83fd09de 0x2a1c49987270f4a 0x1c1c48489270eb2))) (q (q (w 0xfdc1868b6d0dfe 0x19c400083ed07ea 0xc36325861b0c4e 0x194c1fe8bd10035) (w 0x13bc57f8d15092e 0x2a1c49986ad0f4a 0x242443885470eb2 0x19b437f87070e0a)) (q (w 0x1eec06d8b51144a 0xc34428886d10d6 0x189c338800107da 0x6e01a86250c36) (w 0x2e1201ac00110ba 0x306468a8bd11702 0x1f3448487270f4a 0xd45b688b7114e)))))) (q (q (q (q (q (w 0x21cc1fb83f50ce2 0x6e1f681070036 0x6aa01ac1a719d9 0x24240d5c7270f4a) (w 0x325c450430d8282 0x2982196c083190a 0x6cc24b430d861a 0xc3622a830c87fb)) (q (w 0x13542cc86b51421 0x2fd4224445589de 0x8c2223c01f088e 0x22f40d544bd8932) (w 0x2bcc42e459d8fae 0x29a2312c0010be3 0x194e1178cf9133a 0x14942958a3b1021))) (q (q (w 0x189444788d1129a 0x301234ac67115e6 0x194c34dc1cb03a6 0x19c42f380db09c6) (w 0x8f46738a6889c7 0x177c3c580530fce 0xe743e088dd025e 0x26142e281bb162a)) (q (w 0xd9c468882b0826 0x34542524053911e 0x27b439282350f42 0x4be1978671086a) (w 0x21140978c6111cd 0x1a54276805309c6 0xfb444783670ce2 0x229c45b80db0712)))) (q (q (q (w 0x6c31288e10f9a 0x19c40d5405395e6 0x504209c9090357 0x14c329c3f107e6) (w 0x189445b88a70f9a 0xf2c164405395e6 0x64c06087c3076a 0x1a561b3813b0376)) (q (w 0x20ac2718c611089 0xbc429588110d2a 0xd9c338830d129a 0x13541c483ed1112) (w 0xff43e688a7116e 0x14c25184ef01b6 0x2bcc00d8625003e 0x1c9c3d284148037))) (q (q (w 0x6c1f881411212 0x22dc45387cd07fa 0x13bc312801f01b6 0x6e57980530946) (w 0xfd41fb841316d9 0x22c446087dd10fa 0x14e00d800110ce 0x213c0e78c611035)) (q (w 0x192441a84e3025e 0x1f74029838906ce 0x239406d88b11182 0x4433889311ee) (w 0x22c4329801b07da 0x6c3ee88c110ce 0x2f6c46c40018002 0x6e00083ed144a))))) (q (q (q (q (w 0x14e46883ed1a61 0x3084443401b8036 0x217200dc3ed0036 0xfb400d885b144a) (w 0x88c13785768037 0x50e0a188e0825f 0xa6a111ca2510e5 0x50c111430d8466)) (q (w 0x21741f683ef144a 0x50e00d83ed144a 0x216c438815111ad 0x6c1f783ed0286) (w 0x330c12488188037 0x151c3c6875f0d1a 0x46c27783ed0cda 0x41f7889106c2))) (q (q (w 0x261a0a1c00110f6 0xc542aa85a704b2 0x238c336866b0c86 0xfb41af839b12c2) (w 0x88e09d800111ea 0x50a124c25912c1 0x219400d84d50446 0x14f4509401b8002)) (q (w 0xa3c10d807e8287 0x21ca10dc31500ff 0x147c63c422395e6 0x964083888e84b3) (w 0x27ea083c3ed0cda 0x41e08383ed02a2 0x21ca12cc3110c0d 0x1464331431593b6)))) (q (q (q (w 0x6c08385f087fb 0x300419686068037 0x19b410d83a2820f 0xcb60608d428437) (w 0x1d64493834d1679 0x238a1d1cb6d0dfe 0x104e1f6800112a2 0x14a20ac3ed13f5)) (q (w 0x2f74415405395e6 0x138e11e822f11ba 0x151c5f1811b01b1 0x7c27783ed0cda) (w 0x14c00d80db0946 0x264191869081b3 0xaec11e87328a33 0x175c28c82d505ae))) (q (q (w 0x109416783e502fe 0x31fc01e451986e2 0x211400c8b570be6 0x14644a88a311056) (w 0x1304331865f0ba2 0x149426c82311356 0x2a1c49986fb122a 0x2b7c5028ad30eb2)) (q (w 0xd3c37f87070e0a 0x64c44783f10282 0x2f8c087811501b2 0x7c24b845509aa) (w 0x151c251844701b6 0x10541f684130cda 0x12d400d805309de 0xe8c11140198276))))))) (q (q (q (q (q (q (w 0x2cc201ec01b00a6 0xf343e18135001e 0x64c1fe80c10382 0x44206cc66d0cd6) (w 0xd3c56f85251462 0x10a401e80d9111e 0x12d409d8019038a 0x104c00d80db0002)) (q (w 0x128c26a841507da 0x23dc000c05309de 0x73c06a818a8033 0xf61a78ade8037) (w 0x640008aa511c9 0x6600a8b588003 0xe12029cc7b102d 0xd844258c4f1972))) (q (q (w 0xa5430a4111902e 0x1ca43d086ad0cba 0xcac2f3842d0e4a 0x240433485fb0222) (w 0x235c40b87d90aa2 0x23d4338800111c2 0x200c3be41c18832 0x2d0a111c9ff00f6)) (q (w 0x7040294231822e 0x32c0a54053911e 0x19642478bb10352 0x1c543d086b90cae) (w 0x10bc39187250e4e 0x2b2a065c64d0002 0x1d45038ba301d6 0x25442582eb05d2)))) (q (q (q (w 0xbcc35186c102d2 0x1d441d683ab056a 0x19343cf87a50e2a 0x205c3eb88ad117a) (w 0x22f40008d5f0632 0xe320e0c7d7115a 0x149c4be81a905f2 0x1e841d586590b92)) (q (w 0x1c8c39289270e2a 0xd54326842d14ee 0x1dfc13e8ce0852b 0x94c5938a451746) (w 0x212c303832f1062 0x1a8c3608169012a 0xeb41d582b505e6 0x1e7c3d287150ea2))) (q (q (w 0xc640e085d10cae 0x406581d3052a 0x22f41aa864d074a 0x154433487d7115a) (w 0x14dc2b24095902e 0x6f40df809509da 0xc5c21089010342 0x205c46b85510cd2)) (q (w 0x2561d284250fb2 0x21e2065c4af191d 0x14c0908671012a 0x357a029c8f511c2) (w 0x1c8c3cf842d166e 0x6408840958002 0x10bc21681c50396 0x1d7c3ad872b0f42))))) (q (q (q (q (w 0x1f5c45688bd0002 0x72c17a876a8343 0x1cac1c6842f085a 0x43cf87ab124e) (w 0x1f5c45e8d0f0236 0x72c00c41bd811a 0x1e84391842f085a 0x189c557870d124e)) (q (w 0x289c4808111037a 0x6843c68b1d0832 0x22b445e87d90002 0x223c1b088170fae) (w 0x74c4be401991c2 0x2cdc17985cd0a4e 0xeac32c842f085a 0x249c35887a10e46))) (q (q (w 0xd5455787030e1a 0x1f5c43c80190c9a 0x128c00088bd115a 0xd84111401980a6) (w 0x3182029c839100a 0x30ec5a0411186c2 0x173410585490eca 0x19c400c41a1835a)) (q (w 0x2bc177401991ea 0x212c130856700e6 0x17442f38cdf0a4a 0x1c943d086570cb2) (w 0x1934480832f085a 0x484447841d15de 0x341c3ec835f1a5e 0x446b8551102e)))) (q (q (q (w 0xcb41da41ad8032 0xd7c3db84170222 0x26ac2bd8b628223 0x98433a80c70fc2) (w 0x17442f38cdf1096 0x243c3d086570d7e 0x4197842d0e4a 0x444447864d102e)) (q (w 0x4ec47081ad09aa 0x205c683835f0712 0x2c7200cc6710032 0xd7c646411186be) (w 0x6f6621882a835b 0x21e200cc01911e9 0x24bc32b41bf94f6 0xcac2f38a748383))) (q (q (w 0x19341ee884b0ce2 0x440b83c7111e 0x2e9a00cc01911ea 0x106433480450b4a) (w 0x2ed42a883030836 0x3204414420b944a 0xa5655b80188447 0x21ca174c223009e)) (q (w 0x210a179c74114f6 0xbcc14a887114f6 0xba41e383dd111e 0x1e8461c8aae852b) (w 0x10b43918725124e 0xba6338832b0bce 0x2084174854d1029 0x25217ac0011462)))))) (q (q (q (q (q (w 0x20941aa86710d1e 0x28c441087b11046 0x13c00082f5111e 0xeb42cc81a0812b) (w 0x1ac448786af0756 0x1c3438884990896 0xd541c88baf0e06 0x13bc25184d50236)) (q (w 0x192441082ab0343 0xf1c447864d05e6 0x414a84d5012a 0x2adc0de40958032) (w 0x192441441bd8446 0x24b42fe4223956e 0x19c419585e7085a 0x88c155c741052b))) (q (q (w 0x420dec001037a 0x200c4bd80fd041e 0x3f60d6880d169e 0x135407e8aa50555) (w 0x409d8095037a 0x19340d040958032 0x203c55b88108343 0x88e20b839a837b)) (q (w 0x2543ff86491021 0x106448040958032 0x1da40758cbd162e 0xd843e589ff00f6) (w 0x2d1c2f38bd281d7 0x180c21942ab8c9a 0x127453e878505e2 0xd5424081c51202)))) (q (q (q (w 0x21d445487e50ac2 0x196435f8b4b0a4a 0x1e843568c191a2a 0x1c8c3928729124e) (w 0x13ec000832f085a 0x226c32680450aa2 0x223c338813b0606 0x6404a813b0416)) (q (w 0xe3c1188390808b 0x195c669801d0c4e 0x210c51385e7011a 0x2f841b080eb163a) (w 0x1a643e587c91816 0x229445a8c190e76 0x1afc44d88d281d7 0x1e8468a80eb0c9a))) (q (q (w 0x1c8c39289270dee 0x21c4338832f085a 0x25400c8001008a 0xd641ab890c808b) (w 0x29f460c8d1516a6 0x1c9c49387a10dce 0x10b413a87230e4a 0x22dc3e68cd911be)) (q (w 0x45a48291114e 0x11433888d110e6 0x29da022c0950032 0x19c4197888f0bbe) (w 0x201444d820b1026 0x4ec022880f1022 0x1d72022c0950032 0x1c8c5f540eb85d2))))) (q (q (q (q (w 0xf1c0758d03124e 0x18f40d040eb8236 0x302c44e80ea8343 0x172a075c0010342) (w 0x289c300808d00da 0x179c5458b1d0c22 0xe941b083c700a6 0x2f5c28e420b8f7a)) (q (w 0x1bc443b820b0463 0x306439d86990902 0x82e68a886d10d6 0x180c04682fd0039) (w 0x179c58e8611144e 0x1ef41b083c700a6 0x1a64105859b0462 0x3454240873b0f0a))) (q (q (w 0x1e8437386ad1832 0x1c9439387290dee 0x21b4338832f17d6 0x6400080eb10d6) (w 0x28d200ec045012a 0x4455781ff0a4a 0x1ec49387a116fe 0x2114391872513fe)) (q (w 0xba45f58361078e 0x6843e78c0b0ce2 0x21cc00084250276 0x11404a8019003a) (w 0x19ec3618b2a803b 0xd5c138873f0dd6 0xe3460c8d1506b2 0x249c3d086b9155e)))) (q (q (q (w 0x2fac39187250e4e 0x202c402811b0ce2 0x13bc00e88090f5e 0x7604a8001008a) (w 0x11620b83c70221 0x934029c313051d 0xf744068b4f12f6 0x211433882aa80f7)) (q (w 0x11444785b900f6 0x409d86430d4a 0x2042022caa50522 0x25400e8045154a) (w 0x6600c8a430032 0x76431824310f1 0x2db451189090b39 0x11643188ad10f2))) (q (q (w 0x1ee4318b6d10f1 0x242408b87270089 0x218c43c807b074e 0x288a022c6710002) (w 0x242439381ab0ce2 0x1f341d38b6d022e 0x21cc42e88a7116e 0x640228aa50002)) (q (w 0x357c2708b72808b 0x72c33888bd0642 0x1ee00f80db08aa 0x19ec44780130691) (w 0x3445a88141040e 0x16745b989091852 0x23ec0e583211096 0x22f4000842f085a)))))))) (q (q (q (q (q (q (q (w 0x1f9a04ac7d7115a 0x105c009823b0692 0x50468a888f094a 0x1c9448187a114d2) (w 0x154427c8c57012a 0x22b445e80db11ae 0x1ec21640138fae 0x22b43388001085e)) (q (w 0x243c6a784a480f7 0x149c03d87251206 0x205c00984ef129a 0x19c445e88ad0fae) (w 0x86a009c86301b6 0x336a03dcb510696 0x19c4000842d0c92 0x12e45ab849e812b))) (q (q (w 0x19742c186190976 0x226c42f85df0ade 0x1d24324881f19b6 0x1ab468a8c190dd6) (w 0x1ca43b887a10d72 0x215c04a87250e4e 0x218204ac67110aa 0x20a204ac095113a)) (q (w 0x144450040eb97d6 0x3ac277894d0a4a 0x421781c5156e 0x4c33880950c92) (w 0x321a075c019008a 0x41c303807b0622 0x2894335866d0aaa 0x240c0a08c0b082e)))) (q (q (q (w 0x25409d80eb0e4a 0x1ee00c80450026 0x6403d889d0025 0x15643364013808a) (w 0x138460988d0808b 0x72c1908d5f16e6 0x2fac217842d1056 0x1f3445b88a70002)) (q (w 0x13b44d7407b8ce2 0x8d4010882b151e 0x2d4468a862d094a 0x240c48787a114d2) (w 0x1f34338807b0e4a 0x217406d88a7116e 0x4e00c801311c2 0x4fc23184db0b41))) (q (q (w 0x9cc3048b350396 0x16142e9842b04de 0x1c9c5ab829b15b2 0x2a1c4998687122a) (w 0x113c22887590ef6 0x1c1c3828909168a 0x352c11b86a90dfe 0x227447588f10ade)) (q (w 0x22fc3ed80011136 0x20cc197801f115e 0x1fd406d88f50c92 0x4c471886511ea) (w 0x2a9440b40138032 0x4a00cc013142a 0x6dc210407b8286 0x6403d8810812b))))) (q (q (q (q (w 0x6455288628033 0x235a00cc01910ba 0xd3c434401d803a 0xc5c210407b869a) (w 0x2d840db866901d7 0x72083ca250aa2 0x150c4248107154a 0x4461b88001084a)) (q (w 0x148c336817101d5 0x287452c84af0aae 0x4fe12188d081d7 0x4212887301d6) (w 0x6f2075c53d0222 0x3ac40288170486 0x3ae00c80130002 0x2cea088c64f16a9))) (q (q (w 0x4443c883ab0b9a 0x25940654143897a 0x15442b284ed0222 0x22b445e85430ca2) (w 0xaf415b883c8197 0x13bc26081110756 0x74c06588d70946 0xcac21581c50396)) (q (w 0x442588bd115a 0x14c456f40cb8ca2 0x1a9c362876302d2 0x4441d583ad056e) (w 0x74c6228111869e 0x210c44b842b0396 0x10943e488b5114a 0x36c00986510002)))) (q (q (q (w 0x1c1c49986ff0e2a 0x640a089090e4e 0x1304224814282d3 0x5a425184ef15fe) (w 0x24cc39380cb156e 0x242438a8759150e 0x5041a786ff0e0e 0x285c42483e3111e)) (q (w 0x194400084b50276 0x6406d801f0026 0x36620b80d88197 0x19a420e889d0c0d) (w 0x32c40b854d12a2 0xa8c41540cb81d6 0x4442768147135e 0xcac21581cb03a6))) (q (q (w 0x1bfc38a80db09c6 0x1c1434387071266 0x1c9c3e688b7114e 0x44600081411212) (w 0x302c0888bf91089 0x4c328872f11c2 0x204406580eb0032 0x5b421740138196)) (q (w 0x148c1d886628033 0x41a065c535095e 0x1b1c0b540eb8a6a 0x6c68a81170226) (w 0x249c36487a10722 0x189c30d864b0c9a 0x10bc00c87230e4a 0x22b447a852b0ce2)))))) (q (q (q (q (q (w 0x73c0008879117a 0x109406580ea8037 0x4c00d8a250aa2 0xf2463a8afe8197) (w 0x1adc44780eb921e 0x18f43858cc306aa 0x7446b84ef0236 0x32c06a800110f2)) (q (w 0x327200dc0130036 0x294158401d8a9a 0x105c09040cb9386 0x1934487888f15fe) (w 0x19c421780190e4a 0x73c00088f50a56 0x7400d411181aa 0x11c2de82ac803b))) (q (q (w 0xd3c56982e10506 0xcbc43183e51062 0x5fc21283190c62 0x44e44780d5039e) (w 0x158422d846d03a9 0x16d42508a570b2a 0x17dc2bc86370966 0x504431835f07be)) (q (w 0x44c21587251206 0x19b420b8aef111e 0x1f64331865f0a9a 0x73c00d8111003a) (w 0x44429a80010026 0x235a00dc0130036 0x6c27684ef1582 0xeaa00dc8e1003a)))) (q (q (q (w 0x2ecc392401d840a 0x19c4295842f0032 0xd5408d870a8033 0x32445da41118002) (w 0x302a089c5510606 0x330c08886b701d6 0x3ae06a811b0c7a 0x3192088caa50035)) (q (w 0x1fc40a0411781aa 0x4fe09f885c8287 0x21cc46880eb11c5 0x6400d80eb98d2) (w 0x3540888c9f18d2 0x5a60008013039e 0x5a409fc13f10e5 0x5a60888001193e))) (q (q (w 0x5a60b48b490035 0x73c000801901d5 0x31a400d801301aa 0x5a409f811102d2) (w 0x2efa075c1110002 0x2d2464f413f8bbe 0x1fc5f741698036 0x107466c85b91506)) (q (w 0x31a40a88a310c86 0x73c06a811102d2 0x6c075835f0026 0x217466c814280ff) (w 0x28c406c888f0002 0x31a400c807f11c6 0x4ec08880eb02d2 0x4c06a81cf0002))))) (q (q (q (q (w 0x189c35f40018036 0x1c9449387a10722 0x166c30340138e46 0x239400080928033) (w 0x44c40340018002 0x674050819a8037 0x2c9c18882e680ff 0xc3c593409380ea)) (q (w 0x24c33540eb80ea 0x5dc0cb409381d6 0x4461208c4c81d7 0x1324513817300fd) (w 0xf1c08089451946 0x44e47085410fb2 0x10bc08d83ed0241 0x242454387270296))) (q (q (w 0x44c43189130e0e 0x44e47080011196 0x235c65a84f3134d 0x486465810f0236) (w 0x10bc0a1c9290f35 0xb4c0b989b682a3 0xd844a282210992 0x23c16a4169878e)) (q (w 0x8a4377867f0582 0x354c60c83f507ee 0x218c0648151157a 0x1bdc48187a102d2) (w 0x10d456a8725002e 0xe94089832b0bce 0x232c45688bd0fae 0x2384090884b11ea)))) (q (q (q (w 0x27a00bc00110f2 0x3094486848500ce 0x8a411d81450192 0x244c60c83f507ee) (w 0x19744318151157a 0x1bdc48187a102d2 0x179c21a87250e52 0x238409080170656)) (q (w 0x232c425887911ea 0x1f5c45e88ad1062 0x241448540178002 0xf1c1b0880301d2) (w 0x2434242861880cf 0x306406480d70452 0x1e843568913157a 0x2efc39287291206))) (q (q (w 0x32b4308409f886a 0x27a074c32b1442 0x1f3442285e70656 0x238c42e88a7116e) (w 0x346c43a409f954a 0x16ec2e0872510ee 0x21441958bf3086a 0x27c437883910e6)) (q (w 0x20aa04fc00100ce 0x516413811397ca 0x5e0008017013e 0x235c65a84f30999) (w 0x218c4938101155e 0x150421781510e46 0x23841f783550242 0x27e00088cb10f2))))))) (q (q (q (q (q (q (w 0x225455b8ac31185 0x4212886f118a 0x5ae53d884482d3 0x5a45f288e310e6) (w 0x5c447809f111e 0x27e4cd88d2802f 0x23320b6c9e3002d 0x23aa0b8c0010ce2)) (q (w 0x21940cec8f119e6 0x2fcc61985c10ce2 0x21320b8c1710a0e 0x19c443d41ab8ce2) (w 0x75633888e2837b 0x19c0d581bd02e2 0x5b400b8a190002 0x5a65f2816882e3))) (q (q (w 0x2fcc61985c10339 0x5a40ea419d8a0e 0x5c0b68171111e 0x5a61e38d46802f) (w 0x354c216831b16e5 0x50c47d416d8e46 0x2af411d8c248287 0x4342fc8a3282e3)) (q (w 0x218c20a81428357 0x714465854102d2 0x238442580010242 0x5a643c8831002e) (w 0x212c0b48a7b111d 0x23d4338887911ea 0x75610482c082d3 0x32406b890302d9)))) (q (q (q (w 0x335c3e9870d124e 0x2adc461416d8236 0x1f14451885902da 0x216a0b6c0011166) (w 0x1f942e082e9013e 0x2bcc0b6854117e6 0x8a40b8409f838a 0x814160416d957a)) (q (w 0x46424882d505ae 0x17742f3865d0cae 0x242437d87270f4a 0x1a8c376816d0e0a) (w 0x74c0e583f5084e 0x4663e688b7114e 0x50c47d813d19d5 0x19c404f885d0232))) (q (q (w 0x20ec0008067074a 0x2ad411e89ea813f 0x15ac2e0849d10ea 0x141c5f985e70656) (w 0x21cc42881bd0a82 0x71404f886f1072 0x219204fc00100ce 0x213443d88e3033a)) (q (w 0x4033809f119a 0x29ec5f288cc80cf 0x2f94420409f8002 0x238a04fc001013e) (w 0x2ad204fc09f02d6 0x179c195856b093a 0x21cc0de85410a0e 0x21bc43d8bd71072))))) (q (q (q (q (w 0x4033888f013e 0x5c0b48145038a 0x80c33940178002 0xddc0648d5280cf) (w 0xea415b8b72813f 0x148c19581630856 0x8a433d84ab0a9a 0x32ec55e80d70192)) (q (w 0x48445688bd0fae 0xd541f780011196 0x249c48186b10e46 0x235c1f78cd70e1a) (w 0x284c083888f10c6 0x347443c84251a56 0x4465817f0ca2 0x4f611e8abc8233))) (q (q (w 0x5c425811911c1 0x15143b688268233 0x415c41439426 0x2fcc42e41458232) (w 0xea20b4c81f0b82 0x8a44c18679056e 0x32ec55e80d70192 0x1f34453835507de)) (q (w 0x72c0e989030d62 0x46c66b8ac30e1a 0x2fcc27b88d10656 0x132a0b5c3ef0c82) (w 0x17042c7882b0a0e 0x5a4255865f02d6 0x40a189f482d3 0x33cc61988d482d7)))) (q (q (q (w 0x5b646888d30a0e 0x240c09e8aa511b9 0x304c0b68cd70e1a 0x249c66b416d87de) (w 0x4f44bf86ff1052 0x5a40b5816d105a 0x1514695888f07de 0x4640a1817f028a)) (q (w 0x21ca09ec001002e 0x443785c117e6 0x2a646198876828b 0x245443788730a0e) (w 0x21d411e8a490e0a 0x2144695888f028a 0x50c09e886f1042 0x4f600080170232))) (q (q (w 0x21042e08bf31089 0x113453c41458002 0x1dc44228bf314d6 0x335c65d870d018e) (w 0x211c60988430236 0x223c2e883ef028a 0x20dc2a28d2b0cbe 0x4f44208839103a)) (q (w 0x400b81190286 0x4663d28c2c802f 0x134422685890ee6 0x15b429d88e90442) (w 0x17b400088cb0c6e 0x23fc326825b11d2 0xd7c080888f0706 0x446587d912d6)))))) (q (q (q (q (q (w 0x232c2e181aa827b 0x27a0a2c8e10002 0x514418409f86a2 0x5a6195884a828b) (w 0x10b416982fb16e5 0x1eac39586d7086a 0x8f42f68c591852 0x10d434d842c82d7)) (q (w 0x242437d872705a6 0xe240b4816b0e0a 0x17b445688bd0fae 0x212c09e8863047a) (w 0x5a647a8671074a 0x193452489090231 0x8f42f68169111e 0x212c47a813d10c6))) (q (q (w 0x5c418814511d2 0x4f61f0824e8233 0x446589e911c1 0x5a6579842a828b) (w 0x5a40e285051791 0x292448487270656 0x4465872f111e 0x51447488e1047a)) (q (w 0x4465813d10c6 0x5c418884b0232 0xfb4124839a8233 0x21641af80fd052a) (w 0x27ac5de40fd956e 0x300446480fd047a 0x4ec4628671118e 0x5c08c8bdd0002)))) (q (q (q (w 0x10a07ec001119a 0xe24027829507da 0x339c0b5404397ca 0xcac021885d047a) (w 0x229c45b87cd0ce2 0x2f745f288e311ba 0x10e00b811901fa 0x2f742f385e311d5)) (q (w 0x209a021c1190086 0x10c415800117ca 0x2f9442240438232 0x408c804f9082) (w 0x33dc54c40438086 0x216446480fd847a 0x3f446f413d918e 0x4f45f288dd10ba))) (q (q (w 0x2f740278c010002 0x13e397888f0002 0x141c5f9858f0995 0x441384ab1056) (w 0x2ff4417413d8cbe 0xdd438289151532 0xd3c09e882d0f7e 0x209c40e881f0a8a)) (q (w 0x1cbc0a1888f009e 0x400b81190086 0x334c6608656802f 0x1c8c39289270f42) (w 0x14145e04043885e 0x446587d911c2 0x1c9c3388a96809f 0x218c06989131212))))) (q (q (q (q (w 0x73c47a8879009e 0x13e4258017102e 0xb5c16a822b0581 0xfd41fb868300ca) (w 0x4843a280130de6 0x1e844708c5d19a6 0x2efc392852d0dee 0x19c41958a7b086a)) (q (w 0x22b445e87d70002 0x13c47485ed039e 0x212c43c881711ea 0x1924462404f802e) (w 0x13e02789d10002 0x223c0838cfb11ad 0x232c29f8879084a 0xec44a841078002))) (q (q (w 0x41c29f86630faa 0x238419580011196 0x13c00b884b102e 0x46c2768ad0809f) (w 0x223a083c34d01a6 0x28c402741199586 0x46c5ad8042809f 0x348c2fd85511052)) (q (w 0x1ab441585070c22 0x2dec39287290f42 0x209c19586710bce 0x73c41888210002) (w 0x5c02787ff103a 0x4ec00d882a827b 0x50e1e489768037 0x50c40f81070c89)))) (q (q (q (w 0x6c414832b0232 0x20740e7813d1066 0x209c41888210ffe 0x6e00b8001009e) (w 0x159409880ad03f5 0x13cc2a8856109ca 0x1e8432e852511c2 0x19c42f384350e4a)) (q (w 0x212c212813b0656 0x232c2548817039e 0x24c2027c8f50002 0x2aaa083c9d7126a) (w 0x20c464285511732 0x46600d88e106be 0x464082c10511c1 0x13c00088cb0276))) (q (q (w 0x31ca027c0170036 0x105c0c9866b0182 0x466127897307d2 0x240c3d0809f0f45) (w 0x10d466a87250476 0x218c338832b0bce 0x6c212813b0232 0x20c445688bd0fae)) (q (w 0x73c42580011196 0x23d40278017102e 0x14fc2828968813f 0x25cc4ab88ff11c2) (w 0x446587d90276 0x198c48889508233 0x232c08c88e10a7e 0x20c4027809f0002))))))))) (q (q (q (q (q (q (q (q (w 0x209a027c01b002e 0x4027809f9462 0x4c6027897f0233 0x2e9447f89230c6d) (w 0x2f741af81ad12ae 0x138c4fb8a98827b 0x237c46e885d01a6 0x2ac409e88451022)) (q (w 0x4ec6008bdd17ca 0x13c08c801b002e 0x44c08c40178262 0x2e8a00bc017009e) (w 0x347c1ee8c5f0126 0x6e12982cf102e 0x13e1298739102d 0x232c2e1810d139d))) (q (q (w 0x24e12988e10002 0x6c447831914ed 0x10a00dc2cf1a3e 0x40908551192a) (w 0x337c00d81cf11c2 0x446586710126 0x205a00dc8f510f2 0x54452e81c5184e)) (q (w 0x13cc2a88c950ce2 0x24e00088cb0242 0x2382086c0d31225 0x5c00d88630126) (w 0x6e47a88791062 0x24e2a089ff17d1 0xf1456d8a3712ad 0x44e1f683ef111e)))) (q (q (q (w 0x10c22b85c31601 0x44c217801311d2 0x18f43ec804f039e 0x19c443c88d70236) (w 0x446588f504a6 0x1f6448080928027 0x1d412a8a9d11c2 0xf2c4ff8b170efe)) (q (w 0x44658831002e 0x13e1f683ef111e 0x10d43ef8d1117a1 0x244c48487270f4a) (w 0xfdc027881701a6 0x22b445e87d702a2 0x195a089c8f50ce2 0x1e8439181199a2e))) (q (q (w 0x223c38689270c9a 0x2384027809319ae 0x7140e781cb102e 0x22f43eb80170226) (w 0x46c00088cb115a 0x4c43188f50ce2 0x20c400b801b11ae 0x4ec082401390f2)) (q (w 0x4465897707be 0x13e08d87d28037 0xfbc027801b11ad 0xf34431888f01a6) (w 0x25d440b897707be 0x232c00b88790026 0x19c421740138002 0x11c0a486b90e4e))))) (q (q (q (q (w 0x329408783ed048e 0x1dfc13d89bf0376 0x31c08180ef039e 0x94c1ee8383102e) (w 0x4465824f06be 0x2d406b82448037 0x292432b82050b92 0x1e841d583ad1262)) (q (w 0x1c8c39287151206 0x13e1a7864d085e 0x13c447841713f5 0x22b445e87d7059e) (w 0x23d4338801b10c6 0x5c4188013082a 0x1c9c3d28118809f 0x2d632689311212))) (q (q (w 0x1c54391879f0231 0x1cc6a040ef8c9a 0x3bc1d681630332 0x19341a780b5018e) (w 0x23842a08093111e 0x7140e781cb102e 0x218c3388415009e 0x1f5c00b88f50036)) (q (w 0x20c445688bd0fb2 0x4e00980011196 0x28fc05e85050999 0x12ac2a68951159a) (w 0x25dc1e689750a7e 0x232c00b801311c2 0x404f40138002 0xf2c69e401b8026)))) (q (q (q (w 0x13e1b384170326 0x6a049c36b1635 0x4a00dc01313a2 0x18cc2d74013954a) (w 0x20aa04fc2831546 0x1972009c01b0026 0xc6c216401b8bce 0xd7c1cd40b587ea)) (q (w 0x3be0d8879a817b 0x40e10782130735 0xa4444c80170fe5 0x44e1418c88820b) (w 0xf740ed89010209 0xd7c5a78c85035a 0x4d2082c1010b56 0xb2c10f4119836a))) (q (q (w 0x131c52081348243 0x107c577839f0952 0x3c081820f052e 0xd7c64681010706) (w 0xac406081e28207 0x143423b8113073e 0x133423a808b09ea 0x321408288ff018a)) (q (w 0x14ec08182671a66 0xc41c083dd191a 0x306080835f0706 0x9442c6895f1a65) (w 0x323408083830182 0x40429d8a5b06be 0x31614085628183 0x2f7a081c5ed14e1)))))) (q (q (q (q (q (w 0xa600380290272 0x69c04b852b03ad 0xeec121895315be 0x128c277834d01b6) (w 0x44e13d8246820b 0x264a098c3270619 0x14c48e41398a16 0x4c3fc405386be)) (q (w 0x7b41628402827b 0xd3c49f41438796 0x10bc0e48bd0828b 0x1b420a4c671085a) (w 0x19aa0a8c3330642 0x1d2a0b4c3b304b2 0xc7c4be416b8e62 0xd8c4f8416d8662))) (q (q (w 0xd545b5891a82e3 0x67609581928333 0x61c4f5862b158d 0x236c4bf88f6830f) (w 0x6ae0008013119e 0x17bc16b848d0b15 0x6c653b888e835b 0x2f2a0dec51f076d)) (q (w 0x331a0e5c1530176 0x3064689897d17a2 0x265c2f6877483a7 0x12c409284e683af) (w 0x45608a8b22824b 0x562ee80150e7d 0xaba0edc5791521 0xd4a0f1c0610b7a)))) (q (q (q (w 0x1e8454040c98192 0x8cc08141fb8ee2 0x3462081c7a10ee2 0x1d407f41ff8b7e) (w 0xeb44a7865681ff 0x9ec67f87f68407 0x220c1ce420586d2 0x81e1af800f0246)) (q (w 0x82e4798bf111bd 0x11e2107c0e715f5 0xaec106421388be 0x53a106c57304da) (w 0x59c350414f839a 0x86e1b08cce839b 0x22ea114c3271515 0x64417542318bce))) (q (q (w 0x50e0f68143058a 0x110c21e833f0809 0x8d62808aec8323 0x1cfa11dc3ef17d5) (w 0x193468742418b52 0xed410e8b30848b 0x19ac336851f076e 0x344c4818240843b)) (q (w 0x1eac39282419832 0x91e338829317d6 0x9261b083bd1365 0x171a127c9710415) (w 0x166c23442518b36 0xa3e2bc820a84cf 0x82a149c59b0afd 0x16b410542958b5e))))) (q (q (q (q (w 0xaae2d8820a852f 0x82a156c5b50415 0x16f410542b98b72 0xb2e2db820a8583) (w 0x82a170c5b30415 0xa0c10542e98b4a 0xbae2be820a8507 0x82a178c6050415)) (q (w 0xa2410542f388ce 0x9f613e820a8513 0x82a140c2810415 0xa1c105428b8516) (w 0xbd64ee820a850f 0x82a17ecb490415 0x22141054303911a 0xc3e41f820a861b))) (q (q (w 0x82a188cbc70415 0x3004105428d851a 0xc6e5fe820a8627 0x82a190c9a30415) (w 0x1e0c105432d9866 0xcce672820a8663 0x82a1a4c93d0415 0x2a541054353958a)) (q (w 0xd6625f820a86af 0x34da1c6c95d0415 0x144105439f8b36 0xec6529820a80a3) (w 0x82a1ddcaa30415 0x27c10543c9954e 0x78e0f1820a813f 0x14a0b4c59b02d1)))) (q (q (q (w 0x76c10540538b36 0xf8e4cc820a83b7 0x962062c0c50415 0x166c103420b8b36) (w 0x144432287d8840f 0x14006878b0fb2 0x2e00880058016 0x3614782e10b29)) (q (w 0x22a008c493076d 0x14202408b800a 0xb860028a0e84b3 0x27f21dbc0051419) (w 0x140dc43f1800a 0xc2e002830a8373 0x282a1fec0050f2d 0x145134403800a))) (q (q (w 0x104e0028aee880b 0x2ab220ac0050f59 0x140bd441b800a 0xc46002831082f7) (w 0x7b2171c00505c5 0x145ba41ed800a 0x102600284088843 0x26e2213c0051941)) (q (w 0x141904429800a 0x10ce00289568643 0x23fa0f0c00503c1 0x1439b4447800a) (w 0x112e00289688893 0x34ca065c0050195 0x144ac4455800a 0x50e002814288af))))))) (q (q (q (q (q (q (w 0x2baa002c0050321 0x26468241918682 0x6bc536829f05ee 0xd3400f83931612) (w 0x2ac045409984ea 0x6be21e8307036a 0x1fca14fc2810115 0xae432142f794d2)) (q (w 0x17a222fca990683 0x118e38489550b52 0x344c0e98d250e7d 0xfd423187ab1832) (w 0x91e641824707ee 0xc6c4c98a9911b9 0x342438289150a16 0x1fcc44c801701a6))) (q (q (w 0x211469588110a1e 0x87200bc8e513c2 0x278400b84070786 0x142c322401791ca) (w 0x4e407e88dc843b 0x5c60588450636 0x23c037446791c6 0x10ac1518b6f04e6)) (q (w 0x239c66c8c31031e 0x1c9c29283d91132 0x197c33086cd0d0e 0x178438387051212) (w 0x33d411b83770ba2 0x264c2e288dd1056 0x22dc285831b0c82 0x34c167834f0f9a)))) (q (q (q (w 0x25d4408850f0fe6 0x238c23380171816 0x23742f18cf4802f 0x16fc15c8845069e) (w 0x36441583d91816 0x21cc5188643014e 0x226446288d10746 0x238c00b88e50fe6)) (q (w 0x1fca037cc370d4a 0x1bc047c001186e 0x2c2200bc017118a 0x2342037c873062a) (w 0x13b401e85030946 0x49c045403d8c8a 0x36614181e2814f 0x299a0c7c36d06dd))) (q (q (w 0x2620f1ca6d0c1a 0x644e5409988a2 0x5e00b88e0862b 0xc6e1f981c9085d) (w 0x5ee0c7817b0769 0x9921b6c4551935 0xbcc092426586be 0xdbe29c88e2824b)) (q (w 0x5c42e899111c5 0xfce1678cee8747 0x238c509853d11c5 0xe8a233c01710ba) (w 0x190c470436f86de 0x7340a7819888d3 0x2d3a0a7c9270236 0x302c0a7887300a6))))) (q (q (q (q (w 0x21144f782930892 0xe7c2b786391102 0x1a3448a84690572 0x2bfc3a687570ea6) (w 0xf5445388b711ba 0x231406a84ed0a4a 0x20ac35288d11022 0x119c3f9836f1462)) (q (w 0x5c42e88e10746 0x191447088ed11c6 0x5e4708c3711c2 0x5c44c808f1189) (w 0xa44009401791c2 0x238410e801680a7 0x14e02988e4802f 0x2cc2047ca311055))) (q (q (w 0x10ec335821105b2 0x53e53284070436 0x666326888f077a 0xcdc0dcc1b90cd9) (w 0x9d418c8299108a 0x5c059843b087a 0x128c35288d08167 0x21cc69d83550c5e)) (q (w 0x302c05983ed081a 0x6640478341029e 0x2314000889911ca 0x75a059c017043a) (w 0xf4440888450a56 0x23940cc80b307a6 0x23140008899002e 0x23e1a0808f043a)))) (q (q (q (w 0x2372059c2d111a1 0x1fca047c08f11da 0x23e322808f0a2e 0x133a0a7c9a10fe5) (w 0x1a141bd419988aa 0xa661a088e08527 0xbda1b7c0e106f1 0x142c462845f122e)) (q (w 0x11a42df88dd047a 0x2384322884511c2 0xd9c11142f7986e 0xe7e4d488dc86f3) (w 0x2a1217bc2f711c1 0x30447243a38b86 0x114c0b5849e8183 0x23c470416b8906))) (q (q (w 0xbdc22fc85d0893 0x2344251836e85ef 0x119e1b58d0a86df 0xddc1ba80cd0221) (w 0x44602d87f6819b 0x14e4708053029d 0x80c0e081a302a1 0x64a0a7c64d14ee)) (q (w 0x105c0b441a38246 0xfc40cd416986ce 0x1e2c0b9853b00fe 0xbdc1e589ff031e) (w 0xcec21388e480ff 0x14c44c82f707ae 0x1e2c29d80fe8337 0x10ec20388e481ff)))))) (q (q (q (q (q (w 0x226417b83bf0676 0x13fc1b7405380a6 0x274432388c509da 0x66c40880170b8a) (w 0x2384047885d069e 0x22a029c0531112 0xa4a0cdc33d066a 0x96458e41c19592)) (q (w 0x2722149c2f700e6 0x249c11b856f0132 0x24ec38286870dfe 0x21cc08280b28133) (w 0x1d1447086d50842 0x149c48487a51832 0x45db81411132 0x237417b88b7114e))) (q (q (w 0x2044029882b1776 0x21741a7864d14be 0x2ce00b88c50892 0x22640f48bad076d) (w 0x41640882f7059e 0x7a40828bad1741 0x204417b82cf1132 0x20ac5dd839e820b)) (q (w 0x193405987f300a6 0x5c224885d069e 0x38401e40b391c2 0x217446281050a56) (w 0x2cc47086710892 0xb4446e403d802e 0x45c4d288d10bbe 0x1c1c49988e10c9a)))) (q (q (q (w 0x1fcc0a089090f4a 0x112442e8017007a 0x128c2454105918a 0x22dc3e688d118d6) (w 0x36c0a080531056 0x2174462803d0fe6 0x204421088730892 0x2cc64182f7020a)) (q (w 0xb4447040b3802e 0x2acc17e41058166 0x2454059810511ba 0xf43f981410e0a) (w 0x5c224885d11c2 0x239446280531056 0x1d40c78292807b 0x2ce17b83bf05de))) (q (q (w 0xf444482dd1631 0xb6420a410585ee 0xefc0a180ea822f 0xbdc016811700ea) (w 0x28dc58b878b020a 0x239417b83bf080e 0x2bda075c03d1112 0xefc0ee81ed0836)) (q (w 0xefc20a82e6820b 0x41416d843e822f 0x1e2c03a80eb022e 0xefc2038a37162e) (w 0xf444482f711ca 0x1bfc59f88d08283 0x8dc54f89cd05fa 0x1fcc47088dd0bbe))))) (q (q (q (q (w 0x31c072802f0b2e 0x65c42e86330696 0x21cc0b782491366 0x2cc170808b0632) (w 0x45c16281411286 0x1e2c03a80eb020a 0x2314029882b162e 0xefc2038a37002e)) (q (w 0xf444488e505ee 0xbdc1df80048167 0x101c0dc803d1112 0x222417b82c511ca) (w 0x116c2fa40eb807a 0xefc328803305de 0x3ac17b803d1112 0x30bc46e4105802e))) (q (q (w 0x414110826314d2 0x27940fe80a50142 0x10fc0f087f30212 0x231429588e5080e) (w 0xf444482f7058a 0x2cc408885d01d6 0x124c12440a1802e 0x222447284070142)) (q (w 0xbdc1df8011007a 0xf444488e5080e 0xefc2038a3702f6 0xf444488e505ee) (w 0x28660f839e8023 0x14c66c882b0db2 0xe6c135808f10ba 0x4444c80010fe6)))) (q (q (q (w 0x22241b38417118a 0x29647288e1007a 0x137c24f8b7708c9 0x69c1ff854900fa) (w 0x331414d40b38946 0x1c9c48186e701a2 0x20ac3e68ae10e4a 0xe6c135805319b2)) (q (w 0xf44448367082e 0x345460c873f11ca 0x217464180a50f56 0x226400b88e1011e) (w 0x229c45b88c50022 0x33140718b7c81d7 0x240c06881059652 0x3ac05984350e4a))) (q (q (w 0x1bf438b87670e8e 0x1cfc3a2867d0e76 0x1e3c3d58d151832 0x234408780a50ebe) (w 0x1f34439819d0326 0x222441588b7114e 0x336464188e5007a 0x231400087f300a6)) (q (w 0x2384047885d003e 0x2960088899002e 0x2af468a8c1917a9 0x2ce48187a101a2) (w 0x1e2c03a83fd033d 0x10d41f681c5162e 0x394059872515c2 0x91c40889ff0796)))))))) (q (q (q (q (q (q (w 0x2384047885d014a 0x320c0008cd90fe6 0xf444480111132 0x22dc45387cd118a) (w 0x14c41582f7002e 0xf2c58b80fe8023 0x22241f681c513fe 0xbdc11d8ae1086a)) (q (w 0x91c4088cd90022 0x1094029882b002e 0xf645b88a70f9a 0x1bc53b85d10619) (w 0xe24029882b1112 0x9d4150406f802e 0x1d422e800d0066 0x2374470806f00fe))) (q (q (w 0x2af449d80c70442 0x249c48186e71226 0xf439187250e4e 0x229c3e682471022) (w 0x20ac17b8017116e 0x14c66c84250022 0x1e84120400d88be 0xbdc2498c1c807b)) (q (w 0x282037c41706ce 0x69c3f98a6105fe 0x2b8421a895b1a6a 0x204401e87250dca) (w 0x23c42e88e500de 0x229c3e683a511c2 0x33644158017116e 0x1be006887300a6)))) (q (q (q (w 0xc6c23187ab03a5 0x117c01e8725063a 0x22dc45387cd1022 0x1bc44480531056) (w 0x304008403d802e 0x4425a8cd080eb 0x229c45b864d02fe 0x5c0378889007a)) (q (w 0x28611081fe80ff 0x1c244988a49018e 0x2374470807f0f56 0x1d442e834f1776) (w 0x1bc444864d007a 0x20ac00b800d10e6 0x2922006c01100a6 0xd3c5dd88dd0142))) (q (q (w 0x44029882b0c9a 0x238400b8931018e 0x442e88590807b 0x196432b852511c2) (w 0x237401e89090f4a 0x20ac326834f1776 0x6f201ec01700a6 0x101c335866d0416)) (q (w 0xf444483bf11ca 0x36006889905ee 0xf62ef8237030d 0xf446e824f11c1) (w 0x14c4158017001a 0x4e4470400d88be 0xefc0b440118022 0x29240f1888910e6))))) (q (q (q (q (w 0x1de43bd87090db2 0x8dc14c8ab30ede 0x20ac17b801111ba 0x21744728c8300a6) (w 0x5c00688e1011e 0x11bc23584ce801b 0x5e338803c8023 0x184a01ec5150019)) (q (w 0x32029c7050d5a 0xbcc14a406f8a22 0x1fe29a800c80eb 0x32047c5050019) (w 0x141c00640a183e2 0x30629f800c814b 0x32072c5090019 0x7ac00640eb83de))) (q (q (w 0x4262a0800c81ff 0x3208bc54d0019 0x155400641398a9e 0x50e2a9800c8283) (w 0x320b4c4a10019 0x144c006416f8aba 0x61e27c800c82f7 0x320c7c4fd0019)) (q (w 0x7dc006419389e6 0x6762af800c832f 0x320dcc5330019 0x152c00641bd8a6e) (w 0x78e0f2800c83bb 0x320efc1df0019 0x7d400641e583f2 0x7ae2b5800c83d3)))) (q (q (q (w 0x320f6c5610019 0x159c00641ef8aca 0x362b4800c83e3 0x4920c8c1f30321) (w 0x8ac10641258a02 0x7d6326820283e7 0x74a059c6710165 0x1fc4c841d38ce2)) (q (w 0x7e603f866283ef 0x7b200cc3170031 0x19120f6c1ef015a 0x96c57e41fd80de) (w 0x80e0fe88bc83ff 0x82e0b481e50019 0x11e2106c1e30115 0x224583422b82d2))) (q (q (w 0x9061ea880c8477 0x232a123c12306ad 0x80c48f424999c6 0xa4e1018a60849f) (w 0x1e8a14cc2031575 0x80c33f42a18406 0xb66101873e85a3 0x1a9a16dc2030d45)) (q (w 0x80c34142dd8406 0xbbe10186ea85c3 0x199217bc2030901 0x80c58542ff8406) (w 0xc6e101852e861b 0x2c4a1b7c20312f9 0x80c5cf43758406 0xe9610184a6873f)))))) (q (q (q (w 0x1b420d4c2030351 0x80c5c643b78406 0x37610180dc87e3 0x2c0a1fec2030c41) (w 0x80c48643ff8406 0x10861018b9a882b 0x74a0a4c2030291 0x80c0b641d38406)) (q (w 0x56101801482db 0x53a0a8c20302a1 0x80c04c414f8406 0x2ce10180b28133) (w 0xdd2101c1231789 0x1cc416c4375812e 0xd7c31b442788a6 0x12ac0dc88fc8893))) (q (q (w 0x10ec0f2825888bf 0x1622002c3bf000a 0x242448a87a514de 0x24e212ccabd0e0a) (w 0x79404543bf8c9a 0x7f4465446383c6 0x106c201843a88d3 0x2faa201c1e303ca)) (w 0x11ae1aa83ef1552 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,1338767792904755849467804898082820),(2,106115422879917),(5,10872832132),(6,122060287901856),(8,959382183378215060),(9,140192094945305),(10,119697676243873785040093229),(11,563005483121025065),(12,16040583271),(13,1711438235534327853),(14,94905178124557991190765603),(15,974901),(17,129659803073003585993244677),(20,4340913555048982131126227610738821),(26,10330573032681254363156),(30,16711884953),(31,95668116070537),(32,7969952807180618244249),(33,316950432973709795521479311382),(34,17114316959),(38,1188963496839159812),(39,77076917049169904818954392),(40,118209782161510),(41,1391672765245423664),(51,2028404381750012643538557139468292),(53,11068393247788337758237),(55,2040025),(58,1044959372793659494),(61,102266795630643),(63,2072797),(66,1117009816449130645),(67,614083548785542711164722544740),(69,11678236816),(71,1777877),(73,118210252169363),(74,7084410014100092207265),(76,255046176605927825665819869190),(78,61147084221944954860115995012903403526),(79,8560181067393338253414),(80,12953329821),(82,16711885013),(83,824254399589310608),(89,8458074315424676841647544096595974),(90,11806492703664235733037),(92,130869245464505973024653331),(94,104465887043750),(96,16980353237),(97,254),(98,9408857408767146664038),(100,169328347652115),(101,8560149530649933652113),(102,983017482207241834321506705414),(104,169330495365139),(108,824251651548455014),(110,6247232241761881723086555094056966),(114,14564368537),(116,111230473590450124854140973),(117,10805813393),(118,1117009816449163413),(119,11437409201753074081823),(124,1387164214124453908),(126,463926290916220973),(127,10805813401),(129,15385161086952324571177),(130,983017481616946023962196983814),(131,4722929483404561260564),(132,14832803997),(134,1387138925356883993),(136,9408663734191557648521),(137,6752287546632903573640),(138,7951551351285401217082552576319507),(139,2089183),(140,963858841145106578),(144,559605119375428575655932231843),(146,118207768846438),(150,6494015113553259962501),(151,15237474508084322050083),(152,1333121018059104294),(153,819742003801809042),(154,963857191877664914),(155,963870386419859607),(156,1826975),(158,1148554254622400552),(159,38690238368600705240268832),(160,17114587295),(161,14967038111),(162,1387164214527172653),(164,7708107968794513469805570184945670),(167,174245343241615820743776593765341340041222),(168,19646852498292229881921542),(180,1712273),(181,378346903550689284),(182,32039338422151393174601734),(183,14832836817),(184,846776247359135892),(189,1777817),(195,1777879),(199,14564384921),(200,7674714822310257369228),(201,14564384981),(202,16644759742),(203,12953329817),(204,65289853518012018033066130),(205,97318390276254),(206,14832836769),(208,37782141979266044318375961),(209,1148520721598849171),(212,52174673558423494105301199908495392791),(213,47283362398233),(214,107605466447052119063502884),(215,7121298999747059966103),(216,56219773541572457680789552),(220,1810645),(221,104465886945443),(222,1810589),(223,9150404784415958327341),(224,37782916814591226429079572),(227,85837127659277656353087508),(229,100066363891861),(230,124824727087445609443172371),(233,7708107968794144530410048858595334),(234,10994736881380318601255),(235,37783433332437439970910249),(237,1062975417483559014),(238,1827031),(239,10805829789),(240,106114550341785),(241,12953329823),(242,12953329809),(243,74959378268336154930716808),(244,10805780625),(245,120960776274080),(246,122060556402833),(247,122060556402848),(248,122060556337312),(249,1022569000003632902621381337123),(250,38690238400109409554808858),(251,16980123829),(252,2072764),(253,15385147566807594008612),(254,249),(255,1031423831812808851),(257,824258248752439443),(258,77075773301490041740353689),(259,6752323574879495544935),(261,122060287778961),(262,106114550341776),(263,6752323570481449033864),(265,68916741666351188985053316),(267,74960411421128766241579052),(268,124258908168355),(269,9408708775686597681322),(270,2040021),(273,1148520721599053990),(275,1603340847750127651),(276,1333090231464960005),(277,972886384317702280),(278,139102986395821),(280,13577380167727379226665),(282,968374535937269896),(285,97318323159199),(288,1139516820879220900),(289,3210116308882340356121),(290,1711438235534057517),(291,74960411403097873044242534),(292,1117009266021408789),(293,1117018613012013202),(295,3166831053069703132748883200831401373210902534),(296,1117020815994716263),(300,316950432973871928406599704612),(306,1031424932129742981),(307,14362927207),(316,10847144912193109418018),(318,92919941062758),(320,96218610196582),(321,100616656707686),(323,96218475946086),(324,100616522457190),(325,100617059360870),(326,70126036357782601903390822),(327,15369789542),(329,19042721724462630468452358),(330,1044959371652808806),(331,1071984269830963302),(332,163424709612943488351884935172),(335,761200156850913382),(336,119697676243873786583597085),(341,1071980969417031782),(342,15638241382),(348,16712015974),(352,15637749862),(357,128108473950310),(360,1783450743219552262),(364,217710416461890),(365,1765436344710070278),(366,1805968741356404742),(368,1841997538375368710),(369,1148524019999678624),(372,131407277514854),(373,15235047526),(375,216061149020226),(376,140203772993638),(377,14430036070),(378,972895731106103398),(379,222658218786882),(382,16711868518),(383,408356786424695808316473282158346184556548),(385,59156649995001017620999704524785786916),(386,102266461061291),(388,869298092914172041),(389,131403519107230),(390,14500744178934093463588),(391,129757741351014),(392,7121267469050499432550),(393,16711491686),(394,1148524020133904487),(397,3911128624576359579676),(398,11806492703664504168489),(400,968380035039043686),(402,10920675176161690656776),(404,96718788228421267281387537),(406,136903694557286),(408,999917878961684582),(409,104465886896230),(416,2039910),(417,105564995944616),(420,8781668110260619231334),(424,14647012061241271173124),(425,968381683366830182),(427,9150440845104250912870),(428,9150616489340492390502),(438,59546090631134039979999365),(439,32039338422149743168847878),(441,74959784150756118626443400),(442,19344510362924130330812422),(444,140200283398310),(454,1071982616738316390),(458,13134644785965663854597),(460,11400511223751936237593),(463,14610105065593773359110),(465,1031448570824523909),(466,32039744327097051387052036),(467,3136225745947647483926),(472,9408663734190483832934),(475,13903864545800483934175238),(477,855784546461098086),(479,4612172457768638652436),(484,16711876710),(497,16711360614),(504,3726688201035088969732),(505,139103523274797),(510,1697249090063535636489),(511,8782600301559042559174714501341190),(513,1148524020469440673),(514,140200551866512),(516,7932969247040450445456),(521,140200551833744),(522,32039338422143145293692932),(525,106114751766686),(528,1837537374759305261),(529,1031423831544315944),(531,3911088087781196972036),(532,106114751733918),(537,117110136389781),(543,9408708775136103604384),(547,959382731254734996),(548,124258908299445),(549,8117540287063797440674),(553,1459212463857246212),(554,108312969625746),(555,125906229436562),(556,117112082473093),(559,15369699541),(561,12953436321),(562,21878325319),(563,100616455266451),(564,1736788),(565,4612149924927094841385),(586,4501446951832549498916),(589,2251535652839837332216208691347460),(608,12544182333624451440660),(612,1116992224732946578),(622,93393873388691400723472406),(628,8191327264457341788313),(647,16711852185),(653,846764701413179532),(685,1116992224263086229),(724,119997251088368065889673222),(743,15495746963707577983021),(745,195720251220004),(767,886396201104507665721719832580),(769,1648378493627318318),(779,119989614221898738007408649),(782,11806492703663564595232),(796,13134536697925339521029),(799,7969961814379738636420),(810,14020102025498287956060),(827,14499438098204019703812),(829,14647012050793696116740),(832,128107467563177),(834,11400650846886330859556),(835,3481897),(836,129660319644891343849947155),(837,93394242494713510052266004),(843,3318025),(854,3481969),(856,3416379),(863,1711438235534573669),(870,3514653),(871,3547421),(875,3547437),(877,1396149973036736550),(878,12544763301824874299460),(881,31132127499068961018159140),(884,139104060137645),(891,3416365),(893,3481901),(894,3252551),(900,3547445),(903,3449143),(906,3383611),(912,109412279795844),(917,3547457),(918,1116992224464355368),(920,3252549),(926,139648849559684),(936,3449173),(938,316950433490340241070950596628),(940,3383639),(952,3416421),(953,3449189),(957,3383655),(959,136350314676356),(966,12617996332616766644249),(968,15237560108916392214578),(969,103366241132707),(970,38690238400107759884599316),(972,6003793811939173755719486280048646),(973,1396149973036736534),(974,990909029164671124),(976,3416445),(985,124826092412248034099478578),(995,2548021),(1012,881483433638613631562624548900),(1013,10920657160113913798661),(1019,9408663734191557648528),(1053,16711516204),(1093,38688024543115987095158816),(1095,1523770),(1104,7010586999660775391376),(1109,1603406818917769252),(1143,815249400096039045),(1153,3416373),(1155,1711438235534458939),(1156,3449141),(1161,169328482099220),(1162,3481957),(1164,13135149190224514818089),(1170,1026915284316102803),(1171,3383607),(1173,90673421170501635002310673),(1176,169328750534676),(1177,3514709),(1179,6752301060730723270792),(1181,1387164214258737193),(1183,1387164214124494893),(1184,1387137825644060713),(1187,1387141124380270633),(1188,14020102025499227365405),(1189,990910679572750483),(1197,11806492703663296061465),(1203,9150431836807632273561),(1210,139102516519069),(1211,16980287676),(1212,1657456061760274480),(1215,16711868629),(1216,125908175700131),(1220,1148518522240098457),(1221,1116981778567078037),(1222,9335169493522370109593),(1223,14563876950),(1226,14563876948),(1227,13134644787066249257001),(1229,38689352762739087250989101),(1231,103366240968851),(1232,16711491737),(1234,14020088513050138288157),(1237,12544177830023884120084),(1238,70126110225840184721735812),(1240,125906699329699),(1245,316950433490412276672071237644),(1246,4722929492202869096496),(1247,100616656674966),(1248,824256599149428880),(1250,1031430429688086701),(1251,65289041676625739242455173),(1254,11363649243207575085076),(1256,16711852201),(1257,38690238463185095924400196),(1258,1117018063993380901),(1259,1711438235534327867),(1260,14020088492706287280157),(1263,11806208973589176516640),(1264,139102516633773),(1265,138555109154881),(1267,13134644785966536302633),(1269,554002134572900388),(1271,139100369035427),(1273,1657456068538499120),(1279,102815948365981),(1281,8707705475438841536675),(1283,1116992225001382034),(1284,106115422937238),(1288,1261056275853246471),(1293,4722929499900658679856),(1297,1441222253865263151),(1300,1387141124380196884),(1301,10805829785),(1303,11585104753182225391642),(1304,2039977),(1306,1711438235534327859),(1307,855787295844180131),(1308,196266382737444),(1312,972863841443676305),(1315,3800484171886946000916),(1316,169328750534692),(1317,1387155418165714973),(1318,140202632290487),(1319,990910679707459780),(1320,120960776315076),(1323,1117018613817319570),(1329,1376296),(1332,1387155418031357977),(1339,38690238400111058822291504),(1341,562985691509088301),(1343,968374537145335961),(1347,3514649),(1348,11437512782895236112425),(1350,8560081978854747472005),(1353,968378385771675801),(1356,1603338098971156525),(1357,846776247359053957),(1367,11437373172956055093273),(1372,309521886043736399437541646361),(1374,169328482099236),(1380,4612172462718655553572),(1382,139103120826522),(1383,11437512780696078565398),(1387,1116992224397262980),(1388,10920927384338698674184),(1390,316938946591989951557789810713),(1393,1044931881915957393),(1394,66497856896837421186056339),(1395,68311208692245968312369315),(1400,1387138925357015081),(1402,4612172462718655569956),(1404,7822230225905956069522),(1406,99516809420947),(1410,16020112000496532172603412),(1414,972870438983245972),(1415,106115691372688),(1416,8191327264457341984921),(1423,13135468948546837192740),(1424,8449410519962276364451),(1425,970648358311206203257147531286),(1426,779215655408902277),(1430,13208400242012121243686),(1431,38690238368600704434978861),(1436,1531272257522393108),(1443,11806492703664705478697),(1446,815246651317002393),(1447,103366375415956),(1454,869294795788623926),(1458,911162558525106570343185891344),(1459,1148524020133937302),(1460,1148524020133961894),(1461,11437512782895235981337),(1462,1387155418165714969),(1463,10920927381589449711621),(1464,108210888664126757219778598),(1468,15168364722),(1473,11806492703663296028689),(1479,792376530542399082087926087711),(1480,14020102025496744124445),(1481,9335169494620203024412),(1482,1603340297994346537),(1486,15168086163),(1489,136351590015108),(1490,100617461989524),(1500,38690238463185092702781476),(1502,4722929499900188860452),(1503,38690238400125902631862304),(1505,463926290647719977),(1506,100617462005910),(1510,972891882009985093),(1516,990910679572963476),(1523,16980476117),(1525,1441220604597878825),(1533,869298093518225553),(1535,13577380159482451329069),(1537,13134568225872584024105),(1540,534854781217969167059612000392),(1543,881478597640187267867042685026),(1544,972861641278627863),(1546,1044943426788049029),(1547,1044928033423794309),(1548,208915800236139),(1549,999920077649698973),(1553,4612140911130032021512),(1557,1603350193599184932),(1562,48663987168981027150897200),(1563,2039961),(1565,118780098020886115820675078),(1566,5030582332148796657468059751227538),(1568,26307452958),(1571,1711436585126092892),(1572,11068816619138860818468),(1573,13134568224770857803817),(1576,972864940955304072),(1577,7969817686545936883848),(1578,1441222253865050129),(1581,107606942186586264648130580),(1582,1711438235534450789),(1585,125906632220845),(1587,972865490711134341),(1591,1603350193733672996),(1592,106115422937254),(1602,1148518522240229545),(1609,11363649245406598373396),(1620,15975497387372452298788),(1623,12482699315),(1624,136351724232836),(1627,534854781218009700555769921681),(1629,2398342472200383283220),(1636,9335169491871423954988),(1637,8449455562006669320340),(1638,8449599694786998206597),(1643,11437373172956055117849),(1646,8781668110263303856294),(1647,138555109965933),(1656,463926290513543213),(1658,3984960646211776692265),(1660,90673421260580225223573545),(1662,12544231877068844466196),(1668,1387137825308483604),(1670,842272647731814548),(1673,1711438235534204957),(1674,1711438235534270541),(1680,11806776465076047421481),(1683,1044950023857815697),(1684,990910679573217413),(1686,16980353052),(1692,1117009817724272789),(1695,2287643992258494275606),(1698,1387164214527172649),(1702,1387155418031357981),(1704,9150409312211687325828),(1706,983017481616946023962465419270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1052187c261061d 0xd7c4c4446d82ce 0x11d603f865e88df 0x241c4eb85e50635) (w 0x162c0b586188637 0x355223bc6ad122a 0x65c0b0447981a2 0x120e61b88f68903)) (q (w 0x303a242c1691799 0x2b72245c49d0c16 0x1972246c3ef06aa 0x23c225448f8bda) (w 0x7c567444b801e 0x8e611c87ea8927 0x58224bc6851275 0x113c20a41e183c2))) (q (q (w 0x114467e86388933 0x180c30940df81be 0x21445ae8804893f 0x52c1ba814c8943) (w 0x53628681608297 0xa3c2c9437580c2 0x97612e83a2894b 0x252a1d1c17b1619)) (q (w 0x22a253c0e50182 0x9f403a44b1836e 0x5a40f5407585d6 0x7a40b4800c8967) (w 0x101418b8094897b 0x256334866d0826 0xf92202c1e90115 0x11e400a44bf859e)))) (q (q (q (w 0x12b400540158f42 0x7a4515808a88f3 0x117e047845e898f 0x1392265c2cf0bed) (w 0x21446544db83ba 0x11046298428810b 0x1840bd815e89c3 0x65c0bd84e089c7)) (q (w 0x138603088f7081a 0x1382273c40d11ed 0x65c0a644e1986e 0x13ce1a78a46829b) (w 0x2a3227ac1e902b1 0xcd449b44f780aa 0xc161828b20866b 0x11ea0aec0e502b9))) (q (q (w 0x7a40af44f982f6 0x13f661b88d689f7 0x19c42ef864d13a5 0x9fc20244ff8ade) (w 0x22820dbc9c7036e 0x1394633814303d2 0x2a4c31a818f0c7e 0x319a0a1c4fd0256)) (q (w 0x63c0a1812b036e 0x16c27d414389fa 0x6dc4e084e2836f 0x4ac0c781430c7e) (w 0x189c1d7414389fa 0x188c1d643a98752 0x5941b743af8c56 0x13961778c40880b))))) (q (q (q (q (w 0x30dc43144c18982 0x14060b480b089f7 0x44c005833d00e2 0x5ec0db81230102) (w 0xe8406280a6867b 0x13543fb84130c66 0x1dfa053c2830286 0x44c19a8255186e)) (q (w 0x31609181270116 0x23dc20980451141 0xcf4062815f007a 0x104c233873c807b) (w 0x9fc08980c51142 0x28ac045833504aa 0x120a01ec03d03d2 0xdcc3fb404588de))) (q (q (w 0x316007836904f6 0x44e3bf80550079 0x23dc1b481110189 0x1fdc02d803c818b) (w 0x31447b811306d6 0x3160f487f6807b 0x205a01ec03d1061 0x31c07083a301fe)) (q (w 0x13ec44788cb09e6 0x18d41af836708b2 0x99c02a817b010e 0x446003814309aa) (w 0x8ac017c02f02c1 0x5ec08887f703d2 0x50c26a80d904ce 0x20c402a884b11ee)))) (q (q (q (w 0x48c0ae40d9807a 0x16c13d877f010a 0x232c47b8cb10fee 0x44e1758120810b) (w 0x10406384f309f5 0x44c4ca8375010e 0x1a04055877f111e 0xabc154846706f2)) (q (w 0x50c26a88cb010a 0x1fdc02d8c851096 0x2902020c8f71962 0x205c22784910dba) (w 0x31c07180e105fe 0x24cc04688ad09e6 0x1de436b82d70eee 0x2162f1823d1532))) (q (q (w 0x23dc0d18d510445 0x2bf43bf40879962 0x81405583a28243 0x55c10940ab8fee) (w 0x26fc10280af0156 0x160404288630242 0x32c43fb805b0656 0x10425184b511ee)) (q (w 0x138444f8087111e 0x50c26a82671096 0x9ec18282048157 0x23a40438cb111ee) (w 0x13b40db40ab8156 0x19c4326852b0eaa 0x7e447a40af8946 0xf9407080af815e)))))) (q (q (q (q (q (w 0x48c27d81e7102e 0x50c055877f0242 0x23dc65887f700b6 0x227c043888f0082) (w 0x44c3bf404189c2 0x21c020828308ce 0x23dc06c8cb1190a 0xe8a020c03d1062)) (q (w 0x2ae1f2897715f2 0x349c055853d03e1 0x6ec33382c10196 0x50c26a87f70692) (w 0x85427088f704f6 0x60c28d88168157 0x1e540fa89bb018e 0x23d41f386710c9a))) (q (q (w 0xac406580a30156 0x16c110832b0582 0x223c27d834f0fee 0x212c12588e90bc6) (w 0x23dc0dd83ed04f6 0x212055c4e1113e 0x21619589950946 0x214065c1e902c1)) (q (w 0x50c05584f3018e 0x23dc3fb805b111e 0x23a4270889f09f6 0x23da042c84b0496) (w 0x1dfc01683a3018a 0xf4020872d010a 0x156c27a40859062 0x48c003858104d2)))) (q (q (q (w 0x31c0574007801e 0x6dc07281591196 0x23a412d83e503d2 0x48c0f38817000e) (w 0x1fdc02d8085001e 0x223c02088f70286 0xf441884e1113e 0xb40f483a2800f)) (q (w 0x44405340859962 0x23dc0038cb1010a 0x10401e884b1062 0xc413384f8800f) (w 0x21c14182a5054e 0x10400383670446 0x20c447b814309aa 0x18cc12e8cb0800f))) (q (q (w 0x10600988f6807b 0x32c4042c4e70735 0x462043c283164a 0xe841b58441032a) (w 0xcec0438b0f0776 0x10a457140878506 0x11fa053c40b161e 0xdea008c011011e)) (q (w 0x4412488cb09ba 0x7c23087f9047a 0x441ac88e88023 0x43c02c8c17182a) (w 0x218c1a586351962 0x2f41dd83a1013e 0xc8416088d7014e 0x46043884b0506))))) (q (q (q (q (w 0x32c43ce802d0259 0x20c40038010805b 0x44020889e8023 0x1fe2008c0070ff2) (w 0x10644f80070082 0x10419c831511ed 0x2ae2043c0111062 0x23da04fc4ef0bda)) (q (w 0xfaa053c04116d2 0xde4220843b0142 0xb3c32888f7081a 0x133c0ce84408157) (w 0xaa40128027005a 0xe6c31a8cb104aa 0x21c27380ab1096 0x9605388310082))) (q (q (w 0xb2013c1e50881 0xda4658836d0182 0x23d4273839b06d6 0x20c40208087004a) (w 0x954279884a804b 0xf402c88e90552 0x446588367111e 0x1c1248831010e)) (q (w 0x214053802510c6 0x83422040118082 0x9fc47b840d004e 0x20c404380410022) (w 0x9629c8a508023 0x1332013c83b1095 0xf6223802d8372 0x19b2020c2c100e9)))) (q (q (q (w 0x64c5274059822e 0x16a460c82d880eb 0x45c52640859a26 0x29e1b48980810f) (w 0x24e25480930331 0x8d2055c1af0875 0x115c1c240af807e 0x288c1fb80dc818b)) (q (w 0x1c2439583ff18aa 0x37607d84d281b3 0x1332088c3f70721 0x782089c4a90326) (w 0x120208cc0fb00ba 0x64c26d412182f6 0x8f42c5412d8952 0x576008887882b3))) (q (q (w 0x9a07cc0d301f1 0xfc115418387b2 0x11ec056802e832b 0xe6a017c47d135a) (w 0x1ba401340ad8826 0x197a0ccc5d10bc6 0x68e03f819d8996 0x173a0d7c1fd10c5)) (q (w 0x95c01341b78aea 0x786175800a8377 0x2ee20f3c30f004d 0x78457342058bce) (w 0x30ec59141e18efe 0xb3c2fc420d8236 0xb7436981d88427 0x8564f7802683b3))))))) (q (q (q (q (q (q (w 0x2f9a111c261004d 0xf340fc422b8996 0xc5c2584235804e 0x19b433481ef03da) (w 0x1ff4037807f022e 0x7bc0f680948497 0x7b612587f8812b 0x2ffa125c1171835)) (q (w 0xf7c0134255864e 0x9861b18cca84af 0x212134c1ed0ff5 0x2ec0b040858f42) (w 0xb9c01340bb82be 0x3be0d980ee82bf 0x7ba0d9c2c5004d 0x280c013427b831e))) (q (q (w 0xa0e025832484ff 0x2aa152c18705e9 0x10046388a09077a 0xabe1e88026854f) (w 0x9a158c3dd004d 0xf5c01342c58796 0xb9e19f802685bb 0x9a129c253004d)) (q (w 0x97c013426384c6 0x936126802684bf 0x9a17ac3c5004d 0xb3c1f542ff8be6) (w 0xc3e16783e8860b 0xb22176c2ed004d 0xb3c1a342c9859e 0xc861678344862b)))) (q (q (q (w 0x9a03bc2cf00ed 0xb1c01343258676 0xb7e16f8026858f 0x1e2172c2e5004d) (w 0xcdc0134079859e 0xb0e1618026866b 0x9a038c071004d 0x10fc013407380e6)) (q (w 0xce620d8026866f 0x9a19dc9c5004d 0xb3c1a142e385c6 0xcfe51b8026867b) (w 0x9a1a1c9ff004d 0x2634013434592ea 0xd265a68026868f 0x9a1a5cc63004d))) (q (q (w 0x30f40134359940e 0x13e027802686cf 0x24920b8c171004d 0x8b40134369859e) (w 0xdae3c98026845b 0x9a0cdc19b004d 0x2784013436d9536 0x8ee167823a86e7)) (q (w 0x9a002c005004d 0x100c01342cf9a1a 0xde627b802686eb 0x25da013c1e1004d) (w 0xdd417141e184ae 0x97e12f847885c7 0xbb209fc32f027d 0xe12051c27f0146))))) (q (q (q (q (w 0xdfa0b8c17104be 0x233212fc36105ea 0x208213fc7fb0002 0x442137c27704de) (w 0x25c16d4111823e 0x1b6c215827115b2 0x1c1434386ff124e 0x25e49d89090e4e)) (q (w 0x113c2938c470b11 0xb84210411f8bd6 0xb861cc8b6c84ef 0xbb611985ed03f5) (w 0xd0c4c58ae506cd 0xdd62f2841486cf 0x2d3c22480bf08ad 0x161a05fc28f0482))) (q (q (w 0x1eca120c6230932 0x17b432a437b8c9e 0xe663d0877113ce 0x345460c810505b1) (w 0x50419c40d181a2 0x104092800a820b 0x19b40828336824b 0x86c0d9840708c6)) (q (w 0x50610984a4820b 0x4620d9c3631301 0xc7c13c41198106 0xc7e0fe88168437) (w 0xc240ad40a18142 0x10ca090c17b0242 0x1aa0adc38106d6 0x212035c327045e)))) (q (q (q (w 0x3840e040859206 0xb0c59041c18a56 0x1e8406842c3850a 0xd3c326820481a3) (w 0xcde084831e8613 0xc7a1b5c18303f1 0xfdc0a442dd85ba 0x1e945118d1303a6)) (q (w 0x3d418f41498e4e 0xc940c1844281eb 0x16c05d8cb683a7 0xe8607f831e8703) (w 0xe0a1ddc2f70de1 0xa1405643c58846 0x59413b40ad8116 0xeac1d6865b056e))) (q (q (w 0x9de32687190f4a 0x30a080c101063d 0x31bc4164105820a 0x16406142859066) (w 0xf2e08b80c280b3 0x521e6c66d0185 0xadc20240159206 0x16121e8c3ab075a)) (q (w 0x110a1ebc5710bb6 0x44c09b43d9832e 0x87a089c1b50396 0x34c42c413784fa) (w 0x17ac32d41b581aa 0x77413d41cb8a4e 0x6e408b809484f7 0xeac1dd82be812b)))))) (q (q (q (q (q (w 0x3fc0de8366857f 0x22b406c831f058a 0x3fc1b340d98fae 0x242406640ff858a) (w 0x3fc18f81490542 0x3643d5865d0a4a 0x19c41a687d7115a 0x4f4328858119be)) (q (w 0x33644f80c3002e 0x241c0a783ff0f55 0xb5a06cc34d07de 0x122437d836f0122) (w 0xfdc1fa888b0c96 0x2cbc10282590e0a 0x8f455e899b0656 0x4c06c888f019a))) (q (q (w 0x30c3388cdf002e 0x1f5c4568581113e 0x10f2066c34d0ca2 0xa2c14b40d9877a) (w 0x6f60de831e827b 0x6ba102ccb10621 0x2c843bf40f981f2 0x259a12ccba314ae)) (q (w 0x81c1ac42979362 0x81e0038291174a 0xc7a065c05d0195 0x5ec065419f833e) (w 0xd7c06183b10197 0x105c0614207840e 0x10e210bc2170543 0x2d9c206833902a6)))) (q (q (q (w 0x54e157835f08de 0x316c1ae81650935 0x1dcc1d583a901be 0x1e7c3d287150ea2) (w 0xad419786bf1436 0x87c1f6867119be 0x22b417582890666 0x80406380070fae)) (q (w 0x160447a864d0a56 0x87e24284c282cb 0x99c0aa81570946 0xd7c53f8bc511ae) (w 0x55607d88cb018e 0x2bc2ff8267043d 0x554135817b00ba 0x1dec3a8877301be))) (q (q (w 0x31c3eb879f0f4a 0xc7c10080fb1196 0x2b40f4808301e6 0x2764003835f0ab6) (w 0x114056808d02ca 0x232c295889f0186 0x156c126831f01f6 0x85c447820701e6)) (q (w 0xdc41af8cc911ea 0x1c0a980c2800f 0xb7c0f34007840e 0x39c07b828904b2) (w 0x23a4103855b1362 0x11340ca40af800e 0x128c3aa84c309da 0x1d445bc88d704ce))))) (q (q (q (q (w 0x31c33889490f4a 0xc7c07d88cb0a56 0x85c447864d01e6 0x15ec1b88cc911ea) (w 0x30c056824d0586 0x23a419d889f008a 0xd7c103855b000e 0xbd419f4007815e)) (q (w 0x2b61f683ef111e 0x5e42fa80a30115 0xb1c01382870772 0x2400782f50696) (w 0x26126821506c6 0x4da007c0ad17d5 0x3c1d58831056a 0x1e7c3d587150e56))) (q (q (w 0x232c05686711292 0xe0c15780fb113e 0x223c1aa864d06fe 0x23d41a4831f0012) (w 0xd8c10a824d05d6 0x3142004c00710f2 0xb041bc819b02f6 0x1cac5f5883100aa)) (q (w 0x242ad8b910f56 0x1c43c83ef0ce2 0x3c22c88ca801f 0xc7c3bf8635111e) (w 0xd2457e838304be 0x6c2004c0090ab6 0x267c66f832f05ea 0x94c1ac82231062)))) (q (q (q (w 0x194400388790012 0x23da004c89f0ce2 0x24007c2af05c6 0xd1c1b68ba28013) (w 0xd641bf402784ae 0x28e4cf836d1746 0x3e338800f113d 0x59c38a801d0005)) (q (w 0x1afc0fa80210f3e 0x19342ef84ff177a 0x135c5bc88d68007 0x762bd84c50986) (w 0x156c2bd85c30b29 0xc474883104a6 0x21e41f7835508d6 0x227c17a888f000e))) (q (q (w 0x28c158831f055e 0x9c47a8009001e 0x861b888ad0fae 0x165c02a82e50065) (w 0x94c1c186331746 0x11ac00188e91062 0x1c43c83ef06aa 0xabc44f82f5111e)) (q (w 0x3c05182b1063e 0x1f5c01388f50012 0x860108371115a 0xce07d845d15ad) (w 0x23a4319825d1745 0xdc445687d70006 0xc7c004846b1062 0xabc44f83ef0562)))))))) (q (q (q (q (q (q (q (w 0x223c003887906aa 0x23d400780a305ea 0x741cb4055804e 0x1dfc12c80c704d6) (w 0x18ec02a88ef078a 0x232c295844d03fe 0xc47480210066 0x94c1b888ad0fae)) (q (w 0xc7c004846b1062 0x1e943a889270562 0x1e7c38a83ab056a 0x1934157889f07de) (w 0x223c003887906aa 0x23d400780a305ea 0xcc4658b91004e 0x94c00188e90042))) (q (q (w 0xfbc1aa846b1062 0xbd418f889f111e 0x3c05182b1055e 0xdc401388f50012) (w 0x1c43c87d7115a 0x1e4ec88f48007 0xb2004c0ff063d 0x7607d84ab01ca)) (q (w 0x862668bd902e1 0xc8c08187250859 0x227c53b8878804f 0x49414f8c14805b) (w 0x263c1a98c51005e 0xbcc160855b00c2 0x21e2019c8d70082 0x10b2020c1af1226)))) (q (q (q (w 0x19c4391842f02a2 0x35c112837480ab 0x29240648c19120e 0x1c9448187a106ee) (w 0x28e1a7867117d6 0x1c92056c11d06dd 0xf1c18f4085810a 0x326162831e815f)) (q (w 0x1eea06bc3ef071d 0xe601c803b0926 0x1a01dc0870185 0xec44f84bf03f2) (w 0x223c51489090f4a 0x5fc008822f06e2 0x2ac1ce400781c2 0x62a043c35f017a))) (q (q (w 0x23d2048c18d0122 0x1b8c41840ab814a 0x40f640e790f2 0x2dbc23b40f788d2) (w 0x3fe5c18687065e 0x47617f821d11d1 0x58c1f683af0b09 0x12ac08b85230cda)) (q (w 0x1bfc3828715122a 0x14e408e8d45046e 0x17440f680c30026 0x474116888e823b) (w 0xc7a08ecbe70a72 0x4ec08e4125868a 0x11a209bc00108d2 0x11a20a8c0010956))))) (q (q (q (q (w 0x2520a9c0010372 0x25621280c3014a 0x23d40aac00108d2 0x4c042895a82af) (w 0x223a042c6710186 0x1044988d09009e 0x4ec061801306e2 0xb5c24387988083)) (q (w 0x13e2f38231045e 0x13c1a1831b111d 0x1e945f584351832 0x1a1c37d86ad0e4e) (w 0x1d402087051212 0x21418f810901da 0x19c40aa88ad0fae 0x4c0008469065e))) (q (q (w 0x1342020c0c70186 0x21418f810902a2 0x11a404a88ad0fae 0x21e2020c0410002) (w 0x2c05183ef014e 0x148c1258175111e 0x117408484ab022e 0x5c04288e9063e)) (q (w 0x423488ad0fae 0x87402080c30026 0x4e0ab800108d2 0x11a45f384cb026d) (w 0x11a422f80130002 0x240c06840138002 0x1a2c22281488083 0x3843388a4b1212)))) (q (q (q (w 0x29ec033404f8a56 0x17940d4406781ae 0xfbc32689070722 0x249c1a68671003e) (w 0x24243d286ff0e2a 0x2dc5174075957a 0x249c38a80670722 0x19341f7834d003e)) (q (w 0x1c64387839080cf 0x1542178b8f034a 0xfbc32680670e46 0xd343388013003e) (w 0x19e07280dc80ab 0x12f2001c1fd0005 0xd6c0f9408582f6 0x28e338895a812b))) (q (q (w 0x312053c4ad0895 0x111421340b78c6a 0x2fe1ea80be818b 0xa2063c63d0221) (w 0x13bc55c402989c2 0x266000809881a3 0x4fa017c05d005d 0x28440a540d78ce2)) (q (w 0x3b659c84c081bb 0x832084c6710291 0x103406141118c7a 0x4de20380c2822f) (w 0x30a09fc2f10185 0x10740614149883e 0x54620780c28297 0x30a0aac4110185)))))) (q (q (q (q (q (w 0x19bc06141578832 0x59633580c282c7 0xc7a061c6690185 0x5dc18f416782e6) (w 0x3ce079831e82e3 0xc7a0b9c3d3063d 0xf8418f417587b6 0x62e1e0831e82ef)) (q (w 0xc7a0c6c3cf063d 0x1cc18f40f181e2 0x3ae075831e80e7 0xc7a0cac1df063d) (w 0x5fc0be419b8562 0x1e60bf807882fb 0xc12085c17f0215 0x5fc18741a582fe))) (q (q (w 0x30c00c83cc82ff 0xfb42a383cc8033 0x1e6c01a80dc8363 0x4541f840358532) (w 0x24546018585061a 0x7c37f87050eb2 0x58208ac4ef046e 0xed2078c05701e2)) (q (w 0x18dc06481df8a42 0x77e0ef86368193 0x5920f3c5fb02c5 0x113401241e98bf6) (w 0x7ce29282ec804b 0x7d607a833709a5 0x7e62fd82a102c9 0x125a00cc3cb0031)))) (q (q (q (w 0x28e462541ff846e 0x7f444f4201846e 0x8361758218840f 0x22a10ac1170799) (w 0x110a0a8c15502a2 0x54210bc0a102e6 0x8f457a405b80b6 0x87e0ee80c28433)) (q (w 0x88e4848773163d 0x8b6167833f0865 0x11020c6c18d0cc5 0x4fc1904231822e) (w 0x23d2125c1650882 0x4c0d7424d986e 0x198c265825684a7 0x11a42198ccd0cbe))) (q (q (w 0xd8c1b2800b0002 0x2ac234425984a6 0x29469440ab8002 0x11a41b2800b0c6a) (w 0x97e12983630002 0x2ac12f81bf111d 0x2c31a8d2906be 0x4234836306ca)) (q (w 0x2ae12c825306c2 0x10cc3ce8455070d 0xd941b1800108d2 0x64c46b41bf84a6) (w 0x66c0e78879091a 0x18d4694835f037e 0xd8c00084690016 0x94c05581fd06ca))))) (q (q (q (q (w 0x6fe1298361111e 0x278a12bc2570cc5 0x6fc129825703fa 0x8b2055c1530156) (w 0x4e4274415385ea 0xfb40a941bf831e 0x8b6150839c82a7 0x23a212bc1e517f5)) (q (w 0xcd4231425983fa 0x54212fc43b087a 0x21a143c44305ce 0x4e41e64087822e) (w 0x46628681188533 0x7ba090c1970241 0xac60bd829f8796 0x9ea15ac1510799))) (q (q (w 0xaaa13dc07f032e 0x28ac0be42ab99ba 0xa8402c417d83de 0x2fac05987248583) (w 0xb7405082868167 0x6a2143c2dd04be 0x24c465d86ff0e2a 0x53c02a85e501c6)) (q (w 0x19341a780b300ea 0x1561f786710026 0x28409b818b0879 0x110414c842880eb) (w 0xad2071c1170167 0x4e410a414f8416 0x6a60de81ee8317 0xff210ac5fb043d)))) (q (q (q (w 0xa8c30881a70602 0x1b943c384350262 0x19c408180270e4a 0xa6619182330bda) (w 0xaaa161c1bd053d 0x12740ee86130bf6 0x15b40de81eb03de 0xaae11b85851806)) (q (w 0xb0e1d0817b0585 0x5820bbc1770cc5 0x178c15542c5808e 0xb1e00b81ae8557) (w 0xb3e00081fd0ff1 0x23c01042df840e 0x11a419b81010336 0x5c3fd402185be))) (q (q (w 0x96401081af0026 0x5dc1294021840e 0x840bbcd2d03da 0x56a010c2c3040e) (w 0x414c419b8336 0xa6412c42e384b2 0x223c69083b28533 0x1bdc32682110e4a)) (q (w 0xac16b89bb0016 0x67c1c2806306d2 0x9642f683230466 0x1cac07f400b8156) (w 0x8cc48387ab0f4e 0x31241d9402b8bda 0x22c39281570dee 0x7140ca80eb086a))))))) (q (q (q (q (q (q (w 0xac44780af0016 0x9642f683230466 0x19c40558101066e 0x8417184690532) (w 0x9641038017035e 0x9fc10e88f48017 0xb0c10381770016 0x26c24f400b94c6)) (q (w 0x1a4c3c0804d00fa 0x7ba015c30d0043 0x2641e4407d80fe 0x1a2204dc03910f6) (w 0x11b41208091015a 0x664447807b092a 0x15bc601826f04e6 0x130c222809b0682))) (q (q (w 0x1b3407080df18b6 0xe425187071266 0x24542e986ff124e 0x1c14343832f0536) (w 0x137a048c2371a9a 0x25c27284650716 0x2641a680c70e6a 0x7c457887b061a)) (q (w 0x174c19780390946 0x246432f4039846e 0x149429480390682 0x1bfc3ac89270122) (w 0x1a1c197829b122a 0xe611b8d4d0e0a 0x223c65d8c1113bd 0xe447a8879046a)))) (q (q (q (w 0x1c9c1978ad9008e 0x1a1c07084fd1212 0x6bc11b8d4d0e0a 0x4fc0a4808a8123) (w 0xf2c06183cd010a 0x99c12887e8812f 0x2b6402380970ade 0x24540488c37065e)) (q (w 0x8dc6a687050d0e 0x81c00581af04b2 0x24ac30b82d08123 0xd3406382710402) (w 0x401c88790bc6 0xa6c37d86ff124e 0x1a1c1918ad9006e 0xde11b8d4d0e0a))) (q (q (w 0x114437086970099 0x89c62582f904f2 0x2a642f18cf91256 0x2b6414d80370712) (w 0x1bec00080910646 0x1c14343891509fa 0x6bc12c82371a9a 0xde0bd82070016)) (q (w 0xda01cc2371a99 0x81c2348259058e 0xcc432080e6806f 0x3409481bf08e2) (w 0xfb418b84c70116 0x8dc0c7821f079a 0x360ee808504b2 0x11842b782150b3d))))) (q (q (q (q (w 0x7740958b110662 0xcbc006404d831e 0xe437f877b009a 0x2c12c81af003e) (w 0x362348037040e 0x1dcc14d81ad16c9 0x1e9437287870dae 0xe640e881c90f56)) (q (w 0x14ac33880d70036 0xc2f683230466 0x11a4103800b04b2 0x1fc2594037801a) (w 0x5ec09f84c70116 0x23d40d180028073 0xb7c01b800d186e 0x714162400d88d2))) (q (q (w 0x1c9437284350546 0x3ec00182330206 0xcbc00b8671035e 0x34103825901ca) (w 0x960128200802f 0x9201bc50f11e9 0x3941b9888f069e 0x2f9c2658be70ba2)) (q (w 0x3400b81af006e 0x5e006801d04b2 0x76163825304d1 0x961b082f502b5) (w 0x1e1c1f681e904a9 0x223c0128103004e 0x177c197801d14ee 0x7e444740258ce2)))) (q (q (q (w 0x1e8435689070c22 0x21e405187250e52 0x874338832f0ff2 0x96400b80250bbe) (w 0x2e0058207001a 0x960fe81e111e9 0x9410e822b11e9 0x2c0068259003a)) (q (w 0x2e5318207002e 0x361d080f30745 0x5f200bc0fb0079 0x7606080e5094e) (w 0x9e47a80cd10f1 0xc0d780379342 0x13661b8010807b 0x11a201ec03d0522))) (q (q (w 0x2c103803d059e 0x3024271403d84b2 0x30d4048c06102f6 0x122c4de40978272) (w 0x9f4340856f165a 0xc5415482b304d6 0x156c65b84c90112 0x17b41d180bb0122)) (q (w 0x30dc46b88790c7a 0x3a2044c06102f6 0x123c3d386ad03ce 0x10c41f6867104b2) (w 0x1dcc04b8089038a 0x1eac3d2877b0e56 0x34295848f0f3e 0xcac3388037035e)))))) (q (q (q (q (q (w 0x81c12c85ed0016 0x2c148804d049a 0xca40e48b64806f 0x11841f685a30862) (w 0x113c2fd848b02c6 0x1dcc356858301d2 0x1e943d3877b0e56 0x6c4de879f0f56)) (q (w 0x15bc2f6832b0ce2 0x18ec006852b04b2 0x9c0d7803300c2 0x81c12c887911ea) (w 0x2c26a8143186e 0xf401b818f03ba 0x28c43fc400d88d2 0x11a4005800d0002))) (q (q (w 0x28ac03e400d840e 0x5ec1e580c30072 0x40f680190067 0x36006820708d2) (w 0x440138017035d 0xa4412c80e50a1e 0x9a00bc00d0016 0x34005825913a2)) (q (w 0x54c44740378712 0x177c338848d0086 0x2ac0cd81cf0236 0x7f401287f911ae) (w 0x2c12c8037035e 0xde00b800d040e 0x13544bf81ab0ff1 0x81c0058291006e)))) (q (q (q (w 0x57201bc017001a 0x2c148803703fa 0x33c4052832c806f 0x9e1c4834d004e) (w 0x4041c280a70991 0xb5201cc0af066e 0x194378839303aa 0x195c1b782f70c4e)) (q (w 0x1c9437b87a118ba 0x10d41fa83f70a5a 0x73c3878043177e 0xcac44780390212) (w 0x1f5c456867114f6 0x18f412c85ed0156 0x1fe447a88d70236 0x5c01381af043a))) (q (q (w 0x81c006803704b2 0x13540d540278016 0xa4410e87f9004e 0x5c00682070016) (w 0x5c10e815c802f 0x2e006800b0522 0x4741e5801d1599 0x4940128373035e)) (q (w 0x2c103822b0ca2 0xc3fc400b801a 0x61c0a7400383fa 0x2840c381a8801b) (w 0x62c19c401783ba 0x96143800a803b 0x324c32d84b7104d 0x1e4438487a51276))))) (q (q (q (q (w 0x19343b787790ee6 0x1d42b7888f0b0a 0x8f400f800b07c6 0x9642f681af069a) (w 0xc345ca8020804f 0x308c2288789122a 0x2f0c10082230e0a 0x1fb43f78af1064e)) (q (w 0x8f42f680270fc6 0x860d7834d04b2 0x20cc1348bc307c5 0x8601282590042) (w 0xa0c13884b90069 0x8a410c8159044e 0x249c2f6823d0262 0x1a1c3838a870dfe))) (q (q (w 0xd3449f8705122a 0x3bc076402781b6 0x6c4557403587ae 0xa1417e882905c2) (w 0x249c0058425004e 0x1c1448a88ab0dfe 0x17b411e834d127e 0x25e2013c259004a)) (q (w 0x564141830302d6 0x33d419382290572 0x24543568027104e 0x17b449f87050d0e) (w 0xd3412c8025047a 0xaaa013c1af0042 0x1c1413589150d5a 0xc9c4e68b0500de)))) (q (q (q (w 0x9c41988cd01b6 0x8f400580a10042 0x6bc1a68259004a 0xf5c0158c228043) (w 0x33d411e8327072a 0x1ab448a834d0bda 0x9e4568af10e0a 0x13bc17080db0069)) (q (w 0x5c46b84a3004e 0x1c144938933122a 0x232c57886ff0e0e 0x8f4010883111ea) (w 0x940058259035e 0x5cc07981208043 0xae09b8058804f 0x24cc08880ed0f19))) (q (q (w 0x1ddc3ac809506f6 0x13bc251863d0ede 0x7ec3ad403586aa 0xde27784bb0222) (w 0x1aec1b786870505 0x89c227803701ba 0xfec01a83d70b16 0xac44781a107f2)) (q (w 0x1f5c45684251786 0x46c47a85ed0466 0x5c23488d709de 0x7f441880270ff2) (w 0x9400582590042 0x223c07e82b88043 0x96403780750c8e 0x9e0d780250016))))))))) (q (q (q (q (q (q (q (w 0x22c1288267005d 0x49c091830706ae 0x3c4658839d0736 0x284118801702f6) (w 0x452015c00b022e 0x235c08f89ab08a2 0x5c49989150f4a 0x29a438387051212)) (q (w 0x17b401587f90492 0x1f5c47a88cb10f2 0x8f40138831115a 0x940058259035e) (w 0x21c25040278042 0x84013837102e6 0x29414f40218016 0x2c01080a1066e))) (q (q (w 0x7ac239814c804f 0x28407280f503ea 0x114c100402b866e 0x1b434e873106a2) (w 0x12c02482d70922 0x8641118c230df2 0x1fe42f6823d064e 0x22b43eb88f50056)) (q (w 0x9640d780271062 0x8425a80250016 0xe140188076804f 0x7ac5ec84d302d2) (w 0x5cc080819f011e 0x940108337004e 0x8c2010c00b0142 0x177c0e0401d803a)))) (q (q (q (w 0x20c412c81af046e 0x9e09b80d8804b 0x76433d80cf049d 0x2541fd839f07f2) (w 0xa242ad80ca8057 0x21e41af80bd0622 0x113c1e883ed0056 0x24ac06f83d70b16)) (q (w 0x1b3c36b87510ee6 0x1e7c3d587a50e2a 0x223c326865b03ae 0x17b40cb8ac9004e) (w 0x96400187f90466 0x1f5c456800b084a 0xabc08240278a56 0x235c0ee800c8057))) (q (q (w 0x3632688cb01a2 0x2c015888f19be 0x23d44658025004e 0xbe01081fd1062) (w 0x7ec46b875b0f19 0x4dc1e6854703ba 0x232c295800d111e 0x1022006c5ed0466)) (q (w 0xa2c0ee81870416 0x193404f81d711ae 0xd7c15380bd111e 0xbc0068879022e) (w 0x232c2958025004e 0x9640fe883111ea 0x7ba006c0210016 0x960ee812d0226))))) (q (q (q (q (w 0x1362013c21d0019 0x1d8446b846509e2 0xbbc2a381dd0e6a 0x18a4292852d03de) (w 0x22b42c285d303fe 0x7c00587f9032e 0x245460186ff0eb2 0x20c412c893b0e0a)) (q (w 0xc0d789d5005f 0x39425a8cdf1062 0x9c47a800d0ff2 0x7443c40318042) (w 0x2c3fc81970062 0x2dac447401d804e 0x2dbc18c816d000a 0x174c0ff852d018a))) (q (q (w 0x22b425a800b1856 0x249c11b801f0fae 0x1c1448a86870dfe 0x337c4188259021a) (w 0x7447a800d0042 0xfec1b74005804e 0x92018c355057e 0x241a012c1930372)) (q (w 0x4e40e1400f801e 0xfb4157825e806b 0xd543cf8927155e 0x9446b802b111e) (w 0x223c007813b0712 0x235a007c00b0056 0xae087811b025a 0x140d78cdf001d)))) (q (q (q (w 0x7401388f5001a 0x8e410d8b6e800b 0x174c17786df018a 0x1a1c48a8c4b044e) (w 0x2bd41be852d0e0a 0x22b40d789d501a6 0x21a007c83104b2 0x300c0074037855e)) (q (w 0x1c1448a8259001f 0x27540d780d306fa 0x20c40058879006e 0x8400e800519be) (w 0x9c47a800d096a 0x20c4119802e800b 0x19a00ec2590bda 0x1dc40f9858b089a))) (q (q (w 0x92a017c5ed0466 0xa7408c827502a2 0x11c01786e5064e 0x740d780fb02c2) (w 0x9644188233096a 0x1fe4072800b032e 0x7401d8878803b 0x23d400680210016)) (q (w 0x2aba00ec005004e 0xbe1f68137195e 0x5a438681f303d5 0x23c0a8802f03ca) (w 0xe2401288d700b2 0x20c400582590276 0x1c1448a800e806f 0x20c425a81af01f2)))))) (q (q (q (q (q (w 0x7401b82590bda 0x8400688f5000a 0x64c049400f804e 0xe411d81348073) (w 0x118c5d2844106d2 0x2f4144828b1a72 0xd7c0058117073a 0x187c1d28b708073)) (q (w 0x1bf433d835d0172 0xb640348189030a 0x1b5c19381b705ae 0x1dcc296877b025e) (w 0x265c0eb876f0ef2 0x43c32680390ade 0x2f41ce888f04d6 0x45c007835f054e))) (q (q (w 0x7409d803710f2 0x23d400282330bda 0x9c41888ad0fae 0x2c12c8021001a) (w 0x360cb82b0800b 0x1ac007c2bd07a1 0x27ac38c86f90756 0x762f182330446)) (q (w 0xf2c51880850ff1 0x860058151000a 0x82417c85d9057d 0xe3c1d589a50396) (w 0x232c49387150f4a 0x43401586ff1212 0x6bc0d2801f1a7e 0x223c1aa864d115a)))) (q (q (q (w 0x8fc0a38022804f 0x6042278677098a 0xadc12783d105b6 0xeb40e382bb057a) (w 0x1c540e686cf0756 0x1d443cf87ab0f52 0x35429582770cb6 0x8e2f683550c9a)) (q (w 0xabc01180251195 0x22b412b8017004e 0x28c4008815d0fae 0x4ec046888f0522) (w 0x335c3e38144802f 0x8e16e8217035e 0x9dc1d5852d001d 0x1934386870f0d62))) (q (q (w 0x29c26482a8801f 0x9ac0dc81f10152 0x27c465800f072e 0x95c0118027055e) (w 0x5c46b811b0c7a 0x79432683550042 0x5444478429011a 0x22b41f6813702aa)) (q (w 0xf2c518815d0fae 0x1414882590016 0x78c185400f80b2 0x23d200bc43d0876) (w 0xa403c40219462 0x3c01040238322 0x1c4654005800a 0x90c4654007835e))))) (q (q (q (q (w 0x3e46b81af10f2 0x72010c3f30009 0x22b43eb81af00f6 0x7612c888f1062) (w 0x794221802105cd 0x592010c00b02a2 0x2c0108017802e 0xf540fe801c8043)) (q (w 0x841e181750306 0x23408b83ed000a 0x7602c800b02a2 0x5e12b8151002d) (w 0x65c1c0816f0045 0x65c0e9819d09c2 0x5440aa81ed02ea 0x2c002801d002e))) (q (q (w 0x1400581ed04f6 0x140f681970166 0x7ba010c00b003a 0x3c0ee807f030e) (w 0x60c0d784f30626 0x5d40da83c3111e 0x2cc00b83ed07aa 0x74071802104b2)) (q (w 0x34fa007c00b000a 0xfb40d788790056 0x5c1ea821d02ea 0x3c010801d01c6) (w 0x2c059800b000a 0x10dc02c4005803a 0x2c00e8017000a 0x22c01f80b0800b)))) (q (q (q (w 0x3e25782a48017 0x81200bc02f11ad 0x761f1805700ba 0x12010c5810009) (w 0x504002402388be 0xacc02d8440804b 0x1416581bb064a 0xa612d8004804f)) (q (w 0x12015c45b0009 0x295c002402f8b2a 0xe61568004806f 0x1201ec28f0009) (w 0xe34002404383b6 0x1261328004808f 0x12025c25d0009 0xbfc002404d816e))) (q (q (w 0x16e131800480af 0x1202ec1b30009 0x9840024061817e 0x1614b800480cb) (w 0x227a010c02100a9 0xec009c7f90026 0x19e01e828c80ab 0x19a023c281008d)) (q (w 0x19e01e8295041a 0x11a014c0290085 0x55c1644043827e 0x1340b381df0772) (w 0x18dc07980af00ca 0x12bc0334047807a 0xa6a026c03905e6 0x32032c26d044a))))))) (q (q (q (q (q (q (w 0xd84023400d837a 0x34b40ba8662808f 0x1e402f850080cf 0x5540a884290096) (w 0xf4021846300b2 0x632021c06706d6 0x15c23a404b9a5a 0x235c087800e80b3)) (q (w 0x4dc44781a1074e 0x232c1e583cd07da 0x6bc3fc88790046 0xad2006c00d001f) (w 0xf6202fc3cb010a 0x65c0138429034a 0xc2013c155026e 0x1c543438a8900ca))) (q (q (w 0x179c2ea85e5124e 0x41c37f87050c1e 0x9c4188913077e 0x544447808d0c9a) (w 0x1f5c1e583cd026e 0x3c00f8879115a 0x8c46580e10a56 0x3647a81af001a)) (q (w 0x1c4157833902bd 0xba41668721004a 0x235c25784eb00ba 0x54444781330342) (w 0x4fc1f6813702aa 0x2e7406183cd006e 0x8c465803d0796 0x3443c87f911ea)))) (q (q (q (w 0x31c04e400d80be 0x1c343c380b5086a 0x179c19580150e4a 0x148c25788d70012) (w 0xd34010888f02e2 0x21e445687d7035e 0x43fc88f50ce2 0x8c465800d113e)) (q (w 0x223a004c1bd0796 0x179c1958047005a 0x23d433880090006 0x3444f80010ff2) (w 0x6ba004c0231196 0x79a007c7d7009e 0x20c45a3861107da 0x1e9c014872b0d5a))) (q (q (w 0xcac00d82130f56 0x14ac00780030bce 0x443c83cb0012 0x227c33880231196) (w 0x3da004c8f5001a 0x8c033889f0066 0x5c1e6400d8012 0x1bfc49383cb009a)) (q (w 0x1fe400980431496 0x2443c80231196 0x22007c1af001a 0x14c4a340178066) (w 0x4dc418888f064e 0x17441e681af0086 0x12742fd865f00ae 0x30c09f84c703e2))))) (q (q (q (q (w 0x2403f83cb001e 0xcac0298a4a8037 0x7c424e801b113e 0x15c2fd813f098e) (w 0xf2c32f80c30ba2 0x2401188cb00fe 0x3c43c81af001a 0x400b87f8801b)) (q (w 0x2400681f7113e 0xec004c0231196 0xf409f813c801b 0x267c116817e801f) (w 0xba00bc35f0246 0x2200dc02b00b6 0x2a00fc1af00aa 0xb9c0b4810b00e6))) (q (q (w 0x58405d80830102 0x8c00e8311032e 0x760048cb102f6 0xd2010c03d0191) (w 0xc744474025824e 0x443eb8021076e 0x1e9451a40218012 0x1a2c26183770ea2)) (q (w 0x113401080e10a56 0x22c046816908fe 0xfb40d38025007e 0x1043928beb086a) (w 0x3c33884c7065e 0x18dc290801d113e 0x1f5c01e801b1962 0x23d40d78011115a)))) (q (q (q (w 0x128c0bd813b0072 0x2400f805111ae 0x9200dc0231196 0x24244a0401d82f2) (w 0xb4c4dd86f90c4e 0xa4c00582fb00c6 0x8bc045808d02d2 0x69c00e84c70646)) (q (w 0x223c216861d0542 0x5418485e70e4a 0xc8c19e8671098e 0x8bc006889f001e) (w 0xe2401c801f0036 0xa4446588ad0fae 0x8c0d780090022 0x5602c800f91ea))) (q (q (w 0x30c0f886ad13e5 0x17444a383cb0e0a 0xe84025865f111e 0x6bc0338d2d0026) (w 0xb040034013864e 0x8c00780150026 0x32a2003c0090022 0x80c10787ab04d6)) (q (w 0x223c1108037048a 0x3cc1d080af174a 0xc19388f50ce2 0x1fe41af80050022) (w 0x232c006889f0002 0x3e00480070046 0x5c0bf82a106ad 0xc0248005001e)))))) (q (q (w 0x3444f80010ff2 0x1c1af80231196 0x91c1ce40058012 0x43fc804906be) (w 0x232c0028061113e 0x3600480070046 0x131c04581690015 0x340a5833d00f2)) (q (w 0xc0248b93008a 0x18444f80010ff2 0xa440038371000a 0x8c00488cb0022) (w 0x190682 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h52 h56 h58 h60 h63 h92 h100 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3961,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1580,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z320 71),Z4051,(R u71 Z320 71),(R u71 Z320 71)⟩,Z950,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3327⟩,⟨Z485,(R u7 Z1148 7),(R u100 Z2258 100),Z3564⟩,⟨Z654,(R (R Z1337 u92 92) u122 122),Z2541,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3982,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,Z1600,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z362 71),(R Z4078 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z995 u28 28) u52 52),(R u100 Z2055 100),Z3382⟩,⟨Z519,(R u56 Z1191 56),(R u109 (R u101 Z2320 101) 109),Z3613⟩,⟨Z705,(R (R Z1392 u92 92) u123 123),(R Z2616 u52 52),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z884,(R (R Z1657 u92 92) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4130 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),(R Z2141 u58 58),Z3443⟩,⟨Z555,Z1225,Z2368,Z3666⟩,⟨(R u71 Z749 71),Z1529,Z2688,Z3908⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4029,(R u100 Z187 100),(R u100 Z187 100)⟩,Z908,Z1765,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z459,(R (R Z4150 u48 48) u60 60),Z459,Z459⟩,Z1120,Z2203,Z3505⟩,⟨(R Z598 u92 92),(R u121 Z1268 121),(R Z2482 u128 128),Z3726⟩,⟨Z790,Z1545,(R u56 Z2765 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),Z1584,(R u56 Z2861 56)⟩,⟨⟨(R u71 Z330 71),(R Z4058 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,Z958,(R u37 Z1910 37),Z3336⟩,⟨Z489,(R u71 Z1163 71),Z2262,Z3570⟩,⟨Z670,Z1341,(R Z2566 u58 58),Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,Z869,Z1616,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),Z4091,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1017 u92 92),(R u121 Z2093 121),Z3390⟩,⟨Z526,Z1196,Z2347,Z3617⟩,⟨(R u7 Z716 7),(R Z1468 u30 30),Z2639,Z3878⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,Z892,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z443,Z4135,Z443,Z443⟩,(R (R Z1072 u69 69) u117 117),Z2161,Z3452⟩,⟨(R Z567 u28 28),(R Z1234 u120 120),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3690⟩,⟨Z761,Z1533,(R u37 Z2710 37),Z3923⟩⟩,⟨⟨⟨Z264,Z4034,Z264,Z264⟩,Z915,(R (R Z1817 u97 97) u103 103),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z470,(R Z4155 u60 60),Z470,Z470⟩,Z1124,(R Z2221 u123 123),Z3512⟩,⟨(R (R Z621 u5 5) u45 45),(R u121 Z1276 121),(R Z2486 u128 128),Z3756⟩,⟨Z796,Z1550,(R u56 Z2769 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z3973 u48 48),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u65 Z843 65),Z1589,(R u56 (R Z2881 u52 52) 56)⟩,⟨⟨(R u7 Z336 7),Z4063,(R u7 Z336 7),(R u7 Z336 7)⟩,Z970,(R u37 Z1914 37),Z3351⟩,⟨Z494,(R u71 Z1171 71),(R u100 Z2266 100),Z3578⟩,⟨Z680,(R Z1364 u28 28),(R Z2588 u122 122),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,(R Z1630 u30 30),(R u121 Z2942 121)⟩,⟨⟨Z386,(R Z4101 u63 63),Z386,Z386⟩,(R Z1021 u92 92),(R u121 Z2106 121),Z3410⟩,⟨Z538,(R u56 Z1201 56),(R (R Z2353 u45 45) u48 48),Z3635⟩,⟨(R u7 Z723 7),Z1476,(R Z2646 u123 123),Z3899⟩⟩,⟨⟨⟨Z178,Z4017,Z178,Z178⟩,Z899,Z1732,Z3158⟩,⟨⟨Z450,(R Z4140 u48 48),Z450,Z450⟩,(R Z1097 u30 30),(R Z2168 u122 122),Z3469⟩,⟨(R Z572 u28 28),(R u57 Z1244 57),Z2414,Z3710⟩,⟨Z772,Z1537,Z2753,Z3927⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,Z922,(R u100 Z1850 100),(R u56 Z3279 56)⟩,⟨⟨Z477,Z4160,Z477,Z477⟩,Z1129,(R (R (R Z2249 u36 36) u48 48) u60 60),Z3524⟩,⟨(R u109 Z629 109),Z1288,(R u57 Z2493 57),Z3776⟩,⟨Z800,Z1555,Z2773,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z851 65),Z1594,(R u56 (R Z2885 u52 52) 56)⟩,⟨⟨(R u7 Z340 7),(R Z4072 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z991 u28 28),(R u37 (R u7 Z1973 7) 37),Z3372⟩,⟨Z500,Z1182,(R u109 (R u101 Z2304 101) 109),Z3593⟩,⟨Z700,(R Z1388 u92 92),(R Z2593 u122 122),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z880,(R Z1653 u92 92),(R u57 Z3013 57)⟩,⟨⟨Z410,Z4120,Z410,Z410⟩,Z1027,Z2128,Z3434⟩,⟨Z545,Z1213,(R u109 Z2361 109),Z3651⟩,⟨(R u71 Z740 71),(R Z1498 u125 125),(R u100 Z2681 100),Z3903⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4025,(R u100 Z183 100),(R u100 Z183 100)⟩,Z904,(R u100 Z1753 100),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1103,Z2191,Z3481⟩,⟨(R Z593 u92 92),(R u57 Z1251 57),(R u109 Z2424 109),Z3716⟩,⟨(R Z783 u48 48),Z1541,Z2758,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4047 u60 60),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z943,(R u100 Z1866 100),Z3321⟩,⟨⟨Z481,(R Z4167 u63 63),Z481,Z481⟩,(R u7 Z1141 7),(R u100 Z2254 100),Z3530⟩,⟨(R u109 Z641 109),(R (R Z1312 u28 28) u58 58),(R u121 Z2516 121),Z3783⟩,⟨Z804,Z1564,(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z3957 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3962,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),Z1581,(R Z2832 u63 63)⟩,⟨⟨(R u71 Z321 71),Z4054,(R u71 Z321 71),(R u71 Z321 71)⟩,Z952,(R u37 Z1906 37),Z3328⟩,⟨Z486,(R u7 Z1149 7),Z2259,Z3566⟩,⟨Z657,(R (R Z1338 u92 92) u122 122),(R (R Z2562 u52 52) u58 58),Z3823⟩⟩,⟨⟨⟨Z61,Z3985,Z61,Z61⟩,Z865,Z1603,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z363 71),Z4085,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z996 u28 28) u52 52),(R u57 Z2067 57),Z3384⟩,⟨Z522,Z1193,(R (R u109 Z2325 109) u125 125),Z3614⟩,⟨(R u7 Z707 7),(R Z1393 u123 123),(R Z2618 u52 52),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z885,(R (R Z1658 u92 92) u128 128),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4132,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1050,(R Z2142 u58 58),Z3445⟩,⟨Z557,(R Z1230 u120 120),Z2371,Z3668⟩,⟨Z754,Z1530,(R u100 Z2689 100),Z3913⟩⟩,⟨⟨⟨Z247,(R Z4031 u60 60),Z247,Z247⟩,Z909,(R Z1787 u36 36),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z460,(R Z4151 u48 48),Z460,Z460⟩,Z1121,(R Z2217 u123 123),Z3508⟩,⟨Z599,(R u121 Z1270 121),Z2483,Z3746⟩,⟨Z791,Z1546,(R u56 Z2766 56),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z830 1),Z1585,(R u56 Z2862 56)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4059,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z961,(R u37 Z1911 37),Z3337⟩,⟨Z491,(R u71 Z1165 71),(R u100 Z2263 100),Z3572⟩,⟨(R Z675 u30 30),Z1358,(R (R Z2567 u52 52) u58 58),Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,Z871,(R (R Z1627 u28 28) u30 30),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),Z4093,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1018 u92 92),(R u121 (R u109 Z2096 109) 121),Z3395⟩,⟨Z529,(R u56 Z1197 56),Z2348,Z3619⟩,⟨(R u7 Z719 7),(R Z1469 u30 30),(R Z2641 u123 123),Z3879⟩⟩,⟨⟨⟨Z158,(R Z4014 u60 60),Z158,Z158⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R u57 Z3110 57)⟩,⟨⟨Z444,(R Z4137 u60 60),Z444,Z444⟩,(R (R Z1073 u69 69) u117 117),(R Z2164 u122 122),Z3454⟩,⟨(R Z569 u28 28),Z1235,(R u109 Z2409 109),Z3691⟩,⟨Z764,Z1534,(R u37 Z2716 37),Z3924⟩⟩,⟨⟨⟨Z267,Z4036,Z267,Z267⟩,Z917,(R u100 Z1845 100),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,Z1126,(R Z2222 u123 123),Z3515⟩,⟨(R (R Z625 u5 5) u45 45),(R u121 Z1277 121),(R Z2487 u128 128),Z3757⟩,⟨Z797,Z1551,Z2770,Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,(R u65 Z845 65),Z1590,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z337 7),(R Z4064 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,Z971,(R u37 Z1915 37),Z3352⟩,⟨Z496,(R u71 Z1172 71),(R u100 Z2267 100),Z3579⟩,⟨Z690,(R Z1365 u28 28),(R Z2589 u122 122),Z3841⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,Z877,(R Z1631 u28 28),(R u121 Z2943 121)⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,(R Z1022 u92 92),(R u121 (R u109 Z2109 109) 121),Z3425⟩,⟨Z540,(R u56 Z1202 56),(R u109 Z2356 109),Z3641⟩,⟨(R u7 Z725 7),(R Z1495 u125 125),Z2675,Z3900⟩⟩,⟨⟨⟨Z179,Z4018,Z179,Z179⟩,Z901,(R Z1734 u36 36),Z3166⟩,⟨⟨Z452,Z4141,Z452,Z452⟩,(R Z1098 u30 30),(R Z2169 u122 122),Z3472⟩,⟨Z573,(R u57 Z1245 57),Z2415,Z3712⟩,⟨Z775,Z1538,(R u56 Z2754 56),Z3928⟩⟩,⟨⟨⟨Z287,(R Z4043 u48 48),Z287,Z287⟩,Z924,(R u100 Z1857 100),Z3317⟩,⟨⟨Z478,(R Z4161 u63 63),Z478,Z478⟩,(R u7 Z1132 7),Z2250,Z3525⟩,⟨Z631,(R (R Z1309 u28 28) u30 30),(R u57 Z2497 57),Z3778⟩,⟨Z801,Z1556,Z2797,(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3979 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z853 65),Z1595,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z341 7),Z4073,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z992 u28 28) u52 52),(R u37 (R u7 Z1974 7) 37),Z3373⟩,⟨Z503,Z1184,(R u109 (R u101 Z2311 101) 109),Z3609⟩,⟨Z701,(R (R Z1389 u92 92) u123 123),Z2594,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z881,(R (R Z1654 u92 92) u128 128),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z415 65),Z4122,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1028,Z2135,Z3436⟩,⟨Z546,Z1219,(R u109 Z2362 109),Z3661⟩,⟨(R u71 Z742 71),(R Z1499 u125 125),Z2682,Z3905⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,Z905,(R u100 Z1754 100),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z456,(R Z4146 u63 63),Z456,Z456⟩,Z1106,Z2193,Z3488⟩,⟨(R Z595 u92 92),(R u57 Z1253 57),Z2427,Z3718⟩,⟨Z785,Z1542,Z2760,Z3935⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4048,(R u7 Z304 7),(R u7 Z304 7)⟩,Z945,(R u100 Z1868 100),Z3322⟩,⟨Z482,(R u7 Z1143 7),Z2255,Z3531⟩,⟨(R u109 Z644 109),(R (R Z1313 u30 30) u58 58),(R u121 Z2523 121),Z3784⟩,⟨Z805,Z1565,Z2806,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z817 1),Z1582,Z2850⟩,⟨⟨(R u71 Z327 71),Z4056,(R u71 Z327 71),(R u71 Z327 71)⟩,Z954,(R u37 Z1907 37),Z3333⟩,⟨Z487,(R u71 Z1158 71),(R u100 Z2260 100),Z3568⟩,⟨Z661,(R Z1339 u122 122),(R (R Z2563 u52 52) u58 58),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,Z866,Z1606,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4087,(R u71 Z365 71),(R u71 Z365 71)⟩,Z999,(R u57 Z2074 57),Z3385⟩,⟨Z523,Z1194,Z2329,Z3615⟩,⟨(R u7 Z710 7),Z1447,Z2626,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z887,(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z436,(R Z4133 u48 48),Z436,Z436⟩,Z1051,(R Z2143 u58 58),Z3446⟩,⟨Z561,(R Z1231 u120 120),Z2374,Z3670⟩,⟨Z758,Z1531,(R u100 Z2693 100),Z3921⟩⟩,⟨⟨⟨Z261,Z4032,Z261,Z261⟩,Z910,(R Z1788 u36 36),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z467,(R (R Z4152 u48 48) u63 63),Z467,Z467⟩,Z1122,(R Z2219 u123 123),Z3509⟩,⟨Z602,(R u121 Z1271 121),(R Z2484 u128 128),Z3752⟩,⟨Z794,Z1547,(R u56 Z2767 56),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,Z833,Z1586,(R u56 Z2868 56)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,Z964,(R u37 Z1912 37),Z3339⟩,⟨Z492,(R u71 Z1167 71),(R u100 Z2264 100),Z3574⟩,⟨(R Z677 u30 30),(R Z1362 u28 28),Z2577,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,Z873,(R (R Z1628 u28 28) u30 30),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),(R Z4097 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1019,(R u121 Z2100 121),Z3401⟩,⟨Z531,Z1199,Z2349,Z3620⟩,⟨(R u7 Z720 7),(R Z1470 u30 30),(R Z2642 u123 123),Z3881⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4015,(R Z163 u36 36),(R Z163 u36 36)⟩,Z895,Z1712,(R u57 Z3112 57)⟩,⟨⟨Z446,Z4138,Z446,Z446⟩,(R (R Z1075 u69 69) u117 117),(R Z2166 u122 122),Z3456⟩,⟨(R Z570 u28 28),(R u57 Z1239 57),(R u109 Z2411 109),Z3707⟩,⟨Z769,Z1535,(R u37 Z2719 37),(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4039,(R Z269 u5 5),(R Z269 u5 5)⟩,Z919,(R u100 Z1846 100),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z473,(R Z4157 u63 63),Z473,Z473⟩,Z1127,Z2223,Z3519⟩,⟨Z626,(R u121 Z1279 121),Z2488,Z3763⟩,⟨Z798,Z1553,Z2771,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3975,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z847 65),Z1591,(R u56 Z2883 56)⟩,⟨⟨(R u7 Z338 7),Z4070,(R u7 Z338 7),(R u7 Z338 7)⟩,Z973,(R u37 (R u7 Z1962 7) 37),Z3353⟩,⟨Z497,(R u71 Z1174 71),Z2268,Z3589⟩,⟨Z697,(R Z1366 u28 28),(R Z2591 u122 122),Z3853⟩⟩,⟨⟨⟨Z88,(R Z3998 u63 63),Z88,Z88⟩,Z878,(R (R Z1632 u28 28) u30 30),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z392 1),Z4116,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1023,Z2117,Z3432⟩,⟨Z541,Z1209,(R u109 Z2358 109),Z3644⟩,⟨(R u71 Z736 71),(R Z1496 u125 125),(R u100 Z2676 100),Z3901⟩⟩,⟨⟨⟨Z181,Z4020,Z181,Z181⟩,Z902,(R Z1735 u36 36),(R Z3179 u58 58)⟩,⟨⟨Z453,Z4142,Z453,Z453⟩,(R Z1100 u30 30),Z2170,Z3475⟩,⟨Z574,(R u57 Z1248 57),Z2418,Z3713⟩,⟨(R Z780 u48 48),Z1539,(R u56 Z2755 56),Z3930⟩⟩,⟨⟨⟨Z290,Z4044,Z290,Z290⟩,Z926,(R u100 Z1858 100),Z3318⟩,⟨⟨Z479,(R Z4165 u60 60),Z479,Z479⟩,(R u7 Z1135 7),(R u100 Z2251 100),Z3527⟩,⟨(R u109 Z632 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2499 57),Z3780⟩,⟨Z802,Z1558,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3980,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z854 65),Z1597,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z343 7),Z4074,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z993 u52 52),Z2011,Z3375⟩,⟨Z506,Z1187,(R u109 (R u101 Z2313 101) 109),Z3610⟩,⟨Z703,(R (R Z1390 u92 92) u123 123),Z2607,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4003,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z882,(R (R Z1655 u92 92) u128 128),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z418 65),(R Z4126 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1032,(R Z2138 u58 58),Z3437⟩,⟨Z547,Z1220,(R u109 Z2365 109),Z3663⟩,⟨(R u71 Z745 71),Z1527,(R u100 Z2683 100),Z3906⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4027 u48 48),(R u100 Z185 100),(R u100 Z185 100)⟩,Z906,Z1758,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z457,(R Z4147 u48 48),Z457,Z457⟩,Z1109,Z2194,Z3495⟩,⟨(R Z596 u92 92),(R u57 Z1254 57),Z2472,Z3722⟩,⟨Z787,Z1543,Z2762,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4049 u63 63),(R u7 Z305 7),(R u7 Z305 7)⟩,Z947,(R u100 Z1869 100),Z3324⟩,⟨Z483,(R u7 Z1145 7),Z2256,Z3534⟩,⟨(R Z646 u69 69),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3801⟩,⟨Z806,(R Z1577 u63 63),(R u56 Z2807 56),(R Z3959 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z819 1),Z1583,(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨⟨(R u71 Z328 71),Z4057,(R u71 Z328 71),(R u71 Z328 71)⟩,Z956,(R u37 Z1909 37),Z3335⟩,⟨Z488,(R u71 Z1161 71),Z2261,Z3569⟩,⟨Z667,(R (R Z1340 u92 92) u122 122),(R (R Z2565 u52 52) u58 58),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,Z868,Z1614,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),(R Z4089 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1000,(R u57 Z2080 57),Z3386⟩,⟨Z525,(R u56 Z1195 56),Z2346,Z3616⟩,⟨(R u7 Z713 7),Z1461,Z2627,Z3877⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,Z891,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z440,Z4134,Z440,Z440⟩,Z1054,Z2145,Z3449⟩,⟨Z564,(R Z1232 u120 120),Z2382,Z3689⟩,⟨Z759,Z1532,(R Z2695 u120 120),Z3922⟩⟩,⟨⟨⟨Z263,(R Z4033 u63 63),Z263,Z263⟩,Z913,(R u100 Z1799 100),Z3257⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,Z1123,(R Z2220 u123 123),Z3510⟩,⟨Z605,(R u121 Z1274 121),(R Z2485 u128 128),Z3754⟩,⟨Z795,Z1548,(R u56 Z2768 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z840 65),Z1588,(R u56 Z2874 56)⟩,⟨⟨(R u7 Z335 7),(R Z4062 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z966,(R u37 Z1913 37),Z3341⟩,⟨Z493,(R u71 Z1169 71),Z2265,Z3575⟩,⟨(R Z678 u30 30),(R Z1363 u28 28),Z2579,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,Z875,(R (R Z1629 u28 28) u30 30),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4099,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1020 u92 92),(R u121 (R u109 Z2102 109) 121),Z3408⟩,⟨Z535,(R u56 Z1200 56),(R (R Z2351 u45 45) u48 48),Z3632⟩,⟨(R u7 Z722 7),(R Z1471 u30 30),(R Z2644 u123 123),Z3897⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4016 u63 63),(R Z164 u36 36),(R Z164 u36 36)⟩,Z897,Z1729,(R u57 Z3123 57)⟩,⟨⟨Z447,(R Z4139 u63 63),Z447,Z447⟩,Z1076,(R Z2167 u122 122),Z3458⟩,⟨(R Z571 u28 28),(R u57 Z1242 57),(R u109 Z2412 109),Z3708⟩,⟨Z770,Z1536,Z2722,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,Z921,(R u100 Z1849 100),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z476,(R Z4159 u60 60),Z476,Z476⟩,Z1128,Z2227,Z3521⟩,⟨Z628,(R u121 Z1280 121),(R u57 Z2490 57),Z3775⟩,⟨Z799,Z1554,Z2772,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3977 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),Z1592,(R u56 (R Z2884 u52 52) 56)⟩,⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,Z976,(R u37 (R u7 Z1971 7) 37),Z3357⟩,⟨Z499,(R u71 Z1175 71),(R u100 Z2269 100),Z3591⟩,⟨Z699,Z1367,(R Z2592 u122 122),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3999,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z879,Z1635,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z4118 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1025,Z2124,Z3433⟩,⟨Z544,Z1210,(R u109 Z2359 109),Z3645⟩,⟨(R u71 Z739 71),(R Z1497 u125 125),Z2677,Z3902⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4023,(R u100 Z182 100),(R u100 Z182 100)⟩,Z903,(R u100 Z1752 100),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z454,(R Z4144 u60 60),Z454,Z454⟩,(R Z1102 u30 30),Z2174,Z3477⟩,⟨Z576,(R u57 Z1250 57),(R u109 Z2420 109),Z3715⟩,⟨(R Z782 u48 48),Z1540,(R u56 Z2757 56),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4045,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z932,(R u100 Z1859 100),Z3319⟩,⟨⟨Z480,(R (R Z4166 u60 60) u63 63),Z480,Z480⟩,(R u7 Z1137 7),Z2252,Z3528⟩,⟨(R u109 Z635 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3782⟩,⟨Z803,Z1559,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3981,(R u1 Z42 1),(R u1 Z42 1)⟩,Z859,Z1598,(R u57 Z2921 57)⟩,⟨⟨Z360,(R Z4076 u60 60),Z360,Z360⟩,(R (R Z994 u28 28) u52 52),(R (R Z2033 u36 36) u48 48),Z3380⟩,⟨Z512,(R u56 Z1189 56),(R u109 (R u101 Z2317 101) 109),Z3612⟩,⟨Z704,(R (R Z1391 u92 92) u123 123),(R Z2615 u52 52),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4006,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z883,(R Z1656 u128 128),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1046 u5 5),(R Z2140 u58 58),Z3439⟩,⟨Z551,Z1222,Z2367,Z3665⟩,⟨(R u71 Z748 71),Z1528,(R u100 Z2687 100),Z3907⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4028,(R u100 Z186 100),(R u100 Z186 100)⟩,Z907,(R (R Z1763 u97 97) u102 102),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z458,(R Z4148 u48 48),Z458,Z458⟩,Z1111,Z2196,Z3500⟩,⟨(R Z597 u92 92),(R u121 Z1265 121),Z2474,Z3724⟩,⟨Z788,Z1544,(R u56 Z2764 56),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4050,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z948,(R u100 Z1870 100),Z3325⟩,⟨Z484,(R u7 Z1146 7),(R u100 Z2257 100),Z3563⟩,⟨Z652,(R (R Z1336 u92 92) u122 122),(R (R Z2537 u97 97) u117 117),Z3805⟩,⟨Z809,(R Z1579 u63 63),(R u56 Z2810 56),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
