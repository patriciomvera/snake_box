import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 1062952877763674252) (lf 117112149942421) (lf 17114718399)) (node (node (lf 14026940553) (lf 12080242740) (lf 14026940553) (lf 14026940553)) (lf 169328347742228) (lf 123709890928797) (lf 3375389)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 7315742763) (lf 3178833)) (node (lf 29139809902597) (lf 972891882211819716) (lf 13577312605488242360368) (lf 3506557))) (node (node (node (lf 581639) (lf 14362574876) (lf 581639) (lf 581639)) (lf 62125695688749) (lf 9076798001593970114710) (lf 1144052859925168320)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 9076653869361651925158) (lf 53332689952801) (lf 3260715)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 1581121) (lf 62129722662957) (lf 3277151)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 1728691) (lf 11543830572))) (node (node (node (lf 110511187435657) (lf 11274936360) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526761) (lf 8265118743802991411352) (lf 3547567)) (node (node (lf 30238247673875) (lf 14362820666) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280873) (lf 13134550210374361710628) (lf 3473719)) (node (node (lf 18143888220177) (lf 125358553464916) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 132507057627309) (lf 3424615)) (node (lf 10920688686960707141640) (lf 1695943) (lf 8389615723) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187619) (lf 51133398294557) (lf 3227925)) (node (node (lf 1261025489527685140) (lf 125357211287616) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9224218816401005428890) (lf 130857387475110) (lf 3227973)) (node (node (lf 8265006124671624773784) (lf 16644833376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1630279) (lf 69826438291503) (lf 3482023)) (node (lf 58827831877675) (lf 1728595) (lf 208915598884972) (lf 17046757502)))) (node (node (node (node (lf 2483101701) (lf 139648178307096) (lf 2483101701) (lf 2483101701)) (lf 7449468971) (lf 990910679573217476) (lf 17114800369)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 101167217918100) (lf 9298167940976811278492) (lf 3522847)) (node (node (lf 10478164982626875818004) (lf 16107044931) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115691405495) (lf 16040960235) (lf 3227987)) (node (lf 55528894341157) (lf 972891882211819656) (lf 1007715) (lf 3408255))) (node (node (node (lf 1630343) (lf 131951865233436) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 136904298930391) (lf 3227907)) (node (node (lf 46732801122309) (lf 126456051843126) (lf 46732801122309) (lf 46732801122309)) (lf 9076653868811560468630) (lf 1585320401323032608) (lf 3457325)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (lf 175926222913568) (lf 68726792429645) (lf 3440993)) (node (lf 127005875314855) (lf 5167947789) (lf 16712130775) (lf 12214919222))) (node (node (node (lf 900803498022609030) (lf 125355600674856) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751766697) (lf 6376087635) (lf 3326217)) (node (node (lf 100615985504407) (lf 131953878499386) (lf 100615985504407) (lf 100615985504407)) (lf 136901614182553) (lf 1933541) (lf 3391803)) (node (node (lf 53328528777233) (lf 138552693194836) (lf 53328528777233) (lf 53328528777233)) (lf 55531042054213) (lf 139104127393965) (lf 3359083)) (node (lf 10920940892388331929608) (lf 53331750395977) (lf 8523833435) (lf 15033171975))) (node (node (node (lf 1433735) (lf 125355869110316) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 53332555767837) (lf 3326231)) (node (node (lf 119307280507017) (lf 138551351017536) (lf 119307280507017) (lf 119307280507017)) (lf 103916399665325) (lf 62129454243941) (lf 3375433)) (node (node (lf 2885984291) (lf 131956697071716) (lf 2885984291) (lf 2885984291)) (lf 7896134315035445444742) (lf 8855513644349823500462) (lf 3391859)) (node (lf 129205167038635) (lf 14430150867) (lf 16980598973) (lf 98966247473176)))) (node (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 990910679573102740) (lf 16980582625)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 30239992635415) (lf 12913153249393756454942) (lf 3211559)) (node (node (lf 121508719730837) (lf 16912449603) (lf 121508719730837) (lf 121508719730837)) (lf 106115691372703) (lf 62129722712165) (lf 3424597)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 811059) (lf 3539327))) (node (node (node (lf 40133852209157) (lf 94569274638376) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446957) (lf 136903762043033) (lf 3293443)) (node (node (lf 99516339658901) (lf 139650191573046) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719513) (lf 6778806307) (lf 3391797)) (node (node (lf 12819095703) (lf 15033172047) (lf 12819095703) (lf 12819095703)) (lf 7121298999747529801888) (lf 110016382146554406048989228) (lf 3375461)) (node (lf 1035927981531652230) (lf 14832738501) (lf 17114783927) (lf 12886007872))) (node (node (node (lf 24740957888517) (lf 138549740404776) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833297) (lf 14832853203) (lf 3244303)) (node (node (lf 819742003801809030) (lf 12885450816) (lf 819742003801809030) (lf 819742003801809030)) (lf 1414197357163462698) (lf 1892455) (lf 3375425)) (node (node (lf 53330676293657) (lf 15436791910) (lf 53330676293657) (lf 53330676293657)) (lf 55531042021381) (lf 1957999) (lf 3260783)) (node (lf 96768366002312) (lf 53331750363153) (lf 17114833147) (lf 15435874311))) (node (node (node (lf 5435957261) (lf 138550008840236) (lf 5435957261) (lf 5435957261)) (lf 12550840499) (lf 68725718556749) (lf 3473689)) (node (node (lf 7969822190145161560200) (lf 1597519) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021037) (lf 62129454243881) (lf 3490121)) (node (node (lf 24741763391523) (lf 131956831289446) (lf 24741763391523) (lf 24741763391523)) (lf 57729796874309) (lf 62129856946257) (lf 3449251)) (node (lf 26941055082509) (lf 51132995624981) (lf 1139548160517701820) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 8191327264458147414166) (lf 16712081633)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (lf 170427993604118) (lf 9371954918371161129118) (lf 3424553)) (node (node (lf 2214846491) (lf 116561655005256) (lf 2214846491) (lf 2214846491)) (lf 140200551866543) (lf 59930565189677) (lf 3178845)) (node (lf 56628003282983) (lf 1794243) (lf 2023635) (lf 10470088732))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 136903762026649) (lf 3424517)) (node (node (lf 98966516727957) (lf 109963645616186) (lf 98966516727957) (lf 98966516727957)) (lf 136901614297241) (lf 57731139018789) (lf 3522869)) (node (node (lf 35736342749213) (lf 2031695) (lf 35736342749213) (lf 35736342749213)) (lf 680003) (lf 132507057823949) (lf 3506533)) (node (lf 57727112241189) (lf 647239) (lf 16712130777) (lf 13422362631))) (node (node (node (lf 253969) (lf 105564659515436) (lf 253969) (lf 253969)) (lf 8855301943827497287824) (lf 53332555817045) (lf 3457297)) (node (node (lf 13745439023113) (lf 13893107776) (lf 13745439023113) (lf 13745439023113)) (lf 7010609527555859234970) (lf 13208364209916567371814) (lf 3506497)) (node (node (lf 106113677910173) (lf 17047404670) (lf 106113677910173) (lf 106113677910173)) (lf 125908377247941) (lf 62129856897071) (lf 3375473)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 16846250171) (lf 2031623))) (node (node (node (lf 3288604689) (lf 105565196386356) (lf 3288604689) (lf 3288604689)) (lf 169328347856932) (lf 105180088500219139439820828) (lf 3195163)) (node (node (lf 50031738724379) (lf 1753155) (lf 50031738724379) (lf 50031738724379)) (lf 106115557073053) (lf 57731139051561) (lf 3244363)) (node (node (lf 55528894275619) (lf 138554572243056) (lf 55528894275619) (lf 55528894275619)) (lf 12101532530700077023240) (lf 62129722499121) (lf 3391869)) (node (lf 97318390292621) (lf 1531274456545771540) (lf 210015244730478) (lf 116558433779736))))) (node (node (node (node (node (lf 548899) (lf 131951596797976) (lf 548899) (lf 548899)) (lf 1062952877965025420) (lf 121510599237781) (lf 17114587327)) (node (node (lf 7674638256168252833928) (lf 116560312827956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447573) (lf 139103053717661) (lf 3391773)) (node (node (lf 119857371906203) (lf 15302418532) (lf 119857371906203) (lf 119857371906203)) (lf 9298023808194401697964) (lf 7449960547) (lf 3211601)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 13577312604388730732592) (lf 3539325))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 123709622509781) (lf 3162371)) (node (node (lf 29139004465157) (lf 14362787894) (lf 29139004465157) (lf 29139004465157)) (lf 9076653869361651925142) (lf 1585320401457348688) (lf 3309867)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 175926222913568) (lf 68727060930637) (lf 3318163)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 137455463973042) (lf 12080021511))) (node (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783085) (lf 6376104027) (lf 3383707)) (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 136901614280857) (lf 13134568224772871192612) (lf 3506487)) (node (node (lf 35736342732825) (lf 126458065109076) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 139104127590605) (lf 3457383)) (node (lf 10920940892388331929636) (lf 1827023) (lf 8389615707) (lf 14228185172))) (node (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (lf 3557187603) (lf 68725718605853) (lf 3277077)) (node (node (lf 1261021641035644936) (lf 126456722931776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9224227823600260169882) (lf 135255433986214) (lf 3211591)) (node (node (lf 8265006124671624773776) (lf 138553498501216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12027628456416746422278) (lf 110620845065368920025317422) (lf 3506545)) (node (lf 10994520702001000833058) (lf 6107603027) (lf 208915598884956) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 990910679573217428) (lf 17114800353)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 103366241173652) (lf 1826911) (lf 3178785)) (node (node (lf 10478164982626875768844) (lf 16107724912) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115691405487) (lf 15906726059) (lf 3277139)) (node (lf 55528357404677) (lf 972891882211803272) (lf 1007699) (lf 3441023))) (node (node (node (lf 1122313) (lf 16644276252) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 123709622509721) (lf 3252619)) (node (node (lf 83417800140907063963435012) (lf 131953610063926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974313) (lf 15101321437) (lf 3522861)) (node (node (lf 10671579287) (lf 14227767375) (lf 10671579287) (lf 10671579287)) (lf 175926222913568) (lf 68726792429613) (lf 3490145)) (node (lf 127005875364007) (lf 7315628109) (lf 16712130743) (lf 12482723847))) (node (node (node (lf 900812294115631238) (lf 126455112319016) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318390276241) (lf 6376087579) (lf 3178765)) (node (node (lf 118208171548823) (lf 16644522042) (lf 118208171548823) (lf 118208171548823)) (lf 7084382990303170461848) (lf 15839568068) (lf 3440955)) (node (node (lf 53330676293661) (lf 139652204838996) (lf 53330676293661) (lf 53330676293661)) (lf 46734143692805) (lf 9298240007368016167084) (lf 3457387)) (node (lf 10920940892388331913224) (lf 62128917192781) (lf 8523833403) (lf 15033491552))) (node (node (node (lf 927837191354318982) (lf 126455380754476) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 68725987057741) (lf 3375385)) (node (node (lf 7969714099905612644488) (lf 139650862661696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 57731273498697) (lf 3408201)) (node (node (lf 2886000675) (lf 16644866148) (lf 2886000675) (lf 2886000675)) (lf 8486430125394151096454) (lf 9372026984762365821102) (lf 3424627)) (node (lf 128654538801323) (lf 14698586323) (lf 16980484317) (lf 100065759117336)))) (node (node (node (node (lf 4630683653) (lf 102265050841116) (lf 4630683653) (lf 4630683653)) (lf 11745452199) (lf 119311441748167) (lf 16980582593)) (node (node (lf 46731190509587) (lf 139650057355316) (lf 46731190509587) (lf 46731190509587)) (lf 170427993702438) (lf 12913288357382577569822) (lf 3260711)) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117047) (lf 68727060930667) (lf 3473749)) (node (lf 1368103) (lf 1679555) (lf 679987) (lf 10200743943))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672337) (lf 123709622493385) (lf 3326211)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184567) (lf 7181492323) (lf 3424565)) (node (node (lf 14966579351) (lf 15301640271) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 139104127639781) (lf 3391845)) (node (lf 1384489) (lf 15906480325) (lf 16577781975) (lf 1597447))) (node (node (node (lf 9887797112474236461060) (lf 98967589650476) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751733905) (lf 14967070931) (lf 3260687)) (node (node (lf 963857191877664902) (lf 13087801408) (lf 963857191877664902) (lf 963857191877664902)) (lf 1414197357163462682) (lf 61029942616103) (lf 3408193)) (node (node (lf 53330676293649) (lf 16107880560) (lf 53330676293649) (lf 53330676293649)) (lf 97926090784102505085681668) (lf 62129856929895) (lf 3285391)) (node (lf 101166412513416) (lf 62127843385361) (lf 16980599019) (lf 15436144742))) (node (node (node (lf 2214731785) (lf 139649520484396) (lf 2214731785) (lf 2214731785)) (lf 12550856883) (lf 51132995575837) (lf 3490073)) (node (node (lf 1269787) (lf 1695939) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 57731273269289) (lf 3539273)) (node (node (lf 29139809902627) (lf 138553901154406) (lf 29139809902627) (lf 29139809902627)) (lf 44535120437257) (lf 62129856913457) (lf 3187075)) (node (lf 11068532859376786292772) (lf 46734814781461) (lf 2089087) (lf 13087473688)))) (node (node (node (node (lf 73735) (lf 109961632350236) (lf 73735) (lf 73735)) (lf 16040583343) (lf 9076798002144061571222) (lf 16712081601)) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (lf 105015777091751) (lf 1843297) (lf 3457321)) (node (node (lf 2214846487) (lf 14362935368) (lf 2214846487) (lf 2214846487)) (lf 140200551866527) (lf 68726792478765) (lf 3277149)) (node (lf 56628540153895) (lf 1925315) (lf 2023603) (lf 11274616839))) (node (node (node (lf 79790579942186610048679940) (lf 11274838056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446929) (lf 136904298930377) (lf 3449251)) (node (node (lf 116558702772373) (lf 12482895930) (lf 116558702772373) (lf 116558702772373)) (lf 106115288703145) (lf 59930162274341) (lf 3359031)) (node (node (lf 35736342749209) (lf 16912449615) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 132507057823917) (lf 3539301)) (node (lf 26940786663433) (lf 778319) (lf 16711884985) (lf 13422878792))) (node (node (node (lf 385041) (lf 11543273516) (lf 385041) (lf 385041)) (lf 1466419) (lf 68725987057755) (lf 3490065)) (node (node (lf 18143619768329) (lf 116561118134336) (lf 18143619768329) (lf 18143619768329)) (lf 9224227824150620029098) (lf 13208337187768711561254) (lf 3522881)) (node (node (lf 88521223381137) (lf 125359358771296) (lf 88521223381137) (lf 88521223381137)) (lf 954875284611965122) (lf 69826572574767) (lf 3408241)) (node (lf 32438747504683) (lf 123709085524113) (lf 16846119099) (lf 2031751))) (node (node (node (lf 5436219409) (lf 12080144436) (lf 5436219409) (lf 5436219409)) (lf 169328347856916) (lf 105181121531399715726917660) (lf 3244315)) (node (node (lf 10404368998033204142098) (lf 1753283) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996946589) (lf 62129453998121) (lf 3260747)) (node (node (lf 29140078370853) (lf 139654083887216) (lf 29140078370853) (lf 29140078370853)) (lf 12101532530700077006856) (lf 13577312605488510992464) (lf 3416479)) (node (lf 130304812916909) (lf 1531270608053633044) (lf 210015244730462) (lf 14362542104))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644243480) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 119311307415701) (lf 9408965512754617893054)) (node (node (lf 1543675923) (lf 14362771508) (lf 1543675923) (lf 1543675923)) (lf 103366442524850) (lf 139103053652125) (lf 3440925)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 7449960491) (lf 3342673)) (node (lf 55528088969221) (lf 936859236700815496) (lf 16175194349) (lf 3359103))) (node (node (node (lf 1237127) (lf 125354795368476) (lf 1237127) (lf 1237127)) (lf 62125695688745) (lf 119311441764553) (lf 3187075)) (node (node (lf 46731190509573) (lf 123157516910646) (lf 46731190509573) (lf 46731190509573)) (lf 9076626847213796245654) (lf 1585320401457348640) (lf 3326251)) (node (node (lf 10551960966121102983190) (lf 16644636744) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 21475369008) (lf 68727060930605) (lf 3375457)) (node (lf 100617059377319) (lf 5436448781) (lf 17114800375) (lf 12080701492))) (node (node (node (lf 110512261243017) (lf 14362673192) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 6241869907) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 125356808634426) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 136902151184553) (lf 13134568226422339960868) (lf 3522871)) (node (node (lf 53328528777241) (lf 131955623329876) (lf 53328528777241) (lf 53328528777241)) (lf 46734412161093) (lf 139104127590573) (lf 3539303)) (node (lf 89464347790445215167578120) (lf 1958095) (lf 8389615675) (lf 1753095))) (node (node (node (lf 1302673) (lf 14362705964) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 53332555767885) (lf 3211543)) (node (node (lf 1261025489527685128) (lf 131954281152576) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115557187765) (lf 1108016365720617126) (lf 3227975)) (node (node (lf 8265006124671490523280) (lf 139653010145376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12027736546106338197510) (lf 132507192090855) (lf 3539313)) (node (lf 10994736874783114616866) (lf 5704933395) (lf 1711436586065690716) (lf 92369177608216)))) (node (node (node (node (lf 1409392645) (lf 94568469331996) (lf 1409392645) (lf 1409392645)) (lf 11879702699) (lf 972894631594852500) (lf 17114800321)) (node (node (lf 29138736029715) (lf 131953475846196) (lf 29138736029715) (lf 29138736029715)) (lf 103366442524820) (lf 69825498701915) (lf 3178789)) (node (node (lf 88521223397517) (lf 2031683) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405471) (lf 16040943787) (lf 3375445)) (node (lf 55528894275589) (lf 745549) (lf 1007667) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 138548935098396) (lf 13745036271621) (lf 13745036271621)) (lf 62125695672361) (lf 136903762043081) (lf 3260675)) (node (node (lf 83418980732527781374738436) (lf 16644489270) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297269) (lf 6913040483) (lf 3178801)) (node (node (lf 12819095707) (lf 14228774996) (lf 12819095707) (lf 12819095707)) (lf 175926222913568) (lf 59930162339885) (lf 3514795)) (node (lf 819750800968704134) (lf 14027432133) (lf 17114783975) (lf 12483354682))) (node (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (lf 132503030833321) (lf 8255135771) (lf 3162383)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 1876164) (lf 3522875)) (node (node (lf 35736342700049) (lf 15034138720) (lf 35736342700049) (lf 35736342700049)) (lf 55530236715013) (lf 9298240007368015970476) (lf 3309933)) (node (lf 828759099802173576) (lf 53331750395921) (lf 8255266875) (lf 15301640199))) (node (node (node (lf 1187857) (lf 131952938975276) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 53332555702301) (lf 3408153)) (node (node (lf 7969822186296669536392) (lf 13422362691) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021045) (lf 57731273498665) (lf 3424585)) (node (node (lf 6644097059) (lf 138553766936676) (lf 6644097059) (lf 6644097059)) (lf 8486466157489704943750) (lf 1974385) (lf 3539315)) (node (lf 1417261) (lf 14698602707) (lf 16980484285) (lf 102264782405656)))) (node (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 16040452267) (lf 119311441649815) (lf 16980517057)) (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (lf 170427993702422) (lf 140202833862871) (lf 3375401)) (node (node (lf 8117414157133615939724) (lf 17047249022) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015911309487) (lf 62129722712109) (lf 3490133)) (node (lf 30239321546787) (lf 1794253) (lf 1666398938913718322) (lf 10201653272))) (node (node (node (lf 40133852274697) (lf 100066832859176) (lf 40133852274697) (lf 40133852274697)) (lf 35737416572945) (lf 136904298930389) (lf 3350935)) (node (node (lf 117110136316053) (lf 12482797626) (lf 117110136316053) (lf 117110136316053)) (lf 101717107875993) (lf 6913024035) (lf 3473717)) (node (node (lf 14966841503) (lf 15435874383) (lf 14966841503) (lf 14966841503)) (lf 565315) (lf 130307900350637) (lf 3424613)) (node (lf 26940786663461) (lf 15906611405) (lf 16577781943) (lf 1105987))) (node (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 14967070875) (lf 3293455)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (lf 11585104749883086422042) (lf 61029808365607) (lf 3440961)) (node (node (lf 87046200935750735069642768) (lf 2031830) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 97926681079912863791333380) (lf 69826572574827) (lf 3309935)) (node (lf 828759099802173576) (lf 62128917192721) (lf 16980598971) (lf 16107044871))) (node (node (node (lf 3288473609) (lf 100067638165556) (lf 3288473609) (lf 3288473609)) (lf 1482805) (lf 68725718556701) (lf 3522841)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 106115557138605) (lf 62129454227529) (lf 3162443)) (node (node (lf 55528088969251) (lf 139653412798566) (lf 55528088969251) (lf 55528088969251)) (lf 12101532530700077023300) (lf 62129856716849) (lf 3219847)) (node (lf 90673421184014633310388236) (lf 51132995510293) (lf 69827243663455) (lf 109961363914776)))) (node (node (node (node (lf 188423) (lf 10469629980) (lf 188423) (lf 188423)) (lf 1450033) (lf 9076770979996205891734) (lf 16711950529)) (node (node (lf 29138736029701) (lf 109963377180726) (lf 29138736029701) (lf 29138736029701)) (lf 101717107859607) (lf 53332690051153) (lf 3522857)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 9371810785588751483038) (lf 68727060930661) (lf 3211615)) (node (lf 30239724199971) (lf 1925339) (lf 2056403) (lf 11275395112))) (node (node (node (lf 79791760605864921497911300) (lf 13087604776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91880723694654925561987088) (lf 136904298930329) (lf 3482023)) (node (node (lf 1237015) (lf 13893058618) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 13134568226422340206660) (lf 3408183)) (node (node (lf 53328528793625) (lf 14363033684) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 139104396091597) (lf 3359079)) (node (lf 57727649128487) (lf 909391) (lf 136905708208312) (lf 1105999))) (node (node (node (lf 647185) (lf 13087637548) (lf 647185) (lf 647185)) (lf 3691421747) (lf 53332555816989) (lf 3178773)) (node (node (lf 18143619751945) (lf 14362869824) (lf 18143619751945) (lf 18143619751945)) (lf 9224227824150620029082) (lf 135255904018630) (lf 3547567)) (node (node (lf 106113677893785) (lf 126458870415456) (lf 106113677893785) (lf 106113677893785)) (lf 1026932878649893058) (lf 69826438324327) (lf 3441009)) (node (lf 58827026571307) (lf 132505178546321) (lf 2072701) (lf 16912449543))) (node (node (node (lf 82209907429036952849055752) (lf 13087703092) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387137825643986964) (lf 105181121517887267174711324) (lf 3277083)) (node (node (lf 10404369013426501148690) (lf 15033172035) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971885) (lf 13282160193960349040712) (lf 3293515)) (node (node (lf 24741763391493) (lf 16913465468) (lf 24741763391493) (lf 24741763391493)) (lf 119310502125765) (lf 13577312605488510992432) (lf 3441021)) (node (lf 846773498580123788) (lf 12544200348022960848916) (lf 210015244632158) (lf 123155503644696))))) (node (node (node (node (node (lf 1589382) (lf 138548666662936) (lf 1589382) (lf 1589382)) (lf 7449485359) (lf 121510330671253) (lf 17114833145)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 846777897163571348) (lf 9298167940976811344076) (lf 3522845)) (node (node (lf 51129237020685) (lf 15436636262) (lf 51129237020685) (lf 51129237020685)) (lf 9298023808193998979228) (lf 109412288176133265261609002) (lf 3195219)) (node (lf 29140078338053) (lf 972888033719779464) (lf 16175177905) (lf 3383707))) (node (node (node (lf 1368199) (lf 126454307012636) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 136903762043093) (lf 3195139)) (node (node (lf 46732801187861) (lf 125356540198966) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651826838) (lf 1585320401457250336) (lf 3391789)) (node (node (lf 10805829783) (lf 138551887888456) (lf 10805829783) (lf 10805829783)) (lf 21475368992) (lf 62129722466349) (lf 3408225)) (node (lf 127005338443943) (lf 7315497029) (lf 16712130791) (lf 12214255623))) (node (node (node (lf 756688309946753158) (lf 123156577386536) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751783081) (lf 6241869851) (lf 3227913)) (node (node (lf 10256632915856606773254) (lf 126456320278586) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 136902151184537) (lf 15839568068) (lf 3359035)) (node (node (lf 35736342732817) (lf 16644735060) (lf 35736342732817) (lf 35736342732817)) (lf 55530505183301) (lf 130307497500845) (lf 3211625)) (node (lf 10920940888539839889416) (lf 1712209) (lf 8523833451) (lf 1753223))) (node (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 68725987057749) (lf 3277079)) (node (node (lf 1261025489527668744) (lf 16644571200) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115557187757) (lf 1108016365720617126) (lf 3342663)) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (lf 127008023060679) (lf 140203907735783) (lf 3359091)) (node (lf 102816082665643) (lf 12470404363979179180050) (lf 208915598770268) (lf 94568200896536)))) (node (node (node (node (lf 4630618117) (lf 98966515908636) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 990909030104334484) (lf 16980582641)) (node (node (lf 46730922074131) (lf 16644472884) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 69825498701855) (lf 3309861)) (node (node (lf 103914654638229) (lf 2031811) (lf 103914654638229) (lf 103914654638229)) (lf 106115691372719) (lf 1941613) (lf 3391829)) (node (lf 88253503491431971867082756) (lf 876611) (lf 811091) (lf 3506559))) (node (node (node (lf 22541666164741) (lf 139648446742556) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605713) (lf 119311441666201) (lf 3285391)) (node (node (lf 83418980840616371454885892) (lf 138550679928886) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106115288719529) (lf 7181475939) (lf 3375413)) (node (node (lf 14966579355) (lf 1753167) (lf 14966579355) (lf 14966579355)) (lf 12953575601) (lf 68726792233005) (lf 3539297)) (node (lf 1035923583082487942) (lf 15906513101) (lf 17114783959) (lf 12885426183))) (node (node (node (lf 24740957921293) (lf 16644374568) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 14967087323) (lf 3211535)) (node (node (lf 118209782210711) (lf 139650460008506) (lf 118209782210711) (lf 118209782210711)) (lf 1414162721943142426) (lf 15839568068) (lf 3350935)) (node (node (lf 53328528744465) (lf 15302574180) (lf 53328528744465) (lf 53328528744465)) (lf 55531042086981) (lf 9298240007367613317292) (lf 3211631)) (node (lf 101166882300070) (lf 62128917192777) (lf 8255135803) (lf 15301927012))) (node (node (node (lf 1140957193) (lf 16644407340) (lf 1140957193) (lf 1140957193)) (lf 12282405043) (lf 68725987057693) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 13423370312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399599773) (lf 62129454243913) (lf 3457353)) (node (node (lf 6644129827) (lf 139653278580836) (lf 6644129827) (lf 6644129827)) (lf 1646665) (lf 62129856946281) (lf 3252619)) (node (lf 26941055131685) (lf 1744981) (lf 16980353213) (lf 105563317338136)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10469531676) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819226791) (lf 9076798002144061571270) (lf 16980385985)) (node (node (lf 15944596496389) (lf 105565330604086) (lf 15944596496389) (lf 15944596496389)) (lf 1396146124410372118) (lf 8265145767599913156766) (lf 3408169)) (node (node (lf 8117414157133615890572) (lf 13422420040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200551866551) (lf 68726792478821) (lf 3539285)) (node (lf 30239724216359) (lf 1925325) (lf 2056439) (lf 10469212167))) (node (node (node (lf 40134926016521) (lf 102265856147496) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446953) (lf 136903762026697) (lf 3416479)) (node (node (lf 117110136348821) (lf 13087752250) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297257) (lf 1876069) (lf 3506485)) (node (node (lf 1318945) (lf 16107044943) (lf 1318945) (lf 1318945)) (lf 581699) (lf 139104396091621) (lf 3457381)) (node (lf 22542605918217) (lf 663631) (lf 16577650871) (lf 1597575))) (node (node (node (lf 139271) (lf 102266124582956) (lf 139271) (lf 139271)) (lf 8855301943827497320592) (lf 1810525) (lf 3326223)) (node (node (lf 18143619768341) (lf 12885549120) (lf 18143619768341) (lf 18143619768341)) (lf 11585104749883086422042) (lf 13208364209916567371846) (lf 3473729)) (node (node (lf 88521357631641) (lf 16913186940) (lf 88521357631641) (lf 88521357631641)) (lf 125908377215173) (lf 69826572574823) (lf 3342703)) (node (lf 101166882300040) (lf 101553310987325458780586000) (lf 17114816699) (lf 16107233392))) (node (node (node (lf 5435957257) (lf 102266661453876) (lf 5435957257) (lf 5435957257)) (lf 1387137825643986964) (lf 68725718491165) (lf 3162395)) (node (node (lf 32437539397651) (lf 14228676692) (lf 32437539397651) (lf 32437539397651)) (lf 106115557138589) (lf 62129454227497) (lf 3195211)) (node (node (lf 29140078338083) (lf 16644964464) (lf 29140078338083) (lf 29140078338083)) (lf 12101532526851584983048) (lf 62129722695729) (lf 3375485)) (node (lf 11068532859376786243596) (lf 1531274456545771588) (lf 1720444884832075870) (lf 10201194520)))) (node (node (node (node (lf 319495) (lf 116558702215196) (lf 319495) (lf 319495)) (lf 35737416622125) (lf 9076798002144061472918) (lf 1144052860462170336)) (node (node (lf 46730922074117) (lf 12214460470) (lf 46730922074117) (lf 46730922074117)) (lf 7010591510958326464662) (lf 53332690051105) (lf 3195179)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (lf 9371810785588483047582) (lf 62129722662989) (lf 3244383)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 2056371) (lf 11543085063))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 91882494582086001678942224) (lf 136903761928345) (lf 3514795)) (node (node (lf 17044108140563) (lf 116560715481146) (lf 17044108140563) (lf 17044108140563)) (lf 101716973658265) (lf 13134568226422340206628) (lf 3424567)) (node (node (lf 53330676293663) (lf 123159530176596) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 139104396091565) (lf 3408231)) (node (lf 26940786647049) (lf 1712335) (lf 8523849851) (lf 1695879))) (node (node (node (lf 385031) (lf 109962706092076) (lf 385031) (lf 385031)) (lf 3959857203) (lf 68725718605909) (lf 3195157)) (node (node (lf 10330320810210796666888) (lf 123158187999296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150619963546) (lf 135255904018598) (lf 3178821)) (node (node (lf 106113677893777) (lf 131956428636256) (lf 106113677893777) (lf 106113677893777)) (lf 1026937276964839618) (lf 69826438324271) (lf 3457393)) (node (lf 32438613270563) (lf 8855446076609906966672) (lf 1711436586065690716) (lf 16912539772))) (node (node (node (lf 11879456905) (lf 109963242962996) (lf 11879456905) (lf 11879456905)) (lf 1387137825643986964) (lf 121510733455517) (lf 3326235)) (node (node (lf 102815008792731) (lf 15033983072) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 7449976939) (lf 3342667)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 110514274869385) (lf 13577312605488510795824) (lf 3473789)) (node (lf 1062952877965025450) (lf 1531274456545656852) (lf 17114718431) (lf 125354526933016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10224c0c2310649 0x11b4254498386ae 0x156426c49858796 0xafc142419f833e) (w 0x13642c882928ab3 0xb042de49878336 0x262e426888d1313 0x1ab24c6c2f50509)) (q (w 0x8fc4c7c64d0ee6 0x1dec358423f80c2 0x264e35d82949323 0x18ce00286350c65) (w 0x1aca4cac5c50bc1 0x143c26449978c76 0x18a43b786f89333 0xa2a4cdc0050722))) (q (q (w 0x14dc264499d8116 0x26863bd870e933f 0x9ea36dc6410db5 0x1d8439b49a384ba) (w 0x12fc4d3c6b5134b 0x18a631586289353 0x1dd4327462b800a 0x26ae00280610c4e)) (q (w 0x42402880f701ea 0x1dc436a49ad8216 0x1eec4778006935f 0x26c63c386ba91df) (w 0xc8c14989b38da2 0x26de11489b58336 0x75a39ec7870e79 0x2d4144403f807e)))) (q (q (q (w 0x26ee3bd87789373 0xc9c2f189bd8da6 0x27064de8326937f 0x9ea4dfc151137d) (w 0x18fc38a49c384be 0x27164cb877c8c7f 0x13224e3c18304f1 0x62413c49c98a76)) (q (w 0x27360bd82789397 0x195a4e7c46f0949 0x1b9c31ac0610c6a 0x1b9e05b828a8caf) (w 0xf432687730c89 0x1d9c2ca464580c2 0x190e32183e10ecf 0x1ada4e8c4750bc5))) (q (q (w 0x1dec33649d38c7e 0x105a4ebc6b113ab 0x190435c49d987d2 0x276e3c386d08d73) (w 0x138a1f5c3eb0b45 0x1dc435f49dd8352 0x24824efc78b0d7f 0x50c19649e189be)) (q (w 0x279609580d093c7 0xa8a4f3c5d50b45 0x9bc14249e984de 0x1d043b8878a93d7) (w 0x27be3c3878493db 0xb4a4f8c4390b79 0x17bc14649f381e6 0x1b1632086c493eb))))) (q (q (q (q (w 0xa224fbc5a90b79 0x1dc43a049f98b42 0x27ee2d585bc8e83 0xcac4edc9db0f09) (w 0x27fe176828493fb 0xa12500c9db0bf1 0x27bc3ac45e98bd2 0x28164dd875a9407)) (q (w 0x1072503c50909b9 0x1b4c1964a0987d2 0x28363bd87269417 0x28462528a0f8ef2) (w 0x1caa509c2c313e1 0x285636c872b8e5a 0x26f41964a17894a 0x286e240840a9433))) (q (q (w 0x103229ac5350991 0x4c40694a1d8686 0xa2250fc2a1054a 0x1222510c26f055a) (w 0x1dd437b439d873a 0x288e03083910c9e 0x1aee35d87870cd5 0x26c434a4a2581c2)) (q (w 0x27bc3924695852e 0x28a65008324944f 0x17e2349c7530d25 0xafc0e944d589aa) (w 0x10fc21789549457 0xb0c15f884e885f 0x10be21788ee945b 0x24fc4a5860b128d)))) (q (q (q (w 0x2244309888e945f 0x1c441ff487990f2 0x1d4c3504a318c76 0x2d414646a18cfa) (w 0x28d61ab84c69467 0x22de45b87ad000d 0x1aa39ac7710e69 0x2142496c7c3125a)) (q (w 0x28de42788390c26 0x20f641e879d000d 0x133251cc5450991 0x1dd434f4a3b86ae) (w 0x28f64c886d28d3f 0x1ccc505c6371415 0x92415d81cc947f 0x12a4506870e8577))) (q (q (w 0x1f6c4878006941b 0x1f5c4858006921f 0x1a9e3bd86a69217 0x199433cc7750cf1) (w 0x290e23483fe9483 0x1a522c36709c5 0x106a469c7b111a6 0x125624a85af8b5e)) (q (w 0xe241c383ad07bd 0xe1c1d6835e948f 0xcf4266435f8712 0x29261328292875b) (w 0x1ccc31b875b0b05 0x1cca525c4c50c6f 0x293e3ad8a4d8ef6 0x21763d0885d000d)))))) (q (q (q (q (q (w 0x1aa2123c24700d5 0x1a1a354c77f0ec2 0xf041c446878c82 0x18f435a4a51877e) (w 0x295601381d294a7 0x1e0252bc5a709bd 0x166c1534a598e5a 0x1cdc3b08712854f)) (q (w 0xc36186806a94b7 0xe1a52ec9a70981 0x9f252fc33d067e 0x1fcc0034a6184ba) (w 0x1d843bf47f38f2a 0x7dc35485e094c7 0x29962cb82dc8d53 0x299e2d385a906d9))) (q (q (w 0x178a534c58b0bc5 0xeb40034a6b8b8a 0x16fc29585e0875b 0x21f643e800694db) (w 0x29be1b385b30839 0x26e2171c5d705c5 0x282c35849b9857e 0xbf41424a0b8502)) (q (w 0x93612681d694e3 0xa02539c50f1469 0x1dec3414a75947a 0x29de4e9827e8d07) (w 0xfea3e1c7c3000d 0x6940354a7993a6 0x29f618482a294f7 0x1dda53fc4670951)))) (q (q (q (w 0x2a0e2fd8a8193de 0x21f2542c799000d 0x2064542487d8f4a 0x1f0e47b87c29033) (w 0x23de3e588ff000d 0xa8a47fc2c10509 0xc2c1864a85862e 0xc362ab85808617)) (q (w 0x2a1e24183e90815 0x226c0034a898166 0x23ce47980069137 0xe42545c25f04fd) (w 0x155c2bd4a8d8dee 0x2a462c685e2951f 0x1df4388c7710e21 0x2a5650c85e29527))) (q (q (w 0x13044d3c9a704f1 0x17ea54bc5890b1a 0x172c1684a998b1a 0x9ec2c983fa9537) (w 0x115424c4a9d8142 0x1cc1954a9f825e 0x1940b2407380ea 0x13c44c3416182c2)) (q (w 0x1dc43be41658aae 0x2a8e4e285e09543 0x160a552c5bf0bc1 0x189a553c23b07aa) (w 0x12b425f4aa98eea 0x2ab612f82789557 0x189631286f50721 0x1372557c04503ad))))) (q (q (q (q (w 0x134c2fc4ab186ce 0x2ace4d8877689a7 0x1e163c287870d5d 0x1972299c5330991) (w 0x1405686230ee6 0x19760508280815b 0x14c37a87730c95 0x1bd61e583d50722)) (q (w 0x54455aca190bc1 0x28a62c68a28956f 0x2ae6276819b0385 0x2aee25f85890bc1) (w 0xa5a399c7330ef2 0xc923bcc01d003e 0x17142f08abd937a 0x171454185e0957f))) (q (q (w 0x8c42928abe9507 0x2b0e0cd82929583 0x2912562c5a71489 0x3341524a458b66) (w 0x13ec1e78378958f 0x2b2e12f89cc9593 0xdd42a8836109cd 0x162425f44e78b02)) (q (w 0x1df439b8acd8bca 0x1acc35a863b0c7a 0x2b3e4d7866e8c77 0x19ca265c53b0995) (w 0x1f8400346738e5a 0x65c1494915922a 0xe4431786fa95a3 0x72a37dc71b0c5f)))) (q (q (q (w 0x174448a417d82fa 0x2b56234896495a7 0x15aa56bc0a107f5 0xe40734ad98432) (w 0xffa56ec14515b7 0x8dc1964adf8692 0x13042c783fa95c3 0x12b429084be95c7)) (q (w 0x2b9e2348ade95cb 0x70a574c15101c1 0x13d42624aeb8326 0x10fc2de4aed8692) (w 0x2bc6066841c95df 0x1374271860f15b1 0x165e2e985d10b2e 0x20ba2e8c4ad0979))) (q (q (w 0x293434b45d385fe 0x1a6c3b0867095b3 0xe40e58af381ce 0xc9a57ac151046e) (w 0x1be41c84af78286 0x2be61e784a88df3 0xcac57dc9af0dd9 0x2bf61e7815106f6)) (q (w 0xcac4d7c9af0d31 0x18444b24aff8396 0x2c0e50a84a89603 0x1a62582c09b15b9) (w 0x163c25f46998ee2 0x11a425483f90af2 0xa82583c1450136 0x18f434d4b098352))))))) (q (q (q (q (q (q (w 0x1b5435f8ac28c7b 0x2c3605b82869617 0x39a587c4ad09ad 0x60c13b8b1193ae) (w 0x193c0304b1384be 0x190632086748c9f 0x1782337c7710cdd 0x298c39b46758a3a)) (q (w 0x101620284cc8e6f 0x182531c7370979 0x1aa4c7c23d131e 0x160a121c24f0486) (w 0x722127c5e1140a 0x2a4c1fc4b158326 0x1a6e529869a962f 0x9f4529c59307f1))) (q (q (w 0x1ac6358870f1633 0x26aa2e8c3490ba1 0x9e2387c0c30182 0x162c1fc4b1b84ba) (w 0x13940158b14963b 0x119c1fc4b158712 0x12cc25a899a963f 0x2c8e39b84be9643)) (q (w 0x2c962c685910bca 0x12a2593c2f70519 0x16842064b298e52 0x16841454b2b8512) (w 0xde2597c40d165b 0x10cc2084b3187a2 0x97414b44338902 0x39c4eb827a852f)))) (q (q (q (w 0x1cce3bd873293af 0x13b455c8ad9097d 0x2b3c1964ab9895a 0x27a2599c0e515b3) (w 0x275435849e9855a 0x1ac6050846701ce 0x27560c184f70395 0x2cd613882e90515)) (q (w 0xc9a4ebc0a113ad 0x1bfc1c84b379366 0x2ce623785e28dff 0x169c2de4b3b8b8a) (w 0x274e4e983f8967b 0x126259fc2c10519 0xfb620e841f07da 0x1b82323c76f0c8d))) (q (q (w 0x188c00246e18ede 0x16fc2fd46238ee6 0x10e02181d49683 0x2d0e05e848b0835) (w 0x1ace3598aa10bc5 0x1aa550c4c9114d 0x2f420d4b458f5a 0x2d26359827a968f)) (q (w 0x1a2b3c56709bd 0x1140e948fb91f6 0x2d362c583f69697 0x29642f34b4f8bc6) (w 0x94c12347158e2a 0xc44187806a848f 0xc3e2d98ab084a7 0x1146228844f082d))))) (q (q (q (q (w 0x1aca52cc5510bf1 0x32453d46b38b7e 0x1a53dc2a30542 0x1ea444d4907920e) (w 0x2d4626688e09137 0x2d4e2c783f30981 0x2d5613e869b0385 0x2b0a1ccc399000d)) (q (w 0x15442724b5784ba 0xb7c2cf82d896b3 0xb7e3a9865285b3 0x107a329c6250dbd) (w 0x178a5adc5b306ce 0x166420f4b5d8b7e 0x29c5a444198832 0x264e3c38992883f))) (q (q (w 0x18432687730d15 0x2d7e0c984de9693 0x25a25b0cb5307ed 0x7a416d4b638306) (w 0x2d9613982ef0bb2 0x178a45ec8bd1689 0x27141404b17962e 0x294e529827a968b)) (q (w 0x2d9e2db80cf0545 0x1d3a5b4c48b082d 0xe442b186f70eea 0x14314867a8def) (w 0x176416d462981f6 0x2db607d82d496d7 0x916128824500d5 0x1b1a128c7870ecd)))) (q (q (q (w 0x1b7436646c78f0e 0x1d9e1a483768d9b 0x125b7c08b0225 0x2844e146278c4e) (w 0x9840c0862a96e3 0x175c3024b7384c6 0x11d420f4b758b62 0x145548664883f)) (q (w 0xb7e16f80609553 0x1a5bbcb1d0bc5 0x12b426c49039206 0x944f24b798aae) (w 0x2a7e1e18a9e93cb 0xda21b5c33f06d5 0xcfc1b64369867e 0x125e1e1849686db))) (q (q (w 0xd722b5c3c50ad5 0xf0c24c435d867a 0x6b601381ac8787 0x6ba1e2c3c50ad1) (w 0x84c0d841af804e 0x34601280d08363 0xf7a069c02501a5 0x8c02443bf877e)) (q (w 0x11e01180468093 0xd6a025c0230095 0xcfc533435b867a 0x12662d589e887bf) (w 0x3122b4c31716e9 0x7406340c5803a 0xf5e1db83d6818f 0xd921b1c02106c5)))))) (q (q (q (q (q (w 0x6c01d43658042 0xf600d803c8077 0x12421a9c33506a5 0xeec24944918776) (w 0x158e1de85628927 0xf621aac33506a9 0xce41f343d9876e 0x68600f81a087cf)) (q (w 0x28aa0d1c01f0345 0x99414a49e9808a 0x191600d86449457 0x2c821afca5f06bd) (w 0xef437b4a5f8676 0x1bd61db86f48def 0x2bd2387c01d0e1d 0xad453d4a6789f6))) (q (q (w 0x14242c2856a94f7 0x18b400245098c02 0x1631880048c5b 0x18200bc639002d) (w 0x193403046318ca2 0x18632a80608c73 0x1f2326c65b00f9 0x1a24092407d8cb2)) (q (w 0xe4637e8390824b 0xf9a328c70707cd 0x1c241f346558e16 0x19663a5850687cf) (w 0x1652283c7490a0d 0x1dac2ca465b8ed2 0x16563b685948d13 0x1bba283c7870a0d)))) (q (q (q (w 0x1d843a146ef8ec2 0x1c1e3b0875e8dfb 0x196203ec76100f9 0x1cb437846598ec2) (w 0x1936396864c8de3 0x196a364c77b0d91 0x1dc4376465b8ef6 0x5e3b880168ddb)) (q (w 0x1aaa344c7710d11 0x1b7434e46ab8dba 0x49636e81248d3b 0x18e233bc7730ced) (w 0x1dd432f46398ee6 0x189e3ba86268cbf 0x194236ec7751519 0x1dbc37246518eea))) (q (q (w 0x19863b786608dcb 0x1d421f3c76f07cd 0x1d4c31647098ea6 0x1639180048c5b) (w 0xe42030c72300c1 0x1b3c32443918e46 0x19a636786688c93 0x1a9233fc6cf0cfd)) (q (w 0xcf400346a58d9e 0xe4e1c98006867b 0x1a1a0c341000d 0xccc003439b8736) (w 0xcfe19f80068667 0x1a367c7b3000d 0x244c003470b91e2 0xe7e3db839e800f))))) (q (q (q (q (w 0xd921b1c33706c5 0xee41b14365866e 0xd961dc836486c7 0xdaa391c7bf11e5) (w 0xf041b4436b8782 0xdb61e0836c86d3 0xf7a0d8c0270361 0x86c28443c18782)) (q (w 0xcce3da833287bf 0x1b3a19fc029067d 0x1ef438545098032 0xe7e3df839e8d9f) (w 0x241a385c7cf1205 0x1f1c47d472d8fa6 0x1e3ef80068e87 0x1a3437c85290321))) (q (q (w 0x1aa0c8c6230c56 0xcf4207468d8e46 0x1d2e12e82928e93 0x20923a8c25d0529) (w 0x1be23a9c80b0306 0x178423184770b82 0x147442644778bce 0x12c4128475f9092)) (q (w 0x1bfc31786550c66 0x166c5324655891a 0x984131862a8ec3 0x1041ee80828ed3) (w 0x9cc18b82e28107 0x106c2d9836a85c7 0x264435e43dd8832 0x1dae12e875104f6)))) (q (q (q (w 0x1db611385131445 0x23f449887c91355 0x1dc61328ad08edf 0x1dce0ca81710381) (w 0xa4c3bac1931589 0x12a41e788028ef7 0x11a4307814b0f0f 0x1b6439586110ffa)) (q (w 0x1f9c3fa8229064a 0x1ede0ca82928f67 0x22e43b882650e1e 0xe401988ed122e) (w 0x19bc07080e7005e 0xc9c36886d51362 0x23c604d81430f7f 0x23c440387b31009))) (q (q (w 0xfe423986fe8f67 0xb44226858b0b9a 0x18cc38781db059e 0xb3e060809b04ca) (w 0xd6a226c7b31079 0x173626684c90766 0x13ec0e5817f104a 0x1b5434c860f1052)) (q (w 0x20b41148039064a 0x20ac3f1880b1036 0x1c3a226c44d101a 0x12a41ff83b7066a) (w 0x25423d9c09b08d2 0x1dba479c5a70b52 0x30c06087b30c22 0x26c413287710f6e)))))))) (q (q (q (q (q (q (q (w 0x1cac36989a10da2 0xcc01780e10db2 0xcb436a866f01ce 0x1dbe0a1809b0452) (w 0x5fc0ee851903e5 0x11cc23083550df2 0xa4c2c983f907f6 0x18ac31181970dbe)) (q (w 0x8a404d836f0e1e 0x7ce45d88b50182 0x1dbc0f982670f6d 0x268435386d11362) (w 0xcc017801b0da6 0x1b5433780e101ce 0x26c0a18229065a 0xb3c13287b683e7))) (q (q (w 0x7cc488893b119a 0x268436886c71362 0xbc00d80e10da6 0x1b5433780e70066) (w 0x50c04d8229065a 0xd0453741f3921e 0x384432886b017a 0x1b544d8866f1586)) (q (w 0x215c1328af70da2 0x7ce04d814303e6 0x17e41ea85051445 0x172c54d848f091a) (w 0x261440484a9094a 0x200c30384690296 0x1dc4308860f0ffa 0x26c436389ef0e56)))) (q (q (q (w 0x99419286d10db2 0x1e4c3fb88050452 0x1f9c40387ed0fe2 0x184442341f383e6) (w 0x13c230c10b08d2 0x1186028846088e7 0xb3c322819d0525 0x39c061847308c2)) (q (w 0x1a0c4d0866f01c2 0x1b4c36a89b10d8e 0x2bdc04d81430da2 0x1f94428884f04ca) (w 0x20dc420879b1076 0x6761b781f31062 0x2b0c410877b104d 0x99419286d11362))) (q (q (w 0x204c415880b0452 0x676226819d101a 0x2b920f9c2310b05 0xd0420d42cf82fe) (w 0x11a4252848b089b 0x228c2d48611114a 0x19bc04d80e1017a 0xcb436c872b0daa)) (q (w 0x1fac40882290286 0x215445688af106a 0xd920cec7c3033a 0x71a1dcc3b90cae) (w 0x1d72230c19502e2 0x160a239c5830d32 0x19bc594477b845a 0x51456e83cf0f67))))) (q (q (q (q (w 0x237c47287b788d2 0x184c308860f11aa 0x1edc4bc48378136 0x23a430e861b12c6) (w 0x22ee04d8837124e 0x23ee45986131199 0x22ec40a86131059 0x25843db89769177)) (q (w 0x20ac04d86170c2a 0x22ec473892512fa 0xa4c3ba88e28c2b 0x39c33589b11586) (w 0x65438747b784ca 0x26c414987711177 0x240e019802f04ca 0x12a41a183c70715))) (q (q (w 0x241e386872507fe 0x241c4d889031455 0x1edc46e49078056 0x26c2348145120e) (w 0x234446b881511be 0x255a3dbc6130c22 0x23a415e891393ee 0x1ede47d88790f6e)) (q (w 0x26b2532c1db1355 0x1dc40858195009e 0x19b44d886830526 0x39a546c2650cd6) (w 0x11a40a28a8d120e 0x20ac04d861712c2 0x25f43ec89391196 0x18543db88e7121a)))) (q (q (q (w 0x1fbc30988048c2b 0x184c42c4617900e 0x241e43788710f6f 0x237e309861111bd) (w 0x22bc546c613112d 0x241c51b8615115a 0x6763e1819d0c2e 0x18a230ac67b01f5)) (q (w 0xb4c2fd81df0896 0x185e13285cb1536 0x12a425384590925 0x1c3c31583d10e3e) (w 0x30c30b87730186 0x1efc072808f013e 0x2084214882302a2 0x19bc34c872b0ee2))) (q (q (w 0x1b644d886c713de 0xe419286d10daa 0x1e5c40e88171036 0x1c7e11488f11026) (w 0x230447c892f1205 0x1b5433780e701c2 0x26c0a1832d0da2 0x1c7c21688210452)) (q (w 0x39c48180e08e3f 0xc9436886d50cde 0x232c415809b0286 0x8a438f890d1272) (w 0x1dce3b889ac8e3f 0x12a4027837108c2 0x18f4394810b07fe 0x19bc4d886831342)))))) (q (q (q (q (q (w 0x2b74335866d0ce2 0x234446b88d50072 0x514234809b0f5e 0x1184027877286e3) (w 0x26c4341863d0216 0x2b74335866d0ce2 0xe404d8469028a 0x186c4b1897909f6)) (q (w 0x244449d88e90c3a 0x118641b89270fba 0x20b4230842d12ad 0x10b446e446191f6) (w 0x184c46f881506e2 0x22ea1b8c8fb08c2 0xdc44874461832e 0x17e21b8c7c30e3e))) (q (q (w 0x1234511471f96b2 0x12940f083d50246 0x28ac54d89850952 0x202440184690296) (w 0x1844303860f0ffa 0x26c4363872b0ee2 0x8a419286d10db2 0x9943fb87930fe2)) (q (w 0x1dcc30987ee8ee7 0x201c3f687e3100a 0xdc60ce87c306e2 0xe444e842d1145) (w 0xcb436a866f01ce 0x2a3404d82290286 0x22b445787eb1022 0xdc60ce87c306e2)))) (q (q (q (w 0x2034478842d10c9 0x21c43f388550f6e 0x6743e1837110de 0x12a41b983fe86e3) (w 0x10a441f884708d2 0x1cac0738845085a 0x1b5436c89a10cde 0x26c0a18af70da6)) (q (w 0x184c41c47738fca 0x202c428884f0ee6 0x6763e1819d06e2 0xa4a1b8c0391591) (w 0x23f4498877388c2 0xedc19a87728f5f 0x1ebc23484a907fe 0x39c070802f0066))) (q (q (w 0x268430887af8136 0x26c436c872b0da6 0x1b5433782650da2 0xfea3dbc14315ee) (w 0xe1c537834307c2 0x39c070802b017a 0x25cc49387ef86ce 0x2b0c56d87b712ae)) (q (w 0x1b544d889a10cde 0x50c57b86d10da6 0x22dc40c82650136 0x1ede3e1890f0fe6) (w 0x2b6c3d7843b11dd 0x2684337872b0136 0x1b4c36a86d91362 0x9940a18af70da2))))) (q (q (q (q (w 0x1fcc3e188b71032 0x28aa3d7c7b7121e 0x1e523b9c2650ee6 0x1e843d687990ede) (w 0x67614787c3033a 0x44a3b7c2290649 0x1b4404586c713e6 0x5442e583250f7e)) (q (w 0x218c49f894b0452 0x1b24369479984ca 0x1ede114832505a6 0x20de1a0833f0839) (w 0x5440798b6f0f7d 0x20dc432894d0f6e 0x28ac56180bd11e6 0x1efe2e5826505fe))) (q (q (w 0x21b441bc15115c1 0x160a41cc76f10ce 0x8a41e784fb0a1e 0x2594494897b0be2) (w 0xbfc3df8ad310e6 0x1b5c38386d11362 0xf5424847bf9072 0x158c019814d00fa)) (q (w 0x19e438482df0e3a 0x45407d804d0cfa 0x2a6c079844b03c2 0x172c08282290f6e) (w 0x2b1443540f3877a 0x64c0cb80f310ca 0x17e42fd80c10186 0x172c51587790526)))) (q (q (q (w 0x1062384c2651586 0x22c08989e5153e 0x25d40a883670fde 0x1c244a5895912ca) (w 0x26843378ac30f7e 0x1b5c4d886c713de 0x20e436886d30daa 0x1efe17f828f04ca)) (q (w 0x2b6c1bd83f50951 0xfd601c84fb079e 0x1fbe14987751181 0x17e446085511561) (w 0xfd445c87ef0b1a 0x1cac0b288c70b4e 0x1cf44f7866f0dda 0x1b4436a86d91362))) (q (q (w 0x232411481510656 0x215c45f88c3119e 0x21be562887e8fdf 0xfd4442888b0326) (w 0x1bb439589b70526 0x1b640a889b10cde 0x221c44686d10daa 0x1efc41c88531106)) (q (w 0x181c30787ef04ca 0x290406247bf8c22 0x48c246808901f6 0x172c51585fb0f6e) (w 0x18443fe86071012 0x1ede36889b113de 0x1fb41148265064a 0x1f4a3f6c1050fce))))))) (q (q (q (q (q (q (w 0x2b0c3f7c8f309c6 0x99419286d11362 0xa43d087ad0452 0x1eb63f687bf004e) (w 0x17e43dfc55109bd 0x30406180f28fdb 0x28ac3bc85f90bf6 0x1dc41328ac30b96)) (q (w 0x5441fa892881e7 0x25644b2897b085a 0x5441fa47fd9296 0x1e64433886d10e7) (w 0x1ff438480f310be 0x27bc33786ed0e56 0x1b5c36c89b10d8e 0x183c41c86d10daa))) (q (q (w 0x2232079c6110c0e 0x5441fa87098c1e 0x10b4214887f110e 0x19bc376872b110a) (w 0x220c3b786d50db2 0x1eb407982ff10a6 0x1f9c3db876e81e7 0x22dc082826501e6)) (q (w 0x1a8c0f240f3833a 0x1e66282819d800a 0x17e4060805b032a 0x28ac3b982931536) (w 0x1b444d886c713de 0x207c4a58af70b96 0x9943e088f51256 0x122c1b0841880b7)))) (q (q (q (w 0x27bc37685fb1592 0x246436886d50072 0x54411b8ac50656 0x24fc4a2893d1286) (w 0x1f2c226894c8f5b 0x1d9a226c8f30c22 0x248c1b0803909f2 0x25c44b48ac50832)) (q (w 0xa41a0476792a6 0x288a3dbc4190836 0x160c55388398796 0x1edc47c894f09ee) (w 0x15143b382370aaa 0x1d9e1de88f30a1e 0x106c3dbc4df12a1 0x12343b385f10b3a))) (q (q (w 0x17ec2a8848b089a 0x27bc37687070bf2 0x183c36886d50dae 0x110c248444d91e6) (w 0x27bc4d085fb07fe 0x1c841bb86e90dd6 0x1dcc16f83b90696 0xe427d814d01ae)) (q (w 0x2b1411b891d0656 0x24c44a6895d12be 0x1de42e58ac311fa 0x65c0c98a2b0186) (w 0xdda374c2650526 0x39c1a586710dde 0x1184562809f1246 0x24dc484895312e2))))) (q (q (q (q (w 0x8dc0de81bb0772 0x1ba40a8832b046a 0x64c0cb87ad089a 0xa4c3bc80bd0186) (w 0x183c30885cb1456 0x2c520ddc2651586 0x154449483c706ce 0x13dc2be83f50b06)) (q (w 0x1a6437687070e56 0x1b5c36c896f0cde 0xcac28785450daa 0x2b4c0a882370be2) (w 0x25644b2897512f6 0x2b0c47981bb1296 0x183c303861104ca 0x24fc41b89448377))) (q (q (w 0x13dc1aa83fe837b 0x7040e1803901ba 0x794000819502d2 0xe34221844b05ae) (w 0x1a8c390849104ca 0x18e403082df0dbe 0x1554195813b029a 0x1f244af82370ab6)) (q (w 0x242a000c3bd0b96 0x40a8832b046e 0x62e585f90bf6 0x44b2883712f5) (w 0x18f4368878b037a 0x26c435f86c91342 0x28aa000c6bd0d82 0x40dd438d817a)))) (q (q (q (w 0x181c308830103da 0x137c4b840018c1e 0x278421687b68377 0x17e42a881bb07ea) (w 0x27bc33786ed0e56 0x64c36886d50db2 0x2b0c3fe85cb0526 0x1bb433787c304ca)) (q (w 0xcac36c872b0daa 0x23dc0a8890b046e 0x8dc19586d11362 0x16e447b81511216) (w 0x183c30386110002 0x3cc3d788b70fe6 0x3ce37786708003 0x141403087550ac5))) (q (q (w 0x172c2fc82d70412 0x8dc27d8afc889b 0x1643b945b98072 0x17fc26e46178c2e) (w 0x148457645ff8832 0x28ac06086168ce3 0x600080068c2f 0xc9c0a886e912c9)) (q (w 0x1abc4c889b10da6 0x1ba612e80a104f6 0x112c07d86a103c9 0x30c0cb81950a0a) (w 0xb4c2fd85f90182 0x27bc515874b1536 0x172c36889b10d8e 0x183c374894b037a)))))) (q (q (q (q (q (w 0x97408286110c0e 0x20a20dec7f303da 0x2bdc19282370c1e 0x9ea350c9910da6) (w 0x181c02d46e98142 0x207c04c82770302 0x1fcc0de86a10dd2 0x273202dc25d03da)) (q (w 0x1f9c3b786d31322 0x8dc307886c837b 0x2644369876f064a 0x185c303894a8d43) (w 0x1b1c4f78099013a 0x5ec36882771362 0x23d449588630ede 0x6f435086e90f82))) (q (q (w 0x16e45b825d00b6 0x5444bc861912c5 0x1b4c1928327046e 0x233405089c31322) (w 0x402d8949100e 0x15445af4001921e 0x17e202dc5f90e96 0x156c14981bd93be)) (q (w 0x3cc0734277832e 0x167e2cf828a8c2f 0x23aa350c61311a5 0xfe23aac6130c0e) (w 0x13c0fb476787ca 0x4350422b8456 0xe427d81ca8003 0xcc0a780e68f5b)))) (q (q (q (w 0x12342478a228f5f 0x19f40f28b6c8f6f 0x1ff603082df0d46 0x2b8a000c001121d) (w 0x136a41bc4f90692 0x1bb43ae48bb895a 0x66c27688ba917f 0x600080069177)) (q (w 0x16f2465c5570bf1 0xd841ba48eb885a 0x154426384dd0686 0x1c1c2c185810a1e) (w 0xd042d146ef8dde 0x9bc2d5859711e3 0x104c2f485a28b2f 0x12a2209c5bd0b2e))) (q (q (w 0x1eda2cbc7630e56 0x232a2f4c3d10792 0x172c47dc32513b6 0x143c2a8857c9207) (w 0x116423286fe920f 0x14841e78a4a9273 0x2bac2714959845a 0x254054899a92df)) (q (w 0x137410c81ac92eb 0x26b61b38a45035b 0x138a4dbc3430981 0xf1c58a49e18326) (w 0x27962be85830aa2 0x137427182190ad5 0x22744d688a28433 0x1cac46583f51152))))) (q (q (q (q (w 0x1b644f7866f0dda 0x172c19586d10daa 0x184445288b102a2 0x27aa1fac2370c0e) (w 0xe6c2b549f3855a 0x291426e80270356 0x16e444341ab86ce 0x13241a185ed13e6)) (q (w 0x18440d588ef099a 0x138251bc60f0c0e 0x33c20a831d0436 0x70c0c982a50542) (w 0x16f419586d50d32 0xab4137815109ee 0x8dc43f891d123e 0x1b5434c896e948b))) (q (q (w 0x22240a884f70656 0x23ac1b382ad110e 0x54447b496f846e 0x2a36308832b1497) (w 0x13ec0e5863d0dae 0x2912564c2370072 0x18443098ac912de 0x217a4b7ca370c0e)) (q (w 0xab4137817f14e2 0x1072522c87f123e 0x2b462ce84e3053a 0xc04407809b1485) (w 0x143c25d8ad10be2 0x268434c870713ca 0x214c36986d50dae 0x54427b817f0656)))) (q (q (q (w 0xd9c15688871112 0x8dc30888eb085a 0x19bc43949e5946e 0x1b6439586d50dda) (w 0x5fc538886690e7 0x221c4ad82ad04de 0x21cc4f28a449487 0x25bc5218151065a)) (q (w 0x25be11b8611146e 0x172c2fc89db1519 0x248449489e58aae 0x222a494c2370c0e) (w 0x8dc303889313ca 0x27962e588ca9127 0x21cc4f7896512ba 0x181c3088a8d0da2))) (q (q (w 0xbfc4134a37846e 0x2ba4045809b050e 0x174c1434a4392ba 0x2594574808b0136) (w 0xa9405e8a4313ca 0x19bc34c81c30326 0x2a3436886d513de 0xab411b86070c22)) (q (w 0x24a22e9c89304de 0x224c1568a3711d6 0xab42de489392de 0x1106220887f1253) (w 0x131c1be8a5909b9 0xffa4b2c5cb0bda 0x2594417809b15aa 0x17b417f84c70686))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c4f789a113e6 0x18442de8a8d0da2 0x110444282ad0c0e 0x64c50f44418c22) (w 0x1f1c4a784f70386 0x2a3436a869904de 0x110411b8885055a 0x110611b88931592)) (q (w 0x20be4a7817f10c9 0x27cc53885ed0992 0x9bc156844112cb 0x2542220c893110a) (w 0x6ba2e9c5d309e2 0x25942e9496f842e 0x2214156826f0882 0xfd63f983f51126))) (q (q (w 0x22c40a889fd13c9 0x169c2d588a9114a 0x18443f9823707ea 0x236420943f58c0e) (w 0x16ac156826f0f62 0x11a41fc44138c26 0x104c46e44418136 0x1cac3b144138c26)) (q (w 0x11a42cb85808ba7 0x216440a822d028a 0xf3c4f98a7105fe 0x237c2d588eb11aa) (w 0x155c278826f055a 0x165e3aa861311c6 0x33e06783c3082d 0xa923b1ca4f0af9)))) (q (q (q (w 0x165c46e489392de 0xfd444b88790826 0xfd630980010fe6 0x22e4209c8730659) (w 0xab411b85ab11d6 0x184445988c302a2 0x225443b88c10c26 0xfd600087f307ea)) (q (w 0x165e15685ab11d5 0xfd630783f51215 0x104e11b81510825 0x21ce0a881431045) (w 0xa9404580bd01c5 0x9bc0e481930512 0x21e60bf84be90ef 0x2b7a46cc51f0b05))) (q (q (w 0x1baa4b2c66d1342 0x2594582496f949a 0x1c024b2c09b08d2 0x12fa4fec3d90c4a) (w 0xc9250fc4ad09da 0x270c4c88a378da6 0x291657989d49487 0xe2c46383c70619)) (q (w 0x1c1c5718343158a 0x1ad40c9863f134a 0x13dc13e8b550d6e 0x60c53388b9085a) (w 0x8dc0a88a450056 0x123c06348b98142 0x27bc33785fb15d2 0x199c19586d10daa))))) (q (q (q (q (w 0x163413082630c5a 0x284522802f1172 0x54445a87ab046e 0x22d60bd8a0a8f57) (w 0x28e4462485790ae 0x8dc0a888570f56 0x27bc2fe47ab8142 0x1eac46048578da2)) (q (w 0x8dc52188c3119e 0x1eae30386110142 0x155c2c084a10bed 0x1c1c35789ef09e2) (w 0xf3c37748b98d6a 0x238c0d588d509f6 0x22e62d586b51172 0x22e45658a3910b1))) (q (q (w 0x237c30786070c26 0x238a45cc7550b96 0x23540d588c19196 0x275c357803913de) (w 0x22e451c88591596 0x172c309860f0c0e 0x237412f85ab0eaa 0xc3447141ab8c26)) (q (w 0xe1c1c58367078e 0xd0c46a88dd085a 0x2754571802b0072 0x18fc31e89a50e0e) (w 0x13dc13e86b70d6a 0x2840d588e10306 0x6ae12f87550c26 0x2042f88549077d)))) (q (q (q (w 0xd9c1c38ad10702 0x184421685bd1182 0x16ac3aa85cb0c1e 0x97c13e86af13de) (w 0xc0446e861311aa 0x2b8c40a83430692 0x18fc39589a5160e 0x13dc13e86b70d6a)) (q (w 0x28451c88e10306 0x8b442c825f11be 0x10720d5c6130356 0x6ac45940cf819e) (w 0x6ae30987ab112e 0x544186ca3d064d 0x2324472895f1386 0x184c308860f0356))) (q (q (w 0x1a6c0e541ab8142 0x7400d80e2877f 0x18f618689c281c7 0x164c56b469b8142) (w 0x1ce435c863f04fa 0xfd23aac4c10e76 0x600087f30356 0x25020d5c65306a5)) (q (w 0x1f0a1fac8631472 0x280c2be40018002 0x1eae5af81c28ca7 0x21662aa85110af9) (w 0x22e62c084a10bf9 0x23061f1845907f1 0x12fa461c0bd01c1 0x17da462c511095e)))))) (q (q (q (q (q (w 0x448748c78aae 0x232621d85bc8003 0xc9a467c08b0511 0x400348df93b6) (w 0x684349867c8003 0x82c0b5844b01f6 0x17ec2fc80c10186 0xa4c54d82d313ca)) (q (w 0x26c436389ef1456 0x172c13283270da2 0xe0404080468343 0x1aec5744047870e) (w 0x441e40819456 0x1a4e2ad85f88003 0x2d4c12848e18b96 0x17ea4eac1750962))) (q (q (w 0x29662e58a43891e 0xcc11c83d50c99 0xce419d825094cf 0xef41dd85f694e3) (w 0x2b2608e85fa951b 0x299a554caa9018d 0x5341954a67829e 0x2b462a285f09597)) (q (w 0xc9a569c2230649 0x16cc4d64ad58276 0xce419a83fa935b 0xedc1dd84a695c7) (w 0x2bae111832a95cb 0x2032576c54512d1 0xc92579c2fd05fe 0x2bf636d8af5846e)))) (q (q (q (w 0x2c161d183a107fd 0x2c1e00e801b01c9 0x129258ac151064d 0x99444c4b2188b2) (w 0x240e44b2994e2 0x52c19340098386 0x5260a484a896ab 0x1be25acc175097d)) (q (w 0x14dc4344b5f8ed2 0x14fc576453790da 0x1eae2a887aa8a7f 0x17ea576c551061d) (w 0x1c6423d4b6f8916 0x9b6136862a88f7 0x18cc1f2808f07f5 0x147c28884bb0dfe))) (q (q (w 0x68e0d181c88e33 0x7225bac50503c9 0x21c25bdc1cb02ce 0x2ac44ab4b7d9392) (w 0xbc0c281ca9563 0x2e060a6863096ff 0x2e0e14984610529 0x5c60b881950385)) (q (w 0x5c4315802f02f9 0x5f6118883082e3 0x2e160718ae31445 0xf5a5acc4b116b1) (w 0x1de43d343d78e02 0xce419a83f6970f 0xedc1dd84a29713 0x11c429185de9717))))) (q (q (q (q (w 0x9440b782d6971b 0x2e3e01c837882df 0x11e25c8c11f05a5 0x2d9c12144798df6) (w 0xbec43346fb8662 0xbec4364b939046 0x157c2fc4b959052 0x14c41c8874c972f)) (q (w 0x14c61328ac28723 0x288a136c26d05a1 0x12c431546938d26 0x30c14a474d8df2) (w 0x14145b64b9984ca 0x2e6e25784bc96db 0xb4a5cec2070ded 0x17144e841198232))) (q (q (w 0x46608c8326973f 0x48e08d81230949 0xfea5d0c4af10f1 0x8a455b4ba387ca) (w 0x24741b3894c974b 0x2ea636d876e974f 0x2eae3be871107ed 0x2a52518ca310ef9)) (q (w 0x2a562e28151046e 0x99456189df13c9 0x2ebe23389be975b 0x177c1bd86ed0ef9) (w 0xe41a48467079e 0x2a525d8c51d09ee 0x140c1284a9588ce 0xf540a78a7e8a07)))) (q (q (q (w 0x278e11b89e294ff 0xa225d9c2fb13e5 0x28c42ef4bb584de 0x16ac4944a3188ce) (w 0x2ede2d488ea9253 0x24a25dcca030b01 0x8b41274bbb8876 0x2eac2f14bbd8a4a)) (q (w 0x1bfa5d5c3e308be 0xb4c28080fb0cfe 0xb4c0448bbf85a2 0x2f0e5c989f29783) (w 0x2f1625e858f07ed 0x138a5e3c34909f2 0x21e20d6c5a7035a 0x271453548798a56))) (q (q (w 0x18ca5e5cb711793 0x2d4c37f89d5030a 0x14a428b859307ca 0x2b7c5e38bab07ee) (w 0x1c443bb834909f2 0x119c2f1877d0e6a 0x23041a28a2293ab 0x22c51048c187fe)) (q (w 0x9e25e6c0e716a7 0x60c5e7c5e1138a 0x28142bd4bd18a3a 0x1dfc2f04bd38bc2) (w 0x21e42958bd5934a 0x2f66337872897af 0x2f6e5528a050af9 0x2f762fb8a030af5))))))) (q (q (q (q (q (q (w 0x162425e896f06f5 0xe428e8bb10692 0xbdc409496f879e 0x286650c85e69027) (w 0x2ec613382690c4d 0x5fc11685211571 0x146628c8ba09573 0x39a5d0c58d0bf1)) (q (w 0x102204bc02f012e 0x195c1b14bdf86ba 0x66626c84d70332 0x9f232bc1830ea9) (w 0x195c2c8858f14f2 0x9cc53e46578306 0x26444d08a9c8eab 0x9c4174828494fb))) (q (q (w 0x2f8e0c6827c97c3 0x13120f5c21303d5 0xd2427c8adf14b6 0x189c371836294b7) (w 0x2f9e1608be097cb 0x2fa62d4842713b1 0x2ad25f5c9bd0bc1 0x1b5a55ac2310a4a)) (q (w 0x2fbe2c18bed8e0e 0x5444eb4bf18652 0x2fce09f832693af 0x22ba344c6890ef9) (w 0xf7244ac8950b8a 0x2caa5fac0bd0916 0x26bc0e44b2b867a 0x281e50384c8935f)))) (q (q (q (w 0xd7620583b106b9 0x160a1d8c2370f59 0x168a2e9c4a90ba6 0x67c3874bf787d2) (w 0xe456c80e697f3 0x174a5fdc151046e 0x174e23483cf0296 0x2ff611b8b0b0649)) (q (w 0x195a5ffc2510d5d 0x2843b546578142 0x300e0a8832a9803 0x15f2602c25d138d) (w 0x28f413d4c078a42 0x52c053832d1813 0xf3c27d85809817 0x303e50a832a981b))) (q (q (w 0x25d622c846512e9 0x2b7250fc183143d 0x163c2614c118132 0x20e61ea88389827) (w 0x106260ac5c90bed 0xd1c1ba4c17817a 0x288a60cc7b70772 0xfa42044c1b8b92)) (q (w 0x306e2e38c1a983b 0x156c1138bb90bf9 0xcac5f6857e9773 0x308617f8286983f) (w 0x14e31c864b00a5 0x129a299c5330431 0x162426b464b942a 0x4cc0684c239196))))) (q (q (q (q (w 0xfa420e8be901a3 0x17f45018c0c984b 0x30266048b149407 0x34620e80d1082d) (w 0x129a512ca250ea1 0x27045524c27879e 0x30ae1618aee9853 0x2de2616c0b51655)) (q (w 0x155c5874b7989d2 0x283c2514b0f89d2 0x180c1514c2f8bbe 0x33457884190b42) (w 0x30c621e85bc8c07 0x93a619c9bb1549 0x16f261ac51d09ea 0x86c18e4c37884e))) (q (q (w 0x13bc547421b8c02 0x2b3c072431d879e 0x27bc5a04601864e 0x284650885e2951f) (w 0x2dce1408b7304f5 0x30e62ad85551445 0x178261dc4370b79 0x1db45118c3d8b82)) (q (w 0x144c61e4c3f844e 0x13dc0c181c28a27 0x131454b8bd4987b 0xd2432b4c418306) (w 0x1ba42c589d28caf 0x274e0508a910bc6 0x1df435c871114a5 0x274e05089d30f06)))) (q (q (q (w 0x2aaa3d9c7b301cd 0x9ea555c51d0306 0x18c43138769011a 0x2743b44c438c9e) (w 0x311e1408279188b 0x312604584570815 0x2640a18b110501 0x155c11b8a289623)) (q (w 0x54c1964a2997fa 0x2a5c4ea4c4b846a 0x275627c81830692 0x2d0254bc6db0649) (w 0x1e2c626c5e3093e 0x16fc35e86bf1376 0x27bc3be8c4c989f 0x6d413c86af132e))) (q (q (w 0x16fc12e8c4f0526 0xa4c0da8278989b 0xeac22d86f8989f 0x178a628c5e30bc2) (w 0x315622d8c538b86 0x1d2a62bc9ef1195 0x13740c98551037a 0x313c19241bd89c6)) (q (w 0x97436d86b90d8a 0x15742218390989f 0x2d0460289cd0756 0x26442f085e30bf2) (w 0x313c35e87830f22 0x16fc12e874b17fa 0x1e0c2f14c598336 0x155c3294c5b989e)))))) (q (q (q (q (q (w 0x2cb450d46539196 0xdea596c2fb016e 0x288a45fc583117e 0x27c3134c5d88be) (w 0x169c2714c5f811e 0x286e05b8a1a98c3 0xf0a631c0bd07b9 0x16a40684c65889e)) (q (w 0x1292633c3e9084e 0x193a634c5fb144e 0x119c2524c6b9762 0xd9c2ff4c6d82a2) (w 0x31c61f480d098df 0x23aa4c6c2bd1319 0x31242f148eb8b4e 0x6544d54c4984f6))) (q (q (w 0x148c3b64c73832e 0x16a461b476d8476 0x119c5348b1e98eb 0x16f2534c9bb1342) (w 0x1cdc5524c778852 0x194e274865298f3 0x31ee2e0851b0bc1 0x31f61f484270815)) (q (w 0x9ea63fc6d1064d 0x36e06c80db061a 0x160a186c6d11629 0x1312640c07500ee) (w 0x5e43154c838306 0x246048827a990b 0x5e40c687690c4e 0x3c409380ec990f)))) (q (q (q (w 0x188c36f8352824f 0x118e2318c528c47 0x128a3a6c4af0e99 0xf8c1fd4c53879e) (w 0x12f238cc4bb0e32 0x17821fdc3fb0b1e 0x9f2644c5c10a2e 0x322e0c18263011a)) (q (w 0xa7a646c2fb0dcd 0x281c10c429f854e 0xcfc4ee42a78b4e 0x323e2df8b38940f) (w 0x74a508c46f1421 0x195a03fc1cf00fe 0x2acc2f1465789f2 0x39a559c2651586))) (q (q (w 0x34a648c09d0062 0x54456d40d38256 0x20e42ba85068257 0xce419a83fc9927) (w 0x12b427484d8992b 0x325e2ab87770e7a 0xa3264cc2fb10b9 0x325c2ef4c9b85f6)) (q (w 0x327e307890a993b 0x234c650c61b1215 0x183430d897a9947 0x14742df8c9c994b) (w 0x12b427484be993b 0x32a6521864e994f 0x1022655c51d194d 0x14a437f4cad867a))))) (q (q (q (q (w 0x183c4744caf8a2e 0x184c4bc4cb191ca 0x32aa658ccb10c36 0x21aa63cc51d18f2) (w 0x218a471c8e30462 0x2512659c8db0462 0x25ea65ac9490c1e 0x257a4bdc9790c0e)) (q (w 0x27ca65bc9630c1e 0x27cc4524cb985d6 0x143c28e8aa09977 0x11d438a83f89543) (w 0x182c47b47158136 0x32fe1388288997b 0x218a660c2fb167d 0x14743294bb39766))) (q (q (w 0x15842fc46538b7e 0x281650285de9987 0xa8415281310435 0x2a92098c1a909be) (w 0x6a4152421b8a4a 0x14745ea8caa998b 0x3326304890a998f 0x11bc2548a0f0bcd)) (q (w 0x9c1524a0f828a 0xd742064ccb804a 0x12f439b85e686bb 0x1034205834308ae) (w 0x26844dd8b4e999b 0x283e1e78a0e969f 0x2fc60a883cf17e1 0x74a2fbc5bf0bed)))) (q (q (q (w 0xd344cd4ccf8092 0x26645524cd1868e 0x33566448c5099a7 0x335e1e881530951) (w 0x33660d485ab09bd 0x22da667c07f199d 0xfbc2e64cdb84e2 0x337e54089e499bb)) (q (w 0x11a4506809b15cd 0x14846534a0d828a 0x16ac5034ae78312 0x69418a82a099c3) (w 0x2d9c035431584e6 0xa41b4406b84a6 0x338e01383ac86d3 0x306238cc1790e31))) (q (q (w 0x12a42aa855b029e 0x1bb4383872b0af6 0x1df43bf8781091e 0x16fc28e85df185e) (w 0x15f260cc4f5079e 0x34a110c5210442 0x9cc1504c2f8b6e 0x114c1e14ce58612)) (q (w 0xfa44aa4135826a 0x14746204453928e 0x339e23389d29883 0x24522bcc5791925) (w 0x63426045a58b4a 0x2b3c0704c93869a 0x2ace2e28ab299d3 0xdd259bcb370e95)))))))) (q (q (q (q (q (q (q (w 0xa22675c3cf09de 0x2872676c59b0582 0x1b142ca4a1d8116 0xcc0178c6a99df) (w 0xdae014836a98d7 0xf021b6c02906d9 0x14fc29b43c18052 0x14fe05887f28a6f)) (q (w 0xee2678c0b70f85 0x169c46443b98042 0x13962d384e49193 0x2aba578c5b715e1) (w 0x13ac2e84aaf8592 0x2eae2e18baa8ba3 0x33a2ffc5b30bfd 0x6cc00040cf8b6e))) (q (q (w 0x16b62d68c6e99e7 0x2aaa311c3350c45 0x29445234aab89e2 0x1ede1dd87b6948f) (w 0x20e2528c01f18e5 0xef461c4839876e 0x17a61dd85e89873 0x31aa637c33519a1)) (q (w 0x13ec4ac4c6b8036 0x30962d48c2492b3 0x15e2460cc951181 0x2a343494579876e) (w 0x30fe11d8c3e8d27 0x153a32ac3bb0ca9 0x13822a5c54b072e 0x22da2a7c0270052)))) (q (q (q (w 0x16d45034c738bae 0x25be27a896e940f 0x226a4acc17f12b1 0x29c432a4c9584de) (w 0x39435d82988cab 0x33d654c8ac299a3 0x1d143a086c50f16 0x12b40cd84ed09b6)) (q (w 0x2d265a481548e83 0x33de0c081730c55 0xc9a618c5ab1861 0x311466a4cf99402) (w 0x26444dd828104f2 0x14a422d8a2299f7 0x16fc6448aa50bc6 0x14a423585e699fb))) (q (q (w 0x34062ed83ea99ff 0x2a3e58a8a8f0da1 0x340e17582710dcd 0x2c62285c50b16d5) (w 0x9c41454b6b9342 0x341e66d828a9a0b 0x34260a7803301c9 0x1aa6295817f0d51)) (q (w 0x31425efc3e917bd 0x119c5e54d0b8c56 0x25661a489589797 0x1eda686c5570ec5) (w 0x1d9a112c239044a 0x1c6413e4767811e 0x1da238cc0a117c6 0xe5c1ce40a38146))))) (q (q (q (q (w 0x343e1388286873b 0x26444dd8a9104f5 0xde01b8b309a23 0x22c6458860b1149) (w 0x344e1928a3d1809 0x3456218843f06d1 0x345e04c81431415 0x131268ccad319f9)) (q (w 0x13e44914d1b8a3a 0x13ec48f4d1d92d2 0x212a68ecd1d09ee 0x347e424884d09d2) (w 0x348627684f712e1 0x34844b384f112d1 0x232c4454d1f9a3e 0x13d44244d21911a))) (q (q (w 0x257a691c56d1a3a 0x20ca692c847046e 0x22aa693c88d046e 0xf7c26f4d2998b2) (w 0x21345b1888c9a57 0xf5e31283d696c7 0x1b543ae88b90655 0x16ac15c8ac69173)) (q (w 0x1d445a185fa958f 0x287a696c9b113de 0x1d42697c4f71a1a 0x3392698c9b1017a) (w 0x12fa699c5ab0566 0x34d63be85910e6a 0x1df435c87111631 0x28423385df0f06)))) (q (q (q (w 0x34de3c485f89633 0x2aea69cc43b0715 0x1ad44cb89a50efa 0x268452683fa9a77) (w 0x34fe51e89a29a7b 0x22344018ce712bd 0x34346534d41928a 0xc944de8a6c9a1b)) (q (w 0x35162338a189a87 0x351e21d842906d1 0x352663a8c3b06d1 0x148457384e90ec5) (w 0x2b9c0c489a68ec7 0x1d8e1188762934f 0x18de27a83cf0c6d 0x20626a5c2bd0509))) (q (q (w 0x26f45524117822e 0x73a6a7c3251a9b 0xaac4f54d51856e 0x87c117864e9aa7) (w 0x60c0e34d558dba 0x356652685d09aaf 0xa626adc2291a9d 0xbb41434d5d8336)) (q (w 0x358605988189abf 0x358e319851f0dfd 0x33da6b2cbed0b01 0x2a4c2ef4d67811a) (w 0xd2428e83f71ad3 0x22e63c588b89ad7 0x35b611b8c0f184d 0xa026b7c5d50be1)))))) (q (q (q (q (q (w 0x41408140a38146 0x35c628781f48207 0x30be1508c2f053d 0x179a6b9c5250bc1) (w 0x59c4d54d758a46 0x12602481cc9357 0x736118852517b5 0x16002868f031d)) (q (w 0xcb20a4c3d50291 0x1a3e0a9818f8476 0x89c288851f0f6d 0x35941954d778476) (w 0x1744527857a9acb 0x35ee15b89fa9af3 0x35f62d382c913e1 0x25226bfc34915ad))) (q (q (w 0x20626c0c95718fa 0xe8c2534d838906 0xd9c5f443a3894a 0x255c4b98949124e) (w 0x361e33e80fa9b0b 0x32b26c4c27313cd 0x13226c5c0cf089e 0x195c4a24d8d8bd6)) (q (w 0x258c21489569b1f 0x2846c04d9192fa 0xd9c1534d818116 0x36561658b3c9b27) (w 0x30726cbc9c910cd 0x29040634d99867a 0x12fa063c08901f6 0x363c4914a4189ee)))) (q (q (q (w 0x26ec6244d8f92d2 0xa742714d9b8d72 0x16142644d9d9412 0x260e21289829b3f) (w 0x36726d0c3611411 0x1acc13c4d9d86ce 0x368e15b8c3a8d67 0x31d26d2c2f11add)) (q (w 0x35a458f4da7856e 0x36a66a484e29ad3 0x309a6d5c9a50979 0x2ba26d6c0e11686) (w 0x5e40c84daf8142 0x181c48a4db19912 0x36d61cf88f09b67 0x36de396833f0359))) (q (q (w 0x24526dcc1ad0e59 0x26a413c4dbb8bae 0xc2e391830a9353 0x9121f6c72307d9) (w 0x1c8c53d42458e46 0x94e391825294f7 0x1bea121c7230485 0x1c8c03546fb8e46)) (q (w 0x91e391824680d7 0x1204391c3e91305 0x54432583269307 0x36f61188c028c97) (w 0x36fe303860b12c5 0x2c066df8b0112fd 0x36a26dfc4350b79 0x1d0a6d4c72d0352))))) (q (q (q (q (w 0x2edc2e64dc198ea 0x94013829e9b87 0x94014841c9b8b 0x35a62338d689b8f) (w 0x168a6e4c4830171 0x10326e5c5d704e6 0x9e24c1c9830172 0x9cc5424dcd9a76)) (q (w 0xd641cf833c950b 0x373e1ec84a286b3 0x27626e8c3590999 0xb726e9c423067e) (w 0x9cc1544dd585e6 0xdf42074dd7862e 0x47c063437d8816 0x103e1ab8982818f))) (q (q (w 0x138a4c1c43d1679 0x10f46bd4dd99a2a 0x377616485bc9bb7 0x1032606c2371819) (w 0xfa46e38ddf867a 0x10c415c86029bc3 0x378e5db87f48c07 0x257a606c5511819)) (q (w 0x2bba6f2c6090c16 0x89c1924de78592 0x37ae06687549bd3 0x12926f6cb230bc1) (w 0x79c0d74def88ae 0x37ce05b8a869be3 0x2d525c8cb911781 0x10c44874bc18da2)))) (q (q (q (w 0x2ab451e876e9beb 0x37e617788b69bef 0x2c5a6fbc17b1bed 0x29c2df841f0b26) (w 0x22d611488b4962f 0x23c26fdc5bf1421 0x28f45564dfd8baa 0x37ea700caf51bff)) (q (w 0x16d46ec4dfb8296 0x10c43a14dd98352 0x1292702c90f1c07 0x2d8456f4e07827e) (w 0x2d861a48a4d1342 0x20dc25784b112e9 0x26840c184c116c2 0x18c241bc349149a))) (q (q (w 0x28c13c497595d6 0xe8c22c86dc8147 0xbc456843a3894a 0x2bae67b80a295a3) (w 0x382609c81470c61 0x2be2056c0850159 0x8a41964e0b8e56 0x28460a58a109c1b)) (q (w 0x21920d7c213035d 0x6bc15042138ede 0x294a707c27305b6 0x22da529c9911342) (w 0x2ffc5564e118c7a 0x2c5e23a8b1697ff 0x12cc2ae865b1a6d 0x384e05a87c29a6f))))))) (q (q (q (q (q (q (w 0x17ea70ac2eb0519 0x17d426c4e178b96 0x15743db44d98b12 0x1d222fac5f91986) (w 0x87c5a447498682 0x3866193832500f2 0x2bc26ffcdff064d 0x1b4a70dc5a1067e)) (q (w 0x12345904e1d94a6 0x203464788709643 0x2b4c70483269c3f 0x2bac13180909c43) (w 0xb72575ce210123 0xfa44f34135826a 0xba44384e2184e6 0x5ec53a876e9c47))) (q (q (w 0x1b6c35c8aea9c4b 0x389e647878315d7 0x16f2714c2371205 0x243c2d582b91c0a) (w 0x38b63b48cd49c57 0x27bc4c88a9904f1 0x38be19386d10da6 0x38c64a88e2912a5)) (q (w 0x3802719c2f110a5 0x209271ac9530306 0x24cc3e689011c4e 0x12b45eb4e3792da) (w 0x25444a788651c73 0x255c2df8957108a 0x16342c489a89c77 0x2ffe12f8bfe9353)))) (q (q (q (w 0x1d8a076c02301d9 0x37ec44847638aae 0x16ac4f84dfb901e 0x38fe0c482809c7b) (w 0x38f25ffc5c517fd 0xbf41454e3d8572 0x26c44f78cf49c83 0x1fb60c987ec99eb)) (q (w 0x36ae38985891b55 0x29224f3c27113cd 0x198c05547ed8fda 0x5d40c283e50c5a) (w 0x26845b08adf07ee 0x2e3461c46638692 0x119c62d4adf8b7e 0x2c470a4b618b7e))) (q (q (w 0x357e1388d5e98b7 0x21945d4cba90f05 0x119c14682fb0bc6 0x390e49e89570b7e) (w 0xa62722ce2b1135 0x17e2723c01d003e 0x27045ae4b4d969a 0x392605389a29383)) (q (w 0x357a725c60f12a5 0xb0c4ff4d5f8586 0x9c44ff4e4d84e2 0x393e4d98a4893ff) (w 0x12a26fec2711bf9 0x168409a4e5180ee 0x4d65ad8a6f153e 0xa540c9858d0e3d))))) (q (q (q (q (w 0x6f238fc5b30532 0x2f438f4a9f86ce 0x394e1b38b5b0e3f 0x96c2d08b470529) (w 0x27bc4d88e52968f 0x39562cd8b469ca7 0x29c72bcd3f064d 0x2e865d082929cb3)) (q (w 0x385260bc361182d 0x16f270ac0b10586 0x397643a8e5b8586 0x155c35f878b0bf9) (w 0x183c4858db716ae 0x306a72fce2b121e 0x1bb42fd8375068a 0x314c392872913de))) (q (q (w 0x314e31a83cf1272 0x314a730c0b11abd 0x2ee42ab85550772 0xf3c501813f02a6) (w 0x59209fc4fb1ada 0x1e443c686c50dfa 0x21f20b2c5570bfa 0x243c72f83b99cc2)) (q (w 0x4fc4374a039c8a 0x8dc43d88811116 0x17ec57e8790827f 0xc04429486f8b96) (w 0xb0c1464bb985fe 0x1c2472fc0b118a7 0x1dbc4378c4f1772 0x172c2fd87910db6)))) (q (q (q (w 0x243c7228a03116e 0x13c435f88b890df 0x22e611b8b570aae 0x36da377c4fb0ddd) (w 0x22e645c890f1c56 0x327a501c3670359 0x67245cc90f1172 0x22e4722419d8112)) (q (w 0x13c426c88ca9173 0x1e2c36086fd0336 0x1bbc43f44d98d7e 0x22e41dc890e8ddf) (w 0x2cf4161887c8773 0x28ac05e841906d6 0xb0c4454db7916e 0x1dba730cbb7135a))) (q (q (w 0x1bbc4454a019402 0xcac5dc84a11cbe 0x1b044d886d10ede 0x8dc2458e611b6e) (w 0x1bbe45b8bad11e6 0x1b6c331849f0655 0xd241ba86f30dd6 0x21ec43f8889079e)) (q (w 0x2d6c2b68d1d046e 0x122c20c83611116 0x2c41618c209b6f 0x2d1c05e8db71843) (w 0x122c06a8e471456 0x23626dbcbad11e6 0x21ec4448a2309ee 0x12842aa8e5f0f46)))))) (q (q (q (q (q (w 0xcac2fc8bb902a6 0x1c1c368878b0ede 0x36dc36089b10d7e 0x123c24683bb0dde) (w 0x9942e58277046e 0x396c44244a1916e 0x22dc5d688f30942 0x2d1c61087088943)) (q (w 0x397c43e46ef8b52 0x26c4368876f1772 0xee42508e4b0dde 0x38ac437848b1172) (w 0x1f0c4878e451c0a 0x313c3c88b408773 0x2242377c0070943 0x385443e486f9cb6))) (q (q (w 0x119c55988b711b3 0x17ea559c5a910de 0x2d1e2e58a4913be 0x2d72331c4f90cc5) (w 0x119c5a087891376 0x38142d4886f175b 0x39141dc86ef121e 0x22dc70a88849773)) (q (w 0x21ba610c19b168e 0x2eb4437c9730b4e 0x38143778bb91842 0x1bbe1dc8e45121e) (w 0x261a5b0cb61000d 0x13c446584d913da 0x2ea42f149ed8aae 0x16f416189c910a6)))) (q (q (q (w 0xa6413480c4975b 0x1bfc0cb86690526 0xeec28b85290f6e 0x2f1a334c48f091a) (w 0x177c3be87110e6a 0x1af43938cd70cd2 0x198e23385bf0cc6 0x22243318a0310fd)) (q (w 0x3543d1887b1116 0x16a42df8467175a 0x21bc2d48e2b1cb6 0x18847028b611566) (w 0x2c41618e428cc7 0x1bbc5b08663110a 0x198e1dc8e45121e 0x2c4334c2c31935))) (q (q (w 0x1dbc4318c4f1106 0xda377c7910db6 0x158c3db89190ade 0x1b440cb83651ca6) (w 0xc9c59b86e50e9e 0x11ac24f8c510dba 0x1e0c5528b5d09fe 0x316462789430de6)) (q (w 0x16fc49588f50f82 0x24f4246848b1292 0x15be72d8882806f 0x17e449e85a9006e) (w 0x25242df86ef1682 0x243c70283b90cc6 0x163456140379c8a 0x203a1dcc4d913da))))) (q (q (q (q (w 0xdc40c44d99cb6 0x8dc54c8c0a806f 0x2bac3c8860f1156 0x198e44f88990f4e) (w 0x8dc2ab88570655 0x22aa3a7c14b0ddf 0x1d3e3a788578c1e 0xb0c3a78b3d1151)) (q (w 0x27da331c66310ea 0x389c43a88a30586 0x1e9c7028663115e 0x198e715889f1132) (w 0x1a0c33e80fd0211 0x98c0c086d30c5a 0x302c505832d04c2 0x18f430788ab046e))) (q (q (w 0x22643d3814b014e 0x16242fa40fd88d2 0xf2c39e89ef0332 0x359436883cf07aa) (w 0x155c11b848f0656 0x155441c84a88333 0x27bc39585f911c2 0x1e9c19486d10db2)) (q (w 0x37f445b85cb1132 0x21d430788ab046e 0x11a43d4814b01fa 0x389c72e40fd8b52) (w 0x228c2d480fd115e 0x2284331848d091e 0x38ac3d38899113e 0x3f601b890f1c0a)))) (q (q (q (w 0x302c71781b5166d 0x242a331c14b04ba 0x4fc442416582ca 0x172c0c988b71c9a) (w 0x391c54c85fb0526 0xcac36889b113de 0x4fe331814b046e 0x25c4341c2c31679)) (q (w 0x183c0b2813f111a 0x344c1fa413f8cc6 0x251411b856f139a 0x2a644a1860f0b4e) (w 0x1b4c4f78cf51322 0x4fe09f8b550da2 0x2f46ae89b11781 0x22dc7278b5482cb))) (q (q (w 0x59420c80291bfa 0xee444689530b52 0x21fa0b2c48b0336 0x1b64729872b15f2) (w 0x1c24693832b0da2 0x23cc72d888b110a 0x11a472c860f02ca 0x59609f848b0296)) (q (w 0x24644a28c0d09bd 0x250c0c98b5b0c1e 0x1d445ab874b017a 0x1c1c36889b10b52) (w 0x16a42b78b550dae 0x4fc2458165127a 0x11a44e08912827f 0x270444882c30296)))))))))) (q (q (q (q (q (w 0x5960a584691cb2 0x2a445618b3d1285 0x1b4c16189b11376 0x389c19388830da2) (w 0x23d4495894908de 0x3f409f81650f82 0x243c70280370296 0x3f61f280c4806f)) (q (w 0x1d2a01bc0371079 0x172461c413f8eea 0x17e20b2c5fd0bf6 0x27921dccc391836) (w 0x234a1f2cb5513b6 0x1e2402d4037806e 0x169c29943f58d7a 0x15be54488188a67))) (q (q (w 0x198e53783670e3d 0x1c260a5846f1381 0x2d021c6c38d0835 0x26c44f7829517ea) (w 0x1d5c1e686348e3f 0x158e41c85630dee 0x4a4075837f0095 0x103422783c300ca)) (q (w 0x22c20e841b18fa 0x26443a889a3017a 0xc9c36886d31362 0x15bc2d483e90296) (w 0x381401b890f1136 0x2d0c6ae404b9c56 0x21f2032c9b119ea 0x27d463e404b8096)))) (q (q (q (w 0xdc02580b50586 0x2d46af404b921e 0x1b4410940eb90fa 0x4a61328ac31362) (w 0x4a444288f31425 0xb0c17e828c8427 0x228c1098885016a 0x38ac45c80eb116e)) (q (w 0x20f4025890f006e 0x16a40598de08097 0x3ae01b890f1c0a 0x84e1928c4d064d) (w 0x16fc538437f800e 0x604056456f9222 0x15bc12e82791346 0x391c3a8874b032a))) (q (q (w 0x1b4436989b11322 0x354451825d06fe 0x41402583ef1c56 0x2042056c0eb006e) (w 0x226444f88af1c4e 0x84c41640eb8f4e 0x14ec310421396aa 0x273471b8e1f0992)) (q (w 0x1b4c4c889bb180a 0x2b4075825d0426 0x284a056ce2b0096 0xb0c61640eb8b52) (w 0xdfe3d488750427 0x243c05680eb10f9 0x1a0c435453b806e 0x2212094c12910a6))))) (q (q (q (w 0x236445b81290cd2 0xdfc29d80b30ede 0x243c0568e2b006e 0x23cc2de41299c0a) (w 0x22dc1328ac30cd3 0x26c444282c31c2a 0xdfc29d81290da2 0xdc4878e051c56)) (q (w 0x1ea45954129815a 0x84c407453b816a 0x16a41f48dc716aa 0x21bc38484d88427) (w 0x16a410986d100ca 0x84e715837f07d2 0x254226ccb551041 0x2a445618683967a))) (q (w 0x2084442846f0586 0x1b4c4d889bb12ae 0xdfc10984d90da2 0x381471580ad0252) (w 0x2b6025890f006e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(2,1338767792904755849467804898082820),(3,2064508),(4,10920940892388331929605),(11,127241951433774327643832325),(27,628941247625155869633089101921),(29,9740061028098951421956),(30,9740205152083120300036),(31,828759099802067089),(33,7416419876731041923217),(35,7969898772232433631384),(36,60453080175277038141374608),(37,5152358504694332894934097596260417),(41,1582216129874555527191914881269764),(45,945879890841889149390168711221),(48,14942214005766452543494),(50,8377244298097395597152883340402729),(53,532372554352735999789439778950),(57,175926222659593),(62,128451320029296518781566984),(63,101166412513425),(64,29318849468126955990859796),(65,72845197015620544632070284),(72,119997251088368065889673222),(75,10330361346456203501573),(81,119997251088368065554128902),(86,5152286694499762274677291915681833),(98,1252017190694215698),(99,405353655156563991),(103,628941247846624910751009652919),(104,74356907868128918665347224),(105,117658147291287),(109,2398315447851960950793),(113,153933305774087),(117,1121514519010910361),(118,7969822186296669536391),(121,2695449),(126,10256772556582583205911),(129,119857371897885),(139,8117414157133011845148),(140,96725650673923516201844767),(145,1585320401322631191),(146,15975303723791711158294),(147,7969822189595405746312),(149,84628386370172851560062996),(152,609136321878877335087719268521),(154,42208060040567997848007791489848926358),(159,93700938539132193308336181),(164,12987016787981905403921),(176,1008911880453062808),(178,7748194939520539322846663527235590),(183,1022633377627938737050414768154),(184,540417582215828345356596821566431277760518),(190,6346436628220253446184),(199,1441214007527866385),(200,11419197076555677939049360733958707010131013451780),(204,1416251145018596107255168513007858049693777926),(206,17613609697087759711067297850243203076),(207,108203030288100962167349295),(208,2576145813759862172041821817110553),(209,49187399129987718660769329979488223240),(213,2150158272584468679683760567369732),(214,1121523314097307816),(215,126455314186407),(216,126456052408487),(221,9076879079028693008486),(222,74357461193844301452730421),(230,38388006967750141697073197),(245,128654404575399),(249,111225344855152482161532973),(268,9372054006909886062790),(269,1711437685778685997),(272,111225344864159682825412653),(274,21103786607843360405955800021114101766),(277,90673421170501635002310673),(287,2271823009066154195719340926566406),(289,869292046472691846),(290,1085464828586475654),(291,869292046204256390),(294,1085468676877262984),(295,37783433377477285340905520),(296,1860053722890649650),(297,869299743725060230),(310,8052894075869057111319084940705796),(315,38387896287255459245973545),(331,1396146124611698710),(335,855785096552431766),(339,9372067517708566831302),(349,7121258459103539544200),(359,107598567378293647781240873),(364,855787295844155546),(367,14794640053176776130566),(369,1148520721598988442),(389,869299743993495686),(390,226505905414169),(391,130857387614409),(394,9076640358562769789097),(398,111225861386506744732852297),(409,67),(414,1613958),(415,199),(416,1728646),(425,11953868503918762827780),(426,11953940561512800755716),(428,1053968221517553861),(429,116561924391109),(430,8412688192243150422164),(431,8412688191692790612104),(433,21878079559),(434,21878325319),(436,14362935495),(437,15436677319),(438,15436792007),(440,99136086609449551411879961),(446,8117526774615044055188),(454,767597181486169334589847724087),(456,2271899778577775274351287710793772),(457,1679494),(460,1794182),(461,1925254),(462,1135036313747824796),(463,128657491853447),(465,7971858516062876695847870973624352),(470,1876102),(472,89464679944441726964629529),(476,519972560441762195708086559295683961159686),(479,11400556238304780255240),(480,16712130759),(481,1144037465621479582),(482,1080995317913796782),(491,2150173129678439523142843855552528),(492,12396716465226405969936),(494,67103352950441143751065734),(495,16040960191),(498,38387564200849226951254045),(499,1787978535727161362),(501,1126035161471426738),(502,628947897159993720095179522198),(506,125737362078407040367517749),(509,881516070650823149021578166292),(514,125908645748885),(519,4645228937543838266731478532915352),(521,34155733455309678701781017),(524,999917878962077846),(527,4612235504314728464413),(535,14563876936),(537,8301994210404001357972),(544,12544222866021097381913),(550,4259869748675968034267924902659249044453457926),(552,9076793500193768792262),(553,16644726868),(560,1582191373794258791633498526580740),(561,208915598630941),(569,10957874945921974403120),(571,119697676230353639839383581),(572,2150173130585465956269840052797468),(573,117270379727546007473979420),(584,1576312652513886238),(585,1576329145188302878),(586,9408852906269715611798),(587,1008928926708973726),(588,1121500773102297238),(592,38388006882157006476976169),(613,132506520682669),(617,14093884496544030056487),(618,14093884496543895805991),(626,1121527164602728614),(627,500950147445493340739928194793177233260592),(641,15237560105068705497138),(643,124826092376219787239112746),(644,7),(645,8744815141316982169778),(649,208915598811243),(652,13134563722822712401961),(664,1396172513293557801),(665,76776124719558513741570246),(666,15772459181),(667,1139541005369638956),(669,65289853400927774845378614),(671,99516339626008),(677,1135039063399366828),(679,15973802119),(684,846776247694729369),(689,151102985252886795056965713345359145844742),(691,1148553161084821670),(692,1148548761762881719),(693,1144046262788374702),(695,1860125193092489266),(700,37726371512884956802973384372658518878577282498566),(714,1945622115810689074),(715,1121514518205620405),(719,138001327235220),(722,16712130686),(726,9408879927867479761046),(727,9408839395470833500310),(732,34155733401263734394265625),(742,15369666760),(744,13134568225872584286281),(745,2292179711696774761222180664901661),(756,2576128492272047016320048250077190),(762,63473212966837899697884726256059154438),(763,1720444885033402462),(767,9408879927867479736470),(768,292751569643028488),(769,77078208586985036366405785),(778,14610226646838981910546),(779,1481701871268823048),(785,207996898847158477818741964804),(786,14352044320389790793794),(787,14499438098204019703812),(788,1825580282690812405835944039596036),(789,14647012050793696116740),(790,14794586003383372529668),(791,14794766178158820032578),(792,14610172612439680614406),(793,15089733908562725355524),(794,15089787958356128956422),(795,107900798851210603804565552),(796,14351918195407746891782),(797,93394131737694472273362980),(798,292766414929133588),(799,3514709),(800,3547417),(801,1860102652768829490),(802,193140408490553001469529890820),(803,3252489),(804,3350793),(805,436900846270685209),(806,129660245848911147956273160),(807,14462598659850004201478),(808,1769964137217679378),(809,4686036006804967432240),(810,37726427276999447647827781619569840230965583069188),(811,3726625148993387438105),(812,128452869835063674763231274),(813,1878068121400131634),(814,1387155418031357977),(815,3219733),(816,3252501),(817,7748648061242731082292346909351991),(820,136903694680166),(823,3449113),(824,107598567364772951415431204),(825,3514649),(826,1711436586065731685),(827,3186971),(828,3219739),(831,3350811),(833,1121515068833857638),(835,3547421),(836,1715938534814793778),(838,95668115996806),(839,1441214009675620369),(841,519972560624360835845756011787314062819334),(842,1337599329254555670),(844,3449129),(845,3136239258945552908313),(846,3547433),(847,3219755),(848,16980582464),(850,3350827),(851,3416365),(852,37783433323401100503883788),(853,3547437),(856,309514329408655926586499080200),(857,4686035995256739479588),(860,3547445),(861,2547993),(863,3449143),(866,3547447),(867,3383611),(868,3416379),(870,3547451),(871,79),(877,3547457),(878,14499618272979467206722),(880,3252549),(882,3252551),(883,959370086871089309),(884,1387155418031472665),(886,3449161),(887,38387564200847577683664928),(888,3514697),(890,2292174757820739162940198795452420),(891,277332120402588647808542720046),(892,14610298737421724516418),(893,35726917362247160087874104322480668806),(894,3481959),(895,15053020595190753755202),(899,3481969),(900,572025878662881309),(901,1867876),(903,1582191373794443236556237485244420),(904,3449173),(906,4612172453921891262489),(908,3791545930403809003446374208012030985399115782),(911,68625776815248363577015079992811774002),(913,1031445275377049801),(917,3514721),(918,1884262),(921,15385147566807795408932),(922,3449189),(923,3121509),(926,3383655),(928,38387195256958904573550633),(929,214),(932,120960574455942),(933,170427993727014),(934,2048768509300306193827614299308036),(936,170427993726998),(937,8412471988114417819676),(938,9076667381809868628118),(943,8855464068462991482920),(944,1112493574183149722),(945,38387564200851425974460461),(947,1531274456545304595),(948,14647012061241271173124),(949,30240126713876),(950,20771479616322655426023469252228661254),(951,175926222889001),(952,1396148323769245737),(953,6287740115727599337909132443385860),(956,170427993702407),(957,111225344855152482161369129),(962,3137845),(963,871582328814331689433458540568),(972,2251510887994791519974630409420804),(981,732934860717747141224803147812),(982,89464679944432381115793433),(983,10330613552982870097937),(985,29319845686869884097691656),(987,2576128492272046993798200480104454),(991,135255433724015),(993,1736788),(1014,945879890841889149390168743991),(1015,1121505170007580774),(1017,1245208),(1022,1924905700249282630647034802247058569367169066872187518982),(1033,7121294495048188510236),(1036,1277980),(1047,1026938374327705637),(1051,567608270036834116992248358965404722601990),(1054,1376296),(1067,1139547607137124406),(1068,111225861386506195044180016),(1070,1409068),(1081,1008892082800304153),(1083,402940850404171992543989549803229946257416),(1084,107599010100150317097525289),(1086,1474612),(1097,609136019610519935533660307606),(1098,1135009372893569078),(1101,1490998),(1112,1121496371229884470),(1114,2398315445104255696916),(1115,1523770),(1117,13208332683067693391913),(1118,837765198806908986),(1119,279807093712908632553433726984),(1120,3791270979592536053018604915250385118984011782),(1121,1261090910939324436),(1122,13134590746069945851940),(1123,14093884496544566927454),(1124,1121523315909402808),(1125,1720444884832100455),(1127,101167217917973),(1129,1572928),(1135,25703227424),(1136,1720444884227678255),(1137,8486367059600433004593),(1141,1121523315238314168),(1143,1638472),(1144,137455463710854),(1145,16712130662),(1147,1835104),(1149,4686022496006085025840),(1151,1121499673456427177),(1153,4685981958109330366512),(1155,13577880128860883583024),(1157,1966192),(1159,248),(1162,2080894),(1172,136903694672053),(1174,954858789118541908),(1180,123314344747336099095494722),(1196,34155881083312061513310249),(1202,30528955996465789566951449),(1207,309519165702428380786294333465),(1210,8032626508247655875139077018877958),(1213,1121528257067319408),(1216,175929444278317),(1217,1121523315909263513),(1218,12987016787980898795549),(1219,108210298332288151586267177),(1220,1121531561642467497),(1221,75264709150077596566192168),(1222,1121502422235496621),(1223,1582186420220897410657437207363590),(1224,3416373),(1225,227052842532886),(1226,208915598770235),(1227,3449141),(1228,1876077),(1229,2150158270771006118228631549427716),(1230,103366241173525),(1231,16980517093),(1232,3416405),(1233,169328482099220),(1234,3481957),(1235,4169428086948872208429),(1236,4538385488073688784932),(1237,12961311711839042777250506621497425924),(1238,1040449724912943272),(1239,11843278096073809510408),(1240,3383607),(1241,2629943),(1242,31132238179531754008027168),(1243,13134969046789176180772),(1244,959366238378991769),(1245,3416445),(1246,3121473),(1247,4612235510914415599641),(1248,572025878327336992),(1249,169328750534676),(1250,3121461),(1251,1387164214124494889),(1252,16175112365),(1253,1387164214124494893),(1254,1387137825644060713),(1255,12987070831177568092189),(1256,1711436586065502237),(1257,563000536660877337),(1258,20771236197695339505886262748581797894),(1259,29319587364910404303265800),(1260,9076798002144061595846),(1262,1108012515215204521),(1263,3137847),(1264,135255433986087),(1265,11806425149668885504025),(1266,1720444884228038715),(1267,1139545959749345461),(1268,905323042246541465),(1269,103366442541237),(1271,3383679),(1272,1121531561441165465),(1273,136901815623861),(1276,116010826244244),(1277,136903694680247),(1278,2271892346101135253292025345753104),(1279,139100771778741),(1280,4686022494354267283497),(1282,1661896990164615260),(1283,15503646889),(1284,9076770979996407218326),(1285,2398315446753187594260),(1286,30528955996469640005132313),(1287,37783101313559911037378585),(1288,4612235510914549817373),(1290,2892097),(1291,1445708813008863264),(1292,4612172457769041264672),(1293,8302007727800892956829),(1294,972894631593811989),(1295,13134568225872584024105),(1296,136901480063124),(1297,2150158270771006118235229424582662),(1298,2029380556482165260308),(1299,3137889),(1300,4685981958109330333737),(1301,170428262178838),(1302,101716973527080),(1303,116556689047636),(1304,37783433354953238614933524),(1305,959370087072440473),(1306,129757741752521),(1307,27917819952),(1308,16980418733),(1309,15369674953),(1310,2629941),(1311,196267188027424),(1312,107598567396306946577735716),(1313,1720444884831969311),(1314,2292162365120612586711660286345224),(1315,72543814291110806080848008),(1316,170428262178854),(1317,123149664657433),(1318,3416421),(1319,3023205),(1320,1582191373794258791636246970105860),(1321,1878051627853062164),(1322,101166412267655),(1323,136905171460262),(1324,1720444883153936415),(1325,267425577257171164430682325012),(1326,11400556267445663858724),(1327,255045572327589054522597621764),(1328,1387138925356941332),(1329,14056905430107817787460),(1330,106179065807071620372715647736749119029252),(1331,129661463554701342867070988),(1332,1878069770600488980),(1333,208915598639163),(1334,1711437685778587693),(1335,8523368657784919367830),(1336,227057338966066),(1337,125908377215085),(1338,176475173322772),(1339,1535756613347213332),(1340,1391659019605147668),(1341,609123930057148854766536884358),(1342,1878047778421514265),(1343,106390084321065884673318929),(1344,3137917),(1345,572025879401316411),(1346,9408947465916891193494),(1347,9335025397028340605076),(1349,1387141124380196884),(1350,210015244730447),(1351,4686035998008270135321),(1352,208915598639155),(1353,3121493),(1354,309519165554800374005033672729),(1355,29058670640),(1356,210015244501043),(1357,1414200105942532138),(1358,12545173125541533229081),(1359,609136322727495085132593160245),(1360,819723859242360886),(1361,169882936098924),(1362,208915733127276),(1363,111225344855152483302383633),(1364,163424406938748711427205283844),(1365,107599010140683813456879657),(1366,169328750534692),(1367,1121506819946389657),(1368,9298267029515334656124),(1370,4612235519708696518688),(1371,37783433354953237272592409),(1372,4169428086949006385193),(1373,114861087508179586827198500),(1374,25569009712),(1375,563009331411771440),(1376,563012080190840877),(1377,1396172513025081385),(1378,1121523315238314150),(1379,9187446923244502040729),(1380,1720444884831445023),(1381,1441187618107891729),(1382,940942028867007175288410570788),(1383,2629913),(1384,9335178527112722604205),(1385,175926222905385),(1386,175926222774297),(1387,12544168821175362166809),(1388,154485746171936),(1389,10330505466592283009044),(1390,84628386370159656615223316),(1391,517250301749840558460161341250384785702918),(1392,1441214007527940128),(1393,186922681524244),(1394,193520556695584),(1395,13134590743870720876589),(1396,10330613566177009647636),(1397,1072079650509884784176798081030),(1398,127008023060591),(1399,1121531560635859097),(1400,7969961829224420925593),(1401,1139514621720625180),(1402,175929444278313),(1403,175926222757913),(1404,12987016787981905764384),(1405,2695489),(1406,238051851247657),(1407,31434469602905265302405128),(1408,136897654390880),(1409,1445708812874547232),(1410,1531270607986597908),(1411,153933775577095),(1412,74357461157846844609806505),(1413,1445712108926156841),(1414,7859159753297432559773),(1415,13208440776058035019846),(1416,2398315440155648008200),(1417,250081721547025668301748600840),(1418,175928370536473),(1419,572025877857476637),(1420,309521886043776930732528926745),(1421,169328482099236),(1422,1531291499445788692),(1423,12544348973407935283220),(1424,12987079838376621940768),(1425,14056905430107817787428),(1426,37782916828106975730884644),(1427,869295895300251796),(1428,1860086709849972795),(1429,7969952807730373886086),(1430,8302007727798946734237),(1431,7969952814327913685140),(1432,99135754568056224639754248),(1433,2398292919958219440136),(1434,102816485318804),(1435,292764215905927200),(1436,1711436586065600541),(1437,1711436584387567645),(1438,136904701575352),(1439,1121499673456353428),(1440,210015244755038),(1442,209460522156052),(1443,572008833682432038),(1444,1947304454500553425822304321011718),(1445,905324691513983129),(1446,115464960131184840669831236),(1447,1878069770264944708),(1448,107765025243200),(1449,136901480062997),(1450,175928370536477),(1451,1396172513025105961),(1452,13134568226422339739683),(1453,8523395679932774949014),(1454,208915733127260),(1455,2150158270771006118239079124484100),(1457,8855464075062946955301),(1458,8670825501389309190301),(1459,7932955736791659724959),(1460,9076770979996205891679),(1461,126041880303552395066245140),(1462,427441510614278955070829866640233979936786),(1463,210021687222394),(1464,1387155418434150425),(1465,119997251088368065889599494),(1466,10994759392781251469346),(1467,14021056788618216644628),(1468,13208440776058035019814),(1469,10920940892388331905032),(1470,1135039612617457708),(1471,89464348029139843910148101),(1472,980472087565787576298069237766),(1473,6287740115727451741438544630120452),(1474,3791507817615253956627998588333557120564887568),(1475,170436516528135),(1476,186923151433795),(1477,193520556802127),(1478,14020088513050473832525),(1479,99135754491495030974652441),(1480,427414925790639929659021419506189495140375),(1481,8264992624863697272860),(1482,8855288435223476666396),(1483,1720444884832051247),(1484,1396148323769114649),(1485,13134568228071808999492),(1486,277332120402588647808542720049),(1487,1711436583582261277),(1488,14094708658024953077798),(1489,1531270607113715731),(1490,309521886043776919736875819033),(1491,1040454672580345928),(1492,209461327536169),(1493,68725584339012),(1495,4612235510913945837593),(1496,14499438109751106387972),(1497,75263454514756167123238956),(1498,101167352160404),(1499,136903627710648),(1501,1121520015763759285),(1502,37783433377475084706750505),(1503,3501383072076922303766703468594704344324210706),(1505,75263897236613932058509340),(1506,881516070650823149022048067652),(1508,169882935853115),(1509,4612122914324446879769),(1510,84633994675830989344940040),(1511,4612235516959112183844),(1512,37783433377473433627410473),(1513,37783433377478385121165392),(1514,196271215165548),(1515,37783433336941040000933929),(1516,2892057),(1517,38388006967750141965828144),(1518,314473646385444452012183502928),(1519,68916889258322026468835528),(1520,102816686710957),(1521,11363649242107861958661),(1522,21763284487978060213174276),(1523,1121499123700572329),(1524,1121518367436087494),(1525,176480005865580),(1526,3023169),(1527,11843318661460032880688),(1528,279807093712985193746897698841),(1529,175928370536479),(1530,65289927305007552445276183),(1531,1126035161202991282),(1532,32702359268957250212440356246034249900080356261892),(1533,34155733401262083516080148),(1534,4169428067157797126185),(1535,4612127416274806808612),(1536,382836208453230614),(1537,1441205211434975257),(1538,1387164214258737193),(1539,111225344864159682825420845),(1540,3578961113415845879828),(1543,194068164771872),(1544,84628386370166254490329113),(1545,13134568224771864559652),(1546,1720444884026638427),(1547,999917878961037335),(1548,1416267480067569535053966754091104943032442886),(1550,990910679707459780),(1551,34156213174242234870399008),(1553,945894393560868001294305779782),(1554,75263602232841539813818520),(1555,12987016787982039982112),(1556,572025879401078816),(1557,1121531560635834521),(1558,7969952807730373927046),(1559,57430765657770610398552216),(1560,1121520014622908569),(1561,229256698241132),(1562,37783433377473435439538224),(1563,1121531561575620792),(1564,2576145827663652890332513010057222),(1565,1121531561441304760),(1566,89464680070535919931039782),(1567,517249969199395741771411336494911381028870),(1568,37783101295547711215804457),(1569,419240837358325359305714266051415610802180),(1570,119988322805688494725439494),(1571,119997251088368065554096134),(1572,7708078285741688073339318464585778),(1573,1441205211434917905),(1575,1950094376470749225),(1576,980563363679120083354257047618),(1577,1121499673456222356),(1578,208915598680155),(1579,1860056473280585831),(1581,842274297536028825),(1582,170158797617887948390144828080598986915846),(1583,118780098020886115820675078),(1584,136904701427878),(1585,67103352950441143750934551),(1586,1144037465621504158),(1587,9187446939738518765720),(1588,4686022487209388245024),(1589,1582191373794627758048966672064521),(1590,106390084249006641368277017),(1591,2150185509078721673959301611405318),(1592,74356907868130567932788888),(1593,17114816570),(1594,136903627808952),(1595,1121531562246725816),(1596,4686036006804967432228),(1597,208915598762029),(1598,1121517267924459668),(1599,27649384480),(1600,13577312604388730216457),(1601,107598382910851808959569961),(1602,982954919004746136508650536964),(1603,8053089726611606117099180201844742),(1604,208915598762085),(1605,11363649242107258019859),(1606,959366238379024541),(1607,1711437685778554909),(1608,10330505473189352775685),(1609,107598235323386771469148165),(1610,12148170806),(1611,14056991003448674394150),(1612,103915996815404),(1613,828761848849604756),(1614,38388006967746293205270566),(1615,16980582512),(1616,16711688304),(1617,16711024704),(1618,136902150701168),(1619,13134590746619634556964),(1620,7951650389209365051927854758100998),(1621,13134644792563942072356),(1622,990910679573217414),(1623,123315045777658493968957506),(1624,136897520074816),(1625,7822284272946888998961),(1626,1121512863770214484),(1627,1121519460839981152),(1628,1121499123834855581),(1629,9187487458390128197686),(1630,17114800224),(1631,102816686710932),(1632,9187293795359009251476),(1633,1720444884832018479),(1634,74357461130824696754151574),(1635,4612235519711247114276),(1636,17114800240),(1637,1107986675685277831),(1638,4381527900319562712592897033412706),(1639,900821091886612632),(1640,2029313002487754702856),(1641,208922578247805),(1642,980563363679120080605477978178),(1643,12986944727637813633041),(1644,1121527164602605737),(1645,12148170810),(1646,15369568341),(1647,1715941284600668219),(1648,136904701305001),(1649,1876135),(1650,9076667381809868628134),(1651,563003285439946777),(1652,1445673074249875476),(1653,99136086636484343517200452),(1654,1121532109049372820),(1655,1400686560898859058),(1656,99516339626068),(1657,66498742336049359281422377),(1659,119988322805682997972582406),(1660,572024230267854880),(1661,567611759686263561220191520715571594469382),(1662,517250301749810843667535316035428029693958),(1663,1711436584656314445),(1664,1108005919152103602),(1665,117110539198621),(1666,103366643851412),(1667,103366240927802),(1668,10330613552982870114321),(1669,517249969381977048028004932607972321837060),(1670,314470926117855854012699901988),(1671,846779546632364180),(1672,1878069770264682516),(1673,3726535067105235435561),(1674,136903761911961),(1675,2398315446753187569689),(1676,34714232178724922839074593154772590066843644985350),(1677,107599010140684363212816420),(1678,1080989268317118505),(1679,1080990369708310633),(1680,115461271246279345634754612),(1681,8412616109903590531145),(1682,8855446054062535483441),(1683,8855247895676850700337),(1684,326701314757180570288255003461004795748393),(1685,1108015815964745894),(1686,8377244298097395597152884615471157),(1687,314470926117851349310339678249),(1688,227059285024821),(1689,1121502422638190758),(1690,14056905430107817402404),(1691,4686022492707550281778),(1692,9187491972986214842504),(1693,11400650846886532259876),(1694,126034501659974905014812692),(1695,176475307679764),(1696,72543814273084859612110960),(1697,4686036000205347094573),(1698,37782916796572980434305056),(1699,136904298930375),(1700,1121531561441288376),(1701,1121502422705283250),(1702,176480140107884),(1703,572025879401078832),(1704,1121496924341739686),(1705,103366375415977),(1706,17614096554156082120668578286408024070),(1707,89464348029142592689324040),(1708,15385071002865149583433),(1709,4686036004053637767209),(1710,1396172513025007638),(1712,117108257234972),(1713,153825742729892264042935279345217243758596),(1714,34156213156227836360917024),(1715,982944340424155119391864954886),(1716,37783433354953238615048212),(1717,309521886228262389718572482633),(1718,34155733495842075348115488),(1719,1139540462862303419),(1720,90678180443985650374705164),(1721,1711436586065731629),(1722,1711436585461579853),(1723,21103786615272209641360240988515606534),(1724,2292184664666116057855129167724617),(1725,136903694672041),(1726,1121523315103834265),(1727,102762421292397422382063641),(1728,76171514105130436662599701),(1729,139103053717532),(1730,76171514114137639206158408),(1731,14757800599428658323474),(1732,1139545959749345463),(1733,42207532678108844387468964806379626630),(1734,16980418781),(1735,594280135451020834569070125081),(1736,138553028739168),(1737,76775977105068579482165449),(1738,616563963000060352773223678104),(1739,1085493419310841900),(1740,990910679707459718),(1741,8783315865663790818708450791825458),(1742,609136322764451670959098110135),(1743,16175194341),(1744,9076770979996406825031),(1745,9187586551327168585897),(1746,1139540462862295213),(1747,1121514519010926761),(1748,75264709028462819206832230),(1749,12581233460404688822340),(1750,3925312312070483527227606915794411110178955284),(1751,84628386424216047893815318),(1752,284361177756170221796309551647464946200717684679688196),(1753,16980582526),(1754,9224480051020600803506),(1756,1121505171081592934),(1757,16845856894),(1758,11806425167262682292249),(1759,1121531562246709432),(1760,16711852216),(1761,1121522215726776504),(1762,104465954168967),(1763,1108004270019068039),(1764,9335047913924751196309),(1765,1148553159004086455),(1766,37782916828106973113630756),(1767,7140240110045289805723028817510416),(1768,128658230165717),(1769,1108009218291196117),(1770,76473782318448895560229018),(1771,9408947465916823945366),(1772,9187518999530573209753),(1773,1121520014555685017),(1774,1121531561642369177),(1775,972894631594459270),(1777,9187446923792512253976),(1778,140204443566176),(1779,1121531560635736217),(1780,175929444278319),(1781,74356870875548934120857753),(1782,37783433354957087979618340),(1783,1585388571379613728),(1784,8486344542155944820903),(1785,9335025397028340801693),(1786,14564384921),(1787,292766414929240105),(1788,103915459944506),(1789,623976187217670478344699256884),(1790,1139545958205792390),(1791,292766414929166368),(1792,4169256927073287872548),(1793,16711884953),(1794,1777817),(1795,12986944728738600329247),(1796,119686534126683053747314694),(1797,15827815375333176713248),(1798,1441187617906696224),(1799,5071211536932491250450796998221992),(1800,837705268375846932),(1801,99516071190612),(1803,210015244501051),(1804,6490608781232529090569229977190406),(1805,972895729294401689),(1806,1445706063625494548),(1808,9335160505017161965751),(1809,9298010296295671955500),(1810,292763115857453076),(1811,21104029974469940051260169932947824646),(1812,4685981958109330366505),(1813,1499289),(1814,517249969381964668627612078815670905651204),(1816,72544035642991800484323369),(1817,9334903784443023360044),(1818,72543444838240598622642217),(1820,37783433336942139713888297),(1821,623991301447138662227792355432),(1822,136903493345433),(1823,1387164214124453908),(1824,1139510223473844372),(1827,20804198407),(1828,1387155418165714973),(1832,12986944727635061776393),(1833,1022608296107134116359058743351),(1834,11437981243578883924023),(1835,292764215905878036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34b4094c7770bc5 0x31f422b80eb1066 0x20d470283e90b52 0x2cc42885bf1c56) (w 0x12c4878037108a 0x1c244054037815a 0x2b40258851006e 0x2fd42fd403791a6)) (q (w 0x64c2a88a568097 0x10740998c64815b 0x10341ab836b17d2 0x320a059c5a918fa) (w 0x147427b85df0e6e 0xde01b88f681d7 0x8dc109c51d1a9d 0x1da40bb827886ff))) (q (q (w 0x8c431b867089b3 0xeec2fe46378a42 0x2545d143bd877a 0x82c0098b4c8ce3) (w 0x199c32f82df0156 0xef404280c50cca 0x199c10582de8157 0xfe42c580fd0bf2)) (q (w 0x2be2055c3bd0156 0x2a45f140c5981e 0xcac03d84a881fb 0x123c70343f982a6) (w 0x9743218d2c8cbf 0xd4453c80fc8c87 0x2ac14a40fd8152 0x16a46ee40ab8526)))) (q (q (q (w 0x380c3a1890f006e 0x2edc4104665921e 0xf3c0f946679036 0x20620f9c4f50a42) (w 0x1d5e146874f8162 0xfda3bac25d083d 0x20e639a87111826 0x2ec458f801307ed)) (q (w 0x81c055864f0b26 0x26c4723832507f2 0x17e41de87830db6 0x2e242df877713de) (w 0x1cac32f877d0e22 0x4e2338b5d0f02 0x2ae4ab8bb7124d 0x4a41cc8390ef9))) (q (q (w 0x321c051486f8e12 0x254a051c64f0c62 0x2d54368895118ae 0x271453648b98b96) (w 0x29c5a448d99396 0x272e11889029227 0xc9c13d81191225 0x89c36d86b90d9a)) (q (w 0x279448187910476 0x27bc61141198b96 0x28a366c5570e7a 0xc9c6f480790272) (w 0x277c3a840a3864a 0xc9c70c811b1592 0x27bc269874a9227 0x13543a544d39362))))) (q (q (q (q (w 0x9744d889ef04a2 0x1654362874a89ab 0x11c40c88a5f02ce 0x2d74008809508be) (w 0x2c6c4d18913154a 0x135435786d10eee 0x16fc12e841f1a6e 0x26c44f7805a9227)) (q (w 0x276e10e8aae80b7 0x24524f6c52b1851 0x8144d546658cca 0xc94193874b00f2) (w 0x26ae52e8b1a80f3 0x27d64dd89990bcd 0x443a8808500f1 0x27de6aa832480f3))) (q (q (w 0x27da501c0b11935 0x36bc3c949f797e6 0x1fc2509c01d0f82 0xce419a88f515ae) (w 0x297633287f28673 0x2daa52fc873064d 0x15242f84a799322 0x163413f4485890a)) (q (w 0x2a262478c388a93 0x594113849d183d 0x35420b2cc390772 0xf2c2544ab38352) (w 0xd3c1ff43cb88ca 0x123c00a8aa89687 0x197419c8a1315d2 0x268433785fb15ae)))) (q (q (q (w 0x98413189ef1322 0x1b542c6859304ba 0xc9c60486d10da6 0x297433281510142) (w 0x37540808db48673 0x12142d5827316ca 0xce447b44858baa 0x147c0d543398f86)) (q (w 0x16242e484c1097e 0x1bbc27881988357 0x9ec22f8b5e8333 0x39a377c9911a22) (w 0x157c37c4a13805e 0x1da40468c088abf 0xf9c1284aa98322 0xce446942518ed2))) (q (q (w 0x17e454485fa8673 0x2a262aa86f887cf 0x18d43db87051b9d 0x53c72886b08e0b) (w 0x2842338a790e4e 0x9bc15682868d63 0xbfc29f8b3e95d3 0x2d7e29f87e2969b)) (q (w 0xc9a5b0c33910f9 0x27244324b65942a 0x2e8e4e4885c96d7 0x1b7431c85c7172d) (w 0x18e61ec87030e02 0xf642e383a30e05 0xe8e57284a70bf6 0xcec19a84c31201)))))) (q (q (q (q (q (w 0xdcc1f3863887b3 0x17c40ec8d708c73 0x1c062ea827105b6 0x216a381cbb11705) (w 0x36414c4b979c82 0x213206cc1970382 0x215c3818bad8c1e 0x2f06138899c9773)) (q (w 0x2c7458283350c71 0x2c1c1de80e707fe 0x193c1dc8bb88c73 0x267431c43b9877a) (w 0x2c162548b2104e2 0x165427f83f30985 0x13f42e384af0bf2 0x317c31587470df2))) (q (q (w 0x7040cd81950522 0x23c04f83bd0396 0x215c1608bad0523 0x22c5748287172e) (w 0xf3403b80e701ca 0x12a45828cd707aa 0x1cac5838b210cbe 0x2684526866f0d32)) (q (w 0x1b5436c86db13de 0x54419586d10da6 0x8dc42b407784e2 0x16344c94287906a) (w 0x197c0618c690e4a 0x3342257c151091e 0x13f600e801b003e 0x27bc4d0866f0c71)))) (q (q (q (w 0x2c8436886d30daa 0x1c0c01e45958952 0x18c432783450c8e 0x17e424682070772) (w 0x2c52005c00b18d2 0x2a01ec1510b2a 0x39c1ff8b1d066a 0x27bc32089a1077a)) (q (w 0x1c9439787271362 0x23fc0a88287007a 0x1dc5e0827113e6 0xf64d08b1c8017) (w 0x123c32f8c690e4e 0x1e6c11b87d48773 0x18e63cf8be70c1e 0x1eca323cbd901cd))) (q (q (w 0x18e4005807b00ea 0x54403b8bc10772 0xf2c5c483e68017 0x1d62e58c69091a) (w 0x2ee4001838f0ff9 0x994524820b0c9e 0x2ba4001c5cb10ae 0x27c0478075167e)) (q (w 0x2c1c2ca808b0136 0x2684337872b0bf2 0x1b644d886c713de 0xeec36886d30daa) (w 0x172c634848f091a 0x183c0ff886c80eb 0xd8c26d84ed0a6e 0x17d425a81d90792))))) (q (q (q (q (w 0x1bf43c5844d05ae 0x1af436086bf0d92 0x172c5dc8a510c56 0x1b94132848f0776) (w 0xb5e307890880ef 0x193c33e80fb00ed 0xeec111897505be 0x87457b848f091a)) (q (w 0xb5c0a8832b050e 0x1d458a4077975a 0x1d60a8800b116e 0x23bc3a1842d0831) (w 0x2c0c1954287867e 0xa421b1c23b07aa 0x335c1e6889b05ae 0x1a6439580e50952))) (q (q (w 0x1b6c4f78a4d0cde 0x1b4436986d50db2 0x20f401982350656 0x15c0458ae9167e) (w 0x39a072c15106c6 0x1b64337872b1ca2 0x191c1fc438f8daa 0x1d4072838f00e6)) (q (w 0x22dc2e58c69091a 0x1c3a005c1510016 0x196c515829302da 0xf9c3c887890d8a) (w 0x1e6c41a883b04ca 0x172c11382371082 0x1dcc3a68cee80e7 0x172c2f882d70a6e)))) (q (q (q (w 0x183c49b407584ca 0x20f427e859f00ea 0x54468380731136 0x27c22c846508ae) (w 0x2cfc57483f1011e 0xf9c00140738116 0x172c52c8b290bf2 0x19bc1de8b071a0e)) (q (w 0x1b544d886c713de 0x2cfc039832b0da2 0x22c04f808f15d2 0x1164232846902a2) (w 0x29745b0890f0016 0x1d647f883c8007 0x39645b8271046e 0x1ea40cc88f311e1))) (q (q (w 0xef413881511132 0x666216813482db 0x59448288f911da 0x104c0b680c31452) (w 0xef422c846502a2 0x2c1c0708075017a 0x1b4436a89ef0cde 0x5444f980e50656)) (q (w 0x17542f8850f04e2 0x183c4858457116e 0x5b62aa8b8480eb 0xef452c85f911c2) (w 0x1b544f789a10cde 0x172c58a86d10da6 0xb7c6c3844c8793 0x17e42fd820b0bea))))))) (q (q (q (q (q (q (w 0x1b1c4f78a49077a 0x30458a86d11362 0x99404084fd0186 0xf244f983331136) (w 0x54400180750b96 0x2c22c846508d2 0xe52e8b61121e 0x38401a80bd050d)) (q (w 0x122c5e0807581ce 0x1b64337872b094e 0x8ec1ea832b0daa 0x22dc307890b02a2) (w 0x9ac07d816e850f 0x24e437c862b0cfe 0x23c1f88ae91652 0x1194234808b013e))) (q (q (w 0x1d40b7c6c708b2 0x17e42fd85550916 0x1b4436a89ef0cde 0x15c0a8823b0656) (w 0x1662e5805900ba 0x5443d7823515b1 0xa1c02c8c9e80bb 0x29745b0800b0006)) (q (w 0x27cc44d4003921e 0x193c5c487028017 0x268434c83bd01b2 0x1b4c36a89b113de) (w 0x27c114832b0da2 0x166257815109fa 0x23e44768ac51209 0x64c0cd83cd0522)))) (q (q (q (w 0x34240e084a919ae 0x1b6c27e80590066 0x1b4c52686d113de 0x2c8436a86990cde) (w 0x8a419586d90e56 0x1634654405982a2 0x1d61de8b830e06 0x17c42878ae302c9)) (q (w 0x13f42ea859508ae 0x27bc1de86d31342 0x1cac1e58b210da2 0x19bc07080c30db2) (w 0x5960a880d98daa 0x4d42c685f512e1 0x5441dc8594826b 0x1cb20e0c6d90e56))) (q (q (w 0x22c06c41a98352 0x66442540d982a2 0x7520ccc845107e 0x85c10881990582) (w 0x764170812d063e 0x143c60f81f50aae 0x1bc22b87010be2 0xd8c1ea805d006a)) (q (w 0x38401580bd01b2 0x1b54353866f01ce 0x544118832b0da6 0x2c14782710baa) (w 0x4d2037cd050116 0x248c5c183a3085a 0x2f4307890912a6 0x39c0708adb005e))))) (q (q (q (q (w 0x19bc3958465077a 0x1b640e089b113de 0x8a419586d10daa 0x1740a884fd0baa) (w 0x2c03788ff107a 0x2e1388d050116 0x12a4029857103ed 0x1b4404f816f06c6)) (q (w 0x19bc58386d30d4e 0x1cac1e582310daa 0x1be0a883270db2 0x5b402e81a11135) (w 0x23841e5855500de 0x29641de86d31342 0x172c36889ef0bf2 0x1cac59086d50cde))) (q (q (w 0x1be0a883270db2 0x23e447682c1176d 0xb7c1e880d99076 0x19f425480590c56) (w 0x23c07d816f0cf6 0x2c1c52c83bd013e 0x1cac59086d50cde 0x17e410582d30db2)) (q (w 0x29240b585cb13de 0x99454d81e11362 0x1b44363806f1136 0x24e202cc151064e) (w 0xe3c02e803501b2 0x39c33e867f05be 0x78402c80c101f6 0x292454d82d30416)))) (q (q (q (w 0x26c444d82651456 0x17e452c83bd0d8e 0x2c1c2e586d113de 0x1cac59086d50cde) (w 0x27cc0a883270db2 0x702005c00b116e 0x11a402ccb55071e 0xc0a8800b0136)) (q (w 0xe4878a5d16c2 0x162005c3cf1419 0x166234809b02a2 0xc52e82ff1056) (w 0x17bc000406f96c2 0x209a000c2ed0bba 0x183c50388291396 0x22dc57982ff0002))) (q (q (w 0x27c1c7408f85da 0x19fc31582df1272 0x78407d867b0cfa 0x2a6c169820b02d6) (w 0x9945158a490182 0x17e4590808f1022 0x1b1c4f7872b14b2 0xc9c36886d91362)) (q (w 0xbb445b85cb02a2 0x1e5c40b881d15e6 0x1bc02c808f85fe 0x199400182ff02c2) (w 0xe47b8b6114ba 0x2eba037cce90655 0x20e42ef40d98b7e 0x2d745d487e681c3)))))) (q (q (q (q (q (w 0x1faa096c80705f6 0x4e38489eb0026 0x4c156886f0fd5 0x119c38487e3025a) (w 0x4e3328339100e 0xc19c890f10fa 0x157a096c6650fca 0x9a413385f90c56)) (q (w 0x26c45c180750b1a 0x27c509413593de 0x8d4111807482d7 0x4d4337816a82db) (w 0x296209ac6d10daa 0x5b20cccb9913be 0x1b6c3208c0302d6 0x1c9439789b113de))) (q (q (w 0x2f8442e41a182a2 0x157446788c083ab 0x81c1378cd91002 0xc945f987eb0aa2) (w 0x21bc3fa85f907f2 0x27bc36d87110e56 0x1e0c3be8781176e 0xb042f187fb0eee)) (q (w 0x3643c9812d0fee 0x243c19c887d0cca 0x16fc2f9832107de 0x75445b412d88ce) (w 0xc096800683b3 0xe2f9832107de 0x52c08581f10651 0xba417587e70fc6)))) (q (q (q (w 0x9c414482850116 0x2d743c186870db6 0x141437b412d88ce 0x2a6c1f385f50412) (w 0x2c7c1ff8593068a 0x335c3be87110d8e 0x17e424687810e56 0x2d743bb89ef0b7e)) (q (w 0x4b445b8b4108ce 0x21bc3f58a210116 0x1ddc5db89ef0fea 0x1e4c3f88b5d0ff6) (w 0xc841f783390cca 0x2ebc23380030be6 0x1994402412d8b7e 0x4b609683210be6))) (q (q (w 0x1740df81c11805 0x4b606c812c83e3 0xfbc16080130fc9 0x177419085f30cca) (w 0xc843328805025a 0xce443e80d90be6 0x4e2f9832107de 0x20b206cc72b15c9)) (q (w 0x201c096c2eb00b2 0x199413889ff050a 0x7d600983210be6 0x84619085f314b9) (w 0x115c679810f02c1 0x22c58a805d0382 0x19941f789f31442 0x43e00983210be6))))) (q (q (q (q (w 0x10b44778413193d 0x1c19f8743083a 0x22c44d8081017a 0xa14146859b0b42) (w 0x84408788b70026 0x5c430a421783ea 0x21c416980c10372 0xbec1328a2b1492)) (q (w 0x244441688af02da 0x1a6436389b10b96 0x1b444f78a590daa 0x5840474287962a) (w 0xa1e143808f85fe 0x1cac583816b1642 0x2c5436a86d90cde 0x54402c810f042e))) (q (q (w 0x17cc33283ef0422 0x22dc00980030642 0x1e1c3fa410f83ea 0x1fec3958bb70c1e) (w 0x2d540a584690db2 0x201c3f28b4d0fc6 0x1641f7808e842f 0x17cc3328217000e)) (q (w 0x23e009810f0642 0x23bc2fd8a27184d 0x327c2108bb70916 0x20405e833f0e86) (w 0x166c2d0889b0116 0x23c14289f3051a 0x43c10b8151000e 0x19940fa88b70b96)))) (q (q (q (w 0x20600983210be6 0x26840b6801507fd 0x19ac33689b113de 0x7c40e080e71806) (w 0x1a00ac05d02a2 0x1aec524408f8026 0x300c0df81b501ce 0x17400a8465026a)) (q (w 0x560a881a11642 0x43e04082ad1135 0xb3460180e5193d 0x3940b28c9e81cb) (w 0xa2c045805d021e 0x176047821104e2 0x3966018237193d 0x19bc52481b701cd))) (q (q (w 0x39436886d51362 0xab4001808b1136 0x17445b808f02a2 0x12a2072c2110102) (w 0x540b5807300ee 0x1b0c1dd80c10ce6 0x29245a38cd10342 0x6d411a823705ae)) (q (w 0x13f4601876f037e 0x17445b80031136 0x20416082ad011e 0x2db200ac21102a2) (w 0x1ce31685630cfa 0x24141bb830f11dd 0x1de19b833511f2 0x12a41f8850302dd)))))))) (q (q (q (q (q (q (q (w 0x1544073807700e6 0x3040ca81b9036e 0x2a342fc816b1642 0x28ac3b88a491586) (w 0x27bc33786ed0e56 0x1b5436c89b10d8e 0x13f40cc80150da2 0x394145825b1136)) (q (w 0x17445b85cb00b2 0x54404082ad0006 0xbb409640158422 0x22dc02c828680bb) (w 0x2c1c0b58b2100ba 0x1b5436c866f0e56 0x19941f78015162a 0x4c00183210be6))) (q (q (w 0x8440a88081055a 0x243c04082c1107a 0xc841f78b608007 0xe47b80030be6) (w 0x28aa009c42d0715 0x1b444d886c71722 0x26c44f787ec802b 0x1760a6864e80b3)) (q (w 0x256a039c1931491 0xbb471140778692 0x23e2da8b088103 0x3960bf85211a19) (w 0x43e05e88930931 0x135a096c45f0bc5 0x21a209ac3370676 0x217a0b2c8251406)))) (q (q (q (w 0x247c40d8a6d1406 0x14745ea8d1a82d7 0x2cf44b9416d8692 0x6661188c0682df) (w 0x6642908d590eb5 0x1df439a85d08343 0x6e6536852b036b 0xe240fd83db04ad)) (q (w 0x1144f4820f0ab2 0x2abc264859b0782 0x186421e85bd0b9a 0x1141e0835e837f) (w 0x382455a41c19312 0x29404980050c56 0x12f42c784b107fa 0x1df40b687110e6a))) (q (q (w 0x14741a489d108ea 0x351c59e400589ea 0x1cd41fd4093854e 0xd242f0877d0e22) (w 0xa2404580a58a3a 0x8dc47d416d89ea 0x46612f811883e3 0x3920fac9bd13a1)) (q (w 0x144c37740e589e2 0x315c3bb41fb9376 0x16fc3af820f954a 0x846425884d10a2) (w 0x28453e834b03f5 0x1e20fdc9d308e2 0x28a444d40798236 0x96212bc72d042f))))) (q (q (q (q (w 0x96e101820103ce 0x144c11d813b18b9 0xc946f483270bc6 0x178a142c5bf171a) (w 0x1ae44dd89a307e2 0x244c46587910f12 0x78c13086e8850f 0x1e0c25985070d72)) (q (w 0x8c461f86dd0eee 0x1db411d864f0d3e 0x2e3422f82270276 0xa4601c81c883c7) (w 0xcd448084f71881 0x1474264870a85af 0x1b4c4dd8aa50a1e 0x2d2216fc237064a))) (q (q (w 0xc9c2ad811d0476 0x1b6c2fc8b41064a 0x16fc3bb878313de 0xb7e16f883c85c3) (w 0x21f218fc4a1113d 0xcec25e4345855a 0x112c37b434b866a 0x1dc416985f91682)) (q (w 0x16fc4d886c713de 0xb7c485438984ca 0x132448384de85bf 0xb7e16f8006871f) (w 0xe8e337869910ed 0x8dc0bf87ab0331 0x1b5c38386d50d32 0x2dec0d143b989ee)))) (q (q (q (w 0xf2609d8b808347 0xb7e001861905bd 0xb642ec8df103d5 0xa8613982a11c1e) (w 0x35721d1c3a30da9 0xa1e5c6c5017a 0x6dc26043cd8c32 0x1b4c39e8a4d09b6)) (q (w 0x6de27684ad0da2 0x32ba105c20b0ded 0x145c5ce43d18c66 0xeec18f43db8a52) (w 0xf9e69686ae863f 0x984131818d0321 0x19745528a6d1912 0x1c4435c877d0dd2))) (q (q (w 0x5ec5be42618e2e 0x1136514888a87f3 0x209a22ccacf15ed 0x2bd2232c8291c52) (w 0x223224cc9970daa 0x184416f444d889a 0x16a420e42df8006 0x1ffc2df816c8943)) (q (w 0x10f440387f51006 0x12be1188d4e894f 0x1ffc3f384b18a3a 0x682259c8071006) (w 0x14740da41a189de 0x68443885bf13a2 0x73443441a18aae 0x155c27781a112da)))))) (q (q (q (q (q (w 0x6d66a789728343 0x20b441281b91019 0x8c432941a18342 0x249c48f885f096b) (w 0x14740da41a18342 0x6844b9896711c6 0x6e443641a18642 0x25e4491896912e2)) (q (w 0x12cc62d8b3d0342 0x9c45f382c1094e 0x1f9c25a88008343 0x232440388030ffe) (w 0x2f9c0d0843b0382 0x201a0d0c2c107de 0x147400344a78cea 0x27943c48a4d0ba2))) (q (q (w 0x249c5cf816a8967 0xb7c16084a70966 0x27943c489bb0b96 0x86c5cf816482d7) (w 0x7020b2c96d0ffe 0x5940b584a70876 0xfbc4f287891376 0x172c16f82c10006)) (q (w 0x1fd4470800482cb 0x1ddc17088c913de 0x1fc43fb84a71002 0xc24d88070f26) (w 0xb7c16082750366 0x14170416b8b96 0x14740da8aa5044e 0x25cc49a87d1120a)))) (q (q (q (w 0x10f40e08b3d1242 0xc24d83ef02d6 0xb7c16082750366 0x259a002c1650b96) (w 0x59400287ff1306 0x1616f82c10006 0x4e4661823f0649 0x27044f786db028e)) (q (w 0x2e7c23a87770f06 0x6e44368a031052 0x70459e892312e2 0x24dc4b48803087a) (w 0x172c00289790faa 0xc1f781a1116e 0x1616f82c10366 0xb0400381cd03a9))) (q (q (w 0x217a09cc55709d2 0x16fc28e816d095e 0x1c1388be70582 0x25cc4718212828f) (w 0xc8409c81471192 0x4e63858be70582 0x1e244dd8675000d 0x51e45b85cb13ca)) (q (w 0xd2405280dd06f5 0x64c52488a8814b 0x10ec46481cf1af6 0x15d410e80a511de) (w 0x17e419283270ae6 0x26c44f786db0dda 0x19d43bb87830efa 0x172c16f82c10006))))) (q (q (q (q (w 0x364459e40dd916e 0x126c0a380dd12e6 0x1c2c16f82c10006 0x1416f80030272) (w 0x3765db8952800b 0x242a09cc1b91246 0x27bc2fc4005800a 0x16fc5528777028f)) (q (w 0x22a20b2c5570a3a 0xb8420f825d1af6 0x20043e8888b087a 0x2a3416f80030936) (w 0x1474552877713de 0x2c5c170416b8b7e 0x10f421487c50fd2 0x27bc546816b167a))) (q (q (w 0xc24d8aa50eee 0x5ae0b2851d0b7e 0x5b636d86b90145 0xb820b5c16b000d) (w 0x147412e8aa5083e 0x1fdc3f487eb0b7e 0xb2415b88070f26 0xb7c001849b02d6)) (q (w 0x310c1e4818e82d7 0x1ba40c681790ed2 0x1f44482888b0cba 0x6d612e86e88343) (w 0x2324670887f113a 0x15d408e80a50342 0xc94193855b0ae6 0x1bb454685f91682)))) (q (q (q (w 0x1df44f786db0d72 0xc55287770f06 0x6e628e85bf05be 0x22120e6c16b02ca) (w 0x21d443f843b1ca6 0x5e43d38c4283ab 0x28432e89a3031a 0xd2c05281a103aa)) (q (w 0x15d4245823b0276 0xc94193855b0ae6 0x1cd454685f91682 0x27bc36d86b90dda) (w 0x2a943bb87830efa 0x59428e85bf0006 0x17609d805c814b 0xb7c0e682b70149))) (q (q (w 0x10ec6bd41a182d6 0xfec2c98718839b 0x1ae44d08a4d1afe 0xd2405087910f12) (w 0x126c6c88d7a83ab 0x255c1b084a08427 0xf84587843b017a 0x196c37e8927052a)) (q (w 0x1e243c681d50d8a 0x24443ee88cb0f22 0x97425684e91276 0x1064698870c847f) (w 0x1286493836b1afe 0x26c43668c170529 0xd3c11d83d6894f 0xf5e25e857d0af6))))))) (q (q (q (q (q (q (w 0x12ec312847b07f9 0x9f41eb80a30a3e 0x1b4438687310eb2 0x12841b784a70d5e) (w 0x126c2458d9112ae 0x24ec48887dd0006 0x13a42ab84d10142 0x171c2c5825d095a)) (q (w 0x3045f240a38b92 0x2f8c14a8b0f02f2 0x1ae436286fd04fa 0x17f43c8878d03aa) (w 0x22bc12e823f0146 0xc2ab84e90426 0x24ec48887dd05be 0x34f41fa40a38142))) (q (q (w 0x268438c41d58b4e 0x13d40ea83f51322 0x24ec48887dd0692 0x75612e85a70142) (w 0x17e4109c5511561 0x1b1409f8956847f 0x249c11f813f8f22 0x358a0eac5a703aa)) (q (w 0x9f425e80c102f2 0x26c435c89a5052a 0x3f438687170e26 0x2841a484f51afe) (w 0x2f460040fd84ba 0x8fe245895716b6 0x84c11f813f0bf9 0x172407e89270876)))) (q (q (q (w 0x7542c4858b0b8e 0x25cc2d38ce1115e 0x244449d88910146 0xc0b581a10fba) (w 0x376c45340a385be 0x89c5a4811b0ea2 0xc9419389d10476 0x1e2436d86c51376)) (q (w 0x2cf44b388cb0f22 0x126c3ff843d0592 0x24cc3e682df0006 0x78c19340fd8b7e) (w 0x1b6c4dd8d11064a 0x155c46587910f12 0xa1209fc0a10b7e 0x268c4cb86d50efa))) (q (q (w 0x4fc4b38ce1114e 0x24cc44480fd0142 0x28c4b687cd1202 0x28e00282df059a) (w 0x222c21e82c91679 0x19dc34540fd8fd2 0xb4c0aa844b01f6 0x270c12f8095014e)) (q (w 0xc9c08e823b01fa 0x1b6c35c8b41064a 0x1ddc3c186c713de 0x126c28e81650bc2) (w 0x4762e582df0006 0x10f4164811902dd 0x1f7449d88071122 0xb7c001849b023a))))) (q (q (q (q (w 0x29415b81b8823b 0x22ba052c2df02ca 0x27944b98ce103aa 0x22445b886af13de) (w 0x172c16f811d014a 0xb2459e8966814b 0x126c3ff8119087a 0x2b7a08cc9330f9a)) (q (w 0xb4c2fc8b410896 0x265c36389ef0efa 0x2dc409d814d0d5e 0x222412f81190d36) (w 0x2944b687cd1202 0xc05188b70b96 0x200a051c00505be 0x29616f80031bb6))) (q (q (w 0x1ddc4d183f116b9 0x254c2d486430d5e 0xb7c0d9849b1226 0x16fc48489370faa) (w 0x4660018803087a 0x12b408c80a51155 0x10f41648b3d12e2 0x25a416f80031006)) (q (w 0x324c6d884c0814b 0x265c4d2877d0ba2 0x98454e86710d6a 0x248c27583491756) (w 0xc15b81cd0272 0x24dc3ea82df0366 0x190a08cc4ad1212 0x254c35785a90852)))) (q (q (q (w 0x12b408c88ab1346 0x46605085bf0006 0x22ac4d1899107e9 0x4644b885a719c2) (w 0x22342df80a50142 0x14051897912d2 0x5b4170400585be 0x1e0c3e889050147)) (q (w 0x2a943bb89ef151a 0x2dc2052c5bf0a3a 0x16fc09f88cb0f0a 0x161e680048233) (w 0x17e40c9855109c9 0x4764d889ef0532 0x1fa209cc3e71345 0x1ba09fc2c90582))) (q (q (w 0x2192037c1430136 0x184400241558312 0xdbc66e80058006 0x5be2d48c7682d7) (w 0x1e2436d89bb0509 0x23e42df88cb0f22 0x255c3e28953125e 0x6e61608cce8343)) (q (w 0x13243c4850f1865 0x200c0eac5bf1196 0xfbc19081bf100e 0x140d0813f10fa) (w 0x21f20d0c00305be 0x10a42de81e38582 0xb7c00181a10b52 0xc30c80030c22)))))) (q (q (q (q (q (w 0x4d449780788343 0x268c58d87511c8e 0x1ae436286fd064e 0x232c3c8878d0db6) (w 0x462109c5570b7e 0x255c3e2892f11f2 0x1e9c44c8118847f 0x268a08cc8af113e)) (q (w 0x9862df88cb0f0a 0x9f60e68c310fe9 0x1e4436d89db0649 0x227445785bf1196) (w 0x2a9213ec27d0fd6 0x1b443bb83250aee 0x1c2df821309a6 0xb7c0d0816f04fa))) (q (q (w 0xc0b789530006 0x16fc143416b82d6 0x1e4c3f887f70fd6 0xb2415b8803100e) (w 0x6cc001849b02d6 0x254a0b5c1a105be 0x5be0b581a1047e 0x28408c8261000d)) (q (w 0xc2148d7b0342 0x1354357411985be 0x16fc09c89a307c2 0x35ec08c89791156) (w 0x2840b785a90852 0x68416f800302d6 0x2b5a08cc0030c22 0x143c1a18aa51526)))) (q (q (q (w 0x4620b5c4c9099a 0x200208cc0030c32 0xadc618816f8126 0x84e16480928343) (w 0x6860d088a90fd6 0x3f409f81bf02dd 0x4fe1708cd281fb 0x126c49a87d112e2)) (q (w 0x1e4c3fb813e82df 0x5bc04982c91006 0x97424d85bf083e 0x4640d0832101fa) (w 0x17cc00182df000a 0x84c4b940fd87de 0xc2f980fd100e 0x3f608c800505be))) (q (q (w 0x78c2f980930e59 0xb7c00180050232 0x4ec0a68c388127 0x11c422f83270bf2) (w 0x7ec4e986d30f12 0x24d43e8890512e2 0xc0e68ce11242 0x16fc07e811905be)) (q (w 0x164c0b5413b8126 0x2a943c186b90dd2 0x6ea09fc8ab1542 0x17e414281930aa2) (w 0x1b543be874b151a 0x23cc4d889ef0ade 0x1dac3578997003a 0x4ec09f825d1346))))) (q (q (q (q (w 0x28408c80050b7e 0x184400380fd0126 0xe00186190006 0x228a002c77719a5) (w 0x243a049c8451452 0x16d439640fd8006 0x8c455e821a8233 0x17e42b983248277)) (q (w 0x1ddc3c189ef0db6 0x5360a6818e827f 0x73c03f82410d19 0x35c5d8829480ff) (w 0x5ae1938de900ba 0x25604a826304f5 0xad40b7c08f0e59 0x6861768e32831f))) (q (q (w 0x35220ddc36f1a45 0x16c454241bf8782 0x7ee2d88dd683c7 0x37aa109c5b11b95) (w 0x17546ea423f8562 0xa16179848484fb 0x1d32143c5a71a55 0x10fc0e042cd8676)) (q (w 0xb7e6e286fa8383 0x4c2170c4ef1af1 0x10946ce41318b6a 0xf0627c88368677) (w 0x8fa1e6cb8b0e09 0x54c1b1423f8b6e 0x39611680e486c7 0xa5219dc5b50675)))) (q (q (q (w 0x26c4090811f1532 0x65c5d0411f93de 0xf5e4f789b10ab6 0x46c564858d0529) (w 0xf9e4c186208237 0x2be21f8cdd91af5 0x52c06243f5942a 0x2bb42fe40c588d2)) (q (w 0x33121fece530916 0x23a20fc2ab0b6a 0x1b6c57b42ab8556 0x278c0be832c88bf) (w 0xc447417d8286 0x994585876e88f7 0x8400f84da890b 0x129e05b8bb48943))) (q (q (w 0x9bc07e8e130511 0x13b471c44af8fe6 0x12d61d58bbe8967 0x229a269c0fd0f85) (w 0x135e51482370ca6 0x30b226dca290a75 0x10e425784db0fae 0x350a26dc7f309a6)) (q (w 0x1f4c59544e58452 0xc8430c84db07ce 0x2d42ee84390be6 0xc8401b87f309a6) (w 0xf9e0d987f30be6 0x13140e583730b05 0x1b5c52686990e0e 0x14840bf86d30daa))))))))) (q (q (q (q (q (q (q (q (w 0x28a44c189728397 0x186430888af12f2 0xc840d983e7006e 0xde3f984af0be6) (w 0x16f21f3c79d1859 0x2d421c83e719da 0x243c3f984d3006e 0xf9e16187f2806f)) (q (w 0x26ec6258bf31a31 0x12be3c887890db6 0xde01b83e7121d 0x14742c88b231549) (w 0xf9e2df84f717a2 0xfa463e808b0271 0x115c09441398b7e 0x16fc1f481391a5a))) (q (q (w 0x10f433241398b52 0x13ae0c183e689b7 0x242a27ec2b913e1 0x140e43e818307ce) (w 0x1d7c55280a30f05 0x21043cd883b109a 0xc84332849b0a06 0x199430c887d0be6)) (q (w 0xdc3f985f30642 0x4e44a940a38e16 0x5946bd85039156 0xc84332861909b6) (w 0x2944b845058be6 0x18646be849b0a0a 0x17cc19086650146 0xdc3f984d310fa)))) (q (q (q (w 0x2c6c03c8750814b 0x1b6c35c86c5064e 0x229c13088cb0f22 0x24cc4b389691af6) (w 0x186405287cd1202 0x136c2df80a31afa 0x21f42f983210cca 0x1e601b87f309a6)) (q (w 0x8dc6898611115d 0x29651e8b1a8147 0x184400345059302 0x1fcc2f983210cca) (w 0x26646a7407980f2 0x176c1ac84088a6f 0x34a2204c59d0bb2 0x186418fc31f1212))) (q (q (w 0xc843328e3d042e 0x1fcc269887d0be6 0x4e44224217806e 0x136c10b8e3d106a) (w 0x134c43e85f30642 0x9e210bc0370fe6 0x1af44bc899107f2 0x22bc12e8b571452)) (q (w 0x21f410b88511c7a 0xdc3f984d300f2 0x17cc19086650c22 0x8dc29b42178fe6) (w 0x1f7c6cc895684f3 0x26f45ae43f984f2 0xf7229bc457064a 0x2f4271836907d2))))) (q (q (q (q (w 0x26c43a587510326 0x169c19284ab0da2 0x14dc3ef8973115e 0x17cc190866507f2) (w 0x17cc26d8a3b046e 0x2a921fcc32110fa 0x6f43c1836914e6 0x169c2df8139189e)) (q (w 0xfe44b889791156 0xc8443e85f309b6 0xc842f986650c22 0xc842f986650c32) (w 0x1d2c05685f8837b 0x16fc00289b113de 0x20d4425861110a2 0x199410b8e3d037a))) (q (q (w 0x17cc01b87f310fa 0x2b603c84d30642 0x254c63a81d512ad 0x143c6a741bd98ea) (w 0x64c0e784c9043a 0x25cc00289b10e96 0x18440de888b1152 0x35f46bd86650c32)) (q (w 0x134c03c80ad0592 0x17cc19087f309b6 0xe4201bc90f006e 0x265c36a8af50ede) (w 0xeac27f86f90122 0x2a942f184630bf2 0x16fc57587830f22 0x2462ea8ad080f3)))) (q (q (q (w 0x14741d88c330d2d 0x22c22c80e6815b 0x6f601b81431442 0x2e920e7c1930371) (w 0x33c414642178a56 0x17e424683da8723 0x12bc5478c2915fe 0xf421d8c1510b7e)) (q (w 0x2a3c61480c1091a 0xe421e8c1510c02 0xc44143db85f6 0x145c222847887f3) (w 0x11162c98dcd0d66 0x11665528737143d 0xdda257c0030f85 0x89c1e444db8976))) (q (q (w 0x14de28e8d4f1852 0x31f229dc1430c01 0x16f22acc4570172 0xd162d58435068a) (w 0x2c322afc7091299 0x208413782ad05f6 0x2c322b1c8851c76 0x208c5c9826f055a)) (q (w 0x157c2b1456f910e 0x158e27684d10366 0x33c1ca844f17bd 0x33e21383e917d2) (w 0xdac2f983450ac6 0x1864446444f89a2 0x113e22784ae8ac7 0x15663c185590bc5)))))) (q (q (q (q (q (w 0x113c2b8cc670e85 0x12bc06a84d106d6 0x35344f1444f806e 0x18642af45738a3a) (w 0x15d601b857312a6 0x36fa2bbc0b71441 0x20622cac2ad0b56 0x21f4510859b816e)) (q (w 0x24a22bac4af0aea 0x2fd429d459d884e 0x18644438dfb0a77 0x4142b9859d111a) (w 0x16ac1f48dc70072 0x1674257459f884e 0x19841a680ae8b6b 0x33540958377017e))) (q (q (w 0x26ec33786ed19fa 0x2c5430086d30daa 0x54457f8223046a 0x1864067888706c2) (w 0xfbc2f980ad111a 0x13e401b80390b7e 0x2be440887b0f46 0x371c05fc4811b31)) (q (w 0x136c2f045b787d2 0x1b4c36a89bb0dda 0x33c4438361162a 0x16d440780af0b6e) (w 0x16ac2ba84270b3e 0xe42df84af0be6 0x254a057c4f9006e 0x2572067c61906fe)))) (q (q (q (w 0x1f4449a89050762 0xec40d981ac8763 0x2b601c84f9015a 0x24d44ae83d11151) (w 0x6140ba81ad0fa2 0xda406788f9015a 0x18ca056c0390366 0x118c5ce86ff16fe)) (q (w 0x1a642fc826704d2 0x1b544f7871f1376 0x145c067c6d10da6 0x1f5461483270a52) (w 0x15cc4558909126e 0x20a20c2c5bf0286 0xdfc1d8c88d1436 0xfa46e38619030a))) (q (q (w 0x28420c2c4270b52 0xe42df88a50a76 0x23f449880ce87a3 0xc9c29485170f92) (w 0x50c1e88c290e12 0x33e1bf84f90b7e 0xf4641180b706b9 0x5445478bf50c01)) (q (w 0xb2c06783d109b7 0x371c1b58185167a 0x109c1f485a918ce 0xe427c80af015a) (w 0x6cc25780d50642 0x246a056c44f006e 0x22da057c4af0b3a 0x145c05b8389166a))))) (q (q (q (q (w 0x30a440d86d10a52 0x24740a88709162a 0x1394491885f0c32 0x23b4057889d06fe) (w 0xdc22780ad10fe 0x16542b140ad895e 0x1e0c36d8a5e815f 0xac0de40cf94da)) (q (w 0x211c0678867049a 0x1c241568105006e 0x33e442816512a6 0x33c44285771041) (w 0x20f2057c165015e 0x12bc057872d19c2 0x50c40540af815a 0x16746bd8832819f))) (q (q (w 0x2b425780af084e 0x61630c8952815f 0x330443241bd82ca 0x93641089ed016e) (w 0x9321c4c2eb1619 0x93601b855f1496 0x6f41e8c845110a 0x113e596880a837b)) (q (w 0x14ee21a82c10d05 0x22122afc7770ce9 0x6f41e888450a76 0x30a20dec0ad095e) (w 0x20cc3af8a1b019e 0x2ec41a684bc819f 0x1c7c39a805d0b22 0x13d43bb877d044e)))) (q (q (q (w 0x21d45528d4f1852 0x1e8c43d888110fe 0x2cf44c582c10a3a 0xfa46e38619019e) (w 0x319c1b584270b52 0x3954373405d81aa 0x202c24589b105f6 0x1c2454786d11062)) (q (w 0x20d40a8832713da 0xa62067c833108e 0x27bc05e85f90416 0x14a428b83dd1362) (w 0x30a4245848d0da2 0x5442b68a8f162a 0x21ec43a88870c42 0x17459e80cf0582))) (q (q (w 0x319c6e3836b09a2 0x6f421383e90b52 0x17cc19080ad015e 0x16fc257803701aa) (w 0x2b62408cac80bb 0x2bec60140af8682 0x2ba067c23706e2 0x31d20dec7a5086a)) (q (w 0x174385420b8582 0xd361148afe80bb 0x28aa02ec05d000d 0x27bc4d885cb0096) (w 0x4ac50e83768097 0xdc601c866f0dda 0x242a1e8c2c11679 0x29d4193453b8c32))))))) (q (q (q (q (q (q (w 0x14ea2b9c1430132 0x1741f3c18307ce 0x7447c8cfa8aeb 0x2a3c30086d30776) (w 0xe447b8151162a 0x246c0c185bf006e 0x20922bac05d0aea 0x15d44a74595815e)) (q (w 0x167e30c88aa8aeb 0x16d621a8d7b1089 0x13d45528d351b99 0x35ec42645c78a3a) (w 0x30d22e4c4350c32 0xde211dc23b07a6 0x642010c0210036 0x2a94644846304c6))) (q (q (w 0x1b4c4c889bb04f6 0x6240a18099064e 0x20fa131c179031a 0x16d425743799af6) (w 0x1b4c58a45b58aea 0x1f144a685d199f6 0x17d647c892f0b7e 0x54406c45fd806e)) (q (w 0x16fc54689310f1e 0x33546448aa881b3 0x1b4c24689bb154a 0x1f144a68b15151e) (w 0x6340c485bf11f2 0x17f62fe80d902f2 0x15d402e85b5006e 0x6162e381848b6b)))) (q (q (q (w 0x18ac3bb80c10239 0x59429b8aa512a2 0x1f1430c89530a3a 0x16fc451892f11f2) (w 0x6140c6817906d2 0xdc2da85fd1236 0x4764a7857500ba 0x23da0c2c3431839)) (q (w 0xfa46e3803909b6 0xf9c01b84270b52 0x1ee42e8891c8a6f 0xf9c29b891711da) (w 0xf9e2df80370306 0x311a29bc5c70b91 0x8bc3c186310d72 0x147429d457594da))) (q (q (w 0x14ee3c489bb154a 0x16dc40583bd04c5 0x14ec6bd879b1076 0xf9c2d48427006e) (w 0x14ee257805d023a 0x109c29d853706f1 0x12bc02e811d07ce 0x26ec7168c4886f3)) (q (w 0x136c36980311322 0x20fc4238537962a 0x35ec420879b1076 0x17401b83e706f2) (w 0x16a41f48dc70b7e 0xde6257811d084e 0x9d419081b31b29 0x98c056881087cf))))) (q (q (q (q (w 0x227c30c88ab0b8e 0x2292056c7a71132 0xdac1f380ad0a6e 0x227444f88990f4e) (w 0x16fc06a837918ce 0x371c02e80370272 0x47421385a907d2 0x2bac2ac40ad895e)) (q (w 0x9d406a80af104a 0x16a41f48dc70b7e 0x109c49989010f9a 0x12bc08e80ad006e) (w 0x136c4ad437980ba 0xfa46e3803906f2 0x109c056891f0b52 0xde62578037023a))) (q (q (w 0x229c1bc8d7b1091 0x4742138139015a 0x176003805d095e 0x2b60a180991cad) (w 0xa82052c0a51629 0x9e44a2411d81a6 0x2345b942a18006 0x5aa1bccc4719ee)) (q (w 0x1e4404e86db0d8a 0x5ae2df88cb04c2 0x208a130c5cd00b9 0xf9e44389f305d6) (w 0xa9a29bc48b17d1 0xd14130453b86d2 0x1940a18c7e868b 0xfa42d483b18762)))) (q (q (q (w 0x95c4b888ab12a6 0x168a12bc83d086a 0x133420084070812 0xa62200c271166a) (w 0xda40c983e918c6 0x154426e84df0a9e 0x27bc5a085f90916 0x8a419286d11362)) (q (w 0x16fc13c88ab10da 0x101e21a85a70802 0x101c418813b1099 0x10d412b85a70802) (w 0x1be4279817084af 0xeac221891b11f2 0x15746ad82691522 0x1a6436989bb1586))) (q (q (w 0xef44d88e470daa 0x8a419286d113de 0x95e30c825682e3 0xb2c30c8b3d0899) (w 0xc8412b883310ea 0xdc1a2843501aa 0xe3a12bc26100ba 0x1c1c1a2c1c90326)) (q (w 0x222c36a86d70d32 0xe471484fb064a 0x21fc419888d1a4e 0xdc2d586191252) (w 0x22dc130843500ba 0x14dc718438f84ae 0xdac455819b168e 0x9e44b843ab9c52)))))) (q (q (q (q (q (w 0xd12200c6190756 0x8dc2d3803909f6 0x21b45968828868b 0x164368876f15ee) (w 0x169c30c82791156 0x100621a85bf0802 0x1b6c4188af7089d 0x232c48187910462)) (q (w 0x202c5968830880f 0x1b441928af70462 0x101c42585a700b2 0x100441a8619109a) (w 0x222a200c4350b7e 0xb2c30c8b3d0756 0x22dc1c784011066 0xdc06a832104ae))) (q (q (w 0x95e130843500ba 0x23cc107c5bf041d 0x31d4264850f12a6 0x10d430c82c10b7a) (w 0x50c0de880e871f 0xe3c43e41bd864e 0xeae2d48a08871f 0x98402e838f04ad)) (q (w 0x202c22f879084af 0xe3e2df81f11196 0x24143e88079104d 0xe3e1c7884b126a) (w 0x10062df81f11089 0x2fdc20087d3015d 0x12dc1c784810812 0x9cc2d58037086a)))) (q (q (q (w 0x374a057c6191216 0x168c20484078956 0x1864057853b07d2 0x10d42f985ab04e6) (w 0x100409c8834815f 0x212a0f8c5bf03e2 0xb2c59e81f104f2 0x35412b8275015e)) (q (w 0x10d402e8321006e 0xc7c4b841f184c2 0x2cf40f8831f909a 0xc8405782cb0c32) (w 0x10d402e803701aa 0x2be12b827504c2 0x1e443c483e91b35 0x97c2df89e50802))) (q (q (w 0x112c046862883e3 0xb4c5a089c30242 0x60436389ef1322 0x380436886d302e6) (w 0x212c48287d115ea 0x16fc1c7810503e2 0x23425a417384be 0x2a9453581210896)) (q (w 0x26ec1698b411386 0x1b4c36389ef1322 0x7c612f85bf0da2 0x1e423285b71c61) (w 0x213449b89090faa 0x10d430c84b702e6 0x50c04c863c80f3 0x186429a8218871f))))) (q (q (q (q (w 0x2fc1b442198b56 0x20c44058219017f 0x17cc09d82790f3a 0xa405f4401886a) (w 0x20a46fb886d0432 0x186403c8401109a 0xe3c21a85f30b56 0x2cf40b9831e80f3)) (q (w 0x22dc03c82cb0c32 0xdc06a8321015e 0x98421a805d096e 0x309203cc25704ea) (w 0x7544a840af886a 0x10d46bd859e817f 0x1244328871c82e7 0x3044a884d50892))) (q (q (w 0x27bc3a88b410186 0x16fc0b980051362 0x2bc05f849b07de 0x95c01b80d506d6) (w 0x98421a80791af6 0x16c00240bf80ba 0x169c6bd85bf1136 0x95c03c80bf086a)) (q (w 0xe22002c26100ba 0x2f3202dc273055a 0x1e648e88870072 0x246c27f8cc30bd1) (w 0x23e42f384a912a2 0x27bc2fc8b4108de 0x1e442340bf8b7e 0x19bc3958b07017e)))) (q (q (q (w 0x1b4c36a86d91376 0x208403cc3270da2 0x221205fc42710e6 0x109c05f805b80b6) (w 0x16fc0a18cf8817f 0x16e02d882082e7 0x2fc26e855102e6 0x2fe2d5842706d2)) (q (w 0x17e41bc855d18a1 0x1b4c4f789911376 0x23e43e281d58da2 0x16fc4a68b1512a2) (w 0xde41e4421981b2 0x2b4c19387c911fa 0x1e4436d86b9162a 0x86426e85510bf2))) (q (q (w 0x16ac05f80d9108a 0x2fe21383690b7e 0x1cf44c3817116d5 0x2c5454786d11362) (w 0x254c48d895109e6 0x253445189510126 0x211421380bf0127 0x109c1b480bf035a)) (q (w 0x50c0878600817f 0x9bc15680390b56 0x8a41d1876e821f 0xab4279810f0ade) (w 0x2474443895d0072 0x4aa087c2190b56 0x19bc48d888516a6 0x43c0b8cb150daa)))))))) (q (q (q (q (q (w 0x28042b7410f8432 0x359c1e4417182e2 0x270c55687c911fa 0x1ae458a8ad3064e) (w 0x3642fc87910db6 0x13742a8817302e2 0x16ac1b485bf021e 0x14c44a8410f907a)) (q (w 0x2c5436889b11146 0x21140d68171929a 0xda405f88b7021e 0x98402e8037084e) (w 0x50c03c40bf800a 0x1e402d417387ce 0x16e10c817302a2 0x15942638d0106b1))) (q (q (w 0x16ac26e86210b0a 0x16c422407984e6 0x17cc190836900f2 0x17642ed8dd080b7) (w 0x16c1f480798b46 0x211202dc5ab04e6 0x367c31040938126 0x24c0b9c5a709ba)) (q (w 0x16c2f9832106d2 0xb2c13880788127 0x16a4633836b167a 0xc8402d809307d2) (w 0x362c5f4405b81aa 0x1e62d583e91b8e 0x221c049c03909b5 0x7c210cc83310fe)))) (q (q (q (w 0x97c2df86d114e2 0x8a46cb41f1871e 0x7c458a8325108e 0x18841f4821901b2) (w 0x43c1f48dc71252 0x43e2f983210b56 0xda4422817302e1 0x1dba0b8c5f30642)) (q (w 0x211c43380590da2 0x24c44e4173914a 0x2c543688059106a 0xdac31089c902e6) (w 0xfa42d48c671b8e 0x16c45b810f02e2 0x3542f98321017e 0x9842df805d006e))) (q (q (w 0x1014510405b800a 0xadc6e040939af6 0x9c42028288817f 0x13fc628410f8582) (w 0x59c2fc808d0c56 0x27bc4dd8c090022 0x9740528c29166e 0x23e43e286d10da6)) (q (w 0x5442df8b151146 0x19bc36a8b1482e3 0x161c0eb802b01ce 0x9c595808b0992) (w 0x6e4160810f0c42 0x25340a88171110a 0x2fc06a85f301b2 0x4e4443410f8642))))) (q (q (q (q (w 0x342a10cc427114a 0x26ec133826918f6 0x1b4436980310e3e 0x21fc4298b1509b6) (w 0x220443a87a310f6 0xcfc63340318b7e 0x35405f810f04af 0x2c540f88884817f)) (q (w 0x31d404980d911ee 0x1cc0dc410f856e 0x1b4444289b11146 0x36447b8b1502e2) (w 0x227c0f8407381aa 0x272458a80310272 0x371c16086210432 0x109c1f485a918ea))) (q (q (w 0x2fc45b810f00e6 0xc84130800500b6 0x1602e80370be6 0x1b5c34c87070689) (w 0x1400340318daa 0x9cc08e82a2800b 0x16002890e80b7 0xde202ec17f0699)) (q (w 0x98c2b940739322 0x15d436d8ad4817f 0x6246a18783043e 0x14a400a40d994da) (w 0x9942df8c29064e 0x145c0468654802b 0x3024368818d0a52 0xc9c0528c29151e)))) (q (q (q (w 0x43e0a885bf04ba 0x476297851b0dfd 0x34c28581eb0551 0xbcc13e85f105b6) (w 0x5c613985d50906 0x222427c803900b9 0xa140b841eb9066 0x120c65641718b56)) (q (w 0x256c04c812a84c3 0x1b540c187530cde 0xe4439832d15fe 0x20a213ec1bb046e) (w 0xa163078b631622 0x9861f48dc704c1 0x345a18fc6110671 0x31c21a6c2310312))) (q (w 0x26445a4359867e 0xc8418f888286f3 0x362218fc0030be6 0x319a1c4c3e90b52) (w 0xe3e1658b3d06d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76472380361392394800988312),(1,136897721180225),(2,138551887913025),(3,2064508),(4,10920940892388331929605),(5,34155881083312061513179161),(9,9187446936989941137544),(10,172884213632017101502287249298222984986652),(11,127241951433774327643832325),(16,1477237857751474183),(24,6511270046735665525941455670288409),(27,8523358232),(29,9740061028098951421956),(30,1878068670753316884),(31,828759099802067089),(33,7416419876731041923217),(35,7969898772232433631384),(36,60453080175277038141374608),(37,8377170021392622506959848631394359),(41,1582216129874555527191914881269764),(44,124830667713696068486520887),(45,40878426354490770703382073526501834904),(46,31435797845041965414219784),(48,14942214005766452543494),(50,8377244298097395597152883340402729),(53,532372554352735999789439778950),(55,3136239252896628285462),(57,126045163706886332063358982),(58,4259864304157792973969820081943125954356363268),(59,8412724156710349512773),(60,628948803854358431068067512503),(62,128451320029296518781566984),(63,6789181034780524003462),(64,851283146057941036),(65,72845197015620544632070284),(71,8523251547150365376681),(72,1139536614571597997),(73,9187509990132295311529),(74,169330495365139),(75,10330361346456203501573),(81,5050877119337644450644765186629673),(82,3578961114515558924313),(85,1135044007644069960),(86,292764215905853465),(87,75263934274234866585747608),(89,42208039755684025570193541756507275412),(95,172884213631987387314529993785947828985862),(98,34155733455309678701838365),(99,405353655156563991),(103,34155733401264833905893401),(104,74356907868128918665347224),(105,117658147291287),(108,21104029984373460365543212132409221126),(109,2398315447851960950793),(110,1121528262100975728),(112,309521886043794948981476851748),(113,153933305774087),(114,4685981958111746170921),(117,309521886228262389717431394345),(118,7969822186296669536391),(121,2695449),(126,8523522113),(129,119857371897885),(135,21104029984379203427269169374581432326),(139,8117414157133011845148),(140,16577388646),(141,14094708658021261910047),(142,123315045777652445849600045),(143,1860056468783620123),(145,1585320401322631191),(146,15975303723791711158294),(147,7969822189595405746312),(148,226507784929372),(149,84628386370172851560062996),(150,1711436586065551445),(152,69822550470239837350150313),(154,1612349146718330947),(156,616559429491437855118312529973),(157,572025879736623149),(159,14056991008397147840577),(163,227057674961006),(164,12987016787981905403921),(166,1441214007527809041),(170,963864885035704357),(176,1008911880453062808),(178,572025879736934501),(181,172884213875438203187128714270538220118022),(182,8782563163358306724129485451665414),(183,7010591510958326489190),(184,5132066188548827254780361274794136),(185,334876235052292150876073685988023334346811),(190,96720412005798554229776409),(194,990910679707459653),(199,7010587004609315938406),(200,11419197076555677939049360733958707010131013451780),(204,111225344864159682825560109),(206,17613609697087759711067297850243203076),(207,108203030288100962167349295),(208,1139514622123343916),(209,6004321182859828938082193601011720),(212,100616656707686),(213,32519827695370398645336601050457457119171851878404),(214,1121523314097307816),(215,126455314186407),(216,126456052408487),(218,1387155418165714969),(219,97020097508255225272934409),(220,9187379368149975875736),(221,1026913081601368137),(222,792356889076908585451902107673),(223,136903493476536),(224,75264044941181911750221977),(229,794791661212995920788770365481),(230,1121520015763759273),(231,9187379368149975760935),(234,3579442488578222994111845616877677842111078406),(236,101167216934956),(241,1148520721666203798),(245,4624835098824301534770690011693081),(248,794795893228024235897945235481),(249,111225344823623436009480237),(250,1445724208050642973),(253,1148520721598955670),(261,1121514519010910377),(263,572025879736975463),(264,76171182108830288487374888),(265,140201826934967),(267,309521885785522502704942096409),(268,5050874653434487722941835539095648),(269,1711437685778685997),(272,111225344864159682825412653),(274,21103786607843360405955800021114101766),(277,90673421170501635002310673),(285,37783433377473434969710609),(287,968380035307593881),(289,869292046472691846),(290,1085464828586475654),(291,869292046204256390),(294,41376765158459443310825728443153162305),(295,37783433377477285340905520),(296,562212435567377803188821720758345690824708),(297,869299743725060230),(299,1121514519010918552),(301,4868362670610319760779257222135948),(304,9335160505567052210333),(305,1416267478073240676880629709094489013367283718),(310,8052894075869057111319084940705796),(315,38387896287255459245973545),(316,8449180811638711263273),(318,37887541555616325828079167475038887961),(322,344407132170193629358843139678956301787144),(323,1121526614846857382),(328,89464347903039054343880729),(331,1396146124611698710),(335,855785096552431766),(336,616566683562859873357600923689),(339,9372067517708566831302),(341,8523251546600475345065),(349,7121258459103539544200),(358,250093812170447533423001124868),(359,107598567378293647781240873),(363,8412278309691880546345),(364,855787295844155546),(367,4361195967071186534164319375302816),(368,279807698323495990643430916169),(369,1148520721598988442),(389,869299743993495686),(390,226505905414169),(391,130857387614409),(394,9076640358562769789097),(398,111225861386506744732852297),(399,9335174014164561551425),(409,67),(412,9371954912322101698613),(413,8523364153085176258743),(414,1613958),(415,199),(416,1728646),(418,61150492015912774527340467547283988505),(421,1603340847951945795),(422,34155880939179279372230681),(425,11953868503918762827780),(426,11953940561512800755716),(428,9076770979996407087256),(429,116561924391109),(430,8412688192243150422164),(431,8412688191692790612104),(433,508960090381361169),(434,21878325319),(436,14362935495),(437,15436677319),(438,15436792007),(440,573071399371419777030847208853865656295449),(444,19647000126294062669209625),(446,8117526774615044055188),(447,4686036006804832919593),(452,9335174015816044077239),(454,767597181486169334589847724087),(455,41376602901658494877112985247594905752),(456,846777897163399252),(457,1679494),(460,1794182),(461,1925254),(462,1135036313747824796),(463,128657491853447),(469,9187451444438664528022),(470,1876102),(472,1508155222088005406100696445062091585355243730238414594073),(476,794831862682025160520887541801),(478,25636626511),(479,11400556238304780255240),(480,69288058043844768866875220448814374918),(481,1144037465621479582),(482,1080995317913796782),(485,1950141658691985449),(486,32154452271064085514196671098464081357266514739206),(488,1121523315305259177),(491,15237582624162864029737),(492,1603406818917769252),(493,828761848849604692),(494,67103352950441143751065734),(495,16040960191),(498,38387564200849226951254045),(501,1126035161471426738),(502,628947897159993720095179522198),(504,1121523313090568345),(506,11843318655411913564192),(508,9187433410792929108020),(509,881516070650823149021578166292),(510,1022653933388865961937175830583),(515,1108009218224087253),(519,4645228937543838266731478532915352),(521,34155733455309678701781017),(524,999917878962077846),(527,8523220020303370723478),(535,14563876936),(537,8301994210404001357972),(544,12544222866021097381913),(546,11602063184463198167064600670985880220897066123292),(552,9076793500193768792262),(553,16644726868),(556,38388006945228295068098601),(560,1582191373794258791633498526580740),(561,208915598630941),(569,10957874945921974403120),(571,119697676230353639839383581),(572,2150173130585465956269840052797468),(573,810717757619839028),(578,3800322045599231090729),(585,1576329145188302878),(586,9408852906269715611798),(587,1008928926708973726),(588,169882130325545),(592,1612345848116297735),(595,959367887982076061),(599,136903425777729),(600,4686036006804832919597),(601,4612235514213554298921),(613,132506520682669),(617,14228119617),(619,564555668724961877786416914473),(620,983017480915911197967628943364),(626,4686036000205347069993),(627,500950147445493340739928194793177233260592),(629,4686036006804832821289),(638,1121531561441157273),(641,5050914267817976309985152412287029),(642,4169256924874264649764),(643,124826092376219787239112746),(644,7),(649,208915598811243),(652,13134563722822712401961),(664,1396172513293557801),(665,76776124719558513741570246),(667,1121514519011049567),(671,99516339626008),(676,1387176308752285716),(677,1135039063399366828),(687,1855551774141587557),(689,1121520014353891380),(691,1148553161084821670),(692,1148548761762881719),(693,1144046262788374702),(696,1121513418492657816),(697,292763115253375001),(699,1121513417486016669),(700,37726371512884956802973384372658518878577282498566),(714,68917073725761658750271516),(715,1121514518205620405),(717,117110136283164),(718,1121514519010926773),(722,16712130686),(726,9408879927867479761046),(727,9408839395470833500310),(732,34155733401263734394265625),(742,15369666760),(745,2292179711696774761222180664901661),(762,4543789627942795231404044847448089),(763,1720444885033402462),(767,9408879927867479736470),(768,292751569643028488),(769,77078208586985036366405785),(779,1481701871268823048),(785,207996898847158477818741964804),(786,14352044320389790793794),(787,14499438098204019703812),(788,1825580282690812405835944039596036),(789,14647012050793696116740),(791,14794766178158820032578),(792,14610172612439680614406),(793,15089733908562725355524),(794,15089787958356128956422),(795,279804977834492407918379769892),(797,93394131737694472273362980),(799,3514709),(800,3547417),(802,193140408490553001469529890820),(804,3350793),(805,436900846270685209),(806,129660245848911147956273160),(807,14462598659850004201478),(809,4686036006804967432240),(811,3726625148993387438105),(812,128452869835063674763231274),(817,7748648061242731082292346909351991),(818,139653010686105),(819,1121497472754581532),(820,136903694680166),(823,3449113),(826,1711436586065731685),(828,3219739),(835,3547421),(836,1715938534814793778),(838,95668115996806),(839,1441214009675620369),(841,519972560624360835845756011787314062819334),(842,1337599329254555670),(844,3449129),(846,3547433),(847,3219755),(848,16980582464),(850,3350827),(851,3416365),(852,37783433323401100503883788),(853,3547437),(856,37782510914142569163333649),(860,3547445),(866,3547447),(867,3383611),(870,15237582624166152822854),(871,79),(877,3547457),(878,14499618272979467206722),(880,3252549),(882,3252551),(886,3449161),(888,3514697),(890,2292174757820739162940198795452420),(892,14610298737421724516418),(895,15053020595190753755202),(899,3481969),(900,572025878662881309),(901,1867876),(904,3449173),(906,4612172453921891262489),(908,3791545930403809003446374208012030985399115782),(913,1031445275377049801),(917,3514721),(918,1884262),(921,15385147566807795408932),(922,3449189),(923,3121509),(926,3383655),(928,38387195256958904573550633),(929,214),(932,120960574455942),(933,170427993727014),(935,99516071190556),(936,170427993726998),(938,9076667381809868628118),(939,846777897163366428),(943,8855464068462991482920),(944,1112493574183149722),(945,38387564200851425974460461),(947,1531274456545304595),(948,14647012061241271173124),(951,175926222889001),(954,4612235504314862706717),(956,170427993702407),(957,111225344855152482161369129),(962,3137845),(972,2251510887994791519974630409420804),(982,89464679944432381115793433),(987,2576128492272046993798200480104454),(991,135255433724015),(993,1736788),(1015,1121505170007580774),(1017,1245208),(1033,7121294495048188510236),(1036,1277980),(1047,1026938374327705637),(1054,1376296),(1067,1139547607137124406),(1068,111225861386506195044180016),(1070,1409068),(1081,1008892082800304153),(1084,107599010100150317097525289),(1086,1474612),(1098,1135009372893569078),(1101,1490998),(1112,1121496371229884470),(1114,2398315445104255696916),(1115,1523770),(1116,594280739987388847160165883933),(1117,13208332683067693391913),(1118,837765198806908986),(1119,279807093712908632553433726984),(1121,1261090910939324436),(1122,13134590746069945851940),(1123,14093884496544566927454),(1124,1121523315909402808),(1125,1720444884832100455),(1129,1572928),(1132,4686036000204541804589),(1135,25703227424),(1136,1720444884227678255),(1141,1121523315238314168),(1143,1638472),(1144,137455463710854),(1145,16712130662),(1147,1835104),(1157,1966192),(1159,248),(1162,2080894),(1172,136903694672053),(1174,954858789118541908),(1180,123314344747336099095494722),(1196,34155881083312061513310249),(1202,30528955996465789566951449),(1207,309519165702428380786294333465),(1213,1121528257067319408),(1216,175929444278317),(1218,12987016787980898795549),(1220,1121531561642467497),(1222,1121502422235496621),(1223,1582186420220897410657437207363590),(1224,3416373),(1226,208915598770235),(1227,3449141),(1229,2150158270771006118228631549427716),(1230,103366241173525),(1231,16980517093),(1232,3416405),(1233,169328482099220),(1234,3481957),(1235,4169428086948872208429),(1236,4538385488073688784932),(1237,31435797993673398440861732),(1238,1040449724912943272),(1239,11843278096073809510408),(1240,3383607),(1241,2629943),(1242,31132238179531754008027168),(1243,13134969046789176180772),(1244,959366238378991769),(1245,3416445),(1246,3121473),(1247,4612235510914415599641),(1249,169328750534676),(1250,3121461),(1251,1387164214124494889),(1254,1387137825644060713),(1255,12987070831177568092189),(1256,1711436586065502237),(1257,563000536660877337),(1258,20771236197695339505886262748581797894),(1259,29319587364910404303265800),(1260,9076798002144061595846),(1262,1108012515215204521),(1264,135255433986087),(1265,11806425149668885504025),(1266,1720444884228038715),(1267,1139545959749345461),(1270,4686036000205347069984),(1271,3383679),(1273,136901815623861),(1274,229263543345244),(1275,53171270007002193323556708665327460358),(1276,116010826244244),(1277,136903694680247),(1278,2271892346101135253292025345753104),(1281,828761848849604761),(1282,1661896990164615260),(1283,15503646889),(1284,9076770979996407218326),(1285,2398315446753187594260),(1287,37783101313559911037378585),(1291,1445708813008863264),(1292,4612172457769041264672),(1293,8302007727800892956829),(1296,136901480063124),(1297,2150158270771006118235229424582662),(1298,2029380556482165260308),(1300,4685981958109330333737),(1301,170428262178838),(1302,101716973527080),(1303,116556689047636),(1304,37783433354953238614933524),(1305,959370087072440473),(1306,129757741752521),(1307,27917819952),(1308,16980418733),(1309,15369674953),(1310,2629941),(1311,196267188027424),(1312,107598567396306946577735716),(1313,1720444884831969311),(1314,2292162365120612586711660286345224),(1315,72543814291110806080848008),(1316,170428262178854),(1317,123149664657433),(1318,3416421),(1319,3023205),(1320,1582191373794258791636246970105860),(1321,1878051627853062164),(1322,101166412267655),(1323,136905171460262),(1324,1720444883153936415),(1325,267425577257171164430682325012),(1328,1387138925356941332),(1329,14056905430107817787460),(1330,106179065807071620372715647736749119029252),(1331,129661463554701342867070988),(1332,1878069770600488980),(1333,208915598639163),(1334,1711437685778587693),(1335,8523368657784919367830),(1336,227057338966066),(1339,1535756613347213332),(1340,15384998935372285378580),(1341,609123930057148854766536884358),(1343,106390084321065884673318929),(1344,3137917),(1345,572025879401316411),(1347,9335025397028340605076),(1348,980486898678258051896658460738),(1349,1387141124380196884),(1350,210015244730447),(1351,4686035998008270135321),(1352,208915598639155),(1354,309519165554800374005033672729),(1355,29058670640),(1357,1414200105942532138),(1359,609136322727495085132593160245),(1361,169882936098924),(1362,208915733127276),(1363,111225344855152483302383633),(1365,107599010140683813456879657),(1366,169328750534692),(1367,1121506819946389657),(1369,1121523313090625705),(1371,37783433354953237272592409),(1372,4169428086949006385193),(1373,114861087508179586827198500),(1374,25569009712),(1375,563009331411771440),(1376,563012080190840877),(1377,1396172513025081385),(1378,1121523315238314150),(1379,9187446923244502040729),(1380,1720444884831445023),(1381,1441187618107891729),(1382,940942028867007175288410570788),(1386,175926222774297),(1389,10330505466592283009044),(1390,84628386370159656615223316),(1392,1441214007527940128),(1394,193520556695584),(1395,13134590743870720876589),(1396,1121499673590669460),(1399,1121531560635859097),(1400,7969961829224420925593),(1401,1139514621720625180),(1402,175929444278313),(1403,175926222757913),(1404,12987016787981905764384),(1406,238051851247657),(1407,31434469602905265302405128),(1408,136897654390880),(1411,153933775577095),(1417,250081721547025668301748600840),(1418,175928370536473),(1420,309521886043776930732528926745),(1421,169328482099236),(1422,1531291499445788692),(1426,37782916828106975730884644),(1427,869295895300251796),(1431,7969952814327913685140),(1432,99135754568056224639754248),(1433,2398292919958219440136),(1434,102816485318804),(1435,292764215905927200),(1436,1711436586065600541),(1437,1711436584387567645),(1438,136904701575352),(1439,1121499673456353428),(1440,210015244755038),(1441,12544240884268099280916),(1442,209460522156052),(1445,905324691513983129),(1447,1878069770264944708),(1448,107765025243200),(1450,175928370536477),(1451,1396172513025105961),(1452,13134568226422339739683),(1454,208915733127260),(1455,815235105437220888),(1457,8855464075062946955301),(1458,23689961504),(1459,7932955736791659724959),(1460,9076770979996205891679),(1463,210021687222394),(1464,1387155418434150425),(1466,10994759392781251469346),(1467,14021056788618216644628),(1468,13208440776058035019814),(1469,10920940892388331905032),(1471,89464348029139843910148101),(1473,6287740115727451741438544630120452),(1475,170436516528135),(1476,186923151433795),(1479,99135754491495030974652441),(1481,8264992624863697272860),(1482,8855288435223476666396),(1485,13134568228071808999492),(1487,1711436583582261277),(1489,16175112236),(1491,1040454672580345928),(1492,209461327536169),(1495,4612235510913945837593),(1497,75263454514756167123238956),(1499,136903627710648),(1501,1121520015763759285),(1502,37783433377475084706750505),(1505,75263897236613932058509340),(1506,881516070650823149022048067652),(1508,169882935853115),(1509,4612122914324446879769),(1510,84633994675830989344940040),(1511,4612235516959112183844),(1513,37783433377478385121165392),(1515,37783433336941040000933929),(1516,2892057),(1517,38388006967750141965828144),(1518,314473646385444452012183502928),(1519,68916889258322026468835528),(1521,11363649242107861958661),(1523,1121499123700572329),(1525,176480005865580),(1526,3023169),(1527,11843318661460032880688),(1528,279807093712985193746897698841),(1529,175928370536479),(1532,32702359268957250212440356246034249900080356261892),(1533,34155733401262083516080148),(1534,4169428067157797126185),(1535,4612127416274806808612),(1536,382836208453230614),(1537,1441205211434975257),(1538,1387164214258737193),(1539,111225344864159682825420845),(1540,3578961113415845879828),(1544,84628386370166254490329113),(1546,1720444884026638427),(1548,1416267480067569535053966754091104943032442886),(1550,990910679707459780),(1555,12987016787982039982112),(1556,572025879401078816),(1557,1121531560635834521),(1559,57430765657770610398552216),(1563,1121531561575620792),(1564,2576145827663652890332513010057222),(1565,1121531561441304760),(1566,89464680070535919931039782),(1567,517249969199395741771411336494911381028870),(1569,419240837358325359305714266051415610802180),(1570,119988322805688494725439494),(1573,1441205211434917905),(1576,980563363679120083354257047618),(1577,1121499673456222356),(1578,208915598680155),(1579,1860056473280585831),(1584,136904701427878),(1587,9187446939738518765720),(1589,1582191373794627758048966672064521),(1590,106390084249006641368277017),(1591,2150185509078721673959301611405318),(1593,17114816570),(1594,136903627808952),(1596,4686036006804967432228),(1597,208915598762029),(1598,1121517267924459668),(1600,13577312604388730216457),(1601,107598382910851808959569961),(1602,982954919004746136508650536964),(1604,208915598762085),(1605,11363649242107258019859),(1606,959366238379024541),(1607,1711437685778554909),(1608,10330505473189352775685),(1610,12148170806),(1611,14056991003448674394150),(1612,103915996815404),(1614,38388006967746293205270566),(1616,16711688304),(1617,16711024704),(1618,136902150701168),(1619,13134590746619634556964),(1620,7951650389209365051927854758100998),(1621,13134644792563942072356),(1622,990910679573217414),(1624,136897520074816),(1625,7822284272946888998961),(1626,1121512863770214484),(1627,1121519460839981152),(1628,1121499123834855581),(1629,9187487458390128197686),(1630,17114800224),(1631,102816686710932),(1633,1720444884832018479),(1635,4612235519711247114276),(1636,17114800240),(1637,1107986675685277831),(1638,4381527900319562712592897033412706),(1639,900821091886612632),(1645,12148170810),(1647,1715941284600668219),(1648,136904701305001),(1649,1876135),(1650,9076667381809868628134),(1651,563003285439946777),(1653,99136086636484343517200452),(1656,99516339626068),(1657,66498742336049359281422377),(1661,567611759686263561220191520715571594469382),(1662,517250301749810843667535316035428029693958),(1663,1711436584656314445),(1665,117110539198621),(1668,10330613552982870114321),(1671,846779546632364180),(1672,1878069770264682516),(1674,136903761911961),(1675,2398315446753187569689),(1678,1080989268317118505),(1679,1080990369708310633),(1680,115461271246279345634754612),(1682,8855446054062535483441),(1687,314470926117851349310339678249),(1689,1121502422638190758),(1692,9187491972986214842504),(1693,11400650846886532259876),(1695,176475307679764),(1696,72543814273084859612110960),(1698,37782916796572980434305056),(1701,1121502422705283250),(1705,103366375415977),(1707,89464348029142592689324040),(1710,1396172513025007638),(1712,117108257234972),(1714,34156213156227836360917024),(1716,37783433354953238615048212),(1717,309521886228262389718572482633),(1718,34155733495842075348115488),(1719,1139540462862303419),(1721,1711436586065731629),(1722,1711436585461579853),(1723,21103786615272209641360240988515606534),(1725,136903694672041),(1726,1121523315103834265),(1728,76171514105130436662599701),(1729,139103053717532),(1730,76171514114137639206158408),(1734,16980418781),(1735,594280135451020834569070125081),(1737,76775977105068579482165449),(1740,990910679707459718),(1744,9076770979996406825031),(1745,9187586551327168585897),(1746,1139540462862295213),(1747,1121514519010926761),(1748,75264709028462819206832230),(1749,12581233460404688822340),(1750,3925312312070483527227606915794411110178955284),(1753,16980582526),(1756,1121505171081592934),(1757,16845856894),(1758,11806425167262682292249),(1760,16711852216),(1761,1121522215726776504),(1763,1108004270019068039),(1764,9335047913924751196309),(1766,37782916828106973113630756),(1775,972894631594459270),(1777,9187446923792512253976),(1778,140204443566176),(1779,1121531560635736217),(1780,175929444278319),(1782,37783433354957087979618340),(1783,1585388571379613728),(1785,9335025397028340801693),(1786,14564384921),(1788,103915459944506),(1790,1139545958205792390),(1791,292766414929166368),(1792,4169256927073287872548),(1797,15827815375333176713248),(1798,1441187617906696224),(1799,5071211536932491250450796998221992),(1800,837705268375846932),(1803,210015244501051),(1805,972895729294401689),(1806,1445706063625494548),(1808,9335160505017161965751),(1810,292763115857453076),(1811,21104029974469940051260169932947824646),(1813,1499289),(1818,72543444838240598622642217),(1823,1387164214124453908),(1827,20804198407),(1828,1387155418165714973),(1833,1022608296107134116359058743351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25421d1c0031279 0x20ba1e4c8451452 0x2fec57f808b166a 0x21140a88039046e) (w 0x18444a689530376 0x6821f3c60f1236 0x9f442241a183d6 0x68617988730342)) (q (w 0x256a0f5c27d1109 0x8dc57f818317e2 0x5444a644018072 0x17c428788850802) (w 0x21140dd81eb0906 0x246c4a985d50342 0x6861d183e70c22 0x247c40d81830ae5))) (q (q (w 0x183c0d041eb90fe 0xf9e00189448343 0x12a2200c23712a5 0x19344a68821020e) (w 0x254c451846107a6 0x2f340e4801111f2 0x1a6439583bd01ce 0x1b5436c89ef0cde)) (q (w 0x2bfc1958b330da2 0x41e01c88730802 0xa2c2d085bb0815 0xbfc24183ef0722) (w 0x12bc68e8107016e 0x246c30788450c22 0x253c71a88848517 0x10060a88dfe87a7)))) (q (q (q (w 0x1016446895f16c6 0xa2e14583d31089 0xa2a204c1831559 0xefc204428b8c1e) (w 0x220a1dfc18309f2 0x22da21ac5f30672 0x1401b81a10516 0x228c1e489528343)) (q (w 0xda42f989f30a66 0x242145c2ed0c1e 0x39c04c88651b06 0xcac0bd86d50cde) (w 0x8dc27d803915fe 0x254c30888851496 0xa2c18f891b0c1e 0xf244514091907a))) (q (q (w 0xbfc05b8ae90a66 0xda42f984fb020e 0x254c48d86110746 0x65459b41078c1e) (w 0x22404c8629018e 0x29640958c910896 0x27bc33782d30bf6 0x180436886d50d8e)) (q (w 0x253412f8151162a 0x172c47c87c5110a 0x41c308891b0072 0x68404888b7108a) (w 0x2462044c005006e 0x363c446409181fa 0x2dec42c819c818f 0x28ac54d82d316fe))))) (q (q (q (q (w 0x26c436386990e0e 0x1b4436a86d70396 0x9dc11b8039064a 0x12083c2650b96) (w 0x2a9c61c417b8c22 0x12ec383848f091a 0x2bfc6b68d65068e 0x5441e785b90dae)) (q (w 0x1f0447a893f1806 0xe407e82371282 0x347404883e7032b 0xfa46e38dfc833b) (w 0x279a0d0c4270b52 0xa2e2d4819d07d2 0x34740488195018d 0x65613e8886818f))) (q (q (w 0x33c61383610a6d 0xcac36c872b032a 0x22320cac873046e 0x7ac01c8195050a) (w 0xa2c063842704c2 0xbf465d41eb8b52 0x23f40e58867020e 0x1a640e4801f12b6)) (q (w 0xe4439832b0daa 0xd846334107846e 0x19bc08380cf179a 0x35411b832b0daa) (w 0xe42138df310e6 0x2f46d08370820f 0x20a45aa86010daa 0x16a401c810712be)))) (q (q (q (w 0x109c6f9887307d2 0x1674025889c820f 0x247440d8b550da2 0xfa46f98dc7020e) (w 0x34742d4819d084e 0x221c1df895a820f 0x654543808b17f6 0x65621382370072)) (q (w 0x247c48e81830801 0x1014063819510fe 0x5ec0f588b7020e 0x183c01b8089000a) (w 0xc42140c7800a 0x115c0c28374820f 0x1cac4ec8af906c2 0x1b5436c848b0dda))) (q (q (w 0x6ec1e78af70c96 0x211c0a885a9109a 0x109c6f9880b107e 0x184400188430c1e) (w 0x31c01b80050112 0x261454485f8830b 0x1e44246858d0ed2 0x192c604818d0e5e)) (q (w 0x54404c857302da 0x5b4130880a82db 0x21042d4884d079e 0x20fc423883b0f36) (w 0x20cc19c84271092 0x18442f98321030a 0x22401b8005018e 0x2282063c0050c1e)))))) (q (q (q (q (q (w 0x5b64a189451452 0xd842ab82a71285 0xf3c06781511aca 0x251449f823709f6) (w 0x18442f9809101fa 0x267c01b8005018e 0x10d2067c0c7000a 0x2cf41b541858006)) (q (w 0x65621382ad00f2 0x1c1c44e83451155 0x1b5436b80590d32 0x28e40b98b150da2) (w 0x172c0ca8c6706d6 0x17cc30881a1116e 0x33c307803701aa 0x2242d480c7000a))) (q (q (w 0x676213838e82e7 0xf72018c03115e9 0x1b4405e89ef16de 0x257c0a883270c02) (w 0x183c6e380390062 0xdac47785cb0b52 0x6741c48079116e 0x109c1f481730c22)) (q (w 0x3542f98321019e 0x31c0448005006e 0x2bdc02586d08063 0x65440588b7106a) (w 0xdc2f98df30342 0x109c30883e90f3a 0x1401880031086 0xa743df404b8112)))) (q (q (q (w 0x122c4f7841b0bf2 0xc9c3258b3d0da2 0x1e445b836b0b96 0xf3c025819d0712) (w 0x183c423884d02a2 0x210c21383e90c22 0x16a4018883f0006 0x3542f983210112)) (q (w 0x24f2018c005006e 0x14845f8404b81fa 0x251443184f51966 0x2f9c0018941127e) (w 0x35dc2c040898642 0x1cac3838c27063a 0x155c465878f0f1a 0x4c2063c4f5079e))) (q (q (w 0x1b42067c2c104de 0x172c2d48af700b2 0x5ce6788b3e8263 0x2284098881f05fe) (w 0x5440638943019e 0x1f0447a893f128a 0x22dc2e580031282 0x12c30780910112)) (q (w 0x1401b832102f6 0x12025c5cd0062 0x3702002c04b063e 0x2b4410404b8582) (w 0xadc12b4089910a 0xc4002874318ea 0x16487803701aa 0xfe41758003103d))))) (q (q (q (q (w 0x27b40a1881e8063 0x2524441894105d6 0x250a048c0370006 0xa84465884307a2) (w 0x27bc30c85bf128a 0xc4a483270da2 0xc840828143060e 0x7b4002843b006e)) (q (w 0x2032018c0310122 0x214a048c2eb05d2 0x31e048880f05de 0x33e174800310c5) (w 0xc4067847b1105 0xc417683f88063 0x33e4dd86748063 0x25244a089450da6))) (q (q (w 0x4c62e5800315ee 0x251417d813b10c5 0x4c40018949103e 0xc445b80370c32) (w 0x4c65db893c8063 0x251413c88430582 0x186400180311292 0xc6308800507f2)) (q (w 0xac1e383431a71 0x5fc02e8583098a 0x25b4428852109ee 0x1b4c4dd8a4d0436) (w 0x8c419686d70e0e 0x232c4b3417b800a 0x23244ab85bf14da 0x26ec0bd82c1176e)))) (q (q (q (w 0xcb436886d313de 0x25a20bdc0050462 0x18640bd897913da 0x21b428e8c2882f7) (w 0x50c0bd808110d2 0x20617480370c32 0x209441684b11051 0x186417580810122)) (q (w 0x13dc0bf84c48103 0x86c4b688510a42 0xc943698a4d1376 0x139442640918462) (w 0x2624048897912d2 0x286c21985990686 0xc840f68305016e 0x20400286190876))) (q (q (w 0x64c562894e8123 0x259c49488a71492 0x27bc4dd89e50cea 0x2bdc36886d31362) (w 0x5ee2e58005006e 0x65640582fb1061 0x19d443482fb1049 0x8dc19286d31376)) (q (w 0x5ee2e5817b032a 0x26ec4f2867512cd 0x172c36886d313de 0x20940b28826832b) (w 0x166450d819515ee 0x5ec16089891192 0x5ee002843b006e 0x27942fd848b1b09))))))) (q (q (q (q (q (q (w 0x20b457b86d113de 0xdbc0bd887105f6 0x172c01b800507de 0x5ee0488081116e) (w 0x13040ba81e504d9 0x330c256809706a6 0x141b789711a3e 0x25a43ea89090b96)) (q (w 0x1b444f786c70286 0x1b5433786d3149a 0x25e426803715ee 0x169c49480591155) (w 0x3720bac5cb0876 0x1b7c0ba80970582 0x1bfc31286f90d4a 0x32242f084630a52))) (q (q (w 0x2bdc36886d31376 0x242449b8b9512d2 0x172c048817b12f2 0x18641f78081116e) (w 0x1451d8037000a 0x1e0c36d81bc8103 0x22242df80370cea 0x12048c5631122)) (q (w 0x20404880979476 0x268a018c6110062 0x22843a88c2901ae 0x210c0b2894319c2) (w 0x1e0c4d886b915fa 0xc33a851d0eee 0x1cc37c40818b7e 0x144c4f184630da6)))) (q (q (q (w 0x11e422185fa80e7 0x2d74289852300e6 0x2bf43c18791154a 0x23d449587c1006e) (w 0x2a7c4a140dd8b7e 0x22840b5893d11e6 0x1406e8843039a 0x24ac3e080370936)) (q (w 0x16fc018800311ea 0x37430c894481bb 0x209206ec0031292 0x148c434807305de) (w 0x2bf43c18aa50436 0xb5c27587cd1266 0xbbc09d883082d7 0x20ec42480bf1016))) (q (q (w 0x5ae0b588410f36 0x13ac57a893303e1 0x17e40bc8b7482eb 0x373434f817b9536) (w 0x89c32786c713de 0xc940a68777027e 0x1d7c0f8867515aa 0x5d4420879b1092)) (q (w 0x22dc181825f03da 0x9d419085bf02d6 0xee457a416b806e 0x39405189730b56) (w 0x22dc41682ef10e2 0x60c11b8e011a2e 0xc40b5896d10a2 0x186448580370c32))))) (q (q (q (q (w 0x28e00280dd1476 0x5ae40882ef10a9 0x5d642a813910c9 0x65640881391041) (w 0x229c44c87a704c5 0xbbc0ca80ad0ae6 0x33c3c4417582ea 0x6562df8a8d1266)) (q (w 0x4ee0ca813b02e9 0x1b1c4f7817b1b99 0x147433a8777027e 0x253a09fc25f0b7e) (w 0x1820bac8a70272 0x1ddc35189b1170e 0x89c0ba8675027e 0x2b540f68325029a))) (q (q (w 0x22dc181825f03e2 0x10ec19081950276 0x6cc01b803104ea 0x1406e80a3039a) (w 0x1864281413b8b7e 0xc409d80050876 0x1406e80a3039a 0x1406e8a3b000e)) (q (w 0x16fc33a40318c22 0x37600189488147 0x218c38482fb103d 0x250449f8843042e) (w 0xfe406e85bf0006 0xc8419c80370062 0x203209dc0310be6 0xba42df82170e12)))) (q (q (q (w 0x123400a413f85d6 0x1c2449788f91146 0x253c09f88b7151e 0xdc422894d02a2) (w 0x25740328128827f 0x4a62df8847114a 0x115c09485bf137d 0xfa4141836706fa)) (q (w 0x3542d48bb718ce 0x14018813b086e 0x10dc494813f006e 0x4a600280310276) (w 0x330c67e80bd1a11 0x27bc4dd866f0836 0x1b4c36a848b091e 0x222c58a8a8f0da2))) (q (q (w 0x10dc2d58c3b0676 0x21ec3d18881000a 0xdc2df888507d2 0x2eda09fc031110e) (w 0x20cc442813f0596 0x4ec06a81291112 0x4a61908037000a 0xfa4032866312e5)) (q (w 0x26c44f789570b52 0x24a44578b150da2 0x4a4448896310a2 0x14018813b086e) (w 0xbbc4104065806e 0x23e43e288651c4e 0xbbc42d4129925e 0x4a445b413f902e)))))) (q (q (q (q (q (w 0x16fc10b81831bfe 0x25344a7803702a2 0x2ffc45b4129908a 0x219c411844505de) (w 0x13b425985730a52 0x25740c184ad08b2 0x211c47e893112b6 0x2d120a6c5bf006e)) (q (w 0x20720bacc8f0132 0x2c1a0bdc86105de 0x1b5467d819d8cde 0x4fc0bd8b150da6) (w 0x60c6ff88b702ea 0xdc0a885bf042e 0x259c0ea8b14827f 0x4fc3e689011266))) (q (q (w 0x20c209fc0370b7e 0x3640f8880b1bf2 0x20ec4248b15017e 0x53409f88410f36) (w 0xdc09d806507de 0xcec165413f8062 0xc84094813f176e 0x14018813b01aa)) (q (w 0x4a60328275006e 0xac52689b7070d 0x60c706805d0da6 0x10341a181b6827f) (w 0x4fc02e808b06c2 0x13b425688b51c1a 0xbbc2b9882c827f 0xcec4b9813f10e2)))) (q (q (q (w 0x16ac61d895707d2 0x2946ff88af116e 0x25b442881510306 0x10dc032812912c6) (w 0xc400280370276 0xc1a032c4af012e 0x253204bc1110996 0x9344a741118062)) (q (w 0x4a603284af0062 0x253c3e2810f1145 0xc40948885129a 0x10dc6bd83ef006e) (w 0x28ec0028065095e 0x22da087c005095e 0x1c2424680c7002a 0x220443d89ed151e))) (q (q (w 0xdc0a888751112 0x2fc06c816a8253 0x2fe44c87a7113e 0x2fc45b81f1064d) (w 0x4a409c88a7113e 0x262410c81510366 0x1421b8d7b0b52 0x2ca05fc0370062)) (q (w 0x2fc1ab8723012e 0x319c4c4862106ce 0x35ec08785a907d2 0x17cc19084af086e) (w 0x194018803701aa 0x122c6f74097800a 0x2f44d1841b1b02 0x1cac4c488910ea2))))) (q (q (q (q (w 0x16a41f489b11322 0x255c36886d30db2 0x10dc6bd88af162a 0x25c4b180dd02a2) (w 0xc4002803700ca 0xc8419c83f880cb 0x10dc49440978be6 0x208a05fc0050746)) (q (w 0x380468b88b705e6 0x60c3078cb71a4a 0xdc423895b110e 0x36603285dd0062) (w 0x208206ec0bf1109 0x22da087c86506f2 0xbcc087412987a6 0x4a4087c15105e2))) (q (q (w 0x3743078845006e 0x2fe03280bf01b2 0x12144a888f300b1 0x211443288a30da2) (w 0x22dc2e5894d162a 0xc401b82ed05fa 0x2644204405980ca 0x22dc19386d3129e)) (q (w 0x211401b8151021e 0x2fc02c888501b2 0x17b451a405980ca 0xe8c51d8058817f) (w 0x10dc1d14059800a 0x37600280591af6 0x10dc3078b3d1171 0x22dc088893d0cce)))) (q (q (q (w 0xdbc17682ff0582 0xc002805900ca 0x219c180882280b3 0x2c6c4d181890132) (w 0x2941808154821f 0x25344a788a30112 0x16404b88851476 0xc4002803701ba)) (q (w 0x31f4679405980ca 0x211c2de85ef0506 0x16421685a90bba 0xbfc0b082ed000a) (w 0xc401b80d500ca 0x165c02c40898642 0xc0b640a5800a 0xbfc0b0800081bb))) (q (q (w 0xc401b80d500ca 0x155c42b40018642 0x106c05e8a2b1152 0xd9c2fd85f90916) (w 0x27bc00083e918ce 0x29458a86d11362 0xbb445b85cb0112 0x16a4032803701aa)) (q (w 0x60028059085a 0xc406c80bf127d 0x1403280010006 0x29619d88ea8113) (w 0x102442540d99116 0x122c4ec836712ce 0x26444f280d90bf6 0x2c5436886d313de)))))))) (q (q (q (q (q (q (q (w 0x388445b85cb080a 0x10d43078089006e 0xc84018842d0006 0x19402c85a90002) (w 0xb2c63a4089800a 0x10d405f808901b3 0x35419080010006 0x1640328031006e)) (q (w 0x1b343574001800a 0x256c4ae810f09d2 0x177444388a5196e 0x13a4366830c8113) (w 0x2fe444888b111a 0x2fc70882f30171 0xd841b3808902a2 0x28d463e8c670116))) (q (q (w 0x183c2f685ef086a 0x46bd89890006 0x19402c85a9085a 0xdc06a83210062) (w 0xc64f98001800a 0x16626b837f12cd 0x212442581651099 0x2261ab804680cb)) (q (w 0x18644a9837f129d 0xe8c51d884512ae 0xd0465640b9800a 0x208468188b6817f) (w 0x23e42468709002a 0x5444a78a8f125e 0x255c01b88a3129a 0x10dc05c89291476)))) (q (q (q (w 0x11e200ac0050746 0x1cc2ca410f80e6 0x2bf43c18aa50a46 0x13ac0ca87cd0f9e) (w 0x1ce485803705ae 0x253c01b81830be9 0x20f405c8015110a 0x5405c80971476)) (q (w 0x228200ac007000a 0x26b205cca291776 0x251405c89431252 0x186400a842d1086) (w 0x22aa05cc003000a 0xfa402c89710762 0x101c391405980ca 0xc402c40658b52))) (q (q (w 0x19413a842d0b52 0x1430c80150172 0x24a40574059806e 0x35405c805906ce) (w 0x1400a842d006e 0x148c221810e80b3 0x2f6c5ae8513118e 0x13c42ab87830f22)) (q (w 0x18644a28afd046e 0x24ac24d85bf006e 0x19600188f50f82 0x25140408d931281) (w 0x210c03289430c32 0x542f983f90006 0x19601b8059000a 0x10b404880730421))))) (q (q (q (q (w 0x19430c801500b2 0x10b42074073800a 0xcf4023408187d2 0x16a41f48dc706ce) (w 0x1940408073085a 0x5401b80d500b2 0x8d403e4047800a 0x39c31587b7001a)) (q (w 0x31ac628846b093a 0x2b0c06082671522 0x250c2b0855d1aba 0x26ec3378e530bf2) (w 0x122c24789b113de 0x1b4436986d50dae 0x22840a88327151e 0x24ac3e088f5127e))) (q (q (w 0x24a42df80031086 0x1400a842d008e 0xf2c20d4059806e 0x1d0445d848b0e8a) (w 0x24a412b805880cb 0x54216803701aa 0xcfc03c4059800a 0x25c5db82cb085a)) (q (w 0x1400a80470be6 0xc8401b80d500b2 0x11e3088015800e 0x300c36889ef07f9) (w 0x24fc4508cb5046e 0x41c2ee800301ba 0xe8c307842d006e 0xe0238005002a)))) (q (q (q (w 0xc8400180310309 0x28a44524003808e 0x10dc044405992ba 0x1e6023894c80e7) (w 0x804101820d04b1 0x174026850f10ca 0x1b40198a67154e 0xc8427b8b7f00ea)) (q (w 0x1f1447c823702a2 0x27bc4d886d9129e 0x1b5434c86d107ae 0x8dc60186d70e0e) (w 0x1e445189531476 0xdc4f988450c1e 0x1400180150002 0x208c2418da480f3))) (q (q (w 0x143c7008d17116e 0x1d8c697818310ce 0x34944ae888712b6 0x6aa03ec03712be) (w 0x232c0c18b7f10b2 0x23e44a88885129e 0x293434c8707077a 0x1b4c36a86d713de)) (q (w 0xdc11b8c030da2 0x1f4485800506de 0x1cc41e8d1f07de 0xdc03c80d506da) (w 0x1400a80030c1e 0x28ec4ad4073808e 0x221c4118d170306 0x26450540819a4a)))))) (q (q (q (q (q (w 0x22144a788210306 0xf7c14d8a568113 0x380445b81711ade 0x2044ad81830906) (w 0xdc06a895f110e 0x5430780790002 0x140398c3b008e 0xa1a040c0030b56)) (q (w 0x120c0b88d6f0326 0x221404488b7187a 0x1e400080d507a6 0x1b5434c815100e6) (w 0x183c01b82371806 0x253c04080150006 0x20600a860f1216 0x22c43e8e2510b9))) (q (q (w 0x131c2f585450822 0x1e421b808106ae 0x20f40018005002a 0xb2c59e80728103) (w 0x35419080790102 0x140018437006e 0x3484204896680e7 0x1b4c4f7899113ca)) (q (w 0x101411b8c030da2 0x1f471088b70b96 0x183c00185a90062 0xdc023801500e6) (w 0x2cc4948dc88063 0x3542f980310e46 0x10dc0238015006e 0xc03983e9000a)))) (q (q (q (w 0x22dc46f89e48063 0x212c42681511c42 0xdc0528031108e 0x5430785a9008e) (w 0xc60018073000a 0x21aa02cc05912bd 0x174026850f04b6 0x1b40198a67154e)) (q (w 0x259c5bf83d700ea 0x1c1c48287d11152 0x26c44f786cd0d32 0x1b4436a86d70db2) (w 0x347c19082371806 0x22ac0328970809b 0x122c1c6405d92d2 0x27bc36685fb1152))) (q (q (w 0x22dc36885cb1362 0x17411b804d1806 0xfa42d480011a3e 0x319c1b3805906c2) (w 0x21cc307803101aa 0x1421b80731be6 0xdc02380150006 0x46c687228003)) (q (w 0x140398003002a 0xc018832101b2 0x6039803701aa 0x202c1f289e7116d) (w 0x2edc16583e91be6 0x4423884b109a 0x183c0188c6706ce 0xc21b80730b52))))) (q (q (q (q (w 0x3541908015008e 0x95a000c005006e 0x12bc6bd803701aa 0x140008743085a) (w 0x13643154001921e 0x2a40c382808007 0x77c54d40058006 0x170c096401584d6)) (q (w 0xde2388d748063 0x2e242e083a70c5d 0x26842f185e7169e 0x179a023c9bb0062) (w 0x2674534404d8a5e 0x1762d285bc80b3 0x2062026c4710099 0x30fc565406585d6))) (q (q (w 0xc428980371446 0x9bc155872c80db 0x1d607e891480e7 0x1b636a877d00d9) (w 0x258203ccce711ed 0x229203ec88f19ce 0x422040c87519ce 0x5fc0e1408988d2)) (q (w 0x181c487409189ee 0x143410a83c4812f 0x31b40618492814b 0x11c39582950e42) (w 0x1b4436986d91362 0x2ebc193858d0b86 0x11e07e815108ce 0x20d2054c60b121d)))) (q (q (q (w 0x22c5728b3f008e 0x1b4c36c8a690e56 0x2a447b8151064e 0x2b044af40af921e) (w 0x2ebc30480a91726 0x2ce17588b70b8a 0x27ca057c90f015e 0x2be48780af0166)) (q (w 0x2be2059c0471045 0x21cc23380b996ca 0xb04333860b1046 0x2bc40586091052) (w 0xeec32540af921e 0x2532060c047076e 0x11e49788a3008e 0x2413482671335))) (q (q (w 0x2b0c28980370062 0x1b544d889bb0d32 0x13c40cd86d10da6 0x257c692895d064a) (w 0x6cc47e89310f92 0xd1403b83768013 0xa6203bc03909f6 0x10b42ff80bd13c2)) (q (w 0xd9403b891d174e 0xdc01886f90dca 0x1a6437687070a26 0x1b5436b89b11376) (w 0xc9426886d10da6 0x24c44af8d250012 0x3f42d280c111fa 0x16436940098366))))))) (q (q (q (q (q (q (w 0x22dc192827105d6 0x22ac4528a95046e 0x2a402386090012 0x2ca004c0af121e) (w 0x2440e88110c16 0x2fac3b74009921e 0x2ebc5e1895f0a4a 0x182465c88b70b8a)) (q (w 0x31c57440378c16 0x29a450c808b0a4a 0x17143698237116e 0x119c5d783271052) (w 0x182c41188730c12 0x9d40578009006e 0xc8a004c007121e 0x13c41674037935e))) (q (q (w 0x35046f4806c808f 0x1b543a581930ace 0x30c35789971362 0x24c43e48c01036a) (w 0x204060888711fa 0x3f42d283ef01aa 0x14741e7835480b3 0x189436f86091a82)) (q (w 0x179c04f83a70952 0x26ec5348b4f0e56 0x17042e186d30db2 0x5442338baf064e) (w 0x354440887b110e 0x1e4036c07d07de 0x275a004c0090152 0x258c12e8c0101b6)))) (q (q (q (w 0x25c004800680ef 0x1e60fa83268013 0xc9c03c803d0da5 0x1e6428803d88ea) (w 0x21d444380c11121 0x2a403b88ae80fb 0x22a4060897280ef 0x304493408192ba)) (q (w 0x243a04fc91d113a 0x1dc03e40af8c12 0x11a470540778152 0x27c4b186d912f6) (w 0x3f43038327007a 0x243c004809b0286 0x285c193407d8152 0xb045db807c8167))) (q (q (w 0x25e203ec0af121e 0x1e404f89630826 0x27e0a1809b007a 0x1644133873d17f1) (w 0xdc4da86d1005e 0x11a41b18c0300de 0x25e427882370336 0x22bc49d891112c6)) (q (w 0x50c04d803d00f2 0x2a448780090c0e 0x2ca017c07d015e 0x181c04040378916) (w 0xbe054890f005e 0xf403bc60700ed 0x243c004809b0286 0x181c4ab402f805e))))) (q (q (q (q (w 0xbc01e890f0103 0xbe00481430136 0x21b2059c0a911ed 0x1b541918a390452) (w 0x2b744b2866f12d2 0x2e404d8143109a 0x27c47784690286 0x2f411b806e813f)) (q (w 0x181c4bd85ad00f2 0xf403e809f085a 0x50c07e80b3015e 0x2a448780090136) (w 0x16403b406f805e 0xbc054890f00de 0x16601e8080805f 0x243c004809b0286))) (q (q (w 0x339c036402f805e 0x1be28e8a1880db 0x25ec19383f5124d 0xab407e8bb70c0e) (w 0xf4234890f005e 0x50c04d80af0166 0x3874448402f8012 0x11a40368607064e)) (q (w 0x26c0a1802f0166 0x164054890f0012 0x243c004809b0286 0xbe1e3857a8013) (w 0x2902004c00900e9 0x321201ec5df0b12 0x108c24a4059831a 0x251c05e895508a6)))) (q (q (q (w 0x1d64d9875080db 0x340c4478077864e 0x244b0806d128e 0x243e14079915a) (w 0x2066f2807880fb 0x24fa04fc2eb02e5 0x2532054c0090c16 0x26444d1808b18fa)) (q (w 0x286419684570da6 0x221c43385250462 0x2be054860b12c6 0x17cc004809f1162) (w 0x30630588468173 0x1e603c80810172 0x255422984230815 0x120403b888f016e))) (q (q (w 0x251c456896100da 0x2b04433406d8012 0x22dc6f2860b12c6 0x1b603c806d00ef) (w 0x310a03ac0751301 0x34fa03ccb1b030e 0x379403a898101ae 0x2404f860b110e)) (q (w 0x1d4305886680eb 0x30403b85f31162 0x2862036c06d121e 0x170c08e899b08d6) (w 0x234315863318a2 0x268c63d8177030e 0x1b4c4c889bb1636 0x73a03ac1511806)))))) (q (q (q (q (q (w 0x99449e8293176e 0x210c04f82c1116e 0xfa46ef407781aa 0x12c3ce8845084e) (w 0x1b444d88077016e 0x12e0048151064e 0x5dc117821f00f1 0x1d4458d80750186)) (q (w 0x2449588f51106 0x26c472386d31322 0x1de0a883270da2 0xa5405e80370b5d) (w 0x371c6cc84571522 0x17cc2d2842707d2 0x1b4c4dd86d11362 0x1d201bc151064e))) (q (q (w 0x24bc47c89530462 0x26c47238609110a 0xdc0a883270da2 0x243c025800700ee) (w 0xa01bc85d00da 0x1be4001c27b011a 0x17842f3858d08d6 0xdc44d404b98f6)) (q (w 0x2740254037812e 0x170c4c889bb04f6 0x36f455b86d30b1a 0x84a025c5250462) (w 0x1da4001406d87d2 0xf3c27785828007 0x18bc38d847c80eb 0x246138af90886)))) (q (q (q (w 0x33c4510407782a2 0x1e4025888280f3 0x17cc3048a2f128a 0x2447a87c11256) (w 0x252401b890f00f3 0x13bc5f740818012 0x222c1e782311b7a 0x241204fc87f111a)) (q (w 0xcdc19a88ed19d6 0x249c03a89728173 0x2b9405c804b00eb 0x1bb4383872b160e) (w 0x1b5436b86d90cde 0x27c4a982311b7a 0x129c040409f82a2 0x2e64878037056e))) (q (q (w 0x369c1b489dd013d 0x16c461d80b30172 0x243c04082b70c12 0x1e44a44081806e) (w 0x1cac03b40798012 0x24ec48889270db2 0x14946de85150a4e 0x30ec08288f71216)) (q (w 0x16c4304860b00f2 0x243c01b8081056e 0x12c2bb883280ef 0x1824426860b108e) (w 0x210c3cd883b1082 0x182442640798012 0x1dc03c88508103 0x181c42e890f006e))))) (q (q (q (q (w 0x109c4a64037921e 0x33244874077927e 0x27e056885280f3 0x2532056c60b1045) (w 0xb04054860b18ea 0x17cc4588143015e 0x137441340a9815a 0x15fc2778551037e)) (q (w 0x30ec40d83cf0b06 0x203c36b82c10e0e 0x12c29282311b7a 0x205c3cb881d101a) (w 0x12e004881f105a 0x14946de89bd0bcd 0x14742648868815b 0x30ec42f8a0f0a1e))) (q (q (w 0x2b400488630582 0x11bc056809f08de 0x27e23780ad10aa 0x2be1608c7512ad) (w 0x1532059c0091292 0xd5c1ce84cf076a 0xfa46d689270e46 0x2644b68957084e)) (q (w 0x1cac0598891069a 0x36f436a86d90cde 0x12c04f894910e2 0x15b4054849b02a2) (w 0x2448785a500f2 0x1e604b80370be6 0x302040c081109d 0x1b4c4dd85e708de)))) (q (q (q (w 0x213c040852502fa 0xdc03c880b1062 0x2144303884e8103 0x270a03cc0790102) (w 0x11da040ca6b138a 0x11bc05640038006 0x18245178945012f 0x218c48785f31292)) (q (w 0x181c01b8009103e 0x12c411409f921e 0x25b429080748097 0x36f436b8707012e) (w 0x147450740758462 0x21a4433885f0153 0xadc61b40ad90e2 0x1d44a640b38b62))) (q (q (w 0x12c056860b0c0e 0x182c30380931992 0x27c0598c3b140e 0x1e415b85b1006e) (w 0x18244a94075921e 0x14946488002815b 0x247447e8931110e 0x255a001cb071602)) (q (w 0x26ec3378003012e 0xcb436986d51322 0x344439340038462 0x214c237809915f2) (w 0xc438886710be 0x2cc03a80ad0096 0x16c42f982b71876 0x21cc303809f00f2))))))))) (q (q (q (q (q (q (q (q (w 0xe01b890f0c16 0x214442380971099 0x1824001880b1062 0xdc48786070c16) (w 0xde4de8b548007 0x2740c8404b9676 0x5a42808087088e 0x270c5568a6b0bc2)) (q (w 0x26444dd82d105a6 0xc9c36886d30d8e 0x34203ac25f0b8a 0xfa421380d5067e) (w 0xf6a03cc5f30b4a 0x2403b40878582 0x246c2378af880ef 0x1b64395882112a6))) (q (q (w 0x21cc02e8077064e 0xb0430480871876 0x2403c860b110a 0x1f42f985a50006) (w 0x2bc448405d921e 0x176487807d00ba 0x206447780a90e15 0x24c485800711ee)) (q (w 0x21f415b8c3b010e 0x2402e860b0c12 0x1f42f985a50006 0x109c1ac405d921e) (w 0x35403e85f30b4a 0x291a03bc743121e 0x1e619f802300c6 0x15a409983eb092d)))) (q (q (q (w 0x34c17181e9078a 0xc540f1808f00da 0x3542eb8273062e 0x17cc2d2860b0006) (w 0x1f403b82b70c12 0x37a4621406d921e 0x5e436d86b915aa 0x13d46e68783031a)) (q (w 0x256c28e823b0cea 0x1f244af891d075a 0x30ec3e588fd1262 0x171412f85f30b4a) (w 0xadc304860b116e 0x338c6674087921e 0x17cc2d282b71876 0x242449b8074811f))) (q (q (w 0x22dc04381510faa 0xc0f6890f0c12 0x2404538855e8127 0x24cc0678726812f) (w 0x67436a409f95ca 0x25c04f8b1500ea 0x171412f808f0126 0x243c06a808702a2)) (q (w 0x1c00181ed116e 0x1f402e807700da 0x243c3038003907a 0x25fc00088e880bb) (w 0x332a036c3170612 0x9bc48788f1055a 0xa24156890e80eb 0x295203bc0b704de))))) (q (q (q (q (w 0x9407640878046 0x24e2958aba811f 0x25e21c8c3b06b9 0x24204fc4f910f1) (w 0x109c60e4091845a 0x1cd42c88a408153 0x34ec2a440ad84fe 0x8242fc40af998e)) (q (w 0x2440440b385a2 0xcb205cc0011296 0x4842fd40c18296 0x2a4414940c785a6) (w 0x1b4436989b11376 0x26ec5bb40cf95ea 0xd245a840d39342 0xf8420d842d11aa))) (q (q (w 0x35e46e85a90686 0xac1b9801311a9 0x26c06b80bd01be 0x11d425483c70cda) (w 0x51439389cf0916 0x1104473834311ba 0x26c23a83ff01a6 0x1b7438e84928027)) (q (w 0x178c09083a50b82 0x2240858c8f0062 0x1c5c38886870efa 0x1c9c25489cf0026) (w 0x26c46b88d101a6 0x179a009c14508ea 0x169c61540898a4a 0x34e53185de817b)))) (q (q (q (w 0xa4206bc2eb1029 0x3340f140d989e6 0x168457840cd8572 0x37b206dc431158e) (w 0x3766e689a90b22 0x14b40fb83a90989 0x2fe1cf80be81bf 0x2d5a076c2fd10b9)) (q (w 0x59c3cc40fd9366 0x292454d85f9010a 0x4605980111456 0x2a6c07a80f714c9) (w 0x222042c5cb05a6 0xc437c408988de 0x2b32018cc7b009a 0x12f2026ca4d1376))) (q (q (w 0x24a07bc51d09ea 0x24e4dd8a4d02fe 0x10fc1648045024d 0x75c015837a820f) (w 0x3de39a80f6821f 0x1dea088c1410215 0x116c2ef41218a4a 0x97c16a41278b86)) (q (w 0x4b662282808253 0x4e630986070cc9 0x2c7209dc46714d5 0x1ce401e413f8c7e) (w 0x8e42c1403d8f02 0x172c008414187aa 0x50e23a8a528023 0x19d20a6c5c51ae5)))))) (q (q (q (q (q (w 0x122c5a041558e6e 0x16ac3ed41618fc2 0x234a0b3c7a902cb 0xaa4184816b8002) (w 0x9c0fd87e104e6 0x18c45e8167004a 0x59e3d4806900ce 0x325466582ad0fb5)) (q (w 0x109c3ed416d8f52 0x5c601480251412 0x168418981610841 0x1f6c15982a5053e) (w 0x945b886af13de 0x1e943d48029004e 0x5c43e1816702da 0x2d04540813a82c3))) (q (q (w 0x10ac3f0848b11ee 0x168470d83130842 0x1e5415882a5053e 0xa4013802502c2) (w 0x5c43e181670f52 0x1e5406d87da82c3 0x1f0c0b088d30012 0x1ea4014802702e2)) (q (w 0x182c48a40db8fbe 0x13243e741618002 0x36e06d87c682cf 0x5b606d86070fb5) (w 0x24520b8cbed1805 0x5b6469800102da 0x5b406d86130fb5 0x5760ae881881b7)))) (q (q (q (w 0x36e3d4816501b5 0x2172080c1011031 0x2745f1416585f2 0x8c12a81d082db) (w 0x2cd442e4173804e 0x5e630487da82ef 0x1743ca82c903a5 0x8c0d9817311a6)) (q (w 0x26aa0bdc7db004e 0x5f606d87a50306 0x10fc0c2c0090fe5 0x9c63041878f86) (w 0x328a0c6c7db0052 0x1f6c0bc87e10002 0x13cc3f741918ada 0x6563ed8029004e))) (q (q (w 0x5ec46980010fc1 0x336c6a5417382e6 0xb9c3ef8aab0f4a 0x292442e88bd0c26) (w 0x1a403380630122 0x1d1434e86c50fb6 0x66c5bc873f149a 0x1384396816701b6)) (q (w 0x15ac3f08029004e 0x6443eb8069072e 0x21720b3c7db0c1a 0x18343ed417b931a) (w 0x1d6c27387d2833b 0x5f41e084ad0dd6 0x1ed43de80190f4a 0x42d28237004e))))) (q (q (q (q (w 0xf3c46984fb0fb6 0x119c06740198692 0x448a86070fbe 0x36c47b87db11a6) (w 0x1f0c0d6872d0336 0xa3c0148439087a 0x1f5c0d987db01b6 0x36c07e8af4819f)) (q (w 0x59c46987a50e5a 0x6b207ec1910fae 0x1f6c06d828f0052 0x58a07ec0fd0366) (w 0xb0c077808f0a7e 0x1e5406780fd0c16 0x19c0318023004a 0x448a81910fb6))) (q (q (w 0x1f1a07ec16711a6 0x169401480251412 0x3f4004892d0002 0x1a4033816711a6) (w 0x1f1a0b1c7db00c6 0x2449687db084e 0x58c031806900ce 0x3f60b388d301fa)) (q (w 0x1ec20b0c1610fb5 0x5863ed81610c3a 0x3f43ce82c5010d 0xb140e941638fb6) (w 0x59e01380230fb6 0x8c5238437030d 0x5f63ed80630052 0x61e000805d1229)))) (q (q (q (w 0x21e3ed82c9010d 0x61e46981870f2a 0x3f607e879d02c6 0x1f6c054c0a90f8d) (w 0x58e07e83b3076a 0x27343e7854710b9 0x36c3d2801904ba 0x8dc2c187650d72)) (q (w 0x1f5c07e850f079e 0x448a819502f2 0x14fc047401991a6 0x174c40c80190586) (w 0x5e43eb80cf046e 0x3f428787db032a 0x234c00089150f2a 0x8c21f83828033))) (q (q (w 0xebc1d987db0052 0x10643e3408f81fa 0xa4012819d0786 0x1eec00c839500ce) (w 0x1e740b187c3011e 0x663ca88f7010e 0x119c6b58dab07ed 0x10c43e340878692)) (q (w 0x663ed87950032 0x1d940cd869d01b1 0x65411681210e5a 0x1e940dc879d035a) (w 0x1f7c3d0846713a6 0xa401385430a8e 0x3f43ed80db051e 0xf3c00c836f01aa))))))) (q (q (q (q (q (q (w 0x2843d2408f91ee 0x1e742c582bb1462 0x17744b780870a96 0x1ec428780270046) (w 0xd2427a856d0012 0x184c3d840278f9e 0x9c3ef87db0012 0x3f447b8019011e)) (q (w 0xaf40458b26804f 0x25943d28a5b1032 0x1e840bf865708ce 0x15043ce87df0f9e) (w 0x1f5c0b9853d0a72 0x1f6c00487b1004e 0x6447b80fd0a1e 0x64054892c8033))) (q (q (w 0x1f6c034806700c6 0x6607e83b3076a 0x8c00c83850f75 0x3f41d783b30052) (w 0x13441b5401982c2 0x9e268836c8047 0x1cb2047c4dd0e59 0x13440d840a989c6)) (q (w 0x3662d9872c819f 0x1cb206dc3670e59 0x29bc39640fd834e 0x58e52b872c8243) (w 0x1cb20b9c8eb0e59 0x13440d74179861e 0x6566be872c8323 0x1cb20cdc4d11c1d)))) (q (q (q (w 0x107c396419d9566 0x69e1f8872c8343 0x1cb202dc4d100b5 0x134405240bd817a) (w 0x6360c6872c814b 0x5f20d5c2711a95 0x1f6c00089150c12 0x58403c417d82c2)) (q (w 0x1e4216874280f3 0x1f6c0be88d30c36 0x143c502831c80f3 0x25bc385818d098e) (w 0x23dc23383211946 0x184c00385bf02c2 0x5f63ed860d122a 0x1d0c21885a907d9))) (q (q (w 0x94306817d0fe6 0x5843ed80670052 0x128c54b872e82fb 0x9421884190916) (w 0x243f987db0052 0x23dc1e7800708ce 0x1d0c469823702c2 0x245430386091216)) (q (w 0xd6c0be88d30002 0x18c496807911de 0x1f6c00c806900ce 0x109c1d54019907a) (w 0x963ed8029004a 0x1824014c0011229 0x1d0a031c90b1946 0x61a00cc019004a))))) (q (q (q (q (w 0x640b380190366 0x162c2c780d28033 0x13d41a4851d010e 0x3443a1402588ce) (w 0x115c04088b70426 0xcfc20680bf0116 0xe4c19e83990736 0x243c2d280d50682)) (q (w 0x448a80090f86 0x109c3a140678032 0x1f0c487806700d3 0x4ac47740678012) (w 0x1e0c21b808b0c82 0x122459d80bf0e92 0x31cc305881911ee 0xe641cd807500ee))) (q (q (w 0x19c43e85dd0726 0x243c2d280090f86 0x19e00c8001122a 0x16943a1842701a1) (w 0x243e1890f0002 0x6419f834101aa 0x448a800300ce 0x46d940038bba)) (q (w 0xe4878003000e 0x1292033c425082d 0x1a3203ac48f1592 0x6418540778032) (w 0x20600c824480f3 0x29ea043c0190731 0x6412940d38032 0x58600c83928257)))) (q (q (q (w 0xe6a0b3c0190681 0x6419e417d8032 0x63600c8242830f 0x1aa0d6c01911e1) (w 0x64656406b8032 0x6c600c8246835f 0x1fa0dac0190e91 0x641d6407f8032)) (q (w 0x6de01a8b308033 0x6e615a81a91695 0x48200ac0150109 0x6cc02e4121884a) (w 0x22dc17281aa80bb 0x19a468a8db88357 0x6f61618a328377 0x26e20dfc63b04fd))) (q (q (w 0x46467241c384e2 0x92c12080768393 0x6fe59281be8397 0x147427b818301b9) (w 0x73e00188d2839b 0x74e33281d18fe6 0x7561f48427035d 0x25b4466840910a1)) (q (w 0x4e6308813883bf 0x181c309861103a5 0x78e21d88f683a7 0x23da0f4c42911ed) (w 0x126c24b41eb8c3a 0x7d624d83c283e3 0x12220fdc49b090d 0x126c30f42018936)))))) (q (q (q (q (q (w 0x83624d86208413 0x2ca063c5cb018d 0x147401e40b38b96 0x84636789d4807b) (w 0x612033c0db00cd 0x19120c2c8d30162 0x1b3c31842138d9e 0x85e36786f8842b)) (q (w 0x193a030c6cf00c1 0x1b3c31a42198d9e 0x87e36786fe8437 0x1892117c6cf0db9) (w 0x1b3c51142358d9e 0x9063678b828477 0x2942029c6cf00a5 0x1b3c65442438d9e))) (q (q (w 0x91e3678c18848b 0x31ba125c6cf1271 0x1b3c4c7424d8d9e 0x956367871884a7) (w 0x27da12bc6cf0599 0x1b3c08e42598d9e 0x96e36789fc823b 0xc2042c6cf0109)) (q (w 0x1b3c00a40318d9e 0x9862a8808e802b 0x98e1a986e1042d 0x19e06c83e900cd) (w 0x3660f181e906d1 0x78e12e86951aad 0x2ff20f4ccf10175 0x214029426784ca)))) (q (q (q (w 0x1c4470800f018e 0x2d6406f84c50b22 0x13dc5de8bd70d52 0x16fc290817f045a) (w 0x1da029c9ef0d8e 0x2540024071807e 0x26845268bc4800b 0x31e29585e6810b)) (q (w 0x2c62134c18901b9 0x60c28e803d027e 0x2c7209fc4670142 0x28458c858d14ee) (w 0x274530426b88ce 0x6a40e441818302 0x62431b41c9855e 0x9a6295826884db))) (q (q (w 0x22ca0f3c1e710b9 0xb9406b42719026 0x1401840d784e2 0x7ac48740059376) (w 0x1d0c6fa8e1a8063 0x9d6306890e84e3 0x16ac4874279922a 0x9c613882b50546)) (q (w 0x32407481b103ad 0xfa064c2b504e2 0xad4064812b065e 0x15b44fd8208807f) (w 0x243a01fc03f056a 0x243a01fc03f1942 0xc401f80c98c26 0x80405f403f84ea))))) (q (q (q (q (w 0x2fe0be808702c2 0x3a60f98a4f15cd 0x14742e281550979 0x6820aac4e9095a) (w 0x3d411d417d84de 0x293c0cc41a181f2 0x20b20ccc521194e 0x6c402141d795e6)) (q (w 0x10e15783110256 0x1d82095ccdf0299 0x325c05141b1985e 0x9be54588b68413) (w 0x14402782650029 0x1aac39a8052809f 0x28c3bb87830efa 0x9c60a58af880a7))) (q (q (w 0x320c46281270499 0x29344dd8c8b16b2 0x93628e84fb1322 0x2d64311859102d9) (w 0x29341268a41098a 0x19a20b6cc8b09ee 0x14740b6424d886e 0x1ee03d825282db)) (q (w 0x15ea021c1a90085 0x2ab203dc57d00f6 0x123c09240118022 0x7c213ac0c3023e) (w 0x9d2097c455025e 0x11cc3d64275827a 0xaf443e427d8a42 0xa0e2468c1484ff)))) (q (q (q (w 0xa16237814b1431 0x1df2143c2e710b9 0x35ac2ef858f01ee 0x3de1a485bf0a3a) (w 0x7ea144c4670bbd 0x2fa0fdc161010e 0xfbc14683910806 0xbd415e81eb03f6)) (q (w 0x5840438200817f 0x20840258956810f 0x806705878082c3 0x2cba0d6c5d70359) (w 0x2dc1c885bb030e 0x21e04383ef05f6 0xfbc1628dc30ff5 0x2edc3fa80250ffe))) (q (q (w 0x200a05bc7fb058a 0x249a05bc0b70c36 0x9f2145c91908ce 0x5fc27c822d079e) (w 0x21e043885c84fb 0x2f3a148cbc91559 0x35c68742938a4a 0x6438540d7916e)) (q (w 0x47c08d8124852b 0x27bc4d8848f0246 0x160c103857a8237 0xa040b481e4823f) (w 0x1a1436389970252 0x3e42e781090d02 0x18411d86a308ba 0xc94113821480c3)))))))) (q (q (q (q (q (q (w 0x8b4603410997e6 0x6600c89688247 0x25da092c1fd10b9 0x8fc137412983d6) (w 0x323c3c189530d72 0x25dc0c18cb1194a 0xfc4268129014e 0x1dd200cc01911ca)) (q (w 0x22ac6588ca50b7e 0x6647289770032 0xc0a01fc3090335 0xbd442e412983da) (w 0x66e177885c82d3 0xc120f2c2e910b9 0x80c42e41ed83da 0x7fe0ff885c83fb))) (q (q (w 0x2172101c24910b9 0x15442e41f983f2 0x206040885c80ab 0x21720c6c18d10b9) (w 0x323442e420785be 0x89e501885c842b 0x217203fc07f10b9 0x2fc42e41cb8396)) (q (w 0x24540f5816a817f 0x92601488d2847f 0x2afa137ccbd047d 0x2e5441282370a3a) (w 0x102a140cc9903ae 0xc3f94299810e 0x1be11b806e8537 0x2ce20b0c161116d)))) (q (q (q (w 0x26ec29888af112a 0xa7636886d31362 0x754303816104dd 0x6b41378607010e) (w 0x21e10a80010b4a 0x6f421c80ed0531 0x168414d826f016a 0x234c0008915010e)) (q (w 0x168403481ae810f 0x184c04380bf02f6 0x2f6456d4069810e 0x4c40a408795f2) (w 0x4e0768c9911d2 0x9bc02586090501 0x2fe0f288b70052 0x249c48582370189))) (q (q (w 0x2440380bd0c12 0x31414e8b54818b 0x326445b80bf03ae 0x12dc13781e501da) (w 0x1fca05fc029051e 0x2fe05f800918a6 0x31659f8c530fc9 0x242c0b0c02511dd)) (q (w 0x234c13780290c12 0x12e02587e2835b 0x9bc45b81ad1856 0x31464c80010b4a) (w 0x1c4698009017e 0x2fc06281e501da 0x226a05fc8d30012 0x1f0a05fc0bf1442))))) (q (q (q (q (w 0x2fc3e141ad80d2 0x2bbc2e640bf80d2 0xb0c00085a500d2 0x2e7c100891e835f) (w 0x25b457784690296 0x169413781af104a 0x22dc64c80ed0002 0x24520d7c2c303ca)) (q (w 0x6bc48581d78c12 0x2406280bf0002 0x243f988d3035a 0x1fca062c8d3035a) (w 0x1f6469806900fa 0x8020d6c2671141 0x22744e884690296 0x99c44a8811115e))) (q (q (w 0x3b45d1890b035a 0xa3451088b70376 0x9bc0bb8aef044e 0x234c00085a500d2) (w 0x1f416180c50366 0xa3203ec0bf0e16 0x1f603e82bd02d2 0x133447780f70e15)) (q (w 0x1d0c2d480d1085a 0x184c48a800708ce 0x59c0c28ca30c1a 0x33c414d8187067e) (w 0x1f4034826f0176 0x249a05fc0d5051e 0x2da470b40c58c26 0x1d0c4f785a90862)))) (q (q (q (w 0x59c40c8b9f0eee 0x1f0c48a8007067e 0x1834309853f0fe6 0x34605f807d00d2) (w 0x20641388aef11dd 0x119c09d87810e56 0x42d2826f000e 0xa430386091216)) (q (w 0x1f405880d111a6 0x12a058c0690f86 0x2c43fc8807030a 0x34446980290c0e) (w 0x2fc03e806904de 0x32540bd404b83b2 0x180c3a140b18096 0x226c00085a5067e))) (q (q (w 0x12c05888d30052 0x228400487ea8053 0x4c46d40bf912e 0x9bc6a987f300ba) (w 0x27d44a0401380d2 0x11bc4f1806f0da6 0x25244218bb3103e 0x1a4137800902a2)) (q (w 0x1cac1388de280bb 0x119c09d87810ff6 0x201c0c287e303b2 0x4c469805d0ff2) (w 0x181c304890b017e 0x1f4034826f0c1a 0x234a009c0290096 0xa400980b90162)))))) (q (q (w 0x61405d401380d2 0x4c16182bd00fa 0xb0c0f4402980d2 0x1a403e80130052) (w 0xa662b87308027 0x2522025c2c51079 0x228a02ec8070012 0x186c46940699c56)) (q (w 0x1022037c1d70002 0x47203ec13b138a 0x19e410c40b18436 0x14ac02640b981f6) (w 0xbb82fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,532505),(2,1032535084664186336395477229574),(3,2064508),(4,5704785945),(5,34155881083312061513179161),(8,34896853230272789315777056027194406594002173468678),(9,16711589932),(10,52174774864003530460004865782107389956),(11,127241951433774327643832325),(12,72541194385014197410242589),(16,1477237857751474183),(17,13423403111),(18,4612194980717128228937),(19,14362927207),(20,1607854894147838055),(23,13577744952702140252264),(24,1581152),(27,209463475183645),(29,9740061028098951421956),(30,129359674893746038485884964),(31,5071211525749853627533933331939431),(33,7416460417374965014630),(35,13134590743870720811049),(36,60453080175277038141374608),(37,136902151184424),(38,126035128867289459990429732),(39,6368991072266055986874060854370310),(41,2576175538829464432596203228962822),(42,86321394720812),(44,119989614136321549866778630),(45,40878101776515385891140230363672150119),(46,1135023664531472449),(48,79327478062417243668854350739719159961110295118741510),(49,2039920),(50,103916399665180),(51,999917329072070758),(52,14362550326),(53,64986884076261718724296848),(54,1135012122008674428),(55,2040049),(56,6789194548328386511001),(57,855784546662424678),(58,115465402853049207104438303),(59,11678236816),(60,106115691405456),(61,500914421684394363039394277599433283846150),(62,37782658542155948097970217),(63,828755251310084140),(64,132503030710316),(65,72845197015620544632070284),(66,126034501659974905484714052),(67,279803768724151291762180300820),(68,14020088508101597437981),(71,135255903748198),(72,10920981453922304860198),(73,15385147564608570368041),(74,169330495365139),(75,616568496914700356387263946900),(79,107599010086637867270250537),(81,1711437685778686053),(82,131957435752551),(84,135253219131494),(85,1135044007644069960),(86,8539657048357692398457028274847764),(87,2535581007550171815224143430058004),(88,2535571098588289134630544395599878),(89,14094726672420039966767),(91,616552476470599895540619190296),(92,222843110825224777774106017798),(93,126035128849273411609141289),(94,1121506820281802854),(96,1441205211434975261),(98,1121506271331057736),(99,1711436584656273453),(100,2072769),(102,9408960992109137420441),(103,100067035111527),(105,74355948493304303560368272),(107,6789217052025824952348),(108,136903761911904),(109,118210990497894),(110,4612172464368526991396),(111,881503981245039526144649830436),(112,309521886043794948981476851748),(113,153933305774087),(114,4685981958111746170921),(116,279805582445030211018172047405),(117,309521886228262389717431394345),(121,2695449),(126,96218610196582),(128,120409073868828),(129,119857371897885),(131,9187383865151862284436),(132,119695462567015550977966086),(135,812144282852926812738623709252),(136,85837127524166368393043980),(139,8117414157133011845148),(140,16577388646),(141,1072180908599094366901618794527),(143,13577312604388730732591),(144,7933059333877948137574),(145,111225344864159682825396265),(146,846773498378551340),(147,1711436585126076507),(148,9298023808194401697837),(149,4686036006804967088173),(150,983017480915911201266231091206),(151,122609909063777),(152,1121512868938186836),(154,1612349146718330947),(156,16980582553),(159,309519165702428380784952156185),(160,111225344855152483302187025),(161,15385147554159988547604),(163,227057674961006),(164,12987016787981905403921),(166,1711436585461309485),(170,4612194981816908152891),(174,106113677860892),(176,7379260641566427717717),(177,136905170927718),(178,106115556941868),(179,211),(181,1572991),(182,38093820907857191876320581848360616349807214272518),(183,7010591510958326489190),(184,1661881593176129561),(185,1121514518205628518),(186,38388006895661207014055961),(188,130856313757798),(190,824258248953741414),(192,11363442076524398977029),(195,197),(198,106114751643692),(199,7010587004609315938406),(200,94019519832167),(202,1121513416546263142),(204,279807698175922038052412039204),(205,103916399468588),(206,1121496924341739622),(207,108203030288100962167349295),(208,2150123604822501389363800002658310),(209,6004321182859828938082193601011720),(211,1121496923871846502),(212,100616656707686),(213,136902151151674),(216,5010225646143304472153520015196312),(218,14765695124),(219,99135754568056224639819793),(220,905324141758062694),(222,1121513417821560985),(223,309517654655852345187541221396),(224,75264044941181911750221977),(225,959369537115201689),(228,869297544702009446),(229,97318121750572),(230,563012082606710825),(231,1572889),(232,1573016),(233,2072825),(234,136903963369685),(239,93096586296262576963551285),(241,257522055577684927996519170056),(243,102816082649132),(245,16711688288),(246,9298023808194401501229),(248,1004422578033639521),(249,111225344823623436009480237),(250,1144036915529629793),(252,97318255829036),(253,138553297895521),(254,1062952877964754988),(255,1062952877965000748),(257,106114751733804),(259,4361195967071186534164319375196204),(260,4686036006804967432230),(261,1121514519010910377),(262,1144052859924906081),(263,572025879736975463),(264,2535551293663981850755284383113222),(265,21762362033678585266511876),(267,1783483732595408962),(268,1765436344710070278),(269,1841997538375368710),(271,1837526928123854914),(272,111225344864159682825412653),(274,21103786607843360405955800021114101766),(277,90673421170501635002310673),(279,1769972933713297474),(282,1751958535203815490),(285,262470491963644309505084358662),(287,17047691360),(288,767542773662326462449925095428),(289,163424709428498568361369796612),(290,970660447901533819813264228358),(291,172884213875435734259517426033762584698886),(292,2080960),(293,15053020599040051159106),(294,1121513418694000742),(295,37783433377477285340905520),(296,562212435567377803188821720758345690824708),(297,158471136067117589551607054342),(298,462835196582496216241012422513626070589446),(299,30529029805961730265759748),(300,6490633545776634918179284158095366),(301,277330608654923735874344075280),(304,135253218680934),(305,262470492258837264976979705860),(308,563007134804385837),(309,37782916796572979628900377),(310,279804977834492407918379835437),(314,130881457555898974932819993),(315,38387896287255459245973545),(316,1581182),(318,34155881083305462564462617),(319,136902151184436),(321,1720444884026663003),(322,4612172460517820334109),(323,106115557187628),(324,14020088513050138386517),(325,9298113886228289658952),(328,563000534916046884),(329,37783433377447045146976292),(330,100),(331,1396146124611698710),(333,1245249),(364,855787295844155546),(368,279807698323495990643430916169),(394,9076640358562769789097),(398,111225861386506744732852297),(409,67),(415,199),(421,1603340847951945795),(431,8412688191692790612104),(434,21878325319),(436,14362935495),(486,32154452271064085514196671098464081357266514739206),(492,1603406818917769252),(509,881516070650823149021578166292),(516,1387164214527172649),(535,14563876936),(552,9076793500193768792262),(588,169882130325545),(592,1612345848116297735),(617,14228119617),(638,1121531561441157273),(642,4169256924874264649764),(643,124826092376219787239112746),(644,7),(652,13134563722822712401961),(696,1121513418492657816),(700,37726371512884956802973384372658518878577282498566),(717,117110136283164),(722,16712130686),(745,2292179711696774761222180664901661),(763,1720444885033402462),(779,1481701871268823048),(787,14499438098204019703812),(795,279804977834492407918379769892),(799,3514709),(800,3547417),(804,3350793),(809,4686036006804967432240),(811,3726625148993387438105),(812,128452869835063674763231274),(820,136903694680166),(823,3449113),(826,1711436586065731685),(835,3547421),(836,1715938534814793778),(839,1441214009675620369),(841,519972560624360835845756011787314062819334),(846,3547433),(848,16980582464),(851,3416365),(853,3547437),(856,37782510914142569163333649),(860,3547445),(867,3383611),(877,3547457),(882,3252551),(886,3449161),(888,3514697),(890,2292174757820739162940198795452420),(899,3481969),(901,1867876),(904,3449173),(906,4612172453921891262489),(917,3514721),(921,15385147566807795408932),(922,3449189),(926,3383655),(929,214),(933,170427993727014),(935,99516071190556),(938,9076667381809868628118),(939,846777897163366428),(947,1531274456545304595),(956,170427993702407),(962,3137845),(987,2576128492272046993798200480104454),(993,1736788),(1017,1245208),(1036,1277980),(1054,1376296),(1086,1474612),(1101,1490998),(1115,1523770),(1119,279807093712908632553433726984),(1121,1261090910939324436),(1122,13134590746069945851940),(1123,14093884496544566927454),(1125,1720444884832100455),(1129,1572928),(1132,4686036000204541804589),(1136,1720444884227678255),(1143,1638472),(1145,16712130662),(1157,1966192),(1159,248),(1162,2080894),(1196,34155881083312061513310249),(1218,12987016787980898795549),(1224,3416373),(1226,208915598770235),(1227,3449141),(1232,3416405),(1233,169328482099220),(1234,3481957),(1235,4169428086948872208429),(1240,3383607),(1245,3416445),(1249,169328750534676),(1251,1387164214124494889),(1271,3383679),(1273,136901815623861),(1276,116010826244244),(1285,2398315446753187594260),(1296,136901480063124),(1298,2029380556482165260308),(1302,101716973527080),(1304,37783433354953238614933524),(1307,27917819952),(1310,2629941),(1311,196267188027424),(1313,1720444884831969311),(1314,2292162365120612586711660286345224),(1318,3416421),(1324,1720444883153936415),(1340,15384998935372285378580),(1343,106390084321065884673318929),(1345,572025879401316411),(1361,169882936098924),(1362,208915733127276),(1363,111225344855152483302383633),(1365,107599010140683813456879657),(1367,1121506819946389657),(1372,4169428086949006385193),(1374,25569009712),(1375,563009331411771440),(1376,563012080190840877),(1392,1441214007527940128),(1395,13134590743870720876589),(1417,250081721547025668301748600840),(1421,169328482099236),(1439,1121499673456353428),(1440,210015244755038),(1441,12544240884268099280916),(1442,209460522156052),(1450,175928370536477),(1452,13134568226422339739683),(1455,815235105437220888),(1459,7932955736791659724959),(1479,99135754491495030974652441),(1485,13134568228071808999492),(1492,209461327536169),(1499,136903627710648),(1502,37783433377475084706750505),(1509,4612122914324446879769),(1513,37783433377478385121165392),(1518,314473646385444452012183502928),(1519,68916889258322026468835528),(1529,175928370536479),(1538,1387164214258737193),(1544,84628386370166254490329113),(1555,12987016787982039982112),(1564,2576145827663652890332513010057222),(1565,1121531561441304760),(1573,1441205211434917905),(1578,208915598680155),(1579,1860056473280585831),(1594,136903627808952),(1596,4686036006804967432228),(1597,208915598762029),(1600,13577312604388730216457),(1604,208915598762085),(1607,1711437685778554909),(1614,38388006967746293205270566),(1621,13134644792563942072356),(1630,17114800224),(1631,102816686710932),(1635,4612235519711247114276),(1638,4381527900319562712592897033412706),(1651,563003285439946777),(1663,1711436584656314445),(1678,1080989268317118505),(1689,1121502422638190758),(1698,37782916796572980434305056),(1712,117108257234972),(1716,37783433354953238615048212),(1745,9187586551327168585897),(1748,75264709028462819206832230),(1753,16980582526),(1757,16845856894),(1760,16711852216),(1779,1121531560635736217),(1813,1499289),(1823,1387164214124453908),(1828,1387155418165714973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16f205fc18302d9 0x20fa068c8f3058e 0xfa409040ed89ea 0x3ee20488b681ef) (w 0x47623a80a7037d 0x48612f85c50525 0x164c2c58aa304f5 0x13a428e80ae8277)) (q (w 0x5462d28da2815f 0x39a0b4c2af1b51 0x20620b6c14f1902 0xb1c6e0416582ca) (w 0x1f0c2ee806f041a 0x184c003824903d6 0x5de48a800111a6 0x5ee0f7848f0af1))) (q (q (w 0x8fc068806f0419 0x1c0bb8025085e 0x27bc465823f052a 0x16fc28e82890eee) (w 0x5dc48a823f000e 0x97c4d340d1852a 0x435080d082ef 0x346037890b122a)) (q (w 0x3420c2c4670bcd 0x3d405841ad8c1a 0xb4c2f281db01f2 0x1714365877d05a2) (w 0x28dc4c880048163 0x201c11887930fe2 0x200c0378804800b 0x682002c00501eb)))) (q (q (q (w 0x3e616882d303b6 0x23a20d0c08b1c7d 0x444e1405d80ba 0x11fc40c401184ba) (w 0x50e0538142835f 0x1bc49284f912d5 0x2d1455241bb9a3a 0x13dc40141bf8a4a)) (q (w 0x88c11d41d78ffe 0x24c51b41d9864a 0x44400a40938452 0xb4a00ac265009e) (w 0x71a05cc0b30172 0x1782088c01b003e 0x1ccc3ad41c78d12 0x76e29081f309ea))) (q (q (w 0x2062006c00d0de9 0xa5c3d3419b8336 0x42a0f2c01d003e 0x762085c09b028a) (w 0x24220ecccff18aa 0x7620f4c90d00de 0x1f520eccc8917e6 0x248a100c7d900de)) (q (w 0x243a106c92500de 0x33406842158026 0x34627b8122819b 0x42a091c33504c5) (w 0x13a40cc410b88d2 0x106020835e8333 0x245205fc13f017d 0xc5c48a42238b62))))) (q (q (q (q (w 0x8fe18d8914844f 0x2452124c3191229 0x181448a4263997a 0x7d62f981f484cf) (w 0x2062086c10d1031 0xbdc40c40ff81fe 0x56e0ad881884df 0x20620afc15f1031)) (q (w 0x56440c405580aa 0x55e0ab881882b3 0x2062089c1131031 0x4140f64115822a) (w 0x72c07e8070820b 0x7d2038c18900fe 0x3f620e807f8266 0x1ca44628225184d))) (q (q (w 0x19b4337846d149a 0x5146088a45010e 0xe40c184f70132 0x36ec11382668073) (w 0x2242cd80d6810f 0x4bc16e4089829a 0x21c05282da825f 0x1fc0334087844e)) (q (w 0x85443e407f81ee 0x23340e488ae814b 0xc5207bc25f04ba 0x4ce13981a50362) (w 0xb720a6c1e705b5 0x5320d2c19b01fe 0x6920a6cdbb0492 0x1da0d8cdbb047e)))) (q (q (q (w 0x10c03941ed82be 0x80c15783308087 0xb64086812480e7 0x1e40c6807703ce) (w 0x452086c15f02b2 0x3fc16c81f903f6 0x5740b28331031a 0x1540fd811681ff)) (q (w 0x6940f841158336 0x36ec1398227010e 0x88c27e41178336 0x6360e6883c824b) (w 0x5540e383f30275 0x171412f84ad0a3a 0x6ec076890a8277 0x73407a40ed8e16))) (q (q (w 0x59c66641558006 0x71e0aa887c82cf 0x66c0d8814d00ed 0x536131890e80ef) (w 0x20120d8c063121d 0x147408e41e78006 0x3d208ec18309ee 0x1f9200cc11d0032)) (q (w 0x40c16c411d835a 0x7845a180f88207 0x1c443bb86c705a2 0x26c23a80b10bca) (w 0x2c629582650b8a 0x18c385818d000d 0x1df462581d881f3 0x63660289970daa)))))) (q (q (q (q (q (w 0x213c456890d0fb2 0x53407c88d312fa 0x24a07cc87d0e16 0x31a049c21509ee) (w 0x2f2063c229157a 0x249c02e88af1572 0x4c48589590126 0x24e3e1806f107a)) (q (w 0x76623380c70429 0x1c2c3e1814d000e 0x1c2c0a68093109e 0x20a07cc0f911a6) (w 0x69403b808100aa 0x1b4c5aa40819b76 0x25dc04080838286 0x9cc113815500c6))) (q (q (w 0x60c2338291116e 0x8040f48211041a 0x20623380c7039a 0x31e4be80cd12ad) (w 0x25e4063849903bd 0x20402e897d00de 0x234c3e1814d0e16 0x1d3c510408181f2)) (q (w 0x11c39d86db0182 0x242c4ac8927017a 0x76402e897d00de 0x20443e82150452) (w 0x234c3e1814d0e16 0x22aa040c83d01f2 0x634060c8ad00de 0x3e60e681e90402)))) (q (q (q (w 0x50e114852b1a89 0x5340a180f90149 0x20409b870b0f86 0x1b5457040a591a6) (w 0x3014037899712f2 0x25f20aac87d12fa 0x29445781550126 0x4dc385814d11a6)) (q (w 0x56c03b40938102 0x1f445b82730106 0x4dc0a1887d038e 0x77a03bc7c303b2) (w 0x8dc063832d147a 0x21f44be806f12f2 0x2f451f804680fb 0x1bc4858959124e))) (q (q (w 0x1f410a897d0452 0x534385807700ba 0x234c04081370f86 0x21f2023c83d0126) (w 0x494487407781f2 0x5343858077038e 0x48a03bc8d3008e 0x7dc04f84c3001e)) (q (w 0x96436986a7149a 0x17840938cff0b12 0x14ac0bf822918f6 0x6f448687d91752) (w 0x14ac14283ef00ca 0x2afc45b400f8452 0x854114852b001e 0x234c023814d0e16))))) (q (q (q (q (w 0x1bc4a9400f80ee 0x3c3f9404792aa 0xb72007c83d000e 0x73c00740778202) (w 0x1f66d9890e801f 0x3a03bc22700ed 0x33c024400f80fa 0x1260fe81ff00aa)) (q (w 0x1564878aaf1139 0x794040c0590211 0x33408b818e8107 0x243c113827300ee) (w 0x36ec2b680830446 0x37404a81d10336 0x1ae436d87771362 0x1df439a834b0f06))) (q (q (w 0x6143bf8707154e 0x147410a887d0f86 0x1ee40dc879280ef 0x25409d808103ca) (w 0x1ddc4d8802501ba 0xd2c3c186b90db6 0x1c1c553877d0e6a 0x20628e81850efe)) (q (w 0x55c07780cb00d1 0x11421f80550396 0x38ac4878025113a 0x1dc04088b680d3) (w 0x2d543e1821510fa 0x1f0c0c287830db6 0x12b40b340778a3a 0x243c38581950872)))) (q (q (q (w 0x3584385851d001e 0x234c385814d00ee 0x179a03bc7f3001e 0x147403b846f006e) (w 0xde385814d11a6 0x164045810711d9 0x1de408489a300e2 0x1ddc4d8825d1636)) (q (w 0x1ae404a86db0d1e 0xb2428e81850f06 0x1a648782c900d2 0x1c63e18195121d) (w 0x1a610a887d00d2 0x1c47248e2b00a9 0x179c10e87830d72 0x1474034846f050a))) (q (q (w 0x3c0a6821510fa 0xdc27484f511a6 0xde469829b0e16 0x6c202ac46f0bcd) (w 0x234c0018007006e 0x1a60978086806f 0x243a038c1d3121d 0x1c401b40778272)) (q (w 0x62428288d2806f 0x56c07840818e16 0x9cc0698045087e 0x22bc493808b00da) (w 0x243c1648d451416 0x3c435c81a08107 0x614022843f0f06 0x9b429088af113a))))))) (q (q (q (q (q (q (w 0x1a40b740458592 0x1140668273044e 0x15b46dd8083026e 0x16940c482310a42) (w 0x1a648782c904da 0x5dc09081a7115d 0x243c0c48069116e 0x1c2c4698003000a)) (q (w 0xdc43e80810f86 0x102034c00f029a 0x9c1348927087e 0x89c0b780d309d2) (w 0x4dc02280cd04e6 0x62411885210106 0xb24385826d0b4a 0x234c00187c3000a))) (q (q (w 0x53443e8081121e 0xdc0348129001e 0x7dc0068582800b 0x2bc355875d0b86) (w 0x1cec39a8553198e 0x2b9c0cc892711da 0x6546f380e909d2 0x360c482310a42)) (q (w 0x1fac0ed81510fe9 0x1694002800d100e 0xc0c48081121e 0x3c0a6870b10fa) (w 0x1d5a002c8d3006e 0x1400781b3145a 0x331c2178668801b 0x9e31b89270b8a)))) (q (q (q (w 0x92c0a986490075 0x293404283291736 0x22fc3b2875b0db6 0x13d41a481f3079e) (w 0x62c0b08911124e 0x8c429081c1004e 0x6cc51680090e16 0x3403288b7121e)) (q (w 0x234c01b814d001e 0x612006c7c3000a 0x240068807157a 0x1c2c290814d0f86) (w 0x2646980370462 0x25a006c1bd121d 0x243c2cd89f90b4a 0x2400781b3145a))) (q (q (w 0x2b044ab4027800a 0x82c59f8065116e 0x2401381e70b36 0x144698037001e) (w 0x282a002c0710362 0x21f40c4814b014e 0x53400281b10462 0x152004c0370e16)) (q (w 0x3a449387350efa 0xb240ca8c3b15ce 0x243e1890f0b4a 0x1c2c03b81b10a42) (w 0x1401b800f029a 0xe00187f310fa 0x261f781c1121d 0x3a013c4f50ba5))))) (q (q (q (q (w 0x412004c0030012 0x1f0c05a800d197e 0xdc00782bf0012 0x2603e8003000a) (w 0xee1f78d4500b9 0x243c2d282c11875 0x1484118803b0f86 0x3c38580090362)) (q (w 0x140a6814b006e 0x412004c07d0006 0x363e1800d0386 0x14840138285124d) (w 0x7ca006c00d0462 0x8c4403892702e2 0x1484118800d050a 0x1c2c03e80090362))) (q (q (w 0x1401b814d001e 0xe13c88d30006 0x25f2002c1ad121d 0x48445b4009835a) (w 0x3e0ac81ec801b 0x9e4be806f12f1 0x2fa01bc2b3121d 0x1ae402681e508d6)) (q (w 0x1d643b2875b1362 0xee28e84f70306 0x1060d784550225 0x23cc022c2b31875) (w 0x1fc020806680ab 0x3e099800e8083 0x213a02ec00511a5 0x2d7c59f4065823a)))) (q (q (q (w 0xc00086a080d3 0x1de487800700e3 0x15f42bd828302f5 0x13a465588c7033e) (w 0x1c2c2908557095a 0x27bc39e81b10b7e 0x1c1c3be87350eee 0x236203ec0030efe)) (q (w 0xc385887d04ba 0x228405087ea80ff 0x2c6c0df88b70392 0x446981ad0242) (w 0x210c67380648103 0x331c3c186b90102 0x234c43e81890cea 0xc2df870b0002))) (q (q (w 0x1f445140658362 0x32744f9801f11f2 0x16fc29084670512 0x24f438581b10006) (w 0x20e0d588d28103 0x994042c48d0171 0x1b1c2df82751506 0x1d9c53f808313de)) (q (w 0x1e04388872b0f8a 0xa243bb87830efa 0x24f42df800108ce 0x1a404080431136) (w 0xaf40d6883d176e 0x234c290806504de 0xc03b870b0002 0x1c2a034c90f0362)))))) (q (q (q (q (q (w 0x242040c1b1039a 0x1d9c53f811b0486 0xd4431f872b0d2e 0x1ddc3c1889b066a) (w 0x27cc070803d0176 0x16fc29084670512 0x6c438584f702fe 0xc00088d304de)) (q (w 0x1f0402981aa8107 0x5cc3fd808311ea 0x6b4040887d057a 0x234c385806901ca) (w 0x6c400180770002 0x73441a4053921e 0x1ae415982c51636 0x19d46638783049a))) (q (q (w 0x4ac12640698312 0x21f42cd82bd01ae 0x234c487805300d2 0x1dc2df870b0002) (w 0x234c01881b10006 0x5a029c0030002 0x13c0c58351005a 0x1b1c3be80150162)) (q (w 0x19d43c186870eee 0xc2df81b10e16 0x7aa00ac09b08ea 0x7bc1d086590f6e) (w 0x4d411084bd0466 0x194c46384a117a6 0x155c25684e9198e 0x243c00088d30a42)))) (q (q (q (w 0x1cd43bb89ef0e7a 0x19d43bf87070efa 0xc2df81b10e16 0x84c0ee8506802f) (w 0x39c0288c390d26 0x42c2c783e3130a 0x1c543e281450136 0x5244f785bf016e)) (q (w 0x46c49e88f908de 0x20f40218bb71146 0x14842378065057a 0x1a1c320877706de) (w 0x19d43c0872b0f06 0x16fc0d8870b00a6 0x234c03b8017035a 0x7ac48780030002))) (q (q (w 0xc487800111a6 0x3643db85fa805b 0x71400d802b0716 0xd0c0b1808f0326) (w 0x13141e385510ab6 0x146406883d901be 0x8b427b8bbd0456 0x5c479802d02fe)) (q (w 0x1aac34e87350e0e 0x1e0c3be877f13de 0x1dc2df86750eee 0x1c2c0d885210006) (w 0x932015c90f00a6 0x16fc00b806904fe 0x1c2c487802b00ee 0xc00088d30362))))) (q (q (q (q (w 0x1c2c27a80c4802f 0xb627a82688057 0x20fc44e81c90019 0xb443e800111a6) (w 0x6c4663801700fe 0x1dc2df887d0312 0x212006c70b0006 0x1b1c5418265002a)) (q (w 0x1cac53f877713de 0xc2df82890f02 0x6ac0d8870b0a42 0x1d421787f50ece) (w 0x234c15e807d0cd2 0x1ee4006890f0002 0x1ddc4f7801711da 0x1e04395877d0e22))) (q (q (w 0xc03b85bf0512 0x5638581b10a42 0x5f40d484150151 0x16ac48d88cb0cd2) (w 0x1ddc4f78015113a 0x148448c828b0512 0x234c15e80170e16 0x3441e890f0002)) (q (w 0xc03b85bf0bba 0x943e140158362 0x1c2c0d88077002a 0x15ec4798260802b) (w 0x246c27a83cf063a 0x5c290820b06d2 0x2243bf8707107a 0x446982bd002a)))) (q (q (q (w 0x6c4001800d121e 0x234c0f5870b00ee 0x3648780030002 0x1c2a00ac01711dd) (w 0x543f981b104fa 0x243c00088d3035a 0x234c0f58003001a 0x3648780030002)) (q (w 0x5600184d300b9 0x18c28e820f0005 0x8ea00bc70b121e 0x9541fd402d8506) (w 0x10e35c89a1149a 0x13e05087910f12 0x14607380f306f5 0x14e00184d30d41))) (q (q (w 0xb1402ecbb712ad 0xa3c0244065924e 0xb84287836f001a 0xf3c38580030aae) (w 0xd40a780508093 0x2964470802c80a3 0xc385825f009e 0x1cc0af806a805b)) (q (w 0x22dc036831504e6 0x1244578051005a 0x255c28f85110b52 0x1941a483cf05c2) (w 0x234c162820302ca 0x1f742ab870b09d2 0x201c05080031222 0xb6006801310fa)))))))) (q (q (q (q (q (q (q (w 0x201c016800b0155 0x5438580531292 0x18c26988d3058a 0x172005c90f0006) (w 0x134c46982c503a6 0x1baa016c90f0006 0x43c05086f30086 0x249c0158349079e)) (q (w 0x252440380f7005a 0x2c0e987dd1222 0x4c03182c510fa 0x343858203121e) (w 0x5400184d311a6 0x290c1e6400b907a 0x1ac453c87270f12 0x17e2015c4670b7e))) (q (q (w 0x38c521816d1872 0x12e419a834f07c6 0x35a44f786410e0e 0x1e0c3bf826b1462) (w 0x2dc14480a10eee 0x1c2c28e80030b7e 0xb140988918805b 0x2c43e8043805a)) (q (w 0x4c00a84d311a6 0x243c0318003001a 0x16fc2ab8bd28093 0x1c2c27a851d0006) (w 0x51c3ac404f879e 0x147400185bf0af6 0x1461e7870b09ea 0xd40a78617036d)))) (q (q (q (w 0x4f40618a24806b 0x1b8c1b280350436 0x156c2aa821f045e 0x11ac22d84f500a2) (w 0x1c2c00188f5048e 0x14745e940518f82 0x12fc128873080a7 0x14c2aa821700b2)) (q (w 0x14404e808d04ae 0x13c123845b08d6 0x16fc02484f5079e 0x23d43e0870b0a3a) (w 0x2c43e802d0ff2 0x4c00a84d311a6 0x243c0318003001a 0x10c027819c8093))) (q (q (w 0x21f401680491142 0x80c487801300c6 0xc26988d3001a 0x2e41e800b002a) (w 0x114400ac0fd082d 0x10e0068214805b 0xc6001803102d5 0x1e0c3be86b90159)) (q (w 0x16fc385851d0bbe 0x2c01840498006 0x10c43e404f87de 0x14a41a78a308087) (w 0xc400185bf0e16 0x22c024890a80a3 0x22dc07f8079022a 0xc423385dd0522))))) (q (q (q (q (w 0x4c43e818300de 0xb1c385804f001a 0x134c48788d302ba 0xe02029c00307de) (w 0x5e406d8551005e 0x1cd455587fb085a 0x1341a1877d0eb6 0x147407587f50512)) (q (w 0x14c07a81d7004a 0x16fc1f784d30032 0x1bc01884670006 0x243c009887d0306) (w 0x66385804f001a 0x81a012c1970e95 0x30415982730612 0x96c2548137004a))) (q (q (w 0xac2fd848d12a6 0xa1c35e87270f12 0x7a410080510a2e 0x1ac413588b714f2) (w 0x2f2c09f80a10cae 0x4c43e81830032 0x13c487806f11a6 0x3438585bf08ce)) (q (w 0xc1f784d30062 0x234c4878613000e 0x4e00183ef09a6 0x86401982390345) (w 0x2440340198d22 0x9600987c28013 0x902002c0050fe5 0x13404e802b8d7a)))) (q (q (q (w 0x13dc0c1851d0092 0x8ba017c25d0e16 0x27bc4d28245118a 0xc38586af0d6a) (w 0x26c40f2404f8062 0xc2df86af009e 0x97405f802a809f 0x604018802f08d6)) (q (w 0x7c0f1402b8e16 0x13c015801d0036 0x9dc017845b08d6 0x5040c185bf04ba) (w 0x1c2c28e84f70076 0x1444d80310006 0x1c021890f00c6 0x31d4162883e8037))) (q (q (w 0x59401880030082 0xb1461d401d801a 0x91c00e88451236 0x177c3bb89b103ca) (w 0xc2df81b508ae 0x1c2c28e80050062 0x12c2de401d91e6 0x1d0a015c8f30806)) (q (w 0x43400e802b03aa 0x4200ec00d02ca 0x1b1c4f786b903ca 0x26543bb87831362) (w 0x1474487801d116e 0x85443e80030e16 0x6c400680250036 0x46003889b002e)))))) (q (q (q (q (q (w 0x594184800f00e5 0x3b2007c8b7055e 0x9342d5806f1b52 0x147406e887c802f) (w 0x3410a80630e16 0xc40058037002e 0x230c3aa401b921e 0x23843b288b70c82)) (q (w 0x31d448d401d823e 0xd9400e823b006a 0x16ac247849d093e 0x5c126800300c6) (w 0x243c018800b006e 0x14745a082170dca 0x243c00180630e16 0x76018846b08b6))) (q (q (w 0x7404680590035 0x1c2c006821510fa 0xc422d846b042e 0x8f41e7824e8037) (w 0x3402b805f0f72 0xc400185bf0642 0x7638580630a3a 0x963c489bb0145)) (q (w 0xc031870b0036 0x1ab400e401b921e 0x11ac22d82350036 0xdc0058017049a) (w 0xc40028011121e 0x16fc24e8bd28037 0x243c031870b0a3a 0x3a00ec0030062)))) (q (q (q (w 0xf3c4dd883f132a 0x742fb8bdd0f12 0x93400b801b0aaa 0xc2df800501aa) (w 0x34018800b006e 0x4448780630a3a 0x94463400f8e16 0x1c2c27485bf003a)) (q (w 0xc48780630aae 0x843dc400f801e 0x47c2c1814f04a6 0x6e018800d0952) (w 0xf3c41f82030339 0x93400b80750036 0x27bc002800d0642 0x1c1c3be86ed0eee))) (q (q (w 0x177c3c0872b0efe 0x147401880030b7e 0x27bc465870b00c6 0x147400785df0eee) (w 0x243c005803700c6 0xc2df870b0022 0x19c023400b8062 0x3e00987c30916)) (q (w 0x5e0c1812d138d 0x145c10b85fb0f0a 0x116c00185bf0e16 0x243a00dc03108d6) (w 0x4c0dd87c3008a 0x7600881190016 0x8341b286f1171d 0x127400786e50d6e))))) (q (q (q (q (w 0x145c00d8217002e 0xc4235845b0e16 0x1400e80dd0402 0x3410a887d0306) (w 0x2c0e6870b0016 0x1c2c006821510fa 0x189c03a8018801f 0x4442fc8b590ab6)) (q (w 0x1df434b87890e6a 0x134395808d013a 0x13dc01e80490bbe 0x21f40c181b10a3a) (w 0xa3c002800d042a 0xc2df870b0022 0x16007800b0062 0x21f40d880291555))) (q (q (w 0xc2df800d042a 0x1c385800b000a 0x1e2d58168800b 0x1619980c90009) (w 0x16002816b0005 0x5ac0d6833f0ae1 0x4c3e1890f0006 0x243c003883c8017)) (q (w 0x2f7a003c00302d6 0xfa40168015072a 0x30ec0118957084e 0x1ea007c0310006) (w 0x27bc383872b00ea 0x1dfc3c0801f040a 0x194c104851d0eee 0x3c2df846f191e)))) (q (q (q (w 0x1c2ab84e900e2 0x243c01b80630b56 0x400280310e16 0x6006800302d6) (w 0x29644c288c500c1 0x1cac4d280330166 0x97c58986c713de 0x22dc35786b70d6a)) (q (w 0x2640a2818301f6 0x3410a887d000a 0x1c2c27b80030062 0xe2003c00b0002) (w 0x1fcc477890b0a12 0x243c03781ad00aa 0x21f400280310e16 0x34001816b042a))) (q (q (w 0xa007c00b0002 0x60c002803102ea 0x176c08140118e16 0x34cc01f8b670322) (w 0x34143806d04e6 0xc0b582b3000a 0x315c35740058b56 0x1445b80fb0b96)) (q (w 0x9c00181b30e16 0x1b402d40058022 0x9c0028007050e 0x85443e80110fba) (w 0x3c00081b3001a 0x5ac2d582b3035a 0x16005890f0006 0x1c2c07a8c790011))))))) (q (w 0x60c002800302d6 0x2c10a887d0002 0x6b4007870b001a 0x1c4001816b121e) (w 0xccc00987c3121e 0x187099a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1127 u82 82),Z2152,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z367 71),Z4023,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2368,Z3451⟩,⟨⟨Z635,Z4091,Z635,Z635⟩,Z1546,(R u37 Z2710 37),Z3689⟩,⟨Z878,(R Z1865 u116 116),(R Z2884 u64 64),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3972 u43 43),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1186,Z2222,(R u128 Z3314 128)⟩,⟨⟨Z456,Z4041,Z456,Z456⟩,Z1389,Z2444,Z3522⟩,⟨⟨(R u7 Z720 7),Z4109,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1606,Z2766,Z3754⟩,⟨Z940,(R u37 Z1906 37),(R u121 Z2944 121),Z3902⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,Z1209,Z2271,Z3339⟩,⟨⟨Z496,(R Z4057 u43 43),Z496,Z496⟩,Z1435,(R Z2565 u58 58),Z3577⟩,⟨⟨Z769,Z4134,Z769,Z769⟩,(R u101 (R u65 Z1703 65) 101),Z2795,Z3787⟩,⟨(R Z991 u28 28),(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57),Z3921⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1244 57),Z2336,Z3415⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4073,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1498,(R (R Z2643 u113 113) u116 116),Z3635⟩,⟨⟨Z807,(R Z4150 u60 60),Z807,Z807⟩,Z1765,Z2824,Z3830⟩,⟨Z1032,Z2064,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1145 7),(R Z2164 u122 122),(R u128 Z3295 128)⟩,⟨⟨(R u1 Z398 1),Z4028,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1338 u82 82) u122 122),Z2379,Z3467⟩,⟨⟨(R Z675 u30 30),Z4095,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1580,(R u101 Z2729 101),Z3701⟩,⟨Z882,(R Z1869 u116 116),(R u57 Z2923 57),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3976,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2255,Z3321⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1393,(R (R Z2461 u44 44) u64 64),Z3531⟩,⟨⟨(R u71 Z740 71),Z4113,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2770,Z3760⟩,⟨Z952,(R u37 Z1912 37),(R u121 Z3028 121),Z3906⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3993,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1219,(R u37 Z2287 37),Z3359⟩,⟨⟨Z525,Z4061,Z525,Z525⟩,Z1440,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3591⟩,⟨⟨Z773,Z4138,Z773,Z773⟩,Z1726,Z2799,Z3801⟩,⟨(R Z995 u28 28),Z2022,(R u57 Z3117 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4011,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1251 57),Z2342,Z3430⟩,⟨⟨Z581,Z4077,Z581,Z581⟩,Z1531,Z2648,Z3652⟩,⟨⟨(R u1 Z817 1),Z4154,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1813,Z2855,Z3835⟩,⟨Z1058,(R u121 Z2093 121),(R u128 Z3188 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),(R Z2169 u122 122),(R u128 Z3302 128)⟩,⟨⟨Z446,Z4032,Z446,Z446⟩,Z1355,(R Z2404 u43 43),Z3500⟩,⟨⟨Z697,Z4099,Z697,Z697⟩,Z1585,Z2754,Z3710⟩,⟨Z887,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3886⟩⟩,⟨⟨⟨Z156,Z3980,Z156,Z156⟩,Z1197,Z2259,Z3325⟩,⟨⟨Z478,Z4049,Z478,Z478⟩,Z1426,(R u57 Z2497 57),Z3564⟩,⟨⟨(R u71 Z748 71),Z4118,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1653,Z2776,Z3775⟩,⟨(R Z969 u81 81),(R u101 Z1936 101),(R u121 Z3038 121),Z3910⟩⟩,⟨⟨⟨Z264,Z3997,Z264,Z264⟩,Z1224,(R u101 Z2307 101),Z3385⟩,⟨⟨(R Z540 u73 73),Z4065,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1469 u30 30) u31 31),Z2594,Z3614⟩,⟨⟨Z777,(R Z4142 u43 43),Z777,Z777⟩,Z1732,Z2806,Z3822⟩,⟨(R (R Z1019 u82 82) u116 116),Z2029,(R u121 Z3132 121),Z3929⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4015,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1268 121),Z2346,Z3436⟩,⟨⟨Z598,Z4083,Z598,Z598⟩,Z1535,Z2654,Z3658⟩,⟨⟨Z865,Z4158,Z865,Z865⟩,Z1830,Z2862,Z3861⟩,⟨Z1088,Z2124,(R Z3209 u122 122),Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u71 Z1174 71),Z2218,(R u128 Z3307 128)⟩,⟨⟨Z452,Z4036,Z452,Z452⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2432,Z3510⟩,⟨⟨(R u7 Z707 7),Z4105,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1594,Z2760,Z3742⟩,⟨Z924,(R u101 Z1898 101),(R u121 Z2937 121),Z3898⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,Z1201,Z2265,Z3332⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4053,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1430,Z2557,Z3570⟩,⟨⟨Z761,(R Z4126 u60 60),Z761,Z761⟩,(R u37 (R u1 Z1677 1) 37),Z2791,Z3782⟩,⟨Z974,(R u37 (R u7 Z1971 7) 37),(R u128 Z3084 128),Z3915⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4002,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1233,Z2330,Z3395⟩,⟨⟨Z548,Z4069,Z548,Z548⟩,Z1494,(R Z2616 u59 59),Z3618⟩,⟨⟨Z787,(R Z4146 u43 43),Z787,Z787⟩,Z1755,Z2813,Z3826⟩,⟨Z1023,Z2034,(R u121 Z3149 121),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4019,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2351,Z3443⟩,⟨⟨Z609,(R Z4087 u43 43),Z609,Z609⟩,Z1540,Z2663,Z3665⟩,⟨⟨Z873,Z4163,Z873,Z873⟩,(R Z1843 u44 44),Z2875,Z3874⟩,⟨Z1105,(R (R Z2140 u44 44) u58 58),(R (R (R Z3233 u31 31) u59 59) u64 64),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3956,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1128 u82 82),Z2156,(R u128 Z3247 128)⟩,⟨⟨Z386,Z4025,Z386,Z386⟩,Z1326,Z2374,Z3452⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4092,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1548,(R u37 Z2712 37),Z3690⟩,⟨Z879,Z1866,(R Z2885 u64 64),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1187,Z2250,Z3317⟩,⟨⟨Z457,(R Z4042 u43 43),Z457,Z457⟩,Z1390,(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨⟨(R u7 Z723 7),Z4110,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2767,Z3756⟩,⟨Z943,(R u37 Z1907 37),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3903⟩⟩,⟨⟨⟨Z186,Z3990,Z186,Z186⟩,Z1210,(R u37 Z2278 37),Z3341⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,Z1436,(R Z2566 u58 58),Z3578⟩,⟨⟨Z770,Z4135,Z770,Z770⟩,Z1712,Z2796,Z3789⟩,⟨(R Z992 u28 28),(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57),Z3922⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1245 57),Z2339,Z3417⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4074,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1499,(R (R Z2644 u113 113) u116 116),Z3644⟩,⟨⟨Z808,Z4151,Z808,Z808⟩,(R Z1787 u43 43),Z2829,Z3831⟩,⟨(R Z1044 u5 5),(R u57 Z2070 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1148 7),(R Z2166 u122 122),(R u128 Z3296 128)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,(R (R Z1339 u82 82) u122 122),Z2382,Z3469⟩,⟨⟨(R Z678 u30 30),Z4096,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1581,(R u101 Z2736 101),Z3703⟩,⟨Z883,(R Z1870 u116 116),(R u57 Z2924 57),Z3883⟩⟩,⟨⟨⟨Z141,(R Z3977 u60 60),Z141,Z141⟩,Z1194,Z2256,Z3322⟩,⟨⟨Z461,Z4046,Z461,Z461⟩,Z1422,(R u128 Z2464 128),Z3534⟩,⟨⟨(R u71 Z742 71),Z4114,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2771,Z3762⟩,⟨Z961,(R u37 Z1913 37),(R u121 Z3029 121),Z3907⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1220,(R u37 Z2291 37),Z3372⟩,⟨⟨Z526,(R Z4062 u60 60),Z526,Z526⟩,Z1441,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3593⟩,⟨⟨Z774,Z4139,Z774,Z774⟩,Z1727,Z2801,Z3806⟩,⟨(R Z996 u28 28),Z2025,(R u57 Z3118 57),Z3926⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4012,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1253 57),Z2343,Z3432⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,Z1532,Z2650,Z3653⟩,⟨⟨(R u1 Z823 1),(R Z4155 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1814,Z2856,Z3837⟩,⟨(R (R Z1072 u69 69) u81 81),(R u121 Z2096 121),(R u128 Z3198 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1167 71),Z2198,(R u128 Z3303 128)⟩,⟨⟨Z447,Z4033,Z447,Z447⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2408 u43 43),Z3503⟩,⟨⟨Z701,Z4100,Z701,Z701⟩,Z1586,Z2755,Z3712⟩,⟨Z917,(R u101 Z1890 101),(R u57 Z2928 57),Z3895⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,Z1198,Z2260,Z3327⟩,⟨⟨Z479,Z4050,Z479,Z479⟩,Z1427,(R u57 Z2499 57),Z3566⟩,⟨⟨(R u71 Z749 71),Z4120,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1659,Z2784,Z3776⟩,⟨Z970,(R u101 Z1937 101),(R u121 Z3039 121),Z3912⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3999,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1225,(R u101 Z2313 101),Z3386⟩,⟨⟨(R Z541 u73 73),Z4066,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1470 u30 30) u31 31),Z2601,Z3615⟩,⟨⟨Z778,(R Z4143 u43 43),Z778,Z778⟩,Z1734,Z2807,Z3823⟩,⟨(R (R Z1020 u82 82) u116 116),Z2030,(R u121 Z3136 121),Z3930⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4016,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1274 121),Z2347,Z3437⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,Z1536,Z2657,Z3660⟩,⟨⟨Z866,Z4160,Z866,Z866⟩,Z1831,Z2866,Z3866⟩,⟨(R Z1098 u30 30),Z2126,Z3211,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3968,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1175 71),Z2219,(R u128 Z3308 128)⟩,⟨⟨Z453,Z4037,Z453,Z453⟩,Z1372,Z2435,Z3512⟩,⟨⟨(R u7 Z710 7),(R Z4106 u43 43),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1595,Z2762,Z3746⟩,⟨Z926,(R u101 Z1899 101),(R u121 Z2938 121),Z3899⟩⟩,⟨⟨⟨Z162,Z3985,Z162,Z162⟩,Z1202,Z2266,Z3333⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4054,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1431,Z2560,Z3572⟩,⟨⟨Z764,Z4128,Z764,Z764⟩,(R u37 (R u1 Z1678 1) 37),Z2792,Z3783⟩,⟨Z976,(R u37 (R u7 Z1973 7) 37),(R u128 Z3097 128),Z3916⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4003,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1235,Z2332,Z3397⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,Z1495,(R Z2618 u59 59),Z3619⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,(R Z1760 u66 66),Z2815,Z3827⟩,⟨Z1025,Z2055,(R u121 Z3150 121),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4020,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2353,Z3445⟩,⟨⟨(R Z621 u5 5),(R Z4088 u43 43),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1543,Z2666,Z3666⟩,⟨⟨Z875,Z4164,Z875,Z875⟩,(R Z1844 u44 44),(R Z2880 u64 64),Z3875⟩,⟨Z1117,(R (R Z2141 u44 44) u58 58),(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z3952 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3957 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1135 7),Z2158,Z3263⟩,⟨⟨(R u1 Z389 1),(R Z4026 u43 43),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1336 u82 82) u122 122),Z2375,Z3454⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,Z1550,(R u37 Z2716 37),Z3696⟩,⟨Z880,(R Z1867 u116 116),(R u128 Z2887 128),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1189,Z2251,Z3318⟩,⟨⟨Z458,Z4043,Z458,Z458⟩,Z1391,(R (R Z2458 u44 44) u64 64),Z3525⟩,⟨⟨(R Z728 u31 31),(R Z4111 u60 60),(R Z728 u31 31),(R Z728 u31 31)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2768,Z3758⟩,⟨Z948,(R u37 Z1909 37),(R u121 Z3026 121),Z3904⟩⟩,⟨⟨⟨Z187,(R Z3991 u43 43),Z187,Z187⟩,Z1212,(R u37 Z2281 37),Z3351⟩,⟨⟨(R Z515 u43 43),Z4059,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1438,(R Z2567 u58 58),Z3579⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,Z1723,Z2797,Z3792⟩,⟨Z993,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57),(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4009 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),Z2340,Z3424⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4075,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1527,(R Z2645 u116 116),Z3645⟩,⟨⟨Z810,Z4152,Z810,Z810⟩,(R Z1791 u43 43),Z2833,Z3832⟩,⟨(R Z1046 u5 5),(R u57 Z2074 57),(R (R Z3183 u30 30) u58 58),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3961,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1158 71),(R Z2167 u122 122),(R u128 Z3297 128)⟩,⟨⟨Z443,Z4030,Z443,Z443⟩,(R (R Z1340 u82 82) u122 122),Z2385,Z3488⟩,⟨⟨Z680,(R Z4097 u60 60),Z680,Z680⟩,Z1582,(R u101 Z2742 101),Z3707⟩,⟨Z884,(R u37 Z1875 37),(R u57 Z2925 57),Z3884⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,Z1195,Z2257,Z3323⟩,⟨⟨Z462,(R Z4047 u60 60),Z462,Z462⟩,Z1424,(R u57 Z2490 57),Z3545⟩,⟨⟨(R u71 Z745 71),Z4115,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2772,Z3763⟩,⟨(R Z964 u81 81),(R u101 Z1932 101),(R u121 Z3036 121),Z3908⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,Z1221,(R u37 Z2296 37),Z3382⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,Z1447,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3596⟩,⟨⟨Z775,(R Z4140 u43 43),Z775,Z775⟩,Z1728,Z2803,Z3816⟩,⟨(R Z1017 u82 82),Z2026,(R u57 Z3123 57),Z3927⟩⟩,⟨⟨⟨Z334,Z4013,Z334,Z334⟩,(R u57 Z1254 57),Z2344,Z3433⟩,⟨⟨Z596,Z4079,Z596,Z596⟩,Z1533,Z2651,Z3654⟩,⟨⟨(R u1 Z827 1),Z4156,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1817,Z2859,Z3841⟩,⟨Z1076,(R u121 Z2102 121),(R u128 Z3199 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1171 71),Z2205,(R u128 Z3305 128)⟩,⟨⟨Z450,Z4034,Z450,Z450⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2414,Z3508⟩,⟨⟨Z702,Z4102,Z702,Z702⟩,Z1590,Z2757,Z3713⟩,⟨Z919,(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3896⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z1199,Z2261,Z3328⟩,⟨⟨Z482,Z4051,Z482,Z482⟩,Z1428,(R u57 Z2503 57),Z3568⟩,⟨⟨(R u71 Z751 71),Z4122,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2786,Z3778⟩,⟨Z971,(R u101 Z1939 101),(R u121 Z3040 121),Z3913⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,Z1226,(R u101 Z2317 101),Z3388⟩,⟨⟨Z546,Z4067,Z546,Z546⟩,(R Z1472 u30 30),Z2607,Z3616⟩,⟨⟨Z780,(R (R Z4144 u43 43) u60 60),Z780,Z780⟩,Z1735,Z2808,Z3824⟩,⟨(R Z1021 u116 116),Z2031,(R u121 Z3138 121),Z3931⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4017,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1288,Z2348,Z3439⟩,⟨⟨Z602,Z4085,Z602,Z602⟩,Z1537,Z2659,Z3661⟩,⟨⟨Z868,Z4161,Z868,Z868⟩,(R Z1839 u44 44),Z2869,Z3868⟩,⟨Z1099,Z2135,Z3225,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3969,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,Z2220,(R u128 Z3309 128)⟩,⟨⟨Z454,Z4038,Z454,Z454⟩,Z1375,Z2437,Z3515⟩,⟨⟨(R u7 Z714 7),Z4107,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1603,Z2764,Z3752⟩,⟨Z928,(R u101 Z1901 101),(R u121 Z2940 121),Z3900⟩⟩,⟨⟨⟨Z164,Z3986,Z164,Z164⟩,Z1203,Z2268,Z3335⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,Z1433,(R Z2562 u58 58),Z3574⟩,⟨⟨Z765,(R Z4132 u43 43),Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),Z2793,Z3784⟩,⟨Z977,(R u37 (R u7 Z1974 7) 37),(R (R Z3102 u116 116) u122 122),Z3919⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4004,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1239 57),Z2333,Z3412⟩,⟨⟨Z557,(R Z4071 u43 43),Z557,Z557⟩,Z1496,(R (R Z2641 u113 113) u116 116),Z3620⟩,⟨⟨Z796,Z4148,Z796,Z796⟩,(R Z1761 u66 66),Z2817,Z3828⟩,⟨Z1027,Z2056,Z3158,Z3935⟩⟩,⟨⟨⟨Z360,Z4021,Z360,Z360⟩,(R (R Z1312 u28 28) u58 58),Z2354,Z3446⟩,⟨⟨(R Z625 u5 5),Z4089,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1544,(R Z2668 u60 60),Z3668⟩,⟨⟨Z876,(R Z4165 u60 60),Z876,Z876⟩,Z1846,(R Z2881 u64 64),Z3876⟩,⟨(R Z1123 u82 82),(R Z2142 u58 58),(R (R (R Z3236 u31 31) u59 59) u64 64),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3958,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u7 Z1139 7),Z2161,(R u128 Z3291 128)⟩,⟨⟨(R u1 Z392 1),Z4027,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1337 u122 122),Z2376,Z3458⟩,⟨⟨Z670,Z4094,Z670,Z670⟩,Z1552,Z2722,Z3699⟩,⟨Z881,(R Z1868 u116 116),(R u128 Z2900 128),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,Z2252,Z3319⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,Z1392,(R (R Z2460 u44 44) u64 64),Z3528⟩,⟨⟨(R u71 Z736 71),Z4112,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2769,Z3759⟩,⟨Z950,(R u37 Z1911 37),(R u121 Z3027 121),Z3905⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3992,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1213,(R u37 Z2285 37),Z3353⟩,⟨⟨(R Z519 u43 43),Z4060,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1439,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3589⟩,⟨⟨Z772,(R Z4137 u60 60),Z772,Z772⟩,Z1724,Z2798,Z3794⟩,⟨(R Z994 u28 28),Z2011,(R u57 Z3116 57),(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1250 57),Z2341,Z3427⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4076 u60 60),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1528,(R Z2646 u113 113),Z3651⟩,⟨⟨(R u1 Z814 1),Z4153,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1799,Z2837,Z3833⟩,⟨Z1051,(R Z2086 u43 43),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3962,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1161 71),(R Z2168 u122 122),(R u128 Z3301 128)⟩,⟨⟨Z444,(R Z4031 u60 60),Z444,Z444⟩,Z1341,Z2392,Z3495⟩,⟨⟨Z690,(R Z4098 u60 60),Z690,Z690⟩,Z1584,Z2753,Z3708⟩,⟨Z885,(R u37 Z1883 37),(R u57 Z2926 57),Z3885⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,Z1196,Z2258,Z3324⟩,⟨⟨Z465,Z4048,Z465,Z465⟩,Z1425,(R u57 Z2493 57),Z3563⟩,⟨⟨(R u71 Z746 71),(R Z4116 u43 43),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u128 Z1641 128),Z2773,Z3764⟩,⟨(R Z966 u81 81),(R u101 Z1934 101),(R u121 Z3037 121),Z3909⟩⟩,⟨⟨⟨Z261,(R Z3996 u60 60),Z261,Z261⟩,Z1222,(R u101 Z2304 101),Z3384⟩,⟨⟨Z538,Z4064,Z538,Z538⟩,(R (R Z1468 u30 30) u31 31),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3613⟩,⟨⟨Z776,(R Z4141 u43 43),Z776,Z776⟩,Z1729,Z2805,Z3820⟩,⟨(R (R Z1018 u82 82) u116 116),Z2028,(R u57 Z3124 57),Z3928⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4014 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1265 121),Z2345,Z3434⟩,⟨⟨Z597,Z4080,Z597,Z597⟩,Z1534,Z2653,Z3656⟩,⟨⟨(R u1 Z830 1),Z4157,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1818,Z2860,Z3854⟩,⟨Z1077,Z2117,(R u128 Z3200 128),Z3945⟩⟩⟩,⟨⟨⟨⟨Z61,Z3966,Z61,Z61⟩,(R u71 Z1172 71),Z2217,(R u128 Z3306 128)⟩,⟨⟨Z451,Z4035,Z451,Z451⟩,(R (R Z1365 u28 28) u59 59),Z2430,Z3509⟩,⟨⟨Z704,Z4103,Z704,Z704⟩,Z1592,Z2758,Z3715⟩,⟨Z922,(R u101 Z1892 101),(R u121 Z2935 121),Z3897⟩⟩,⟨⟨⟨Z160,Z3983,Z160,Z160⟩,Z1200,Z2263,Z3331⟩,⟨⟨Z485,Z4052,Z485,Z485⟩,Z1429,Z2541,Z3569⟩,⟨⟨Z758,Z4124,Z758,Z758⟩,(R u37 (R u1 Z1672 1) 37),Z2790,Z3780⟩,⟨Z973,(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121),Z3914⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4001,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1232,Z2329,Z3390⟩,⟨⟨Z547,Z4068,Z547,Z547⟩,(R Z1473 u31 31),(R Z2615 u59 59),Z3617⟩,⟨⟨Z785,(R Z4145 u43 43),Z785,Z785⟩,Z1752,Z2811,Z3825⟩,⟨(R (R Z1022 u82 82) u116 116),Z2033,(R u121 Z3144 121),Z3932⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4018,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1309 u28 28) u30 30),Z2349,Z3441⟩,⟨⟨Z605,Z4086,Z605,Z605⟩,Z1538,Z2660,Z3663⟩,⟨⟨Z869,(R Z4162 u60 60),Z869,Z869⟩,(R Z1842 u44 44),Z2872,Z3873⟩,⟨(R Z1102 u30 30),(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1184,Z2221,(R u128 Z3311 128)⟩,⟨⟨Z455,Z4039,Z455,Z455⟩,Z1388,Z2439,Z3519⟩,⟨⟨(R u7 Z716 7),Z4108,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1604,Z2765,Z3753⟩,⟨Z935,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3901⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z1205,Z2269,Z3337⟩,⟨⟨Z494,Z4056,Z494,Z494⟩,Z1434,(R Z2563 u58 58),Z3575⟩,⟨⟨Z768,Z4133,Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),Z2794,Z3786⟩,⟨Z982,(R u101 (R u71 Z1988 71) 101),(R u57 Z3106 57),Z3920⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4005,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u57 Z1242 57),Z2335,Z3413⟩,⟨⟨(R Z568 u44 44),Z4072,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1497,(R (R Z2642 u113 113) u116 116),Z3632⟩,⟨⟨Z798,Z4149,Z798,Z798⟩,(R Z1763 u66 66),Z2821,Z3829⟩,⟨Z1028,Z2061,(R (R Z3179 u58 58) u64 64),Z3936⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4022,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1313 u30 30) u58 58),Z2362,Z3449⟩,⟨⟨Z628,Z4090,Z628,Z628⟩,Z1545,(R u37 Z2703 37),Z3670⟩,⟨⟨Z877,Z4167,Z877,Z877⟩,Z1848,(R Z2883 u64 64),Z3877⟩,⟨(R Z1124 u82 82),(R (R Z2143 u44 44) u58 58),(R u128 Z3245 128),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
