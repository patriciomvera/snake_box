import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449468971) (lf 68725987057693) (lf 3260715)) (node (lf 13825851536) (lf 12752191654) (lf 130857454854310) (lf 17046683655)) (node (lf 2214846491) (lf 581699) (lf 62129856929839) (lf 12482797626)) (node (lf 11745435815) (lf 15906480269) (lf 8389615725) (lf 17046683727))) (node (node (lf 11074117765) (lf 62125695688749) (lf 12913153249393756454942) (lf 3309887)) (node (lf 14027071633) (lf 4362559533) (lf 7584161833) (lf 1015832)) (node (lf 35736342700049) (lf 12027736546106338197510) (lf 140203773452463) (lf 13893107776)) (node (lf 468400752277356552) (lf 62128917192777) (lf 1153061708313116862) (lf 139653412798566))) (node (node (lf 92918464454789) (lf 91882494649641645491191824) (lf 141302345490593) (lf 3244369)) (node (lf 18143619751945) (lf 69823350956079) (lf 7315742763) (lf 10469998620)) (node (lf 2886000675) (lf 647245) (lf 141303419363505) (lf 15033983072)) (node (lf 102816082665643) (lf 51132995625029) (lf 3293443) (lf 102816082665643))) (node (node (lf 112710479093893) (lf 132504104607889) (lf 7315677253) (lf 3219847)) (node (lf 18143888236565) (lf 17114325167) (lf 7584194637) (lf 139649252048936)) (node (lf 11342749859) (lf 1053962173398220994) (lf 811091) (lf 131954818023496)) (node (lf 130304007577771) (lf 4501428942933745877018) (lf 3277083) (lf 130304007577771)))) (node (node (node (lf 1597603) (lf 4058562945784431853606) (lf 105180088500219139439820828) (lf 3211569)) (node (lf 5435957257) (lf 12953526441) (lf 1908841) (lf 12482723864)) (node (lf 6375858207) (lf 1630403) (lf 69826438324327) (lf 13893058618)) (node (lf 15503581351) (lf 647239) (lf 2089087) (lf 16107044948))) (node (node (lf 13221798021) (lf 35737416605737) (lf 17114587355) (lf 3227973)) (node (lf 3422724115) (lf 8389091357) (lf 66528037642313) (lf 102265050841116)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 9372022478413690945710) (lf 131954281152576)) (node (lf 8560118005452542083208) (lf 101553901283135817486237712) (lf 141304358772929) (lf 1015928))) (node (node (lf 92368641532036) (lf 106114751783081) (lf 141302345441441) (lf 3277149)) (node (lf 17593863929864) (lf 11732417495893935505438) (lf 4501501009324950700074) (lf 105564391079976)) (node (lf 11476967587) (lf 876623) (lf 9445818464107210014896) (lf 16107724912)) (node (lf 129205167038635) (lf 50583239802900) (lf 3211529) (lf 129205167038635))) (node (node (lf 253969) (lf 8855301943827363070096) (lf 59380608024644) (lf 11543085063)) (node (lf 88521223397517) (lf 4362592289) (lf 62129722466349) (lf 13087637548)) (node (lf 11342749829) (lf 7315529805) (lf 8523817079) (lf 688207)) (node (lf 97318390243469) (lf 122060556427418) (lf 3244321) (lf 97318390243469)))) (node (node (node (lf 4630585349) (lf 12819226795) (lf 123160135155916) (lf 3309875)) (node (lf 2951695242168969035784) (lf 4228341787) (lf 7047274537) (lf 13422362648)) (node (lf 53328528793629) (lf 5704818693) (lf 110620845065368920025317422) (lf 131953878499386)) (node (lf 22542605918217) (lf 1695943) (lf 572024230804963390) (lf 126458870415456))) (node (node (lf 581639) (lf 62126769446957) (lf 53332690051105) (lf 3162443)) (node (lf 46730922074131) (lf 8388976669) (lf 132506789404873) (lf 109961632350236)) (node (lf 123708011454621) (lf 468418346611163144) (lf 62129722499121) (lf 13422362691)) (node (lf 32438747504683) (lf 132505178579089) (lf 141304291655872) (lf 32438747504683))) (node (node (lf 1155085) (lf 97318390276241) (lf 9445746397716005126304) (lf 3178861)) (node (lf 50031738740763) (lf 106115691405487) (lf 130857723322538) (lf 11274936360)) (node (lf 24741763391523) (lf 1679555) (lf 9445818463007429755056) (lf 1597564)) (node (lf 1053937981860438178) (lf 1827033) (lf 3162383) (lf 1053937981860438178))) (node (node (lf 385031) (lf 12416491669) (lf 59380607778852) (lf 13422362631)) (node (lf 121506572230797) (lf 141300197744801) (lf 110016824881924623630434348) (lf 11543412780)) (node (lf 25841275035683) (lf 7315628109) (lf 8389615723) (lf 15435874383)) (node (lf 1062944631225090188) (lf 53332555816989) (lf 3227941) (lf 1062944631225090188)))) (node (node (node (lf 10000343173) (lf 8781505959783715651750) (lf 69825498701915) (lf 3277117)) (node (lf 10805715081) (lf 12752216234) (lf 66527500754985) (lf 15033171992)) (node (lf 18143888220177) (lf 109964384813188) (lf 132507192090799) (lf 12885450816)) (node (lf 468400752277372964) (lf 62127843418185) (lf 140203773386943) (lf 139653010145376))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 53332622934048) (lf 3293515)) (node (lf 46730922074117) (lf 1564735) (lf 131957033582792) (lf 123155772080156)) (node (lf 123158188531856) (lf 7969930299079227113608) (lf 508966138500743216) (lf 1695939)) (node (lf 10994520702001000833058) (lf 132506252353681) (lf 3195139) (lf 10994520702001000833058))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 876643) (lf 3309935)) (node (lf 120409073885339) (lf 140200686117039) (lf 62129722712109) (lf 126455112319016)) (node (lf 2751766533) (lf 1925327) (lf 974899) (lf 13893173320)) (node (lf 3288703013) (lf 15101272265) (lf 3293455) (lf 3288703013))) (node (node (lf 9961593105864873607174) (lf 12349374612) (lf 4353927054535982596134) (lf 15435874311)) (node (lf 990879889489084564) (lf 1153027620231053472) (lf 130307833036972) (lf 11543707692)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 8523833435) (lf 983119)) (node (lf 3288719399) (lf 68725987057749) (lf 3309863) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 68725718556749) (lf 3309867)) (node (lf 1187857) (lf 1581241) (lf 127558852591782) (lf 10469212184)) (node (lf 4228128799) (lf 680003) (lf 69826572574823) (lf 13087752250)) (node (lf 15503532199) (lf 8707854109071898083468) (lf 8389615709) (lf 17047347326))) (node (node (lf 13221601413) (lf 35737416622121) (lf 12913288357382577569822) (lf 3350935)) (node (lf 14027202705) (lf 4362559517) (lf 8121032777) (lf 17046683672)) (node (lf 53328528744465) (lf 15503794375) (lf 8855513644349823500462) (lf 12885590080)) (node (lf 101716168335497) (lf 53331750363153) (lf 140203706269886) (lf 16107110512))) (node (node (lf 110510650499205) (lf 97318524526761) (lf 141302345474265) (lf 3260753)) (node (lf 2147688468) (lf 69823350956063) (lf 7449960547) (lf 139648446742556)) (node (lf 3422871587) (lf 745549) (lf 141303419347177) (lf 15435874371)) (node (lf 129204361732267) (lf 46734814781461) (lf 3326211) (lf 129204361732267))) (node (node (lf 112711552966797) (lf 8855301943827497320616) (lf 7315677221) (lf 196615)) (node (lf 2214830101) (lf 1144019871287689390) (lf 7584194605) (lf 102266124582956)) (node (lf 11611185315) (lf 1679437) (lf 811059) (lf 13422755912)) (node (lf 95119232770189) (lf 14967087323) (lf 3326235) (lf 95119232770189)))) (node (node (node (lf 13020446852) (lf 11879702695) (lf 105181121531399715726917660) (lf 3309873)) (node (lf 3288604689) (lf 1531963) (lf 7584161895) (lf 12885426200)) (node (lf 423372451981025306) (lf 1613893) (lf 61030076833839) (lf 12482936890)) (node (lf 1035923583082487970) (lf 778319) (lf 69827243663455) (lf 983124))) (node (node (lf 7231862348606289805445) (lf 26941055115281) (lf 1144037465621479630) (lf 3211591)) (node (lf 369322658980069395) (lf 4362444829) (lf 66528037642281) (lf 105563585773596)) (node (lf 87046201075363972919820304) (lf 44535120437257) (lf 1974385) (lf 12885884992)) (node (lf 8560118009301034123400) (lf 101553901350691461298487312) (lf 141303419248833) (lf 17046683768))) (node (node (lf 109960827576452) (lf 132503030849705) (lf 9445746397716005191888) (lf 3211615)) (node (lf 1269787) (lf 11732696719620923834398) (lf 16040960235) (lf 11274838056)) (node (lf 11476983971) (lf 876635) (lf 8892402629997261095088) (lf 983107)) (node (lf 102816082649251) (lf 46734747664404) (lf 3227913) (lf 102816082649251))) (node (node (lf 385041) (lf 3959840803) (lf 59380608024612) (lf 12482723847)) (node (lf 121506840682651) (lf 4362477601) (lf 8389501005) (lf 109962706092076)) (node (lf 11611185285) (lf 5436448781) (lf 8121147495) (lf 1695828)) (node (lf 792728653582860428) (lf 1810525) (lf 3293473) (lf 792728653582860428)))) (node (node (node (lf 2483200005) (lf 16040452267) (lf 123160135155868) (lf 3178813)) (node (lf 9731940489) (lf 3959840811) (lf 66528037642343) (lf 647192)) (node (lf 35736342749209) (lf 97926090784102505085681668) (lf 110621361574202983892762670) (lf 12483231802)) (node (lf 26940786663433) (lf 1827023) (lf 572024230268092478) (lf 131956428636256))) (node (node (lf 1122313) (lf 62125695672337) (lf 53332689952801) (lf 3195211)) (node (lf 46731190509587) (lf 1423172670513840156) (lf 132506789404841) (lf 10469629980)) (node (lf 123708011454609) (lf 468418346611146760) (lf 508967238281003088) (lf 13423370312)) (node (lf 32438613270563) (lf 132506252353737) (lf 141303352131776) (lf 32438613270563))) (node (node (lf 9887797112474236461060) (lf 132503030833321) (lf 9445746397715736690848) (lf 3309933)) (node (lf 50031738707987) (lf 140200686117051) (lf 1941613) (lf 13892911144)) (node (lf 2751766563) (lf 1794253) (lf 1007735) (lf 17046683715)) (node (lf 1053944579064430763) (lf 1777863) (lf 3211535) (lf 1053944579064430763))) (node (node (lf 385055) (lf 1515685) (lf 1892455) (lf 1695751)) (node (lf 88521223348365) (lf 869299194036617376) (lf 132507057873069) (lf 123156845821996)) (node (lf 56627600613411) (lf 14832771277) (lf 8389615707) (lf 15436734566)) (node (lf 1062946280693858444) (lf 68725718605909) (lf 3309861) (lf 1062946280693858444)))) (node (node (node (lf 11074084997) (lf 1450033) (lf 53332690034719) (lf 3309885)) (node (lf 11879456905) (lf 12752216218) (lf 57731273269289) (lf 15435874328)) (node (lf 35736342732825) (lf 112163408068740) (lf 140203907735783) (lf 13087801408)) (node (lf 3837138962656239321096) (lf 62128917192781) (lf 140754603065566) (lf 131956831289446))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 53332622835744) (lf 3342667)) (node (lf 10182728842672787832836) (lf 35738356244527) (lf 128108541313192) (lf 126454307012636)) (node (lf 1335331) (lf 8560226109437932765320) (lf 141303419363565) (lf 688195)) (node (lf 10994736874783114616866) (lf 8855378520966094717072) (lf 3227907) (lf 10994736874783114616866))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 811043) (lf 3342703)) (node (lf 14631010459) (lf 12819325103) (lf 8389501035) (lf 131952670539816)) (node (lf 3020201989) (lf 1794243) (lf 1007715) (lf 13422461000)) (node (lf 7315267629) (lf 15034163400) (lf 3326223) (lf 7315267629))) (node (node (lf 1433745) (lf 12819308711) (lf 4353900032388126785574) (lf 16107044871)) (node (lf 990879889489084556) (lf 1153027619828400288) (lf 1957999) (lf 11543740460)) (node (lf 96218610196643) (lf 13758931085) (lf 8523833403) (lf 1695864)) (node (lf 4228259887) (lf 53332555767837) (lf 3326247) (lf 4228259887))))) (node (node (node (node (lf 1335429) (lf 7449468967) (lf 51132995575837) (lf 3326251)) (node (lf 2214731785) (lf 1515689) (lf 1071984270166769830) (lf 11274616856)) (node (lf 6375612447) (lf 811075) (lf 62129856897071) (lf 109963645616186)) (node (lf 11745419427) (lf 1695823) (lf 8389501021) (lf 15033172052))) (node (node (lf 11074183301) (lf 62125695688745) (lf 140202833862875) (lf 3178821)) (node (lf 7674638256168252833928) (lf 8389140539) (lf 8121032745) (lf 92369446043676)) (node (lf 53330676293657) (lf 1035941177416278210) (lf 9372026984762365821102) (lf 123158187999296)) (node (lf 6789194545579406164104) (lf 62128917192721) (lf 141304358904033) (lf 16107143280))) (node (node (lf 110512261111941) (lf 106114751783085) (lf 123709890896033) (lf 3293521)) (node (lf 1677885448) (lf 69823216705583) (lf 7449960491) (lf 94569274638376)) (node (lf 3615787041520735256611) (lf 876621) (lf 141303419314353) (lf 15436636262)) (node (lf 102815948431523) (lf 51132995510293) (lf 3350935) (lf 102815948431523))) (node (node (lf 918828891648401540) (lf 8855234388183685070992) (lf 6644342821) (lf 10469212167)) (node (lf 6241361941) (lf 1581121) (lf 68727060930637) (lf 105564659515436)) (node (lf 11611218085) (lf 5436448837) (lf 679987) (lf 13422788680)) (node (lf 130303739125925) (lf 14832853147) (lf 3178785) (lf 130303739125925)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 123709890977949) (lf 3326257)) (node (lf 5436088337) (lf 4228341811) (lf 8121032807) (lf 548888)) (node (lf 1318945) (lf 5704851525) (lf 69826438324271) (lf 123157785346106)) (node (lf 1384489) (lf 909391) (lf 572024230805094494) (lf 1015892))) (node (node (lf 73735) (lf 62125695672361) (lf 1843297) (lf 3227975)) (node (lf 1220629) (lf 8389140525) (lf 62129453998121) (lf 10469531676)) (node (lf 106113677893777) (lf 468418346611163204) (lf 62129856946225) (lf 12885917760)) (node (lf 8560118009301034107016) (lf 132506252353741) (lf 141304291786976) (lf 17046683772))) (node (node (lf 109962438189188) (lf 132504104607919) (lf 8302034753247350751392) (lf 3277151)) (node (lf 50031738724379) (lf 11732696719070832476190) (lf 15906726059) (lf 13087604776)) (node (lf 93469629776035) (lf 12175328519692063703106) (lf 9445818464107209818288) (lf 1597560)) (node (lf 129205167055019) (lf 414377900465750036) (lf 3326217) (lf 129205167055019))) (node (node (lf 647185) (lf 3959840787) (lf 57181181870116) (lf 12885426183)) (node (lf 86322065875085) (lf 35738289045536) (lf 8389500973) (lf 11543371820)) (node (lf 774711505958748292) (lf 6241755205) (lf 8523800679) (lf 15033172047)) (node (lf 1062946280693907620) (lf 53332555817045) (lf 3326241) (lf 1062946280693907620)))) (node (node (node (lf 4630683653) (lf 12819226791) (lf 123160135041180) (lf 3195197)) (node (lf 10805715085) (lf 4501284809600976371738) (lf 62129454243881) (lf 1695768)) (node (lf 53328528793625) (lf 112713432342661) (lf 132507192090855) (lf 12483264570)) (node (lf 26940786647049) (lf 1958095) (lf 572022031244836926) (lf 15033368672))) (node (node (lf 22541666164741) (lf 35737416572945) (lf 53332555735073) (lf 3244363)) (node (lf 15944596496389) (lf 1423205655862673436) (lf 128108608430249) (lf 13892812828)) (node (lf 123156108116112) (lf 128107668906121) (lf 508967238281003056) (lf 1695811)) (node (lf 32438747488291) (lf 123709085524113) (lf 3162371) (lf 32438747488291))) (node (node (lf 86321394720901) (lf 106114751766673) (lf 9445746396616225063072) (lf 3211631)) (node (lf 10404224882845128286226) (lf 12953575599) (lf 7584194667) (lf 11274977320)) (node (lf 3020202019) (lf 1925325) (lf 974947) (lf 17047249022)) (node (lf 1053944579064422562) (lf 1827015) (lf 3244303) (lf 1053944579064422562))) (node (node (lf 647199) (lf 1515669) (lf 61029808365607) (lf 688135)) (node (lf 121506572181645) (lf 1153027620231119024) (lf 132507057627309) (lf 126455380754476)) (node (lf 56628003282983) (lf 15906513101) (lf 8389615675) (lf 16107044943)) (node (lf 1433647) (lf 51133398294557) (lf 3211559) (lf 1433647)))) (node (node (node (lf 13221568645) (lf 26941189365801) (lf 69825498701855) (lf 3326269)) (node (lf 14026940553) (lf 104466155389082) (lf 8121098345) (lf 16107044888)) (node (lf 53328528777241) (lf 1630279) (lf 132507192058031) (lf 109964048269376)) (node (lf 468396903785332744) (lf 53331750395921) (lf 140754603065534) (lf 15436021862))) (node (node (lf 79791760533807327459983364) (lf 91880723694654925561987088) (lf 53332488618016) (lf 3178833)) (node (lf 10537312389) (lf 35738356244511) (lf 1925227) (lf 131951865233436)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 132507192107217) (lf 1597524)) (node (lf 10994736881380318601250) (lf 6107603027) (lf 3252619) (lf 10994736881380318601250))) (node (node (lf 112711552868493) (lf 132504104607913) (lf 7181492323) (lf 3252619)) (node (lf 14631256219) (lf 17114325179) (lf 7315742765) (lf 11275272232)) (node (lf 10773096719422698307588) (lf 1925315) (lf 1007699) (lf 123158724870216)) (node (lf 3984712917445207425036) (lf 1794139) (lf 3227925) (lf 3984712917445207425036))) (node (node (lf 1695889) (lf 1515687) (lf 4353927054535982366758) (lf 983047)) (node (lf 990878240020267148) (lf 1597507) (lf 62129856929895) (lf 139649520484396)) (node (lf 11342766243) (lf 15906611405) (lf 8255266875) (lf 1015887)) (node (lf 7449485359) (lf 68725987057741) (lf 3195179) (lf 7449485359))))) (node (node (node (node (lf 1597573) (lf 7449600047) (lf 68725718556701) (lf 3178801)) (node (lf 3288473609) (lf 12953526441) (lf 130857387475110) (lf 11543085080)) (node (lf 6375596059) (lf 1614019) (lf 69826572574767) (lf 12482895930)) (node (lf 15503515811) (lf 663631) (lf 68727664902236) (lf 15435874388))) (node (node (lf 13221666949) (lf 62126769446959) (lf 17114603743) (lf 3195205)) (node (lf 1812111379) (lf 8389091373) (lf 7047028777) (lf 94568469331996)) (node (lf 53330676293649) (lf 1646665) (lf 9372026984762097385646) (lf 126456722931776)) (node (lf 8560118009301034123428) (lf 101553310987325458780586000) (lf 141304358904001) (lf 139654083887216))) (node (node (lf 110512261177481) (lf 132503030849709) (lf 141302345474209) (lf 3342673)) (node (lf 2147688456) (lf 69823216705567) (lf 7181459499) (lf 102265856147496)) (node (lf 11208532131) (lf 745551) (lf 9445818464107210014928) (lf 16107044931)) (node (lf 129204227498147) (lf 50583239802948) (lf 3178761) (lf 129204227498147))) (node (node (lf 139271) (lf 8855301943827497287824) (lf 7315431461) (lf 11274616839)) (node (lf 88521223397525) (lf 4362592305) (lf 68727060930605) (lf 11543273516)) (node (lf 95119098552453) (lf 6241787981) (lf 549504032302579762) (lf 139651399532616)) (node (lf 130303739125901) (lf 14967070875) (lf 3211553) (lf 130303739125901)))) (node (node (node (lf 2483101701) (lf 11745452199) (lf 123709890863261) (lf 3227955)) (node (lf 5436219409) (lf 4228341803) (lf 7047274569) (lf 1597464)) (node (lf 18144022470681) (lf 5704884293) (lf 69826438291503) (lf 126456320278586)) (node (lf 26940786663461) (lf 1712335) (lf 572024230805094462) (lf 17046683732))) (node (node (lf 319495) (lf 35737416605713) (lf 53332690051153) (lf 3342663)) (node (lf 15944596496403) (lf 8389140509) (lf 66527500509225) (lf 13087506460)) (node (lf 123705863938193) (lf 468414498119122952) (lf 62129856716849) (lf 139650862661696)) (node (lf 1400875) (lf 123709085556881) (lf 141304291786944) (lf 1400875))) (node (node (lf 109962438246537) (lf 106114751766697) (lf 9445746397716005191840) (lf 3318163)) (node (lf 32437673615379) (lf 12953575611) (lf 16040943787) (lf 109962437656616)) (node (lf 1351717) (lf 1695949) (lf 9445818464106941382832) (lf 1015875)) (node (lf 129205167022243) (lf 50583239688212) (lf 3178765) (lf 129205167022243))) (node (node (lf 253959) (lf 1378133375235407890) (lf 59380205125668) (lf 1597447)) (node (lf 121506572230805) (lf 141300197744817) (lf 7315497005) (lf 13892943916)) (node (lf 1368103) (lf 7315497029) (lf 8523849851) (lf 15034081376)) (node (lf 1062946280693907596) (lf 68725987057755) (lf 3178789) (lf 1062946280693907596)))) (node (node (node (lf 4630814725) (lf 16040583343) (lf 1826911) (lf 3244349)) (node (lf 11879456909) (lf 105015911211163) (lf 66527500755017) (lf 688152)) (node (lf 53330676293663) (lf 112163609419970) (lf 140203907735787) (lf 139650460008506)) (node (lf 216195324652584968) (lf 1712209) (lf 141304358887615) (lf 15033401440))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 53332622934096) (lf 3260747)) (node (lf 46731190542357) (lf 1423205656265326620) (lf 132506789159081) (lf 10469670940)) (node (lf 123158188531868) (lf 8560262142083443769540) (lf 508967238012370992) (lf 1597519)) (node (lf 58827831861283) (lf 132505178546321) (lf 3187075) (lf 58827831861283))) (node (node (lf 95117487743109) (lf 132504104607917) (lf 843875) (lf 3285391)) (node (lf 10404368998033204142098) (lf 17114341567) (lf 68727060930667) (lf 123156577386536)) (node (lf 3020234789) (lf 1794255) (lf 974931) (lf 13422420040)) (node (lf 1417261) (lf 14899937478) (lf 3260687) (lf 1417261))) (node (node (lf 647215) (lf 1351829) (lf 4353927054535982596166) (lf 15033171975)) (node (lf 720662262378037388) (lf 1153027620231119008) (lf 131957302051020) (lf 131952938975276)) (node (lf 10846892702916925472774) (lf 14832738501) (lf 8523833451) (lf 16107823216)) (node (lf 3288719403) (lf 53332555767885) (lf 3227943) (lf 3288719403)))) (node (node (node (lf 10000375941) (lf 35737416622125) (lf 69825364451359) (lf 3277119)) (node (lf 11879587985) (lf 12550750362) (lf 7584161865) (lf 983064)) (node (lf 53328528777233) (lf 12027628456416746422278) (lf 140203907735727) (lf 12885549120)) (node (lf 468400752277372936) (lf 62127843418129) (lf 140754602934462) (lf 15436054630))) (node (node (lf 79791760605864921497911300) (lf 91882494582086001678942224) (lf 141302345490641) (lf 3211601)) (node (lf 10470203524) (lf 69823350956091) (lf 7449976939) (lf 10469965852)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 141303419363561) (lf 15033172035)) (node (lf 96218878664867) (lf 5704933395) (lf 3285391) (lf 96218878664867))) (node (node (lf 95118293049477) (lf 132503030800529) (lf 6913024035) (lf 3187075)) (node (lf 1286173) (lf 140200551866543) (lf 8389533805) (lf 11275305000)) (node (lf 95119098552483) (lf 1925339) (lf 1007667) (lf 126457259802696)) (node (lf 97318390292645) (lf 6376104027) (lf 3195163) (lf 97318390292645))) (node (node (lf 1695919) (lf 1564839) (lf 130857454854342) (lf 1015815)) (node (lf 990879889489035404) (lf 565315) (lf 69826572574827) (lf 105565599039546)) (node (lf 127004935774371) (lf 14832738445) (lf 8255135803) (lf 1695868)) (node (lf 4228243499) (lf 53332555702301) (lf 3244331) (lf 4228243499))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe24190431f87120c7a190c30106410c7e180831e801300241b04007800e0d82005c74900151ba63a0800a8d9b1d44005468f8d1e002a357c74d001519be38d800a8cc31d14005465f8d5e002a32ec7550015195e366800a8c9f1ba400546458e66002a321c739001518e639b800a8c4719bc005435b86b6002a184c30900150bf617e800a86a30d440054307860e002a2e1c6230b851876311861c8c1b188c30646058c4618122fdc6230bf517b631185ec8bc7188c2f145cd8c4617321a6c64f069901e632780788007193c00145eb8c9e17aa316c64f0c89189e32b86428bab19742ea45f78cba17da2f8c65d0be1177632e85dc8c2b197431646118cc2200a2dcc6610b71183e33086268bb3198430a45d18cbe17421a6c639069909be308826e8bab183c13740798bb201e22e8c5d100f117062ea80788007170400145c38b86000a029c38700a518ce1c6863290d70c1443545c7805a171a43bc4b710ed1d7e369875e8e071c243814813891a204a0bcc02f02f105de017817687530e1c1d44511871a1442289c38d0a25108e1c5842288430e2c210431385fe0c4a01fc02d007d00f6016803c864300c4190431f80620c7a1d3c387074d0eae1c383aa91cf0b742d1487b872620721ddc38f0775148e1ca852288570e4c2154317860e0c5a18cc307063114961ca85248a4f0e542934529872a14a2192c3090649207e109887a81df03bc40f48d587260e3c46a48e58a06238e22b847891c312fc2c645d78bae01e246fc2d70b45187e2c78535044a163429a810904720b2630f82c891bb0f9c06e47d388420d343e9864a8b7316e400148db8082069246cc56f1191235e05680f891ab11343b748d3861a0cba468c0890341233e299853909fe08e43ea48cd838e07b2465c4fb08f123261fc85868fcf027c3f348c7884e1142462c4170b21230e1ec844a91830dd405248bf838a0a6245ec1c7029918ce1a685110c66198432a48bb882e0f5a45cc10d018522de1be837f03dd22d6179844705e922ce2d287fa91631c2404048af83920a62456c56f0b0d090e1218251010122ae2b788a989be161a453c09b0055229612c82470101228e06d829a914322541e345e580f2174432f85e48c3f187c03c45d78cae175a44fc4d30b0d1f2612b812d0f9122761be84108f930edc3e4489b89ea153218dc30706351f3e16982f88e071c0c3e786a8913312c428d854e912f145c279854c912b15841e1846c91270e541c8848491230604140488f857213ec2c7488d87c60f5a419c56910651f4625a87d091170ddc1b9833691130b54040475f8d9a1f3c35244978ebe12bc24b86d88ebf1b3c24c875e910f096c124488585c20202441c395071e153a440c55d078d21fe12d8080882b0d7c2084413882a0d4c209487d85ba167a43dc4cf03a121e60af81c503d521de12f81ab808e06aa43ac4b1090121ce2b785908b6b197c2da80028c53197431445cb8cba172a438c019009521be14482788c7718ec1a6485b89a613b442d486d859e0a02435c45d08be1ee2434c3f90791219e2ae83c890970c34425486587420cca431c17308f52186179885f84aa0914040423d847a1ede3db807890bb047421e485b83e61bf22e9c5d300f1216622b847690af037407d48558752214e03c863d0cbe1742428c285109f060c1404837816e20da426c3a1087918d631a834c8f631d543d8484b88ae11a2424c30d093e11c2423c16f0331211601981a090870494061483982de20e2420c3fb107520fe2368561079520f608e80c290770c341e7483985720a0241bc11d106b00ec06448338ad61e82418c06301fd20be06e80f8905b016c07d482b82fa0a0231bc6490b7f0d342df86369053018c0f94827841e052c0ea482580760312411c20d01360202318c55b08d5173e0e481f080a70e6c1d2834d00a618c432f85ce90430b3c14d481f87ca036a166c079059a187e2eb86570c3d207604f80808497092c04047d186461f4240dc51b10330c8c23f47e98a361fa240bc261049a020240ac3b7010116de2db86310699204e22b846a90230e9429c480f85360f9c2d1480d810e02141764595897e130c23445938b2a154c2c9455f8ab2157c2c8480b80b220260408807838220023f6c2890fd920162818532900718cc1a6480185b60a623ffc2a10e291ff63cb82ad0de5131e26382948ff7109c2cf47f982be06923fbc1c5053d1fd616880808fdf0a6c3f7829e8fe70b6404047f1838a07b23f7c21101011fb6127816503591fae22b848d08d91fa616b859c8fcf083404047e5871e0e4419e4249849202023f1c2d305351f8619184828fbf0fec1e745df8cc2177a3eec24f02ca0a240d247db8fb6093c12987288fb71b9412e86f68bfb19842fe473d8e7a002a3ecc7030015180632b86008faf09742a747d580f20d342e987d38cc218ca3e8c18309051f3e207840d06c11f3601980c68b8f01e401f85d10cbe171a3e5c05903e5176e31785c580f217142ed47c980b202923e3c12d01011f1609980808f87032401980a48f8307cc0f7814903a91efe1dc84508f7b0a2417a45bd800601e42dc86610ba516ee00185bd0b751eee18787b980060d342dd865d0c691ede2e8865f0c0d1ed614b81ee8f6704bc04047b182c205a400547af861a0f1a1aec35d00150ffe1cd83ff0879) (q (ReplayFast.packedGroup 6 0x25ac502c0b1017225c42dd49ef929e25b42708610873f252c4f7894b0ad225bc0ac815313f614e41cf80cd016e28121cfc975073e281e05887b8940b170420580b10b75280e05880c2940301643f989d6938f271c0cc816f13f30a0c16b8280938f1df43a7867f02b2054c4fd8539074a1df43a7867f0a6a14e41cd89c7077e02c41e48435018527c63d486a10e2a1e3415186c10a560b942d985af135a1df43a7867f13e227e425e894313d927e629582e50b5e16242d9842d0e2a1a844d682370efa1d3c33f89f9095a06640d08037133326644ffc3bd069527e633f874f0efa1a8438a89ad0a560b942d985af054627c43608589085a05640a989f9077a27fc23383cb015a20ba4ffc57f135a08dc3be874f0cfe14d429c80d3033e11d44fec121018d034e2bf8343007600dc1d386410c7a16ec2e8826d01a60aec100829493f314ac17285b3085a16bc3be874f0cfe109c4fc49f1885a08dc1ee842513e227e60ac815313f227ee27084d508ce18ec2e183bf01620f2a4fcc2370a6a13ec2d182b9130e0bb420580b1018216ec0cf82050b810d2e2bf834b068608dc2568199034200d401b84750a6e0e9c320863d0ba20aec0b889c10b7609b406980aa88eb081403c85c10cb2144c2b5847502e6159c4fbc26d0b7527d629a8539040a214e42983a693e713ec26849f1929e27be2568199034200dc4ccc9ef09c2184431f85d3074e26624f7c53512da08142e9440b8a6a14e4324840b121a271a4f6c77f0012001c36649eb80b21fca4f4c2b913ad23de3b588f693cf08ac0d04119806e046406449e5876611424f1c037034127864c78590819b24fc2e286470ba623842bd85390a6a19241d384ff106a184406685e493bf0b5c17c49dd857216724edc22d046e1b924ecc15308d5275e14182f293ab02f43ec49d3806e048406449d181be02fa08fc11f0879273e0a78198923b14e448e83a50ba527360a382809397260c1e4899193262642007c199001e067a4e4c0bd0d1d271e2dc85bb0ba6140431a49c582d6002a4e1c16b0dd127060d080c105d926fe09d866e937b07f42c749bb807606724dcc3ed087126de01680c6936b017c32e49b3883610e24d8c3a9087926be1c3838d0a6d26b615e8113135519261b38365079d102e20586490bae14042df49ab846e0bb24cfc125106a267c2e885d70c7a19341d48423087526a649f85d10c26253c0ab82b6934f065406249a5844a080c103819908ce14d24d1c2250a6e14e410284670331131e2638566934318ec2e1873784d61cda4cfc223133b0aec176499b870e0e2c21d4999840a14da4cbc035002e06824bdc93f129a23842e9897b0aba15f44c9861092f724fc2e984ab11c225ea4cac39b07ee10da4c9c3c906da0f2a4c8c5bf0c92102a47ac98311e906ce2fa8178828306cc0a08241033103361de80cd07ea260c1f0498f93061082470c30305fe0f2a274c11d0ad224fc4c5857b12e625bc2e88613129a12ac2e988e1060613a415b48e1929a25cc1e483cb07ee10d421882ff119e2384308498d8c9610824c5c57b131304140614987846a048417649858226030a47ac5d711e9260e1de83df079126062e9897f806e048c063497d92f602c405c89710b7125ee4a6896a8123048c0484979877a0fb420c83e092ef068411682b692eb00dc0624105820604142c845e58bca04aa4b9c38d07161632048c03704720e94048497184d625c24a4c57b083a25224b8c15308b622542b344e9845a247426c84e90c21247629c8535073624724b7c57b058a141c2c7496b92d61594135826d07960c442dc496b88ca253c4b5883e88cb054c0ac85b9077e159c23283ca92db253c238896b861e18424b4c8250e39259e185802a92c71b4c4b1496589c218d24b1c0070012195a4b0c21b05f5257e37d895d82d6058c366495b8bee05e24acc81705f1255e281856d0b1925561d3862d0bf1254e191848692a310ec2978592929f135422c846a929b0ef41f683c8929713fc26a853492930b1c2c8482d81ba20b24a3c3d907ad251602c80489287018c42b48f7800e23da4a0c85f05f5242e390890a91f3001c47c493f805a031249ec2c10586170249dc3a9127316dc31e43ab8756170c323493782ae11aa49ac0ad018924ce265852292630c34199492f824a046c35c492d846e24ae09282ec925302dc1fd83c8924f15ec48d4925861a11b2491c3ed07ee18ea490c4fb0a69247e1cb8450923b13fc308491b8ada140c2c74919894e0c3441f48fb800e23ea479c00711e5245e03c85d70c0617840dd80d70529245620c841d0fa9244e01b8123019112b601d84ad034124460d9845f0289243e01a819c91fb001c47e490d877e0f22485c009000e19ba484c0bd0d5d235e06588d6920f138c42449058af6163c14a8201098a240e03c86590a21240605e80fe91ff0e6c3ea48fd8012193a47dc0090fb123e6004865e91ef002439e48f58c9a1082479c0090d5d23c6116853891df0e242ed832091db129436b48eb80b207aa2dec73f0eda19dc2de48e985fa18e42de480389ee07ca3aac44f089a0ecc2d7475183ce0794015474d81b220823a4c5691066061c32e474585ba0a623a0c04101491ce622c85668e6f116c2b3473389be1b6a38dc76b038a0724003873c86c307040e2864301010c961c883248643) (ReplayFast.packedGroup 6 0x2582048c2d700d30a0c17b40518f521a843c680cd0e2a1dfc0288091015a02dc36080d300e601a415e8113056e0a8410d86fb01f203fc06580590102271c1dd87ad0af625242c88797082e254a1ddc6fb016e1b0405680ff00c603e4065821b0a5611d43cb83bb08a2225c21289ec88eb02e4058877d0e9e19fc260855b0aba15f42bf85ff0b76054c236830f1272131a069c6a1017202c43be874f0cfe034c3d685690af60afc2c88417139e1a84176812512a61e5a069c6a1017202c43be874f0cfe034c4e786a1126211d43cb495387761142498c6a1017202c43be874f0cfe04944ce89a9118f00dc06340d38d4202e4058852b0efe1df43a7867f0aaa15ac3cf851b01a61e5c09288c7046a088c2e885c10c7a16ec0a984c708d9231e4ee82ec81231a844c28090905f0c7c23d40918f521e3406680510d421c543be867f012220bc2bd82bf0b22163c20b88c7044608144ce819f0f2e00ec22883b30ec9231e2bd82bf0b22274c42188f4905f1ea43c686a1019a014442187970f5a11d646383bb872e0ecc3b2839f807624c21a5c4250102016442b40918efe15a42b587ad0f3e146c0488835024a1e5c069c4270f7e22142d040918f5a146c4bb40518d421c543d282a30d8226b43be874f0cfe034c05680b1017203fc1cf80510df6016435080b901621dfc3be874f0cfe02040fa89a9006e27f2028c5690f5a01443d282a30d8226b43be874f0cfe0e7c37d806300b2017c0488797084e114422783d90775024611b89ad0efa1d3c33f8091133a25ec2e040d38d421c543d289ad0efa19fc4e980d30ad215ec4b782bf1086254a069c6a10e2a1e943be874f0cfe11d442182370696034c205c035068705640d040d3904a274c11b82a3135a034c4a789990331034e11b815308160d0c1de83cb1346119c29a89f501a6067a205c9fb08150d2e42189d3135a17144cb896b105e0ef40ac834a932f15742be857f132618ea417c9d3135a174c2e0884312d620bc4ff44758f5a274c11b89ad0efa1d3c33f85530aae0f2c4cb88430f2e109c228844f072e0f6429b85390eca12fc01d8475033d03363d484a50199184e08e822b816e030a09ec1a1027a067a066c7a90f1a1c5406687a50456184c39685ab0b4e1e5c3d685691291184e350822b0c2602b405b86c101f2032c07f806900e61e943bf82e5057a044c15b82a104361bec02c805f0102271c4fb87ad0b6215ec2c880c7082e00ec3b2875587b21d524fbc0cb017202c43d2877d0e9e19fc2d28797098215742be857f12f617fe3208635098e0fdc1e344c1817202c43a7867f12e216ec2ff86410982158c263846d13e3065406344c7861e0c341e289b089830a540dd84c108b2131c1e18468938f1dfc2ac85530ad215ac14a87ad0f3e06bc442851f03120862309c7a508ca1eb42d285a70f2e210c39644658ad2262a15bc2bd02260bb2115c6a108ca184c05680b7016202e436080ff0d82086c3d2877d0e9e19fc4e389cf0e5a169c3d6857b13d225c42c785bb03fa185c2e0822b056d273e11a82231351271e3d2877d0e9e19fc2b487ad0b4e1cb4114823504461bec2e0805f12f725ec2dd499f88da06dc18784f08c271e94309877d0cfe1e5c2d585a50e5a1eb44e982230ad215ec15f895391ea1642309c21b0f4a2534489861310861cb42d387ad0af6254c4f489bc88cb1e94350877d0e9e19fc23280b10172267c3cb85ab0b4a1cb43d685690af60afc4c382ed0b1e26a40608205033d267e05686a1016e1b0407f80b90162267c4bf80b9016202b43be874f0cfe26a44ce872d0b4e1eb42bd82c50b1e0a0c10289cf04f12676092899c935317142e085bb08b6054c4b8846d0afa15fc187863a933f1df43a7867f0ad215ac3d685a70e5a049417682a105761bec02f897b0b7616e42e085f5006e25f60bc819e92f704ec36644658f4a1df43a7867f12f61e5c2d585a50e5a1eb415189d30ad215ec15f85910b1e260c47a82050a1a06644e584210aca1194325497b8f4a2534489861310861cb42d387ad0af6254c162858f09f6143c102879f033e00ec4bbc765096220624a9c57b0efa1d3c33f85c50b82174c4a98159105d254e2bd877d0e9e20fc187863b08b211ac26e84bf0df6163c12b89e8905f054c4fb84648c2725343d2877d0cfe155c2b489930f5a267c2d3872c8bf3018c1c140cd8f521a8406686fb045a138c0ab8535095a066440984fb0eca05bc4a9879e8a63140429a439f845a138c0ab8535095a06640d0846b08e2081401b85550ab60c3c2e9897d13e903363d486a10f1a1c543a7867f03ae27c439680cd073e1eb42b4857b0bf2262a1cfc77f10be16a43cb8115018602b405b86c1140203fa066c72d03ae14ac38a877d0e9e19fc29887ad0b5a15a42bd896f085a033410d823913d225ac2e08591140a260a066c5690af61df43a7867f073e03342fcc0b7016202e44b885bb0c2e0ada298c72d0e2a1df43a7867f0b1216a43cb882f044a08e42e885d70b82174c309864d0bf202dc05880b90b76116c0a989ef08d60fb42988977018210f22fcc94d12f617e42ab8929135120be2d48797138e0f741de894d125202b441786c0932b017c36645f98c22108c4ca40cd877a15a44b7857b12ea23d406683cb00f2163423384610bf2140c0cc856704d605e24b5c5c10ba6))) (q (ReplayFast.packedGroup 6 0xf142e185950c75033e11b85350a72274c41283a7018618fc32381130c2214042e2406b81a601ac34b80cf0c6d06ee26082f2820f0c440ac883e819f1a542ba80cf0d3a16ac2d386990d460fe42b48587054e0aa414886870d06136c3aa86870d2a1a4c331868d079e0f241b783bf0c760c442e1813b13921882067c4df0f920aa434182a70d0e15d434a858707f21a642d486a3139e1d54349868d0aea26642c383f30c7618142b4896f037617ec3088663019e170c08386930cc61a3446785d3011e02241a1410792de0b1c2c88927020e05e414a85650796005c008819c819f15d44cc858707e618ec302856912de06ec308864b0bf60fe406788cf0ba6108404780890b1a13a40cf49cf82762724498c0ff00be1a3a067c26d058e033c14a47c98aea135c2c383f90d3216a43518569139d18de152868a8ab3070c268406b81a624c40358789028216ac2d387850f1e15a42ac87890ed615d415382a90de21adc12b863713d216443e4875512251f263c486f104ae12fc35b84d30ed21cec33a87c909d624523e4c76b040a07f40cc814f03e60a0c02c89f68c6f18dc2c745598ad21e243b4876b0e7615d42c382a705520ff41f786f10d6e156431d875504ae25243b4876b0cea244c2e282c50b2210c4064803300761d6c3e4828313ef222417945598d6e1bc43b585590eab02b431045598ad227dc4a482e50ed219d448980790ba2182c312824108b211a4205882506250506152872280d705042ac8575054e0aa42c28a0b00d61d542ba855905521614505806b017202c44bb8a049427182c1204a11869a194a502c0ad0b0a25ac15482a705ca15d427585e30b4e28344b88a050522283e31d860d0b8600b4017806700e209040cf42918aea10644bc829110e528362b48a058f061b0c31086fc8bc702b4502406b92d624fc1e483cf0aca155c1de83bf06de01ac4bb89130c76178c50483111292170c3ea80d7058a06d414a4a0b89b615662ba8587054e0aa41fc83f30806156403580ad016202e450586770eda1cfc35c86f30c6a16ec07f813b13ff017c374406b85ca24fc47089ff0b5616a43ba87a70c2201ac31a49ff91c224fc172876d0f26184431a85a70f3201ae2b485ed00d600dc064808b027a27fc0cf45598ab21d560568755141716ac502c7770d7a188437b47558ede1ae4379862183d203fa2acc34905ca24fc31085ab0b5215643d34621927e0d2417287930b4e1e642acc97513c10506152866d0e321c7c3948575054e0aa437286ab140a161426d84eb02821c942d2872f0ad2156405680b1017225c407c85c3019618ec1de83c707c20c3420b87550e3915661e483cf077a0efc188863b0bda170c01b813d011603220a0c7210cda1c6438f842d0b62162450480ad016202e407f80f900b2032c04081f5028200dc091843d011e04f40d085c308ce18ec165c3bd078d050650480b90162050408a8439087a106c0638611007618fc1d441418ba626a403c85b90ab2182c31081530596050414a4a09929a244c41d86110c7e192c1d4843d086e04542114a0585521c6438f87290aea161c1fc83f308061c942d2872f138e27f64fe8a0192ea17b24ffc40b0b7609b41df856708ae06ca2f6c63b0bda119409580c2938f1c7c05880b9078a271a4fec56913ee19b438c871f13c200dc064808b027a067c22c840b08d20f042b3826d052616e426485f50a1205e24f0c4650ad227844fbc2c50a1b14342c749e18bca030a4eec6810ea61f524ecc67b0e8e1f524bdc6770e7e1f52498c0d3054a24c439182a705521adc4bd80ad01fe1dac37886b7015a07a602c8283111207a24d3c4ff0b1d25ee154872309be269c3c285a912f61e3a31bc76b05720a0c43044098c6e10224bdc56912de1da433a8465018625ec2f249cf88b213fc264828f0b1d269e26f87690e7619d42ba89130b0e0ff41f789a70186045421a87d5044a14e24d3c94f018610d44d38538935b1ae405e86e892630aa44ce89ad09be02e4058899d0aea26642c3893907e60f14498897b0afe11a418284590c7617b42e1806f0255271e38c866d0afe17fe2ff8468935b0aa426f85751332161c49c83f3015702ac06149a38aea266438f84df1262161c1f980aa933b15d4454c3f9115107a613c81e905e52666201899789ca161a4bdc239011a14e2080c10302020a524bbc387071610da4b5c30305fe0f1a4b0c539095a0e9a274c50302f102ae2bf893f11c213a411282390bca04040628035032a11ac4a785630aaa158405589a092a718f41d349318aea137c2c383f3080624c449cc387071a14ca498c57f136e030c05880b9078a11a418285ff88b21ee22bfc45b13b113a629c8535011a13a40808825018a0e9c01a86410b7609b41df80aa89d304ac2f285e70a021842263c93f11c21f52227c6ed0cd21b9c3ea40d380a21b7a066c4fd08ed01463d484a5019a1ea438a8051089e034a260c7cb1111113e396877f05410ade4c987b885430a0c40b82fa81a71a843c687a5054215a42bd80d3058e252408285910f2e031c20b803b089e0f643b240d38ad21cb415b80d3017202c4056896f0e5a1df43a7867f135200dc0d08475829e0eee1418278856f1df433f856912de25d42eb864d0af61cb415b89e100d30ae403442b792ea13a406142a18e5a02443d640d38506) (q (ReplayFast.packedGroup 6 0x25924dfc5031236164c2bb8914935315e43ea49a38066086c0d2497b8af2163247fc3a511fd25b60ca80c892d3138c29a49598076031a124c89b1112092417a489b825a096c17d48998aae0efc23d85b90f9318ac18f46378886104a12fc20f04bd188645f86cc84bf052c0e8424b84be092a2edc47908ee05d42ed831e816b00d405a80c88843137421045fd839e05322e4c3130c1e17222f6c2590762226a2f3c4df11520c342ad84688bc7095c17c458384ae0bea298c4ed126d13a618684a708eb11a42b083c688171aec05e8660819f05ac0b1800a80d3129403440ab8eda25ea048c12507f210f41e38365075101ae12a87ca80d302ac03580d3019e01a42b780910e2d01a6385870908161b8c03482a10e21108622c893680d3139c11685870a720fe41cb870d08a2105c04887170ad201a4439440b8e12102a1a1c05901fd033e05586890e161c1c380866b01a6033c2ae85830ae215cc2c083c9078e02c405c826f8afe1eea067c0ab019e1c4406986ff055a1b8c15786a90d121c2c1a1870d0842136c275858504dd108605580d30d121c2c35486ff0b0e0fcc20185fd015601ac38484270f7e22142cf43438dfe0ab437182af0d521a2409283f9087a161c1b484db04dd033e05580d30dfe1a2438587070e0219ac11b84df0a72108405586890e161bfc38387010cd6034c4cc858707f20fcc06740ab81a601ac05586370d2a0a9c2058686815701ac06980ab06861dac15386f108170a0c4a04343815605040694291817a1cf2055c0d300d60d0c05584df05210f8613683bf0acd0a4615480ab0aea13b420580ad0bc618841488973070a1acc376878112b227ac07f42918552102c2ba80ab09da02b41f080b909d602c426d85e30c4225c423a82e5141e0ef414883c708c2119c186856709d20a342c78873082e107c2328531011700dc04581a08a6326a42de89e50ce1119610281fd03310a46276829109d10f8627684eb09b615d41fc83f30bda02b423a80b901620b9430886350bce0f844b885bb00ce01bc09589b6881702ac27584db09da15d429883c9079e102c2ab8561077a0c342328389071a01d403b897712e611dc44c446587920ef420588e1127e18d43e484c708ca13a2298c0ab09da13ac26d83f907e614c42f6c38505421dd2298c8e105ca280427443e181222832055c5750b0e0a9c15483f907e6100c055853107c217b24b0c1fd0c6517b64ba862111c20b9427489730bd92266263844f0eda1dd43c087570ee2095c1d988988a6314c41e2894388b211a2298c9750a6118862b484e88a6324fc1a482e513c213a6141809105f61bf412b87a6815715d42c382e501560f8605683c507c111d639a86e70c421ab21f0c47508e102ae49c85750b0e100c1f983f9055202aa1a5c2250a610d0e069857500d60d0c26f84e9054a0a9c15487290d561b9426d84eb06960f741de83c707920c34056871d01fe03e403180cb12160f8420b89e50e4a106439788d78a2e166a1a5c66d0e3e25ac31a87c9069600dc20580b1017216ec09e808b8116031a205c037079e0324233808b03410d2e4b5871f0c76183431a86e50cda1f54120840b069602b405880ff0b76017c4df434b8e521c7c4b584650e5e28241a587248f9325ac3e480b1017216ec0dac26b02a6116c0da47c992d60f241e781070aca15841df84670b7606d60b881b502891d5605e863889d3034c2c28342873f18d422d85ba8687034c2ba806b0b0e0a9415382a907f20fcc201871f0e321b943558725138e0d0c394834b13fa1cba1a5c72109d20d2c1cb83b3073e1c721a5c451112e091c1a544e989d211441d9896889d310944a1890a868715d4152858708060fcc4e383f90552268a035c06b0d121c2c069834309d20b9426f87110b56169c38687170b0a1604383870109da136c2758755016e20dc08e8119129a24ec21e47558e0e1c0435482b30c3216fc4a688d712f113a630284e90e2118162d585a70bff1c3446c871689d31c1c380866b0afe13a42c3855b0aba17fa274c57f05ca1c1c380840707f2160c1f984030e1a16a438b84e9045a055c4b681a10c7e00dc4b044e98566186430085bf037311644a584ff044a06e42644343868601ac37f86890e16034c15782ad0b02161435486e309be136c275871104df181405680ff00c603e406580590e1602e405884e904dd192e31a8615063d09be38387010cd61c242e180030c7609bc1ee83bd11f60f1c1f08461082e159c2b487170a2e22142d146058dc61c1c380866b0792041c1de83bf0c76170c274c13b09d10d0e03580d30e161bfc34487070e0219ac15782ad0d5215fc1a1855b0aba160c2ffc5710ae611a41e48015061e281a1a1c68906861c4437f858707f20fcc201870d0b4a17f638b87070e0219ac2bf85fd016202e41e285fe8bfb15fc2b486e30e0e1c0433589d3020e209438285fd0c7618442e184e90c96174c160858f09f6143c302464b8226280a2fec6e30e0e19ac22c84e90c9613242c781ff130a06e42fe85d28c9713ec28486058e1e140625884c089d3275407f805f0fb113060c3848086871a2437f82370a721c1c380866b068610862ae85830ae215cc1e383c9002a0d94058863b0afe170a1a1c52b0b66161c4cc83f30d121bfc21687070e0219ac067c2370a6a102c2bf80cf0162) (ReplayFast.packedGroup 6 0x3bc10687890f361e9c2b6856f11921e4c555810d05d90836106878f0f5620cc176810d01fe2aac056879907f228b2106c56f12361e1c3ce883305da23240868aab0f2103be393872f148e1ca2055c7f7038a202c00488bf015607bc26888a5041a2a8c29340ab901607140b181eb10be07140b1814d101607ac10d80ab01de2a643a281870e5e293439340ef81561fdc00484f3117e0b3c39440ab8fee0024279880b038a21e405586db01de1e8c252816303d61d260a6821b108d03be3fb88bf038a202c0a781eb0fce002414f887905ca13cc55280a3029a02ac54c878909a60ae43a2827b0f4e16bc13c87a30ade15a40778aa70f26231422840ab8fee0024279880b10f222fc54c80ab15460ae40e28745152102ae55187f70012202c43c88bf153213cc245823705ca134c0e2829f0572058c0f5814d154a027c05180830e8a09ec2d7827901de02ac3d58a4d0f3902ae11b80050e920bb429c8535155612f4556856f115a1644283810506ce10d41ef80aa955b1e3c55387989557114422a841710e60f643c787a1091e1d9a554c4a102b20c445464aa7885a0fe420a80ff015a28b2552c1eb029a082c1334aa3838a061c0b1814c95431b54252878a953f0ae445f4a9d93d6255c18e88ba8a4f1d142934a998f521fdc54c8a9d13961e9254eca99038a202c0f788a50f492a660e28745038a202c54e8a9892b7256c49e49538b6e254a54ec21b02c6071440581f109a61eb424e85350a061e7c0c3814c95370714405885f1533058c0f54845908a029243cc24310f12a5e0f781eb09a6053c2354a958f46137c3d44a938c62161a548c6db0dc2291c36c4a8f8dae08dc3c9448b89161244250879a89171b6c24586d8951b137c2384a8b80520c1a20ac35508291fde06c87f6820f02e4083490d816224320d9c5b903652a261fc8a8793d228b42358a85815a2a0e0a7827895030b4c14c4a7f85a20a72029c05303b929f6134847694f706fc0f548d1811e234253cc1cf053d29de2518a75861a28a2539c3f9079d29c62c882070b1929be03c865894bb07040f549f581b20a6a4eec12d00aa03fa411c2fb10460bda4e7c05903dd0b8e140814d04220b8a4e5c4f509e627b24d7c49d0a6d26861c389ce913300bc4d7464b91c2272a181c30311310c06180864a8bcf127c2f3426986022772131c26300f609a249cc2ff1341187e4b9861e919f24e446749af935e27d251ac38b11e9272e1c589ca9133158444c464b8716192a4d2c4a1134927f61c689fc91ff0e1c47f48e98c4623a248ac38b122927761c58a5c90ff0a1c43f4249850e09222dac2ff0b6927663c089dc92231dd44ec47c589ea1f1246dc26b1221212e12888da891f123c42547e5946a1f924bcc57912f123be01888ee8a2b12c428a48fd8dde23f247dc70911f523ce3bd88f294db26d407f4a638f06001c53140cd877a0efc2e180cc94d7052c0c540cd8c5e18ec18f80cc94d3125411b819894cf070414c4a6583920a7a531c783001219720efc0570052006c0ef81e5053602941c180eb01b50f461ea83d10671298612d8a3294bf0c341e548db82ce236a3f0c4b50fc1297620c864a8443138c110853494b7093c51f4a3d83020b6c14041ad89c628f2020c25b008206b2420c0b7108129660b486e8924b123c22b892494af0b742ce4a5585f60bd416c87c694a705840b486cc94a305840b4800a949f060417082808b2f060c2408597050121fe1678281030221fc5204a4d8a06137c2458534949705bc51b4a498ada0b04287858e948f15bc48d4a45903e168a521c379063529063e382f2947f0b3c17a4a3d88ae122c2354a3b8ada239251cc3950726166a51bc457091611e251ac34f071e0e4400e83369467011c0d6401d803a0c6a0d4c1a7013606a246cc4ed11b128c606d829e91f31ad447c4485896a1212517c71705521b0a10ac211042a0532466c4f3119928b643385869457169c16b82f494530f2c513c56108d1158e2b1846a87e30fc420c8438873f11641cf4a258a0611e2510c0e301ca10f22dac5b50c4a0c4a50fc52105b2167240ac1fd03f211e2302c25d0512069a2ffc7130bfe15ac2b4870f0e2e1814388851b09121c4c40c84810e0a060c25786c68bff17fc38a47c584a620a228ac5151031121619184848c0b127438945ff8e2617fc24e87108bff1c4c2ff84a50d8d17fe2ff86ff055a1b8c1298285055a1b8c0b282af0d52122438981a704f227540bf848d0e1d17fe50f84890e261c2424684a50e1e1b1c12e87c50dc613b415886a905121c2c30282f505f6226c09887f30bfd1f1640c825d09f6145428e851b0e2e15bc2c782b9102a1f1429d87c11442288e14482f294431c2404a80808f8b1c5c384855105f2134c3e288ad0e1a0fe438548158a3a1c2440a4a1f8e26128c3824a1d810e022429c4a1b884e16942cd454984a61522211c5bf0c9a108a50cc125142f0fe421c4a1589b6054c3dc4a0d89be14d2505c0b1017216e2504c2b9021a0bca4f0c12d11122782503c9e908d128161f583c894030b0416187d493fb141c27f87d493ef13340ea45978b2e085c17149eb891615b4281885891cb122c47249e98ab6161a4f2c30b08d1278642f82f4939f14bc47f85770b1d26a62bb89a8938f18bc30a85c5127a141c2c942278582089c176496589aa)))) (q (q (ReplayFast.packedGroup 6 0x23241f5876f01ca1dec3bf818d06ae0d641a788210e120aa447c813100d10e461c9839511bd09c6101819881cb0d5c06e80e506ae036c1388299009e0634295807f00fa0e441dd80bd01ce0d8413289d6872301fc1ac839084e30a6403f835904e20e460a481a303a109c6390804f00fa0634295807f04ce1dfc1ab80db04e20e16027852b00fa0d641a7836100be200a072c04f031a14ac03f807d052e0b3c3908267009e1dfc2958359069e13dc15686ef034607b2071c0e501c610e213ec5770af20da43e941d58afe05e20e9c45b0289013e1ca838f009e1ddc0e985470a96075413e877f06ae0d641c9834f072a095c39084330b6109f63b7877f0dde09c439085a70f0615bc3b584ed119107563bf8395071e013c3bb81d30a8e16ac39081d504e30ab437741d583a61a543bf877b0ed60d3c1ab8359072a0e3c02787770a8e16ac39082af11f20a9447d8869108e152c12986d30b4a1e0c2b7821b0e6a19cc1c88385072607543b98a4907ae0f643ac803b104a031c0828121092e04f450585d283ab09f444941d38efe1ddc0ea876f03a6013c1ab807d06b20e3c1c9834f055a0a9415786ef11f623e443484bb04e202f41b081ed03e2151407a80f308a112ee4348695050a1b4c244804f0eee01fc03e81a3141e190c14c88bf06c2017c0f9821b097605bc3f2818a89770e441c98395090e251c25d464384f60a5c0a681f100be190a507c07d05360a7c15c836100be03dc0f9810d04360bb2434c04f10d2282603e80bd06c2190c0b18aa503e1211e2b48a990b4a1e0a0eac1d303aa211c3c148c3824e1712423c35706b20e4c1a7839508670a9454f41d5885a074c172804f0eee0e3c1ca85890b6215343bd8489055a1bbc12986d303aa25fc34a41d5843615bc39a867308660bb416081d50ed613ac26d8915142d10ce2b785690e6a19cc1c282e9024a21cc2c78419086210cc45684eb09b6245431a8a4908ca081430a85cb06420564233819f065a00f20e9c77b009e1ddc1c783950e42074c36984b3096e09743b987590a9a16ac3b7877f0da61c84423876a82cf059c00f81f291070594437484787f20c3441d87eb015a053c43741d383a61dea3f2c19f096200ec3ac41d389121c8434a81d30ede1ddc3b582830fca1bbc12b8a2b0f06041c3bf85690fee232427584db108e02b4434c1a304f1211e3bb877f07f224342448735070a253441d8869141e18443ac85610c5612c418f88630ee51f963b582830efe13b454441d38eee0e3c02783950b5615343bf85ab04ae1bbc423878309da074a224ca090871013e224804f0fca1c8444186ef02ae2a42441c77b009e1ddc2248543031a134c1ab89cb1546054c0ac8a390ee6220c46187829473122439a8673070a12c43ac8a390f0615bc2c3876b061a100c1f98943145218d42dd80b10d292a662b48a9895471224409877309621d64521876a95231dec24484d307220e5411488130ee606640b78486949b055c4094a43861a11c23f2c7770892150c2698359069e1dfc27c835706b20d3c3fb87e50b0e1dac20382830b0604c447c47e58fee1f92423c393072a290a3f2c1d50edd11263bd804f09a61ddc3f288470b4e16ac3c184490efd211e269838f072a153c12b86ef02ae293440987728fcb1dec02784d30eee0d5c42389cb0fca1e0c441c7f703aa1dbc2d28a388fcb1ddc1ab804f0ef6211c4e584d30ade220c0ea876f0ed6123c3ac83d90fc9220e5268772908f1c8425284d30dde055c11488130ee6211c44941a382d6058c321404f8ef61ddc55186d3009e220c3b9825309a6068c2a18813029e0a140d347f786ae0d641c9834f072a15d42b787f711f521c60a788128347094c1c783950a9e12dc03e8165050a09e443881a4809f1ddc55186d309a6013c0d14a4385ae16820d1c253072a0e3c2a784b70eb212cc5488772809f1b4c3bb8aa306ae272c027854304a6134c0d187090aea161c15287210b561dbc1fc876a834705941ab81eb146205942698391071e017c3b58a43053e03b4321827902fe068c3b9833b091e1d62552c0ed053d2a8e1ac834f09f12a7e47388fa953705a43214a9994721e0a441c4b31125013e1ac834f009e13e20e9c56f06ae0d641c78393069e161c15883eb11f204c4228404f809e1ddc3bf84d303c22a6444181d30b4e16ac3c184498ede15bc0ea41d383c2220c0f381d3038a11223fbc8e70f0511263b584d3091e1d643f2876b0efe134c1ab8359069e2a6c2d2844908861e0c3fb88ad080e23e254dc6950ed61dfc269835700fa0d641a7876f113a04e446487f70aba24a447c4a998efe1ddc0e9804f09a6150c1c9839511ce1e0c54c88c38ade11cc1c783930976161c0ea83eb11861dba54cc4b70eb22a46247876a809f0d641a787770ee613e40e98a4d091212c425984d30eb2071403e834f0ed60c5c1868a29009e02b43a88642949b0e541c8847e8fef03fc05e864283ab23243b541d38efe01fc1ac870903aa074c002814903c21fdc390877f09a615d414182790ed623243b785ab05f604c405f4879834a069c25b804a8fef0a94384479b947a0202055caa3015503be36d84a50f4502ae0e2880b0156083454f80ee8a4f1b8436c86db0a0614d2106c8a509ea07ba077c80b038a1d140558a991536058c0f581f10436134c1be83750b5e) (q (ReplayFast.packedGroup 6 0x2a94558858f09f6035c15289d70e21035e09289b7154a2ac42c8841d0bae18643a787a9068a0ad41fb80d695830a2c4958223046a086c09289b7154a2ac42c7859109f610742eb8619056a2b044eb8746958304944db892b044608d42c8858f119212fc275891493af0fe446484d313ae1532558c56f0e9e1ea41a283f70bc1139609289b7125a1b7c36586d10ade23242c884e50832089a4dec6930d1a198c350869f0d0a15bc1fc88c91112163c5538823157212fc2528a9909d611943f249a190462ac24c8c11b045525662c885930aba15dc2bc81970182240e4c88866832f065c0d082050956126448148c3901a28d2434c1a108ca030451a4847803202fa2eecaa5108d171e05e800a8a5f1a9436280ab017a195a261c23b05d911be092822b024a10f4482812513360b0416182bf0bae186415a4345824a26e4552896b087a0d141cd8226873b0e742bb84590b2211ac20e84a308dd0e761fb891511850d1609289b9154a25ac1a28823087a2a9c05b87df0c92032419584c2868b049421e882312d62a9c4dc82ed154a171c2c7852f134207f4434861512b22a942e9896b09860d141b2839d063e2b022e3c96b0aba17742f0446f88de0f1418885c70191241604480c691bf2a9c09282ed087a208c4dc8aa512d6130c1b28649078e02e42ae858f03fa171c06348478bc226f411f45e18af615dc2bc82b50c3a18ea286c4a7108d130e1d4863f0c7a18442e885770a19035e2c78125133610742eb85e10ba626e448a88df09860f8406b890504d62b0e50580c2958312641e783c714161584431422785da08ec1134abf87f61f7c06480111569162e4dc88130b16076c21d8593097e284255ec8df0d352aee4e486828fcb171448a86470fc92ae627289fc956f080c23c4ab5879e10f406480890c920cac1d4803f0b9a191a559c2af0d711ede24b82590f9500d601a80c8847f1edc11f4a9f861e0f3a4a8c3f7073610f2113c22705da2a7c20e8950956326842c7464b8aba15dc32549a38192268c1764aaf810e031a1b8c579083216421b6c36d06e211c2444c579083222242c84aad862a00aa555c0ad04f1216624688589533128c4234823883a208a4d0c2ed087a07f44d048c387ee164c55289230c66230c54c4aa7824e0bb4047843c954b0e341c58592873b23fc28886330cb60e742e24aa38df60a943714a1186d2284252ac50314a92a7e4fe89a90b1d2a6e2c985910af227f254cc95105d929f60b1865e94d70f141cf846c9343023c03c89a10c1608fa3f8c1630fe1162e22b848d08321fac186830f0b16163c48d88df0a1229ac117c127045e0bb22c5c5770b1629f2401c1591005003e007803c952326ac3d24a6b90261fac1878a11942213c2461c1171185296e2b7899913f917761b283c681770f1c31a8013077e177405d4803862211b21f2c05f01fe03dc01583e51005296618686ea94ab11e42ad89569483105c51cc2b90b21283e16d80809413020c24b49e188ae124429849d7872e10f24dcc419137126960af82430349251e0b08a58928305840b4866e91f305840b4873c91bf163c52485091229235630681f2914b0a641408893841e29aa444c2e90871221e21c834f07da1842442c9a5059921fe0a985ba90d3170449e822305d9218602f873c90bf25841764847861a228441d4823822e10e240eca710c66163240dc16102d21aba40bc28503060584171480b803600a419d4809800e002434744298852168a401c37708211fbe3f78a3e8a9312cc2a447f9881a27b23fbc84b04a21fe435747f5800e1a3a3b9c4b30ee51fce06c87e88fdf095424b47e9800e002437447e7845a12b23f2c3a9086d01ae03584968fa7169c3f447c7896211fa3d9c5a50f491e6e38d87448f0712c440d477f8b3a147c040477b864a0f5a3bbc48f0f211dce28d8480809f013c3cd40ab809e02aa106c04f04191dbe02788228ed7013c52a41bb809e06ea3acc04f14811cd6027881c8e43013c43f4249809e0922384c04f13c11bbe02787c68497013c12546d3809e21820f4c04f03d10a8602782a08d6b013c4a04007809e001a121c04f0485002602780088d2b013c4444673809e1f9a321c04f110918be02787f28c1b013c45245f3809e205a2a2c04f101512ee02787ee892f013c4044433809e1fd2040c04f01010eee02787b2872b155c1fc87ae872703dc07f83e501b90e4603181eb116e009407f438f810624f21c2c04f110d0d9e120860d0c5d0d66250846a86af013c42f434f88720d9c21d426792b20ea2027c04f0efd068e17480c2823f0e9408f407d850e0a02027c04f0f06068c1c88720809f068c390807d0512013c3bd849d09be14ac2c4834f0b5a10b42b785870ed60fac20386b5026223541338279015a28a418683d90eb10d3e3b5804f069e1dbc2b788a8869f068c390834f00fa0a242b7804f071e0e4c09882fb08a2093c1f586ef09ce161a1a7c1a30e4201f414486b503461c8403e82a905621c2452d86ee84cf01f40b08a9a8007000c2f9815c8347013c2958359069e13dc03e82a5055a0abc38486ef0d6a059450480e5850a09e203ec07d0da501fe05e805f01f901f6027818d0a5601fc03e83950e42099c072877f06ae0d641a782af054a0ab447c88fb0dde0a7c0d18384872b1dfc02784df0ed61fdc1c88783115a) (ReplayFast.packedGroup 6 0xfcc31d85fb02f2067c01680891379065e562819708e6122c06b842d0dbe19fc3a7877d0f4a08dc281810711ca252c29b853502ea05cc1b482730af218d430885bb068a280a139c3691236255c161896908ce27ec1de83df078d065e239848b01ae15bc29386db0f460ab437b82af0d7a292415287110156171c56682b90b1e1644284819704360c04269891104e62a9c0f94911938a09e2180c56f158e115c40988ad091e063c1f9830108f5065e56387750cf60bb4089812112220fcc1de89830b0e0f1c0608467032d2b3640380ab115e27d4005854515930eec4a84ac788062b22293c473091615bc239858909be2b1c29382e712352b1e26f8503046e14d2562c6a10d3a11cc24585030d0a2af611b8a0c94fb29f43534ab9861a127c5148469016202e41cf434582260d1218cc4f5075a018c1c18319005218344144a0994122802559c29701ed2ac640c876492fb04f44be4aaf81fe2a9e02f800a94d7163c17681130242296c1f9858694d30bfc1828468946726642c383f3141226f2513c1c1139f0eec07d4649805a03043248852937b08dc4a58a00934300ec0cf498193ea27b24b4c495046e29a40d0817510a700dc01d885292a3001c46fc40f01fd228e125836b034d222625b824b101a06040d3480d896e092c51980808bdb05f40d345dd8d7e0b944848817055a07722eaca27079916f611889688b1705ac0b186ae89cb053c09c8a5109c6204a26cc25f073b0d7c45141ad82ae06b21b5c81b0db904e609c822782ca05840b4864e82731b140b584d881af035c05d813881af02ec3cb80bb044e02ec06b86d70de605941578ab3015626b407243458242174a06bc0bb01ae04e6156879681af02ec37987970176035c2b78ab3055e163c09c8227854a1c3209cc4fb0b120b942d8818d015626b409c83eb044e22b209cc0ab05ca1ba40b5805f00fe03fc06c810d02720bb404f8a8f03e617b427987e8844f02ac26984df0f26270c3db40d781761ff405d82bf0e1a1a6406b82c3058226443ca814f031a1a6439f86770eda1ae405589ad11da15140838153092e1ba404185d30b7a282c1df890d07960fac18580ff013200aa06bc0bb0f2a02ec34c81a301761e5c34c818d11da041c39f86770eda02c406b840307e629aa06bc0bb0f2e1a640c688ed112a02c42b782bf0cee1db445683c705ce11840cc81a10ace00dc0a185d5127902ee1ce834501ae02ec2728125136e053c3a7877d0dbe0bb40ec8227015a0392113c12513720bb4064880d06d60fec1fb85e1044e164420e85dc86d7219c1b544e581ae02ec1a2839d024a26dc3a7877d125600d411181d9032a08d406480b70162054c50585bb0ba6185c4a482b4873b02ec350438f873a1b021a2c0bb057e1c5406b80bb068a0e3c26bc2850dbd0e3e06b80bb0d4204944db874f0efa00d442180b102ae054c37d85bb071e125a1a2c58b0d4102ee1a280bb024a26dc26b82ad11120a142724889824a26dc1fc856f024a1644456858f12562a9c4b5843d097e088c1b489149047242435f44d7868a035c0a782bf055a0abc26b882307f20a1435286c5115a134c3db873289af035c05d82c305820afc09289b709ae1c1c38081531086282c4c044d785860b0415c8125136e0fe42b7829b019622b44bc897312d6135a411c2850d8d02ee1fc80d70d1a1a4c45682af1112119c26d84eb01760f3a1a2c0d70b160d120eec6f903ba1afa2c5c14f04f202b4421434581ae053c1a28687055e0a94341821f0d11152655583ce81af162417280d689b3058c32b4035817200d2117c9cf092d0776055890881af16c406b81dd057208bc1a282ad08df0a1441588430d9a02b40b48278845f0afc1178125136e11bc1fc856f024a0b04161897312d62b1a237c2bf0df611bc38a816507f60a14360827901560e7605e86cc845f1a843438689055e05941428683043f09e405589c883bb06340ee8345024a0ab44db874f0efa1ea411782ed137208c410f81db09b2162c1ce44d9831a2a6446f4345855a1a820eec18d03ba04944db83450ade0fe41b5c59108320e2c4b589a0868b04944db818d0e9e1df43d4834507f60fdc1f68ab10b220bb4113841d155e17720eec68d0cc61a84343856f07f2232426988730b1e2a9c444882309f62ae434e854909d62af206bc0d7137a2b140ee82ad0dbd07761568229024a26dc16082c30e9e1df43d484d912fe1ea415f87150efa1d3c16082c30b8a077449184a50841099e01d84af034107761148125057210f4133836906d607740d7829889b326e4255891d12a2068426c80370fa92b1609289b705820b0c56286df0d961b44563c3f9087a24145664ac5958a0fec157846f824a26dc2374ac5824a26dc5638ac4959b0fe42b789b915921f54565c4db0b0d2b262758586958f0fe42b7812505820b0c464897312d626e426bc43d06d2135c4bf826785820b0c2e2864704cd135e26b88fe958b04944db82c105860afc3be82b50c3225fc2eb49bd85820b0c349868d0cc61a8434f86850ade0fe446482e905ce10f41b484df094a2a6426d81a101121f9206bc5b1137a035c1568ac18dbe08a449540d7824a26dc27280d707f60abc1a287a889cb1b7c36586d10ade0fe42c884191341035e272892b043608d41118ac101ad2a963d489d7854a1c4a06bc125136e))) (q (ReplayFast.packedGroup 6 0x21cc2c784fb0b2a119c18684650c8a1ffc1d980ad1382086c2a68447088603dc4a28338866b02ec2b484a5020e0c241f5890d01ae0b0c16082e705d2031c019803b006e191447483b30676054c258819902e61982024c0ab03ae02ec2b48089066a012444381390cae094c0f687cb06c10cd605588870d9908be07e80590975012605d856901ae08bc17382e9018602b444380ab06120634183860d068607bc0f68059029e0124133864507660f6419c422f8ade02ec2b480d70b1e13ec43f893f103608bc03f80ab0cc201fc0558335113e183423f489f80b20d8223fc30903da053c23f89190962191219ac0fb025e0d8430681ee845f02ec2b480d7110e02ec2b4856f0b1e13ec4398417031a183411780e701da07bc1b083b9014a152c2268335009921fe05d8569015a08bc06b459585961654182863510fe11b2117c8870c1a08bc1a1c1c106860d82443c05f02d62352434c2b90535218e10889ce903702ec2b4856f10e629243ffc0bb0ad215bc4b980d7085a274c4c288f48cb72a8c15687fe8c9702ec2b4893f01ae10b415f857b054a16443cf8985149228d218cc3190d2d17e61d984b70a9517de2ad89a9061e13bc23442cb87e60b2a18cc6a103aa1edc34186a10ade02ec2b485f710360ab434380ab13920c6416d860d07760204325805907d603dc44f87b486331a0c34380ab0516196c20785f906320c541a8481b817615a406b86968fcb25cc308898d10390c6634486870d060c6432d47b7855e1a8205dc78b0f521f9406b89d7017606a43d1856d0f3a12c419182ad055e1be40ee86bf0b1609e424187b704f613d440d4853863e218a418c5090b1d0e56266829e81771ea43f287950ec61e2c1ca80ba8fcb1f94552481b915e27d447947e58f521e2c15686f903520abc3f287a30d7e077416d860d077602042c58059156623aa3f2c2ad055e08d637c86bf03ba08d23f0c16f14750cbe233832e8bf30eb427a85f88f5f0b044ad46d1881e001a32dc8af13ea2022326c031005e11ea2fdc5fb0cb51776275846886870eec1a1448b89be1ebc2018ab8835314ac04485690ada155c2c487a90f3a122c36e881b13ae0a140c1804f035212d43b187af080e177413c448b8a5602242b487a913ae14ac04485690c9a1ea415786bf0aae155424582ad0df207740558a9509421abc2c5805f100e125c368876300861cce4f2802a8da30abc35f892d0f5e1e541f588e4891714ac04485690f522a54245464d8c9a15a434f45d5861e13842ea464d8a5602220efc35303bd192e0558930890b0e1c24245d78946290a2c9c9770fc903362ab80cc823715bc08d44e59336221a242c02d10a50e7e0c684e487330e1c5084305860a0e7a1a2c0ab14d901a60c6806884fb00b40178667046e08c6255819e832f14d429b8369074d022604481970f4a17dc2eb82850c961e7c0c182310f520bb4089879f068a1df43a7867f01ae09f42c885931536271c2ae84fb13260c8424280c10eca12741cc833084fb1e7c3be874f085a1f843b284a90c9a163c29a827d0a6d1936254867f0a0e23bc51a80c111a508c610d82310df605940d28279006624d2325c089032e1e942fb85d70f52035c21685031236164c142818d1322192c05684e504f1175e3d4818d01ae10b415c82bf05820b0c38a84d7109e1e7c249884f0f3e140c3be874f0cfe28f4140808102de020c23c8a550bae174c22f864d1416263a2fbc6a1032f065c04482af0d7a0ab415286f70e22059405585c701c91786563858708d20fcc1e28611130a263211dc16501c9065e0cb856f12e608ec43989990b1e13fc2838345098602b415680890b9f06342e6c285027209e2261c9851306131a1a2c121098508d605589f5053207040e486af077608d4479423b8112065c15682e9043d08d602f88de843f063414280c302722aaa0cbc19703ab0a94344419781120abc15686830d0e0a140b2821e823715dc2bc855d120502260cb80890f4a08ec36f867f0e9e1df43d481d5095608dc17681210226046c06b842d046a163c2c88507146a21a41a28153141507563d4877d0cfe0b0c160823709560ba406380370ba6176449e85f7057e08ac15a815709c607540cc42738d8202ac457838f1302103c418423b81121a8211ac23509c2138c2f042358ab624dc29c846906ca1782044c19701121b6c34e87a3055e1af43a387750cf615bc06b84a5055a2b1c37b82730b1e164415287110156171c11d8301021a0bb411182350a4e136c3198511083e29ba293cac70b0e0fcc4b08459128611ac1e2896c847702ac11d430181562aba139c2b9057e1c4405589f5115e171c403800b00be2b2211dc3eb081a103c2c3800b09a605ac02f85cf000d022618080890ade1b744cc82ad0da21b2c3338733093a22b415283f30d8e2ae4139858f09fe141c31d86110b9a0d14176823b0b8a261405c803f018d09ce36286d10d96199c173894b1411022618081970ade162417285af0a4e25cc4cc80890ade08dc25580d7135609cc2c848e5877603fa044c4ab0111149e11b856f0e9619f454a8a6b091712842b787790cfa1d2c15f8713055a28cc37c43018d0a065c34f856f133208dc25289730b120b942d780d7011216441768273882e043426f88ad0a720fac48f4089846e252c160823709be22b4534857f0a72) (q (ReplayFast.packedGroup 6 0x294c11f4061817615a406b842d094a08a40ab81a1006e01844e082ed0236044c4ac858f08ca28d2030c0bb045215a42528157034200dc0cc842105860b0417485f700c2116c2bf814309de159c1de87d480c30b0c1608ac30ba500a605d82ad005202b405e85850c9e0184362813900cb0a144444061817615a415685850ade19a40d1858f103613ec28086f480530ab405d856901b2035c030806511fa103c07f81490c9e043405d856901ae0eb41b080bb0ad215bc1568ac70dce19a44b981a90d8a12940b6858f05da0034252814f00520e0c26988130a4d003600680c3018e02c4019896703cd05b605d84a50cd20b9c0b6814f005206640d08383006e134c2bf88130f5d05b60638033007600ac18a86ea829302ec2b480d702920eea032c061055a1b9c2b780bb0ad2035c0d480650c9e05b415c82970b1e13ec0e580ff07d6161c26984d0839702ec2b48061055a06a406b86e700ca193c0b682db077505b600684bd055a15bc05d856901ae0a640e683bb010203fc04183b907d624342c3816d03961b141258740839702ec2b4856f0b1e21cc041800d158e1b9c3348973094a079c52c84670086119405284c3043627020b6c0bb0ade15a41f58587121a0ab456386e70cd225cc174893d140216ec165845b08ce08bc10f86c480cb12f42b4856f158e25cc0e782990572163c27d84d109a622b41f583f301fe18441dd865503ea0854438851080c30ab406c80f101d2019402d80610c9e02040a4c1cb1001019615688fd00ca015404081cd1001019625e80bb0ad215bc373897301ae10b43278065039e0a6415c88730b1e105c27d87bf09a2150c26984c10dea115c24685e081eb02ec2b480d7085a05243be874f0cfe03d413d80ad071e046c53c847f057216444c2816d081e03ec08683bb019207d4461416d93da0a7c206886281eb05b407a42fd831a08fe26b827881eb01240a4874f0efa02ec2b480d7085a08fc056838f01ea046c1ae805b05fa0a7c108c21101010d7653c898114820fa217ec29d0396020211fc23f00b612ea11fc0bb0ad2035c032812f01f210344f68a7906b90526024814909a622b41f5839509f20e0407d80bb0ad208fc06b4149817615a402482ad0112052436282fd017a0d860b480e485fb0ab402480bb0ad202240a486c50ade035c17e827b015a16143278a7908fe0ae42c784fb0bf219cc07d840d081e23f217ec2ad009202ec2b4808902921b142b780d706c202b432782fd0572163c27d8585049617e22c2ca590dd60f3c251858514e90fa61f4800886c317343624149817615a406b8149017a09ec0b6c0550975052615680bb0ad2035c0b680ad0c9e29e40a4836108fe08541dd80fb081a103c004447f94f227d414e80090396103c4e7414981760ab425286690ade15a40a78147029220fc14e8a590572163c40d84fb10ea1bd21b0c16d01ea0ab43278a79017615a41b082b910e6105c10a808100b60fa447e4361855a193c17eca7913ea0a7400481cb00b602020b6c0bb0ad2063406b816d04f703dc11fc12f097505b6156823f02da052414f423f84f20a6c16d827b0c9e17f41dd808101f2016c20688fc809302ec2b4808901ae075c02486c1047e0d840b5860d05fa1a9423f801f03d6070404083b90e82043410f86a488ff0bf4352836102d6039217ec3610c1a05ac05d856901ae0bf40f581c101020ee423f80ad003222e4052447f810602ec2b484a5020e05ac26988ad07e615bc56386650d5a1acc23f858f0b2a0c2c186802b00861ac22cac595016228a223fc0bb094a134c1748a01018e250c019830b0ea10d8632f80bf038a058c45f827904f605321a1c1f3066b015c040423f817615a40248089047e05ac46a82fd80ae125a11fc65f0c1a1fc2117c0bb0ad215bc56384a5020e079c17381a3034206641e180370ace24f40a185ba83cf0b2c182846d142a11a2024c1d7017615a404480d70156012426984f309ea08bc45682fd07d6079c06c800712c6183409c854503d607041a18361077602b41dc80a5008e29dc32241e78176134c45683eb0ad215bc4b980ab03ae035c0d4807f066a188c15c858f03ce03ec07e810d015a0bb4064898503fa021c11f41e783ce0a7a117c0ab071e27b420680d9045d0bf627a84f309a602ac05d856901ae06a42b788ad07d60fcc201847f01b2001c3118309094a18343e1858f09f6151417e80ad103629d433087c70c890bf605582fd068603fc54b810d08b2115c42f47c389e613d406c860d0156001c17e84d3017615a406b842d03520b0c17485450f9a2a5c23481c106c20f141dd83b90f851f3622c84570fc911fe05d84d3115a0fac2b780ab0ad2035c0d4807f0c460bf425283350572163c23f80fb01fa043405682ed1036149a23fc059141d0cd614e81e7144d012605d85690112035c024840d081e11fc19a888703ae04e4055865704a607cc07a80e488ff02ac4f6895d0d9a072402f81f0866b02ec2b483eb121a25ac06b840f015615bc4568973066a03ac07888870636188c18484a5020e2b1c23f88730b1e13ec2ca8467061a119432287ff0766270410d82eb0a9a110c3e6833888ff02ec2b480d705ce18340f781f306c2053c1dc8844866b221c05d85690ade25cc1f588ad031a24344b580d7081e02ac18d8623061212940838ac7066a) (ReplayFast.packedGroup 6 0xfb426a89230c3a0ad415d82bd11fd064601582b90a361e7c2b5848d058210e40b7828109ae030c06383c503221faa161c4cf0426148a160c4fb0a36238c3cf42bf877a0f2214bc4a102ae06620a8c15102e6236a13dc6c1081e1e5a131c851050a1e7c140856b1495015636082851056293c366838f010201541c9424b80561ea2106c05b076202ac12c820d09ea20a40ef86e8847f040c06140778776103c3df402b805601dc00682a50e2d01de1528076846b0a144158165135a09e203bc07700560ae400682e50cd61c1c11a870d024a0fe42ff843d1432105c084859f0b4616cc27d851b0e1e15ac22b847904062414166423580560ae43fd84270b4a168c38884fb05ce17fc506416d8b4a1dfa03bc02b13ad01d6125816c80db103c416402b801a00ac3c08349068e0d0403b807500da0ae411a876d024a0abc15686b300fe113a11ac00d0f020d241a3834100ee01d403684270b460ab42278235055e1aca11ac9f50532084c2678081077622fc02c875512a218e2072c29b0b3e010e1f380da805700ac1fc82ad055e0ba415c800d0532039437e86c3117e07240e089f50cba298c04080bd00be05ac0e687a7109a010c3b340e585720a64015842d055a0abc17482e501ca1a9c45f81c1142e105c473859f0b6614ec2a081cb8cbe05ac1a140e580560ab417482b9039601fe14c81c913ea10b4172822f01ca001c0e685b300fe167a072c8bf13ea10b4184849706a20c1c02c841101fe026405080e5018e285c01d84170c8a239c2cf833b0a7e16ca072c13901ca195a117c0ad0185087e14c81c9117e27d448486af0b1623cc02f8497039a1e8c2f387630087010c55641cd89ea221a0e5c2b913ea0a6401583f9055a0ba4145800d0cd21b9c0a48081010603b409d814b039e002414083630df20a1436284a5018602c405c8a0b0c7e031c0f38a17087a00ec0848885075103b614c881f01d9052614c821301db239c03fc417143100ae15682af0572003414c802b0f321bf436188bf039207044fa865d14c60eec076402b85720a6415682af05d20b9c01586a70d7207240e080cb084e1fec47385a509f6148c35e88510d4a12ac506402b85320ab415789f500fe1bcc45f81c9038202044d686e90fd201640b58279050a1b5c0638033007600ac18a875c80ff0a6415682af001a0b9403f81c1019601261dd8049084e13ec473407f93ea0a64172814900fe109c10988e682931ff421385a304260eea0a1c80f01b5012614c89f500fe22fc24b8059009226b437480ff02d622741f2809b0f9501264fa88bf053207243fd80490b4a28342e3800b0da20c02024c4270ff6239c2d2852310a203bc255875f0a5e012203fc6f300fe14ac21385a30102035c267881f050223f40028285009b103c1d7805b04c6113405283d9009903d605e865c81db103c031890081af133c12f40cb846a1e5203fc6fd0de622cc37b406192e615bc3be40498d4a1b144fa88af01fe018c4b14029860a11b2006c9910052003435482a50d810036014865b001a2574024800d00c201fc07382fc80ff0124014865b017615a404480610f8a003412982e501ae1c5415f857b0b2201fc46689ed081a063420b8149015a03b40f981eb037e020404187bf09ae192c2a1859680ff0e3c17e40618092032c014800d0e2a15ec15f865b017615a404486df094a0184034810d01d20bb430681f303d6134c0d7829513e2158a030c0bb009200a42b480d7081a0372024c0bb0ad200a40068715057e196c06b804902ca018408683bb00fe09e4056838f02f6268a03fc18d09ad0186014865b017615a4044804902ca1f14129818d001a035c03088cd13da10340a14061871e08fa024c0bb0ad200a400687150af60afc2c784fb0cb6022406b86df0092058c03080f500d10186206840f139600240e384d0809302ec2b4800d00521c542bd82bf0b1e13ec32d808901ae0e3c024860d00c21034223844513961532030c07f0d9901264ca80f6801b00a432d80bb0ad2022406b82a50bfe0124006816504a601844668703039a03a40e541cd82ca094c0a480ad01da07cc0f584d3037e29d44588705077205b602380a48293059407f8059010206fc0bd814c80c300a432d800d02ca0a944ea80e4801b012415280290cb602ec2b4808901ae1b1c006816300c201a40748148801b00a4152865b001a05ac3ec400d80520a944ea86c7009202ec2b4856f158e1c042ff866b12e6196c04480d700c201a4086812f01d222c412381f309e613d447d800d06b5018605d856900520a942ff8107009215bc56387010cd625cc32d808901ae0fac38180f1121a161c27981e708c207cc233822f043621cc2c789c108ca1ffa024c0bb00520a942ff85690ade25cc32d808901ae01240b1806104a6233438180e502da03cc0e5ca7b077505b605d85690cb6058c0448253028703ec02c8005050a05f443c406182c61b1c0a1806100d203cc0a4c3bb0c1a29ea0a1c6c702c6018407c80f5877606fc0c2814c80c3041c56387010cd60fac381890d0b0e071c46681e708ce1d22024c029054a275405d85690cb6022406b87d900be01fc07b8703077613cc28c85588053012401486c1055a1a9a014c049017615a404480f500521df43a7867f0df6018436f8a5302860e3c142817d05020a5c0a641438dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x285a117c123006e10f404781a084472b1c18681e68047008c1bd831a843f14140ba847c842708e40cf420d82de224c4f984788053129c083850d123202c401441cb893626820dbc239044a1f520cbc57115950656314864083230a4435b416d85a2299a0a4c1c906ae07ba0a1c6ef038229fa09ec49d151904861fc869682271e3c00686a2820708b414b40ed947620e448d40cb82fa2692054c0a90acd031e05780c88123196c39686e5054e1bfa03bc28305010156012802101ed013608180c6809313cc003402b8f160036024800d00561c5c15287ac80570034024802b0d860abc3d6402b809200343d6804d001a01243a987810d0200ac15686fd015601543cc812501ea08ec37084a5020e24ac4c38a19044601dc26d84eb0292130a03bc02b024a26ac25283f9001a01243a98681145a161c2bf84e90aba282c31f809080ab02ac32e816b00be02f413c8285092e1b8409784a501ee0d1406c83eb081e298c0e481f103d6134c04d89e90e65013600687ab0093012402680550e2a0a8c3604055855e0a94354404d809201344c886c0809b032c01582af055a1a9c16e8807053622fc02686a500aa24bc35c82ed1356286410d86bd082e239c2cf853b0395015601580cb055e0b7414d804d0d4a261c35986650d5a10b402a86bd135612ac11b811300ee03040cf813d1416137c2e982050a6901de06582af009a1a9401586bd135612ac11b89870d661ab4062882500ee137c516834b0a72100c1f9895280ef044c11b864909be14e202ac2dd1165013616e828510a20a0435d816f0ad6123422b88cb0285012602480ed0e2a19fc3a7877d0cb6075c065802b00aa1e5c092804d0dbe26ac25282ed130e00d41118843018e02c40ca81930076225403b8029087210f41e3841b06ca0c141d4846b0c820e642dd81b704d60512014c3f707da0f1401440778ba2174c32885b904d615fc22d899f03a501360b282850099015602480ed0e2a196c06f802b00ee1b7c02a89ab021a01441f5840f081a27b425e80cb095600ac4d58121022608dc216867f0e9e1df40eb842702da03044e0813d033e282c315863f0ba608140ba8535032e0c84197416d921a19fc3be83c910ce15942ab8561077a20943b283d907ae0c74191879f08f605d40b9891680ab1e943d9816d025e09641dc805100aa064203bc0ed0092196c06f8165050a293c13c83bb071e05f40a6808100ee071c02a805904a213dc3e040ed8092196c01582a50cd61c0438385ff041a1b1c07689870e1a0494495803510860526063822307f224340158125135628640ca803b112a02441e386410c7e18f418785bb0ba215fc20d84db0c2103b615280490196196c2ff820d0d8e037c076810d05d601a41f58703097a084c26f81488427243438387010cd628b42c380b9018215742b9813d0f760f1a106c165050a09e405689d502fa26940e7c033018903b60658049054a196c01580ed0d8e26ac0a4c7110b4a037c2138a1b11ae147c38188b1025e01a2076c02b02ca0a1413c80ad13aa05f44d1407f904a1d92024c02b00920b744fa80ed115e052403f86df0f2e18844c08125039a2a4203fc0cb05ba27d40768149092e22bc0e7812505ba075c03f41cf85ca23b43f4820d0b662a3c3c9859d09be24820a4c2dd01be08d4092821281db00ac3fe8125042603b456086fa81db04943a282dd019600ac156814907f219a437386ed01da1b1404084a50276073c4d580830012030c1b181070162282c0f3843d0c7e0c341d44213850a087c026c22f04f1012606f80cb059a01340eb80ab100e0b7445789f507761514139804901fe103c3af8007094a109c473859f09f6169455e800a8093032c16e842d01be00341728049045d013616682e505ba109c10983bb053227d4160859f039e00142d28009009a0202166c42d01be032c00682e5059a075c0558165050a293c16e8279015a0e3c061804985d60122173c80d09ed0b3614282dd1056109c160ca45053103f607e809501f1087e0c68a53055a04e2109c2df0532084c2d140cb8f520abc15682a50d7e1be438982dd043e032a15ec3eb14590aee1ed877a80eb0edc03a40778b4a109c50d816d11ae147c1dc89910d8204bc03b87f908a105b6321816c84130fdc54f41b18362082215ac86b08f213140a2424b876e02020d1c1530b710646206889713d901b600f80be80ab0d4c036402b801a00ac02a87ac80b70e9421e40558056015436080b703450156125802b05d20b9c15c82e505fa015427d805b0e2a196c15d82bd032216cc29d85410a3e145c131c7c100b202020c8c42d0f66098c24e86df018e14dc29a83690909016e015877d0cfe0ae400682e505160a64267821313020204041805b056a1e5c2d9851b03221e7c084856b091a0b3410182c0856b133c4c0821301be0eec20780ff04e609d406b828080ab00ac12582fd01be1df433f82e905720b942d184290602105c21387970b6614ac1a7843b056a1c5432d82bb057a272c3068055018e00ec01b885480ab1b7c26b805502ca293c040809503e50ad6174843b069e00ac3a782b9051611bc36f80c7007600dc1d4863f0bb2139421082b48603122424684a315621e7a17ec0df049600ac3a7877d0cfe0ba417382b90ff6167c2ce8797082e13ec0c887a5093a10e421d85bd0a6a) (q (ReplayFast.packedGroup 6 0x10c4fb41f7861a0f342b081f682f7093c3de416d8f2e05b4386817b05521ae2107c165098905b624b8725007a05ec35c824f0f2e05944418289015a1e140b68407041e0bec17982d30b5a203441d875c841f125c392803d049e0a240b2816d01021e5c0bd86b90f0a101c04c80950fda07cc0f584d3039222b43cc87e305a60bd406d854306a613da0e7c03d0582050c27a84f30fe505ee34c803d092e1c9406f8883015a26b40bd814b039e1f720bdc03d092e1c940b2888301be09bc4d640fd81fa12ea01ec699007a1c940068784807b0a0c3798797007a0a9c386403d807a083c379879710da061c15889ac807b083c0568785007a1e5c3ca86f307760a24276848d08ae0ac453a846b135a1d740a784b714c218140bd808087771bcc36b89e10f2d083e3ca86f30f2e13b410783bb149a1b5a1ddc20f05061e5c37984ed0f0a00f43ca83e910261d740a78888841f00f410783630306251c302420f8f2e1e5401e83bb0f3215a42b782830de613b43c286d702ae22b42eb82a705620fac3ae870d0d720d74180886d072a1ba410789dd010113460b0817f06c618120b4c17f02d1133e0c389f8832b0d941898195074d00f63c984cf0dae1bcc116879509561e5c273876d0e7e14d43c281570842278401e8a9308ca144c1f989ef0ca9133e26786b90f2e1bcc15387fd0e1a1c8439244cf8f2e0ac437944c5800a02fc43744c389b20c02260c183050e21dc25cc695081512d61a1859c8967055c483403d8956055c2718471061e08b4255853902ae19dc39f85690bae06640d0893708e215fc50e855b062222641d381050c82172c2dd8a03007912c60e4830089131224392449f88660a6a24dc2810fc2102a24bc7850913003434c4395830e0e544478280890f0b3c51f848585ee082c39a4483833a07640cf4481838a02ac518447f86ae07aa23ec107063624343dc447389be1e220efc37306fa017c0758357072207cc3da81c103be0202237c41d020a10e2236c68f089f003439e4447845a14d2222c5690175010e2398042858711cc161420d88e608320b4c77302d110ee2398932885321440b4442388e6229220dc81702d1102e427816887d311cc3bb43e58f0605a21ddc7d302d10ec62398892875f1f440b443ad943e05a21d4c81902d10e7628a8168873314040b44395898205a20c4c18902d105fe0bf8168830f061c0b44323864605a21c0c51d02d10dee29081688307060c0b44363896605a21b0c4b502d10d762588168831711cc0c5434f890e05a21a4c48102d10d1e24181688687146c0b4434188e614a2197c47309710c96239832486370fcc15f43158c320aca043c199010e0672184c00d06310c1e2fd851286030b3c14c42fd874a08e429c42ed87ee1752175c3f905d3137c516411187f60442073c0e7028509c6167827085cf05b4040423585a204b4377843304690b4617b82fb04c210ca166c25d14550b063778143038203a40f742bb8ae60fbc2c342a389ce23c214bc01b014909de2768157152509ce24280c8849b18cc2c7423b880e22aa11ac24d05e90446088843883a30e1417d416984760a0c3cf823503a2273414b86610dea05a445282a70e1d074611d8283046a01dc3cf81d1112609cc0c2829901021c3c13b86bb025a1b4c15386f484ef1e7c11a823b00ee0744449827684e7074411d823500ee224c3cf827304ef0aa414c870e84e708ec141840b04f1074611d8283046a01dc3cf882b03021984139840b017a007c02182a90e1d010e040838505e604cc415882105320e7406d804303a20d4c15d82e703e509ce437823a846b08ec11a82730db221bc11d879f0f3a0b5c3d082cf0e1e15d441982b90546231413b42a384760b3c38782a90f3d09de11d82730db20e1411a869505061aec205824902fa069c0d28047057616ac25c4273846a1e7c3ce823b05ae1e84167870f0aea20cc34a82b90d361e1c14187710e8619e4252810710e60aa456386bb04f204b4056840b00d2260c09d83eb121a065c3dc42358f3e1e7411d82d70f420b3c38785750d2a020c41982b90d361e1c3b887430cf2053c13b82a30db21294083858f05522b1c23286bb025a01a41f588ad121a065c15384df044608d437a82730f210a8e0b081690cc108ee11d8786852f05ac0b1866084e704c413981e983d203fa139c13104e60b3c34a8059072509ce1418357116909c6143882a84df05f40a64251828603ea11dc727001a1a6a0fbc4df093e11a20a2c1450e5a1c8c1fc866d0e3e1c6434588c90aba15c42b98a2d121a0f1c05c84a504dd0516396814509da1b920a2c72d0e460fe4336871f0e320514257868b020e16044868222828b1cb426f872d09b607dc275814483ef1294391815906221a2c0b8c0b9107d051611d858903ae1c8c39680df0cda1c7c38c868b07f2129448681e708c2119c117814502e209040d081f7075224ec31e894d0ba203044d941f7887a045412841718c0e182c2e8862d022a26c20a2c3f9045e2434039817103ee07e40ce82510752190431f85bb0bb2051413582b284a310dc21e80c1129a108a0b8c22f121a06640d081710f7216ec4a68641018226c211dc72d0e460fe4336871f0e321cbc2b4856f0d1624342528107158e065c26f822303ce119c117823508ca163c0fd8270846b0fe42c98915022a) (ReplayFast.packedGroup 6 0x32e03084a507f2219c0cb8ac708f901ce05581bb05e61a5402c81eb038e075202ac7090d69000e05e8041038619bc0b180030d9209d4396872b028a02b402a85570ad215ac1e5872f061a0cc40f0871c80ab0184056868b06361294083866d0e3202ac37f8575027625d402a807303ea032c0b7818708ae0f8440a84790396142c18182b6819704ec38c868b0cda037c05682e301020cc409780c5018600ec095871d0bd20f0c1da85bb081e0fac486405580c202b434580df0cda02ac37f89750aea01540a682e3035e06fc0408331025e0314061803b0bca1c7408083c3076a1594502840e80ab02ac0a581850102016409781f109a60af403440038386010400184d3017a19bc0b1872d09be1f6c0f981ed00b20152001c1c3008202f433780ad0e5a1cac0b480ab0dfe15d40c6813b0e3219b424e800302d214ac055816302fe22f40a681bf050a020412180cb04c6016404c81d589ee0d4c1be885682d302ac37f872d0aea1cac0c6872902d2106c09d87190cda07520b4c0ab0dfe15d4395818d02761c64336816903ab1234001c4570ad6204c51483e1002e000a0e1c041001a1a8400680bd0d1e02ac0ea40418d0e0034372400b85ae01840e1848d00ee05bc0be8289149e15ac16683f912d60bac22b8197010211ec0058a5100820cbc193831f0c562aac18d8a2d079e0dbc30842eb85120e7c55582ea859b01840e1848d00ee05bc0be8289149e15ac3a787a5010228dc22b839f0d9a13f423d8aab008225341978327063e18ac176861083870a2416641a9876a04cc01e406b850a05840be882b0d2a0e1402381a480c301843bc856b00d501863bc8061071a1dd2030c7790ed20e241c3806103521d5a030c0610ed21df40e183b280c30184221844d0ead0186225806106ba110c3ab406180c20c5c00e83c306460cf20f0c32307860f5a030c0610ef21da41bb83790a8e15441c081e10eae0f0c1ec887b07d111362258337876605b61ae80f386460f0c19b406181e6112c0b681e900c1112e3b481c30ef903ce3bc877d0ed2154c2b4878101e60fe42c3816d0b4e137c3ba40f38ef215a43c0876903d203ca221c77903c21da2030c0610f010ea61ae83a880d71234035438d8efa0e341c384df093a14ca035c45700d511061d98550887f0a8409985f3085b1a5417a42b5826602042f983810a9d000600082b4843f125410f41d1850e0742044c445011110ae21685ac884f10b42d843db885a0f6a09ac42d026910462168410884b10b42d94137885a04da20ac42d0855104e2168412807b114c01e440f889a00f2206c45100790fa6225803c87b3115401e4133826600f21e6c40d00790f0e1ec803c87730ee401e43b5876a00f21d9c3b300790eb6220803c871710fc01e4347884a00f2198c42700790a4e207803c849b169401e412f825e00f2111c5ab00790836221803c83d316a401e4131826200f20f2c323068d07861c483870353128c0d441cf895e00ec19841c387160e1c1fc843683530c3419640f381e61c7a0b6c6930e3e00343b440f3801a1a4a035c389071a11da02ac1bf010100f63c284890f2e1e1401e86b9080e03cc3c982e9016e1a6201ec16d0e1a00f402a806b02da1c3401e81a90f320b4c45f86e900be015423f81c1039205240f081c30e9a22720a4c6ef06ae297202ac16d0e1a06a43cc803d05a622fc374805503ca1d1202ac03d004a0d5c02f82c101fe01540ef8148838700f402f80ff04a2006406c808111821fa20d4c1c301e61e4c3c281a90799070e3c280f30f2616242d6816d0e1a00f40d487ef0e4905b63c280f30f26070c3cc81a90e4a1e5c145816d0dae00f43ca85ad05521ae426f88ad07d60a0c384806883871e540e187970aea03cc3c9878502da1b5c4cc856b09561db439f867709be115c55483e90afe161c1f08469019a0fcc2b38939052613f426441c3807a125c39280f30f261e5c2ba82d7099e01dc0c484df05521ae44d685870dde0fac0f440f38f2a070c38680f3049a1e1434c800d0e4a1ae4295879702da1b5c3b6873f0cee073c08686ef03ea08343cc8035018615a42ba8ac7094a02c44b88a0b03ce19541e283c3115a065c23085110ace0a342c74219806a20d40588222841b003439285a70759073e3c2803d0d3200343928257082a1e642d389de83871e1434c800d039d03ce3ca816d0dae13143cc87850d3200340e78725049a1ae420a86ef05aa12642b5803d04ae115c07984f303861464106821881e700f414186b90dde0b5426b805f01e609e40b186e889af00f454b8827050110563c28699001a1e5c0e7803d049a1c9412b86b902da1b5c03483eb082a22b4269828305e60b5413141cf807a093439282570d7202ac0e789ad09ae136407b80ff01b2104226cc03d015627fa0a4c03d01ee05243f944d7807a02ac27a89c3105113163c28699007a0934006872504ae1ae42d3876b001a0f361418724849b1e5c01e82a9055e1c343928257049a1e6416985a705060bd2126c7970f2a1e14203856f0ad209342c387950f2e05b436b8499080e1db439f86770d3202dc1e7836f07770f242b0831b079e065c186847d0c2209fe0b9862b105d09363cb87950ad215bc3c284070a561cfc56381970d3202dc18d881d0fca0424039824c84df060c0c0824f04fe02fc0b3801f03d6))) (q (ReplayFast.packedGroup 6 0x1bdc13c80ad09be0aa435380bd092e28b43278a5907d601ac03486c4814701041dd82d70dfa0b3c371857b0df215a434a82b90de20bec2f980a30dee164420b840d07d609e437d80ad05d10f4e24282f487771bc402086f90dce19a437d8279015a0a041e986a7017a1a1c327882b030e0614362856b0932108c37786e300d215d41f58ac707750f4e02086fb01be0a0426182a90dc50d86246815f83060d840af439186de0da41994375811e08f203ec18300f90dae0f481cc8653115c28189eb08d20ca4299404180821bc20f2c18706ba07921a7c24d09690d1610d8758841f020c34a41ab890e21b203dc18f0a6900163d4807b0e261b74015800502fa0dac107407b8dba00ac14384c7000a06040d5807b059e1d64179836b012a010a107c2a9104621ba03ac69505e201d20d2c2f305ea10ac0f84093882a0f5a002c36b00561b7414381ab034a001413c8909108d001601586dd0356001414381a50f52069c035886d00961c4c04c8093041e0a9c37c420f850e083c44d81f30a8601ca0d5c6dd070a00ae395802b0d3d01ee34f807b00561caa0afc2870d2a0e140d5407b8dba0d1403d86f90286027638982a70f5101ee14384b90a56093c143818300f6212c14082d70d5e1fdc0af88bd0132024c04e8525069e0f541e981f30ede13dc215837d081d0d1636e87a306c6060c14288a2863b0edc40542c1863a11ea137c2230f45095616e89f4828b05143554251832e22b404684df09d6164a0f1c68b05121a12046c08d0871077e25f8510811b023421b419f833e120c12041d1850e09740e8822305e9074611181d082931a9410782891106059432f824f003209bc0d240c5851601a2042c0c3010a03120a1c287030621b2073c1970afe161c2ad846910060c3c1c4406384aa015c0f940258962077c1ab814301ce009453180d904a2016424f40258156018c32e8025072200640f981c106ea0294040414383be02ac1a2814301d205240b5865c83bf077c1be874d14c5077e0ef835709b1077e16781df053a078c16041df81b2077c53142c186ae0b0427241df8156077c32e44e5815603dc012865c89b302ac4da81f289af05644874213806e084a205c6a308161316006878e88170a14397840b0f1e092439087ad0e2e15d426b827901ea20ac0be84c705de0bc40d2809310b6232411180730989135e397840b0e421c5c3d681650989102e39787ad145e0a14167840b04e20a040c087b10cba010c00f8278898f1a544488080898b0a9c37e4497893a137c514448b8446160a244ca83152511f627784dd08f911fe251830d08d229d423889430ac2116c00980b3078e170c1fa8405039511f60aa838887b304bc040423587d601a204fc28307b1017602e86f10f1a027c1568722813f0174378809f0f1a0a0c15882a70d6e08d43854453871a10f2105c14f00c9027e229870b00ba11f41678283147e0bdc04f838504ca082c140447d8e46017422686f088ab18bc1c2813305f5074634a813303a1065624e819486570a241c282f4832b138c0ab822d034211c429c8a1d00220cac0ca445380ba1bc4153878c88a30594142818306c6094c0d3444f82660d5c31782f4842307cc0f680950421017602e878c86a70a94385414186a60d7c27b405d80ba1c2c154805d0e161adc0a0805585060152222c3231119017602e83590e450fa61e183e886b30b3c141835705e9017602e878f06b21e3423988ad07d60abc1bbc0fd0d6d0d663c6805d0f1e15bc15786b7015603f41f5858709a6221c39e405d90fa0ddc198878f06b21e3420b872300ba21a4222887286ef1e341ac84170e461a5c09282af08721adc1f580fc86b3017441041f18266020202ec05d03e20d64167872286b31e3420b878f03e215bc2228a3883e30f9c20a878d14ce02041ac87230f1e0c6415786b703e203f21acc35702660be202eca570b320172148c4df0b0e156c1ac405d917e01740b5873c80bb0a6c1f38299039223dc0e0808100ba22fc06d873d01fa0a442278377114d113e07e837d0e7a05ac0f9444d855a1e32225c4ed1025110e2f982f4888313ec34a83b90a990f662f98a3e86f312dc22041cd8662167a07ec0ab052203f41ec873d02d6017c0e6844303e607ac1bc81c10ea2026404044438ce6299c39a41cd91ee1c6c457867303d501260e68049110d0f66055886101fd03f606c80fc83e30a4c1e681f0867b0e042a540f382620a8200ec3b306ba0f0c19182b501e60f6419e888b00390ad611182b488370c4c204c629035d00fe2e4803e85db183c18941f191ee0fac055871b14ca113c078816b03e21e6c26988ad0f1d08662dd818a810b0214176406180c208621ddc06107750e7e0308964836f01840db438d80c224ea014c06100510006030800083cf01840f3438980c21ee21c3c0610915046e030811a860b018418242c980c20b22066c061019908f6030823c869b01844df432f80c2176a18bc06113f50c0e030891c85db01842f242eb80c21f52171c06112710b360308408857b01844f742b780c2131a13ac0610699098e03085b683c301842df41d580c218420e5c0610c75070e03085c4837701842e9407980c201e20d7c0610c69062e03085c0828f051c0c5417f92361bda0b4c1330d2904ae0b780768013242c003c009000e11b2080c3b50671) (q (ReplayFast.packedGroup 6 0x70418d813b121a0daa120c72900360a0c13c81630725087614184cf072506c600687290506010c36d82b1054e1af438884a5059e21b40ab816f03120d140cc40cb80861b6c4f080ca819f119410e817503be06c2065c01b019e032a0f5c2cf0845032e3c4800d0e520a0c00d80430db615ac24c81eb102613ac26d810708ae1d1c555831b12ea075430480cb02e611e40cc84650481032e3c4800d0e520a0c555831b04f2010c36d87470cf6032c1c481c1121907ae02186db09321e2400687290506041c3a3867b029e054c5558279019605942338a2d03831e24006872900861b6c1f584070d7a171c09880ab00d1059603a83ca80e700ec2414043808607040f581430e51010e34e8165038201cc1448a51059e09e405f8a3d003e010a124c7f10035070638880730d7a0aa43d240738d3a01cc0b2c1c10e5101ce195807308560922039c1310e420b941428711076e006c3ed888302ca01cc2e343b7854e1e92195c69d0f12003439482d7050a1a743c4800d0e520cac3d1800b085107ae34e81c1801a1e22070c1c1003503560f5801a802b0ef420c85790ad21634283897908de0d9c4a681f7011a10e40c585df002a038405385bb0e6e03521d2c577134d0dde1bb801a8737122c00d407980f2284a0e1c1c30c8d0cae0f4845506550c6618c868a856b0ecc1ae82b487330c3c4408ac6859b0f7c16641fd8a7207f4299435b8ad6216210fc4950a060e841cd8127043e16342ad857708ee07543e4421f892a140c1d083a507361074197845d122a09a410f427b879a09ea19ac7f10b1607cc0f686af03820cd21a8c35106b610421c9c5c7122109ee13d89ec86ff139c29a437587fa265a0bfc1e902fd0d9e538808d037509462b483f901461064538825086c3117c0b98a24867f1ad400d40b9817202c4182431d894e0c340838075078d0c4e05884030609095e12b801a827f04fc0ae42ef811a29c42c940e78b0e15cc07342c187f2243415d80e68523051c1fc80b7057e0986117838c82db0ecc2388813061605b2118c1cb0276170a0edc457061a0c3c06641498d8206340a482a70035049e20c897a822f045c09381ba83b3076c0ec881283ef0fb41e341df840e2ada0e6c233102106be11684e30a7106a60a1870a834b25341c4417f87860cc40e681a90c5d051e200885c80b7049c02d400f801e08c2052c313002a004406440a3832e161c27581ca812715c42b981ae80eb15841df80418bba079a010c53506ea14ca00dc0410506006c37586f90946008400d86eb0146053c378804100ea1b140e886f70df60c3454640758df201d437e856901260ae402082cf0dc615ec00d86eb0b1e1a1c01082d503e2028c0a7806904ce0fac10d82fb04461bec37b852d1159024e343802100361bac051814f00820eec37b86fb014a024c17940a58de2006c3758021008204c435380b7080e07da049c21b070a12b4362407580820b5c01081e9008f0f4c03b4033895e26ea010c0a300361bac0a786f10cd2008436280290d0d008611380a28037006c0d280a3029e1bc44e6864f00420c8c1d786c50502062404086fb07f20a4437b835d0639008637c856b00360c9c051814f00820b94010818d09320a040b781470332021c0fa8457102611e423d852d06ce0c7a010c1390145006e02086870d2a1bc400d810d025a0e6200dc041034a006c16b86fd059e1b8c2bd86950572028c17d809304c205fa00dc04105e20b5c37e82cf0dc615ec37c81a50ad21a5415c80a30036024c48d86f7076e00841b08075008e12dc43b845700460cec0b782c08043010416786f90d0e0bbc17886950d8a008403480a50c6e00cc49a839281271a1c02082d70dfa0b3c371857b0df215a434a80830572053c37886e70cd2057c362806907d6163c2c88949121a1064252810708ca062c03c81bb0b76196415e81df0afd006e02082f105ae0b3c0d286f90036057c04986c480370104178801b05de0b5c37e82cf0dc615ec34a82b9034a246c37b83b7014a008425b8023067d0086051802100820b5c37e82cf0dc61bc437d83f90d0e15ec37c86e70cd21b14034849906fe193c208813b07ba2434563810706d7065c1c4401b80821a1c16b86fd059e1b8c2bd86f9034a15a434a80830572028c0a786f10dce19a400d80470d8a024c034849907d6193c09d858f1292243408385bb08ca062a049c32300d2111404941a58146053c02081a505720b5c16786fd0dc615ec1b582230df61bdc48d83d502be0fac14886c486d701040d28695078606a420b804105ae1bf416786e30af61be42b48a38834b01040d2836b0df906961e18041082a088c05186f90df61bdc2b78589029e010403b813902de12ac0cc8a9d043606240d244158d0e1bc402082f7021a04c41cc43d58df2010415c82d705aa0b3c37e81f10dc601a42bd86c502be07440bf43bb8446110a1ccc22b0d4d028e1dd80a300820b3c3718695025a1a9c15486fa814701041dd82d70dfa0b3c371857b0df215a434a808305721bc4373866901460e6417d85f30dee16442c789490832296c37d439980820eec16b86fd059e1b8c2bd86f90ad21a5404182b90de21b9c334842b0df60fe413c80ad11920aa426d84eb0d4e16442c783cf017a245427d8a590c9e143c1cc40a380820eec16786e30df21bc405182230df6) (ReplayFast.packedGroup 6 0x154012842b0e2e04c42ba82350b0d02263a9815709da108413b82b108e20a9c1fc840307e6002c18687170262075404482cf10da0bcc31f87a702de086c29c80e7833628741d340e582ae1294271822d102614d404fc4e302ae040c23284210afe0c1c0bc408f89be101c073400b80161ada044c22305a20eea039c46b08d2056c0aa85b480c315a44b7400b8d82018435f852b00e60224355849d0ade137c2c3828301ea0fcc1f5800b0d52052435280e50ad225bc4cc86ad0cca1a0c034898b021a09cc467400b80160184295807301121b04356828b032615bc4cc84df1152161c15983f30c32189c0f0894309fe252c1868533011e0e9a039c6c3013e1b0435f80730d5215d4093858707d6002c07281e902921a940348283089d049e36084df00c10396360899d00c101ce00586c100c2064c54080e100e60fe414184df150d01ce0f481f106ae1f3a005c6c1054e1aa4341800d0d56049c00580e50d85002e36086bf00c20a9c3548683001a1aac0c98175024e139c00586ad0cca15bc2b488ad13320fcc0a1886d0d4a05bc151861f042601cc1d384ff04c618f20c9c061093a1afa0bac683001a0a0c35540e585a607a407241278d820184341800d0d56139c1fc88c9145a02b414186bf00c209e40a7849d0c6103d605683c504f2053c54640f3893a21245428a7480c3027c03086a50d7a097400583630306130414386b1034e07440a786bf0d820fe454c40618d7e129404f86bd0d82002c356866501e603d4092810d02660ad4341862f0d621b0c2b78060824b088c15040f58be6088c00580f50d620ad417c40f58d7e088c25286c10d5a199407a82f9021a018434140f58d82002c2b785750d861aa4169834e81e71afc25286c107f209dc35f809f01ea1b041fc82e50d7a1ab433280f30d8615bc2b4846f04a21874159828b0d820fe40cb86bf0732104c25286ad0cca1a0c0348107121a04342e1843d1372098207ac6c107f21ab4332831d0d0503ce36083f900161ab433283e50d060c7435840c18afa1ce2005c00b013d02fe10e837880170a0c005406d856618740e5400b817e1aa4167806d0d82002c2b7886d02de23241dd8a3b0d7902fe35f806d0d82002c2b7856b0cca123422b83e108d2161c563831107820fcc2b382e3051a20c2036c6c100da137c35e406d89a61b04276806d04f205ac53e406d817e095c03681f280171a0c14186bf0d86030436086ad0cca002c16b89f90d4a12641e985a70d7a137c16040c1850607a416b83d313f1000622b88030e6e25c42bf826b02e6054c1de883f06de236c00084f104ea194a026c48d0ad6140c51d821f024e05d44d788050472064c26a84e1069a0134175409f88ee1aaa03cc3a30066099c0fc8078806b00d420586e0806b00d404f81250e5e1eac3d6810d094a03042a985550a620a0c12b80f481831eac3d6809f006a045409181250e5e047436184a50ea61a040798573057613b401287170f1e0c6c16580c112e2119c0ce8a0b034207e40dd40f3894a1d4c34080f309da0d52079c72f0ea61a0401287170aea1e3c1fc8107121a2b1c0cb80a30b8606d44ec409f8f5a131439780f30446027c5174163859e006a079c22301e500d63d68163006a08ac1fe843d06d20d942c3855d078e1e3a0b1c78f04561eb41fc8196806b14ac3d5822b08161b843a9868102c61e3c01a87ad07f210f4486838904c30fe4252831d02a609820b1c35f0f5a1e3c006831b0e5e02b4141827902c605ac32e435f86be13b43d6435f84561eb420586e10f5612943a9868106ab0b043c7422b8f1e00343978223045603cc36142d1886604cc16842d58d4200343c641c78d2200343ad40f58f5a0bcc16a8695059e1c5c15486c30f1e0fe4153858700b2134c19581ef06aa0d7c0e3841101ea03fa23cc0430db50a4622e839301e20edc14843c9894a0c340f340b3877e02cc1e44477801a1a0a05fc16b017d076e18881da82e30c440b840038552000c355401b8bc6006a19ac3350035113e227801a804b009400d40fd81fa006a02ac05500350126024801a80c7018c00d435986b2006a228c45100350846108801a88bf120400d42438486006a0bdc17b00350b9e173801a83af22f400d409183ae024222eca650035035e0eb80d688ab162c00d40ab8156006a222c8830035059e0b3801a88872a5c00d4437917e006a211c8cd0035097e0eb825e882b1b4c00d43df83ae276a1eec71b00350d5e1ab801a87ab22dc00d43b78c1a006a1c9c8af00350dae3f6801a868b1f7400d405980b2006a02bc057003506fe0df801a84b3096400d4247848e006a122c245003507260e4801a838f071c00d405f80be006a0e2c1c50035093e127801a84cb075c132432b8f82006a0f7c1ef003507b60f6801a83e707cc00d42918f6a006a129c4f30035090627a801a82c7058c00d416b82d6006a10ec2530035070606587a2836305fc5428a7282ff0fe44508a7281971a7406587a482cb00dc4f340cb80861b6c3c4800d0e520a0c06581b1003612943a3867b020e070435e80b7080e059418e8761043a20f40bf421d861e101c006872900861b6c3a387a7055222b40cb871108ce0b3c43682910da606240f841c180861b6c3c4800d0e52032c0d8801b094a041c3a3867b00aa08743d3842b0ade2b1c12080ad0b8e)))) (q (q (ReplayFast.packedGroup 6 0x95420640d5805609ac00680070a56089c14281810486020409b825500b2173c0f980d5017a0504266868f10120a7c14980dd01f50936158872c805700ac00382850122068406b415b861a128c27682cb0bae29dc23a846902b60c4a015c02b0e5906060c08280817f0c342a44055893a137c02a402b84d600ac2038007017e094416f8042817f09ac015800705c21ca4173871d076602fc1af82530482242c12683e885cf101c186868b016e0f3a170c26b0056101c16fc68b031f02dc174415d800609aa05cc49d09be125c05c8468828b0c3425184750596100c009402b84d6001c001c5cf026a000c14f86fe800f001c015403d86ba0d22003c03d04d600343db8006826f00343db403d8e5a001c345826b080e02dc174872904a2068438c866d063a1c741e182e90e521c64336831d0e3a0ecc45c803c800f001c015c1130d09001e0158007055a1a8404fc00d04d500ae396802b000e027c276826b149a0b8c09b83a90e3904de27681570bad027e0a28729094a055c1bf84ed013d00ae39582d50e560ab4003c02b04d600340d382a50d12015c02c812f000e0a7c07f80bd08d9001e00681a7054a1a241a3829301fa001a015c02b0e5a05741288137025e0204183818e826f04dc16f418f83420b84197413784a20d1c149800905fe04da0aec02b0e5209ac26f868b0e3219b4252806d07d6057416f812f01020b840c78331075a00920c7c4a509f60c2429a856b031e28da16fc069053e0d3402b415d894a137c03683f307d615fc15a8107129e072c1c4861d05660a2c034810d1405004e18684a314ee11c423489430026116c13185ef02b901062b083bf10060102036ca070b0e065c18785730aea01b2122c287059e0df451e81f083d307a4122425b810204b412d82f2838b04b4173405785be0202005c05901fe002c06c841107aa015c0e2835086fb093c511435389a60caa0afc2b9124e057a19fc2d3066109160d0835282d30cfc0b4824486e715bc1f7841905dd02164c4808486af124c281837e869f057c214404785ae011a17bc33f025a0d5c2164299825a0202122c2f505ee09140f8428185c20a0206bc0ab067a0a6406b828085bf0b7c1cc42ef88de0bba18fc4af069d0a5e18f835a80af015c1be8373052e07ca1cdc95f04f10e6607082988727016402f843307250d961b28290872710dc366437b8d9a05860b085ec86f308a4024872c86bf0d7c26983eb11590dde1af84d307d60ddc456878c86ef0d7c26983eb04520dba1afc37706bd0dbe18c800d06dd0dde11484cb0a760df426983eb00120f8c1a383770e5a22b419c80ab05521bfa1bbc2af05a90dbe456872c86cf07c41cd4363806a0bea16cc2d901010d8625b83b304461f5a1afc251026d0d56252827686a70b5c19c434f861a055c41f4261861a1cac26f84a30e3219b416584690ac20e1c34540fb80b203ea0b6c72b0e3219b4252815702061ca439684ed0bae05b438e410382ae12942b48165020e138c483822d020606bc318857f04c20e9c44c8641020a280c2dd43038ad2252425284e3045a25bc00a8302869b04d402c80fe83f304bc0fc42c381560cf41618298853f071422f80d9053d0cf60558024826f068419e4135817a19ba027c877009d037e06f813481ef037c09b40db81be036a005c0f7001503ee07d800a81f303e4005412f825e002a149c29300150d1e1e6800a80b30164005405f80be002a05ec0bd001504b6096800a81b3036400540eb81d6002a078c0f1001503a6074800a8687162421543418b120d02012c5a300490cf62cd80248673167c01243318b3a0092197c5a1004907a60f4802485bf0b7c01242d985b20092170c2e100490c261bd802485a70b4c01242d785ae0092183c51f00490bfe28b802485c70d0c01242dd8b4e0092168c46f06cd03362b080cc801f12ac0074085927e0212166c64d065d0b162558446856b100c1cc42a189522192148c2ff083506be25081ae84f715b41b041f7877a07da01fc011007d09ce2b7858e846b089c11a41ab850606aa108c673042103be02180ee80930c24024426b80921c8a12ac3d9001509361a3802481fb03f401241df8af615a423282c50b1d011e141804680931134024409f9026027a07ec2dd072501263c6804906a601741728425049a0a640ef89f507ba0a4c07e424d849a02ae16e80248093093401282af00160a9438580ab04aa012439e424d889a0b943c680bb0b1201742d7852b084e09341a9426788620b32130c36506d211c2126c0cb00ba0934012878d0ade09842698587055e0fac1bb42618196098400582af0f19098607e83cd05260a440034251849a009200ac3ed002908d612780d484570c8c19c40ff81fe002a00ec223003908a61418223087d087e25284a70ec507e61db833d010105260a4800a83bf0abc00541b5868a093c41380d4834f0b5439641a1866200920cdc281031202020c9c15b08f905fe22c84dd08d505d605b883a8227044c364414981be09ea0a2c22907be1ca2098c72b028a1b22093c0bb0e55023e04786850227003436a408f85061b22010c1df0212008203ac3f902fe0f1c0ac8074804b044c012872e811302cc04740358262002a012c7ab08161b843c780250f4e00d435140258f5a0a0c25280890a56137c012800b00ab101c54340258f5a) (q (ReplayFast.packedGroup 6 0x1e34023802907f600944b580930089011e01482b10d41011605b811d157d010e4a68230805300a4021804500aa015c0358047004a112c003856f09da15a4550873b0daa22b41f783fd084211c40ea8263103a18ac3128267085e0c840e780a480d7009405e86d50e7a055c22582a70e160a0c0c3886c80af0114021805711f221ba02bc045008600a405e873d054e09c4385405580861a5a022c26b0087001c46c80298f1a069c0228047008a001c0d380430cfe1a840128569050609e452986df00521d9402a857b0e2a0c04436839d04bd01561ae83950d9a0c8c1d4880b0702092a022c1a700860094056838f09a21b7c18f81e50ec9010e0d380450086011e0a78157011e09e2021c0450e9e009424680070ad2115c350864d034e05c4141827914a6010a022c74f004a1234003856908ae1a8432681a7015a0e3c4a6804502ae1b7c0358765091e297c1df8192808b0e3c01280070ad212343a784570c9a05c44928765050601ac021c1eb0dbe1c540b2857b02a2252406783e1043100ce18c8006804b1e2c00388d90f51004628484c880170fdc2778010800f001c0058025008a011c02a84a50066100408e80b50086137c06b8088808701cc0e04033808a001c02a8047094a0094005804305ca025426f809900ae129426f82bb05ae0a0c03b848904f205bc1fe814f09ae04f44a780330521015e17284a509be026453480ad017a24fc39e829f0e162094061811500ad02661fc8098812b027402ac047008a009400380550942137c33e874b05821e2a03ec45504f1015600580730f45011e0058025000a011c047807308f2015436a807d05521c2a023c0070016009404780050086011c077847909be2a2436a8445017a02ac39e408f8512023a023c2dd008e027c047404580160094003869f014e0254346866300e61a740228696812b009400380430d3e002c17281e301420b7404a8684814f001c012804300160b9405380cd02421a3426f869f094a01b434b40cd801601cc34e40c7861a01d2053c007004a010c34f800b05ca078c02380a181de11e426f8a890d2d0266534806c8113213407b407d8286208416183e701b5015e24e84df0aea161c1ba82fd057615fc160805702b2022403e8225069614d41c48201040e09b414a80a701850226091843503fa01f617581bb05da250a02bc4df093a0aec07580fd129e048c0fe82ea808f0b7412b8056808b10042528088804b010c0058007004a1a84022811d018602dc3c640458f1a0b5c03b804705060b743d2839b0f5212940b784d7031a1d3c33f80ad071e082441280c302760a7c0c380cd021a281406940258086002c00386df0512093c22280ad0f1a1a84063809505ba21043b282d700d601f41be81810fbe1b34185804502ce037c21d80a100490256113824f051205ec17d82d305b2084404a8099046a13340da40c78dbe010c005844505120e3c055c2d71055010e02180c701ca02aa063c043000e1ea405584a1018e1e2a012c3d10049031e1fc82768087010c04ec0cb00e6002a021c7a30086002c16e82e3067e0272055c00b000e001405586df09da01cc07780c681fb2a4c21a80ea8157010c005807d85ae01f2021c00b0156010c0ab8073089606b43d240438156002c003807308f2010c158803f8cfe1a843a7803f10821e32021c0070156002c039847909c6123405982a70086031e0478a890da9010e1448a8900861c2a059c4e30dbe0a24409814f10de0e3c3c680f300d61d92055c00513c21ea204fc289070a015a039c2dd008d015e17a82fb025a0b62021c2d3050e28f412d400f87f602dc05981a48017010c007824d001500fe22b849d09c60474409815508d20ffc0e6805700e600fc063405783b624a2021c00f0556002a007c00b0086003c0058091050a02ac4158941026a09e2021c2ad05a9004e18681f708ea0fdc0094039893a0c341d081f705420cb401c832111de18541cf81fc80230c3c23a400b8022027c3508011001e001c07e800b09a6089c021821d054a0abc34481f300b2015a005c69f04d60fe4021818d0d1a0ad40a282a50576065c34482af00ae002c041810d08a503f6003800f0d3e127426f826b07f20a1454340118e5a1a2c003800f031a09ac07e815d023a02dc008410980ca1c72008c3f901922ad40088a7281fb0fe40c784df0e56127438c806c812712940ab80b7107e0c3c1fd8837023a04644a6817f08a5003e0078113034e003c04f809281ef0aec21e819706ca281a075c2bb152611c423583fd08b210240524093801e001c38c813104d6016e200811d087a065c05b883701ae0ad418d81190719003e342868b00b6001c0d3810d04d60fe4156869f001e12940e0896b054a10f421c8397082e03dc331868900ae0a7c03a80ab067a03f414d805906160ce429d80eb01b20e0c3fa405b8d0a1a2c1358007034e003c15682a503821a24157800b80ae0a7c12c8abb0015003e11b84a107f2179c26f869f056a09f44b5819711920aec02d8535012607542e5800f040a0bac08b8439021226aa077c49d01dd037646e80fa81af101c0c740d5806a0be2003c1e9000d00ae06e814103e5001e015826b000e03540d08285001a1a8406b82a70d110356015826b001a001c0d086a101aa010c1288227050a06044068081038e0ee405f83eb080e) (ReplayFast.packedGroup 6 0x1a541da80dd0786103a00ec00b049e089c1be869500b200ac07d4017800e012400e856f0016006424e84df115a0fcc201801705660a0c07980f500461a14331869100420d3a011c0070ad225bc2b780190092021200bca690016001c30b86190be2078422c894f128613fc2648017027d00760058019006a1b7c1278033088a0a2411382f3019602b41c78055042a0a7c34a817d0eca01640eb835314ed006600c802300ba1e341118789000e11cc00e8029115a0fac0058283004a00ea00ec0190f1a008c00586d505520914385401980460074023801880771054099819a804b0b3c17880688033008c00c801d8452032a00cc0250d4202dc011801d10ce0f3c18582830016001c1e180ed02d20c8c1cd89d107ae00641c583d0803b008c00e82830075007620283f5000e009419386a1016e007425288e1023224fc083804a80770fac00386a1016e007425288e1020e008c00584d502d200ec20a840507ea02dc08c893f03e204cc0fa819b05d609ec01f403b859e0bc402840258d4202dc00e84a511c2046449f81070eca0c3401d8919107629dc52f83330722054c01283bf0755009635080b7003a1294470893f020e0fd43b2891908fe054c18b401d80a6013c011800b000e012400e868503c6011c032401d80a60c9c0278407000e008c00580b7115a134c26f84db09d611e44b5831b04ae088c1d981d50a9a0074315802480a7013c2038023000e002c45684d309be11e411180530d0a05d436740558016001c02a86de80af08a423c404f8046002c02786df00ae0a24032c47907760d9c10b836080af001c027802300161b7c1448055848a1c540af849a80a7089c127828902f6084417d404f8eca1a8405b8023001624fc470847f09a61b7c222824f02ce2742025c57f007e27f42998535074e08940e140478476001a022c31b0712075413f4023800e0124011872c807f02dc2b4810f047e280c1d283888047002c0038049063200fc364822704d6101c1b782a909a6137c37f84790fb60b9c0f981ed0e3a008c07081c9076612dc19b83410a9500fe1358407000e02dc024866d0e3215a425280d7115a070426d84eb020e0c7448682bf079e1c7418281d507120c2c3158853066d00a625280070a06204c03d8a3a804f03fc02f866e8043001c2b4849d09be15bc00584570a06291c0108956804b13ec14b401f802611e4002800b004a00a4047803f0d9e011419181e506ba095c09c865704f20064013801f067607cc29e83a8808b199c36583f9000e15bc2b48457091a232426d84eb06e60bbc20e826906b611ec287816f05d6083c03b403f89460c340d840298016009400983f9005220ec05684448053001c002801307f215bc23c8569001600a4338873107b6114419288c909b613ac45d82ee8053002c1138064804b004c1fc800708f2012400586c9044e009414280be804b002c113800700920422009c78d000a001c02486df00161f6c01283270e5a1a840098841088a089c269838f017a07cc0f6814b00b2012c1a2402580161f6c23c872d0eca12dc222828906d600641bd40138946002c5348012801b28f414c837c801700fc0ab800b001a001c012852b01de138c02980450d2e290c0144045801a138c012852b01de001c01f8a69045a055c0ca8045033100a6003800d0a56138c01280ef0016014c01f802905460d540ab836d0afe29a40d6822d0d2e0fcc15e85f50c7e05e4073403f800e002c006802509c6013c01f88ad0daa199c18683f3080602e4342403f808e0a24027800b001a009427182a7007e03cc0d4404f800e003429584e3004a002c029804700aa1b5434280570cce22b420183f301720c2c02782a70d8e0ac401a86cf07860c8c43682cf03120bcc040809b0201015e141804680ab0a24003800d0a56138c005805300ae0ac401a82a700aa050c38240578512002c1588035069e0156003800b0ade0034012891b05720bcc10d835680a715bc464834300b9011e023800b001a001c135804904c1011e023800700921c741d7804f800e002c012800d03b20d5a023c00b055a1b22005c00d0016011c0ab87e70d41011e005800d004a138c0d386df051203cc3c64029801a001c012852b01de00a201fc00d000e009429580ef09c60ca2005c00d000e009429580ef09c6002c01f8157045a1a840ca819914d201160178102807f1b7c0d3800b0eca0d3c3c68457000e003428180250a5603bc271881302aa28ec23485350a6608840bb830f04662552005c00d000e14ac01f867f0e9e0d0c005805c807f001c0248025001a1cb436f8765069e00fc05940298a0e0882005c00d045a055c00380250a5603bc271801500160c0c2bf842108e209d416281cd035e0c44301850713fa24540de811100a500960128763001a1e2c2598004804b009415887a8804b001c05d872b004a00d43d4800d0a5600140c681ad054e1c4c01481ab10da0b3c0c3818905e6208c1328097013609e41da80ff151608341154029800e02ec141872a801b07040148229001900ce111828904ba0d8a006c26b000e049c0238033008a0034336815b0e39011e1358029000e00cc006816d0226011c1428183009e0242023c033000e00a4006816d0226049c02284ed0416204a019c033005208a2022c7a9019600a41bc80068053009406580290562))) (q (q (ReplayFast.packedGroup 6 0xc0008613003d0006002867f000e00242b48003000a003c00984a50d42041c14180150e2a15ec4a4802908ae00041f085c3004208244a68913104a00640e540298006001400780130d421e94005802100fe0a0c0f2838f073500860028283001600aa00ac00b001e00143d282570012000c00984a5031a0b3c1c9886d05e604b40cd84570762110a007c007000a01243a7872d0042007c00380090006003c018806f0cce27ac1d780390ce1003e00f8007001215a4001849d0092005401483fb023a02dc49487df023e219c1ff8565062211bc01689fd0b1e0b2410181fb03fe252c29a800f08ce074a016c007001215a4001849d129225bc00a80210092002c11e894b05d500a600580210a560014001800706861b7c14382f68043001c00280490e5a0014014867f004100a6002874e804314ac01080050006002c003834306b21c52010c007001215a4001849d003e013400a810712de252401482bd0042054c18b83bf016209b417e80c104120ada014c5f5037600dc11c897c8043068c15e401f800a1a8200cc509059900263d4800580320634003804900060014098871900b60c62002c01900060fe400f896b000a016c001800707f20014154800b0042095c45684d30d12092414182cf05e6037c347816b00c5001600183f9000e00644b584a5115a13ac26d856f115201240028009005a00bc0338071033a067c233860903ee0752004c01900060fe4003856912d6129445684eb09b615bc45480490016031c004837305de08bc05189150c3a077c1594005800e000c1fc8569003225ac331856f1152129445684eb09b6031c03a846708de0014024800b0566077c2c98083010e1a5409540218006001c2b788a90195007e005802104ae000c003801f0ade0aa4389833509a62322010c69f000619f43a580190f462a5425082c0803f002c00f828305ed007e00180070686007c01040278d2a02040c28076803f006410f849103ca208c00f402180061a7c33e874b00320fe415a8107121a065c00f80ad0086208a00fc283001601f200dc41905a10066003856f000622a400f40178006001c0718a21083223441c6400580060fe400380490c32186c0f085eb083226e4046812880070014001878a800b005c003804900061cac00c8035001600141678021004609bc00d87a2804722ac00340218006002c0028019000e0124395803507d607740134005802e001400180070ade01243958229152a161a002c003000a005c00c800b000e0124001872b04521e8c1f58713005200840114029800e249c51d82b9025500861418035004200ea011c003000e012439582290f460fcc33e874b0d3e1d8c18684a10045009e07f80f900be036422f86ae804701041c34019802e0064003804900061cac203800b06b222ac137401980061c4c15480178f52000e00c800304d600d4003800b002e1e340238473115a0fac00ec29f0322008a00bc0170032000c1358035000e1e3403483eb00ba22b41118472802f000c36a801700160072011c0ff00be1cf200ec24504d5005e00186d5002e1e341358019006a001c01988ad07d6007200bc0030f1a09ac0e88472801312940ac846308ce01040f380a90795000e0038049004600640058017007e00f400188ad07d60a7c0134003800e000c02480230e3200fc01e8019002e0a2c01480cb0016134c14f802705260d1c004845d0cde03c41db816b03e5009e09a8026807b008c00380490032000c38c8017051600fc01480cb001604bc01e824104a6002406c84ba807b002c00c82550046001c02480030e32005c145803f0052032c12380e103de03a416d829c8053001c15a856f094a137c456857f07e600a200bc00700460c6400184a50ad2041c024866d0e32006437f857b007e0ad400b80cb007a01a41f58293068e161c0cb890d063a00240f3871d08c2119c0ef839d008a014444a83890b76159c146855f083e022c0c5403d8046001c0248017019600fc00184a5063215a437f87190cda006415a857b020e043412a81f500961c7402788ad0afe00f422b846907c20f142dd898b019200dc0c5403d83120e0401e404f8046001c02480030e3219b418c84a50ad2041c01f82b5021a012c38e801904aa07d400b80cb0dfe15ec00584d309b6013c22b83e103ce119c02883890b760ef42b3828d0abe107c463818a80a3001c2bd84a50ad205cc39b8971010e0ef44c582b6809f0ecc1ae81f880970f240588834802f001c02480230e32000c25283190dfe19b401f82b50032002c03084df00da0fcc05c83c5002d00fe0d38023804600fc0658047803200d4005822302c5008e01f8023000e000c00c8035001615a403480cb06ee095c11180d505721104139403f8046001c2b78003094a2b1c00c80350092137c4568a690afe0fac1f980c50053002c18a800b000e18040dc81e08047008c00c8035024a1e92011c019001600a43a78022805300d416782830829008e0038003094a1a840838019006a15a402883eb0292243433f8715097a15ec4b78023005215fc23a81b30b72170c1878213039606ec1638105083e03440854023850619fc0058023005702b41cd402389c2001c2b4896f094a262c1e782bf056e06dc23389e2802f15a408d80848007001c02480170e5a006400580030d91005e00b80568043) (ReplayFast.packedGroup 3 0x174141834304ae003c2c3800509a60044009841908920dc2009c0070ad2000c2b7858709d611bc0cb80128023002c00381f503be02040a7805903e5003e000828300ba001c2b48009000619d41f583ef07fa003c03480250e1604b44a48081033607d4008801392fe0baa006c00b0006001c14382f70686002c14382f7001a093c0008445044e02f439e817d02c2009c211814d037e150c02c832a8023115c003856f0ad2136c2848011051e09ca006c287059e0032007c0010016071400e400980021a5a002c0070ade000c2b4800b115a065c15984eb0c32176400d81e08003001c0248001000a1cb2000c0050e9e)) (q (ReplayFast.packedGroup 2 0x1c00482a9115a1b5438584d30b9e09240b3873c8013001c00180050802051c456819706d2000c00380050ad2129420080230ade002c08e883d016a10f44db83f108de02bc1c4815300f2005a002c00104d6000439d800500021e2a002c0010f1a001c2b480090006000400686d5154219d42b7800b05ca) (ReplayFast.packedGroup 1 0x21e2c002800300021cea002c049000d000e000826b001601740018697000e1e341a18257000a000c20080010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h64 h75 h90 h91 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1145 7),Z2345,Z3522⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z2642 u113 113) u123 123),Z3937⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1672 1) 37),Z2810,Z4051⟩,⟨(R u91 Z948 91),(R u101 Z1941 101),(R u30 Z3167 30),Z4130⟩⟩,⟨⟨(R u65 Z67 65),Z1186,(R Z2404 u43 43),Z3611⟩,⟨(R u71 Z369 71),(R u30 Z1502 30),(R u50 Z2660 50),(R (R Z3958 u76 76) u126 126)⟩,⟨Z775,(R Z1791 u43 43),Z2850,Z4069⟩,⟨(R (R Z996 u28 28) u148 148),Z2028,(R Z3262 u123 123),Z4161⟩⟩,⟨⟨Z179,Z1206,Z2471,Z3691⟩,⟨Z557,Z1562,(R u37 Z2710 37),(R Z3978 u126 126)⟩,⟨(R u1 Z823 1),(R u37 Z1873 37),Z2894,Z4090⟩,⟨Z1051,Z2122,Z3325,Z1051⟩⟩,⟨⟨Z291,Z1228,(R u50 Z2547 50),Z3868⟩,⟨Z653,(R u91 Z1597 91),(R u50 Z2765 50),Z3998⟩,⟨(R u90 Z892 90),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z4110⟩,⟨Z1106,(R Z2299 u173 173),Z3446,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1151 u151 151),Z2351,Z3546⟩,⟨(R u7 Z341 7),(R u90 Z1431 90),Z2647,(R Z3944 u76 76)⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z2817,Z4055⟩,⟨(R u91 Z961 91),(R u37 (R u7 Z1971 7) 37),Z3211,(R Z4136 u106 106)⟩⟩,⟨⟨(R u65 Z71 65),Z1193,(R u107 Z2420 107),Z3635⟩,⟨(R u1 Z395 1),(R u30 Z1510 30),Z2664,Z3964⟩,⟨Z779,Z1819,Z2858,Z4075⟩,⟨Z1020,Z2034,Z3300,(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1213,Z2480,Z3746⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1574 u27 27),(R Z2722 u181 181),Z3984⟩,⟨(R u65 Z843 65),(R u37 Z1880 37),Z2907,Z4096⟩,⟨Z1058,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3352,Z1058⟩⟩,⟨⟨(R u7 Z304 7),Z1234,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3901⟩,⟨Z680,(R u30 Z1609 30),Z2769,Z4004⟩,⟨(R u90 Z904 90),(R u37 Z1908 37),(R u57 Z3000 57),(R Z4114 u106 106)⟩,⟨Z1114,(R (R Z2325 u105 105) u125 125),Z3471,Z1114⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1169 71),(R (R Z2376 u106 106) u126 126),Z3560⟩,⟨(R Z360 u136 136),(R u30 Z1450 30),(R u50 Z2651 50),(R Z3948 u76 76)⟩,⟨Z762,(R u50 Z1732 50),Z2829,Z4061⟩,⟨Z973,(R u101 (R u71 Z1997 71) 101),(R (R Z3234 u64 64) u191 191),Z4148⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1197,Z2439,Z3661⟩,⟨Z444,(R u30 Z1520 30),Z2679,Z3968⟩,⟨Z800,(R (R Z1843 u44 44) u164 164),Z2875,Z4079⟩,⟨Z1025,Z2053,(R (R Z3313 u124 124) u126 126),Z1025⟩⟩,⟨⟨Z247,Z1220,Z2485,Z3810⟩,⟨Z615,Z1581,(R (R Z2748 u113 113) u125 125),Z3988⟩,⟨Z865,(R u101 Z1890 101),Z2911,(R Z4100 u126 126)⟩,⟨(R Z1072 u69 69),(R u107 (R u75 Z2203 75) 107),Z3382,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z312 7),(R u90 Z1328 90),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3915⟩,⟨Z687,Z1642,Z2777,(R Z4008 u106 106)⟩,⟨Z918,(R u37 Z1913 37),(R u57 Z3110 57),Z4122⟩,⟨(R Z1127 u94 94),Z2333,Z3491,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1177,Z2385,Z3602⟩,⟨(R u71 Z365 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2656,(R Z3953 u76 76)⟩,⟨Z769,(R (R Z1762 u106 106) u114 114),Z2836,Z4065⟩,⟨(R (R Z992 u28 28) u148 148),Z2023,Z3257,Z4152⟩⟩,⟨⟨Z159,Z1201,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨Z455,Z1553,(R (R Z2694 u114 114) u124 124),Z3973⟩,⟨(R (R Z809 u76 76) u79 79),Z1866,(R (R Z2885 u64 64) u184 184),Z4084⟩,⟨(R Z1044 u5 5),Z2057,Z3319,(R Z1044 u5 5)⟩⟩,⟨⟨Z287,Z1224,(R u57 (R u50 Z2493 50) 57),Z3824⟩,⟨Z635,Z1588,Z2757,Z3994⟩,⟨(R u50 Z880 50),(R u101 Z1896 101),(R u57 Z2922 57),Z4104⟩,⟨(R u30 Z1087 30),(R u107 Z2254 107),Z3388,(R u30 Z1087 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u90 (R Z1335 u89 89) 90) u94 94),(R Z2616 u179 179),Z3929⟩,⟨(R Z701 u94 94),(R Z1656 u94 94),(R (R Z2804 u114 114) u126 126),(R Z4014 u124 124)⟩,⟨(R Z943 u27 27),(R u101 Z1937 101),(R u57 Z3117 57),(R Z4126 u124 124)⟩,⟨(R u7 Z1135 7),Z2341,Z3505,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1146 7),Z2346,Z3524⟩,⟨Z334,(R u91 (R u90 Z1421 90) 91),(R (R Z2644 u113 113) u123 123),(R Z3939 u76 76)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),Z2811,Z4052⟩,⟨(R u91 Z952 91),Z1957,(R u30 Z3168 30),Z4131⟩⟩,⟨⟨(R u65 Z68 65),Z1187,(R Z2408 u43 43),Z3613⟩,⟨(R u71 Z370 71),(R u30 Z1503 30),(R u50 Z2661 50),(R Z3959 u76 76)⟩,⟨Z776,(R u107 Z1799 107),Z2855,(R Z4070 u106 106)⟩,⟨Z1004,Z2029,(R (R Z3263 u123 123) u125 125),(R Z4162 u124 124)⟩⟩,⟨⟨Z180,Z1209,Z2473,Z3692⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1563,(R u37 Z2712 37),Z3979⟩,⟨(R u1 Z825 1),(R u37 Z1875 37),Z2896,Z4093⟩,⟨Z1053,Z2126,Z3327,Z1053⟩⟩,⟨⟨Z293,Z1230,(R u50 Z2548 50),(R Z3895 u76 76)⟩,⟨(R u30 Z664 30),(R Z1603 u79 79),(R u50 Z2766 50),Z4001⟩,⟨(R u90 Z895 90),Z1905,(R u57 Z2927 57),(R Z4111 u124 124)⟩,⟨Z1108,(R u101 Z2304 101),Z3449,Z1108⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u71 Z1161 71),Z2353,Z3550⟩,⟨(R u7 Z342 7),Z1447,(R u50 Z2648 50),(R Z3945 u76 76)⟩,⟨(R (R Z728 u11 11) u143 143),Z1712,Z2819,(R Z4056 u106 106)⟩,⟨(R Z966 u67 67),(R u37 (R u7 Z1973 7) 37),Z3225,(R (R Z4137 u106 106) u124 124)⟩⟩,⟨⟨Z87,Z1194,(R Z2432 u79 79),Z3644⟩,⟨(R (R Z410 u11 11) u137 137),(R u30 Z1514 30),Z2665,Z3965⟩,⟨Z782,Z1831,Z2859,(R Z4076 u124 124)⟩,⟨Z1021,Z2035,Z3310,(R Z4166 u124 124)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1215,Z2482,Z3752⟩,⟨Z599,(R Z1578 u27 27),(R u101 Z2729 101),Z3985⟩,⟨(R u65 Z849 65),(R u37 Z1885 37),Z2908,(R Z4097 u124 124)⟩,⟨Z1060,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3353,Z1060⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1253 57),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3907⟩,⟨Z682,(R u30 Z1620 30),(R u50 Z2770 50),Z4005⟩,⟨(R u90 Z907 90),(R u37 Z1909 37),(R u57 Z3001 57),(R Z4115 u106 106)⟩,⟨(R Z1123 u94 94),Z2329,Z3473,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1171 71),(R (R Z2378 u106 106) u126 126),Z3598⟩,⟨(R u71 Z361 71),(R u30 Z1452 30),Z2652,(R Z3949 u76 76)⟩,⟨Z764,Z1734,Z2832,(R Z4062 u124 124)⟩,⟨Z976,(R u101 (R u71 Z1999 71) 101),(R (R Z3235 u64 64) u191 191),Z4149⟩⟩,⟨⟨Z141,Z1198,Z2444,Z3663⟩,⟨Z447,(R u30 (R Z1521 u26 26) 30),Z2680,Z3969⟩,⟨Z804,(R (R Z1844 u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z4080⟩,⟨Z1028,Z2054,(R (R Z3316 u124 124) u126 126),Z1028⟩⟩,⟨⟨(R Z269 u5 5),Z1221,Z2486,Z3816⟩,⟨Z618,Z1583,Z2753,Z3989⟩,⟨(R u50 Z868 50),(R u101 Z1891 101),(R u57 Z2919 57),Z4101⟩,⟨(R Z1073 u69 69),(R u107 (R u75 Z2205 75) 107),Z3384,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 Z314 7),(R u122 (R u90 Z1329 90) 122),Z2594,Z3918⟩,⟨Z689,(R Z1653 u94 94),Z2783,Z4010⟩,⟨Z921,(R u101 Z1933 101),(R u57 Z3111 57),Z4123⟩,⟨(R Z1128 u94 94),Z2335,Z3495,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1182,Z2386,Z3603⟩,⟨(R u71 Z366 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2657,(R Z3955 u76 76)⟩,⟨Z770,(R (R Z1763 u106 106) u114 114),Z2837,Z4066⟩,⟨(R Z993 u148 148),Z2025,(R (R Z3258 u123 123) u125 125),Z4158⟩⟩,⟨⟨Z161,Z1202,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨(R Z461 u26 26),Z1555,(R (R Z2697 u114 114) u124 124),Z3975⟩,⟨Z811,Z1867,Z2887,(R Z4085 u106 106)⟩,⟨(R Z1046 u5 5),Z2060,Z3321,(R Z1046 u5 5)⟩⟩,⟨⟨Z288,Z1225,(R u57 (R u50 Z2497 50) 57),Z3825⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u91 Z1590 91),(R u50 Z2758 50),Z3995⟩,⟨(R u50 Z883 50),(R u101 Z1898 101),(R u57 Z2923 57),(R Z4105 u106 106)⟩,⟨(R u30 Z1091 30),(R (R (R Z2275 u76 76) u106 106) u124 124),Z3390,(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1372 91),(R Z2618 u179 179),Z3931⟩,⟨(R Z702 u94 94),(R Z1658 u94 94),Z2806,(R Z4015 u126 126)⟩,⟨Z944,(R u101 Z1938 101),(R u57 Z3118 57),(R Z4127 u124 124)⟩,⟨(R u7 Z1137 7),Z2342,Z3506,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1148 7),Z2347,Z3525⟩,⟨(R u7 Z339 7),(R u91 (R u90 Z1422 90) 91),(R Z2645 u123 123),(R Z3940 u76 76)⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),Z2813,Z4053⟩,⟨(R u91 Z954 91),Z1958,(R u30 Z3178 30),(R Z4133 u106 106)⟩⟩,⟨⟨(R u65 Z69 65),Z1189,Z2411,Z3632⟩,⟨Z386,(R u30 Z1504 30),(R u50 Z2662 50),Z3960⟩,⟨Z777,(R Z1814 u67 67),Z2856,Z4072⟩,⟨Z1017,Z2031,Z3298,(R Z4163 u126 126)⟩⟩,⟨⟨Z183,Z1210,Z2476,Z3694⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),Z1568,(R u37 Z2716 37),Z3980⟩,⟨(R Z833 u145 145),(R u37 Z1876 37),Z2903,Z4094⟩,⟨Z1054,Z2135,Z3328,Z1054⟩⟩,⟨⟨(R Z296 u69 69),Z1231,(R u50 Z2551 50),Z3897⟩,⟨(R u30 Z671 30),Z1606,Z2767,Z4002⟩,⟨(R u90 Z901 90),(R u37 Z1906 37),(R u57 Z2928 57),(R Z4112 u126 126)⟩,⟨Z1109,(R u101 Z2311 101),Z3469,Z1109⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1163 71),Z2359,Z3551⟩,⟨(R u7 Z343 7),(R u30 Z1448 30),(R u50 Z2649 50),(R Z3946 u76 76)⟩,⟨Z758,(R u50 Z1726 50),Z2821,Z4058⟩,⟨Z970,(R u37 (R u7 Z1974 7) 37),(R (R Z3232 u64 64) u191 191),(R (R Z4138 u106 106) u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1195,Z2435,Z3645⟩,⟨Z440,(R u30 Z1515 30),Z2666,Z3966⟩,⟨Z798,(R (R Z1839 u44 44) u164 164),Z2863,(R Z4077 u126 126)⟩,⟨Z1022,Z2051,(R (R Z3311 u124 124) u126 126),(R Z4167 u126 126)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1217,Z2483,Z3754⟩,⟨Z609,(R Z1579 u27 27),(R u101 Z2736 101),Z3986⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R Z1888 u5 5) 37),Z2909,(R Z4098 u124 124)⟩,⟨Z1064,(R (R Z2142 u58 58) u170 170),Z3359,Z1064⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1254 57),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3909⟩,⟨Z683,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u50 Z2771 50),Z4006⟩,⟨(R Z913 u114 114),(R u37 Z1910 37),(R u57 Z3010 57),Z4118⟩,⟨(R Z1124 u94 94),Z2330,Z3475,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1172 71),(R (R Z2381 u106 106) u126 126),Z3599⟩,⟨(R u71 Z362 71),(R Z1473 u157 157),Z2654,(R Z3950 u76 76)⟩,⟨Z765,Z1751,Z2833,(R Z4063 u126 126)⟩,⟨Z982,(R u101 (R u71 Z2000 71) 101),(R (R Z3236 u64 64) u191 191),(R Z4150 u124 124)⟩⟩,⟨⟨Z155,Z1199,Z2450,Z3665⟩,⟨Z451,(R u30 (R Z1525 u26 26) 30),Z2683,Z3970⟩,⟨(R (R Z806 u76 76) u79 79),Z1864,(R (R Z2881 u64 64) u184 184),Z4082⟩,⟨Z1034,Z2055,Z3317,Z1034⟩⟩,⟨⟨Z284,Z1222,Z2487,Z3820⟩,⟨(R Z620 u5 5),(R u91 Z1584 91),(R u50 Z2754 50),(R Z3990 u106 106)⟩,⟨(R u50 Z871 50),(R u101 Z1892 101),(R u57 Z2920 57),Z4102⟩,⟨(R Z1075 u69 69),(R u107 (R u75 Z2214 75) 107),Z3385,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z315 7),(R u122 (R u90 Z1330 90) 122),Z2607,(R Z3921 u106 106)⟩,⟨Z696,(R Z1654 u94 94),Z2795,Z4012⟩,⟨Z924,(R u101 Z1934 101),(R u57 Z3112 57),Z4124⟩,⟨Z1129,Z2336,Z3500,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1183,Z2392,Z3604⟩,⟨(R u71 Z367 71),(R (R Z1497 u94 94) u125 125),(R u50 Z2658 50),(R Z3956 u76 76)⟩,⟨Z771,Z1765,Z2839,Z4067⟩,⟨(R (R Z994 u28 28) u148 148),Z2026,(R (R Z3259 u123 123) u125 125),(R Z4159 u124 124)⟩⟩,⟨⟨Z163,Z1203,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u90 Z483 90),Z1556,Z2700,Z3976⟩,⟨(R u1 Z814 1),Z1869,Z2888,(R Z4086 u106 106)⟩,⟨(R Z1049 u5 5),(R u57 Z2070 57),Z3322,(R Z1049 u5 5)⟩⟩,⟨⟨Z289,Z1226,(R u57 Z2499 57),Z3854⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u91 Z1592 91),(R u50 Z2760 50),(R Z3996 u124 124)⟩,⟨(R Z885 u26 26),(R u101 Z1899 101),(R u57 Z2924 57),Z4107⟩,⟨(R Z1099 u150 150),Z2276,Z3415,(R Z1099 u150 150)⟩⟩,⟨⟨(R u71 Z322 71),(R u91 (R u75 Z1375 75) 91),(R Z2619 u179 179),(R Z3933 u124 124)⟩,⟨(R Z703 u94 94),Z1659,Z2807,Z4016⟩,⟨(R u91 Z945 91),(R u101 Z1939 101),(R u57 Z3123 57),(R Z4128 u126 126)⟩,⟨(R u7 Z1139 7),Z2343,Z3519,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u7 Z1149 7),Z2348,Z3545⟩,⟨(R u7 Z340 7),(R u91 Z1425 91),(R (R Z2646 u113 113) u123 123),(R Z3941 u76 76)⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),Z2815,Z4054⟩,⟨(R u91 Z958 91),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4135 u106 106)⟩⟩,⟨⟨(R u65 Z70 65),Z1191,(R u107 Z2414 107),Z3633⟩,⟨(R u1 Z392 1),(R u30 Z1509 30),(R u50 Z2663 50),Z3961⟩,⟨Z778,Z1818,Z2857,Z4074⟩,⟨Z1018,Z2033,Z3299,Z4164⟩⟩,⟨⟨Z186,Z1212,Z2477,Z3696⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),Z1569,(R u37 Z2719 37),Z3983⟩,⟨(R u65 Z840 65),(R u37 Z1879 37),Z2906,Z4095⟩,⟨Z1056,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3351,Z1056⟩⟩,⟨⟨(R u7 Z303 7),Z1233,(R u50 Z2560 50),Z3899⟩,⟨Z679,(R u30 Z1608 30),Z2768,Z4003⟩,⟨Z902,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4113⟩,⟨Z1112,(R u101 Z2317 101),Z3470,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1167 71),Z2370,Z3557⟩,⟨(R u7 Z344 7),(R u30 Z1449 30),(R u50 Z2650 50),(R Z3947 u76 76)⟩,⟨Z759,(R u50 Z1729 50),Z2824,Z4060⟩,⟨Z971,(R u101 (R u71 Z1988 71) 101),(R (R Z3233 u64 64) u191 191),(R Z4139 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,Z2437,Z3651⟩,⟨Z441,(R u30 Z1516 30),Z2667,Z3967⟩,⟨Z799,(R (R Z1842 u44 44) u164 164),Z2869,Z4078⟩,⟨Z1023,Z2052,(R (R Z3312 u124 124) u126 126),Z1023⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),Z1219,Z2484,Z3756⟩,⟨Z611,(R u91 Z1580 91),(R u101 Z2742 101),Z3987⟩,⟨Z864,(R u101 Z1889 101),Z2910,(R Z4099 u126 126)⟩,⟨Z1067,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3372,Z1067⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z1256 u26 26) u27 27),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3912⟩,⟨Z685,Z1641,(R u50 Z2772 50),Z4007⟩,⟨Z917,(R u37 Z1911 37),(R u57 Z3106 57),Z4119⟩,⟨(R Z1126 u94 94),Z2332,Z3488,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1175 71),Z2382,Z3601⟩,⟨(R u71 Z363 71),Z1487,Z2655,(R (R Z3951 u76 76) u106 106)⟩,⟨Z768,(R (R Z1759 u106 106) u114 114),Z2834,Z4064⟩,⟨(R (R Z991 u28 28) u148 148),Z2011,Z3246,(R Z4151 u126 126)⟩⟩,⟨⟨Z158,Z1200,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z453,(R u30 (R Z1526 u26 26) 30),Z2692,(R Z3971 u106 106)⟩,⟨(R (R Z807 u76 76) u79 79),Z1865,(R (R Z2884 u64 64) u184 184),Z4083⟩,⟨Z1041,Z2056,Z3318,Z1041⟩⟩,⟨⟨Z285,Z1223,(R u57 (R u50 Z2490 50) 57),Z3823⟩,⟨(R Z621 u5 5),(R u91 Z1586 91),Z2755,Z3992⟩,⟨(R u50 Z877 50),(R u101 Z1895 101),(R u57 Z2921 57),Z4103⟩,⟨Z1076,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3386,Z1076⟩⟩,⟨⟨(R u7 Z316 7),(R u122 (R u90 Z1334 90) 122),(R Z2615 u179 179),Z3925⟩,⟨(R Z699 u94 94),(R Z1655 u94 94),(R (R Z2800 u114 114) u126 126),Z4013⟩,⟨(R Z938 u27 27),(R u101 Z1936 101),(R u57 Z3116 57),Z4125⟩,⟨(R u7 Z1132 7),Z2340,Z3501,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1184,Z2398,Z3610⟩,⟨(R u71 Z368 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u50 Z2659 50),(R (R Z3957 u76 76) u124 124)⟩,⟨Z773,(R Z1787 u43 43),Z2841,Z4068⟩,⟨(R (R Z995 u28 28) u148 148),Z2027,(R (R Z3260 u123 123) u125 125),(R Z4160 u126 126)⟩⟩,⟨⟨Z164,Z1205,Z2469,Z3690⟩,⟨(R (R (R Z488 u73 73) u76 76) u106 106),Z1557,(R u37 Z2703 37),(R Z3977 u124 124)⟩,⟨(R u1 Z817 1),Z1870,Z2890,Z4089⟩,⟨Z1050,(R u57 Z2074 57),Z3324,Z1050⟩⟩,⟨⟨Z290,Z1227,(R u57 Z2503 57),Z3866⟩,⟨Z652,Z1594,(R u50 Z2764 50),(R Z3997 u126 126)⟩,⟨Z891,(R u101 Z1901 101),(R u57 Z2925 57),Z4109⟩,⟨Z1103,(R u37 Z2278 37),Z3443,Z1103⟩⟩,⟨⟨(R u71 Z332 71),(R u91 (R u75 Z1384 75) 91),(R (R Z2641 u113 113) u123 123),(R Z3935 u126 126)⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1666 1) 37),Z2808,Z4050⟩,⟨Z947,(R u101 Z1940 101),(R u57 Z3124 57),(R Z4129 u126 126)⟩,⟨(R u7 Z1143 7),Z2344,Z3521,(R u7 Z1143 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
