import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 745551) (lf 1657386792662171696)) (node (node (lf 14026940553) (lf 125356405981236) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 1531274456545656852) (lf 3260687)) (node (node (lf 7896026205551422750854) (lf 2031683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 123709890978005) (lf 3490121)) (node (node (lf 35736342732825) (lf 17047715964) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588483047582) (lf 1892455) (lf 3391869))) (node (node (node (lf 581639) (lf 17046929436) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 13758931085) (lf 1859795)) (node (node (lf 15944596496403) (lf 126456051843126) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688745) (lf 12618104422856248672278) (lf 3440927)) (node (node (lf 972865490711134356) (lf 14227767375) (lf 972865490711134356) (lf 972865490711134356)) (lf 104466155454634) (lf 9298167940976811344076) (lf 3408215)) (node (lf 123705863938201) (lf 1630403) (lf 1071984270166769830) (lf 12482723847))) (node (node (node (lf 92919001391241) (lf 16644374568) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402149) (lf 62128917192777) (lf 2072701)) (node (node (lf 99516071190675) (lf 12483166266) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 123709622509721) (lf 3178801)) (node (node (lf 88521223397525) (lf 126458065109076) (lf 88521223397525) (lf 88521223397525)) (lf 8389140533) (lf 1585320401323032608) (lf 3539297)) (node (lf 2886000675) (lf 125908377215173) (lf 68727060930667) (lf 15301927012))) (node (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 7315267629) (lf 5839151123) (lf 3252619)) (node (node (lf 47830836387863) (lf 138551351017536) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 14832853147) (lf 3408193)) (node (node (lf 6375596055) (lf 138553498501216) (lf 6375596055) (lf 6375596055)) (lf 106115691405487) (lf 1035953273856082082) (lf 3375473)) (node (lf 29139809902597) (lf 44535120453701) (lf 130307430383788) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 56627600613411) (lf 1794253) (lf 1657386792527724592)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 121510599237781) (lf 3424531)) (node (node (lf 18143619751945) (lf 2080835) (lf 18143619751945) (lf 18143619751945)) (lf 11437512784544503578646) (lf 121510733455517) (lf 3342667)) (node (lf 53328528744465) (lf 106115624206496) (lf 13208400238163494748198) (lf 3506557))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 7986798679)) (node (node (lf 46732801122323) (lf 17047142454) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 119311441649815) (lf 3178789)) (node (node (lf 1269787) (lf 15301640271) (lf 1269787) (lf 1269787)) (lf 4362559541) (lf 9298167940976408625308) (lf 3539287)) (node (lf 106113677861009) (lf 46734412161093) (lf 128108608659625) (lf 1597447))) (node (node (node (lf 900803498022609030) (lf 100067101294636) (lf 900803498022609030) (lf 900803498022609030)) (lf 1044928033423917192) (lf 101553310987325458780586000) (lf 2072812)) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 123709622493385) (lf 3506485)) (node (node (lf 88521223348365) (lf 17047388244) (lf 88521223348365) (lf 88521223348365)) (lf 3557138461) (lf 123709823778976) (lf 3457381)) (node (lf 15235063971) (lf 1026937276696404162) (lf 62129722662957) (lf 2031623))) (node (node (node (lf 1433735) (lf 17047060524) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 14698602707) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 1597519) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6863008549520194945170) (lf 53332555817045) (lf 3522881)) (node (node (lf 10805829783) (lf 16644866148) (lf 10805829783) (lf 10805829783)) (lf 106115691372703) (lf 1603340847750594596) (lf 3482023)) (node (lf 55528357404677) (lf 1477224663142154248) (lf 62129856929839) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 5436448837) (lf 974899)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 972894631594852500) (lf 3211543)) (node (node (lf 1261025489527685128) (lf 117661166649416) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 855784546461073558) (lf 123709890928797) (lf 3342673)) (node (lf 87046201075363972919820304) (lf 106115624206496) (lf 131407277777095) (lf 10469212167))) (node (node (node (lf 40134925950981) (lf 11274936360) (lf 40134925950981) (lf 40134925950981)) (lf 1384489) (lf 909391) (lf 2040040)) (node (node (lf 29138736029701) (lf 109963645616186) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446929) (lf 118761685827734) (lf 3326247)) (node (node (lf 102814874558611) (lf 2031823) (lf 102814874558611) (lf 102814874558611)) (lf 3959857197) (lf 12913153249393756454942) (lf 3277151)) (node (lf 8264866511433774596240) (lf 55530236715013) (lf 136904835899561) (lf 1105999))) (node (node (node (lf 112711552966797) (lf 13087637548) (lf 112711552966797) (lf 112711552966797)) (lf 10994520702001000833058) (lf 123709085524113) (lf 2089198)) (node (node (lf 954848893111279762) (lf 13893107776) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959873587) (lf 136904298930377) (lf 3473719)) (node (node (lf 990879889489084556) (lf 14362214486) (lf 990879889489084556) (lf 990879889489084556)) (lf 11658900732827557789724) (lf 6913040483) (lf 3408231)) (node (lf 8338730055520019054755) (lf 98530627489893313900199942) (lf 68726792429613) (lf 2080775))) (node (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 1744981) (lf 3547567)) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (lf 1387137825643986964) (lf 51133398294557) (lf 3342661)) (node (node (lf 12819095703) (lf 16644882534) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 128108474425509) (lf 3391859)) (node (lf 95119098552483) (lf 128107668906181) (lf 139654017630414) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 100616656707747) (lf 14832771277) (lf 811091)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 65427317907527) (lf 3424537)) (node (node (lf 88520954912905) (lf 13422690376) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 139103053717709) (lf 3473749)) (node (lf 123705863954585) (lf 581699) (lf 131407143297191) (lf 11543830572))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 1333091880732508196) (lf 1712209) (lf 16712007896)) (node (node (lf 46732801187861) (lf 117660227125306) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 136903762043093) (lf 3457321)) (node (node (lf 981886983952621714) (lf 2080975) (lf 981886983952621714) (lf 981886983952621714)) (lf 8389091373) (lf 53332690051105) (lf 3440993)) (node (lf 8265006124671490523280) (lf 97926681079912863791333380) (lf 7449976939) (lf 14362402902))) (node (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (lf 95669055742114) (lf 5839167571) (lf 17114710206)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 8265118743802991411352) (lf 3244351)) (node (node (lf 2214846487) (lf 125359358771296) (lf 2214846487) (lf 2214846487)) (lf 34638576148527) (lf 6913024035) (lf 3359083)) (node (lf 55528357404707) (lf 7896134315035445444742) (lf 130307497500845) (lf 94568200896536))) (node (node (node (lf 10805715085) (lf 13893009460) (lf 10805715085) (lf 10805715085)) (lf 1062946280693858444) (lf 1531274456545771588) (lf 3326217)) (node (node (lf 6715326495144419672198) (lf 15302418532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99517749035156) (lf 68725987057741) (lf 3375433)) (node (node (lf 35736342749209) (lf 16912449648) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866527) (lf 1062977070778040484) (lf 3449251)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 62129856946225) (lf 17046896664))))) (node (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 1026915284316102818) (lf 876623) (lf 13577312605488510795824)) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 119311307530437) (lf 3293455)) (node (node (lf 1253401) (lf 2031811) (lf 1253401) (lf 1253401)) (lf 65425170161703) (lf 139103322218715) (lf 3539273)) (node (lf 53328528777241) (lf 9371806279240076607646) (lf 61029808136231) (lf 3416479))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 15906611405) (lf 1859763)) (node (node (lf 29138736029715) (lf 12214730806) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 12618104419007622332438) (lf 3178785)) (node (node (lf 972861642219094152) (lf 14228774996) (lf 972861642219094152) (lf 972861642219094152)) (lf 104466155454618) (lf 8265136760400524181660) (lf 3424599)) (node (lf 106113677893777) (lf 1728707) (lf 1071983720075411622) (lf 12483354682))) (node (node (node (lf 110512261177481) (lf 138549740404776) (lf 110512261177481) (lf 110512261177481)) (lf 792726454291169416) (lf 53331750363153) (lf 8389615725)) (node (node (lf 99516339626131) (lf 16644522042) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 136903762043081) (lf 3375413)) (node (node (lf 88521223397517) (lf 14227996756) (lf 88521223397517) (lf 88521223397517)) (lf 4362444829) (lf 123709890961569) (lf 3375461)) (node (lf 11208532131) (lf 125908377247941) (lf 68726792478821) (lf 15436144742))) (node (node (node (lf 1302673) (lf 11543642156) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 14430150867) (lf 3293443)) (node (node (lf 47832447000599) (lf 17047224384) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 14698569883) (lf 3440961)) (node (node (lf 6375858207) (lf 17047486560) (lf 6375858207) (lf 6375858207)) (lf 106115691405471) (lf 1876069) (lf 3408241)) (node (lf 55528894308389) (lf 40136939708425) (lf 138554371571884) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (lf 30239724216359) (lf 1794243) (lf 1007735)) (node (node (lf 1204243) (lf 17047126068) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 119311307415701) (lf 3490067)) (node (node (lf 10330320810210796666888) (lf 2080963) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512780695877238806) (lf 139103053766813) (lf 3178833)) (node (lf 53330676293657) (lf 12953567408) (lf 13208400242012120989734) (lf 3539325))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 663631) (lf 7986798647)) (node (node (lf 15944596496389) (lf 105565599039546) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 118761685926086) (lf 3309861)) (node (node (lf 32437673631771) (lf 917583) (lf 32437673631771) (lf 32437673631771)) (lf 4362559533) (lf 53332690034775) (lf 3162463)) (node (lf 123705863905425) (lf 55530505183301) (lf 136904835915977) (lf 1105987))) (node (node (node (lf 900812294115631238) (lf 102266124582956) (lf 900812294115631238) (lf 900812294115631238)) (lf 1044931881915957384) (lf 101553901350691461298487312) (lf 2072796)) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 136904298930389) (lf 3522869)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 8389042221) (lf 123709555343520) (lf 3506533)) (node (lf 11476983971) (lf 1026937276964839618) (lf 68727060930637) (lf 2031751))) (node (node (node (lf 1433759) (lf 100067638165556) (lf 1433759) (lf 1433759)) (lf 130303739125901) (lf 14430134419) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 14227767363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 68725987057755) (lf 3547567)) (node (node (lf 12819112095) (lf 138553766936676) (lf 12819112095) (lf 12819112095)) (lf 140200686117047) (lf 1603336999258325028) (lf 3506545)) (node (lf 55528894275589) (lf 1477224663142137864) (lf 62129856897071) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 6241755205) (lf 1007715)) (node (node (lf 10403094675) (lf 109963377180726) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 990909030104334484) (lf 3277079)) (node (node (lf 1261025489527668744) (lf 123158724870216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104465887019174) (lf 139103322218701) (lf 3375445)) (node (lf 106113677910173) (lf 12953452704) (lf 131407277777063) (lf 10470088732))) (node (node (node (lf 22541666230281) (lf 13892911144) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 1712335) (lf 2040024)) (node (node (lf 46730922074117) (lf 12482895930) (lf 46730922074117) (lf 46730922074117)) (lf 91882494582086001678942224) (lf 118211594469526) (lf 3375401)) (node (node (lf 120409073885339) (lf 16912449615) (lf 120409073885339) (lf 120409073885339)) (lf 3959857181) (lf 12913148743045081579550) (lf 3318163)) (node (lf 8265006124671624773784) (lf 55531042086981) (lf 136904835670185) (lf 1695879))) (node (node (node (lf 112161729937549) (lf 109962706092076) (lf 112161729937549) (lf 112161729937549)) (lf 96218878664867) (lf 1008921229322191048) (lf 17114710206)) (node (node (lf 7822230220957885309074) (lf 116561118134336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3691405347) (lf 123709622395033) (lf 3506487)) (node (node (lf 990878240020267148) (lf 16644751446) (lf 990878240020267148) (lf 990878240020267148)) (lf 1564735) (lf 7181475939) (lf 3457383)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 110016824881924623630434348) (lf 2080903))) (node (node (node (lf 2214731785) (lf 13087703092) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907620) (lf 51132995625029) (lf 3178761)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 99517816152213) (lf 53332555767885) (lf 3211591)) (node (node (lf 855771900802187414) (lf 138553901154406) (lf 855771900802187414) (lf 855771900802187414)) (lf 105015911309471) (lf 130307766132901) (lf 3424627)) (node (lf 99517145063587) (lf 8560262142083443769540) (lf 131407076245678) (lf 10201464856)))) (node (node (node (node (lf 73735) (lf 10469900316) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 15906513101) (lf 811059)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 52232641372183) (lf 3473689)) (node (node (lf 119307817394325) (lf 16644636744) (lf 119307817394325) (lf 119307817394325)) (lf 855784546461073558) (lf 121510330736797) (lf 3490133)) (node (lf 123708011454623) (lf 680003) (lf 1071984270166999238) (lf 12080021511))) (node (node (node (lf 79790579942186610048679940) (lf 125355600674856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1333088032240467976) (lf 53331750395977) (lf 8389615723)) (node (node (lf 46732801122309) (lf 123157785346106) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 119311441764505) (lf 3506473)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 8389091357) (lf 1585320401457348688) (lf 3473761)) (node (lf 1335331) (lf 97926681115943859833552900) (lf 109412288176133265261609002) (lf 15033171975))) (node (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (lf 102266259734699) (lf 6107603027) (lf 3162371)) (node (node (lf 30238247673875) (lf 126456722931776) (lf 30238247673875) (lf 30238247673875)) (lf 12148170915) (lf 1794139) (lf 3277119)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (lf 34638576148511) (lf 15504023779) (lf 3195245)) (node (lf 55528894275619) (lf 8486430125394151096454) (lf 139104127393965) (lf 98966247473176))) (node (node (node (lf 11879456909) (lf 116560312827956) (lf 11879456909) (lf 11879456909)) (lf 3288719399) (lf 1531274456545771540) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 15436636262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 99517749035156) (lf 68725987057693) (lf 3408201)) (node (node (lf 53328528793625) (lf 2080880) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833775) (lf 1044961022799544484) (lf 3187075)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 62129856716849) (lf 92369446043676))))) (node (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 12175328519692063703106) (lf 13577312605488510795824)) (node (node (lf 14027071633) (lf 12080513076) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 117112149942421) (lf 3326223)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (lf 11437260579116744491030) (lf 123709890977949) (lf 3195211)) (node (lf 53330676293661) (lf 1581121) (lf 13208400242012121219142) (lf 3441021))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 14832738445) (lf 1728691)) (node (node (lf 46730922074131) (lf 16644489270) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 12618104422856248573974) (lf 3244321)) (node (node (lf 972865490711134344) (lf 14362001487) (lf 972865490711134344) (lf 972865490711134344)) (lf 104466155389082) (lf 9298167940976811344028) (lf 3473751)) (node (lf 123705863938193) (lf 1859779) (lf 136904835916005) (lf 12885426183))) (node (node (node (lf 110512261243017) (lf 17047027752) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957412) (lf 62127843385361) (lf 1711436586065690716)) (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (lf 864788446912512144) (lf 119311441666201) (lf 3391797)) (node (node (lf 86322065875085) (lf 16644735060) (lf 86322065875085) (lf 86322065875085)) (lf 8389140525) (lf 123709823844560) (lf 3391845)) (node (lf 11476967587) (lf 954875284611965122) (lf 68727060930661) (lf 917511))) (node (node (node (lf 1433745) (lf 16644407340) (lf 1433745) (lf 1433745)) (lf 130304007577771) (lf 14698586323) (lf 3326211)) (node (node (lf 47832446984211) (lf 13422362691) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 120960977617050) (lf 3473729)) (node (node (lf 86441664369572614550798358) (lf 126459138850916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117051) (lf 59930162274341) (lf 3441009)) (node (lf 55528088969221) (lf 1477224663142154308) (lf 1957999) (lf 109961363914776)))) (node (node (node (node (lf 106663500726406) (lf 10469629980) (lf 106663500726406) (lf 106663500726406)) (lf 56628003282983) (lf 119860593524930) (lf 974947)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 990910679573217476) (lf 3522835)) (node (node (lf 1261025489527685140) (lf 13422420040) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11437512784544503480342) (lf 123709890928845) (lf 3211601)) (node (lf 53330676293649) (lf 12953567392) (lf 131407277777123) (lf 3383707))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707362447494) (lf 647239) (lf 7986667575)) (node (node (lf 29139004497941) (lf 12482797626) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 118761685926038) (lf 3227943)) (node (node (lf 32437539397651) (lf 1695856) (lf 32437539397651) (lf 32437539397651)) (lf 4362559517) (lf 53332690001951) (lf 3211615)) (node (lf 123708011454617) (lf 55531042054213) (lf 136904835915945) (lf 1597575))) (node (node (node (lf 900812294652502150) (lf 105564659515436) (lf 900812294652502150) (lf 900812294652502150)) (lf 1044931881915941000) (lf 123709085556937) (lf 16980476124)) (node (node (lf 117110136316053) (lf 109964048269376) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 136903762026697) (lf 3359031)) (node (node (lf 720662262378037388) (lf 125358687682646) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389042205) (lf 1013430876934635680) (lf 3539301)) (node (lf 12013854883) (lf 1630279) (lf 68727060930605) (lf 16912449543))) (node (node (node (lf 1695903) (lf 102266661453876) (lf 1695903) (lf 1695903)) (lf 97318390243469) (lf 14698569875) (lf 3482023)) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (lf 3557187621) (lf 53332555816989) (lf 3178821)) (node (node (lf 10671579287) (lf 17047519332) (lf 10671579287) (lf 10671579287)) (lf 140200686117039) (lf 1603340847750348836) (lf 3539313)) (node (lf 88253503491431971867082756) (lf 119310502125765) (lf 13503516619794991923246) (lf 123155503644696)))) (node (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 7315497029) (lf 1007699)) (node (node (lf 12013707411) (lf 12214460470) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 990910679573102740) (lf 3375385)) (node (node (lf 88520954929301) (lf 125357748158536) (lf 88520954929301) (lf 88520954929301)) (lf 104465887019158) (lf 123709890863261) (lf 3391829)) (node (lf 123705863954589) (lf 1597507) (lf 131407143526599) (lf 11275395112))) (node (node (node (lf 40133852274697) (lf 116559507521576) (lf 40133852274697) (lf 40133852274697)) (lf 26940786647049) (lf 1695943) (lf 16712007896)) (node (node (lf 46732801155093) (lf 13893058618) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 123709622509781) (lf 3408169)) (node (node (lf 120409073868947) (lf 16913129596) (lf 120409073868947) (lf 120409073868947)) (lf 8389091381) (lf 1843297) (lf 3375457)) (node (lf 8265006124671624773776) (lf 55531042021381) (lf 1049465172316979368) (lf 14228185172))) (node (node (node (lf 253969) (lf 11543371820) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 1008921229322190992) (lf 2089150)) (node (node (lf 954862087250813074) (lf 117660629778496) (lf 954862087250813074) (lf 954862087250813074)) (lf 3691405331) (lf 136904298930329) (lf 3522871)) (node (node (lf 990879889489035404) (lf 138552827412566) (lf 990879889489035404) (lf 990879889489035404)) (lf 35738356244535) (lf 6778806307) (lf 3506535)) (node (lf 29139809902627) (lf 98531217821735768159698950) (lf 139104127590605) (lf 85772107743256))) (node (node (node (lf 3288473609) (lf 109963242962996) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907596) (lf 46734814781461) (lf 3211529)) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (lf 12148162724) (lf 68725987057749) (lf 3227975)) (node (node (lf 1318945) (lf 17047535718) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 128108474179749) (lf 3539315)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 139654017433774) (lf 16644243480)))) (node (node (node (node (lf 188423) (lf 16644276252) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 14832738501) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 65427317907479) (lf 3490073)) (node (node (lf 720660063086346376) (lf 138551887888456) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 139103053717661) (lf 3539285)) (node (lf 88521223381137) (lf 811075) (lf 1071984270166999206) (lf 12080701492))) (node (node (node (lf 79791760533807327459983364) (lf 126455112319016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1333091880732508168) (lf 62127843418185) (lf 8389615707)) (node (node (lf 83418980840616371454885892) (lf 125356808634426) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318390276241) (lf 123709622509769) (lf 3522857)) (node (node (lf 2214830101) (lf 123159530176596) (lf 2214830101) (lf 2214830101)) (lf 4362510381) (lf 1585320401457348640) (lf 3490145)) (node (lf 2617548835) (lf 117111747322053) (lf 1941613) (lf 15033491552))) (node (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 102266259726498) (lf 5704933395) (lf 3195139)) (node (node (lf 47830433718291) (lf 12885819456) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 6376104027) (lf 3350935)) (node (node (lf 6375612447) (lf 15033303136) (lf 6375612447) (lf 6375612447)) (lf 11732417495893935505438) (lf 15369789603) (lf 3211631)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 138554371768524) (lf 100065759117336))) (node (node (node (lf 10805715081) (lf 117659824472116) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 1531270608053633044) (lf 3211535)) (node (node (lf 7896026202252887867526) (lf 917571) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148048020) (lf 68725718556749) (lf 3424585)) (node (node (lf 53330676293663) (lf 16913465468) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833759) (lf 1062975421309026468) (lf 3219847)) (node (lf 125905692598437) (lf 8560262142083443753096) (lf 62129722499121) (lf 94568469331996))))) (node (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 1679555) (lf 1657386792661942320)) (node (node (lf 14027202705) (lf 16644472884) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 121510599237829) (lf 3358995)) (node (node (lf 18143619768329) (lf 16913031292) (lf 18143619768329) (lf 18143619768329)) (lf 11437512784544503578662) (lf 139103053766869) (lf 3244363)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 13208400242012121219110) (lf 3473789))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 15906480269) (lf 15168323762)) (node (node (lf 46731190509587) (lf 138550679928886) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 119311441748119) (lf 3326241)) (node (node (lf 972865490711117960) (lf 15033172047) (lf 972865490711117960) (lf 972865490711117960)) (lf 102816283967642) (lf 9298167940976811278492) (lf 3490135)) (node (lf 123708011454621) (lf 1613893) (lf 128108608659657) (lf 12886007872))) (node (node (node (lf 756688309946753158) (lf 98967589650476) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560081976655523119240) (lf 62128917192721) (lf 16980476124)) (node (node (lf 117110136283283) (lf 17047175226) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 136903762043033) (lf 3473717)) (node (node (lf 121506572230805) (lf 138552693194836) (lf 121506572230805) (lf 121506572230805)) (lf 8389140509) (lf 123709823844512) (lf 3424613)) (node (lf 12013838499) (lf 1026932878649893058) (lf 62129722662989) (lf 1106032))) (node (node (node (lf 1302663) (lf 138550008840236) (lf 1302663) (lf 1302663)) (lf 95119232770189) (lf 14295916691) (lf 3350935)) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 1810525) (lf 3506497)) (node (node (lf 10805829787) (lf 15301738596) (lf 10805829787) (lf 10805829787)) (lf 106115691372719) (lf 1603340847750594628) (lf 3457393)) (node (lf 55528894341157) (lf 1477220814650114056) (lf 62129856929895) (lf 10201194520)))) (node (node (node (node (lf 1409359877) (lf 13892812828) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 1679437) (lf 974931)) (node (node (lf 82814444134824463330082835) (lf 105565330604086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 990910679573217428) (lf 3195157)) (node (node (lf 1261021641035644936) (lf 116561655005256) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015642841239) (lf 139103322218709) (lf 3244369)) (node (lf 87046200935750735069642768) (lf 106115624206496) (lf 128108608643239) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 8486322024707295297670) (lf 778319) (lf 16712007896)) (node (node (lf 46731190542357) (lf 13087752250) (lf 46731190542357) (lf 46731190542357)) (lf 62125695639569) (lf 972895731106496662) (lf 3309863)) (node (node (lf 102815008792731) (lf 2031695) (lf 102815008792731) (lf 102815008792731)) (lf 8389140539) (lf 52232909938719) (lf 3244383)) (node (lf 123708011454609) (lf 46734143692805) (lf 136904835899593) (lf 13422878792))) (node (node (node (lf 95118293082253) (lf 11543273516) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 123709085556881) (lf 16980476124)) (node (node (lf 117110136348821) (lf 12885549120) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 136903762026649) (lf 3408183)) (node (node (lf 990879889489084564) (lf 126458199326806) (lf 990879889489084564) (lf 990879889489084564)) (lf 8388976669) (lf 1859683) (lf 3359079)) (node (lf 15235113123) (lf 56630687899719) (lf 68726792429645) (lf 16912539772))) (node (node (node (lf 927837191354318982) (lf 105565196386356) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577765) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 3557072917) (lf 68725718605909) (lf 3227973)) (node (node (lf 12819095707) (lf 15435956326) (lf 12819095707) (lf 12819095707)) (lf 140200686117023) (lf 130307766132963) (lf 3359091)) (node (lf 88255274414894044026257412) (lf 128107668906183) (lf 140203773452463) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 14027432133) (lf 1007667)) (node (node (lf 14161191059) (lf 13893025846) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 1761367) (lf 3408153)) (node (node (lf 119307280507029) (lf 126457259802696) (lf 119307280507029) (lf 119307280507029)) (lf 100617260679318) (lf 139103322218653) (lf 3424597)) (node (lf 106113677910169) (lf 565315) (lf 131407143526567) (lf 11543085063))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 10920688686960707141640) (lf 1958095) (lf 16712007896)) (node (node (lf 46731190509573) (lf 116560715481146) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783085) (lf 119311441764553) (lf 3424553)) (node (node (lf 981871590655615122) (lf 2080847) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959791645) (lf 53332690051153) (lf 3408225)) (node (lf 8265006124671624741008) (lf 97926090784102505085681668) (lf 1117020815994978472) (lf 14362001415))) (node (node (node (lf 647185) (lf 13892943916) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 1728595) (lf 17114710206)) (node (node (lf 954862087519248530) (lf 123158187999296) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282405043) (lf 136903761928345) (lf 3244349)) (node (node (lf 1302559) (lf 17047404630) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 7181492323) (lf 3539303)) (node (lf 55528088969251) (lf 127008023060679) (lf 139104127590573) (lf 92369177608216))) (node (node (node (lf 5435957257) (lf 12080242740) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 51132995510293) (lf 3227913)) (node (node (lf 118209782210711) (lf 15301640259) (lf 118209782210711) (lf 118209782210711)) (lf 12148162708) (lf 53332555767837) (lf 3342663)) (node (node (lf 53328528793629) (lf 2031728) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866543) (lf 1062977070778040516) (lf 3252619)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 62129856946257) (lf 138548666662936)))) (node (node (node (node (lf 319495) (lf 138548935098396) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 15906480325) (lf 13651140118577370775602)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 12618104422856248672326) (lf 3522841)) (node (node (lf 7969714099905612644488) (lf 17047289928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911276715) (lf 139103053652125) (lf 3359063)) (node (lf 106113677893785) (lf 1614019) (lf 1044962122311188646) (lf 12214919222))) (node (node (node (lf 79791760605864921497911300) (lf 11275206696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1333091880732491784) (lf 62128917192781) (lf 8389615675)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 136904298930391) (lf 3309867)) (node (node (lf 6241361941) (lf 125358553464916) (lf 6241361941) (lf 6241361941)) (lf 4362510365) (lf 1585320401457250336) (lf 3514795)) (node (lf 6644080675) (lf 125907840344261) (lf 62129722712165) (lf 15301640199))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 6107619411) (lf 3227907)) (node (node (lf 30238650343447) (lf 16644571200) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 14832853203) (lf 3375425)) (node (node (lf 4228112407) (lf 16644833376) (lf 4228112407) (lf 4228112407)) (lf 106115691405495) (lf 15504007331) (lf 3285391)) (node (lf 55528357437477) (lf 1646665) (lf 138554371768492) (lf 102264782405656))) (node (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 12544200348022960848916) (lf 3244303)) (node (node (lf 7896026205551489900678) (lf 1597552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499191) (lf 68725718556701) (lf 3457353)) (node (node (lf 18143888220177) (lf 2081016) (lf 18143888220177) (lf 18143888220177)) (lf 7084410014100092207262) (lf 1062977070777794724) (lf 3375485)) (node (lf 125906229469349) (lf 647245) (lf 1657386792662171728) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f24c1c3c10919 0xc22276c4ed0a56 0xd5c4c2c4a10c3a 0x161a1abc0e70a5a) (w 0x10324c3c2130bd6 0x128a4c4c50b0a3e 0x2636316898b81c6 0x22dc4c7c3ad08f1)) (q (w 0x1ba4c8c8b1117a 0x1b024c9c1a5032a 0x1b12360c67b0ef6 0x1b3418449958f06) (w 0x197c3bb8706932f 0x10324ccc001080a 0x1c524cdc5030a26 0x267e370899d8f06))) (q (q (w 0x268628385190819 0x12ca374c6710dd1 0x1da43a449a388d2 0x15a44d3c6c7134b) (w 0x4330865e9353 0x19743be867c8cc3 0x1b8a4d5c00100be 0x7242b049ad8ef2)) (q (w 0x26c60038202935f 0x1b7c4d9c78d0d99 0x26de3c6874e936b 0x18ca4dcc46d0c4d) (w 0x1e0c3c049bb899e 0x9d40e2825c8f03 0xac04449bd84f2 0x19be337871a937f)))) (q (q (q (w 0xbda38dc4c71221 0x118c25949c1813e 0x66c0d7806e9387 0x271e0e5822e938b) (w 0x199e02f86670d09 0x13c13c46858dee 0x272e27386449393 0x18ac2c3861b0615)) (q (w 0x273e06782fa939b 0xfc33d877b0ce5 0x1dbc30f49d180be 0x6ae0d5806e8edf) (w 0x19524e9c66f0d91 0x1e0c34b49d586d6 0x1b1608786c513af 0x1b2a4ecc4630955))) (q (q (w 0x16f432446cb8ce2 0x2776232862693b7 0x189a4efc7790e45 0xb5c18a49e188ce) (w 0x1b5633886d493c7 0x279616e80c705ed 0x12ba4f3c7810ec5 0x1e0c39b44af88c6)) (q (w 0x1cf639f873c93d3 0x169431849eb8dce 0x15c62b8862693db 0x192a4f7c3530ca9) (w 0x268432549f18a3a 0x27ce288848e9343 0x120e31084830af5 0xc4c18b817101f5))))) (q (q (q (q (w 0x19f43be870493eb 0x1a524fbc05f080a 0x434366c6cd0f1a 0x27ee3c6876093f3) (w 0xbd44fec1c90c4d 0x122432549ff85b6 0x280e25c86329403 0xc2c502c9b30d65)) (q (w 0x2826311857a940f 0x18ba505c5b10c71 0x13144a94a0d8b4a 0x16bc31c4a0f89ae) (w 0x22bc3d1800c9423 0x1d1e3bc8746915f 0x1ba509c4670139 0x3250ac7b51246))) (q (q (w 0x135c31c48ed91da 0x28662d98638942f 0x192250dc5d70c9d 0xaec46e4a1d8bae) (w 0x1b841c34a1f90c6 0x90a334c7450cd2 0x1c52510c2bb03f6 0x288e2a089e993d2)) (q (w 0x289616e80c105ed 0x91a513c5b3142d 0x139c3264a2983fa 0x28b622c847c9457) (w 0xf2a335c66b0e71 0x105e1fd83f9082e 0xbd2517c3650ca9 0xcdc4624a3185b6)))) (q (q (q (w 0xd941914a33869e 0x28de0f982f4946b 0x1d8c3a2c7830e89 0x28ee304856d1473) (w 0x1d8a51ec2b900dd 0x182451fc7150f06 0x10cc21a83fa9483 0x291633686c69487)) (q (w 0x291e144816b00dd 0x1c62524c7630c11 0x1ba525c7490ed2 0xb24183436386c6) (w 0xbc44d3856a949b 0xe7c1d083f8949f 0x294e1b5865294a3 0x29560d684d50249))) (q (q (w 0x115252bc2c905e1 0x29661fd83f9077a 0x1e1a31cc4cd0c71 0x296420b4a5b8ed2) (w 0x29762cc865894b3 0xfe41fd83bf08a9 0x107432343bf9486 0x16f451543fb883e)) (q (w 0x297e0fa82f49457 0x15da530c1f505f5 0xa3c03745778ab6 0xb9c172800c94c7) (w 0xcf41a0886694cb 0x29a61a087f694cf 0xc52535c9d308f9 0x27ec3a74a6d86be)))))) (q (q (q (q (q (w 0x27ee27a85408e9f 0x29be1b6836f00dd 0x268440f4a71871a 0x29ce226854c9343) (w 0xc5253ac5170c95 0x139c3254a7786ea 0x29ee15a806e94f3 0xc8c193816b14c5)) (q (w 0xe2a53ec16714c7 0xd841b14a7f8572 0x2a0612b832686c7 0x1ba541c12f064d) (w 0xe4a542c37706f2 0xd1442e4a878576 0xcac4624a8992c2 0x2a362d986309517))) (q (q (w 0x1012547c3710641 0x28e430447058e0a 0x2a4e1eb84b29523 0x2a3a54ac5bd0c9d) (w 0xdcc1914a8f84aa 0xdce547806f025e 0x1c5a54bc2570641 0x2a663c287178ef2)) (q (w 0x2a6e44381e312d1 0x2a761f3807707c9 0x6ce0d980630371 0x17d414b82910641) (w 0x2a7e2a885688373 0x2a86041828b00dd 0x189a551c3d713b1 0x169c2bd4aa588c6)))) (q (q (q (w 0x1ba553c55b0782 0x1d7c36d4aa98106 0xb6417a46db8d02 0x24c27081369557) (w 0x2abe211840c955b 0x2ac616f835f0645 0x8ea38fc78d0e3d 0x83c11c4ab3841e)) (q (w 0x2ade0718956956b 0x2ae6315820f060d 0x156c1eb85a70b3d 0x2af607983169577) (w 0x6aa55fc44107d1 0x184c2b441998332 0x2b064d686988357 0xc1a34ec73f0d39))) (q (q (w 0x9e2561c20b06b2 0xf0c2be4ac580a2 0x2b2605a847c958f 0x18ca565c05102a9) (w 0xe40894acd89aa 0x18ca568c183159f 0xeb42404ad3898e 0x2b5e1d68a2c95ab)) (q (w 0x2b662b5861908f9 0x2b6e2a885c90ad1 0x2e456ec4f715a9 0x2b860c5810c95bf) (w 0x432571c3ad0ad9 0x15442b345398a72 0x2b9e3a286b495cb 0x275c38a4ae98ada))))) (q (q (q (q (w 0x1ae43b4869a8e2b 0xe411f811313af 0x1c1c2024aeb855a 0x2bb607a83168e0f) (w 0x1bf2577c4410a81 0x62c1f58387135a 0x26b435b4af18882 0x2bce11f89ad870e)) (q (w 0x2b424f5c9eb0a81 0x10842be4af5815e 0x2be610082fa95ef 0x1ada57dc1ff05e9) (w 0xd4c1c646b78ef2 0x19b435c4afd82ea 0x2bfe26b86328cdb 0x18ba580c05104ed))) (q (q (w 0x33c17b4b038b56 0x2c1e06682f6960b 0x1a7a33ec67d00bd 0x1de434c46718ce2) (w 0x1de439c8aee8d3f 0x296c3a446998d32 0x150252dc6450e93 0x1d242b34b098306)) (q (w 0x1b06360805e8e93 0x2c2e15f82b700dd 0x15ea586c3cf0b11 0x18b41844b0f8b62) (w 0x8644fa4b1181c6 0x2c5625f86329627 0x11ea35cca450d71 0x2b92522c2f10c3a)))) (q (q (q (w 0x78c52b4ae5875a 0x37c06d89aa962f 0x405081909633 0x1ddc3bd865f0d46) (w 0x197e02f867f0cf6 0x18da58dc61508f5 0x13d423d4b1d89a2 0x155c2ac8998963f)) (q (w 0x2c8e2f389989643 0x2c842c485850422 0x1141fc4b25875e 0x159a022c4d70b66) (w 0xeb423e8b279496 0x1ce42a04b2988b2 0x2cb64f889809657 0x2cbe4c0834111c5))) (q (q (w 0x2cc628d85090819 0xbea599c32f118d 0x24e45984b358c4a 0x26243254b319216) (w 0x242c49c832d1042 0x2cde22183e89313 0x242c49c899b0c95 0x2ce626686329337)) (q (w 0x18ca59dca2b0ad1 0x2b9c2b44b3d89a2 0x8fa59fc551156a 0xb6417d4b4183c6) (w 0x101638484049687 0x1c2658886cd0221 0x46603e81190091 0x2aba5a2c2bb0715))))))) (q (q (q (q (q (q (w 0xe8c325864909be 0x19ae3358722955f 0x1c7c37c453d8a7a 0x2d1e1f2849f0e47) (w 0x19da5a4c55f0c4d 0x36c08746778eee 0x1bbe3bb86ee9697 0x196e3bd865b0001)) (q (w 0x2d36027819d02a9 0x2d3e22f852b093d 0x9c25a8c25703a1 0x12b25a9c1f104ae) (w 0xdd432a4b5581b2 0x2d663d1806e96af 0x149629484090a49 0x87610e85ef0b39))) (q (q (w 0x259a294c4410c11 0x128a5adc5d10b9a 0x29bc32a4b5d88b2 0x2d86228854a96bf) (w 0x20ea5b1c2c11479 0x2ae25b2c1e703ba 0x1ba5b3c65706a6 0x1ba5b4c36906ce)) (q (w 0x116423d4b6b82e2 0x186423a856a96db 0xbc435c823888eb 0x2dbe1eb84aa8d73) (w 0x29bc03782b7071d 0x2dce1b2838e96e3 0xf2a5bac353071d 0x13c0a643cb873e)))) (q (q (q (w 0x2de6270832296ef 0xb2455c4a6594ca 0x2df60f1885e96f7 0x17a340c75f0d01) (w 0xabc36dc35d0db6 0xbbc11f475f8542 0x2e0653788c696ff 0x2e0e1b2893906c5)) (q (w 0x1eb63d687b30819 0x200a3d9c0d7023d 0x181a5c2c34d066a 0x1e344cb4b878bca) (w 0x18c1c1499786a6 0x69c1c9438380ca 0x15fe0fe857e9713 0x2e2e33d877b0d45))) (q (q (w 0x17a5c6c65711c5 0x179432c4b8b9716 0x11e25c8c607171f 0x28bc4bd4b9388ea) (w 0x2e5e1b28656972b 0x259a1b9c2df06e5 0x78c3f74b9983c6 0x22d45ac4b9b8fae)) (q (w 0x1f4c49c8b6896b3 0x9c1884b9d86d6 0x1bc16f8311804a 0x19543fc4b9f96b2) (w 0x108c21282749743 0x2e8e4ea8868884b 0x1dba5d2c1d314ad 0x4c4191476f8f1a))))) (q (q (q (q (w 0x2ea620d8088974f 0x2eae2b4861b05e1 0x291a52eca5d0635 0x9741384a478106) (w 0x197632e8000975b 0x1a4c340c68100bd 0x116407184a08d27 0x2ec61eb859a975f)) (q (w 0x2ab25d9c5510b0d 0x8c08c4147828e 0x2ab614882588233 0x3f2026c0230099) (w 0xe841ed40fd804a 0xf661d083d887b7 0x15821eec3a107b9 0xe944d74561874a))) (q (q (w 0x17d621b85f4935f 0xf222f8c4370be1 0xe7c1e343c9873e 0x11be1d1846e878f) (w 0x8a2117c027045d 0x10dc2f94229804e 0x8ae013822a8be7 0x271a116c0270459)) (q (w 0x9407f49c7851a 0x3e601280f881ff 0x3ea080c0250201 0x10cc22940fb804a) (w 0x10ce219845488a7 0x11a024c0230091 0x8c02540478046 0xf161cf83c48097)))) (q (q (q (w 0x2a8222ac2db14bd 0x740744aa1886e 0x3ae00e80ea81d3 0x1122225c42b0895) (w 0x841e844498856 0xf4e01083d287a3 0xea1eac02107a9 0x6c01e403b8036)) (q (w 0xfe00d803e807b 0xeea1dbc397076d 0x10bc29843bb872e 0x14ce21785328a63) (w 0xee22f6c4310bd9 0x7c10b43b9872e 0x85600f8214842f 0x2a3a530c2db14c1))) (q (q (w 0x18ac4c34a8f85be 0x2ed616f8314930f 0x27421bec37d0ca9 0x294420b49d18036) (w 0x1b60368a7c882f 0x2c820dcc4370371 0x18b41ab4a7d873a 0x268640489a086af)) (q (w 0x1d7a58cc01d1631 0x102c532475f855a 0x29465288a5894cb 0x252cc3a91649) (w 0x198c00046658cca 0x198e33f805e8003 0x17a33dc67b00bd 0x1a2c047405f8d06)))))) (q (q (q (q (q (w 0x1a0e344808e8cff 0x23a343c687011d 0x1a840b2408f8d1a 0x16ee3ac85ba82cb) (w 0x187a344c7710c3d 0x1dd430f468b8ee6 0x1a1e3c686868c3f 0x1bfa2ddc78d0b75)) (q (w 0x1da43a9468d8ed2 0x1bfe3b487668d43 0x1c9a380c73f0e01 0x1cfc33f47278e7e) (w 0x1a263c186888cff 0x1a0a37ec7790df9 0x1de434546838ef2 0x1af637586bc8d17))) (q (q (w 0x1caa047c6eb011d 0x1dec33d46eb8ef6 0x1a3e3be868e8cf7 0x1972395c77d0eb5) (w 0x1df4382465d8efa 0x1bd63bb86f48e0b 0x2356c7770d59 0x1ccc02f40018e66)) (q (w 0x19e636e867880bf 0x1ac2353c6dd0d4d 0x1b7433246b18dba 0xe961d2800c8ccb) (w 0x321cfc39f0019 0xe8c0064407880e 0xe561ca800c8747 0x321d0c3a10019)))) (q (q (q (w 0x1ea4006440b8816 0x1cce474800c8dbb 0x3239fc8e70019 0x20b4006475390a2) (w 0x1d6e485800c8eb3 0x323b3c8f90019 0x23ec00647699012 0x1dce478800c8ee3)) (q (w 0x323bac8730019 0x224400647779196 0x1dee481800c8ef3 0x323bec7e30019) (w 0x23d40064783920e 0x3647f800c8f1b 0x1032004c0090819 0xe641e8400b8016))) (q (q (w 0xf4e1cc83d287a3 0xf421ccc39907a9 0x10b41e943d1885a 0xe66216839887a7) (w 0xf621eac43507b5 0x10d41ee43d9886a 0xf7601389c687b7 0xe821cac7ab0729)) (q (w 0x6436e43a18052 0x10d63d88732881b 0x1d4a36ec7af0e7d 0x1e543ac47338f32) (w 0x1d4e3e9875a8e7f 0x1da23acc7c10ecd 0x1f0c3b8475b8f26 0x1da63dc87728ecf))))) (q (q (q (q (w 0x1dd23b8c7b511d9 0x1e9c3bb47738f3a 0x1dde3cf87788eeb 0x1df23bcc7cb0ef5) (w 0x1f3c3c1477b8f1e 0x1e0e3de878c8efb 0x2eba006c7c70019 0x19c036478d8c5a)) (q (w 0x1e4e40789a080db 0x29621dfc3bf14a1 0x243ba47a98c56 0x1f8e1cf84928f6b) (w 0x102a404c0090ee1 0xb9c1934135826a 0xc2209ac40b026a 0x78c40b482d8592))) (q (q (w 0x189424948518ff6 0x4d4172832690e7 0x4bc192413589c2 0x20fa448c36300de) (w 0x284a465c83b0b8a 0xafc44848e785ce 0xdd41904891856e 0xb3c33048e985be)) (q (w 0x4cc55848ed859a 0xb9c172840a91e3 0x23e64ca86ce91eb 0x1bc02082bd0485) (w 0xc5c18980f106e2 0x10616f81f10432 0x3c61ca84351355 0x86615185c113ed)))) (q (q (q (w 0x23ee0b680990201 0xb0a47fc1df047d 0xd0c425490380c6 0x107c1e24907865a) (w 0x26862bd85791217 0x200a4e3c5a50ab6 0x241e48387fd0656 0xe62509c1df15b5)) (q (w 0x1d92528c42d0d0a 0x2c863048a598d6e 0x2caa592c2a70c11 0xebc2404b2b8d3e) (w 0x2ede1038b18975f 0x2ee600580090ef1 0x2eda5ddc4e90a65 0x2c4044bb78416))) (q (q (w 0x2ef601c8abe9013 0x2efe00580090eb5 0x2f060058009115d 0x24725e1c3d707e9) (w 0x23125e2c9550986 0x2bd25e3c81f065a 0x2f260c184f70d32 0x15025e5c5bd0c11)) (q (w 0x110456783eb08ee 0x2c3994bcd8072 0x62c5e64bcf8012 0x1bf439e8bcc97a3) (w 0x2f4e21f89f6979b 0x2f5616e80c305ed 0x1a3434d4bd78f06 0x2f6e16d877c97b3)))))))) (q (q (q (q (q (q (q (w 0x2bc601c82ad15e1 0x16ac5eec4c30c5d 0x2f864b9891d17bf 0x23125f1c5c915c5) (w 0x30c3bc4be58652 0x2fa635e870297cf 0x1dca3dac00b0f69 0x11ea5f5c00b0012)) (q (w 0x12fc2a34bed88ba 0x117406d868697df 0x2fc6016823a8d0f 0x44a5f9c039047d) (w 0xbc25fac0330312 0xafc5384bf791f2 0xeb456c4bf98726 0x2ff62618a1097f7))) (q (q (w 0x14e63c6853908f5 0x2afc0bd820b14a1 0x2fd401c8acf0476 0x1b1c34e87010cda) (w 0x2acc05a82f10d92 0xbc4363866d0072 0x81411d4bff816a 0x300e2a885889803)) (q (w 0x14e2602c6fd0ec9 0x1b2438f869d0cde 0x14e607184590d86 0x300e315820f1805) (w 0xcc33186f507a5 0xd6c1ac820f0072 0x2c4418584a3021e 0x1b244d9871f0d3a)))) (q (q (q (w 0x38c31682d10d86 0x14c437586a2980f 0x1374019815d0322 0x11ec087810d0f1a) (w 0x1b4c4ce869d0e4e 0x57607184590d9e 0x1952351c4390a91 0x1bae1158651052e)) (q (w 0x1012604c5e50c01 0x15aa605c4e909e6 0xa2c2f94c0d875a 0x17242208a3a981f) (w 0x1bfc6044a3b854e 0x303e60786529813 0x304605480bb1331 0x166c2cf82950be9))) (q (q (w 0x305616b82f49827 0x1b8c37e869f17a1 0x15e25e8c6e70e7a 0x8aa60bc55b0b4a) (w 0x13dc23d4c198526 0x30c3ba4c1b815e 0x307e39e876a983b 0x1d943b586711799)) (q (w 0x2f3622086070eda 0xc5c14981c30455 0x308e38f86949843 0x2f441c34c258942) (w 0x1dda5e8c2ad0316 0x225e44b800b0012 0x309e0c581811029 0x1804614c5e50ca1))))) (q (q (q (q (w 0x30b604880fa9857 0x30be189831702e2 0xc5c04f80d9021d 0x8f40e9820505f2) (w 0x15a2618c2d7047e 0x21e45f54c3383be 0x1af43388c3090f3 0x30d64d2856897d7)) (q (w 0x30de34b899d15a9 0x2bd261cc7450df5 0x30de05784f7186e 0x2df261dc6a10d8d) (w 0x16ac46d4b7d83ba 0x23443da4c3d919a 0x16ac2a888be8f6b 0xe341b48b0a91a3))) (q (q (w 0x18745644c3f8726 0x1d2c365866f05e2 0x2522620c56b0e9a 0x2e3a621c3530caa) (w 0x18c1624b8f86a6 0x8142ce4c4580d6 0x311e2b482390a9e 0x312622d84e908f5)) (q (w 0x312e2df85530ad1 0x25fa626c09301a9 0x219a627c8a513aa 0x1f3c49a8331187e) (w 0x28462688a1098a3 0x1df2629c32911c1 0x207c0fa8c558186 0xcb460a82f710ce)))) (q (q (q (w 0x2c0a62bc2d70656 0xa6c1c94c5989a2 0x31761b5838c98b7 0x1cfa62fc1e317f5) (w 0x1c1a630c00b0012 0x20cc6304c638b8e 0x6465c581909067 0x11ec23e84130771)) (q (w 0x19f4376865d08ba 0x58408643b98cf6 0xe5c23e4b8b82f2 0x104c23e4c618736) (w 0x10bc29f441388f6 0x159411c4c658856 0xa8430386090506 0x8e42b2860098cf))) (q (q (w 0xa161508281050a 0x31a61d183a50c4d 0xbda635c5d712cd 0x15642c44c6d85ae) (w 0x2174100895898df 0x19f42f4870698e3 0x1dea639c65d0cc2 0x4411e4c758186)) (q (w 0x2b140054c778472 0x30c4574ac583ea 0x31ee0eb856898f3 0xb4c18581050479) (w 0xab44264c7d840e 0xd4c3294c7f854e 0x30ae37f8c2a9903 0x3203dc07b0725)))))) (q (q (q (q (q (w 0x24b6496800b0012 0x248c4044c838bb6 0x2c004877c9013 0x29423e4923926a) (w 0x1594202866508ba 0xc522b2c5c70b7e 0xd6c18445c786d6 0x17a62f48600990b)) (q (w 0x321e11f81bd0479 0x322601681e5047d 0xe92645c55d0af9 0x61c3314c8d8aba) (w 0x7be35481ee991f 0x1aa61838bb70611 0x27da648c4690c4d 0x1efe49488f70f7e))) (q (q (w 0x23de2ad85a70af1 0x17fa63dc55518f5 0x11e2649c42b0862 0x1dda64ac39b072e) (w 0x10bc29d4c9785ba 0x172c3224c998856 0x1e0a64ec4fd1937 0x44264fc8150186)) (q (w 0x11e2650c17b01be 0xb4455c4ca388b6 0xcbc19a886e994b 0x32a616e877a994f) (w 0x26741da81e515b1 0x80417a4cab8e8a 0xb7416d88ae995b 0x1672658c2f5195f)))) (q (q (q (w 0x8f2659c55f044a 0x155433043018602 0xa842f44cb58e0e 0x7be32d81ee8bd3) (w 0x321265bc6190b11 0x2b0a642c2d101be 0x154c2b34ac385a2 0x32ee06187709973)) (q (w 0x230265ec39907d1 0x272265fc8bd0b8a 0x30c3b34cc1857e 0x1c5c2404cc39032) (w 0xb743134cc58f0a 0xd643314cc788da 0x27c23e435986b6 0x159c0e9861905fa))) (q (q (w 0xd6e38b87470ada 0x332643a85ab1105 0x305417b81f51839 0x1bf43c24c1d85ae) (w 0x13d4220864507d6 0x332e2e28039075a 0x3336223818913f5 0x333e16e82db0ef1)) (q (w 0xbe2668c68d0e31 0x33143224cd385ae 0x30c17d4cc589ea 0x1ff45ea873299ab) (w 0x336658a885c99af 0x15c460a4cdb90b6 0x804399457185ae 0xbdc17e82dd05b6))))) (q (q (q (q (w 0x11ec05a888a99bb 0x13d432287850e2e 0x242c2bd4cdf88b2 0x17bc11481c3182e) (w 0x242e2ad859f0b36 0x12cc07c81710719 0x242e2d2890a982f 0x33860578181159d)) (q (w 0xeb42b3861908f1 0x339638a810e99c7 0x12fc3174ce788fa 0x33ae14a822899d3) (w 0x30ca676c59f0b36 0x74c11b4cef8ba2 0x27c18b8cd3040a 0xb5c088811301b2))) (q (q (w 0x33c62f28584846f 0x31e4679c2dd05ed 0x32c40fa8cf5915e 0xd1c436884b1006) (w 0x290267bc341068a 0x1a7c39c4a418882 0x11045958ace99f3 0x3841048c729657)) (q (w 0xebc1d4844501ba 0xfa45ae85890b0a 0x1c0c394875707ce 0xfaa67dc3cf0072) (w 0xeb430985671872 0x110401c85c51996 0x33f66578cac9997 0x101229ec53d0f19)))) (q (q (q (w 0x1e36322863b0c7a 0x33fe16982d50cb9 0x77c15385c9167d 0x38406e89aa9a03) (w 0x1c1c29786629a07 0x128c25284610cc2 0x117c23089988a5f 0x341e16b83169a0b)) (q (w 0x342601680ab0225 0x162c685c6a10da1 0x2f12686c20f1572 0x3e25e2cb6d15aa) (w 0xf542594d0f82d2 0x247456888430b5a 0x36407189550986 0x34c16b88a7021a))) (q (q (w 0x27c3e78625012a 0x1fdc4b081830276 0x25e2069c71d0ce2 0x2554261891d15de) (w 0x1c5c39c84f701c6 0x1c743388183021a 0x344e1b589809a23 0x110468aca2315a9)) (q (w 0x16c44bc891d12d6 0x1fdc0c1809f0b66 0x25aa68bc96109ee 0x2b3c5e2891d0b5e) (w 0x1d0439b8671133a 0x17ac0dd8d029a33 0x81414985870456 0x342406c8315062e))))))) (q (q (q (q (q (q (w 0x34c4db8671021a 0x2f1431487130e3a 0x25cc4b589550aa2 0x24742d585af0986) (w 0x25e42a08441088e 0x11c449989050f9a 0x13dc68b88431a32 0x1fdc04f89610306)) (q (w 0x11045118bc481a7 0x16cc2d8891d12d6 0x13b43834a2392f2 0x78c1788c4b11da) (w 0x30844f1443f887e 0x10fc44482d719a6 0x26940868d0901b2 0x1c7438c86cb0ce2))) (q (q (w 0x130c4b58955178a 0x110448e85ab0b5e 0x210c0698d190a82 0x24cc48287cd1446) (w 0x13dc0c180af0206 0x2f12069c96112f2 0x10fe27b80af1a22 0x25ac2d78bc91239)) (q (w 0x25aa276c979087e 0x13b442185b1087e 0x34e4b080d3114e 0x43221fc68507a1) (w 0x18ca276c69d16aa 0x82459140d381a6 0x2382342c5890b0a 0x83421f48ed867e)))) (q (q (q (w 0x310221fc5870b0a 0x75c2b24a2383c6 0x2cf42da4b238ace 0x158c11880d30b02) (w 0x29ae53582f096ab 0x78c511861b0c32 0x2f1658a89549447 0x3086057866f145a)) (q (w 0x13c430c81e51645 0x2bc240847d17f6 0x30c44534b23875a 0x43c0ba8c5b01c6) (w 0x2554620c039159e 0x19c467088e1162a 0x1aec3a58b230e3a 0xeb451188891842))) (q (q (w 0x2d544b985ab123a 0x2bc49989050f9a 0x278a591c97901a6 0x29f43424b559a26) (w 0x24740578c408d0b 0x1aec591896b0b5e 0x2d544534c2192aa 0x1c7c5ae80d901c6)) (q (w 0x18a41e78c210d2a 0x25cc0698b1512aa 0x25ac2d7891d0b4a 0x229a5aac8891646) (w 0x8f40e9820f182a 0x23840c082ad15d6 0x25e4057888916aa 0x247401c85a512e6))))) (q (q (q (q (w 0x1aec591896b0b5e 0x37453e8cfa95d7 0x104c5ae84f1075e 0x11641e78b6d145a) (w 0x1c7c33880af0c52 0x104e34b899d0d2a 0x24cc48287cd178a 0x2d5625f84b089e3)) (q (w 0xb7c5364c2181b2 0x229c62888c514db 0x364610895501c6 0x13c4567810f02ea) (w 0x2bc575833f11c2 0xf544b9897901a6 0x247401c85a50f9e 0x13c6591896b0b5e))) (q (q (w 0x2db41f484e70d45 0x2d544aa46a3879e 0x43c0ba80d90d46 0x19bc01c80af159e) (w 0xf54278869d0e02 0x16942d78973123a 0x34c3e78b2312d6 0x1a8e0fd8aaa89e3)) (q (w 0x1a342c285f707c9 0x28b43898719136e 0x154431483cf1652 0x25ac5e285f7875a) (w 0x16b42d8891d12e6 0x25e427888430b66 0x2762069c0af01a6 0xb9c5d344f18972)))) (q (q (q (w 0x2a5e1728a9693b3 0x29aa575c9d90efa 0xbc2535c0110026 0x292c2b641eb83d6) (w 0xf42591c3ad15aa 0xa543294b558de6 0x21325d3c293052b 0xce44028bc5983a)) (q (w 0x3076455833b194e 0x308662b83291111 0x33da620c6ff0dc9 0xcbc4364c51865e) (w 0x192a62dc34118af 0x14645e04cf78a1e 0x156c2cf4cfb8a0e 0x344645a8bc09a13))) (q (q (w 0x33c64db8cf10ca1 0x344e1f288c70df2 0x1cea68bc2ad17e5 0x307c3044d198d1a) (w 0x7cc4574d1b8a82 0x8fc4eb81109a3b 0x18c2690c0391a3f 0x30644f14d238b62)) (q (w 0x2ae44da83869a4b 0x34a60c1810c9a4f 0x2c4a67dc8b519f5 0x261c58c4d2b85b6) (w 0x34be4f783089a5b 0x192a698c0e31a3d 0x61468d4cfb99f6 0x180268dc4f70882)))))) (q (q (q (q (q (w 0x132c3194d339882 0x34de06088ae9a6b 0x34e622c84711321 0x2f02511c0b51445) (w 0x2fca69dc5130a06 0x34fe3a68d3d8d7a 0x34ee32588b51a75 0x2b8c2b488d11161)) (q (w 0x3506525847891a3 0x195432882970be5 0x1b4a6a2c8c71a87 0xeb45114d478cde) (w 0x35261538bf29447 0x352e0718039021d 0x14e605a8539162d 0x43a6a6c99d0e41))) (q (q (w 0x18ba6a7c30b0d9a 0x147c5e04d518972 0x2f0632588b50a16 0x2f044018bc91181) (w 0x280c26188b71162 0x354e69d88bb0c66 0x31e26aac9d5118d 0x31b44364c7983f2)) (q (w 0xe4a6abc09f016a 0x356e0d18d598582 0x28f60c98a3d0715 0x2bc0c184f71a29) (w 0x28f26aec4411a2b 0x356c4638a7114de 0x280c45b8d5d1006 0x16cc45e88c11162)))) (q (q (q (w 0x1e8c6a988290b62 0x18c469d88bb116a 0x19441b685f2947b 0x354e4638a718caa) (w 0x28f651e8ad30fbd 0x74c0f182f510d9 0xf3c6894d5f8ad2 0x15441d684410c52)) (q (w 0x16b445e88c1117e 0x18c469d88bb0b62 0x133c45b84d71162 0x344e51e88b90c66) (w 0x34e26b0c5810b69 0x158c51e88b914f2 0x18cc26788b709ae 0x115469b82fc9ac7))) (q (q (w 0x78c0ef886d1096 0x276c4684d3783a6 0x1c644d28d3711a3 0x133c45b86311ac6) (w 0x344e68988290c66 0x344c45e89ed1aa5 0x34de26c86329a27 0x276c6af4d5387be)) (q (w 0x139c5b68719134a 0x22e46ab864b05ae 0x22fc2a888b70fbe 0x344c6a988b10b56) (w 0x22f43188d3b147a 0x179432888c69aaf 0x358e16389c09abf 0x1b544ce830b16da))))) (q (q (q (q (w 0x357c2c387570ea2 0x83c071864b09ce 0x22dc3ef8d57111a 0x22fc2a888b90c52) (w 0x344c6a988b10b56 0x22f43188d3b147a 0x1c644d288d08eaf 0x29e45b648d18c62)) (q (w 0x78c05a88d11aaf 0x22e445e875710da 0x22dc68987df147a 0x60c2098ace8eaf) (w 0x22c445f8803015e 0x1d5c2d785a51782 0x22ec3d088ad1166 0x28f445c86311a76))) (q (q (w 0x22dc4608d130fbe 0x20a42d98d368827 0x34ec68986310826 0x1d3c2c24413947a) (w 0x104e67d84128eaf 0xd4c2b4861b1621 0x1ad41c689b30e8a 0x347c11f81750d66)) (q (w 0x62c1c348d181c6 0x8dc177886c947b 0x19c435e81131a2e 0x110401c86090eda) (w 0x21b211bc18b055a 0x15a40e981e3182a 0x34de3b18d138e8a 0xd4c51e8d130dc1)))) (q (q (q (w 0x18042f288c70ca6 0x22f445f85511a6e 0x8dc45885af0b56 0x22ac1568d3b1176) (w 0x2f0440142378826 0x22dc4588d139a36 0x1f7c31989bb09ae 0xab469d88bb046e)) (q (w 0x276c31884131156 0x34ec68988ba846f 0x16f420988ab055a 0x108c3254d138c92) (w 0x357e32485e11a6f 0x306c6b2c71515c1 0x285c3ef80e3015e 0x359e5ee88b908b2))) (q (q (w 0x200c6b385ab1a89 0x22ec68988b11782 0x22ac11b888d1a76 0x133458142378826) (w 0x8dc67d88b68827 0x2f062e48600846f 0x20b267dc4410c0d 0x18c24dac387136a)) (q (w 0x20a46a28d138b5a 0xf542784237846e 0x13cc6084d3b8b5a 0x183c3544d4589d2) (w 0x78c54f4d678c3a 0x35ae0568ad09ad3 0x2f4a11bc2371181 0x18642c24bd3888e))))))))) (q (q (q (q (q (q (q (q (w 0x35be14d82429adb 0x12326b8c0c905ed 0x16fc6314d7388c6 0x16144db86f88b7f) (w 0x116424f4c6387ca 0x27a64f484789aeb 0x18161c38c410c09 0x35de1ed84c307a9)) (q (w 0x44a6bcc1fb05e9 0x2dfe35b869f16fe 0x1ce26bdc41d0795 0x27e44164d7d96fe) (w 0x35fe220853e93f3 0x64c6c0cb0b0715 0x20a26c1cc5d06d6 0x2341d480150d0a))) (q (q (w 0x264458f84790b62 0x26dc4ce8b5d169e 0x22cc37c86fb0e3e 0xf3c31487a1115a) (w 0x22dc27a84591162 0x22aa342c237118a 0x185c3224d559aaa 0x1c5c4d987850616)) (q (w 0x32bc17b4d858e26 0x21b46c28b1f013e 0x13d410780e30a72 0x361622c85c50c52) (w 0xfa26c3c66b093d 0x130c50c4d89879e 0x334666883ea9433 0x33f445e4d8b8902)))) (q (q (q (w 0x23142e685c51096 0x7f41224cfd846e 0x2d458f4d8d8b62 0x16cc31c4d8f88b2) (w 0x36462f586068c73 0x35526c9c1e30471 0x355611b88c518a2 0x159c6cac6130c89)) (q (w 0x1c5c4d287851b2f 0x11c427a89910e32 0xeb41ef85c50ac6 0x64c5b48d809323) (w 0x17146b44d818346 0x34e627a8d389b33 0xf926cdc6a10e31 0x39446084410f52))) (q (q (w 0x26dc34684a3169e 0x22cc38987190e3e 0x223431687a1115a 0x116445d83cf1aaa) (w 0x14b429589f68f53 0x361e6c3853a9b3b 0x2afc2f580371b3a 0x155c46083cf0882)) (q (w 0x1a3435085890b16 0x18b43d088ad1166 0xf3c6aa888d041e 0x5d408e4d9f9176) (w 0x110455f89fb0056 0x36431888c10d0a 0x367c392873b0946 0x2c7c04f84790752))))) (q (q (q (q (w 0x18b41e784f50f52 0x23141ef8d55111a 0x133c45b8459046e 0x1a1631984d51176) (w 0x12923d4c9b70b15 0xeb45a347238e46 0x133c0e189a0968f 0x156c506859f19da)) (q (w 0x264446049a18b4a 0x22ec45b84591323 0x8dc46284d5099e 0x22fc4d08633117a) (w 0x1e8c24b83d90d0a 0x1a1611883df1aaa 0x1f7c3428ad31171 0x2acc1f185888d0b))) (q (q (w 0x11e24d0c62b041e 0x67c5434d9f933a 0xd2c5c288ab1096 0x22da543c2eb18b6) (w 0x133c45c88bb1a72 0x8dc46284c709aa 0x32fa69cc6331a46 0x32fe11b88c50b62)) (q (w 0x368611b8c511189 0x22fc45e8a4b15c9 0x16b42d888b71a72 0x230431889bb19fa) (w 0x2a1c4624d3987be 0x30e41f24a87846e 0x2a1c4364da38ace 0x1f7c34288291a72)))) (q (q (q (w 0x2a1e38f8b5c8d0b 0x1f7c3428aff1161 0x34e60f18b3e8d0b 0x19c435e83010221) (w 0x182460283ea8603 0x294059865c980b 0x8f4502830c9b4b 0x38c1e78b5c9b4f)) (q (w 0x75c4cc4da98c56 0x18742514dab8b86 0x3e40b886549b5b 0x3e625584b108d6) (w 0x1a84185861b0b11 0x18ac39487250daa 0xc2c68585889b5f 0x36bc251861d0c32))) (q (q (w 0x36c631580e3079e 0x191405a8cfd10d9 0x1a144ce8781163e 0x231427a86190c26) (w 0x5c58c4db3846e 0x8ec1f58ccd04fa 0x1cdc1858ab9047a 0x36cc36786b50df6)) (q (w 0x12fc45b88bb0882 0x231445688b30972 0x22e401c862b046e 0x2234342820f1b62) (w 0x18cc2ac861b1aaa 0x31e417a40179162 0xb1c164886d05ee 0x33d263ccd55111a)))))) (q (q (q (q (q (w 0x34b2658ccb103f2 0x1d044db867117ea 0x1d846c84cf58e6a 0x34b458c89b70542) (w 0x7846a78cf5199a 0x21b45ff80b503aa 0x22f44018c791962 0x22ec66584411792)) (q (w 0x18cc25c84bf116e 0x1e8445688b3002e 0xe43158237118a 0x83c4588db11172) (w 0x23046aa888d0d0a 0x363c6a3830a802f 0x23025ffc0e30592 0x200c65888bd1b0a))) (q (q (w 0x1164367899d1836 0x130c45c8bff10da 0x134445d84cd116e 0x18ac1078633002e) (w 0x23146aa888d0d0a 0x270423d4c79846e 0x195c2f289cc9963 0x32c438989b7118e)) (q (w 0xc2c18682c706a6 0x38c5ff886d18f2 0x22dc45c845909ea 0x134426684c31176) (w 0x18ac10780170c66 0x35544468237118a 0x16ac26c40178d0a 0x40c23886310c66)))) (q (q (q (w 0x1a1424b8017117e 0x27364e0810e8caf 0x1d142b481d305e9 0xe467e89cd0d2e) (w 0x104c45e88b11182 0x5c45f868513da 0xb24436861b058e 0x195c45b8d55111a)) (q (w 0x3554446868501c6 0xeb44e08ce68caf 0x22f42658039116e 0x31644f686331162) (w 0x22fc34280e30cae 0x21b430e82c7002e 0x195e6aa888d0592 0x22f44588991116d))) (q (q (w 0x23144f68bdf1406 0x22e458a88bb046e 0x5c45f861d0cae 0x230466588bc8caf) (w 0x1a1411b88c50b4a 0x18c44c8c017117e 0x22c431984b9116e 0x22fc58a88bb17be)) (q (w 0x43a4e0c8b9002e 0x33e40884bff8466 0x82c10389aa98f3 0x182437f869a9357) (w 0x6241578cb18222 0xa1429686da99eb 0x1ce458883eb1afe 0x26cc336868d0dfe))))) (q (q (q (q (w 0x44434a869b0d3e 0x38c01c844119ea 0x26cc3af8b10850b 0x21b443989cc99fb) (w 0x1e3404f80a309ce 0x33f434a877f021e 0xeac33e86670cba 0x18241d383b118ce)) (q (w 0x269437f83eb18f6 0x22dc456866d0d1a 0xe42208cf51322 0x1714142817b01c6) (w 0x169445e8237118a 0x22fc46085ab1162 0x195c4e08631002e 0x1e846aa888d1b42))) (q (q (w 0x1b6a3bfc6851166 0x1b44588830b0416 0x33d4142817b0efe 0x36843d088b30882) (w 0x2234071862d0cae 0x16ac45880391aaa 0x22f42e286851382 0x22fc31888c10b4a)) (q (w 0xa1611b88c5002e 0x81c32f80ab0321 0xc2c08781110416 0x197e368869b0157) (w 0x22da362c6c5162d 0xfac3bfc3ad1a6a 0x22cc32f868d0f1b 0x18b432b87a1115a)))) (q (q (q (w 0xe46aa888d01c6 0x16ac45886851382 0x22fc31885a5117a 0x368414288bb002e) (w 0xe43bf8c048cbf 0x17142d588b10d0a 0x18c446085a5117a 0x8dc4628017117e)) (q (w 0x2c423bfc2851176 0x1b544c8c11102b6 0x1e324e6c0e30ce2 0xabc32f89cd0e06) (w 0x355444686570efe 0x22c434289c10072 0x23042d288bd0b56 0x22ec00b88bf0c62))) (q (q (w 0x272c2a2465f850a 0x14bc45b863b0996 0x22cc1d883e1075a 0x38c31687a1115a) (w 0x1a144e08d55111a 0x10f421c82851176 0x16ac458865f088a 0x1d3463d878b0e52)) (q (w 0x8dc46288c10b8a 0x22fc31885a5117a 0xdb44e2452f802e 0xe2c1c988c70eff) (w 0x77c4258b0b0f1b 0x1640ab852f0ada 0x22f42e288b50f46 0x22fc31888c10b4a))))))) (q (q (q (q (q (q (w 0x22ec11b88c5002e 0x1d346d088ab050a 0x1c14396853080b3 0x186432284a109ba) (w 0x18b42b38cb90c26 0x17a468245318b8a 0xec41f0852f0946 0x1e2c63d80590a62)) (q (w 0x22cc394874d0eda 0x38c31687a1115a 0x1a144e08d55111a 0x23142d288bd0b8a) (w 0x197c21e8285046e 0x18c42d588b11182 0x2aa02cc017117e 0x16433886d5139a))) (q (q (w 0x22b4459865f088a 0x18b432b8da10f42 0x23046aa888d01c6 0x18c42d588b10072) (w 0x1a144e08017117e 0x1a744c84017850a 0x38c35986bb1366 0x14b4612811080b3)) (q (w 0x172c10c40ab82f6 0x2f646c442198562 0x22fc0ba84410222 0x344c1c988c11162) (w 0x280c45c80e30c72 0x35544468da11156 0xa6c00b88290d0a 0xa1469a88ba850b)))) (q (q (q (w 0xb7468e4285916e 0x20a404f82fd05ee 0x2e24401452f802e 0x2db458f84ff1176) (w 0x14bc22c8237118a 0x2b94458453199ca 0x16b465f85b3117e 0x14c22f4c0171052)) (q (w 0x1a146aa888d01c6 0x3144455852f0536 0x14c61428237118a 0x44c32bc1750725) (w 0x14bc14d871d0ce2 0x8dc4628c511156 0x282457d465f8d0a 0xe9c45e85b103fe))) (q (q (w 0x13d432f848115aa 0x2c5450c88bb1162 0xa1429785311172 0x5c4148237118a) (w 0xe2c6ad8b80850b 0x21b45c288b50f46 0x20a462888ab050a 0x8dc462829b002e)) (q (w 0x14be2f488bc850b 0x14c645a87a30f19 0x81412585b10a5d 0x2c7c30e860f060e) (w 0x1a5c4d9899d0e8a 0x200c05781130d2a 0x231c5378d5b00fa 0xe2c1c9835302ea))))) (q (q (q (q (w 0x8dc46288b50f46 0x20a43428d55111a 0x92e29888bb002e 0x22c40ba84411961) (w 0x18e41c98cbf1182 0x280c45c80e30c62 0x14c445d824b116e 0xa143428d55111a)) (q (w 0x2d7a125c0171052 0x92c46382858582 0x5c41488b50f46 0x92c62888aa8497) (w 0x123a125c237118a 0x9c2297c4630972 0x7ec5108d1307ba 0x2e141a7886d1096))) (q (q (w 0x29bc6ad80791006 0x22ac14283930716 0x22d43d188c718a2 0x20a46aa8237118a) (w 0x5e125802b002e 0x4641b6822f0485 0xbd417e838b05b6 0x344c15d8bf903f6)) (q (w 0x127a08cc6310b66 0x1cc29f422f996e 0x4c1dd407780ee 0x92e00b88c2846f) (w 0x156c55d8ceb1761 0x68c0c9806e8a63 0x197e0f1856c8bd3 0x161a342c1db0cc1)))) (q (q (q (w 0x194a3c6c27f04f6 0xeda3d0c5ef06da 0x1502376c65b0dda 0x32d209ec13d027e) (w 0x18642b3413f8aa6 0x28c17847a388fa 0xe2a167c1e3059e 0x2c6c32248ad86d6)) (q (w 0x22ce5ff830a9163 0x31a245ac4370ca1 0xba600487ad05d2 0x22e6236809309c9) (w 0x268a174c00b05d1 0x102c3b483a1004a 0x26460fc8a309187 0x3424e0c42715ed))) (q (q (w 0x1c32585070a16 0xa3c14981d0939b 0x59e0b38aa89413 0x2aa649885d51771) (w 0x2efa4f4c9e90a75 0xb64191480f901e 0x26743a28ad895ef 0xeb4303876315b3)) (q (w 0x2bb61718aec9703 0x922476c34d11d9 0x2db2122c24500fe 0x5b407d4bb189fe) (w 0x2efe0c58ace82db 0x16ee5e985fb0b75 0x1cb632e872d0a65 0x1dd25e9c4f508f1)))))) (q (q (q (q (q (w 0x171454f4bff85ba 0x30961af838a980b 0x123c24680c7073d 0xe2414c85e898cf) (w 0x19bc3c288b08533 0x1714602874b0e8e 0x234c15488588713 0x32d620f83ca9963)) (q (w 0x1f3c0618d2b0ef9 0x1d6406188169973 0x28de16d8a36997f 0x3142672c5b31639) (w 0x7cc6544cfd9556 0x1912654c2fd05ee 0x13d430089e793ce 0x2640b64d1d8b8a))) (q (q (w 0xcd419c884682db 0x351e10f83169a57 0x2c4a3a7c74f0c01 0x15843134b1385c2) (w 0x335616e8cd49aab 0xc5a6c2c33b1009 0xf1a6c7c025004e 0x3646248848f083a)) (q (w 0xe8a473c13111cd 0x2cd62338b3503e6 0xe4a3abc7570bfd 0x1dfe142838b0efe) (w 0x224a6d0c5910ca1 0x17cc3284db393aa 0x36de393874a9b6b 0x2b526dcc46f0c4d)))) (q (q (q (w 0x36ee1d6844119a2 0xe4c1c5836d0bd1 0x1d0c06c8a869b7b 0x74c120856b062e) (w 0x1f6c1a087e08483 0x36dc2b54a878fee 0x36fe2a883ad1b52 0x37061d583b11331)) (q (w 0x1292586c5511619 0x4c40a94dc38cd6 0x110c0c685409b8b 0x11ac07a84b29b8f) (w 0x2c4e0038b129b93 0x2b726e5ca4b15c5 0xae42f44dcd815e 0x35426e7c38b071a))) (q (q (w 0x79c56d4d3b9a76 0x2ac40b6831495b7 0x334423c4dd185be 0x914024824899a3) (w 0x91601483d88093 0x3742124cd8f13e9 0x356c5b443d986be 0x1444de49f59b9e)) (q (w 0x37463c0864496d3 0xfbe25983ef0959 0x374e1af82df0625 0x128a6eac3ad08f9) (w 0x35b638f89b71ada 0x118c4a94dd7879e 0x28dc3a94dd9928a 0xe1a6eecbd51bb7))))) (q (q (q (q (w 0x17f42dd4ddf8dc6 0x2c00487528b77 0x83c6d845fd9272 0x378e560810c9bc3) (w 0x1b4425186a1196d 0xf9265bc30b1b5e 0x38c6944daf8882 0x20604080469a53)) (q (w 0x179c1f2843d1a09 0x1c7c6eb87010946 0x10f61e787430e96 0xfa46ebcbd90221) (w 0x1bea221c4430312 0x366c23e4d9f9b3e 0x11641e783ad0b12 0x139c23c4d9b8aa2))) (q (q (w 0x379e36a861e9bcb 0xb2405a8bf70615 0x37a638a8c1a97ef 0x1d4a6f5c1cb0455) (w 0x37be0a78ded8262 0xf6a1eac02907a9 0xa46bb43db8052 0x32be16c8cae9aef)) (q (w 0x2f3a498c9311771 0x31ac431485790ae 0x2f3e0648c749773 0x1b2635c0cf1975) (w 0x320c431406d80c6 0x29460108a5098eb 0x3072610c32f1841 0xb543434c1d98a2)))) (q (q (q (w 0x14c62d385308d0f 0x3412589c0051625 0xe5c3764cbb8736 0x34163148d6c8ddb) (w 0x3c21dfca43077d 0x2ec53540f1881a 0x29ae3158d0c9487 0x359a681c01d1a05)) (q (w 0x7c4d5439b8736 0x26163168984803f 0x37024d5c42f1b39 0x22d45af4d0d872e) (w 0x2d7e3168cb6916b 0x33d2639c43118e5 0x10ac2dd4cb7888e 0xee663083b88b77))) (q (q (w 0x102343c0a50d0d 0xd42214041800a 0x28ee0ef8a3a8887 0x17ca65bc033196d) (w 0x18a421e4cf580ca 0x359e09984e4887b 0x83c58b8c3b0b11 0x1d3261dc5510c56)) (q (w 0x26842b54d6d8daa 0x1b443a2866d0d42 0x18ac107830b0d9e 0x26860f185510592) (w 0x2d424d6c9ad0479 0x2d46172855f03e2 0x4440528179003d 0x82c2228b19021e)))))))) (q (q (q (q (q (q (q (w 0x1acc37c823d07d6 0x32241d680390d2a 0x369c336896b040e 0xab436889b31216) (w 0x37844bc8b1112e6 0x24cc48282310072 0x18b44a38245123a 0x36764aa88a701c6)) (q (w 0x16b43938da912e5 0x2c4442186d30c62 0x1fdc48e83551b3a 0xb444a38955159a) (w 0x2f6c17a4d9d914e 0x18c4069881f19aa 0x17245738ae297b7 0x242c4b581df11fe))) (q (q (w 0x3784152897912e6 0x24744aa88430072 0x238423888a7048a 0x2b345ed87f69b83) (w 0x7cc5ea877c9be3 0x37061c28df11b82 0xeb41e786290481 0x25ac4b98cd30aa2)) (q (w 0x255469185ad1972 0x8aa120c2d7123a 0x278c18b81f906f6 0x128c1d680d912d6) (w 0x16041e7862907ce 0x25aa65cc2d708b2 0x25cc4f6897917c6 0x1d3460a81d31972)))) (q (q (q (w 0xa945f587030e52 0x370412088430072 0x34c40f8103123a 0x7d43be424192aa) (w 0x219c60a8bd517d7 0x18c40698241103e 0xd4c00f8da69973 0x347c5758179030e)) (q (w 0x2cc5a1881f03a6 0x339c04f80a5015e 0xab4485896b075a 0xe46f0897912e6) (w 0x24cc48286a31086 0x18b4122891d08b2 0x92c4aa88a701c6 0x242e2388cb91b3a))) (q (q (w 0x242c43382410c61 0x642120cb3d162a 0xb4411f820b00b2 0x231401c8da71a3e) (w 0x210c31680e300e2 0xa6c1a98a6f06ca 0xe4c1c6877f114e 0x247440f81a718ba)) (q (w 0x13440e9895501a6 0x18cc5ed8b150c62 0x24d429a824111c2 0x1663e789330f9a) (w 0x2f540c8ca370ef9 0x179432c89808483 0x62c5e88bcd06a6 0x25523bfc979055a))))) (q (q (q (q (w 0x27b458a89731bc2 0x1644448a2312d6 0x111465e490b914e 0x36940718b190de6) (w 0x1bf408981110166 0x83c10582070d3e 0xe41c389ad0dc6 0x242c4c04445855a)) (q (w 0x1dfe48e877f12c2 0x133435b8d171239 0xab451e897d0dc6 0x69447087f712c2) (w 0x242e4bc81a3169a 0x198249ac4c10a8d 0x4425e6c1e103aa 0x1fc5b54bdb8072))) (q (q (w 0x8c1c9838d0512 0x32e6099832296d7 0x32f606181f50eed 0x22c26cec99d1489) (w 0x442458c99d0f02 0x37c60c48dc18066 0xbea64bc2db192d 0x13d42404df383f2)) (q (w 0xbd416d87769beb 0x37e61d68a3a9bef 0x11bc59184c31125 0x11c44e6862714f2) (w 0x229c4528633013e 0x22342e487770672 0x264444f81c90192 0xbdc65e88490eee)))) (q (q (q (w 0x2f546fb81d3192e 0xd84192488d9146 0x27361b28320864b 0x1ddc0e2888d1152) (w 0x22365ea8df7192e 0x22640678c9705ed 0x2945f6488d911a 0x32ae0598caa97db)) (q (w 0x2dc265ec0b508f5 0x2a025b8c151009e 0x225a540c13311ea 0xbda6fbc5070a32) (w 0xdc59b4dfb85b2 0x34de69b86489bfb 0x37fe1de851b0919 0x2fca700c3411115))) (q (q (w 0x236441585c515d2 0x23743f088cd11c2 0x380e2e2856c95d3 0x2212702c3411101) (w 0xd044124e078682 0x107c4fe8b009c13 0x27f612b82e5078e 0x1234705c51b0015)) (q (w 0x1454089fd1c1b 0x38341e1800a93fb 0x27f60028a8113fa 0x2ae2706c8910701) (w 0x38326b6c2c91ada 0x37fc0054e0d8512 0x37fe0028a8113fa 0x273a707c5d90015)))))) (q (q (q (q (q (w 0x176c0054e1183ea 0x2a0428e864f1c27 0x2a040054e15800a 0x1440054e17800a) (w 0x145408b531c33 0x145408e189c37 0x168c23182449c33 0x387e12285a29c3b)) (q (w 0x387631381b91c39 0xd044154e21950a 0x389641288431c47 0x2f6a302c2ad0c09) (w 0x18143f0888f01c6 0x11042ff876d0ce2 0x21d41a088cc97b7 0x18b415689b49c4f))) (q (q (w 0x21fc44e88d701c6 0x26d67138bdb0fda 0x2f6e442834111b9 0x5d4712890b136a) (w 0x235422086049217 0x252c4a88911106e 0x9142d185e51216 0x5042318375092a)) (q (w 0x17a419386271c3a 0x106c032808902ea 0x2c28d841f1c42 0x74c0e181c90b6a) (w 0x9d413885bd0ae6 0x2a043188e1b009a 0xb947088257000a 0x242e70c83531c2a)))) (q (q (q (w 0x26d60c58a690fb5 0x247270dc2c91621 0xd0446b4e219c4e 0x552714c96110fe) (w 0x291c70c8a811c16 0x542715c0051216 0x38b60028a811c16 0x223a4dac9b5070d)) (q (w 0x38944da87e11a96 0x18243b686e90ce2 0x27e26a5ce210882 0x2374071818b0c5a) (w 0x352c3f988851146 0x1fcc5df89189a97 0x14a47104e25907e 0x1b9434f86ff1c4a))) (q (q (w 0x37fa710c9b50dc6 0x23526ffc4630972 0x38a26a5c8d71a96 0x38ac04f8d4b1c42) (w 0x37fc70a82e51c22 0x95c448829b06a6 0x5bc144806f057a 0x242c70c8a471c5a)) (q (w 0x38726a5c0050b7a 0x37fe172855f044a 0x23a46ff85b50c61 0x95c5408e0f1a96) (w 0x5bc144806f057a 0x1470c8a471c5a 0x2fcc4124d4b9216 0x1adc1a087db10ea))))) (q (q (q (q (w 0x345c3fb4dff8dc6 0x37fc421891d12f2 0x38a26ffc6e30d6e 0xb947088dff136a) (w 0x224414d83531c2a 0x5bc144806f057a 0x242c0028a471c5a 0x95c6a5827703a6)) (q (w 0x11045904dff9c32 0x236441585c517e6 0x23743f088cd11c2 0x74c0fb8dff11ae) (w 0x1bc15e8d4b04ee 0xa244488e2d02de 0x3864485829b148e 0x242e70a8257000a))) (q (q (w 0x2c8641c82ad12b9 0x2b1e0fb85d9158d 0x3832485c90b152d 0x2d4c02082bd150a) (w 0x10670c8257000a 0xa24037807f024d 0x18ba6a5c16f148e 0x37fe2678e1d0b6a)) (q (w 0x387644282ad1049 0x37fc5428e0b1699 0x9d41388e0f0386 0x38640b780411a96) (w 0x27f43108321064e 0x2a0448580cb099e 0x1061728257000a 0x7de0fb8e0f04ed)))) (q (q (q (w 0xf6a020cd350081 0xf6e1fe83f50b56 0x23644478d6d1b31 0x21fa485c8db10de) (w 0x2ce402049fd8682 0x352e1a088da8083 0x25f26b6ce0111c5 0x36664b489770b8a)) (q (w 0x22126ffc34111b1 0x15a25ccc83f1732 0x9d413885bd03a6 0x2d4c15e8a7a9c03) (w 0x86c5a84a7b800a 0x237c4e6897e96a3 0x384402088870682 0x2602705c25705ca))) (q (q (w 0x382c4be4e21939a 0x26fa020c0411c2a 0x74c304823f0872 0x26fe13a82710b7a) (w 0x281655a8a0516f5 0x2bc25e1c4c31785 0x21d443d887f075a 0x147c0054af18fb6)) (q (w 0x382e32680051502 0x38563f98a231231 0x38963f08a231199 0x914715c5f50b45) (w 0x2e4a716c8e9157a 0x2e043b1899d0e8a 0x110432885e519f6 0x3834005851512c2))))))) (q (q (q (q (q (q (w 0xa2416280631c5a 0x7240e181d305ca 0x25e413a88910536 0x247451187f7075a) (w 0x7dc4b58041128e 0x7d444480051502 0x95c13b81f11086 0x2e062738e0b1c32)) (q (w 0x2a5a2fac28b0be9 0x10a40054b819702 0x7dc02083c91702 0x386412b80051502) (w 0xb141448a969703 0x9d44488b81010e 0x95c13b81f1000a 0x14e44b04b819c32))) (q (q (w 0x229c4218b1d0fee 0x38be4e98b169c5b 0xf6c04f83a708fa 0x23ec71684d7023e) (w 0xc9c2fa88e9114e 0x20c03f808708b2 0xa2c1eb82c512aa 0x2e042d5859d0b3e)) (q (w 0x22440e481c305ca 0x25ac020894704ea 0x25f40028a8103ee 0x382c42181f51112) (w 0x386412b827703e2 0x229c1a98a04823f 0x25cc4c088e90642 0x2224421811f0517)))) (q (q (q (w 0x7d40f8829b1c16 0xb9413b827503a6 0x2a5a08fc2571c32 0x293445343db86a6) (w 0x18340e88205044a 0x35a42b489730a9e 0x1acc35a89b30e8a 0x157c14548fb83c6)) (q (w 0x23ec11c820503a2 0x95c17281e307b6 0x186c306830691f7 0x26cc3a285691703) (w 0x81411c86b30d6a 0x2cfc4b9855f03a2 0x25541e6898c9c17 0x159c1d38bc307ee))) (q (q (w 0x1fc043839b1702 0x81414382c500e2 0x24cc2af85ab03a2 0xa6c70581e50462) (w 0x1d14359871f1366 0x38c5aa4e2d8d6a 0x2ae42c4830d19fe 0x25cc2a8820f0c56)) (q (w 0x1acc4d989b71c5a 0x7941ef89050f9a 0xd425aac29b1c16 0xc1c16a86610dae) (w 0x262a1a8c9050f9a 0x25541e686d788b2 0xb140438bc307ee 0x157c2d581d1050e))))) (q (q (q (q (w 0x260402c89609317 0x262c4b98d2d15c2 0x1a743938567074e 0x1b4436987450d42) (w 0xc740dd83510d9e 0x79411889051266 0x8f4019802b1c16 0x1dfc5aa89790536)) (q (w 0x222460a88a711c2 0x16ac20b405985ca 0x25544b984c307ae 0x25821a8c62d0c56) (w 0x134433880e315c2 0x2f0c1fe872912aa 0xb1403f80871316 0x157c2d581d1050e))) (q (q (w 0x83c02c441791c2 0x8c420b89730aa2 0x23843bf82e5114e 0x11a02cc889182a) (w 0xf6c02c835100fe 0x27c06487f70efe 0x222460a8b43114e 0x97c09d823111f6)) (q (w 0xa6c4b5894704ae 0x108c0a8404791c2 0x210c5418a7a80b3 0xb94448826f008e) (w 0x32d4709897d0b7a 0x38640fb8041023e 0x11e0028a8104ae 0x1b1c33686ff137d)))) (q (q (q (w 0x23a454288a7162e 0x25e4156896b1302 0xc84421888911c2 0x384c0fb8155013e) (w 0x2d4c0028a81023e 0x3864023827103ea 0x1fda1a8c2e504ae 0x24741228a23157a)) (q (w 0x105e2ce85a30b56 0xd44212c4250015 0x95c0028a81008e 0x24743348ae286a3) (w 0xab44b5859d0b56 0xd4c42188e112f2 0x2f0c4aa466982ea 0x25843fb877f0a72))) (q (q (w 0x264c20d819d00fa 0x6e42f7800b150a 0x251c2de88a70cd2 0x10465a897d12d6) (w 0x74c5a9884303ee 0x7d444481c90386 0x238470c804704e2 0x14540811f1c26)) (q (w 0xb9412b83510642 0x23a40dc841686a3 0x1044a382e506a2 0x210c4be81f712d6) (w 0x22240e481c316a6 0x3864023827103ea 0x2a0408f8e1304ae 0x2384156828b000a)))))) (q (q (q (q (q (w 0x2d4c421897905ca 0x9c40fa888903a6 0x384c12b8e19008e 0x38840028a81023e) (w 0x95c172811f1c26 0x222a023c0051502 0x139c52d411f83ea 0xf2443a842915c6)) (q (w 0x29ca145c87b0b8a 0x3474714851509a2 0xa2c2d5859d0bca 0x17b2145c87b0c82) (w 0x1d9418386010416 0x1d0c3a3875d1366 0x18f431d85690e0a 0xa2c30b860b0c26))) (q (q (w 0x291c542840f010e 0x47c190800b06a6 0xb94438887710d6 0x2a040fb81c903a6) (w 0x224414d85810082 0x95c0028e1904ea 0xa2e02385c503ea 0x23244478c11162d)) (q (w 0x1b2c46987a5119e 0x18ec2b4874d0682 0xd462e286130c7a 0x2c5c04f89cb02a9) (w 0x1d343a386cb0f0a 0x11bc5a443c98b8a 0xe9c4668bc3082f 0x21c1e48e0315c6)))) (q (q (q (w 0xb14469888f00fe 0xc8452382890682 0xd442e281f1000e 0x386413a8891081e) (w 0x11c0e980051502 0x6ec17282570082 0x11c70b8bdb0516 0x9d4002889103ea)) (q (w 0x2ba2145c2571c32 0xd0446988cd075a 0x168c2d58245157a 0x190417285f51966) (w 0x7dc13a829b03e2 0x95c47481d30392 0x224414588e91116 0x38640fa804704ea))) (q (q (w 0x1040028a8104ae 0x16ac0dc859c8517 0x2af470f435185ca 0x345c30087db0bca) (w 0x1d343a386bd0eca 0x21ec70e887515c6 0x389446943c990de 0xdc471544298682)) (q (w 0x10a455e8313048a 0x23a46e983510792 0xd462de825705ca 0x2c8a1b8c007082d) (w 0x38a443d83c989ea 0x235a20bc6410682 0x389c20b88d30792 0x55404f837117de))))) (q (q (q (q (w 0x21ba1b8c1d3033a 0x5544c9842915e2 0x2a14212837101aa 0x35b4190835306ee) (w 0x9bc2de82e5000e 0x1454082570516 0x3864020804703ea 0xf26268854c86e3)) (q (w 0x1c23782e51691 0x105e0028a810082 0xdc42d5859f07ae 0x1c5c52243718392) (w 0x19143c587850d96 0x2a5a212c0b509ea 0x10a600285e906c2 0x1412b88910725))) (q (q (w 0xd4441244298852 0x74c5a88881110a 0x157c11281d103ea 0x17b612b827505ca) (w 0xf5c334c1b90b45 0x157c11288e9082e 0x385220bc25705ca 0x17b44228dff06a2)) (q (w 0x7440e981f504ea 0x23a4172855f044a 0x234a1a8cb5104ae 0x19a21a8c3510682) (w 0xb942af822511d2 0x2af41a8466984ae 0xd4617282250bda 0xd442db81b91965)))) (w 0x7dc20b8669048a 0x1040028a811c32 0x23a42148b51008e 0xdcc2e504ae)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,119860593524883),(5,119860593524899),(6,10872832112),(11,16711630906),(15,1582191373794258791636246970105860),(29,9740061028098951421956),(30,9740205143287027277828),(31,9740205152083120300036),(32,7859240819739455676573),(34,9187383881097264046233),(35,7600900826617349382268),(36,8560190063046580011160),(37,109962438246537),(38,109962438312073),(44,8744680016833405993100),(47,14942214005766452543494),(54,102816283893919),(59,1585320401456734217),(61,106113610686605),(64,114910240637065),(71,130869245464505973024653331),(85,292183168932578180672694435848),(105,76171514163677233965932569),(116,10256777031044749778962),(117,10256777044239291965458),(120,401136700218132736694684876804),(124,9408812373322172383384),(125,963857191877664914),(126,963870386017198226),(127,963870386419859607),(128,963870386419851410),(140,5172631005337541050603952821051526),(143,1144009424182206516),(154,995415926722871430),(158,1585320400517308437),(159,2048768509300306193827614299308036),(163,121506639339669),(174,51675685662887813990250139063127580692),(178,126940679326662691903455254),(179,7600855791170697257094),(182,117658147291287),(200,1135006623242272892),(204,8301962670360853946502),(213,1603349094557589540),(217,1008911880453062808),(220,571990564729462379473708277917),(245,11363649242107861958661),(247,2028404384168011847711556643110916),(251,69219046881190300020400268),(266,10846928735012546469922),(267,10847144907794660253730),(268,20771479616322655426023469252228661254),(270,9408884439714182324393),(276,819750800968704162),(277,1035923583082487970),(278,1035927981531660455),(279,886468435639804851462169215014),(283,11953940565911115702281),(288,1135006623242363004),(290,14362935495),(292,7896030720147173081234),(293,1523770),(322,9408767325229861380230),(325,2776764042157072964740371284271670150946398249),(330,140200484659367),(332,4827723575302964489453575601365126),(359,11363649242107258019859),(372,8043708269823272599732),(384,1072075116632156291904443719688),(392,104465887019143),(402,869297544165146778),(427,103374594995273491332653087),(428,119686534117683002794442758),(429,15532973720976403112004),(433,7600927858112328761478),(440,22747195247457182559508797772342797850117623554089),(441,62266579616690819971547270),(446,17114259615),(449,1144019321196298385),(452,309519165776233375328737984532),(458,10872832067),(460,179227241136199),(461,6287752498754880331020211216056324),(463,108312768168070),(464,13355991186),(465,116009349562502),(466,124805442584710),(475,11953868503918762827780),(476,3791262810821603970887542994623255882623926276),(477,11953940565911115702276),(479,70125962651881547731435656),(482,116561924391109),(483,125358017413317),(484,9187491979583754412192),(485,125358554316997),(488,179226167279687),(489,179227241021511),(490,15436677319),(492,963876435680223384),(493,102815948365887),(494,126456052408487),(503,1049456924771819670),(509,16980222149),(514,15053020595190753755202),(515,112710814679174),(517,120407396073606),(518,10872832007),(521,136904701550793),(530,309521886043776930732528926745),(532,7600927855912366137501),(537,123159329734800),(538,10872832079),(542,3980836842683139703456632249735431159801757700),(543,3991994022093142498183660141172383771250524166),(545,3578997151557035933713),(546,1260107812683187064806074480407145885756235782),(548,12396644407632368042000),(549,12396716473473078755344),(553,123159329734856),(554,12148121763),(567,981902380739747986),(570,13134536690778379681813),(577,8560320693827207323812),(599,972895731307823254),(630,129665264115498192266797076),(632,136903627808966),(658,1135030266232471708),(660,13577312604388260913200),(663,1121517267924459668),(664,69823915659915026832359586),(665,1576312102422495262),(668,250093207596888775321025060889),(670,240188780772717486579109855257),(688,126459139874978),(690,31058169933765299298639091808047630361364256571396),(696,1049464621353066677),(699,1062977070912282820),(703,8707908163811694452905),(733,37726371512884956802973384372658518878577282498566),(735,119687825596956837415600194),(739,1148524020133937302),(756,7600927848764735201414),(760,17047609574),(761,16040902830),(762,17047609521),(763,34155954888303855178162196),(766,17047437516),(770,279807698323392388059248271392),(783,15938536383717355175986),(796,136903493492905),(811,12953452577),(813,14351864145614343290884),(814,14499438098204019703812),(815,13134568224770857803817),(816,14647012050793696116740),(817,14610172612439680614406),(818,15089733908562725355524),(819,15089787958356128956422),(821,2892119),(822,3481897),(823,3514709),(824,3547417),(827,3252489),(828,3350793),(829,14351918195407746891782),(830,14462598659850004201478),(831,129660319644891343849947155),(832,14794640053176776130566),(833,127242468005662085500534803),(834,982954919004746136508650536964),(835,15237393441090730926099),(836,15385134061506068627506),(837,15532708014095745040434),(838,3481929),(839,3219733),(841,10293634499191645536262),(844,10367579129515149434912),(846,3514649),(847,3449113),(848,3481959),(849,102816485318825),(851,3350817),(852,421969742677092898114105378711087295365124),(854,3252519),(856,3350823),(859,3449129),(860,16020112000496532172603412),(862,3547433),(864,11252865191024542220294),(866,250080512621206049824081870856),(869,3547445),(870,2547993),(874,3547447),(875,103367511400512091415044121),(877,193137991266184144307630505990),(878,109962035609672),(884,3547457),(885,1148544360092328098),(886,207996898847158477818741964804),(887,3252549),(890,3252551),(894,3449161),(895,3481969),(896,3514697),(898,14499618272979467206722),(899,14610298737421724516418),(900,215420307215227240267938709512),(906,2793753),(907,3449173),(909,9187455939787927240776),(911,3383639),(913,12138489076939800231958),(915,3514711),(917,3219821),(918,1927051767548320303795608844550148),(921,94568872820780),(926,3514721),(927,92369849565224),(930,3416421),(931,3449189),(932,1715930838434857028),(935,1616854396015837232),(937,17046978706),(939,292188005484523999757662289990),(940,125355198398564),(941,89070912028700),(943,279798025256529416402686427142),(947,126454710026342),(948,117658617004118),(951,15237560108916392214578),(952,116559105376340),(953,98966919331892),(954,105563989098560),(955,100066430959670),(956,16644325522),(957,89070643593240),(958,138549337931900),(960,3416445),(961,123156175143008),(966,13208400238163494576175),(969,117108458356764),(976,140203236270255),(977,107606942218116409841975316),(980,15237542090120171667494),(982,14631403655),(985,4381525415372983356216728001593480),(986,119860459208768),(991,564532698138107373520033136656),(1009,66498779337624997000790150),(1028,119860996178004),(1031,119860458913820),(1046,11437512784544503603222),(1049,119860459012136),(1064,8412471988114417819676),(1067,119860459044908),(1081,990909029164671124),(1084,119860459110452),(1094,869294795788623926),(1096,510089633756252594936701231238),(1099,119860459126838),(1110,140200686051504),(1111,102265454215226),(1112,15385147566806989971476),(1113,51513264203524986388969750141889331220),(1114,140200685731974),(1116,120960977117331),(1121,120407396073558),(1125,1026913082406707240),(1128,32069816148638473915791608779144110088),(1139,7859155234852317593747),(1140,140200283398314),(1142,138551350435869),(1144,986394433817075869),(1146,120409074065542),(1147,1062976521022021796),(1148,2548021),(1151,10920927381589718278152),(1153,797232803100295327),(1155,102266125385793),(1157,38219929743629951778610482760628289577),(1169,138553096503420),(1174,14631403632),(1176,16644784332),(1178,1013430876867133593),(1217,8449599696438547857609),(1218,103374594981762692249214998),(1219,13208377720165357772847),(1220,139654955802683),(1222,12617964804669589348377),(1223,12544240884268099321929),(1224,15369412771),(1225,8301962670360853979270),(1226,3416373),(1227,15237870857287794835478),(1228,2150158270771006118228631549427716),(1229,17047724257),(1230,3416405),(1231,2793793),(1232,31133566426172603503026198),(1233,120410953269398),(1234,3481957),(1235,2924853),(1236,1391671665264181284),(1237,2150175607069896720337866078683142),(1238,19647332181198188725927944),(1239,126459139874981),(1240,1026915284316102803),(1241,3383607),(1242,792357794110791564582921420848),(1243,3383655),(1244,124259512238227),(1245,16711852185),(1246,8707700969090300878988),(1248,1031448573240443021),(1249,118211795796118),(1250,8301962680807086891142),(1251,9187519006129589387428),(1252,8707655931444088512657),(1254,1148524020402372778),(1255,959366238378950813),(1256,193140408490553001469529890820),(1257,2793781),(1258,17114341559),(1259,2433305),(1260,104466155282579),(1261,2072685),(1262,124259512524978),(1263,3449175),(1264,124259109585043),(1265,104465887043734),(1266,14295670931),(1267,1661896990164615260),(1268,29319919527918515348176964),(1269,1445708812874547232),(1270,16711999717),(1271,2089023),(1272,16980287645),(1273,8302007727800892760212),(1274,7600927853713074397318),(1275,2150158270771006118235229424582662),(1276,292172589650934328110566522900),(1277,12987070831176964505632),(1278,1008905280966885441),(1279,14094344355),(1280,139102785282197),(1281,16711868629),(1282,31132127499068961018159140),(1283,10957897434779428896790),(1284,8338788606713825362083),(1285,136904567357609),(1286,136904701681880),(1287,119310501748822),(1288,136904567431369),(1289,13134590743870720811049),(1290,954858789118541908),(1291,136904768561305),(1292,136903627710633),(1293,139103590645933),(1294,16980418733),(1295,797230050293841964),(1296,7121258459103539544200),(1297,3726625148993387438105),(1298,12147957907),(1299,136902687924377),(1300,70126146939162904623366280),(1301,16979435613),(1302,1531271707766587412),(1303,17114341563),(1304,12148048035),(1305,138550947717149),(1306,1148524020402372762),(1307,12148088995),(1308,3023205),(1309,34155881083305464107999273),(1310,11806353092076257017881),(1311,3023189),(1312,12581188424407945125936),(1313,3136315816840481808389),(1314,102770058275970783453151252),(1315,927846538478362758),(1316,1873559574641508400),(1317,2924885),(1318,11437512784544503603238),(1319,30528992813381748808515604),(1320,3763523139640452431888),(1321,140203706032311),(1322,9187491964736656031880),(1323,1387138925356941332),(1324,3023145),(1325,1607853794636169308),(1326,77077544292515455434113174),(1327,99517749108899),(1328,99517413482644),(1329,62266579594166224563601542),(1330,995415926924337286),(1331,138550008356917),(1332,1134990673343586328),(1333,33249260383967548939845673),(1334,106115422937238),(1335,9408767325230800699526),(1336,17114644673),(1338,16980385949),(1339,1148520721599053974),(1340,2072669),(1341,62266579571652625077354636),(1342,255045572327589054522597621764),(1343,106115624198313),(1344,8080516172533797724294),(1346,9408767324131020636294),(1347,1135012671294472216),(1348,1135030262943187009),(1349,1135009369000779821),(1350,16711753897),(1351,102816619552941),(1352,1607847196626649136),(1353,1040449725517078678),(1354,16980344941),(1355,104466155413667),(1356,3121493),(1357,1117018063993380901),(1358,1477220814650114065),(1359,1603340847884836900),(1360,1076457628526428294),(1361,1040450275608535241),(1362,124259244089522),(1363,1040457422299799716),(1364,1139547061073256666),(1365,12550840484),(1366,131403183644834),(1367,16980271310),(1368,106115422937242),(1369,10920936392636995239944),(1370,10920936392637465042980),(1371,1144031956787470359),(1372,11437445230550093021225),(1373,1040457422434017446),(1375,12101573072442572193800),(1376,2629913),(1377,11437512782895236112425),(1378,584373592600742293711931859101),(1379,8449626716386507464867),(1380,12544168821175362166809),(1381,8117490725474308169876),(1382,16711950489),(1383,10330505466592283009044),(1384,84628386370159656615223316),(1385,16711868569),(1386,12544240884268099248148),(1387,12544240881519320178708),(1388,15385039467769938346004),(1389,13134590743870720876589),(1390,102762421346442267177754644),(1391,102762421346442267177951261),(1392,10330613566177009647636),(1393,13134568224771998818340),(1394,13134568225872584286281),(1395,2924841),(1397,9298014799894762725500),(1398,118209782268051),(1399,12987016787981905764384),(1401,19647332181198188591710216),(1402,84628386424220445135052825),(1403,104466155479194),(1404,1031423832416952468),(1405,125906229543081),(1406,12952526881),(1407,16711753881),(1408,8707786535833684967581),(1409,136904701575369),(1410,117110136520861),(1411,117110136520857),(1412,12986944727638283100185),(1413,7600927850414807957638),(1414,108203214751036999385817126),(1415,9187509997279993208996),(1416,11437373172956055093273),(1417,963870936913961112),(1418,16711950551),(1419,11363649243207575085076),(1420,1582191373794443236556237485244420),(1421,1531291499445788692),(1422,136904768757961),(1423,12544348973407935283220),(1424,1008898681950707761),(1425,32644723786275776908001300),(1426,13577312604387119833129),(1427,1535786853340037188),(1428,32644723813298474989461524),(1429,279803768724151291762180300820),(1430,139652272201852),(1431,139654889734197),(1432,139652809531549),(1433,139650460000321),(1434,7859263334438789087366),(1435,12101501001654192971784),(1436,16711852233),(1437,13135221246718840119332),(1438,16711950537),(1439,32644797613767974040444964),(1440,10920927384338698674184),(1441,102816485245076),(1442,106115624181929),(1443,2393574425531799634104970014957638),(1444,127007687327907),(1445,10330424393002091962376),(1446,8117346601489669456017),(1447,12618104424505784590406),(1448,1040434329870999715),(1449,6899875012220888047756),(1451,17114292407),(1452,837765198806908986),(1453,125352715067437),(1454,12618104419007823659030),(1455,31133049903827740552118294),(1456,1013428676904353937),(1457,7600927850414539522182),(1458,1026913077574344741),(1459,93701159931524692765458473),(1460,71334187360099641616343197),(1461,927847636849057929),(1462,1531274456680013844),(1463,1040450275608510665),(1464,42373605005846630055969309873677746310),(1465,1148524020402356384),(1466,106114684551231),(1467,6383294111765882896529),(1468,995415926924337330),(1469,11437445230550093045801),(1470,1026915276597567525),(1471,127241398085506858100137992),(1472,1396170314471628838),(1473,869299743993495686),(1474,102265051390005),(1475,1657456062095818800),(1476,123708011577501),(1477,10330604558978157584404),(1478,130854770163776),(1479,17113669695),(1480,13577952160616398061616),(1481,881516070392514679996881862677),(1482,12953542768),(1483,140203706032315),(1484,1026919682362179621),(1485,8412471985915394564120),(1486,106115691372688),(1487,62266690297155812051779642),(1488,12751929368),(1489,106115154411564),(1490,1387199398630826004),(1491,17114194087),(1492,71636418769958504596865160),(1493,107605761626495690282926100),(1494,56221544649715656311455884),(1495,12544200348022356475909),(1496,12544348967910376710164),(1497,13208400242012121243686),(1498,104466155495574),(1499,1582191373794258791633498526580740),(1500,1139541005369638956),(1501,105784588312523450102751262),(1502,99136086609449551411879961),(1503,84628386370172851560062996),(1504,13577312605488040771629),(1505,75264155635161002522738824),(1506,7084373982552615551020),(1507,1135009371148746817),(1508,34155733455309677091069977),(1509,1657454962584191024),(1510,119988322805682997972582406),(1511,815240603533221912),(1512,279803768465896887926399508505),(1513,12544348973407935283268),(1514,12147990675),(1515,1008905833206227040),(1516,2695449),(1517,105565196886128),(1518,136904768676041),(1519,136904701567177),(1520,9298280527662651588680),(1521,107598567364772951415431204),(1522,1135009369000779829),(1523,1116992224263118997),(1524,2695465),(1525,9297974259800998035580),(1526,1531274456545304595),(1527,1121520017039089824),(1528,10920657160113913798661),(1529,10920801280799883427865),(1530,10330613552982870097937),(1531,292179540974397115527594188822),(1532,9408767325229592871046),(1533,107606942186582415551791124),(1534,136904567349449),(1535,864790646271262784),(1536,1333157301674344456),(1537,13208332683067693391913),(1538,13134644792563942072356),(1539,51343196109873635959484802685452058630),(1540,1914161240856166448),(1541,123314344747336099095494722),(1542,13134536697925339783204),(1543,140203169136817),(1545,1144041864204927174),(1546,12282405028),(1547,532377692804023234221657227410),(1548,1035932928931324066),(1549,12544222866021097381913),(1550,105565600014461),(1551,3023201),(1552,138550746554427),(1553,2810137),(1554,106115422937264),(1555,1008892082800304153),(1556,2089071),(1557,1914170036949188656),(1558,963857191877664917),(1559,7896030720147173081237),(1560,732945134816641655683791659016),(1561,13134568224772871004201),(1562,1914089222039158820),(1563,30528955996465789566951449),(1564,2924873),(1565,31133566412661804620914708),(1566,9187527992980495990848),(1567,7600927853713342857350),(1568,3023169),(1569,14227767359),(1570,105564995911839),(1571,59156649995001022158925768255099707428),(1572,1531277205727518740),(1573,1603343596932341796),(1574,954862087452164245),(1575,16644579382),(1576,12483272769),(1577,1135012667535614005),(1578,9297974253753147236476),(1579,837768495126552628),(1580,136904701649097),(1581,102266662002753),(1582,140200686051488),(1583,881516070392483148201413910548),(1584,186922681524244),(1585,292187098531859823111512309828),(1586,193520556695584),(1587,66498890031626628634001542),(1588,97867407704198),(1589,815240603533221972),(1590,12282405012),(1591,13208400238161615437859),(1592,8264956587270854148140),(1593,153826074712310752356334116195437035700228),(1594,1139541012483276844),(1595,1333091880732508165),(1596,1589788262325731336),(1597,1603340847750127651),(1598,6288279873300615813221381335883797),(1599,864785694038827049),(1600,17114710079),(1601,1139541012483776624),(1602,11437512782895235981337),(1603,1333091880732483592),(1604,10920927381589449711621),(1605,1062975419295498403),(1606,125909316288646),(1607,980472087565787576298069237766),(1608,124259512541362),(1609,202317723697231),(1610,186923151433795),(1611,100067706298422),(1612,193520556802127),(1613,14020088513050473889869),(1614,14020088513050473832525),(1615,8264956585624875040796),(1616,10330613560679854186504),(1617,1531274456948449348),(1618,11437445230550361497641),(1619,105565196886075),(1620,815244451488366616),(1621,15385039467768126316549),(1622,125906229543085),(1623,12148170810),(1624,7822284272946888998961),(1625,1071984270166646947),(1626,130307430449349),(1627,34156139337704900969807889),(1628,986392784549593245),(1629,262469585527588075253608267780),(1630,12544200348022960726041),(1631,8412530538214551486492),(1632,8707732492637753811089),(1633,8486317514509389709340),(1634,37783433354953238614933524),(1635,124259512262803),(1636,9187527986383426224180),(1637,309519165702428380786294333465),(1638,106390084321065884673318929),(1639,16644481203),(1640,27808430166968156451012616),(1641,100617461989524),(1642,99516809453715),(1643,815246101426044956),(1644,1121514516258750508),(1645,1121490871658397740),(1646,125906229297196),(1647,5152177735525100379534804260659225),(1648,84627943648315082530856985),(1649,107606942218116410311876681),(1650,136904298799273),(1651,25692699239097478362071048),(1652,136904768757975),(1653,1076460377775333538),(1654,70126220951332925597876386),(1655,13134644785966536302633),(1656,15238159087667168165958),(1657,12147916947),(1658,16040902801),(1659,16980386005),(1660,2892057),(1661,13577312605487772540976),(1662,99516809191489),(1663,14499438109751106387972),(1664,4169428086949006385193),(1665,1764762774112797123438590556241924),(1666,15237506057473788264470),(1667,100617462005910),(1668,1044962122512515238),(1669,2941239),(1670,2150185509078721673959301611405318),(1671,819743653069250706),(1672,119860459159610),(1673,16711999657),(1674,30528955996469640005132313),(1675,89464679944441726964629529),(1676,2892105),(1677,279807093454676733519435530269),(1679,14508622630536774728990728),(1680,22064667280065436634521622),(1681,16711983273),(1682,69519986951416057980797078),(1683,255035295425001064963810598944),(1684,84628386433217747979804692),(1685,98967590248507),(1686,3991987215282628121530924177302627107003826180),(1687,11438129808479778914326),(1688,215418191336747967437795958792),(1689,1445717610175758384),(1690,16711950549),(1691,2072781),(1692,32644797613767974376046633),(1693,9187446939738652876934),(1694,15975209156996300570649),(1695,13171304057792448725017),(1696,1607835650211070020),(1697,2089190),(1698,17614238568164229386743450646725435398),(1699,1040432131183288470),(1700,89464679944430731848351769),(1701,1035933475800924213),(1702,2810197),(1703,292170473846215003929512673288),(1704,136904768676053),(1705,9187487472685860192329),(1706,1035953272715100322),(1707,1531362967366049812),(1708,106114214789265),(1709,106114214764689),(1710,34155881083312061513179161),(1711,16980410540),(1712,1049464070926041191),(1713,12147122197),(1714,12581116343169574944788),(1715,990912328639144093),(1716,13134568225872584024105),(1717,84628386370166254490329113),(1718,139650863104125),(1719,761199607497687089),(1720,99517748977817),(1721,990910679707459780),(1722,12618104422856248696902),(1723,136904634474695),(1724,99517749108905),(1725,125359158362309),(1726,106689659152058162130133000),(1727,12987016787982039982112),(1728,62266800977619704754708614),(1729,77076621928286323230351494),(1730,864776898751234107),(1731,292183169190877664491053121606),(1732,12101528030949210136584),(1733,27808430157957108569636872),(1734,9187509969790659010726),(1735,12282380423),(1736,8412688192243150422164),(1737,10920927384338698674214),(1738,1711436585126092892),(1739,114861087508179586625798212),(1740,138555109965933),(1741,292184982837838984368496099348),(1742,126041880303552395066245140),(1743,1481734860644696132),(1744,140203370799303),(1745,32644723813294625893433412),(1746,118780098020886115820675078),(1747,292172589650911815061104410632),(1748,103366957998189880329822233),(1749,1393944954803470532306562123364968728857985028),(1750,12618104419006816870422),(1751,12101573072442572193860),(1752,3800421132487614578713),(1753,1148527869094854710),(1754,17114644654),(1755,2924887),(1756,8338910223697456808082),(1757,279804977834523939713377796104),(1758,9408767325229794173062),(1759,255046176679849920945535090713),(1760,10330361346455935041553),(1761,13023932792477858709526),(1762,8117409651884117090444),(1763,12986944727637813633041),(1764,118210789040275),(1765,12581165902560712269860),(1766,102762421346442267177754649),(1767,7600927857561365094534),(1768,1878069772278399068),(1769,106115422937254),(1770,12544240880419607224340),(1771,1481701871268839432),(1772,136353602519124),(1773,139650124816530),(1774,139650124816541),(1775,1891547581784653856),(1776,3800421132487614603289),(1777,1445673074249875476),(1778,1531345375045763140),(1779,11474424317879643684914),(1780,10367507065323370291225),(1781,1035923583283822759),(1782,1144017120562225307),(1783,76774906955183586295390356),(1784,10330613552982870114321),(1785,1031423832416870548),(1786,12544348973407935168532),(1787,1139532216055283766),(1788,34155881083312061513310249),(1789,12550840468),(1790,12101501001654193168401),(1791,1026926276546166837),(1792,107600891978832145730543714),(1793,13134644792563807584292),(1794,1026919679476400193),(1795,98964436025409),(1796,810740300292562984),(1798,345761116286968219347333376463141248147590),(1799,8744788135113588580515),(1800,7859128224800969089181),(1801,9335119974269313196195),(1803,7600977395508267212957),(1804,7600900826617349382285),(1805,11437373172956055117849),(1806,810740296265924657),(1809,864783495820910632),(1812,1135030264286052448),(1815,12581134352072405491732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d442db85f51965 0x2a0470c81f711d2 0xd4612b80050372 0x2d44422828b12d9) (w 0x2a0470c81f711d2 0x157c11281d104de 0x95c00281b905ca 0xf5c6dc435186a2)) (q (w 0x23a400385f50b46 0x157c11281b906a2 0x14540825705ca 0x388c02341b98082) (w 0xdc21a8c42916a2 0xff21b8c1c30852 0x23341fec4d10b56 0x55457184230a42))) (q (q (w 0x20c03f80870e8a 0x1ae416286b5013e 0x32d410282871b26 0xdc4138827703a2) (w 0x157c32082e511be 0xb2402088d316a2 0x11c2e281b9111e 0x10a446c835111ba)) (q (w 0x2a0412b8e1903ee 0xdc446f4417800a 0x237420b829b04e2 0x95c70c81f711b2) (w 0xd4421480051502 0x9dc0e1828a882f 0x105a145ce1904ae 0x37fa20bc0470682)))) (q (q (q (w 0x7dc1a8841703c6 0x1454082571c32 0x33f21a8c429008e 0x38640fb888103ea) (w 0x11c0028a8104ae 0x275c087441786a2 0x2a5a2f6c039047a 0x10a403280630702)) (q (w 0xa1c16240658372 0x47c162c27103a2 0x386412b82e500ca 0xd442148b510abe) (w 0x224c665889c80cb 0x2d242378bc317de 0x55406487dd114a 0x2c44c80070846))) (q (q (w 0x9c4041807f010e 0xd440dc886b03ea 0x10465a8047082e 0x2a145408e1903ee) (w 0x1417282570642 0xf406d8304823f 0x1c3433b866119fe 0x63a2fac01b0e1e)) (q (w 0xf40ac86770d4a 0x19a616a86870d06 0xc1618686110609 0x196c339803d020e) (w 0x18243b087650cd2 0x159c23985f50892 0x1ba436a83871702 0x36c33f430d8036))))) (q (q (q (q (w 0x33fc369803d08ba 0x1c342fa86770cc2 0x1db430484490e1e 0x380a00dc01b061a) (w 0x63a186c1e5076a 0x31cc38886870d4e 0x180400e81590892 0x26cc3b283050c12)) (q (w 0x26b411e86b30d6e 0x1714156830d0036 0x6e27a84ef09fa 0x31dc30485f50891) (w 0x26cc35e8765047a 0x6c3a1874d0e8e 0x13d427e85c5055a 0x23cc1fe88e48037))) (q (q (w 0x55404f801b1202 0x9c4041807f010e 0x6ec09d82050386 0x6e27a84e700e2) (w 0xd440fa8371110d 0x18046558c72831f 0x56406d87650d6a 0x17b4222835b047a)) (q (w 0x24bc06487f50072 0xab444389010f92 0x1aea0acc09f075a 0xe411e847d0cde) (w 0x115c2378bef0fda 0x27c00380c91692 0x35426a854c86b7 0x5641ad887f06e3)))) (q (q (q (w 0x13d400d8155075a 0x1c27384fd09de 0x1c42e282ad0376 0x51c1b8401b840a) (w 0x108c0054159800e 0xff60ac837182aa 0x1d8c4ce874519c5 0xff443f84410c12)) (q (w 0xff643d85c5055a 0x33241fb85990ca1 0x21ec00d83fd10ea 0x7dc0948cb50b02) (w 0x1116043807f0106 0x244c51e899f163d 0x1126156890f0fca 0xeb41ad8a4108fd))) (q (q (w 0x8142e282ad0036 0xd6e04f8b4908ae 0x1fa45df8ac11479 0x2fbc224835b127a) (w 0x27c0a380c91786 0x2d245a1845708de 0xab41a88007088a 0x4a41bc8041196a)) (q (w 0x1fc04181d1064e 0x47c0c78271010e 0x2a040fb80470abe 0xc845428e19082e) (w 0x1403282e504ae 0x28f445886e0831f 0xc14083823c86b7 0x1b8436786b5070e)))))) (q (q (q (q (q (w 0x27c06487f51162 0x4a44a2801b06e2 0x194102811f064e 0xb140418087196a) (w 0x7d4138827703a2 0x95c70c81f705ca 0x157c02080051502 0xab41a8842916a2)) (q (w 0x6e02384170b8a 0x47e4b281e31105 0x282411688e91089 0x4a612b82e503a2) (w 0x4a609481f51c11 0x2922116c0c905f9 0x20bc27a84411162 0x11bc5f78bc31072))) (q (q (w 0x27c0a388410c4e 0xc120a3c835000e 0xe44d643719366 0x2f0c4ae89190316) (w 0x25dc313846f17de 0x23640f1886e888b 0x11260e982711122 0x220c43585c5167d)) (q (w 0x281444244739102 0x242a23fc96f1146 0xd04239459987b6 0x7dc0238599055a) (w 0x1454082571c32 0x1624458875088e7 0x21d426b83f5079a 0x56471484f507fa)))) (q (q (q (w 0x1fc04f80d5110e 0xc9c5238a8502aa 0x311432080070642 0x32d42de823104e2) (w 0x74c13b841b0846 0x10443d85511c2e 0x78c435862b041e 0xb9402384491c0a)) (q (w 0x38640fb8473023e 0x222c0028a8104ae 0x11cc2248e0503c6 0x2a0412b8e1903ee) (w 0xd6a06ac047000a 0x36d4706411f89ea 0x9c462283210512 0x386417280d503ea))) (q (q (w 0x356118800504ae 0xf244a88de11231 0x25dc08f895d17de 0x25bc45187f3013e) (w 0x106c0aa894311ba 0xa6c1a985bd0846 0x7d423f411f948e 0x47c13b815983a6)) (q (w 0x11c02082571c32 0xa6c1a980d51c2e 0x3540ac411f800a 0x2cfa0acc29b06a6) (w 0x25bc45180c91732 0x16f4211815512ce 0x291c08f815904ee 0x95c70c81f70536))))) (q (q (q (q (w 0x8c470b80051502 0x7d45ed411f81aa 0x11c12b8e1904e2 0x47c54b40d581aa) (w 0x72409440d581aa 0x95c5a982711056 0xd0417a8824823f 0x20ac17281290392)) (q (w 0x4a654b804701aa 0x29ec13b812f00b1 0x47c523812903e2 0x95c70c80d5152e) (w 0x16670b8047000a 0x224413881c30531 0x35612b8e19000a 0x3541b181a30725))) (q (q (w 0x16444889cd0be2 0x166002825705ca 0xe1a06ac35f01a9 0x7d460a411f82ea) (w 0x11c2f880d51ada 0x16612b805911d2 0x55206ac15f0219 0x162094c7f30192)) (q (w 0xb9452f406580ca 0x7dc20b88d882b3 0x1454082571c32 0x237a0e4c0590852) (w 0x21041a988870036 0x2d4421483510642 0x6e172825700b2 0x108c10284450251)))) (q (q (q (w 0x291c03f8087196a 0x9c413b81d10536 0x6c46e888503ea 0xc841a98a851082) (w 0x385c172800700ca 0x95c70c81f70082 0x2d442af80051502 0x6e02c83510852)) (q (w 0x221443783db031d 0x10a40e4828b02b2 0x6e00d805906a2 0x5442af82e5028d) (w 0xb14622807f0106 0x32d4211841b107e 0x9dc5a1829b0b7a 0x6c41281f504e2))) (q (q (w 0x157c5a8842906a2 0x1040238e1700b2 0x2a0412b8e1903ee 0x17fa00dc2e5000a) (w 0x1d1c3b280658882 0xd8c6e7412995c6 0x34dc2fe41479ab6 0x10dc328893882b3)) (q (w 0x726285800a831f 0x7220f8c4411521 0x296c57241c98a3e 0x78c11d41f789ea) (w 0xa2e0688c6c8513 0xc1214cc0cf18d9 0xfc41e34351841e 0xd6e249848f0aea))))))) (q (q (q (q (q (q (w 0x198a1b1c2011685 0x181a1e4c03d0cee 0x72c11443db9882 0xff60ba838c87e3) (w 0x11e420bca990c89 0xe4a214c3ad0b8a 0xb6458244378586 0x112623383a2888b)) (q (w 0x2f34383447383f2 0xe46be8d7e88ff 0xc2a2bac18b055a 0xf3c24f4599803e) (w 0x5160a282768bdb 0x600086ab03d9 0x1bda0f6c5c503ed 0xe9c1fb41f78cca))) (q (q (w 0x17d61e78dae8be3 0x17fa1edc3db070d 0x2bea334cae51472 0xeb4564467785ae) (w 0x25f44f8881c8cff 0x25f2341c341067e 0xb7c18b46a58682 0x3d607a87788d4f)) (q (w 0x14be4aa852f128d 0x14742838519101d 0x146c28489228d57 0x25f2386c947103e) (w 0x1c3e4a2881d0a3a 0x250a388c33f1031 0x12fc4aa475d9446 0x204a3bfc97d12c2)))) (q (q (q (w 0x23ee25f8517067e 0x242e19e8a1b10c9 0x24c249ccae70ad5 0x192c4c5c5130a06) (w 0x26b62e48c32933f 0x26b24dfc9c10789 0x1d7448c49ad8c1a 0x274c178475d92ce)) (q (w 0x24ec511894c9397 0x19bc58f49d39222 0xbc448e89130d92 0x183c30880b51446) (w 0x11a46b349d783c6 0x28264eb896a940b 0x78c2e289a905e1 0x374a4d4c60d0c22))) (q (q (w 0x1d3412586bd1802 0x18342e28569066a 0xd9c50a4a4183c6 0xe4c1c581a30326) (w 0x2d04056829b1022 0x184436586bd05e2 0x12dc4c1436783c6 0x27c1d38a4e9307)) (q (w 0x1834308848d091e 0x16b42d5882e9493 0x16b42d2883a949f 0x269454a856694b7) (w 0x20ec33f83ad0e32 0x297e417860f0c1a 0x29ce33f83ad164d 0x20bc421883b1196))))) (q (q (q (q (w 0x232e307860d106a 0x2d44e5860f1979 0x105c58f4a7b8c22 0x2a064d28566882f) (w 0xfee24683fb078d 0x2a0e28385191261 0x31a2548c0b515c1 0x2de469b818f0012)) (q (w 0x2a5c194824b0c96 0xca412582df0622 0x34dc28585fc9533 0x2b063258821157b) (w 0x2014564c3330495 0x1954285837515c3 0x238c69b864b0f6a 0x2bc6281880e95d3))) (q (q (w 0x2bee3258d3714ea 0x24593c7ad18d1 0x20125a9c18f16f2 0x2d56476881f0682) (w 0x2f361258c1d18a5 0x299c470834b1099 0x229c316895497b7 0x2004316881297df)) (q (w 0x304605a89a89803 0x209c451889f1132 0x78c2e285689883 0x554270813898a7) (w 0xd2c4c04c73829a 0x28bc1254c7790d2 0x2af43254cb3866a 0x2b0619f8ac0996b)))) (q (q (q (w 0x192671c8e3165e 0x1c6436e85e50dfe 0x32f42d68bdf0b36 0x18ac31687670ed2) (w 0x1eb41d083a50f06 0x20240048c83112e 0x6c53a89f10a16 0x16f432584e70c1e)) (q (w 0x2352032c18f0c92 0xcfc68ec88f0c5a 0x28fc2ff4d5b9802 0x205440884410cfe) (w 0x28fe40b881b1016 0x23644668a7311a5 0x19442f28a3f067e 0x2f7c674862f0972))) (q (q (w 0x16f4307860d0b5a 0x18ac40c4a3f8c92 0x18ac46d4d6d9002 0x35b419f8d7d911e) (w 0xba251fcd5b147e 0x287451f850b00ca 0x63c1758d370c96 0x2fbc1a08d1c80cb)) (q (w 0x36e627a8428947f 0x25ca6e7c60f0c16 0x18b442d4d4b9a96 0x142c42b4dff9092) (w 0x140c2fe4e038ffa 0x264e0c789929c0b 0xdca037c18f00dd 0x63c5314373831e)))))) (q (q (q (q (q (w 0x27160c789c494c7 0x2aba0ccc18f0331 0x63c5cf4aaf831e 0x29be0c78a6e973f) (w 0x291a542c18f1509 0x63c0054a47831e 0x22460c788908017 0x22585c18f1615)) (q (w 0x63c61f4009831e 0x2b160c78ac4987f 0x17a25fcc18f17f1 0x63c6c145e9831e) (w 0xa160c782849b07 0x4626c0c18f1b01 0x63c4fa4119831e 0xba60c782e893eb))) (q (q (w 0x1020b3c18f02cd 0x63c0234041831e 0x2dc60c78b70808f 0x383a6dec18f1b79) (w 0x63c7094e09831e 0x2d8e0c78b629c17 0x6e25b5c18f16d5 0x63c02c41b9831e)) (q (w 0x6e0c7801a80b3 0x7220a3c18f028d 0x243c1418f831e 0x150426e85328393) (w 0x2d945be882289bb 0x2df6314897296cb 0x132c4a5862d1139 0x18a444d4e0d8972)))) (q (q (q (w 0x216c31488609137 0x2df65be89549c1f 0x384e451862d12a1 0x2286450862d129d) (w 0x259244dc62b1135 0x252a4a7c94d0c52 0x20da4b2c95b0c52 0x254241ec83d0c52)) (q (w 0x245934e158c52 0x227c316894c964f 0x224c31689109c2f 0x387e00587689c33) (w 0x189a52cca590479 0x18a440c44838906 0x276c2b44e219026 0x269c306891d122a))) (q (q (w 0x235431488da934f 0x226e44d88a09c47 0x120a450c5190f69 0x2df20e6c1cd0386) (w 0x78c2b485bd0c8e 0x2502241c60d129e 0x229a712c8990c56 0x2592713c9730c56)) (q (w 0x24ea4b2c4c309a2 0x22724a0c9410c52 0x192c5f74e298c56 0xc540b683229c57) (w 0x1d945e54e2d86ea 0x2ef25e5cb7f0c9e 0x127424c811117b2 0x18a44ab44998072))))) (q (q (q (q (w 0x5b42c78aa4893b 0x2ed419183131bd6 0xb7c1ba88e9151e 0xd2c5e688d3109a) (w 0x15a25dac6410682 0x78c2e28bbd1872 0xf34506896d12f6 0x25d430684f10972)) (q (w 0x22a431689570c56 0x2b94515854097b3 0x1c6438b89a50e72 0x25d261cc18b0cfe) (w 0x344c69d8e31893a 0x44269dc7d30c72 0x36e448f4e3382be 0x182c4a48a8d12da))) (q (q (w 0x12e44ab4db98c1e 0x15d451184991292 0x211448f897b12da 0x164c32944998316) (w 0x92c16f83750626 0x1d7441f4e358652 0x16ac71a84989c6f 0x18cc31885ad13da)) (q (w 0x28fc4f88d5a9c73 0x38e431983850972 0x1b1c2de8c349c77 0x78c05a8b170c92) (w 0x243c449891d122a 0x33ea61ac60d105e 0x19445bf85e50eca 0x2dfe0c582ad0072)))) (q (q (q (w 0x34dc71ec50b1065 0x210c41a87fb14be 0xd0419f8c3516fe 0x16b44f685ab0932) (w 0x38ec71c86330c62 0x27b42d58e3b1c6e 0x21a224cc6310b5a 0xd0419e8981143a)) (q (w 0x247450e885294bf 0x210c50e88229c6f 0xd0419e8e3716fe 0xcf450e886296ff) (w 0x297c5bf8e0712f2 0x297e31882eb0b5e 0x269423d84e70905 0xbc436486c70cde))) (q (q (w 0x253c05a834103c6 0x130c2668941107a 0x297c319860f0c22 0x18a46a544838932) (w 0xe141a089f112aa 0x297c24185b496ff 0x2602241c4990c62 0x34ec4a48db91872)) (q (w 0x25b44bd891f0882 0x348c24c860f12ea 0x297e31884830b66 0x12e419f8b7f1c41) (w 0x2a625bfc4990c66 0x214c0328a9986ea 0x18c424185b3123a 0xe1452f833d0682)))))))) (q (q (q (q (q (q (q (w 0x2162032c3290496 0x92c19e8e251532 0x2b944b34c398652 0x269439c8aef12de) (w 0x30e465e87190e2e 0x192432585bd09ce 0x348c24c818b0c1e 0x19452f8b7f0906)) (q (w 0x1945ab8e2680cb 0x12641a083290496 0x142c404406594be 0x2044241cd370c96) (w 0x1e4c4f889608933 0x145c41047939a6a 0x38d461a496f92c6 0x1e4c31889ed0b56))) (q (q (w 0x297e0328341067e 0x297c4b28e370b69 0xcfc325896f0c66 0x18c41a0833d00ca) (w 0x244c28b880a92df 0x194318896f0b66 0x20424b7c64b067e 0x72252fc93d0a2e)) (q (w 0x214400d8a750a16 0x336470741c996ca 0x256a5bfc9ed143a 0x1c4261ac95915ca) (w 0x30d447d85170c52 0x26945bf81c91a26 0x297c65e8a7b0e32 0x192c2de84e712de)))) (q (q (q (w 0x18cc30786491a6e 0xcfc194824b0f26 0x7260328341067a 0x125c5be8e35147d) (w 0xd040e489810efe 0x1941c286330c62 0x25d425f849c80cb 0x1a41b941c992c6)) (q (w 0xd2c1258b9f10a6 0x6c44f8891d066a 0x31741c5837d0106 0x40c25c8e1906d6) (w 0x247c03288cd0c66 0x26a44d382f0893b 0x78c24e890f016a 0x18445278919122a))) (q (q (w 0x1c4631885ab13da 0x385c40b83d91591 0x22b4600477f91b2 0x8fc056829b100a) (w 0x1d3436586bd05e2 0x184401c81e30ad2 0x1dfc41987938c1a 0x27c42de85070bfa)) (q (w 0x40c3248d370c96 0x22b601c8a408eff 0x21144bd896d17b2 0x16b403288e31302) (w 0x2fba47dc9ed0c62 0x360a4b7c8e113aa 0x2ed24d3ca6d004a 0x28fa4d4c63113aa))))) (q (q (q (q (w 0xcd412589a9145e 0x11c408188fb12de 0x1c4431984b90efe 0x1942d689ed0a6a) (w 0x288c4a448fb8c62 0x7a4d4c84512da 0x226405882af1942 0xbc4167823f0476)) (q (w 0x1b2c33886bd06ce 0x24fc0f185690e9a 0x1844469892111d6 0xd9417443678c1a) (w 0x205c1c68c5d0a16 0x19c45678ad102ea 0x288c65e88d90e3a 0xe43ae8367016a))) (q (q (w 0x16ac03282eb0c1e 0x14d438888fb1352 0x34dc31885ad13da 0x192c27386490b7a) (w 0x296c539883485d3 0xba42d6860f0c1a 0x1c4431886490b7a 0xd9a174c8fb0a6a)) (q (w 0xd9e49f89470b8a 0x19c41b283fd159d 0x236419a871d0496 0x2d44eb8a09163e) (w 0x183c01c875d06ce 0x26a417488cb0a6a 0x14d4032871111f6 0x18c42d589ed0b5a)))) (q (q (q (w 0x23644ea8e1685d3 0x18cc266849c86cf 0x2334538891e87fb 0x23ae31885af0e23) (w 0x2d423d81e31395 0x18444a0894f107a 0x130c2da483d8c1e 0x139c3198631107a)) (q (w 0x16cc38848fb8c96 0x18c41fe88eb11f6 0x1c46174853500ca 0xccc12583d91135) (w 0x12e44f88e231c42 0xf6603286330206 0x252443481dd14f5 0x2ba46be48eb908a))) (q (q (w 0x287453888ea91f7 0x23ae32584e71a46 0x253e5728a4b0cfd 0x29c44ba896d1292) (w 0x16f4307871111d6 0xba447d83d90c92 0x16cc42243d980ca 0x13d441e4711923e)) (q (w 0x25242d984c30b5e 0x18cc318891f1302 0x269c42948eb85d2 0xd2c449824b1016) (w 0x24743158335069a 0x20f247dc8cd122e 0x25045be84f50b66 0x23ac47d84c30b5e)))))) (q (q (q (q (q (w 0xba403286330c62 0xff629a83fd07b2 0x22a441ecd81187d 0x31dc1a6862b1042) (w 0x1f4c471898112ea 0x388c6598b7c91d7 0x194c1488dea91f7 0xb7c1ba88e90626)) (q (w 0xe2a474cd7d179a 0xcd41258365181e 0x19447588e91c4e 0x19447588e913aa) (w 0x234c0f688da91d3 0x7b646e88d911c2 0xe2c00282bb0e65 0x35b41b289d9028e))) (q (q (w 0xcd41a6834b0496 0x348c0f689d51c4e 0x23a447d8a030c16 0x1941ec83fd11d6) (w 0x34d44d4414785d2 0x12720f6c963123e 0x16b40328d350efe 0xba631885ab13da)) (q (w 0x1e4c3da862d1b65 0x29d4281883313a6 0x192c2de82e909b2 0xd9c31986491a6e) (w 0x51c2d685ab03da 0x40c318806513da 0x244c456896085d3 0x235c41c895d12b2)))) (q (q (q (w 0x1943198e0d1a6a 0x18c42d689ed0b56 0x304446c4367828e 0x2fba1ecc8e111a6) (w 0x288c4a343fd9882 0x27541fe449d92d6 0x274c3ae862d07b2 0x19417483671196)) (q (w 0x16b44f685ab03da 0x24f20f6c1470c62 0x20e44ac89131446 0x16ac0f68b151406) (w 0x51c31885ad13da 0xba64ea889a83db 0x7b40e480651c46 0x22721b3c633028e))) (q (q (w 0x256c31583d993aa 0x7241b38b1511ae 0x18cc032814703da 0x24ec316889880cb) (w 0xe14659896e828f 0x258c6e7891e8393 0x26044b6894912f6 0xd9e67a806e83db)) (q (w 0x105a1fec34116f9 0x1944bf441789ea 0x176c23289308ebb 0x1c3c32788651492) (w 0x11c4032833f067a 0x32e4498477f8c82 0x176c3c9c2df06ea 0xca432788650496))))) (q (q (q (q (w 0xcfc40e870f067a 0x18b4452864100ca 0x11c403288df12a6 0x118c5418982915b) (w 0x25a454d877e9197 0x19417588df1196 0x1dfe3ae88ad096e 0x210225bc4b70955)) (q (w 0x2f2a3bfc0650efe 0xe40c582ad0882 0x246c19f870f12ee 0x11c403288df12be) (w 0x194420877f0c82 0x19435288de8eff 0xb7c313477f8efe 0x232e52883e6915b))) (q (q (w 0x44246dcca71155 0x171446e48e981b2 0x23ee1a0884291d7 0x245e28f850b1261) (w 0xcfc4858941903a 0x25be1a0897d1217 0x29e465e498380ca 0x2a6c17886c90cde)) (q (w 0x2d41a0897d1306 0x184442088df128a 0x1dfc03282eb0c1e 0xcfc53a881c8eff) (w 0x19446f877f00ca 0x89611282488eff 0x19446f877f0d49 0x269e16f8a768eff)))) (q (q (q (w 0x1944d4ca830c95 0x275e4ec877893a7 0x92c43283650082 0xd3419a834b103a) (w 0x25144e9897d12fe 0x2072504c0650efe 0x2aa4432850b0692 0x29063258649143a)) (q (w 0x20741b28a9713ad 0x25fc19a834d0496 0x25f41a5886500ca 0x25f2524c0651482) (w 0x269458f8cbd1676 0xbc436486c70cde 0x184452489691536 0x1dfc175860f0c1a))) (q (q (w 0x257c50480b500ca 0x141c2fe4a0980ca 0x314a524c64b1a6e 0x2c1cf4a4b8c1a) (w 0x293e1e187ad0012 0x296e004800b0f05 0x1954315836b1149 0x29044be4a5f92e2)) (q (w 0x2470f4a7380ca 0x18b44ea88a494ef 0xf5c07c4a7b80ca 0x246c31584bd12e2) (w 0x25141b58a23114a 0x29ec4a98cf70caa 0x194081897d12d2 0x28243bf875d14e6))))))) (q (q (q (q (q (q (w 0x282619a824a897b 0x32cc25e4a7386ca 0x194420877f0eba 0x1dfe2358626897b) (w 0xc6a53dc50b0c95 0xdd416f832302da 0x6da54dc3290496 0x53c0a9816900f2)) (q (w 0x229410f8a9a836f 0x12f408189530c5a 0x2b4603288df0eba 0x193c2ed8d671261) (w 0x207438788650496 0x25f419f833d0652 0x11c456884630e1f 0x1c3a568c06511be))) (q (q (w 0x11c44b886291bb2 0x19446f8ad100ca 0x1c3e03288df0682 0x146c568c5090011) (w 0x11c4355870c9677 0xdd416f831a8e1b 0x2e7e28c8a5a96ff 0x21941b28b5113ad)) (q (w 0xcd41a5881d0496 0x274c5dac97d069a 0x1c3c3ae8065097a 0x2f2e6fb864a93a7) (w 0x2f664a9862912e1 0x1c3c4e9806514bd 0xaec5b9470f8eba 0xcd41a5824b10ca)))) (q (q (q (w 0x25f41a6881d0bd2 0x8744c188df1482 0x1f2c25e85a90ab6 0x3d45bf421d80ca) (w 0x2a6c432824b16a2 0x40c10f833d0652 0x207207ac065097a 0x92c5a8833f13ae)) (q (w 0x260e19e88650652 0x11ac6e280911525 0x13c5a88779122e 0x159a4e9c7cb150a) (w 0xbc40e989c90b7a 0x1c7438c86cb134a 0x274c48d867f075a 0x92c4c18a85057a))) (q (q (w 0xcf4194881d10ca 0x183c3068611067e 0x25a405a87cb097a 0x254c1a0897d043a) (w 0x237c07a88a50c5a 0x1943ae870f128a 0x2dc4626815481eb 0x21942f48917009e)) (q (w 0x92c1998331103a 0x19541b7836514de 0x40c3d087cb05d6 0x1943ae870f01ea) (w 0x1943ae84bd176a 0x11c4eb40f581ea 0x2074432824b06ea 0xd0419f833d0652))))) (q (q (q (q (w 0x25c431588a50eba 0x237a023c06501ea 0x18ac452804713aa 0x1d7403280f512e2) (w 0x142c28f8896808f 0x234c1a0894680cb 0x8761a08be481eb 0x87610e88db11c1)) (q (w 0x54225ec0030ecd 0xca4401470f9bda 0x8723aecae1067e 0x2d341b9421d85d6) (w 0x260e53487e091b7 0x2c9a4e9c1e31299 0xb7c3258d370a16 0x1f543ec87df0036))) (q (q (w 0x275e19f833d0652 0x1dd21f7c3ef07a9 0x18346064a5f817e 0x16b42d983d494d3) (w 0x3cc25886371537 0x183c4c744b1898e 0x2b860238982931f 0x275a593c2ad19f5)) (q (w 0x38d46714b4d808e 0xdd45754b518c62 0x2f6c5dac34116e3 0xe8a5f2cbcd16aa) (w 0x32c247831113b2 0x139c1ba82df0372 0x19145e68b5517b6 0x234c3a384cf0f0a)))) (q (q (q (w 0x23846e78a4b0b8a 0x236446e88cd15d2 0x2d443f0882b11ae 0x182c31885a50b56) (w 0x2d32188cce3008e 0x2b4c570460b95a6 0x2b8656987e09497 0x2ba63f586290fe1)) (q (w 0x16d419e8a1d1c1d 0x2ba4319863109ae 0xff671183fd008e 0x292c1fe460b8c16) (w 0xc441fe8ae10c16 0x2b345a64311808e 0xff6671831117ca 0x11c1fe8acd0fc1))) (q (q (w 0x2a6400b43118622 0x2df419e83291c1e 0xff66898e230682 0x1f841a089d70fed) (w 0xc441fe84b1008e 0x236c125431199c6 0x1f2c19e832910ca 0x2fc0dc877887fb)) (q (w 0xca41fe88650496 0xca412541b9867a 0x207448b81b887fb 0x2f6402387f5067e) (w 0x269c1fe41b98d4a 0x11c3fa81b901e6 0x3ce671831111be 0x19bc0dcca7908f1)))))) (q (q (q (q (q (w 0x1fbc53483ad0e96 0x11c30789ed1736 0x130c3f487e51306 0x1fc43f586330972) (w 0x11c3ee862b0c5a 0x209c31688368623 0x142c3168a7687fb 0x356c69b864b00ca)) (q (w 0x12c62d28d0880cb 0xe1a032c065147d 0x38f43fd417d82fa 0x1a962858c828c17) (w 0x82c01b817d14a1 0x364c5a083e50606 0x1d2c37486bd0e02 0xab41d68a690e9a))) (q (q (w 0x1920bec44103c6 0x196079831115a6 0x1d62181ca651acd 0x15aa188c0090016) (w 0x26743a2847d05de 0x192177c60f0c1a 0x18b43f540659a26 0x243bd47eb8fba)) (q (w 0x1f7431587f091b7 0x19444d8ad30fe3 0x24c2032c0f3008e 0xeb46d1489b8bb2) (w 0xf341eb891b0882 0x176c49884690956 0x1da255c60d0b7a 0xec02a8dc71776)))) (q (q (q (w 0x1bdc37a86790e5e 0xf941f583991486 0x183c30886fb0e6e 0x12ac352403b808e) (w 0x25a402ac6490c96 0x207443289451216 0xcfc19e868312fa 0x18ac4b888df0682)) (q (w 0x3cc452862d12a6 0x2a8c1fd44ab80ca 0x24d21fdc4631506 0x19442f781991316) (w 0x194467146118f96 0x14141a6881c8cf3 0x152c49a84191262 0x1f2c33c85ef0332))) (q (q (w 0x12ac4af861112fa 0x18ac4b8862d12a6 0x11c3fa80f3114a 0x237a0ccc06519c6) (w 0xea255c06512de 0x18ac220817d05de 0x25a44bb83ad0c5a 0x251448d895f0956)) (q (w 0x66425d84c50982 0x237c452862d12a6 0x11c07980650fea 0x19bc53c898e8077) (w 0xeb40f1856b0e96 0x25b448f8949108a 0x18c468985ab0c1a 0x11c3fc89bb13da))))) (q (q (q (q (w 0x135c4f681ec80cb 0x26ec032863309aa 0x1faa032c0470ff2 0x3ce023806513aa) (w 0x1fb20bec60f0371 0x1fa43078b1517a6 0x19bc0be87f71406 0x1f9453483ad0e96)) (q (w 0x18c42d685ab1736 0x1fbc0798a030fd2 0x38aa079c9ed008e 0x1d2c337847909ce) (w 0x51c1d681e314d2 0x275470b8e1907fa 0x19043188d130b56 0x1944dd89ed0c1e))) (q (q (w 0x724032414781e6 0x1960798ad3028e 0x3ce3fc8ad31c61 0x11c03287f113aa) (w 0x11c17480f2828f 0x18cc0328147098e 0x65c03740658076 0x1fc1c940f38352)) (q (w 0x25fa0a3c09f023a 0xec4ea817d80ca 0x6e60328a408333 0x20740e4c9170c95) (w 0x18b41fd895283db 0x1940dc8199114a 0xbbe32a817c85d3 0xccc43280551039)))) (q (q (q (w 0x18444af89690662 0x664452862d12a6 0x251402387f50372 0xd94125806505d2) (w 0x15601d817d05de 0x254c4a284bb07f5 0x21045b1839285d3 0x11f438e86cb162e)) (q (w 0x1943e5803b0c1e 0x3bc03d8c7287f7 0x27c05c8147103a 0xdbc1b28a6f07f6) (w 0x283c48d83ad05de 0x18b44a982e900aa 0x6e44b48199114a 0xec0be87a101e6))) (q (q (w 0x11c03287f50f96 0x25f453982ee808f 0x19401d897f008e 0x25c43158c4e808f) (w 0xee01d8065008e 0x11e285851f0f69 0x225a02ac00b11b5 0x146402a40658a06)) (q (w 0x3be098809c80f7 0x8920a3c0c718d1 0x7cc3bc417d800e 0x6e605f87708333) (w 0x472112c0c10ef1 0x18e031816b0096 0xba662d821d1111 0x1d144ce8b9315a9))))))))) (q (q (q (q (q (q (q (q (w 0x15546a242ef875a 0x15ac1778bfb0aa6 0xff647d882487f7 0x299c4448345108d) (w 0x26740f183fa8957 0x6e21fdc3ad0e8a 0x75c33041b98196 0xbbc05380b70977)) (q (w 0x29e27b899d15ba 0x2de27b80b916d9 0x8aa262c1f90ee9 0x152e18d8321051a) (w 0x154e639816f0299 0xc82308c33f0ff9 0x1ba0e5c31b0396 0x19e6001813116ee))) (q (q (w 0x7600e80210949 0x296a341c3cf1015 0x306468346a58a16 0x1fc6196824a8fd7) (w 0x1dc23f1c3a30fc5 0x7cc3ba489783e6 0x23ee0de858891b7 0x11ba485c55119dd)) (q (w 0x141c450491789c6 0x24d601181229143 0xbea077c46b01dd 0xeb442944c5898a) (w 0xed42b5496f90be 0xc24072801e92e3 0x70c4e34983860e 0x262e2ad8ced0b3e)))) (q (q (q (w 0x263e38c86131501 0x189a4e3c0090db9 0x15cc32449d785b2 0x166c0e18cea947f) (w 0x350432f4a418b3e 0x192432585bd09ce 0xe060b583809487 0xf4a525c2e701dd)) (q (w 0x16944c541f783ee 0x299616c8cac9317 0x2c32533c1f50ee9 0x141c5cf4a69841e) (w 0x2a060fc877894e7 0x2eca4b8c1e512e1 0xa3c1c04a83841e 0x2a660648dfa8703))) (q (q (w 0x285a551c2451315 0x5bc09b4add8b56 0xeb46cf83e4826f 0x2ba616a801e95c3) (w 0x2d36433832f1095 0x4de1908137064d 0x4da020c0410891 0xf3c11744498a0e)) (q (w 0x99c09a8520845f 0x99e0a6814f00a2 0x20525a8c5bd15c5 0x7c45f14b7d97ae) (w 0x6620f8c5c90552 0x89417e82f705ba 0x28943ba4b93946e 0x2e7e51287709737))))) (q (q (q (q (w 0x85a5ddc0bb03d5 0xd0c4334bcd837a 0x2f666fd8c5097a7 0x2f965ec89e50321) (w 0x303e51b8a250f05 0x147c608c5db0c99 0x30e606087529833 0xf0455384730921)) (q (w 0x28dc512875288e7 0x31360668bd89883 0x313e2d78c8d0af1 0x2eaa629c9951b39) (w 0xe1c37089950e8a 0x142c02a4bab855a 0x1b041594c5d8a3e 0x1b065bc85228567))) (q (q (w 0x1b025bcc4e718a5 0x44a360c64b1a6e 0xac123402d805a 0x1a7c1838113040a) (w 0x31ce36f86e31366 0x1ed2641cbf31199 0x2fb423f4c8d8bb6 0x2bb223fc0b51892)) (q (w 0x2812576c0911a4a 0xb5c6bc4a058a16 0x336616c83209967 0x1cca671ccff0d51) (w 0xbf417b81fb05ba 0x27ac1c34ceb946e 0x1cfa223c2b1088e 0x1fec411801b0186)))) (q (q (q (w 0x33d634f8dde93d7 0x341e0c58bf50556 0xe1a684c0c30019 0x308c0874d259bc6) (w 0x32ac6714c2396ba 0x338e35986b51366 0x2f3a5ebca3717ad 0x6c5f34d3b8036)) (q (w 0xb6059802c9a8b 0x352e3518a3719ad 0x27aa6adc4c30c65 0xd1c5ec8c511a96) (w 0x351440e4d4b868a 0x2f9c40e4d4590ca 0x207c66a819097cf 0x38c077894a8323))) (q (q (w 0x11b400440ef81b2 0x6dc6e2809d00a2 0x61c33e41b78262 0x35f60e98aaa88db) (w 0x360641181f50e7d 0x36040fd81f30e65 0x36062a88c3283e7 0xe8a0ccc1991081)) (q (w 0x360e4eb8dfb012e 0xbda6c9c4590bd9 0x367622a8225844a 0x1de26cfc9a517c5) (w 0x2fc3b94db383ea 0x371e2fb896a9b73 0x7cc17a82db0e7d 0x33543bb4dcf97aa)))))) (q (q (q (q (q (w 0x14540044ddf9002 0x13c5314de38a0a 0x378c6e2814f1bd7 0x330c3b38e078262) (w 0x381a02cc059097a 0x342400684bd8006 0x381e01c823c9987 0x383e0988de3029d)) (q (w 0x1d6270bc99302a1 0x217c00d8cbf097a 0x2d0a70cc2d9102e 0x12f40f94e1f93d6) (w 0x12f616c89eb1c3e 0x27ae16c801b1985 0x1adc6184cc39036 0x315440f4c318d3e))) (q (q (w 0x345c56c86b498ab 0x5e46474ad9875a 0x206402c8860991f 0x144004405985b2) (w 0x338c11d4d179b8a 0x323a671c01f0cfa 0x369c14f8ce30976 0x61e0bc8187003e)) (q (w 0x21e225dcde112e5 0x323e3258d370a06 0x338e55184bf1419 0x140c407834310ad) (w 0x2bea710c64b1a6e 0x34dc0324e27867e 0x144c60840658c96 0x2bc6578864a9823)))) (q (q (q (w 0x271e4298e0b138d 0x215a705ca751c41 0x97c2f04e218baa 0x155405280009c57) (w 0xfac2b387a3005e 0x11b2000c3ad15c6 0x2bc692417982f2 0x7fc024446d8302)) (q (w 0x23d44dc45558b62 0x2bda4dcc79d0ee6 0x152e16b854b02da 0x21941258d4506c5) (w 0x27ac4604e31910e 0x23061a2832f10c6 0x22fa4f5c3471c61 0x230440d48bf80b2))) (q (q (w 0x2bc08648c1868e 0x33fc1844e318302 0x325e16b8c9699ff 0xf1a146c28d07e1) (w 0xb6c70843f18842 0x143e2878a728843 0x36e2174c38505d1 0xec5264a738192)) (q (w 0x20b601d882c949b 0x286a563c55d158d 0x18a45864a1b8a16 0x364e3148d92961b) (w 0x366a5fbc03b17ed 0x108c3054d9b8c52 0x5f6170817c8c17 0x27e2534c62d14d1))))) (q (q (q (q (w 0x6c6f749f98076 0x18e0b880629b73 0x72a09fc39d027d 0x2874705417185c2) (w 0x2ae07080aa8397 0x3ba117c629045d 0x18b44c140ef85ce 0x260e3158a82873b)) (q (w 0x221a0c6c18d088d 0x111e42087f51726 0x1ffa541c257026d 0x7cc17e4def8eba) (w 0x224e5e888929c17 0x245a708c00b18d1 0x116c2b2409b8136 0x26743a2847d0f46))) (q (q (w 0x2b6434b81d703ca 0x75e05783ad19c2 0x5e22b2c25303a1 0x7ec5a147a39b4a) (w 0x2b664328d45122f 0x1dea670c1cf0ac1 0xd8c3ec4e35818e 0x38de19783450fbe)) (q (w 0x2ae271ccb3b036d 0x31aa6f3c5511bce 0x38ee17e82f505b6 0x3141cf4e3d83f6) (w 0x10428889f3091a 0x123600d879d0996 0x4424f9cdad1621 0x2fac4334cf599ea)))) (q (q (q (w 0x26cc38f89f297d7 0x155c2c249f381c6 0x22746f0895a8aaf 0x1e0a6d6c9131296) (w 0xe942bd4e3f818e 0x7fc669848b018e 0x112a245c5b10c6a 0x385a225c67b0e16)) (q (w 0xd144f5463580a2 0x1de233dc32f0682 0xb644e7470b818e 0x19ae3358d7e939f) (w 0x20624f5c50710f1 0x385e40988011bc2 0x22647ce27191d 0x192c69b88970a06))) (q (q (w 0x28dc3b84e419556 0x28046fd4e4397aa 0xa4c61689e29c8b 0xa4e16b8c2f00d6) (w 0x30b600681f510c5 0x51a576c00715d9 0x2f541244e478aba 0x143c3254e4985ae)) (q (w 0x392e0e18c2e8a1f 0x30b2726c0030ef5 0x13bc6514c2d944a 0x328e19f888889df) (w 0x1f543ec8d3b0fbd 0x38dc1a38345065e 0x2a1e1c287f7150e 0x2d34545c3451515))))))) (q (q (q (q (q (q (w 0x328e1a38ca2969b 0x26e600d86211371 0x30c6e28deb1c1d 0x159a69dc2d90006) (w 0x13bc09f856b1b56 0x37ae1e689f29b57 0x387a71bc13f0ad5 0x330c4ae41f383e6)) (q (w 0x377c00d88009987 0x2f5e5eb88389bbf 0x2ab4727c1cf0c4d 0x2764329832108de) (w 0x32e616c87fd1972 0x394647787b713ed 0x2004636809301a1 0x2a5c4ec87529ca7))) (q (q (w 0x27bc43488211cab 0x395e1a2834706a6 0x35d62168d751249 0x2cce72b89ef1665) (w 0x3e244dc89b10c9 0x1c545b640f9897e 0x39464928e508e2b 0x6c72bc9d90ee5)) (q (w 0x2b5c6a68d929cb3 0x3560ad80d49a9b 0x16ea6bac42f1ae9 0x4c23e86150c32) (w 0x14cc29f8d7f13a2 0x1cc4624811318c2 0x14544b0447d8d02 0x77c11c45bb903e)))) (q (q (q (w 0x1eb40048e108473 0xa4614885f28d03 0x1cc669b850b0d01 0x31a2630c5b309b1) (w 0x19642f983d71b92 0x267e4cf895e9b27 0x1b0c05a82ad08f9 0x1b2439e866f0d3a)) (q (w 0x371c48e447d8316 0x344c6728d2312e6 0x2ccc4cd898099cb 0x4cc0ac499b93de) (w 0x56616c8af70d82 0x564360cac11115 0x26041a984711336 0x22a41aa88c71666))) (q (q (w 0x26244634ac193de 0x11c41a9899b02b2 0x5664f78b331302 0x231c54b82df16a5) (w 0xca43258d3710d2 0xd4c0ac888b067a 0x27bc5608b331302 0x17c601585f082b3)) (q (w 0x200400d8bd50eed 0xb5c6c7499b9092 0xa42c883669583 0x3e41bc83770ca2) (w 0x264a1b3c65519d2 0x30c70789d906ee 0x2bde3dc801b0ed2 0x2cce5088ce307a9))))) (q (q (q (q (w 0x300a5a9cdd707cd 0x8aa601cab91a16 0x71463442938526 0xdd419089d9182a) (w 0x3482685c2d71b1e 0x2cc17d818703a6 0xeb4673809f014a 0xe44b98ce312d6)) (q (w 0x564238891d1bc2 0xab448289330f9a 0x229c07184591086 0x4c46f18d3a830f) (w 0x219c00d877d1a77 0x16ac4b589731a02 0x2fbc0c38b1d1422 0x40c16c836712aa))) (q (q (w 0x229c12089791086 0x300c6d08972830f 0x3e41e68b3312d6 0x229c238810319d2) (w 0x82c3d14b1d9086 0xe46d38c87021e 0x2ba23d1c2ad02b2 0x2c441ab83051be2)) (q (w 0x2f744aa4ae981c6 0x2f764b985ab15d2 0x2c5658a8ce512a9 0x338c40580f91c2d) (w 0x1fec0818a111666 0x2bc669b8af09667 0x1b92601cd131a85 0x18b44f94c2b9856)))) (q (q (q (w 0x338e2858878990f 0xc00288c30f59 0x244c51188389187 0x1a943254ce592b2) (w 0x37264ce8d569b8f 0xfda1f7c3ef0965 0xc6c32c8a5d0b26 0x3e46d08ce88637)) (q (w 0x20dc0eb894c94bb 0x249447789511222 0x372434b41d78f6e 0x1ede05780e31c62) (w 0x1c0e180d119a5 0x278c18b837b0456 0x176c4e3431785ae 0x2bc5d848ef90a6))) (q (q (w 0x33a6151867c9763 0x368634b899d1761 0x258238ac7151a51 0x372644e894b0f6e) (w 0x375e45187b712a1 0x2d4632481d316a1 0x23e45264df185ea 0x383e2c085f291f3)) (q (w 0x30463258c111c09 0x130c5b786211825 0x25d44ab85ab07ae 0x2bb43a94b6f95d2) (w 0x284c434845518da 0x2ff45ef896d12ea 0x31a2576c84512f6 0x2f5460a8e490386)))))) (q (q (q (q (q (w 0xebc1cd4c1385ae 0x1ce458f848118ca 0x1a5c34f89b3133a 0x5646838acf0d2a) (w 0x2db2683c4f50316 0x5646924d659aca 0x208a702c0e30316 0x384642d88531bc2)) (q (w 0xd141a38d4517b1 0x3552718c32f0496 0x7cc6aac01b08d6 0x396e16c87fb1046) (w 0xa7c6508ab31195 0x1a5c35a86fb0556 0xbec0e982ef15e6 0xe468383ad013e))) (q (q (w 0xa7e27a818b02b2 0x396a155c2311a95 0x232e4118e1f0402 0x2a244318bd110a5) (w 0x341c36e4af382b2 0x1cda683c09f0186 0x2bbc41d8e5b85de 0x74c100818b09ea)) (q (w 0x387c5eb883f105e 0xd141a387fb1046 0x74c68f482f8556 0x19e45a180ef02ea) (w 0xddc1bc8c9f0f06 0x1954590801b0072 0x3be40a889d1226 0x5645e8829f12cd)))) (q (q (q (w 0x153c3a28568853f 0x11ac51e86270dc2 0x246436e85c5055a 0xd8c0e9829f122a) (w 0x56400d8d071686 0x202a14fc49705b2 0x20ee0ac881b17a2 0xa7c449c8931145)) (q (w 0x20bc57980ef1076 0xd1c0ac810306ce 0x208a077c2ab068a 0x339a14fc7fb097a) (w 0x25bc25ec1791b4a 0x33d4551820b040e 0x38c01c88bf1b4e 0x214c42a8e1108b2))) (q (q (w 0x216c6ff8797109e 0x2456156815908e2 0x369468fc3ad19cd 0x81c55181791c32) (w 0x369c45f8cf50416 0x38c3168de10072 0xe5421a86dd08b2 0x6c69d8af7081a)) (q (w 0x2454156815908e2 0x12f20bcc99b053e 0x33d41d6820b040e 0x38c01c8e191b4e) (w 0x202c5998c0108b2 0x201c3c8880d1026 0x230414f82ad02f2 0xd1c0ac84711336))))) (q (q (q (q (w 0x5e6155832f068a 0x4c467a817504cd 0x327c3c180e31686 0x11c43de894b1642) (w 0x82e00d834702b2 0x38c17786970221 0xd8c4a8896703a6 0x13d46838bd11686)) (q (w 0x56401c820b0316 0x82e1a28af30036 0x2cc36f801f06e1 0x63451e852d06e3) (w 0x38c29e808b1a4a 0x1b740c584f5055a 0x246448888e5121a 0x56400d820b1226))) (q (q (w 0x2052045c34515e6 0x224c44e420b9076 0x564417820b0116 0x3bc0bc82ab068e) (w 0x264c5b0806e8117 0x1ccc1bb8379000a 0xd141a384711972 0x22c2077c32f0496)) (q (w 0x1b3c0ba854709ce 0x2bdc07183511a4a 0x13440ac80c301de 0x2cfc0e982fb013e) (w 0xaac14f8c5900b2 0xd1c7188a111c32 0xcbc12582d9068a 0x194460486d081df)))) (q (q (q (w 0x3bc40980e306a2 0xab470c80590b8a 0xd9c14f8a1118b2 0xd1c0ac899b1182) (w 0x38c404582ab068a 0x166197824b0206 0x34b2077cbdf1195 0xd4458f8c7d1702)) (q (w 0x21841cd862b041e 0x1a7c35b8bdf005a 0x1b8c4d989b7133a 0x63451e86df0dc2) (w 0x21540c584f5055a 0x5645448863109e 0x35ec5e14179868a 0x189c042807d0ac2))) (q (q (w 0xd8c23581b70cf2 0x1e0c542837706f2 0x6c3de8655193e 0x185c6e8408585b2) (w 0x171451e8d270dc2 0x343ac8767055a 0x5645fe8bdf1aaa 0x21427a818b0036)) (q (w 0xd1c23883850206 0x21616c808b02f2 0xd4430d82d31a59 0xb46b688190d52) (w 0x26cc4db869f17be 0x63451e86df0dc6 0x203461384f5055a 0x21440a881b100e)))))))) (q (q (q (q (q (q (w 0x216045834702b2 0x8046348bdf1aa9 0x20044248ddf0036 0xd1c07780850f3e) (w 0x22c16c82ab068a 0x164197824b1c62 0x3be15189d0810b 0x28f429680a506e1)) (q (w 0xab40c6853d1aca 0x5e60c584f501c6 0x216c431884f10aa 0x82e1a281591512) (w 0x18842d58deb19d9 0xe1c04e895b0dbe 0x17140ba80ff167e 0x74c638826706f2))) (q (q (w 0x18b45a1813113b2 0x330c5908c9f0f06 0x11c408187bd1296 0xaac1a2834702b2) (w 0xb64105801b0116 0x6c6848bd88117 0x6ac322409d8416 0x74c4a685c50357)) (q (w 0x1da404f8cd506c6 0x31941cd8ae9163e 0x1a7c39e8c95005a 0x1c7c4ce87450f02) (w 0x1b8437186e71366 0xab40c68a3d0dbe 0x22c0c584f5013a 0x22e10581590036)))) (q (q (q (w 0x201c40681791025 0x56404588151036 0x1e040d5408b868e 0x1714370809d8e8a) (w 0x804156889f147a 0x377c45184f503a6 0x352c045889d1092 0xd1c0ac8059010a)) (q (w 0x38c4197824b068a 0xdd4729832280b3 0xb6402c82ff1a16 0x40c1a3832f0496) (w 0x34c318405988e2 0x22e0c3881f010b 0x9043518bd3103d 0xb4c0198d2c82f3))) (q (q (w 0x349c1a88b81047a 0x2f740c3c2ad041e 0x26dc34f86b7005a 0x1b7c37189b30e3e) (w 0xab45e88a3d123a 0x25840c581791086 0x241449981590116 0x642045c8a712f2)) (q (w 0x349c5f0417983f6 0x2c744b0818b17a2 0x210c15688a702b2 0x1e8c088419192f2) (w 0x30a44c1420b8072 0x284462c896b12e6 0x90451e89608483 0x1a7436f820b123a))))) (q (q (q (q (w 0x1b4c4d9866d0d42 0x2fbc0718b110da2 0x210c156819112aa 0x92c19682d102f2) (w 0x564453808b169a 0x25e43e689051266 0x34202cc05912fa 0x92c4d380911a16)) (q (w 0x40c02c8c2118da 0x16f4458405988e2 0x292c542809f1392 0x2b54440408b93b2) (w 0x292c045809f03fa 0x1dcc4ce84f50f3a 0x28a2045c01b01b2 0x171400041798b62))) (q (q (w 0x81401581791102 0xa6c04583050222 0x26743a286fd136a 0x1ce44d986e90ce2) (w 0x2bbc39a87410e6e 0x97c17481030882 0x1ffc438879b0956 0x62c1fe8ca30682)) (q (w 0x3552000c15909ea 0x286443a408b85ce 0x40c1b3887f0002 0xd04435888505d2) (w 0x26e46b3400187fa 0xddc31a41798a0a 0x4c46f189d90012 0x6c3ce81790ee6)))) (q (q (q (w 0x33fc67489b482f3 0x14b405989b30dd2 0x14f46b287350e82 0x62c27a8aef031a) (w 0x40c43a817910fe 0x1e6c25582e902b2 0x328c3ff887110ee 0x18b40718341110a)) (q (w 0x44407789b48417 0x62c08186950dbe 0x19f410983d281df 0x321c1828cff0de6) (w 0x14b405980ef1366 0x13d40c6853d1aca 0xf7c59e887f0316 0x21f4071862d0416))) (q (q (w 0x21dc3cd81590002 0xd04435888510e2 0x21f45ef88828003 0x1adc0168ae9030e) (w 0x26cc38f89b70d3e 0x26d443a86df0dc6 0x5e443f818b17a2 0x40c4358001055a)) (q (w 0x21dc25582e902b2 0x221465187ff10e2 0xdd472b40018682 0x221c3ff801b0002) (w 0xba465184ab0682 0x2d458a400180b2 0xf5425940ef9112 0x1a120bcc46b0ab6)))))) (q (q (q (q (q (w 0x11f43318a571776 0x36c06f82c90546 0x62c05a815913f2 0x31cc4ca8ba48417) (w 0x16b410589b50dc2 0x93c0bc896b0116 0x1c415e83270c4e 0x2a14173813108d6)) (q (w 0x24cc0818aeb0efa 0xec3e687cf120a 0xba4651881f0036 0x36416484970956) (w 0x62c44480b513f2 0x22e0ac80ef12c2 0x31246bf81bd0e59 0x267439e8a4d14ae))) (q (q (w 0x1b8437389b3132a 0x286404541798dbe 0x229c4fc80e312aa 0x3bc4b0818b16e2) (w 0x222405a897902b2 0x12ac1748ca3103e 0x3be5ab83668117 0x2474453898b0975)) (q (w 0x3bc4aa8245176a 0x247424e8bd112c2 0x25e40ac84710206 0x229c164819081df) (w 0x62c4fc419196e2 0x229c59e80e312c2 0x6444aa8b711112 0x2d404583fd01de)))) (q (q (q (w 0x44be8889103e 0x16417484ab1946 0x2a54304400182b2 0x1bfc39e8aef09ce) (w 0x11041c386e50dce 0x257c4bb82a90316 0x56409d8a7515b2 0x16644380011236)) (q (w 0x110468a8a1d12d1 0xd0c432899f12ee 0x448d8059103a 0x92c19681ec80b3) (w 0x202cc00100b2 0xcfc40e808b8392 0x165c123405980b2 0x32443288d430b1a))) (q (q (w 0x10c32485db1262 0x1f2c32a8a85057a 0xd0c43281fb05b2 0x10e40e832d0496) (w 0x2294021871512a5 0xd0c27b88651966 0x22c40e899f015e 0x10e02c8001110e)) (q (w 0x229202cc0e313f1 0x28144a980590f26 0x30644af89310316 0x207405a815914ea) (w 0x92c19e8865067e 0x300c00080430652 0x22941cd847a8087 0x364a077c841125e))))) (q (q (q (q (w 0x2a3c16c87cb02e2 0xc6c2a5419186ea 0x3bc1ba819102e2 0x15041d3802b0872) (w 0x1cf4240802d0226 0x1b9c4d9899d0d3e 0x36436f86e10dc6 0x63423683871236)) (q (w 0x25dc27b82ad17a2 0x221c43282d9133e 0x2bc19f83430496 0x22c40e8181065a) (w 0x40ac81031082 0xb64340408b8086 0x4325850b1a6e 0x192c2858d3710f2))) (q (q (w 0x30ac1c340ef8002 0x62c63a8171855a 0x92c195860b14b6 0x34dc021815901de) (w 0x29d409d86490b7a 0x3be000864b0a16 0x314c2d78b6d13a5 0x356c3708631133a)) (q (w 0x2f4415689c7070e 0x182c52d8c750316 0x142c07780b5067a 0x10c0ac813b14ea) (w 0x192c27386491a6e 0x350a077c0010116 0x134044418d94ba 0x964135826508a6)))) (q (q (w 0xc9c46181cf150a 0x6cc29184e11922 0x192c69b8497031a 0xdd41bb82d90c92) (w 0x1943db81d68113 0x2241ba81cb15f6 0x10c04580ef0caa 0x40c1c284710002)) (w 0xcb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1148556449149362201),(4,14631403667),(5,14631403683),(6,10872832112),(11,16711630906),(13,102815948365981),(14,1540295950055694343),(15,1582191373794258791636246970105860),(22,10330559509787811454981),(29,974901),(30,9740205143287027277828),(31,9740205152083120300036),(32,7859263337737592479878),(33,1148510819416809497),(34,9187383881097264046233),(35,1139532214645792832),(36,8560190063046580011160),(37,109962438246537),(38,109962438312073),(42,119860458881048),(44,26296424220610443245461524),(47,14942214005766452543494),(49,7379557909382296707220),(50,631417429492437165215276605465),(54,102816283893919),(55,95668115996806),(59,1585320401456734217),(61,9335047916675744858136),(64,114910240637065),(66,9298280477632254681113),(68,23295503728185844138706130538737771458064857399448),(69,1148554250126106649),(71,130869245464505973024653331),(77,117661972979867),(78,15385147566807594008612),(83,69294061646994597111317011953040465926),(85,35666890738840109945397256),(91,12544222867120810532893),(105,76171514163677233965932569),(106,1261042532360593428),(116,10256777031044749778962),(117,10256777044239291965458),(119,1148504222347042841),(120,401136700218132736694684876804),(121,869290396399902854),(122,1135023667215499317),(124,77078208492409444191617176),(125,963857191877664914),(126,963870386017198226),(127,963870386419859607),(128,963870386419851410),(140,631424682789077917966160699526),(143,1441240395807178800),(148,279807698323486981245152862244),(154,995415926722871430),(155,8043622687135627444370),(158,1585320400517308437),(159,250093812170447533423001124868),(162,71333006696414731956347029),(163,7859128224800230776966),(172,5704785983),(174,51675685662887813990250139063127580692),(178,126940679326662691903455254),(179,797232802361991302),(182,117658147291287),(184,77073190451017766291185696),(188,16120290017049341418877945700587715991304630584971947308793860),(190,1040449173949014168),(195,267915724011092581666875937731578651841379766315982852),(199,139103053308061),(204,1116992224464355368),(213,114861087508179586625798180),(219,37222846487515946744272974856313798803),(220,729669461565677652),(230,70126147164367078200500387),(245,11363649242107861958661),(246,16980574236),(247,2028404384168011847711556643110916),(248,279804977834492407918379769892),(249,56523960545023601475387420),(251,252561531298705554139634515972),(261,692763570505364143700780828504897687762493551351422910470),(266,10846928735012546469922),(267,10847144907794660253730),(268,20771479616322655426023469252228661254),(270,138551351525429),(274,1116992225336901785),(276,819750800968704162),(277,1035923583082487970),(278,99516809453721),(279,108211478892378172974243878),(283,11953940565911115702281),(284,10920927381589718278182),(290,14362935495),(292,7896030720147173081234),(293,1523770),(307,343041848540521826656499617527838088003718),(322,1148524019731210374),(324,10920927384338228887560),(325,7822243745500931227794),(326,100067035119783),(328,16040902827),(329,4665484102491733065686049713488021),(330,140200484659367),(332,117110270763165),(335,68008977250850352933437468),(345,2271823009066154195719340926566406),(354,37554585544326720830197337870600110220),(359,11363649242107258019859),(372,138550948823105),(375,15385039471619370197028),(384,1072075116632156291904443719688),(385,8080619764672686694534),(386,1396149973036613654),(390,107599010140682712871411717),(392,125358956970084),(395,5172583965429067996183228631416982),(402,869297544165146778),(424,11437445230550092947478),(427,103374594995273491332653087),(428,119686534117683002794442758),(429,70428046519326764671738004),(433,1031427131153162388),(441,6899906537417474179206),(446,17114259615),(448,9371810785588483023009),(449,1144019321196298385),(452,309519165776233375328737984532),(460,179227241136199),(461,6287752498754880331020211216056324),(462,421964591918609231565097876458729044574212),(463,108312768168070),(464,13355991186),(465,116009349562502),(466,124805442584710),(475,11953868503918762827780),(476,3791262810821603970887542994623255882623926276),(477,11953940565911115702276),(479,70125962651881547731435656),(482,116561924391109),(483,125358017413317),(484,1582206226354241226135316910358532),(485,125358554316997),(488,179226167279687),(490,15436677319),(492,1148541063234584630),(493,34156213048133198765490208),(494,126456052408487),(503,1049465171444646038),(504,125357748953229),(509,69288058043844768866875220448814374918),(510,1135006073418686504),(514,15053020595190753755202),(515,112710814679174),(517,120407396073606),(521,136904701550793),(523,37783433354953238615048212),(528,959366238043398301),(530,309521886043776930732528926745),(532,309521886228262389718572482633),(537,123159329734800),(538,10872832079),(539,7121226933356324978832),(542,3980836842683139703456632249735431159801757700),(543,3991994022093142498183660141172383771250524166),(545,3578997151557035933713),(546,117110539198621),(547,136342931832856),(548,626464460889091373759391301778),(549,2271867584580155762065474714730502),(554,12148121763),(566,25692072022790019326615574),(567,981902380739747986),(569,571997517122971441599870042246),(570,13134536690778379681813),(575,31058091864822055346328412373163492962974998667270),(577,139102449279060),(581,616563358426429548069238620294),(582,616562149500627947289085976628),(588,139102448680988),(597,138550546104385),(599,972895731307823254),(600,1121523316177813670),(603,968391031967523014),(610,69218087537911223741988928),(622,871615572245220233130392420382),(630,129665264115498192266797076),(631,1531292598890307652),(632,136903627808966),(647,16980287584),(658,1135030266232471708),(660,13577312604388260913200),(663,76171514105143635567362132),(664,69823915659915026832359586),(665,1576312102422495262),(668,250093207596888775321025060889),(681,57733070796056225020788876),(682,75264081780615867719270552),(683,13208400242012389695558),(688,126459139874978),(690,68310876637341842658328739),(696,1049464621353066677),(698,279803768797938281252567457817),(699,1062977070912282820),(703,8707908163811694452905),(716,3456776132010745004018079223040450416768843780),(733,9298154421375527026716),(735,119687825596956837415600194),(739,1148524020133937302),(756,869290396399935622),(758,103367511472574634396368969),(760,8560226109437931724809),(761,16040902830),(762,99136086636484344456749124),(763,34155954888303855178162196),(766,17047437516),(770,279807698323392388059248271392),(776,774704902177202220),(783,15938536383717355175986),(796,136903493492905),(811,12953452577),(813,14351864145614343290884),(814,14499438098204019703812),(815,13134568224770857803817),(816,14647012050793696116740),(817,14610172612439680614406),(818,15089733908562725355524),(819,15089787958356128956422),(820,279807698323495990643430916169),(821,12654975394655268053024),(822,3481897),(823,3514709),(824,3547417),(827,125906363785385),(828,463042169349179571497212215443),(829,136354810798145),(830,14462598659850004201478),(831,102762421292397422382063641),(832,14631403698),(833,7379400247656378327068),(835,15237393441090730926099),(836,15385134061506068627506),(837,15532708014095745040434),(838,3481929),(839,3219733),(841,10293634499191645536262),(844,10367579129515149434912),(846,3514649),(847,3449113),(848,3481959),(849,102816485318825),(850,9335061429123290472544),(851,102816619479190),(852,421969742677092898114105378711087295365124),(853,139103053717532),(854,3252519),(856,3350823),(859,3449129),(860,16020112000496532172603412),(862,3547433),(864,139654956744769),(866,250080512621206049824081870856),(869,3547445),(870,2547993),(874,3547447),(875,103367511400512091415044121),(877,193137991266184144307630505990),(878,109962035609672),(884,3547457),(885,1148544360092328098),(886,207996898847158477818741964804),(887,3252549),(890,3252551),(894,3449161),(895,3481969),(896,3514697),(898,14499618272979467206722),(899,14610298737421724516418),(900,215420307215227240267938709512),(901,1117009817724272789),(902,121510330073116),(903,76774906955183586295390348),(904,1144051210186719272),(907,3449173),(909,9187455939787927240776),(911,3383639),(913,12138489076939800231958),(915,3514711),(917,3219821),(920,139103053430941),(921,94568872820780),(926,3514721),(927,92369849565224),(930,3416421),(931,3449189),(932,1715930838434857028),(935,1616854396015837232),(937,17046978706),(939,292188005484523999757662289990),(940,125355198398564),(941,89070912028700),(942,105565599793205),(943,279798025256529416402686427142),(948,117658617004118),(951,15237560108916392214578),(952,116559105376340),(953,98966919331892),(954,105563989098560),(955,100066430959670),(956,16644325522),(957,89070643593240),(958,138549337931900),(959,124259243802771),(960,3416445),(961,123156175143008),(966,13208400238163494576175),(976,140203236270255),(980,15237542090120171667494),(982,14631403655),(985,4381525415372983356216728001593480),(986,119860459208768),(987,76467768206935826907766809),(991,564532698138107373520033136656),(1009,8117526748223207784582),(1013,69520282108335583481053334),(1016,12482781213),(1028,119860996178004),(1031,119860458913820),(1046,1396149973036736534),(1049,119860459012136),(1054,869295345007566982),(1064,8412471988114417819676),(1067,119860459044908),(1081,990909029164671124),(1084,119860459110452),(1094,869294795788623926),(1096,58337570675921678262050950),(1099,7822234731705210650708),(1101,1117023015085490220),(1104,1139532216055365696),(1110,124258908332215),(1111,102265454215226),(1112,15385147566806989971476),(1113,51513264203524986388969750141889331220),(1114,140200685731974),(1116,120960977117331),(1128,32069816148638473915791608779144110088),(1133,7084364968756828586048),(1139,7859155234852317593747),(1140,1261090910939324424),(1141,864759855247564864),(1142,138551350435869),(1143,9335119974268909715500),(1144,986394433817075869),(1146,120409074065542),(1147,1062976521022021796),(1148,1391646373409366054),(1149,108203214751035348977229859),(1151,10920927381589718278152),(1153,797232803100295327),(1155,102266125385793),(1157,13134644787066249257001),(1163,842272647731814548),(1169,138553096503420),(1174,14631403632),(1176,16644784332),(1178,972861642219094151),(1180,1337624621243465764),(1184,139104865722396),(1191,267426182052122370021991555097),(1202,9187514495932153389152),(1207,8412616112100734443564),(1208,13134536697925339521029),(1217,13208364209366676987945),(1218,103374594981762692249214998),(1219,13208377720165357772847),(1220,139654955802683),(1221,616563963479765780579032154280),(1222,12617964804669589348377),(1223,1535795100147032132),(1224,15369412771),(1226,3416373),(1227,15237870857287794835478),(1228,2150158270771006118228631549427716),(1230,3416405),(1231,16980574304),(1232,31133566426172603503026198),(1233,120410953269398),(1234,3481957),(1236,16980574421),(1237,2150175607069896720337866078683142),(1238,13134617770966043172905),(1239,126459139874981),(1240,1026915284316102803),(1241,3383607),(1243,3383655),(1245,16711852185),(1246,8707700969090300878988),(1247,69219342056131922356371597),(1248,1031448573240443021),(1249,118211795796118),(1250,1013416030708703366),(1251,76473302829213116002795564),(1253,1535756613347213332),(1254,1148524020402372778),(1255,959369537115160733),(1256,193140408490553001469529890820),(1258,17114341559),(1259,124258908332213),(1260,104466155282579),(1261,2072685),(1262,124259512524978),(1263,3449175),(1264,124259109585043),(1265,104465887043734),(1266,14295670931),(1267,1661896990164615260),(1268,29319919527918515348176964),(1269,9335047913926362038324),(1270,16711999717),(1271,2089023),(1272,16980287645),(1273,124825944698663512391999513),(1274,869295344739131526),(1275,2150158270771006118235229424582662),(1276,18740379584583234373206036),(1277,12987070831176964505632),(1278,1008905280966885441),(1279,14094344355),(1280,139102785282197),(1281,16711868629),(1283,10957897434779428896790),(1284,12483272757),(1285,136904567357609),(1286,136904701681880),(1287,119310501748822),(1289,13134590743870720811049),(1290,954858789118541908),(1291,136904768561305),(1292,136903627710633),(1293,1139536614504374429),(1294,16980418733),(1295,797230050293841964),(1296,7121258459103539544200),(1297,3726625148993387438105),(1298,12147957907),(1299,136902687924377),(1301,16979435613),(1302,1531271707766587412),(1303,17114341563),(1304,12148048035),(1305,138550947717149),(1306,1148524020402372762),(1307,12148088995),(1308,3023205),(1309,34155881083305464107999273),(1310,11806353092076257017881),(1311,139103859155109),(1312,70126220951332925597876389),(1313,76468284715779237496660009),(1314,102770058275970783453151252),(1315,105015240040582),(1316,17047724245),(1318,1396149973036736550),(1319,125908712857797),(1320,3763523139640452431888),(1321,140203706032311),(1322,9187491964736656031880),(1323,1387138925356941332),(1324,1661854653530554376),(1327,7084279393766033498176),(1328,99517413482644),(1329,6899884012822066233478),(1330,125906632220845),(1331,7084364970955851841600),(1332,108202661339699891323461673),(1333,33249260383967548939845673),(1334,106115422937238),(1335,1148524020670529670),(1336,17114644673),(1337,729669461565677620),(1338,16980385949),(1339,119861130395734),(1340,2072669),(1341,16980336797),(1342,255045572327589054522597621764),(1343,106115624198313),(1344,1117018613817319570),(1345,65893357053016709761564818),(1346,1148522920890466438),(1347,1135033010379825176),(1349,138550947881005),(1350,16711753897),(1352,84628386424216047893815318),(1353,1040449725517078678),(1355,104466155413667),(1356,102816485187737),(1357,136904835653801),(1358,1477220814650114065),(1359,1603340847884836900),(1360,1076457628526428294),(1361,616563963479774794375490879656),(1362,124259244089522),(1363,1040457422299799716),(1364,1139547061073256666),(1365,12550840484),(1366,131403183644834),(1367,2072787),(1368,106115422937242),(1369,10920936392636995239944),(1370,10920936392637465042980),(1371,1144031956787470359),(1372,11437445230550093021225),(1373,1040457422434017446),(1374,139654957080733),(1375,12101573072442572193800),(1376,12282404999),(1377,11437512782895236112425),(1378,71334666952927559860641949),(1379,1031441426414936227),(1380,12482682909),(1381,8117490725474308169876),(1382,16711950489),(1383,10330505466592283009044),(1384,995412629328732307),(1385,16711868569),(1386,12544240884268099248148),(1387,12544240881519320178708),(1389,13134590743870720876589),(1390,136904701452441),(1391,102762421346442267177951261),(1392,30528771529030002891366470),(1393,13134568224771998818340),(1394,13134568225872584286281),(1395,2924841),(1398,881490083948183217821212647592),(1399,12987016787981905764384),(1400,139103321686044),(1402,84628386424220445135052825),(1404,1031423832416952468),(1406,12952526881),(1407,16711753881),(1408,8707786535833684967581),(1409,136904701575369),(1410,117110136520861),(1411,117110136520857),(1412,12986944727638283100185),(1413,869292046472691846),(1414,13208332683068834390054),(1415,9187509997279993208996),(1416,11437373172956055093273),(1417,963870936913961112),(1419,11363649243207575085076),(1420,1582191373794443236556237485244420),(1421,1531291499445788692),(1423,12544348973407935283220),(1425,32644723786275776908001300),(1426,13577312604387119833129),(1427,111225344864155832655814697),(1428,32644723813298474989461524),(1429,279803768724151291762180300820),(1430,139652272201852),(1431,139654889734197),(1432,139652809531549),(1434,7859263334438789087366),(1435,12101501001654192971784),(1436,16711852233),(1437,121510330343571),(1439,32644797613767974040444964),(1440,10920927384338698674184),(1441,102816485245076),(1442,106115624181929),(1443,2393574425531799634104970014957638),(1444,127007687327907),(1445,10330424393002091962376),(1446,138550948757569),(1447,12618104424505784590406),(1448,13135221281903413469257),(1449,22065479058399670300753928),(1450,138551351279669),(1451,17114292407),(1452,837765198806908986),(1453,125352715067437),(1454,12618104419007823659030),(1455,31133049903827740552118294),(1457,869292046204256390),(1458,1026915284315185189),(1459,93701159931524692765458473),(1460,71334187360099641616343197),(1461,106113610735753),(1462,1531274456680013844),(1463,17176050852032711115006335839408131586418309006082948575993860),(1465,1148524020402356384),(1466,106114684551231),(1467,6383294111765882896529),(1468,15385579899724216172564),(1469,11437445230550093045801),(1470,1008905833205727260),(1471,1148520721598955670),(1473,869299743993495686),(1474,102265051390005),(1475,1657456062095818800),(1476,123708011577501),(1477,10330604558978157584404),(1478,130854770163776),(1479,17113669695),(1480,13577952160616398061616),(1481,136351589933209),(1482,12953542768),(1483,140203706032315),(1484,1026919682362179621),(1485,864790645130338368),(1486,106115691372688),(1487,954862637677748308),(1488,12751929368),(1489,106115154411564),(1491,17114194087),(1492,71636418769958504596865160),(1493,18777536190782666353022592745950412820),(1494,56221544649715656311455884),(1495,12544200348022356475909),(1496,12544348967910376710169),(1497,13208400242012121243686),(1499,1582191373794258791633498526580740),(1500,1139541005369638956),(1501,11363649259700249575429),(1502,99136086609449551411879961),(1503,84628386370172851560062996),(1504,13577312605488040771629),(1505,75264155635161002522738824),(1506,7084373982552615551020),(1507,1135009371148746817),(1508,34155733455309677091069977),(1509,139102516592694),(1510,10847144907794660253733),(1511,815240603533221912),(1512,279803768465896887926399508505),(1513,1135001672419385373),(1514,12147990675),(1515,1008905832870182952),(1516,99515735449665),(1517,138551351410741),(1519,136904701567177),(1521,107598567364772951415431204),(1522,9298118379387388854337),(1523,1116992224263053340),(1524,2695465),(1525,9297974255401676275756),(1526,1531274456545304595),(1528,10920657160113913798661),(1529,10920801280799883427865),(1530,10330613552982870097937),(1531,25691703047370651400871958),(1532,1148524019462701190),(1533,107606942186582415551791124),(1534,136904567349449),(1535,864790646271262784),(1538,13134644792563942072356),(1539,51343196109873635959484802685452058630),(1541,123314344747336099095494722),(1542,13134536697925339783204),(1543,1008905833675956320),(1544,139654957113517),(1545,7896030721795836543110),(1546,12282405028),(1547,532377692804023234221657227410),(1548,139101979648157),(1549,12544222866021097381913),(1550,105565600014461),(1551,3023201),(1552,138550746554427),(1553,292180146544188121310654791688),(1554,106115422937264),(1555,1008892082800304153),(1556,2089071),(1558,815242252531925036),(1559,7896030720147173081237),(1560,127246194837948621918511112),(1561,13134568224772871004201),(1562,881482829618542760213879627849),(1563,30528955996465789566951449),(1564,1144013822027309205),(1565,31133566412661804620914708),(1566,9187527992980495990848),(1567,869295345007591558),(1568,139650124816537),(1569,14227767359),(1570,105564995911839),(1571,59156649995001022158925768255099707428),(1572,1531277205727518740),(1573,1603343596932341796),(1574,959366236700909633),(1575,75264340165648283627307142),(1576,12483272769),(1577,15384998935372285378580),(1578,9297974253752610160668),(1579,837768495126552628),(1581,102266662002753),(1582,1139532212296941592),(1583,881516070392483148201413910548),(1584,616564567758230672852181655704),(1585,292187098531859823111512309828),(1587,66498890031626628634001542),(1588,97867407704198),(1589,815240603533221972),(1590,12282405012),(1591,13208400238161615437859),(1594,1139541012483276844),(1595,139654889570357),(1596,1589788262325731336),(1597,1603340847750127651),(1599,864785694038827049),(1600,17114710079),(1601,732920956631763835270667206681),(1602,11437512782895235981337),(1603,15237402456538739040281),(1604,10920927381589449711621),(1605,1062975419295498403),(1606,9335119974268373672000),(1607,139103321882689),(1608,124259512541362),(1609,202317723697231),(1611,12148170806),(1612,193520556802127),(1613,14020088513050473889869),(1614,14020088513050473832525),(1615,8264956585624875040796),(1616,10330613560679854186504),(1618,11437445230550361497641),(1619,105565196886075),(1620,815244451488366616),(1621,15385039467768126316549),(1622,125906229543085),(1623,12148170810),(1624,7822284272946888998961),(1625,100617462063273),(1626,17047724189),(1627,34156139337704900969807889),(1629,262469585527588075253608267780),(1630,12544200348022960726041),(1631,8412530538214551486492),(1632,8707732492637753811089),(1634,37783433354953238614933524),(1635,124259512262803),(1636,9187527986383426224180),(1637,309519165702428380786294333465),(1638,106390084321065884673318929),(1639,16644481203),(1640,27808430166968156451012616),(1641,100617461989524),(1642,99516809453715),(1643,815246101426044956),(1644,104466155479210),(1645,1121490871658397740),(1646,125906229297196),(1647,5152177735525100379534804260659225),(1648,126459139874987),(1649,9335047908976948912180),(1650,564568365139486111591265902617),(1651,25692699239097478362071048),(1653,99517144924204),(1654,70126220951332925597876386),(1655,13134644785966536302633),(1656,15238159087667168165958),(1657,12147916947),(1658,19647332181193240051105800),(1659,16980386005),(1660,2892057),(1661,13577312605487772540976),(1662,99516809191489),(1664,4169428086949006385193),(1665,1764762774112797123438590556241924),(1666,15237506057473788264470),(1668,815240603533222000),(1670,2150185509078721673959301611405318),(1671,819743653069250706),(1672,119860459159610),(1673,16711999657),(1675,66498963701488990584733843),(1676,2892105),(1677,279807093454676733519435530269),(1678,963875885588340800),(1679,250089580634908431006122016776),(1680,22064667280065436634521622),(1681,16711983273),(1682,19647332181193240051105812),(1684,84628386433217747979804692),(1685,98967590248507),(1687,11438129808479778914326),(1688,215418191336747967437795958792),(1689,1445717610175758384),(1690,16711950549),(1691,2072781),(1692,32644797613767974376046633),(1693,8301877105817029943443),(1694,15975209156996300570649),(1695,13171304057792448725017),(1696,1607835650211070020),(1697,2089190),(1698,9150427333206057779228),(1699,1040432131183288470),(1700,89464679944430731848351769),(1702,31133566520765790011596820),(1703,292170473846215003929512673288),(1704,136904768676053),(1705,9187487472685860192329),(1707,1531362967366049812),(1708,106114214789265),(1709,16711868617),(1710,34155881083312061513179161),(1711,16980410540),(1712,1049464070926041191),(1713,12147122197),(1716,13134568225872584024105),(1717,84628386370166254490329113),(1719,761199607497687089),(1720,99517748977817),(1721,990910679707459780),(1722,1540348728224424015),(1723,136904634474695),(1724,99517749108905),(1726,12550840357),(1727,12987016787982039982112),(1728,13134568225872583958569),(1729,1017916332270960774),(1730,864776898751234107),(1731,292183169190877664491053121606),(1732,12101528030949210136584),(1733,27808430157957108569636872),(1734,9187509969790659010726),(1735,12282380423),(1736,8412688192243150422164),(1738,1711436585126092892),(1739,114861087508179586625798212),(1740,138555109965933),(1741,31133566489239492302782484),(1742,1116992225336991897),(1743,128452537753125304679112740),(1744,10367633167212649619481),(1745,32644723813294625893433412),(1748,103366957998189880329822233),(1749,32522202727454306824080022823246494179316704788484),(1750,569520125813280629222543794201),(1751,12101573072442572193860),(1752,3800421132487614578713),(1753,1116992225001382034),(1754,17114644654),(1755,2924887),(1756,76774906955189633609343124),(1757,279804977834523939713377796104),(1758,1148524019664003206),(1759,255046176679849920945535090713),(1760,10330361346455935041553),(1761,13023932792477858709526),(1762,8117409651884117090444),(1763,1139533864718540896),(1764,4543789644565488335110046365229081),(1765,12581165902560712269860),(1766,102762421346442267177754649),(1767,815243902067245096),(1769,106115422937254),(1770,12544240880419607224340),(1771,626462344124871094481952415769),(1772,136353602519124),(1773,139650124816530),(1774,139650124816541),(1776,3800421132487614603289),(1778,1531345375045763140),(1779,2474746156628341608175289424560169),(1780,10367507065323370291225),(1782,1144017120562225307),(1783,864793395117391900),(1784,107603732813452689449590857),(1785,1031423832416870548),(1786,12544348973407935168532),(1787,1139532216055283766),(1788,34155881083312061513310249),(1789,12550840468),(1790,12101501001654193168401),(1792,107600891978832145730543714),(1793,9335047908976411115548),(1794,240186664894179648261174009876),(1795,10920801280799883444249),(1796,1067479020399337635),(1797,815232906212769832),(1798,9187455946936699248736),(1799,16040444007),(1801,117659958960240),(1802,117655731044455),(1803,569517102317941753621516615705),(1805,11437373172956055117849),(1806,810740296265924657),(1808,9335119980317432447020),(1809,1035945574925262912),(1810,1035944474742546516),(1811,139103320940597),(1812,1008906380075917408),(1813,130307430383661),(1814,9408803350728748187800),(1815,12581134352072405491732),(1816,136351589572673),(1817,10330460425648139870216),(1818,7859128216003466666008),(1819,59152694558651509091994531376534700036),(1820,37222704510648721182580007225554796691),(1821,99516809453652),(1822,815246651652546644),(1823,8265100711259184210016),(1824,76472860080324402086223956),(1825,954862638147543124),(1826,1139530017032069301),(1827,69219378954113222767190150),(1828,7896030721796440563864),(1829,64684283659445092863901845),(1830,89070643503128),(1831,115460667695267),(1832,529870376669163829950157144080),(1834,1144018771507519645),(1836,7010605020107605516340),(1837,13023856230184547590180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c2b7858d0b69 0x136426f862f0ca2 0x40c04480650a46 0x34dc0218471070a) (w 0x195407786490c96 0x350a032c0010116 0x140c340408997be 0x63616c864b1a6e)) (q (w 0x38120c8cdc91029 0x200440d8813055a 0x6ce07780430ff6 0x72641387b7106d) (w 0x1a7c24085f10225 0x10e437086e3133a 0x7241568605070e 0x27c0c881b31bae))) (q (q (w 0x17cc5a185ab0b2a 0x17940e7825904d2 0x138432889d7064e 0x634613852309be) (w 0xddc1ba80650112 0x56423882d90caa 0x139c69b80430c82 0x22c32485bd0c96)) (q (w 0x18c2032c0ef0002 0x2f442c080899992 0x19441bb88850be6 0x2094647887f0caa) (w 0x22c021815900ca 0x309c0b840658002 0xcb457887fb1036 0x16f402181590496)))) (q (q (q (w 0x22e07780010c92 0x206c4288bab102d 0x1fec3fe8c27143a 0x2d419f833d1c4e) (w 0x16f4077808b00ca 0x56400080430c92 0x54c03c814e8003 0x196704857c8087)) (q (w 0x13cc27484771c6d 0xd0c19e87fe8117 0x3bc308884681df 0x54e28f86a481df) (w 0x5c64de804f00dd 0x4c44ec8381064d 0x4c469d8c6d04ce 0x6c3a980c319aa))) (q (q (w 0xe144c0834510d2 0x416c87d308e2 0x22a40c38b6e831b 0x2f4448f8909126e) (w 0x1b7c4db871f1366 0x1b8c34f802d0d6e 0x25ec1568159070e 0x44b1818b108a)) (q (w 0x6445768c128323 0xe1c48f86e10e8a 0x62c4bd82ad17a2 0x377453a884512c6) (w 0x564081897f031a 0x1d4a0c6c0010fa6 0x304443441918186 0x20841a389810686))))) (q (q (q (q (w 0x25d20d9c001031a 0x38c0c389571786 0x26cc0008909126e 0x1b8c35b86df136e) (w 0x61e0ac82ad070e 0x22a45768b6d12ad 0xe9c0158439030e 0x120401681130a82)) (q (w 0x26743a2869f0e7a 0x11b437086e30dce 0x2f44156891f070e 0x564351897b108a) (w 0xd0c43480af0302 0x20840d9896309ee 0x44bf8001031a 0xcbc4c489808057))) (q (q (w 0xae000802b118e 0x6c50d80090ea5 0x70447c82f0805b 0x17c35f825103b6) (w 0x1f4415882a30416 0x25b44bd8909126e 0xca44638c19005a 0x164164833d10d2)) (q (w 0x62c0ac89f901be 0x208453a8963016a 0x222c1c28b2f067e 0xfa0c3c0010056) (w 0x1cbc339853300ee 0x76c0bc86610cb6 0x295c5dd8c490226 0x26544ce869f0e7a)))) (q (q (q (w 0xe1c37086e30dce 0x16406d80df030e 0x1f440ac82c913f2 0x25ec0c580b51212) (w 0xb44b68a7512c6 0x21a419488c71832 0x2cbc19f8821067a 0x41c2802b1116)) (q (w 0x247c53c8ad4807f 0x3064016896d1432 0x17f445c81b680ef 0x255c5b684e70ea6) (w 0x29d400d810300ee 0x1de16f88451832 0x14fc6058b8b0ccd 0x1f4415185fb0a82))) (q (q (w 0x1c40c58909126e 0x1c5c39c87d306e6 0xb44b68bb30bce 0x26dc102803b1832) (w 0x1a9c10f89750e26 0x1c743388a9101b2 0x29d44b180b500ee 0xca4463833f1042)) (q (w 0x25ec01f88a9108a 0x222c597833d10d2 0xe1c00083850056 0x22a403b871d0dd2) (w 0x231c05a8159007e 0xcf4434818b0652 0xcfc4108a7512c6 0xe14015888b165e)))))) (q (q (q (q (q (w 0x2de4326403f8002 0x2eac1c385bd0dc2 0x25b401f81e3055a 0x25ec60c818b005a) (w 0x2d40ac8a7512c6 0xcfc4108385165e 0xca4463833d10d2 0x25fc000802b1116)) (q (w 0xd144be40018002 0x38ec58288968057 0x425582d917aa 0x210c1a28822805b) (w 0x20d2016cb4d005a 0xfe325851d1c86 0xfc19e89f110f5 0x216201fc001005a))) (q (q (w 0x4016803f13e2 0xfe1a28842805b 0x219401683431039 0x24f425c894a80ef) (w 0x207c1a287fc81b7 0x5641a38bd282b3 0x2a6c2784159805a 0x1620bcc4b90c5e)) (q (w 0x3914319405993de 0x20440c3c90701de 0x56403b802d0002 0x6ce1a18858831b) (w 0x31820dbc00102f2 0x70631886331c82 0x21ec02cc0ad00b1 0x226449d89070382)))) (q (q (q (w 0x6dc0c080010206 0x56403b818d030e 0xd0c4114159805a 0xb40ac81878ff6) (w 0x11045c3865082b3 0x44d48944831b 0x40d98810836f 0x1dc50181c1805a)) (q (w 0x2cd44d786268393 0xb5c560814719a6 0x344c58980ef1a46 0x7040ac802d0206) (w 0x20ca03bc1c900ee 0x1dc0c340ef8a0e 0x38c44be402d805a 0x5661bf865480ef))) (q (q (w 0x25f403b8341110d 0xec40178b5280ef 0x6de0db8076830f 0x33f20e0c5c5127d) (w 0x726000887b03f6 0x7220e5c2df1c59 0x20d4016838501ea 0x2f1a0e4c001128e)) (q (w 0x444486a31c7a 0x14dc2c185fe839f 0x8643568645042e 0x14ac13d82b30cc6) (w 0xd5c182861705a6 0x1e0437f8b11130a 0x1a6c4d9871f13e6 0x349408686950d2e))))) (q (q (q (q (w 0x75e071862d0316 0x12340edc3470ffd 0x5e443e81d710fe 0x21c43ce806f00e2) (w 0xde4435879b10ee 0xb412f86a306ee 0x19546288353036e 0x73e0e4802d039e)) (q (w 0xde407f88e70ee5 0x5e40ed801b1cb2 0xb408186a31112 0x73c04f81b70392) (w 0xba404f8be483af 0x73e0e481cf03ae 0x72a0ebc63f0495 0x308412541cb8206))) (q (q (w 0x7240e78a030396 0xd043be41cb836e 0x36420edc0c5039f 0x1841df40418082) (w 0xe841cf820b8046 0x1244247841d15a2 0xe8410542178036 0x6c10b84670746)) (q (w 0x1063e780408417 0xd0402085b30415 0x7245058d3503b6 0xb400d81cb036e) (w 0x82e1738e388083 0x10426581db039e 0xb41c281030036 0x2d540e581c9036e)))) (q (q (q (w 0xe1410e81cb070a 0x391c1b140418396 0xd1c3fd41cb85b2 0x51c4ee8a82839f) (w 0xd8c0e589cf018e 0x82a0e5c2d90402 0x4ec06781f3053e 0xe1408181cf04be)) (q (w 0x10442181c9005a 0x210c628804107fa 0xcfc43d40418082 0x424188110d46) (w 0x424188110fe2 0x34dc4f5864a8393 0xbf20edc6a3039f 0x7ce0fd86331402))) (q (q (w 0x27c40f9832d0ffd 0x76e0e481db0496 0x37dc355805914ed 0x34dc3258c270a0e) (w 0x76c0bc89f119ee 0x6dc020802d0392 0x1645ab875c80b3 0xe140e489f103b6)) (q (w 0xb60db8041005a 0x16669b80ef0c95 0x4020802d106a 0x3be0218a62805b) (w 0xc4a0dbc15b1c65 0x58441641c985ae 0x7ce4f686ea83b7 0xe82105c16901f5))))))) (q (q (q (q (q (q (w 0x22aa10bcaa703f2 0x2d34470884d0672 0x87e0fc83a28433 0x236442681df1055) (w 0x91e01289348483 0x61427b8e5b15dd 0x8e61538238849f 0x1782128c4b91ae5)) (q (w 0x228432542598812 0x252400087f884cf 0xa8e0578d28853f 0x9041d68d4117c5) (w 0x344c4f688dd11b2 0xa4c61742a9909a 0x27b46a1429385ae 0xac62d8857e8557))) (q (q (w 0xace2f482550649 0x1ea189c5e70aad 0x24ea03dc64b0a0e 0x1d940c6431b9bc2) (w 0xc9e2c08d42864b 0xd5e31d85c30c89 0xb6417a8a2514cd 0x86454c880486cf)) (q (w 0xdc64268641069e 0x7d431284cf18cd 0x13d41168d7111a6 0xcec322880509ce) (w 0xdc41b388ab0c7e 0x23ac56688d70f4e 0xdc622a8b9a86cf 0xdc453c82a91a85)))) (q (q (q (w 0x18cc26388d508b2 0xd9a154c8e3119a 0x116423c87170f0a 0x13d431984c711aa) (w 0xeb446b82a911c2 0x2bfc46c8acd119a 0xabc15089f68553 0x238c15582a886cf)) (q (w 0xaa44dd88d28553 0xdc63a486448553 0xc8a1a8cc8106a1 0x368415143738126) (w 0x2acc1f1856a8703 0x19b40f185511876 0xe5658b86c7134a 0x38c6438b8f1a09))) (q (q (w 0x187c36a830a87a7 0x11646f482a287c7 0x10360598bae87fb 0xbbc5fd80a50115) (w 0x22e6558745133a 0x10e61688c850b31 0x4ac25289df02c9 0x624088412b8a5a)) (q (w 0x24e45594165806a 0xf8a229c551075a 0x2d7a1f1c551041e 0x17643da446d879e) (w 0x4a62f2812888ef 0x162a23ec2af0479 0x2f32106c5eb041a 0xd043e742338466))))) (q (q (q (q (w 0x12763d3848d8f3a 0x45608a80911a1d 0x3a225dc09101f9 0x3a6185830702be) (w 0x8ba25ec9bb1285 0x1b4436986a10e4e 0x13a661682fc845f 0xe4c1c581a91705)) (q (w 0x197401883e88353 0x37f44fb867d0876 0xf3c35782328063 0x4403989d100be) (w 0x43406a82811166 0xc2c5ae82f1021e 0x1c7c36586711c36 0xec389871d1366))) (q (q (w 0x4607180b50592 0x6c0a781310ee9 0x1ce09880ee80bf 0x2f6c00d8a5f00bd) (w 0xb9c039405f843a 0x127c06e81f680e7 0x2d5c44740ef8942 0x17142b341f791c6)) (q (w 0x119c03283a28467 0x382464540658c42 0x128615981508503 0x25d2279cb0b0725) (w 0x280c124451d9a86 0x1fac18a45338386 0x3b616b800701da 0x196232848500c9)))) (q (q (q (w 0x2d8a242c0070dd5 0x14f61c9838d06d2 0x26b22a5c4f71611 0x16bc31845578e8a) (w 0x18c426b85b48aff 0x372c6e645838c66 0x5fe0bf8dc08b2b 0x27322cbc12d0d0d)) (q (w 0x1734592459985b2 0x18f427586448b6b 0x9540a1827489d7 0x53a0a1c5e90566) (w 0xafc5c145c39676 0xaca2f0c393071a 0x19bc58d41418282 0x1e243a581aa8be3))) (q (q (w 0x17ee6148b268357 0x6a41c682c11705 0x13ce4e284f28c0b 0x945ac8b7f0fa5) (w 0x1a40338061004e 0x325c6c7460b8f3e 0x944e146118f3e 0x1894259461f8052)) (q (w 0x184419a879c8c5f 0x318a31ac60b0f9e 0x2874399463b9852 0x4740cf875a8c7b) (w 0x1eb2326c09f0172 0x196e60c864b0a16 0x1e7432d83310f31 0x18d631a860b0c22)))))) (q (q (q (q (q (w 0x1e7431a83330eb5 0x182c00280030c22 0x146428387ac8c17 0x18d632587ce8c23) (w 0x19ce28d85090f59 0x17fa219c43307e9 0x2c40f546858b8a 0x444007866083d7)) (q (w 0xd740c486d9021a 0x1eac3d880190db6 0xd7601c8ab2801f 0x11ec58f84e70c69) (w 0x1846308864a8d0f 0x1d6a352ccaf05ed 0x29cc08e46a793e2 0x67c0118005004a))) (q (q (w 0x1abe19b8cdc8d5b 0x1afe69b85030f59 0x28d236aca2f16b1 0x34dc24e46d985b2) (w 0x1b8631987ca8dbf 0xa9c3ad8b690e65 0x1a747038af50536 0xc36886d30cda)) (q (w 0x83c3e38069000a 0x22bc1688b670c16 0x262c28e85f3172e 0x3e425c87830ee2) (w 0x1a401480050006 0x1f2c3e9823105fe 0x1b841ef860b0206 0x16941e185768dc7)))) (q (q (q (w 0x1ee46f087c31546 0x1f2c30582ff0dc6 0x1f2a1e1c3df0462 0x265c1c845778c62) (w 0x348411f81750d66 0x1e6416181df054e 0x1f1c118806900c2 0x182c071862d0072)) (q (w 0x1d6c3398aca8dc7 0x43c0ba8183013e 0x19ce00280030222 0x19cc34a89b31a5d) (w 0x38c31680390dc6 0xb4436a46e38c16 0xc26587830dc6 0x1a40338061000a))) (q (q (w 0x1b843e987cb0c16 0x1b563dc83c30f82 0x2e240aa826d0405 0x1d6c28a81a705fa) (w 0x339c3ce809f015e 0x13641d68a2308b2 0x1ee407186d50ee2 0x40c11880050006)) (q (w 0x1b8401c83df0c16 0x1f3a36ac3c30f82 0x1e0c3b88ccb0c92 0x1f0436a80f909e2) (w 0xa400280030786 0x1f4c3e3860b05fe 0x36d207cc1030f96 0x1f2c03486310b56))))) (q (q (q (q (w 0x3e63e980f90f5e 0x1f2c03489ed1b69 0x13d431f84288787 0x34dc3e746d588b2) (w 0x19541b288af0daa 0x1e0c4dd87710f8e 0x29543dc80050006 0x1b8e3e580250046)) (q (w 0x1eba06bc19f01ad 0x1b8426b84c70dc6 0x3e43c783c30f82 0x56207cc7cb0fa6) (w 0x1a4033862705b2 0xc3a9860b05fe 0x19c0ac46e3800a 0x1d4c30582ff00d2))) (q (q (w 0x93a0acc0050006 0x2a6417a875b03a6 0xc3ba862302b2 0x1dc436f86e3000a) (w 0x102426384cf08de 0xc3e584d50f06 0x19443a94159800a 0x93e2f980050006)) (q (w 0x133c0ac87c11316 0x182c17f80690052 0x1f1c3d782310f96 0x3e4246877482b3) (w 0x1eca237c0050006 0x147c35f8519036a 0x8c012846f0c8e 0xc07c806700c2)))) (q (q (q (w 0x6d2237c0f902b2 0x2b340928247179e 0x943c7815908de 0x1f2c03380610046) (w 0x2e420acc00501f2 0x33d434d83530dfe 0x1d4c220818b0222 0x182c07180050006)) (q (w 0x12e43c187b9036b 0x1f2c00280030996 0x1a40338001142a 0x34d43de424780c2) (w 0x91c25787b9036a 0x5640008039142a 0x18401480250f5e 0x1f1c156806900ce))) (q (q (w 0x1400180f90eea 0xd4c69241598f96 0x38c04f818b0cb2 0x1ee424a87830be6) (w 0x12bc20c844d0b56 0xef426683f507f2 0x8c0128001142a 0x1a403380610052)) (q (w 0x1400187530c16 0x16ac12742478f96 0x1840148023077e 0x91c3c784d700d2) (w 0xc3ba87c7055a 0x1e3c56687cb000a 0x1dd41568159048e 0x1f2c002800301f2)))))))) (q (q (q (q (q (q (q (w 0x10f457240f98f8e 0xeb42e481e903b2 0x14743e087991b7e 0x646898d231442) (w 0x9c01187ab0f62 0x182c07187af0f96 0x1f020acc0010f4e 0x2d40088ad71a46)) (q (w 0x1f2a0ecc1590f3a 0x35bc30441e99a26 0x1d0c3b08c0503a6 0x182c013802307a6) (w 0x1f042e281e90a3a 0x36d2123c7cb1a46 0x1e5403487d303d2 0xb43a940f981f2))) (q (q (w 0x1d4a127c0050006 0x26ec3e543bd9b6a 0x8c26b83f4877f 0x106c20f87cb0052) (w 0x263c23c441981f2 0x10a61d684f50852 0x3e421185bd0c6a 0x10643d784590f8e)) (q (w 0x1f041e187d28833 0x1b8426387b90832 0x1f2c3c783bf0ee2 0xefe00280030f06) (w 0x8c46f0898b0f85 0x1f2c30582ff0052 0x1af470343c387be 0x16d428e876d041e)))) (q (q (q (w 0x15543ca898b054e 0x1f3c3cc834b0f3a 0xa401385d50bb2 0x3e43e5860b05fe) (w 0x11c41df83df0206 0x1400187830882 0x331405a879c8833 0x177c3ca86151442)) (q (w 0x8c3208ccb0852 0x43d385bd004e 0x106431a87c1075a 0xc3c180f90846) (w 0x10663e383bf000a 0x1f2c01480270961 0x1e542d88576887b 0x182c21e851d1bc2))) (q (q (w 0x91c3a9446f8f96 0xc6f083cf0f2a 0x91e220860b000a 0x9a40f18aab0f39) (w 0x153c700856904ba 0x17fc14d85e50b46 0x1a6c3a286ff0c12 0x1e5401c86730d2e)) (q (w 0x177c12387c303d2 0xa4013846f0f82 0x1ee407184270b7a 0x3e4211841f04a2) (w 0x1a40338419142a 0xefc30587cb00c2 0x1e0c3e387cf0882 0x6d2013c0050006))))) (q (q (q (q (w 0x1dd412782ad0072 0x9a0dac0050006 0x9e07c84230c96 0x1ebc1fb85ab0779) (w 0x8c0028003004e 0x107c3e580690052 0xfd2013c0f90836 0x1f2c014802309a2)) (q (w 0x9c07c841b083e 0x106c211854483d3 0x552128c02701f2 0x27c057875b034e) (w 0xf0c3e083ad19ce 0x3e421384230072 0x182c07181e90f5e 0x1e9c25f87b908b2))) (q (q (w 0xc26587710002 0x9c3e584d51c9a 0x7643ca40f9800a 0x39343b887b901f2) (w 0x94426a84cb097e 0x6400280030f8e 0x9c3e5860b0f62 0x1472013c1e90f5e)) (q (w 0x16041ea40f993da 0x7a62ad851c83b3 0x26ba128c5810ac1 0x163c28e425d8b02) (w 0xefe2c6851c877b 0x14721eac59b0a39 0x167428e43f58b3e 0x10662d0851c87ef)))) (q (q (q (w 0x8aa213c5a30a39 0x16041ee422b8b02 0x12362d3851c87bb 0x147224ac5ab0a39) (w 0x16a428e44b18b5a 0x15162d2851c8a3f 0x14722adc5910a39 0x17bc28e455f8abe)) (q (w 0x16362c9851c8ac3 0x14721ebc3d70a39 0x89c28e421b8436 0x88e111851c844f) (w 0x14722c7ca0d0a39 0x2a9c28e45919576 0x166e5a4851c8b27 0x14722cecbdf0a39))) (q (q (w 0x23dc28e459f988e 0x168e676851c8b43 0x14722d2cd130a39 0x14c428e44138826) (w 0x169e2c08d768a63 0x14722d4c58114e1 0x2a4c28e45ab8f42 0x16d62c08e248b5b)) (q (w 0x388a2eac5811869 0x16044b245df8b02 0x5f60be851c8bdf 0x14722f9caa30a39) (w 0x11cc28e46359482 0x19666a3851c88e7 0x385a339cb030a39 0x16046d646bf8b02)))))) (q (q (q (q (q (w 0xc5e2c083168dbf 0x14721f7c58107dd 0x16041494217842e 0x1b8e56e851c8527) (w 0x3382148c5810521 0x160407646e58b02 0x12162c0848481db 0x14722c0c5810b05)) (q (w 0x1d6221ec7c1087a 0x1dcc008867f1a46 0x1ec400c87c702b2 0x12fc3b484590c16) (w 0x132c50a84d10dba 0x1dec030806900ce 0x1400186e109aa 0x9b42a941598f96))) (q (q (w 0xbdc5c4838d05b2 0x1d6c17e81a70406 0x339c3b9809f015e 0xe43ac83ad1446) (w 0x1dd40ac873f0786 0x1dec071800108b2 0x13543b48a150dba 0x1b8425f84cb09a2)) (q (w 0x19c03080050006 0x5663e5860b00d2 0x40c0ac8d530f95 0x8c21943c3892e) (w 0x56401380610052 0x196c31f877c8867 0xc1638caf07c6 0x3a28ec60b000a)))) (q (q (q (w 0xb4c16a82d101aa 0x19c41858305130e 0x1c4c38e89b3136e 0x147417b809f0d0e) (w 0x34041fe87330eb6 0x1254006820f0aa2 0x1164071862d0002 0x1e0c30585390ee6)) (q (w 0x1f2c001800502b2 0x1cfc3e587590c62 0x1840348067142a 0x1400183c30dba) (w 0xf0c36e87cb0afe 0x10ca007c0050006 0x1cca169c7cb0986 0x1bec04581df0cb6))) (q (q (w 0x110466583eb0efa 0xeb401c87b10032 0x5643c18c370eb6 0x1b740068003000a) (w 0x9c3ac83cb05a6 0x1840348067142a 0x32b2045c0050006 0xb4e01480250c5e)) (q (w 0xd4c5678d63060d 0x1a741c9838b02ea 0x8f435986bb1366 0xb4c39982c3054e) (w 0x19c50a80010eea 0x18ac006806100d2 0xe407c860b041e 0x1f2c0458bfd0dba))))) (q (q (q (q (w 0xc39f800f0ed2 0x1b3418342d3800a 0xe2c0ba8353159e 0x2bf456742d58726) (w 0x1aec4d9869d149a 0xb5414d823d0d66 0x1400180010eea 0x2d430582c90072)) (q (w 0x18ac10782d30ee6 0x22c5fe80f90dba 0x1f2c305800f0ed2 0x285400280030e7e) (w 0x3e030806900ce 0x285c21985af0795 0x22e3e5802709ae 0x27ec17e8b510ef9))) (q (q (w 0x1e0c22081750236 0xb4e002800302b2 0x19242de8c290c05 0x92c36a877d05ab) (w 0xe4c1c6829b06ca 0x34220875305a6 0x1c5c4d286ff0e72 0x1d6c27b84790e32)) (q (w 0x5643c182eb0d5a 0x131c3b48459075a 0x2b5a169c0050006 0x94001864d1c5e) (w 0xc163058023000a 0x1da418282d30ee5 0x1b743e586e1098e 0x1a40338a150116)))) (q (q (q (w 0xb4e002800300c2 0xbdc656811b086d 0x1df2182c06900c2 0x15f416185d70676) (w 0x18408d82f30726 0xbac356875b00d2 0x32bc31180050006 0xc1465786af060a)) (q (w 0x1417586ad0eb6 0xb0e3e586330006 0xc09280d70245 0xc206bc023004a) (w 0x17ac2f3868d0a56 0x29ac0ea86d1045e 0xd4c35c800d149a 0x46c1c9838d0536))) (q (q (w 0x1eac3d88019013e 0x1400181590f06 0x11b407280e7079e 0xc630582c9041e) (w 0xd24072c63d0ef9 0x4740cf875b069a 0xb0c3b980d70062 0x1d6421e8ad30ed2)) (q (w 0x1f2c011802505a6 0x1b7401383c50e7e 0xc007877b0116 0x1d445344031800a) (w 0x1eac3d8801907f6 0xc0ac87830c16 0xcf407240d7800a 0xc06b87590682))))))) (q (q (q (q (q (q (w 0x290c3be40d7800a 0x35c21e83ad0682 0x116400280030e7e 0x194c2f283da81af) (w 0x92c1bf817506aa 0x940648a99023a 0xbfc03480670046 0xc3ba87530c16)) (q (w 0x29c39b4023800a 0x346c27b85bf15de 0xab4011875b030a 0x1eb400684db0882) (w 0x1eac3d88019087a 0x1cfc0ac8783004e 0x6600280030eea 0x2bbc2f287a90e69))) (q (q (w 0x1d6c0c284f70ca2 0x1e0c22082ad0046 0xc3ba875302b2 0x34305820f000a) (w 0x35c3b98019079e 0x1dd439f860b0c5a 0x1da200cc0050006 0x1b74018801915a6)) (q (w 0x19c50a87cb0116 0x3c3bd806100d2 0x1da2007c0050006 0x35c43bd84f1036a) (w 0x1274197875b195e 0x1e0c3e58029068e 0x1904002800302b2 0x3a00cc00f070a)))) (q (q (q (w 0xd6c71d40238c22 0x18c43ad84e7013e 0x1a7419d8645021e 0x1b3c36987730f02) (w 0xb4431f8b11066a 0x19541a983650496 0x1d642e287ad08ca 0x1dec01c846f01c6)) (q (w 0x643ba87531376 0x9c30580230efa 0x187c3b487cb08e2 0x3c00280030e7e) (w 0x660028003001a 0xc00c8b390db9 0x3e00787cb000a 0x3c3e584b10aed))) (q (q (w 0xeb431d87528033 0x133c3b48a15079e 0x19c03086e1098e 0x1544305862b00d2) (w 0x110400c85b10eb2 0x1f2c2bb85b30dba 0x5643c1800f0f8e 0x62011c0050006)) (q (w 0x11042d887590cd2 0x28543c186dd0f8e 0x564030806900ce 0x3c3e585770b66) (w 0x1400187531852 0x1714324877c804b 0x1d643e380250b7a 0x14001800f0b62))))) (q (q (q (q (w 0x3c2012c7cb0aee 0x60c694812b0142 0x92c6c4875b005e 0xd9434a86f913e2) (w 0x8441e9877d06a6 0x91c32a84430426 0x1da40718db1079e 0x18ac3a980250c3e)) (q (w 0x1f1c22080190c16 0x5643c185b30dba 0x8c3bd824f0eea 0x14001800f0462) (w 0xdc2001c5770f96 0x171421486150c32 0x1802002c4f5075a 0x1a9c3b8400f854e))) (q (q (w 0x1dd419f87750002 0x275c68840198ee6 0x9619686aa8047 0x8a013c0010ee2) (w 0xe8c1d284070816 0x9c32540238006 0x661c280190046 0x1df401183410ee5)) (q (w 0x1df2011c32f0032 0x1f8a00cc0230032 0x11c43ad870d0372 0x133424840238006) (w 0xa60e08942804f 0x15ea018c3d118dd 0x24b2030c1e90a8a 0x1ba033c4230a16)))) (q (q (q (w 0xc5c140698006 0x22e0018a6280df 0x29ba053c0031541 0xc54240d78006) (w 0x39e0018a4681cb 0x2242078c003080d 0xc09a41238006 0x4d600183a2824b)) (q (w 0xe920acc0030815 0xc1cf41b58006 0x8be0018b0a8383 0x30fa123c00311e9) (w 0xc634424f8006 0xb4e0018bf88587 0xa12182c0030bd1 0xc08c42858006))) (q (q (w 0xd6e00189f48233 0x59a1b8c0031169 0xc6de41678006 0xe7e0018b6286ff) (w 0x3ca0a3c003028d 0xc18140f38006 0xe8e0018c4e8607 0x360a1d2c00308e5)) (q (w 0xc63343c38006 0xf4e001848a8797 0x5c20e5c0030395 0xc0d441718006) (w 0xace00182b28353 0x1ca10fc003043d 0xc25040738006 0x196001806487b7)))))) (q (q (q (q (q (w 0x20f20a1c0030285 0xc2f043fb8006 0x5060018140880f 0x14f2205c0030c09) (w 0xc27944298006 0x1464283892c8007 0x108c270892c8867 0x95c00d8136886f)) (q (w 0x28940064137800e 0x2374001895c887b 0x6a40cb822e8007 0xcc3334197880e) (w 0x19b437b878d0512 0x1b0c36383d1136e 0x30ec35c80e301be 0xec05a8bf714ae))) (q (q (w 0x11b610785510592 0xa2413e80750791 0xc2c5bd815f156a 0xf2610782c90076) (w 0x1dbc321864912f1 0x1d146b484750b7a 0x1b441e486b30d6a 0x2e6401d892b0f8a)) (q (w 0x154416482eb0ac6 0x174a237c0bb107e 0xf432186750e56 0x1b3c2dc84150d12) (w 0x11d44c1826100ea 0xa241e48d690ad6 0x19b44d286a1156a 0xec49587c508de)))) (q (q (q (w 0xb2417585631732 0x2ec41f820f0aa2 0x9f434980e8807b 0x2dec5348ab502be) (w 0x1d344d989b70d7a 0x114c2b580370e86 0xb2401d89a1075a 0x2a401e820f0aa2)) (q (w 0x158c5cc892b0f8a 0xf2201bc83f05d6 0x26cc33689a512e2 0x295c1ca86c30d8e) (w 0x2e6449587c5006e 0x20fc2a882eb0ac6 0xdc511846c806f 0x2e6441f892b0f8a))) (q (q (w 0x1a201bc2eb0ac6 0xe3414381690106 0x1d61af8c25007b 0x12e46a88a9b095d) (w 0x2ee4ea897a8153 0x228a074c035166d 0x1fcc071815f8176 0x18cc05484cf12a2)) (q (w 0x287c1bf40a981b2 0x36dc5724261870a 0x9f61e7862916ba 0xa1e5778d191779) (w 0xbf417a82db193d 0x336c2f2800e872b 0x157c0e181f5084e 0x19bc04f8c9f145a))))) (q (q (q (q (w 0x3e3a387650e96 0x25721e4c50f12c1 0xeb423c87191b3e 0x11640f38aff1226) (w 0x17520f3cad31296 0x120438c89a513b6 0x33942d2864b09ce 0x2d44ac83df075a)) (q (w 0x114e236859c882b 0xf6405a80111aad 0x24f43dd89271296 0xf244b187ed11ae) (w 0xf6446b446f92c2 0x2ff4229895887b3 0x11ce3dd892707be 0x11cc4898d4912b9))) (q (q (w 0x77452b86c70cda 0x244a0eec0b51072 0x10566918a19082a 0x28742d4859d19c9) (w 0xf6420a81dd10ba 0x235c49e87ed08de 0x7764b083c912c6 0x16a452185a51071)) (q (w 0xf6650e8959075a 0x79e42e8a7903cd 0x256420ac5a901f1 0x244c22c83d903ce) (w 0x18cc56984d71296 0x258446b896303ba 0xcf40eec3c9127a 0x217460c8dc683cf)))) (q (q (q (w 0xf6419f881487b3 0x7764b081dd03ce 0x79e1028b75060d 0xc8a0eec1dd12bd) (w 0xae40b343d980de 0x30941af8ab1071a 0x11be4f2878282cf 0xbd4239c2dd01a1)) (q (w 0x122e4c8878288eb 0x258224ec1e90c4d 0x289424544a18c96 0x357a245c1dd10fe) (w 0x11543c144af84be 0x54c4b044db90ba 0x34fc57141538942 0x80c299828a89e3))) (q (q (w 0x1e0a279c2f51362 0xbdc28cc2db05ba 0x14ae0ee887f0a3b 0x14ce31883ef01f1) (w 0x120438c89a51be1 0x25c2998959075a 0x139c17980d10122 0x205449e80af0942)) (q (w 0x21fc26c852b02a6 0x244c4af896103ba 0x14ac23a87ed0792 0x77443f83c902a6) (w 0x26944ed8ae485e7 0x18c44af44758e32 0x165c0bf84388a57 0x31b20bfc9b301c6))))))))) (q (q (q (q (q (q (q (q (w 0x5c0bf889d0526 0x217422a82510786 0x15444ae89711426 0x269429584950bde) (w 0x1c4c38e87190ce2 0x23cc493895916da 0x205449e80af09ce 0x2a3441c8d5b1296)) (q (w 0x54c3f683c905e6 0x77443f895f0942 0x18cc4af82f30afe 0x303c2c0415392be) (w 0x77443f81530916 0x77c5f1417f92be 0x1c644d284db05e7 0x24f41d6845908f2))) (q (q (w 0x1b8c4dd895d1226 0x20e44ac894b02fe 0x303c512848b15a6 0x21fc25084e702a6) (w 0xb20a9c95f03ba 0xd1c40a417f8462 0x31c1d241dd8532 0x240c1c84217842e)) (q (w 0x884003820b01f6 0xdac4f181c903e6 0x3ee16b8cad12c6 0x1b7c07d81dd11ad) (w 0x12e408181531072 0x3e46918633099a 0xbf40e988d081f7 0x7ce71f82f683bb)))) (q (q (q (w 0x77c2b683e10c05 0x128c10284270bca 0x30cc30d86190616 0x26cc38f87450eca) (w 0x23fc35986b50d6e 0x38c22a885d054e 0x157c0be889d1c1a 0x20e42e2803903e6)) (q (w 0x256408184b112ba 0x11c406d815301f6 0x12e426682451226 0x277409b40db8a32) (w 0x36c31840fb8abe 0x28dc23740db8c66 0x9240e18e3e83e7 0xb5c4f282f705ea))) (q (q (w 0x133425c81030dbe 0x20e206dc63301b6 0x120206dc0db03e6 0x2f5c40a84ff015e) (w 0xeb42ea874b0cde 0x16cc4ae89130b8a 0x36c49e81530c62 0x25620f9c5631072)) (q (w 0x169441c81f31a46 0x35f42b641f39072 0x1c644d2833b0496 0x125448983ad0902) (w 0x2bc0a984ff0c62 0x1472105c0db127a 0x1c041f383cd001e 0xeb401c8ae30e96))))) (q (q (q (q (w 0x7cc31884951226 0x1714105839503a6 0x36c49e815312ba 0x7141318aac801f) (w 0xd942cc838b0ca6 0x886125820b9556 0x173c6d543918c7e 0x356c48983ad15ca)) (q (w 0x252c4ce87451956 0x2ae422c845d0d9e 0x227471482d11bce 0x5c32a835306d6) (w 0x1eec47989270416 0x258c1c881f3001e 0x36c49e800111ae 0xcec5be400f82a6))) (q (q (w 0x26444b1820b002e 0x24f400088d702a6 0x3e007895901b6 0x115440a834f10b9) (w 0x54c28c87831ae2 0x3e00787ed144a 0x257a06dc20507e9 0x22c0a741f3801e)) (q (w 0xcd443f40438086 0x53e09885c28117 0x1a21cac3650715 0x22a15ac2bd056a) (w 0xe2a045c15303e6 0x64c182822f06c2 0x98c09141f3880e 0x48e091827084c7)))) (q (q (q (w 0x22c45d8a2f12c5 0x257c00789fc8117 0x3e0a9808b11ae 0x22e21d84f90a81) (w 0x16120a9ccb11285 0x24da15ec42d0862 0x186415e4361864e 0x1be438f89b7093e)) (q (w 0x10b4215803907d2 0xeb463142bd885e 0x10c4216842b0aa2 0xf262e2892a8787) (w 0xf862e285510ead 0x10ac2d8892b1252 0x361a1f3c431085a 0x249400784f508b2))) (q (q (w 0xf0e1e189288873 0x10ac26384d50871 0x169221cc42f085a 0x11645a3443b86c2) (w 0x2b4c490892508df 0x151448689291376 0x10ac01d8631092a 0x122e1b0842f085a)) (q (w 0xa9c44a83fb10a9 0x35ac5f980e3101a 0x1c7c33886bd094a 0x2ef446786f90e06) (w 0x280c00789250aea 0x243451189211a6a 0x10b401d84951256 0x78c24587e7085e)))))) (q (q (q (q (q (w 0x20c41b080f91252 0x134400743618876 0xd861b0863087f7 0x10ee00580090869) (w 0x3a245c4c9001d 0x132c00741a7834e 0x128625f800e893f 0x3a25fc4d5001d)) (q (w 0x69400744c98a2e 0x6860d0800e834b 0x3a265c511001d 0x144c007444d889a) (w 0x135628a800e89a3 0x3a26dc50d001d 0x113c007445188a2 0x134e269800e889f))) (q (q (w 0x3a260c4c1001d 0x6b400744b5896a 0x14362a1800e835b 0x3a280c501001d) (w 0x141400745038a06 0x66e0cd800e8a0b 0x3a0cac195001d 0x153400741af835e)) (q (w 0x144e2a3800e8a23 0x1492007c549001d 0x14d426c45158a6a 0x145e29a852089b3) (w 0x149a28cc5350a45 0x14d40d8451d8a6a 0x148631485ec8363 0x6aa1f3c3e70961)))) (q (q (q (w 0x5dc09541ab8b8a 0x5de31583e28257 0x192c26885030875 0x16f4649892a87c7) (w 0x14ec39d86ff0c92 0x192c217842b09ce 0x125431843e387c6 0x10b4215846e8877)) (q (w 0x12fc319446f885e 0x148e25086328963 0x12da292c2971c1d 0x10ac1f044b787ae) (w 0xf8c4998431085a 0x7fc06680808a4f 0x164c1d283f907e6 0x20624582170782))) (q (q (w 0x20210bc49f0c65 0x279421a4081891a 0xf0659c892e874b 0x18a41f9ca031ca1) (w 0xffc02e805b00ae 0xfe649784030802 0x18b444a817d0749 0xd8443b89bb092e)) (q (w 0x15c1fc83f3125e 0x10041ff805d00b6 0x24ba1d2c92f0806 0x26ec49743f39406) (w 0x24a43b2868487f3 0xfa42a286fd1256 0xf9c4188039057a 0x24cc218842d0856))))) (q (q (q (q (w 0x24941d2892f07c6 0x1f9c1e0890d07e6 0xe96497863107f2 0xaf43f384390c65) (w 0xe9449083e31266 0x169469183c2857b 0x368a1e0c3a51242 0x11bc1d6860d0792)) (q (w 0xe94490842d0856 0x149a1e1c3e31266 0x125449589290c52 0x356c49286310b5e) (w 0x18ac63688948793 0x1efc58f8545013e 0x27a439b83ad133a 0x10bc21584f51932))) (q (q (w 0xffc02e805b00ae 0xe9449084030802 0xd8443b83e31266 0x183c31883c9121a) (w 0xf9e07c87be86c3 0x128449286290786 0x16c02b83610c66 0x100c20083ff00ba)) (q (w 0x39421b0c3c9121a 0x16c02b83c30a46 0x100c20083ff00ba 0x39421e1c3c9121a) (w 0x15c31982bd0942 0x10041ff805d00b6 0xd841e4890d0806 0x16c02b83c307ce)))) (q (q (q (w 0x100c20083ff00ba 0x24341b083c11062 0xe43f340578792 0x1bf46ba83e915a6) (w 0x326439a87390e3e 0xf04418805709ea 0xf8c499842d0856 0xf2448683a51242)) (q (w 0x181a02bc92f06c2 0x213202dc5eb053a 0x192a02ec7d90002 0xa763fb818f831e) (w 0x1f7a15ec25300d1 0x1dec00d8361865e 0xa7406480010186 0x17406180010ef6))) (q (q (w 0x63c3ba429d8192 0x28dc3ba43a58186 0xaf21e0c29d0186 0x54415ecc450106) (w 0x4e400589c11602 0x6c0fa8ac5188a 0xe8c46f43c38aba 0x107400543a3878a)) (q (w 0x171446c8c8b0786 0x7d446e83a511c2 0xf0e2de80c30eea 0x52c26f8e4f04ed) (w 0x11c41d18c8a8793 0x193c47043a38eea 0xf241d188d911d6 0x7d42de83c30812))))))) (q (q (q (q (q (q (w 0xf0e061877505b6 0x52413c82bd04ed 0xaf6271862684ef 0x1b3c0ae899d163d) (w 0xb4422c83531622 0x15921f1c8ab111e 0xf8c0b980690446 0x9dc15e8151009e)) (q (w 0x17740bb83c90abe 0x223c07e82d101c6 0x1f8409d809f182a 0x20ac16d81f50192) (w 0x18fc22c84970812 0x22ac46c83a511c2 0x3f606187750036 0x69403482530589))) (q (q (w 0xc2a0b9c149032a 0x347416880e302ba 0x7441028c15111e 0x5cc15e815104d6) (w 0x238431f84170a0a 0x3f42ae8a1b0746 0x4ec04f849708b2 0xb6c0fa80c90fc2)) (q (w 0x30c3ba801b1156 0x3f620483c31056 0x30c3ba82db1921 0x17740a2415d91aa) (w 0x15742af86e509ca 0x30c3ba81f502ba 0x235428284690812 0x15ea0a2c5050c96)))) (q (q (q (w 0x2364466855d0b5e 0x19f432e830d075e 0x1d1c6428ac317ea 0xe9c3c286cf0d2e) (w 0x117466286451162 0x237444784170c1e 0x18fc27a88df182a 0x27c0a2818f11c2)) (q (w 0x232406487e10f4a 0x6c45581f50376 0xf0c41580c30eea 0x2e3207ec05701fa) (w 0x94c13880e7014e 0x7d40ca81a500d2 0x5160a480c30eea 0x1e2446a84c309d9))) (q (q (w 0x191422b8459119a 0x13d420b800511be 0x11dc47088d90c7e 0x27c46e8277191a) (w 0x5140ba801b1156 0x1dd40fa80c90fc2 0x51607e83c30186 0x5420a4c4d50f69)) (q (w 0x3a09ccc450272 0x4e20a8c00b0836 0x6c0058ac500a2 0x51407e814902a2) (w 0x197209cc0c30eea 0x1d1c33e88d9061a 0x32145618bf50502 0x1b3c34b83a70f0a))))) (q (q (q (q (w 0x3314322860f08ba 0x4e427a84171162 0x18fc46e8c15111e 0xf0c07e818f11c2) (w 0x3243f087a5013e 0x22ac0fa81bb1192 0x20ac06187750036 0x17414e83c100ae)) (q (w 0x13c03740fd8192 0x1ae03589028273 0x8aa0a2c6b517e5 0x15c58c41498386) (w 0x57602b8a7c82a3 0x198a0b9c0570ebd 0x15c383418f80ae 0x69602b8bb6832b))) (q (q (w 0x19f2111c057180d 0x15c333425380ae 0x9de02b840484d7 0x27da140c0570e09) (w 0x15c1dc42bd80ae 0xc2e02b86a8858b 0x10fa186c05706b1 0x15c681435980ae)) (q (w 0xe9602b86da8747 0xe6a1dcc0571975 0x15c00f439b80ae 0xf0602b8d0c803f) (w 0x4fa1cec0570739 0x15c23f413f80ae 0xf2602b844a8787 0xd9a1f1c0571331)))) (q (q (q (w 0x15c008436780ae 0xf9e02b846c8023 0x192a02bc05708a5 0x63a023c805008e) (w 0xbc230852d0cc2 0x1c9c6c484a3094a 0xfce1e784410e02 0x652133c26711a5)) (q (w 0xede1db81958dde 0x2ef21fcc2d70c4d 0x10065f983ff97d2 0x29b2021c1330085) (w 0xcfc24c407580ea 0x251a07ac8d301ea 0xa3c03444038c92 0xc6e18d890e851f))) (q (q (w 0x8ae18c82e10455 0xb2401d8a070511 0xfec250831a85c3 0x101619788b68637) (w 0x106e4a38d371011 0x10760cd81af00d1 0x4c408f8c6b16ed 0xd1c3b688110dd2)) (q (w 0x250c15680290c02 0x192c13481248053 0xa44a3841b0806 0x179410081f50ee2) (w 0x195407283530ca2 0x82c46986a3106a 0x192a014c2d905ea 0xa44a4411f8a06)))))) (q (q (q (q (q (w 0x49620485dc8053 0x8ba134c0290809 0x234c169837f0326 0x2042134c94904d2) (w 0x22dc13484038676 0xdec70742698052 0x74c60a437b8ca2 0x10263188944880b)) (q (w 0xb4c1b680e71759 0x189c12e83be8837 0xb7417a89490ca2 0x137c2eb84550ee2) (w 0x10242ed88090c96 0xa3a134c269128e 0x9e4139807902d6 0x19241978946851f))) (q (q (w 0x102601488b704d2 0xe2a08cccb30231 0xdf61b5837d045e 0xade15b83050805) (w 0xb4c15b837f0805 0x19244a3840911a6 0x25241348029116e 0xa3e14783928053)) (q (w 0x6bc11780d70715 0x26fc2be42b78336 0x1682201c1e90b42 0x357c4a344098402) (w 0x10ae01488590672 0x357a041c0830361 0x10a2216c9470052 0xe7a217cb9d035e)))) (q (q (q (w 0xb641c5838d00da 0x251c398864a80db 0x21640d98811068a 0x22da0d9c2d90052) (w 0x21620d9c1b30856 0x22da215c0290672 0x6cc469842b0416 0xfec31b41b39292)) (q (w 0x6cc216442b8b66 0x45c1bd89e28367 0x3b43b881f919a6 0x18c42a286331a46) (w 0x604474442d8366 0x2f543f48811062e 0x8fc3b886bb0d3a 0xe460a81d303f2))) (q (q (w 0x15144a4842d0fd2 0x250c6918835054e 0x16bc487802910b2 0x6064a281b30c62) (w 0x8fe636899118d5 0x15c4149846b01a1 0xc5e2a28c6d1322 0x34214ac36b0529)) (q (w 0xa540a48cd3090a 0x15144a4836b0392 0x6cc11f86311a46 0x334c08b85c68293) (w 0x3b43b881f91292 0x15140c088d30292 0xb5c69186310c66 0x6ca076c9450366))))) (q (q (q (q (w 0x348c0d941179322 0x15fc0d94149928a 0x310c1834181928a 0x243c70386b31366) (w 0xa9c2da82d10302 0x3e4107802910b2 0x20d44a181b3128a 0x52607688990292)) (q (w 0x1dc404986d91291 0x52445b82d905ee 0x2e7c3f44093822e 0xc92049c1170126) (w 0x1fa418d8e070d6e 0x16bc4878991173e 0x3e43198631041e 0x252401481531286))) (q (q (w 0x6cc4a28d23106a 0xa604980ed1132 0xf22049c0bf0ea5 0x2602076c1610506) (w 0x120427384ff0c96 0x45e6ee8821015e 0x52662087f9133a 0x1fe20a9ca790901)) (q (w 0x255a08bcc41022e 0x148c2d2891f1b52 0x1fe4454897f0856 0x5260a487211882) (w 0x18c44bd80050e21 0x5260a4897f0462 0x18c42d28ae50e21 0x58632485bd12fe)))) (q (q (q (w 0x45c38c89a50462 0x18c208bc1491302 0xeb44bf81498e22 0x25fa08bc231022e) (w 0x45e08b896d1a46 0x25240c0c9e51bb5 0x189a08bc1170367 0x25c048865904ba)) (q (w 0x19dc60a828b18da 0x45c16b8c410302 0x45e08b88e306b6 0x1fe408b80010365) (w 0xcc23e41179882 0x6064f287528067 0x6ce2a281e907ed 0x289411fc4550ea5))) (q (q (w 0xa2e0f28bf084bb 0x22a429c805712ad 0x1fe419988c71562 0x2e4591891f15fe) (w 0x28744b687d103c6 0x138428184e70b7a 0x2af44108d370bfa 0x15e4c0864b0c92)) (q (w 0xb5c3388d291151 0x9445b686270e3a 0x11546ad849512ae 0x139c02b888b0c62) (w 0x34dc2fe84df0a06 0x2af441080af143a 0x29244a489810c96 0x15e4c083df0292)))))))) (q (q (q (q (q (q (w 0x222c6368ab51151 0x19bc5b68cbd013e 0xa9c3a6874b0d7a 0x25ec22c81df1b02) (w 0x16bc24a895712da 0x2ce44a486311ab6 0x16f4273805710d2 0xf7c0a486490c96)) (q (w 0x17c421240579302 0x2d40f185c50356 0x272c58d414989ea 0x13d405a84250c2e) (w 0x14c42f58358852b 0x22cc06a895702a2 0x1f44454830b0022 0x8c405a803b1212))) (q (q (w 0x460f081d507be 0x2ac45368bfd02d9 0x40c3098b1b0022 0x4600088e3016a) (w 0x5ec16283d10419 0x13b438b80610dee 0x1e241d386650986 0x115c22e89570f0a)) (q (w 0x105c66f8645198a 0x7540f082ed0022 0x1a5c5fa829503a6 0x1f4445886cf0ea2) (w 0x13d405a803b1212 0x231c1a688210036 0x25b41a58869066a 0x461ef888b0292)))) (q (q (q (w 0xe3a06ac01b1bd9 0x25b20a1c2630286 0x169c48f8ad5093a 0x139c25684b30986) (w 0x26cc3378e1b12ae 0x1fe452b86c30d92 0x1d4c05f80970122 0xc7c04f81911116)) (q (w 0x13c4548275029a 0xd4c037835f12fe 0x6c0e982630286 0x3541598b311292) (w 0x50e3b18528812f 0x25c660806f1ca9 0x6940b98e06812f 0x22cc185891f01be))) (q (q (w 0x24243e8801103c2 0xa5445482c90076 0x79c6c640119116 0x48c1328011108a) (w 0x1ad439b81d3199a 0x22c414a86cf0d2e 0xb244bf812512f6 0x24c44587f90076)) (q (w 0xc7404f81910296 0x2af44c084e70036 0x3541598b311292 0x23c445485050b7a) (w 0x4604b84230bfa 0x4418181390299 0x25c21185fd09be 0xaca008c0d50566))))) (q (q (q (q (w 0x4400d8db91bda 0x6c028870e8127 0x13c12383d880a3 0x1442fe813307b6) (w 0x4600880930282 0xc7c1ee83bd0c4d 0x9c4121824d155e 0x2d14037807900fa)) (q (w 0x14620382bb02ce 0xb9c55880990629 0xecc1f1407d86be 0x1914309856712e2) (w 0x2f2049c35718f6 0x23407586910d1e 0x26445ea8752811b 0x54437a8030812f))) (q (q (w 0xc607180df031e 0x2660f080b114ad 0x2082058c2dd0efd 0xd3463b88c70022) (w 0xd72008c641066a 0x2f60ef890b15ce 0xc0409e849b0119 0x32245de853f036e)) (q (w 0x1cf451e8bbf0222 0x1ba433886bd0dfa 0x11043b687650ed6 0x2b82046c039055a) (w 0x13a206ac459079e 0x37e12f82d30236 0xd9415f8d2b0495 0x3ae1c9838d01ae)))) (q (q (q (w 0x2002091c5ab01e5 0x27943ad4133911a 0x66c1cf838a8273 0x4e209ec429085e) (w 0x7a42bc413988aa 0x25604a83728283 0x20d20a5c2b901e5 0x54641487fb088a)) (q (w 0x19e209ac4670269 0x3941bb8379033a 0x195205fc0bf13b2 0xb8c31340e58a4a) (w 0x142428d892c82cf 0x366c4b3416d9036 0x246a0b9c9191286 0x30320dbca0f0e36))) (q (q (w 0x13d41c441d58aa2 0x79e16b865883c3 0x83610a86b104ed 0x109a10ac25d10d1) (w 0xcc41254243848a 0x9361fd8672848f 0x219212ec17f10d1 0x28ac6d142638b4a)) (q (w 0x11044338ae104cb 0x12fc00283cf08b2 0x2b4c319886310b6 0x15444dd885912de) (w 0x348c42f8a2710a6 0x2192138c8650b4a 0x219213ac7d91376 0x214c26b82778c66)))))) (q (q (q (q (w 0x219c13a8859000a 0xa5643287d910c6 0x21a2159c63110c9 0x217c1598545064e) (w 0x219214ac865052a 0x1f6414a82b98962 0xaee264864a852b 0x34e215cc2b90fb1)) (q (w 0x10546af42c593b6 0xb8e432829510d2 0x19242de8d1b1c05 0x218c63f864b1a6e) (w 0x208c31984d710a6 0xae443287d904e2 0x213414a827510b2 0x85c42c427185c6))) (q (q (w 0x2194138810300ba 0x163c24f85f284eb 0x8c424b83df1bc2 0xe4c14d81dc852b) (w 0x27c05787fd034e 0x211c22c80e319ce 0xb8e66b88468573 0x1c644d2840515c5)) (q (w 0x35840be82e31762 0x211c15c88490c62 0x40c11880391446 0x128442d827504e2) (w 0x214c24f885912de 0x217c2e2886507f6 0x31b442342ed90c6 0x17dc181c94f013e)))) (q (q (q (w 0xfec42982710b4a 0x216c24f885908b2 0x1692183c8650942 0xc1c42480e304fa) (w 0x217c2e282ed1046 0xfec429886304e2 0x128442d849f10b2 0x219469182ed90ca)) (q (w 0x37845d18848860f 0x3e418388230617 0xfec42d885305da 0x219413a82710942) (w 0x374a176c8650c66 0x47c710407580ea 0x38c13e885f023f 0x216c176886704e2))) (q (q (w 0x21641fd88530942 0x16f44328277093e 0xbb408f886684fb 0x15441818b28823f) (w 0x9f4424811f10be 0x11641fd885304e2 0x128442d849f10b2 0x19242de886504ee)) (w 0x8fc2ed10ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,6420246147255394631744),(2,4612194980717128228937),(4,14631403667),(5,14631403683),(6,10872832112),(7,120960239009888),(8,139650929762357),(11,16711630906),(12,89070240276505),(13,102815948365981),(14,1540295950055694343),(15,163424709428498568361369796612),(17,7859042642662341443612),(18,1139532216054325307),(19,9187437930890198024340),(20,14228562004),(21,138555108630573),(22,140192094945305),(24,32702415019453965663736731078552021874792435073028),(25,10920981420936486133777),(27,50779016958413228938289205),(29,974901),(30,869299193566781591),(31,1134999469436543016),(32,1148556447806980121),(33,8117553783566880710804),(34,9187383881097264046233),(35,139101106339868),(36,8560190063046580011160),(37,109962438246537),(38,109962438312073),(40,9334921798841064038564),(42,119860458881048),(43,9372067496265539092505),(44,139102516477992),(45,13577312601638340780077),(46,864785696656367660),(47,623988277804180849720545509429),(48,1121522214451314790),(49,7379557909382296707220),(50,8449568168489692463253),(51,1139541012684972144),(52,11678236816),(53,97318323159199),(54,869299194237984937),(55,106115691405456),(57,8117409654083744333971),(58,12953542839),(59,16913465409),(61,139102516346904),(62,106115422937235),(64,8449568162992670687328),(65,6530872568505076744289),(66,9298280477632254681113),(68,1121495270107447348),(69,12987070831176427577376),(70,502275550969509189735221492740559246458905),(71,130869245464505973024653331),(73,4237626170582691997731959762066670667411111942),(74,104466155217043),(75,139653346140317),(76,11363442076524398977029),(77,117661972979867),(78,15385147566807594008612),(83,131403519107230),(84,9187437921542201016343),(85,35666890738840109945397256),(88,124259243827347),(91,12544222867120810532893),(93,12953510000),(94,309516143387771241327747211289),(95,9408681745840482754707),(105,76171514163677233965932569),(106,31133566511758590756913225),(107,140200686117008),(109,1044959371652284455),(111,77077027756654845328826480),(114,17114718311),(115,12819243169),(116,12101501001654193037329),(117,1148524019932463229),(118,18611443526168030075794052166996590598),(119,3813588059175486948344135645567639285800157188),(120,13758644370),(121,106114550341785),(122,116561118134325),(124,16711983206),(125,7859155246398733312102),(126,7084364962158684577836),(127,963870386419859607),(128,963870386419851410),(138,100066363891861),(139,17047134377),(140,9408960980014106779817),(143,94564912988204),(145,1148524018657337446),(146,138554371768539),(148,591769494917767521491613196324),(149,2393564519895237873843224539537430),(153,869294795787780124),(154,14295916706),(155,981887535050760355),(156,959366238043340828),(158,106115154387040),(159,30529029805961730265759748),(160,1062977070777532518),(161,15348200035464377868336),(162,15348019858490175815705),(163,959366238378934421),(164,309519165702428380784952156185),(165,869292046204280985),(167,7859155236502054797459),(168,6678478005603636936732),(169,1531362967231692820),(172,14698168466),(174,31133492715769044853112836),(175,12952928310),(176,107603770031195062237044776),(178,10330613570575056158737),(179,124258908299411),(182,121510329974812),(184,71333486338787744800817309),(185,564564738361775069973033828372),(187,302088503152099492075334344726),(188,136903627808937),(190,963870936511217766),(191,140199074471961),(192,139652272398498),(195,30528070485173716035747845),(198,13577952118284126593072),(199,1783450743219552262),(200,1144013822027341973),(202,1463728159052103746),(203,106115422855321),(204,1116992224464355368),(205,106113677910112),(208,88521223381088),(210,163424709428498565612926271492),(211,106113677893728),(212,106115422879897),(213,15790975939177983213604),(214,106113677860960),(215,106113677795424),(216,5940563246247708852321),(217,1121527164468248678),(218,15235039378),(219,119307279974472),(220,729669461565677652),(224,13221773458),(228,104465887043750),(229,1031441425207042221),(230,70126147164367078200500387),(231,139102516576308),(234,13134545706773861965860),(235,12483272827),(236,13423403111),(237,11437409201753074081823),(238,262728064048433174432869436918217962627080),(240,309519165776233378077517053972),(243,824258248953741414),(244,15369789542),(245,11363649242107861999621),(246,16980574236),(247,2028404384168011847711556643110916),(248,279804977834492407918379769892),(249,106115422855325),(251,105565666148406),(261,140200686084277),(262,2150158270166174219503245789028386),(266,139650124685356),(267,16711852128),(268,138551351525548),(269,92919941062758),(270,138551351525429),(271,1031440325292630162),(272,140200686035002),(273,6267479993880358082788650075193350),(274,1116992225336901785),(275,100617059360870),(276,819750800968704162),(277,57430728746265865580888167),(278,99516809453721),(279,106114751766686),(281,13134644792563807830084),(283,11953940565911115702281),(284,10920981453922304860198),(287,139650124849298),(288,8412580083309285474341),(289,8781668110262699606118),(290,14362935495),(291,12482682925),(292,7896030720147173081234),(293,1523770),(294,136902687375456),(295,106115154419872),(296,125359560605799),(297,1765436344710070278),(300,130307430506668),(302,774712049002709017),(304,9408708765239223386156),(305,94569342222380),(306,626428188871328405683400392772),(307,139101106503744),(308,1067469672067473492),(309,1841997538375368710),(312,11543085080),(314,105564659777580),(315,14496923692),(320,1769972933713297474),(322,140200686002345),(323,279803768724151307705702940697),(324,10920927384338228887560),(325,10920927377740957687813),(326,100067035119783),(327,8707732502534163898532),(328,16040419431),(329,529893651848868175432467521639),(330,5050887022856925598909852499124249),(332,117110270763165),(334,58035117770003944061804588),(335,139652205051969),(337,84628386433234242399084569),(340,1121501872479477824),(341,17114800357),(344,9187541524126652276905),(345,15570665516),(346,97318390276254),(347,1148524019462709344),(348,144435458141469540720976448348680529973918930850488328),(349,16979828832),(350,262470491963644309505084358662),(353,11946705042),(354,76468358574798281959145513),(359,11363649242107258019859),(361,140200685969568),(362,13577952195251014336560),(368,30527406325830817501331464),(369,774708199839596572),(372,138550948823105),(374,94566389383212),(375,15385039471619370197028),(377,107598567364772951415431209),(384,1072075116632156291904443719688),(386,106114550341789),(389,477896842774821347652450721817),(390,14610105065593773359110),(392,125358956970084),(393,13208400243661657137222),(395,5050896940586398339453990550601880),(402,15496413501949919961136),(403,2089063),(424,93701159931524692765384726),(427,1711436585059000412),(432,837753101963763736),(433,1031427131153162388),(435,2292174755704602402217194485432326),(440,17114341520),(445,140200551833703),(446,140200686051501),(447,140200685994141),(448,37782510923167361879220249),(449,1144019321196298385),(456,1148524019999285371),(458,140200686084272),(460,179227241136199),(461,767547911855336759653988171780),(462,51509349569727833335590680667038547972),(463,106114751733918),(464,13355991186),(465,215421515808933400127878594564),(466,19345137664821423367127046),(475,262470492258837264976979705860),(476,32039744327097051387052036),(477,11953940565911115702276),(479,131407277744230),(480,262473817026188621641226010630),(481,3791270979592536053018000194117692018309406726),(482,116561924391109),(483,125358017413317),(485,8117540287063797440674),(489,75264081839163763192045730),(490,1071984269831225446),(491,118210990497894),(496,309520677302483313534431789126),(497,262470491963644302907209203716),(499,17115859179572330054997606062190960646),(503,1049456924771401831),(504,125357748953229),(505,321026691471165795757430551742639771259846994690179078),(506,1044959371652808806),(508,124258908299445),(509,136903761928288),(510,3579060210200169652249),(511,89766911507436175307907097),(512,279803768023161510011229995033),(513,8707894643664815759462),(515,106115422855328),(516,8707894637618642919526),(517,869297543762411673),(518,12544200348022356516869),(521,136903493492838),(522,140204444524737),(524,1071984267951915110),(525,631407757753834346862735540364),(526,106114550341728),(528,959366238043398301),(531,1071980969417031782),(533,136902687924320),(537,139103053717616),(539,130306960220272),(541,16711753830),(542,99516675203184),(545,3578997151557035933713),(546,117110539198621),(547,136342931832856),(548,626464460889091373759391301778),(550,114912724066400),(551,114912723607648),(552,114912455172192),(554,12148121763),(569,7822234737202164859029),(570,12581818925607266459721),(577,139102449279060),(581,119311307448416),(582,128108474212454),(586,136904835670118),(591,136903762026592),(592,136903762042976),(597,138550546104385),(599,16980410413),(600,16711360608),(602,119311441764448),(603,968391031967522918),(605,963870386017198229),(606,136899466231892),(607,136903761535072),(608,119311441272928),(610,69218087537911223741988928),(612,139103053258848),(613,121510330343520),(616,139103053652064),(617,119310501748832),(618,121509793472608),(620,8006850814871858249825),(621,121510330736736),(622,871615572245220233130392420382),(629,1711436585126076507),(631,1531292598890307652),(632,267425576998862690459324809241),(633,5050884547282214839427490118860952),(640,121510733455456),(641,139103053766752),(642,121510732996704),(646,121510598811744),(647,16980287584),(648,990910679237263456),(649,120960775880800),(650,1135028616360591457),(651,9298154428528259072097),(652,8154442781860312612961),(654,9298154428527721807969),(655,128108473950310),(656,12618036868861838114889),(657,16711868512),(658,16040583271),(660,13577312604388260913200),(663,76171514105143635567362132),(674,136904835899494),(677,12986944723789992402969),(682,75264081780615867719270552),(683,15385120547958608470057),(685,131407277514854),(687,15235047526),(688,140203772993638),(704,1121521662816362599),(710,131407277252710),(711,136904567357542),(712,1031442525658071142),(713,1031441426146426982),(714,267425577441638605167442239513),(717,115460667629670),(718,136903627710566),(719,59156649995001017620999704524785786916),(721,70126036357782601903390822),(722,16711491686),(723,136903761911911),(724,17114341479),(725,140200685985894),(726,968389382095683686),(733,9298154421375527026716),(739,1148524020133937302),(751,963875881360351296),(762,99136086636484344456749124),(765,111230583752983565050585129),(794,70126036357782601903415398),(796,136903493492905),(811,12953452577),(815,13134568224770857803817),(816,14647012050793696116740),(818,15089733908562725355524),(821,12654975394655268053024),(822,3481897),(823,3514709),(824,3547417),(825,136903694819430),(829,136354810798145),(832,14631403698),(833,7379400247656378327068),(837,15532708014095745040434),(838,3481929),(844,10367579129515149434912),(846,3514649),(847,3449113),(849,102816485318825),(850,12147916858),(853,139103053717532),(862,3547433),(863,529893348694783285178199670809),(864,139654956744769),(866,250080512621206049824081870856),(869,3547445),(875,103367511400512091415044121),(878,109962035609672),(881,136902687793254),(882,125359560679527),(884,3547457),(886,207996898847158477818741964804),(890,3252551),(894,3449161),(895,3481969),(896,3514697),(900,215420307215227240267938709512),(901,1117009817724272789),(902,121510330073116),(907,3449173),(911,3383639),(913,12138489076939800231958),(915,3514711),(926,3514721),(927,92369849565224),(930,3416421),(931,3449189),(935,1616854396015837232),(937,17046978706),(939,292188005484523999757662289990),(940,125355198398564),(941,89070912028700),(948,117658617004118),(952,116559105376340),(953,98966919331892),(954,105563989098560),(955,100066430959670),(956,16644325522),(957,89070643593240),(958,138549337931900),(960,3416445),(966,13208400238163494576175),(986,119860459208768),(1031,119860458913820),(1046,1396149973036736534),(1049,119860459012136),(1064,8412471988114417819676),(1067,119860459044908),(1081,990909029164671124),(1084,119860459110452),(1101,1117023015085490220),(1104,1139532216055365696),(1110,124258908332215),(1112,15385147566806989971476),(1128,32069816148638473915791608779144110088),(1133,7084364968756828586048),(1142,138551350435869),(1143,9335119974268909715500),(1149,108203214751035348977229859),(1157,13134644787066249257001),(1163,842272647731814548),(1169,138553096503420),(1176,16644784332),(1184,139104865722396),(1207,8412616112100734443564),(1217,13208364209366676987945),(1219,13208377720165357772847),(1222,12617964804669589348377),(1224,15369412771),(1226,3416373),(1230,3416405),(1231,16980574304),(1233,120410953269398),(1234,3481957),(1236,16980574421),(1237,2150175607069896720337866078683142),(1240,1026915284316102803),(1241,3383607),(1243,3383655),(1245,16711852185),(1251,76473302829213116002795564),(1258,17114341559),(1261,2072685),(1264,124259109585043),(1266,14295670931),(1267,1661896990164615260),(1271,2089023),(1272,16980287645),(1279,14094344355),(1281,16711868629),(1284,12483272757),(1294,16980418733),(1295,797230050293841964),(1297,3726625148993387438105),(1298,12147957907),(1299,136902687924377),(1303,17114341563),(1304,12148048035),(1305,138550947717149),(1307,12148088995),(1308,3023205),(1309,34155881083305464107999273),(1310,11806353092076257017881),(1311,139103859155109),(1313,76468284715779237496660009),(1314,102770058275970783453151252),(1316,17047724245),(1319,125908712857797),(1320,3763523139640452431888),(1321,140203706032311),(1323,1387138925356941332),(1324,1661854653530554376),(1328,99517413482644),(1330,125906632220845),(1339,119861130395734),(1340,2072669),(1341,16980336797),(1343,106115624198313),(1344,1117018613817319570),(1347,1135033010379825176),(1349,138550947881005),(1350,16711753897),(1355,104466155413667),(1358,1477220814650114065),(1359,1603340847884836900),(1362,124259244089522),(1364,1139547061073256666),(1365,12550840484),(1368,106115422937242),(1371,1144031956787470359),(1375,12101573072442572193800),(1377,11437512782895236112425),(1379,1031441426414936227),(1380,12482682909),(1383,10330505466592283009044),(1385,16711868569),(1386,12544240884268099248148),(1387,12544240881519320178708),(1389,13134590743870720876589),(1391,102762421346442267177951261),(1393,13134568224771998818340),(1394,13134568225872584286281),(1399,12987016787981905764384),(1402,84628386424220445135052825),(1404,1031423832416952468),(1407,16711753881),(1410,117110136520861),(1411,117110136520857),(1412,12986944727638283100185),(1414,13208332683068834390054),(1415,9187509997279993208996),(1416,11437373172956055093273),(1419,11363649243207575085076),(1425,32644723786275776908001300),(1427,111225344864155832655814697),(1428,32644723813298474989461524),(1429,279803768724151291762180300820),(1430,139652272201852),(1431,139654889734197),(1436,16711852233),(1437,121510330343571),(1439,32644797613767974040444964),(1440,10920927384338698674184),(1442,106115624181929),(1445,10330424393002091962376),(1447,12618104424505784590406),(1450,138551351279669),(1451,17114292407),(1453,125352715067437),(1458,1026915284315185189),(1459,93701159931524692765458473),(1461,106113610735753),(1462,1531274456680013844),(1465,1148524020402356384),(1474,102265051390005),(1481,136351589933209),(1482,12953542768),(1483,140203706032315),(1488,12751929368),(1491,17114194087),(1492,71636418769958504596865160),(1496,12544348967910376710169),(1500,1139541005369638956),(1502,99136086609449551411879961),(1504,13577312605488040771629),(1506,7084373982552615551020),(1507,1135009371148746817),(1508,34155733455309677091069977),(1509,139102516592694),(1514,12147990675),(1516,99515735449665),(1522,9298118379387388854337),(1523,1116992224263053340),(1525,9297974255401676275756),(1526,1531274456545304595),(1529,10920801280799883427865),(1530,10330613552982870097937),(1534,136904567349449),(1535,864790646271262784),(1538,13134644792563942072356),(1546,12282405028),(1547,532377692804023234221657227410),(1548,139101979648157),(1549,12544222866021097381913),(1550,105565600014461),(1551,3023201),(1553,292180146544188121310654791688),(1559,7896030720147173081237),(1560,127246194837948621918511112),(1561,13134568224772871004201),(1563,30528955996465789566951449),(1564,1144013822027309205),(1565,31133566412661804620914708),(1566,9187527992980495990848),(1572,1531277205727518740),(1573,1603343596932341796),(1574,959366236700909633),(1576,12483272769),(1577,15384998935372285378580),(1578,9297974253752610160668),(1579,837768495126552628),(1581,102266662002753),(1582,1139532212296941592),(1583,881516070392483148201413910548),(1590,12282405012),(1594,1139541012483276844),(1596,1589788262325731336),(1597,1603340847750127651),(1599,864785694038827049),(1601,732920956631763835270667206681),(1606,9335119974268373672000),(1611,12148170806),(1613,14020088513050473889869),(1614,14020088513050473832525),(1616,10330613560679854186504),(1618,11437445230550361497641),(1619,105565196886075),(1620,815244451488366616),(1621,15385039467768126316549),(1622,125906229543085),(1623,12148170810),(1626,17047724189),(1627,34156139337704900969807889),(1631,8412530538214551486492),(1634,37783433354953238614933524),(1635,124259512262803),(1638,106390084321065884673318929),(1639,16644481203),(1640,27808430166968156451012616),(1641,100617461989524),(1643,815246101426044956),(1644,104466155479210),(1646,125906229297196),(1649,9335047908976948912180),(1651,25692699239097478362071048),(1653,99517144924204),(1655,13134644785966536302633),(1656,15238159087667168165958),(1657,12147916947),(1660,2892057),(1661,13577312605487772540976),(1662,99516809191489),(1664,4169428086949006385193),(1666,15237506057473788264470),(1668,815240603533222000),(1675,66498963701488990584733843),(1677,279807093454676733519435530269),(1678,963875885588340800),(1679,250089580634908431006122016776),(1680,22064667280065436634521622),(1681,16711983273),(1684,84628386433217747979804692),(1685,98967590248507),(1688,215418191336747967437795958792),(1689,1445717610175758384),(1691,2072781),(1694,15975209156996300570649),(1695,13171304057792448725017),(1698,9150427333206057779228),(1702,31133566520765790011596820),(1703,292170473846215003929512673288),(1708,106114214789265),(1709,16711868617),(1710,34155881083312061513179161),(1711,16980410540),(1712,1049464070926041191),(1716,13134568225872584024105),(1720,99517748977817),(1724,99517749108905),(1727,12987016787982039982112),(1730,864776898751234107),(1732,12101528030949210136584),(1733,27808430157957108569636872),(1738,1711436585126092892),(1739,114861087508179586625798212),(1740,138555109965933),(1742,1116992225336991897),(1745,32644723813294625893433412),(1748,103366957998189880329822233),(1751,12101573072442572193860),(1752,3800421132487614578713),(1753,1116992225001382034),(1757,279804977834523939713377796104),(1761,13023932792477858709526),(1762,8117409651884117090444),(1766,102762421346442267177754649),(1767,815243902067245096),(1769,106115422937254),(1770,12544240880419607224340),(1772,136353602519124),(1776,3800421132487614603289),(1778,1531345375045763140),(1783,864793395117391900),(1785,1031423832416870548),(1786,12544348973407935168532),(1788,34155881083312061513310249),(1789,12550840468),(1795,10920801280799883444249),(1797,815232906212769832),(1799,16040444007),(1801,117659958960240),(1802,117655731044455),(1806,810740296265924657),(1813,130307430383661),(1818,7859128216003466666008),(1821,99516809453652),(1826,1139530017032069301),(1828,7896030721796440563864),(1829,64684283659445092863901845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f6176864910cd 0x2124181c2d709e5 0x211c32582b90992 0x40c42f896f1446) (w 0x9c412688530072 0x9d408f82631046 0x9f42de82ed10ce 0x127c42c84a110b6)) (q (w 0x47c07c886504ee 0x28fc60a411f90ca 0x3e42d4886884c7 0x36ea13acd5f10ca) (w 0x373213bc4f7015e 0x141c42b427d88ea 0x17442c864b1a6e 0x17613a82710206))) (q (q (w 0x442c8b3910a5 0x212213ac27110ca 0x1ba46188a3d0602 0x47c0c5876d0eca) (w 0x12ac138825d1046 0xab413a80390bf6 0x9c412e88691046 0x212a12ec05d023e)) (q (w 0x83c4248dd3066a 0x74c10283a700c2 0x2fcc11e83eb10be 0x1d9435e86fd1682) (w 0x17443388650eda 0x47c220825d109a 0x21a213ac2710072 0x213419a824b172e)))) (q (q (q (w 0x9d430385e504ba 0x47c220805d10ce 0xae607c886484eb 0x2194501830b10b5) (w 0xae4138825d109a 0x312c27583c08573 0x1e041678c7b0cbe 0xbb62e289950e8a)) (q (w 0x7c05181a50d89 0x374c4248ca1034b 0x8ec1f582050762 0xbb434b86b50df6) (w 0x217c5b28d2b0496 0x174433884f0f2e 0xe4118811f0882 0x2b3a180c271108e))) (q (q (w 0xc1e13886970cae 0x314c45885c10785 0x1e5c1d48307133a 0x13d405a829b109e) (w 0xabc18082b910b2 0x211c12e884d04ea 0x9c402e8867023e 0x216405a84f51b16)) (q (w 0x9d415783010572 0x213402e8867108e 0xe408f844104ba 0x71c101427584e2) (w 0x33c5828e3b19ba 0x9c457781830ffa 0x9d442c8231023e 0x71c0e088728573))))) (q (q (q (q (w 0x33c5ea8b051c76 0xae427384fb0ffa 0x174433811f10b2 0x27c66e42b984ea) (w 0xae40028df510be 0x1bec37e899d0e72 0x110402e886707d6 0x9d41388039023e)) (q (w 0x27c66e896e8603 0xd4c650839c860f 0xbdc1c58849058e 0x14a414d82af18da) (w 0x362407c885f0b8a 0x26cc33886fd0dfe 0x1d0439c873b10b6 0x216415c8a030e6a))) (q (q (w 0x213c04f8015060e 0x11041ef805d10ce 0x21341388039023e 0xc04432827504ba) (w 0xe8c32b810a860f 0x14a414d82a1055e 0x217c2e28c7b0762 0x1bf437f8d8901f2)) (q (w 0x1cec42d86710e8a 0x280c3a087370e72 0x219c42788590572 0xe408f844100ba) (w 0x974426886504e2 0x8f2085c3070602 0xf8c10485870bf2 0x11ec2e0815d0c1e)))) (q (q (q (w 0x26744588bed1892 0x1d0439b89b70d7a 0x9c442787970e6a 0x47c02e886709ea) (w 0x5742a58cd682bb 0xe408f84411322 0xea41d7830704e2 0xf7c085896f01f2)) (q (w 0x42e43282750602 0xd943fe833b1095 0x21a4142838b06fe 0x174433810b1046) (w 0xaca085c25d109a 0x42c42988650b66 0x5dc168884a82bb 0x38c43483910416))) (q (q (w 0x116402e886704e2 0xb8c0e18e488413 0x1ff41388103182a 0x8244244275908e) (w 0x211c159849504ea 0x47c13888650292 0x42c429825d109a 0x174433815d1046)) (q (w 0x2ce442c420990b6 0x214c432820904eb 0x356c43242098216 0x21a2150c10b10a6) (w 0x211c19d824b0416 0x9c402e88670292 0xa841048275023e 0x2134432815d1046)))))) (q (q (q (q (q (w 0x176085885304ba 0x17442f85af0565 0x218c085885310ca 0x1bb430d81ea80bb) (w 0xbb42b4856d18f6 0x7a085c2cf0e8a 0x295c11d82af0146 0x26435e80390802)) (q (w 0x47e5de87030d96 0xe2a085c5c50215 0x87c17d403d807a 0x118c25a848e82bb) (w 0x82627d8b0883d7 0x97626981ad024d 0x52e0d4814b0815 0x9c623184b50959))) (q (q (w 0xaf213ac9f10905 0x1484252845f01c2 0x6541dd42a1879e 0x1aac3254195872e) (w 0xe4c1b7839e8567 0x99406a42b9871a 0x9961e78551075a 0xb8e2d285a91041)) (q (w 0xdfa180ca8d1015 0xdb453f4285850a 0x24a079c2b901e6 0x1d143c08bed09d6) (w 0xd42049c4f5133a 0xcc14585e50062 0x1d4435a8983130e 0x1544107862b0d9e)))) (q (q (q (w 0x15843a789828063 0xce1bb86530bca 0x222a145c3770641 0x19cc44580e50ca2) (w 0x140c43c40e590ea 0x2224325888909a2 0x636046818c8573 0x40c588851c3a)) (q (w 0x43ed4307904a 0xc2e25c84c710f6 0x17941028a59164d 0x7a42a283d507ea) (w 0x362437e83248637 0x110418388810636 0x21f412288750072 0x18cc185849f099a))) (q (q (w 0x5fc43d88251c3a 0xc1e442886f0002 0xc6e0f4854507a9 0x381c35989b316cd) (w 0x294c43582d1041e 0x83e1838b9710da 0x8141e683ff0479 0x221410781b30636)) (q (w 0x179467d41b38072 0x21aa0d9c8850366 0x3294436420f93aa 0xd4c1b5836510d6) (w 0x1d844d983070caa 0xc1a0d9c0f90366 0x8243ff830501d6 0x11042d5876b0e7a))))) (q (q (q (q (w 0x222211ec307110a 0x21ec11e81cf839e 0x1d9437e83eb075a 0x220401c88850882) (w 0x1714294423d8366 0xc6c16a88888637 0x2204442844105ab 0x12e443d431f8366)) (q (w 0x36241f5887d075a 0xc7c3b2823d0dfa 0x110401c81b31102 0x276c44441b3910a) (w 0xa8211ec00515ca 0xa0c1d5831f9356 0xd46d783130b0a 0x36241e78629161a))) (q (q (w 0x8f443d817910fa 0x1c7c4db87450dfa 0x1e6c3b087630eca 0x1544442844110e2) (w 0xb5469188810b4a 0x6cc4128d231102 0xc1a01ac8850882 0x1e3418f41798b52)) (q (w 0x6ce31483cf0626 0x38c108821307e5 0x1c0407486291b62 0x370c6bf423d879e) (w 0xc24168886c8507 0x192a16ac35306ca 0x22243ff8c1919c6 0xc2602e800504ee)))) (q (q (q (w 0x5c40278ba90bb9 0x2dcc06b836f009a 0x1364f88305071e 0x17141048c1f0bfd) (w 0x21ec02687ff039e 0x19442f285610612 0x209401c82a700ba 0x40c2b181790b4a)) (q (w 0xc1c442844107be 0x21ea026c0350536 0xf3c43e84b915ea 0x1d04143867101f2) (w 0x11040c1820909f6 0xa9c02e8a1d1112 0x220401a8d23104a 0xdfa026c885009a))) (q (q (w 0x1343ff80350536 0x8ac2e34035860e 0x35e16a8654809b 0xd601a81790111) (w 0x21f4071862d01ad 0x22618380350942 0xbfc69182951049 0x29427e813e81af)) (q (w 0x11e427782330166 0x11644ce874515ae 0x1b3c04440b3875a 0x35c44082b90166) (w 0x127c43d88850f36 0x128443e83fb10ea 0x18cc183820f006a 0x60c63c8208806b))))))) (q (q (q (q (q (q (w 0x2ce169805c8113 0x11e438c89a505e6 0x48c2d2882514f2 0x110422c888904ca) (w 0x21d443e8005075a 0x18cc25884d7098e 0x26ec43d88851102 0x33c206bc0350fb6)) (q (w 0x35a091c629079e 0x135c07240d7882a 0x1bfc2fd40e590ea 0x209453c84790e32) (w 0x141d688890b4a 0x21ec22c80f91102 0xc2c26784bf10fa 0x21bc44283270c66))) (q (q (w 0xd43ed80e501ae 0x13d432240359116 0x396127805c81af 0x21ba09fc4f91935) (w 0x56c29f4171868a 0x1324407415b8a5a 0x13442dd41799246 0xcec00b417982f2)) (q (w 0x5320e7c8211302 0x73c0c882fd04da 0x8bc0b7840705a6 0x5be22a8393071a) (w 0x73e07881590a2d 0x39c32a89e5047d 0x56428e821681cf 0x3c64f2845501e2)))) (q (q (q (w 0x1d4a107c4890c65 0x279407380f106fe 0x73a073c16f08aa 0x3c622a81a717aa) (w 0x3c428a850d0c65 0x1f82073c16f01ce 0xb43eb40f18552 0x18cc2448bd882df)) (q (w 0x7f402e41cf8fee 0xb6c16e876883fb 0x140c53b422b85ee 0x192c69b848909b2) (w 0x8ac3188633092a 0x157c0da422b8206 0x8fe00087ee836b 0x172127c001150d))) (q (q (w 0x26a44be42878812 0xb564c8843c8573 0xf92182c34500b9 0x221a11bc3e9046e) (w 0x9fc2ff4307806a 0x3174325427f8c12 0xc2e22a805c8613 0x17218fc3450fed)) (q (w 0x17342be82018402 0x134402a43258b7a 0x48c3a143518a06 0xd44325435995ca) (w 0xd662a8835886a3 0x19421adc9d50ff1 0xa9c5e0435d877e 0xdde50e805c86e7))))) (q (q (q (q (w 0x1fe42d2837b1741 0x392c149437b8fea 0x1f6c16b82f505ee 0xa7c5ab87df0652) (w 0x130c266835b0fc2 0x18c41bd85631ac2 0xe321c4c7f50c66 0x3dc187838b0106)) (q (w 0x346c25986270fc2 0x15bc3ea84df054e 0x317402a805d0b7a 0x34dc32487e909b2) (w 0xd4403d864b143a 0x1f94319837b0fae 0x169c3fa86310b5e 0xe243f787f50c66))) (q (q (w 0xc243ea407b8fe6 0x276c68d4083867e 0xcb43ef40f7855a 0xd4407b87e91c8a) (w 0x1f94319837b0fae 0x20c3ed8631092a 0xa7207bc7f500f6 0xa643f482f71bf2)) (q (w 0x1fbc3f280f70faa 0xb5c3188545092a 0x1f5c1a880830fb6 0x1f843fa807b06f6) (w 0x146203dc35b0fe6 0xe0a041c64b1a6e 0x9441df81b10ca2 0xe2c1c98cc702d6)))) (q (q (q (w 0x19241a8826f0ef6 0x1154318807b14f6 0xb4c03c841a80f7 0x357c32a845500f6) (w 0xd441b883090106 0x151203cc7f90416 0x18c43fc80790b52 0x15669b805480f3)) (q (w 0x192c28380790fe9 0xb6c6f9405580aa 0x3de61c82fc80f7 0x192a0b5c4dd0a7d) (w 0xa443d41b18866 0x192c2818c8c84a3 0x38c40942998c92 0x44597429d8faa))) (q (q (w 0x65c02e40118c82 0x58e0b181da832f 0x25420edc25500b9 0x2dc12ac9191ab6) (w 0xd2402e43099b9a 0x74c028430f943a 0x228c58b8a57107e 0x92c32484371562)) (q (w 0xd24199864b00ba 0x2374056830f12ce 0x2b638e86cb0002 0xd6e1a6830f12f1) (w 0x25da1b8c34d12f1 0x2ec46e437b8962 0x2c5c079883e8177 0x25ec05c871d0d96)))))) (q (q (q (q (q (w 0x1b8a079c35b12ce 0x246431b85b3006e 0x25dc05b8adf036e 0x3cc1ad896706f6) (w 0xde46e80bb1146 0x3205bc6a300b9 0x25ea05dcbd5146e 0xcc413040f3850a)) (q (w 0x6de05d888512f6 0x4ae186812b031d 0x118404787291319 0x4ac330812d0142) (w 0x110c1098211030e 0x1fcc1e78db10306 0x26ec2d289671232 0x206c69182170c72))) (q (q (w 0xbfc16881b71c26 0x254405488fd0f8a 0x23e0af89431406 0x23e0478b950495) (w 0x54a050c0f31035 0xeb41b880b5015a 0x23c050842b1232 0x4ae1ad80a08153)) (q (w 0xc22096c34d0141 0x2a40968979015a 0x23c050812b12ce 0x9f45b682548143) (w 0x2462054c0af09ee 0x148c215895115ae 0x206c2d280af0152 0x284442808f0176)))) (q (q (q (w 0x24646d488a28153 0x148c215813d12a2 0x2462056c08f0b4a 0x1c7c056827d151a) (w 0x206c2d280a90e26 0x284442808f0176 0x287c1478b448153 0x74c2de8b5b00ba)) (q (w 0x1c644d281d515ca 0xe1454689191b9a 0x23c05d881b0b4a 0x25e42b180a1110a) (w 0x3b41f240ad8152 0x173c2518585153a 0x2ca438f89b70d1a 0xf3c1d687130e32))) (q (q (w 0x11645b681731a9a 0x10ac4a88e151232 0x25e427f80ad0a46 0x1f142b185510152) (w 0x206c2d280af08e2 0x284442808f0176 0x28469189668143 0x221451b843c8143)) (q (w 0x1fcc079881b006e 0xde1c2808f0142 0x48c32387131bc9 0xd641d685510b7a) (w 0x24644a8896708b2 0x289c5698d231286 0x1fcc4bc89bb0b4a 0xdc46e897b02fe))))) (q (q (q (q (w 0x11e40918712811f 0x11641d6855109ea 0x24644a88967097e 0x289c5698d230c66) (w 0x25ec0bf87f30b4a 0x12f4047803711ba 0x23744bd817f0fe6 0x31d43244037806e)) (q (w 0xdc4bb408f94f6 0x1b4160806e806f 0x2945a5406f8352 0x296113841c8143) (w 0x32054c39b1835 0x174056ca2508aa 0x26c41b480028177 0x24418b8227062a))) (q (q (w 0x70c0068d090526 0xdc6368c15185e 0x12fc16b86310a46 0x446e89770c66) (w 0x25dc4a184b10fe6 0x1745ad81dc8007 0x69c1bf82d30536 0x339c04f80af1036)) (q (w 0xe414a8967075a 0x1fcc48c845901c6 0x148c25f83fb12a2 0x228c01b883f0c66) (w 0x425887f281db 0x25ec00180ed11ba 0xc12001c9771286 0x250c00087f3015a)))) (q (q (q (w 0x2462056c97911ba 0xb7400640ed892a 0x92c19c805d195a 0x5da079c20b1322) (w 0x130c4a8845901c6 0xdc41f89671ac2 0x206c5ea800c8247 0x48c24a8919186e)) (q (w 0x1fcc105824b05a2 0xdc41f80df08aa 0x259c4bb86310c66 0x17419c822081bf) (w 0x275445180f301be 0x25e400180ad0722 0x172001c97b1286 0x7ec02e40ad857e))) (q (q (w 0x3ce0fa805c81bf 0x172091c5d700b9 0x9cc02e412b84f2 0x4f62ed805c825b) (w 0x96a0a9c5d900b9 0x97c029415f84be 0x5ce12f820280a7 0x1720bbc25700b9)) (q (w 0x97c2f1418784de 0x6de136805c8353 0x172027c04f00b9 0x8bc02e41d594c2) (w 0x7d612f8c7e83bb 0x1720fdccad00b9 0x2b1c02e42039af2 0x88654b805c8423)))))))) (q (q (q (q (q (q (q (w 0x172113c42100b9 0xd8c02e422f95f2 0x6e00d805c84ab 0x17212bc25f0955) (w 0x299402e425b9b3a 0x9b66d9805c84c3 0x9020e5c1cb00b9 0x97c10c424184be)) (q (w 0x9be12f89b08433 0x172139c2b100b9 0x97c181406580ca 0x9f615a805c84f3) (w 0x17209bc13700b9 0x7cc02e40fb81f6 0x1ae12f806a83e7 0x172028c05100b9))) (q (q (w 0x9a402e42859a2e 0x4e609c805c84d3 0x17208cc11900b9 0xdf402e40bf817e) (w 0xac648b805c851f 0x96215ac2b700b9 0x39c02e425984be 0x17614c805c81cf)) (q (w 0x45425484a7182d 0xb54257425f8976 0xaac12c40bb8176 0x192c69b86490a32) (w 0x2ee05d89788533 0x206c2d48c3701d9 0x18c4324808f1772 0x20fc4bb800111ba)))) (q (q (q (w 0x19c14c4037806e 0x1fcc324864b006e 0x25dc4bc897b0176 0x3cc0e0403788e2) (w 0x10e021828480cf 0x85c31984bf053d 0xbdc16e8752811f 0x347c4b640bb8616)) (q (w 0x1164454829501c6 0x29461740ed8072 0x3b416b80e50526 0xc2c3fc80bb013e) (w 0x148c4a484bf12ae 0x211448f82170c66 0x23e047811711c6 0x23e04783fb0c65))) (q (q (w 0x2963fb80d318a9 0x23e04782b50165 0x1f52072c23f11b1 0x11ca076c7e1068e) (w 0x85c047802901fa 0xbd417e8633097e 0xd44000805c847f 0x12fc10b8029011e)) (q (w 0x19bc5d842858c66 0x2b8c5ea874b100a 0x233447087750b8a 0xa5600088dd11aa) (w 0x1dec3fb8bd501d9 0x8040728285052a 0xfec25f823f03a6 0x18cc18580290942))))) (q (q (q (q (w 0x92a047c08f042e 0x6c44bc40ed8676 0x2474156818c8363 0x11c417584130362) (w 0x72c4b580b702de 0x26ec3fb818b0496 0x141c340416f811e 0xb640b7864b1a6e)) (q (w 0xcb4386416f8496 0x4d424741b182de 0x44401c891d099a 0x38c58886d30d3a) (w 0x33c11381b10a5e 0xb441aa818b005a 0xacc45387f7103e 0x23c4dd816f065a))) (q (q (w 0x4d41e5402d88e2 0xab418d416f899a 0x202c40b881b011a 0x92c0e583f11b8a) (w 0x640638493065e 0xbac0c58041026a 0x23c016864108e2 0x1cc0a7408d82de)) (q (w 0xb0c4dd81470faa 0xcbc016407385b2 0x1ce04680730496 0x3ea046c0cd05f1) (w 0x1cc62880fb85b6 0x643bd4073805a 0xb41a38072828f 0x53e1a3802c80e7)))) (q (q (q (w 0x5b60a7816d00e5 0xb0c59d818d1015 0xcbc12582d901f6 0x62c209847105d6) (w 0x1040b682ad029e 0x23c03989bb039e 0xc42016c02d0c82 0xb440b85090a36)) (q (w 0x163a016c073029e 0xb41008061090e 0x2a940be402d80e6 0x334c06381b5028e) (w 0x18c2020c2d7011a 0x3cc09a83f906ba 0xb6193802d0082 0x4d2004c009028d))) (q (q (w 0x4dc09a404183aa 0xc2c4f2801880e7 0xb44dd87f9011b 0x3ee5188180805b) (w 0x3ee07d80f30301 0x1d6a09ac02d1141 0xb6c657877d0676 0x2faa0a7c0cf018e)) (q (w 0xbd409c824b0676 0x33c06380fb0416 0x20ac67c8ace8273 0x110451b81830412) (w 0x23843ba8805119a 0x133409c88dd01e2 0x31c04f802d011e 0x192c0a78633019e)))))) (q (q (q (q (q (w 0x53e02084928273 0x53c4f2806705f9 0x121c31940678272 0x7545ff413980ce) (w 0x2cec402416d805a 0x233439e84410412 0x74c01381ab0eea 0x8bc17d804111b2)) (q (w 0x3c409a88e102da 0x139c016808f11ba 0x9e09c81d500ce 0x38c01c83530e11) (w 0xb1c11589c70716 0x34dc02c8507030e 0xbf45018d6102ea 0x192402a82f71796))) (q (q (w 0x2cc59c80e706ee 0x33ac63680270c62 0x83c03389bb01f6 0x33cc3ba402780ce) (w 0x85414f402d83aa 0xbbc0a14055804e 0x342de86dd055a 0x192c32484d709ce)) (q (w 0xbf43be81d30c66 0x1660ea808f144a 0x1794033cd33070d 0x1f5432889ef030a) (w 0x1fcc2de82ad18ba 0x1643fb864b0c92 0x2f6402a8001011e 0x1f5c5128e0a80ab)))) (q (q (q (w 0xb4000805519d6 0xa202ac0270052 0xddc0168027049e 0x166072893e805b) (w 0xb602a8027005a 0x33740ea8a250eb1 0x2a7a016c055005a 0x191437187850e8e)) (q (w 0x13d400285c50dba 0x1dc43be863f0006 0x67c0c3839280ab 0x23c02a80830c92) (w 0x74c6fd824b004e 0xbdc16e875902b2 0xb40ea82fd19ba 0x2ee1bf80ba80ab))) (q (q (w 0x23c0418649030e 0xbf40ea8159004e 0x39601682f705ba 0x55205dc0bb0059) (w 0x2ec0db81dd0326 0xb407280e705fa 0x1b746ad8768805b 0xb43ad8c370702)) (q (w 0x1d640138771011e 0x325c02a877b19ba 0x3943be8ceb0e7e 0xb617b82dd03aa) (w 0x1f7202ac0011b09 0x2ee44788990002 0x92c1ba809501a1 0x234c4708bc500aa))))) (q (q (q (q (w 0x256016802701e2 0x3043ad80f319f9 0xa4000802d0faa 0xb407e8347004e) (w 0x19a072c0270052 0x383c2d287d7055a 0x19444f785e5052e 0x19240c285bd0caa)) (q (w 0x3f414f87d50fee 0x9c0148001005a 0x1462033c0e5011e 0xc2c69b864b02b2) (w 0xb40608027011e 0x2fac5558bc681cf 0x39403380c101ce 0x9c014802d01fa))) (q (q (w 0x9c073800280cf 0x3f400080670fe6 0x19e0138029005a 0x1254466803904ed) (w 0x383c2d2882b0c62 0x238c32a8651052e 0x3f41bb88d9100a 0x3c40138029005a)) (q (w 0x396033808f11ba 0x23642e280930061 0x233446a8bfd0b3a 0x25405d8b2b0702) (w 0x92c05b882b11c6 0x60c07288e100aa 0x23243d2880509ee 0x19c15480f111ba)))) (q (q (q (w 0xb404f808f01fa 0x247a018c0270052 0x82c4228821186e 0x9c014808f03e6) (w 0x64441040558062 0x30dc56781750166 0xa4016809f011e 0x19c4018830b004e)) (q (w 0x9c0148ad50e3a 0x20fa033c02d013e 0x19c6e787fb1aba 0x19e04780270052) (w 0x256328855b1345 0x1b7205bc8ef0c91 0x29419d880b17aa 0x4546b08095016e))) (q (q (w 0x19c48f80b313aa 0xa401680550496 0x18c4081830b004e 0x1560188d5b0ac6) (w 0x19e0188119022d 0x22a44ab83811041 0x125414980570322 0x125205bc1030c62)) (q (w 0x136405b86310b52 0x23c01481030c66 0xc41858027005a 0x192c05240b780ce) (w 0x15205dc4e709ea 0x40c31880bb00ce 0xb401380290616 0x227a02ac0b7011e))))))) (q (q (q (q (q (q (w 0x16bc65f894d07fa 0x18941f740b79ab6 0x136408a8d6103f6 0x154059828f016e) (w 0xa4185863100ce 0x9c0188633005a 0x25aa033c08f0206 0x32fc09d833b0106)) (q (w 0x13640338545012a 0xa3c1258115016e 0xb404780b30416 0x40c18580270052) (w 0x15401886310c66 0x98407680a480cf 0x6444b6882106ee 0xb4318805500ce))) (q (q (w 0x40c18580270052 0x1fbc060875880ab 0x154185802d03f6 0x46c059875280cf) (w 0x18cc01682dd0616 0x136204ac03100ce 0x97c2d780f907de 0x18cc31880950fde)) (q (w 0x19c31282dd05ae 0xc4013802d011e 0x7843f9406780aa 0x18c403c84950fee) (w 0xb40338029013e 0xbd40e98027011e 0xc4185877b05ba 0x143fb409580aa)))) (q (q (q (w 0x2543f280790fe6 0x1540138029011e 0x30e2013c0670062 0x9c018830b0166) (w 0x46c3194031805a 0x9e01680270062 0x22016c1230af9 0xdac02640098016)) (q (w 0x840f183e68017 0x251a010c0b51876 0xd2018c7f70002 0x13619a8339004e) (w 0x247a02ac50302f1 0x19e45488451bc2 0x1e616e80c7045d 0x2e12047c1e30215))) (q (q (w 0x44a04ac34b032e 0x12c43ea40a58d32 0xb8c402882102fe 0x2b4c13288128167) (w 0x206c2208005103e 0x5fc3ea88110602 0xb8c40280b31042 0x1f52059cd23102e)) (q (w 0x2cc410817f1376 0x2ce2d282e3100a 0x2d041d882af0349 0x19b465083eb0512) (w 0x1b24363869d0e02 0x2aa05bc4410072 0xe641d5801f0772 0x2afc1f58c4b055e))))) (q (q (q (q (w 0x19b434689a51682 0x1bdc220803b0072 0x26416782070cca 0x38c0b240ab816e) (w 0x328408f801f0732 0x199437b80ab0d36 0xb3c04c8039040e 0x2d5c6f74099816e)) (q (w 0x190402a864a8157 0xc645d3800a80ab 0x1a0c611836b01b2 0x204440986bf016a) (w 0xe401d82170942 0x2e05987fb1016 0x2cc3fd89d50d7d 0x5d407540b78faa))) (q (q (w 0x204405a84f5014a 0xe400580b71406 0x18c431985af1016 0x3e4175881b1042) (w 0x2e05987fb0faa 0x2c052c64116a9 0x25604a80a48017 0x264170400b8016)) (q (w 0x85c50186bf053a 0x1e4401c8a231022 0x1fec3ea881b100e 0x202a04cc8010166) (w 0x214404a80990876 0x25600588170166 0x2e1459f829b0729 0x17144288801012a)))) (q (q (q (w 0x205c5aa88211036 0x2cc3fd86410016 0x19045aa882113aa 0x201410588028017) (w 0x9c41083450672 0x9a005c00b006a 0x3e4005881f095e 0x2644ea80aa812b)) (q (w 0x104c40580b310a2 0xd407c88171376 0x290a04cc821012a 0x1f54569881308b2) (w 0xeb404a80351446 0x26424a88111016 0x1fec07c8631102e 0xc9c005881f0166))) (q (q (w 0xe32005c81d1042 0x17446ca409586ca 0x2663c0874519de 0x33406380191c69) (w 0x2960de83e28033 0x87a039c46500e5 0x13400b40ab88ce 0xbd40c881c31ba6)) (q (w 0x9a059c2d718da 0x15cc07b40b7869e 0x192404182591322 0x2dc4c086311376) (w 0x5ca041c13b004e 0x8b404b8d71038e 0x45c25880830016 0x125448f4083804e)))))) (q (q (q (q (q (w 0x139c17781448177 0x15c13a864b123e 0xa9c352804d1302 0x25c4b6802703be) (w 0x25ec08b88450016 0x2c8c48f40c192fe 0x1904325805709ce 0x78405d40e5813e)) (q (w 0x18c40728981000a 0x33c4a4809f12f6 0x25b40ef85c90182 0x21144bd800b012e) (w 0x25e4bf8027022e 0x192c07284890051 0x1724319834f1302 0x9c08b884503be))) (q (q (w 0x2ee04b897f12f6 0x137c058825f0965 0x192428c84d90ade 0x192c1318d370912) (w 0x16bc07c81d90c66 0xd3c4c040b18c62 0x4ec08180270162 0x25c4bf80bb12da)) (q (w 0x18c451f82fc8163 0x2ada05dc0b71302 0x16540148d210972 0x15c13c891f1152) (w 0x77c2e48633069e 0x60c05880bb12da 0x25ec15380970276 0x25fc0138117108a)))) (q (q (q (w 0xd0c01340978206 0x2c604b88e312fe 0x2c400583451659 0x9c04b88e3053e) (w 0xbca04bc10312fe 0xfec4a4891f1a7e 0xa9c0ef8633042e 0x9c08b884512f6)) (q (w 0x2a058c09712fe 0x5c4c080b30676 0xfec033807504c6 0x18cc31880f912ae) (w 0x5e08b88e30a46 0x25b400b8217053d 0x25fc08180970162 0x5c04187f8802f))) (q (q (w 0x69c005401792fe 0x1d6524894880cf 0x134c12e8b6b0241 0xbdc18580188107) (w 0x1f41108752812f 0xd2447188c706be 0x5c445833f0666 0xc3c445407d9152)) (q (w 0x173429440b1802e 0x444c040b3854e 0x5c4458cb50177 0x1f603e80c18016) (w 0x39600b80111115 0x222a073c4cb0015 0x15a05dc0170176 0x65c46340578c82))))) (q (q (q (q (w 0x3ce00d800a81d7 0x231a03ac0750175 0x21140e9898100a2 0x2c5c52b80110666) (w 0x5c445807d0692 0x1f60b0884480a3 0x15c03e8c5f123d 0x2d44bf80e51302)) (q (w 0x447180171116 0x1b2436389a50cde 0x5c44580b500a2 0x2602028c00111c6) (w 0x1444b680110162 0x14606080171116 0x2c1a4833301d5 0x15e00b888b196a))) (q (q (w 0x15c47180170d81 0x4402887f91302 0x4603a80171116 0x2a00bc0cb0015) (w 0xd2402a40518342 0x425887d680af 0xb6c2cd40759082 0x27944c8873e80fb)) (q (w 0x2ee19c80268163 0x2c405d84af1085 0x542058c24b004e 0x11c4058831d016e) (w 0x210c224864a816f 0xbd439f81c5016e 0x2c416c89e5088a 0x82c05d824a8163)))) (q (q (q (w 0x140c41940b78022 0xa6453d88328177 0x34dc32580bb0183 0x9c00880b71086) (w 0x34dc06040b78162 0x20ac0088075004e 0xfc0588835016e 0xfe01380b71056)) (q (w 0x2a021cb3b0085 0x144664075819e 0x2222058c34111ba 0x194c00840b782e2) (w 0x30632a80108177 0x2372065c0b311b9 0x2382067c2a503ea 0x1d62065c8cd0196))) (q (q (w 0x7040e981e3005a 0x1b740948426805b 0xb1401986e30452 0x1ddc01683770eb2) (w 0x3415682310742 0x19242de833d0022 0x4ec011877d0ee2 0xb643b982df0c46)) (q (w 0x8e17282e70ef2 0x1dc40dc84cf0921 0xd04011402d8382 0xb9417382d90ee6) (w 0x440cf80948047 0x2c3c1a281fc8067 0x340e080050eb2 0x1d6406a8768812b))))))))) (q (q (q (q (q (q (q (q (w 0x139c6918ad30b4a 0x110404a877d0c96 0x8c39f80450dba 0x3401680330eea) (w 0xe8431286230ef2 0x3617382e50382 0x1dd41a082bb0ef9 0x3416c8773145e)) (q (w 0x3600882e505ce 0x8e41580011069 0x5a408a81eb01fd 0xce01888e0805b) (w 0x42022c55911f5 0x142400540958ac2 0x39623283f881ab 0x92a075c50b0015))) (q (q (w 0x264411240f78672 0x18b4168868a81f7 0x3fe0aa800a81fb 0x96a085c3750021) (w 0x1042474115999e 0x45e19588bc8083 0x4208ccb970021 0x3d401a411b945e)) (q (w 0xd61c28945004e 0xa2a07ac6510021 0xcf4128411f83b6 0x2fc3be4035806a) (w 0xc1a090c0110036 0xd2c4be4123867a 0x4d64ea80108253 0xc5209cc19905f9)))) (q (q (q (w 0xf616b81c9007a 0x316c1a3800d0015 0x516062877c8287 0x5143be82e70085) (w 0xd0419e801b0062 0xcfc0058385043a 0x10c090800a8087 0xcf419f8385043a)) (q (w 0x47c00840438682 0x6c161411f80d2 0x2c12580bf001a 0x4419e8329067e) (w 0x4f453d8008801b 0xcfc005800d0c92 0x2ea006c043067a 0x204121401b8bca))) (q (q (w 0xd4469404383d2 0x2fe0138114806b 0x1ca08ac02704d9 0x9c6a2407385b2) (w 0x4de17281368243 0x8209ec62502b9 0xe5c1db40219446 0x17e02f8b54828b)) (q (w 0x3ba047c149011d 0x7415040ef803a 0x5461b58010803b 0x420aac3650021) (w 0xdbc008415986da 0x461bc801082bb 0x2a098c1310015 0x146c005412f825e))))) (q (q (q (q (w 0x326064800a82c3 0x2a061c0c30015 0x67c00540c5818a 0x5a60ce800a82cb) (w 0x2a0b6c1a30015 0x64c005404f809e 0x5c6282800a82df 0x2a0bac4d50015)) (q (w 0x4ec068400b829a 0x4ee09d851881a3 0x26945f98c3d0b3d 0x13c4466414d8cda) (w 0xf5c36b88d482f3 0xb7446d417f879a 0x22c43b1418185ee 0x3d429280c0830b))) (q (q (w 0x61e061877481eb 0x3d401380f904dd 0x5fc641418b8302 0x1d843b6871f0d7a) (w 0x153c31a418d911e 0x1c7c3a2817f1866 0x20ac44786b30d6a 0x1c942f2814c8323)) (q (w 0x5360c6817f06e6 0x172435a85570321 0x3d40a6417f9056 0x172427888cd111e) (w 0x23740788027019e 0x30cc51c8372829b 0x18d420c854f0bca 0x5fc11c8205029a)))) (q (q (q (w 0x172427888cd092a 0x9c07a81d3019e 0x347441588dd01e2 0x172427888cd0b3a) (w 0x3d446e84c511b2 0x33c0e980f118da 0x62c01381811056 0x5fc16d877482ff)) (q (w 0x6a20bfc2fd0316 0x168c00380d1008e 0x9c154867307da 0x107c1e281e90a8a) (w 0x11c42a2814100c2 0x532023c17f01ea 0x233407a83d71a3a 0x9c06785c909e2))) (q (q (w 0x36a030c8dd01e2 0x1ad40c382390abe 0x23243d28093069e 0x12bc47040db8b92) (w 0x3c401388dd01b6 0x18446c817f01ea 0x13c44668495049a 0x11c46c82410b92)) (q (w 0x9c46e882b019e 0x3d42d280f101ea 0x12540678178808f 0x17242d286311056) (w 0x3c407a802711ba 0x2362023c04703a6 0x3d4023806181f2 0x36e07a80f8808f)))))) (q (q (q (q (q (w 0x5cc3ba809103cd 0x375422b83f881e3 0x2334179874b0cde 0x157c0be882b0b3a) (w 0x36c46c80f1146e 0x5fc04f8047182a 0x3d401382a911ba 0x36e476886e808f)) (q (w 0x22aa078c0f50b49 0xb2c164814183ee 0x19ca0a6c04710de 0xbc436389a51ad2) (w 0x23740a483fb029a 0x288c46680b503c6 0x11c43780f11056 0x192c2738a448293))) (q (q (w 0x1d343a586cb0cde 0x14dc13f414d816a 0x3bc5fa8b6d1356 0x1c7c34e866f0dfe) (w 0xbc436186c90d8e 0x18641da83b311aa 0x31ec126859d0c36 0x35a42b4856d1896)) (q (w 0x1e940a488e1029a 0x78c46e803b1192 0x20ac51188cd016a 0xee023886f01e2) (w 0x23742e289db11c1 0x15c02e403b8076 0x1ed202bc04710de 0x14402f817502e2)))) (q (q (q (w 0x11c43788e1069a 0x14601d87e100ae 0x290c22c8ad311a9 0x233405883ad11c2) (w 0x3c4415804710de 0x2bfc028803b0fc2 0xc8a01dc03b0fc2 0x116423c40478136)) (q (w 0x11e023862680a3 0xee07a803b00c1 0x1cd46bf405784ce 0x26ac15e871f02f6) (w 0x8cc27583ab0366 0x1762a885c50636 0x20b40b18dc302b5 0x17c65383a480bf))) (q (q (w 0x23642aa886f105a 0x1dac3a5831300ba 0x84c36987550f12 0x8f44158443040a) (w 0x223c6f080e31b62 0x133c3f088c90f4a 0x177c220805711c2 0x237426688cd079e)) (q (w 0xd424f84b911aa 0x26ac391405f8076 0x6c2ff4061846e 0x22ac08580610b96) (w 0x1d2c189805d009a 0x23243aa87890ed6 0x15c47084cf0fc2 0x23341e785df0882))))) (q (q (q (q (w 0x12e446a88dd099a 0x17c01d8035093e 0x6e3d2826b0de2 0xf4c36582f110dd) (w 0x4fc46c81090f16 0x1144d583ab0116 0x1f8446487a50626 0x15c470849f099e)) (q (w 0x23341e788dd0bbe 0xd425c88d5099a 0x1360dd805f0076 0x26ac2e285e70bfd) (w 0x1e043b0813f046e 0x18540268751136e 0x128c252882b0c3a 0xfcc2fa8d89177a))) (q (q (w 0x6c38087270e7a 0x23243d2826b0de2 0x177c220805711c2 0x12e446a83cf0886) (w 0x1f8446e84cd119a 0xec01a849f099e 0x5ec29682828037 0x171413988d8809b)) (q (w 0x9fc1d3882b0b7a 0x1d842fa8bbd00b6 0x6c2f58d050df2 0x238426787e1009a) (w 0x177c24f844100ae 0x133446683cf11ba 0xec01a84b911aa 0x9fc2de82728037)))) (q (q (q (w 0x22c0ca404d80b6 0x26dc39e8b4f0626 0x1343b0876b0e3e 0xe9c00981071056) (w 0x1f842fa8d89177a 0x110402b88e1099e 0xf3c46e85df093e 0x12e446a84cd119a)) (q (w 0x4e46c803b006a 0x1d942c5827b0c0d 0x17ac37c86fd136e 0x1341f08012809b) (w 0x110402b88e10bd6 0xf3c46e85df093e 0x12e446a84cd119a 0x72009c03b006a))) (q (q (w 0x36244d581070cd6 0x761e7844101d2 0x2d3c2c480a51809 0x1bec38f89b70e8a) (w 0xec42f3801d0df2 0x17146d187570756 0x3741e784410aa2 0x307408580ba803b)) (q (w 0x13602b88e100be 0x15642e583670419 0x16142ff858b0c0e 0x2d3c189804d0bca) (w 0x1bf438f89b70eca 0x238446487a50df2 0x177c24f844100ae 0x133446683cf11ba))))))) (q (q (q (q (q (q (w 0x2354070805f05fe 0xd426787e10972 0xbc2026c0130076 0x26dc36582cd008a) (w 0xf4c39a874110de 0x198411b81bb0116 0x41c082882b0de2 0x2ef4135818f005e)) (q (w 0x236402680e91b12 0x38406e8013003a 0x1f8446487a50036 0x110402b88e1099e) (w 0xf3c46e85df093e 0x12e446a84cd119a 0x4e02f803b006a 0x169200dc5a51055))) (q (q (w 0x59c2d1401d8026 0x9140f4800708ce 0xec01a84b9099a 0xfd2003c0130a8a) (w 0x4c2a281e9039a 0xd425c84cd048a 0x1c3ba402f8076 0x312003c01d005e)) (q (w 0xd402b80c701b6 0x3543da401d8076 0x15c470808902c2 0xe446e849f0882) (w 0x133c3f084cd119a 0x21ba017c03b006a 0x1bec01386cb011e 0xfac51d840f0e06)))) (q (q (q (w 0xbc24983a7078e 0x11043d28467003a 0x1c46c88dd093e 0x233401c805711c2) (w 0xd426787e1099a 0xb7c124401d8076 0x5ec102801f111e 0x8ec1f580150146)) (q (w 0x1ad437d810f0222 0x32dc45582ed0d2e 0x23243d2833503c6 0x171424f84410972) (w 0x15c470800711b2 0x1334466803911ba 0xec01a84cf0fc2 0x34f43b64015803a))) (q (q (w 0x9c06580cf03be 0x13344668015060e 0xd424f84cf0fc2 0x15c00388d90076) (w 0x502003c0130036 0x1f8446a800701c6 0xec01a84b9099e 0x5602b88e1066a)) (q (w 0x32c0678c310ec9 0xe400a8307004e 0x38c44785a51056 0x23543f08013000e) (w 0x12e4267849f119a 0x15c01d8035099a 0x4e46f80078c66 0x25f200ac1650725))))) (q (q (q (q (w 0x243da401b81ee 0x47426081008013 0x564034401d824e 0x19c1c9402f82ba) (w 0x2f9451b80188077 0xac41108018808b 0x15e2088144809b 0x16e17382e50ee5)) (q (w 0x176006888918ae 0xd202dc00d00b5 0x21b402e8001004a 0x192c006838500b6) (w 0xb740a3402580ba 0x96012810305b6 0xc8a02dc1510175 0x3ac188405d825e))) (q (q (w 0x16202fc64b1a6e 0x25a202cc0c900ea 0x4402e4061804e 0x18416c811680bb) (w 0xe1402c82f680d3 0x166030834300d2 0x192469b82590621 0x34dc09d4061804e)) (q (w 0x1a632482590c96 0xb7417b834f0185 0x226013806112d6 0x1d62045c2c1005d) (w 0x1a92044ca370112 0xce445e408f8672 0x29c05d409b82aa 0x26c1c5838d00d6)))) (q (q (q (w 0x1844b580270112 0x356202cc05911b2 0xf2030c02f035e 0x6b4041403d82a2) (w 0x12e03f804a80d7 0xbdc17e82db02e5 0x16602c896880ff 0x20e199811b0495)) (q (w 0x17e02c888100be 0x22603381dd0725 0x16e30185e500b5 0x26e02c800d1101) (w 0x236202fc05f11b2 0x220204dc09b0236 0x17c4b58059066a 0x127c073851280b3))) (q (q (w 0x26c02c88bc80bf 0x26e0aa832080b3 0x28e03381550719 0x237a003c00d000d) (w 0x1e00380a5801a 0x2fc258834511bd 0xc1a058c007060e 0x31605f80b5801a)) (q (w 0x2c4258805512f9 0x31e28788888163 0x43fa80270169 0x246a067c0130197) (w 0xe9c156856d1a7e 0x25dc6cc848b03a6 0x10417e814f0fea 0x39c0098075004e)))))) (q (q (q (q (q (w 0x2d402c80cf006a 0x10605880550026 0x102067c3510fed 0x25f2020c013068a) (w 0x1540208031042e 0xbda018c0b10026 0x8c020c075004a 0x2c43eb800d104a)) (q (w 0x22aa011c0311056 0x2d400940318676 0x4c1a3802280ab 0x8c1a180be8163) (w 0x33a05ac0550026 0xd405a8001068e 0x31a06ac0130046 0x25a063c347001a))) (q (q (w 0x25da06dc34505b2 0xd0c04b40dd804e 0x31c05880cf004a 0x4c01180d5016a) (w 0x9c287897c8047 0x17602e811e8163 0x31405ac0cb0069 0x343ed40c78026)) (q (w 0x3561a280128197 0x31c06a84b112f9 0x41a280ce81ab 0x4c06a8035018e) (w 0x8c40068446818f 0xd400083510962 0x8e01180c70026 0x12c44be83450189)))) (q (q (q (w 0x1d417b40c78026 0x1fd4012834701ab 0x1c18380270162 0x1e06380230026) (w 0x8c00382170055 0x1e011850f0026 0x44092827d0259 0x640268177026e)) (q (w 0x37c19682f7118a 0x46c504401181aa 0x9c05f87f48033 0x1c0ae80888047) (w 0x64183402b8182 0x1c0518246809b 0x2472044c3070056 0xfec19c80cf09e2))) (q (q (w 0x18cc2e482a70496 0x12c400180a303be 0x72051c029007e 0xe3413780630096) (w 0x32417e803b00d6 0x46c00d401d80ce 0x1c02c80890146 0x19c02f804b8056)) (q (w 0xac1838129000e 0x188431a82fa80bf 0x9141f8849310e6 0x113402940638b6e) (w 0x14e245851108a2 0x14c48d80bd00c5 0x21044be88a50fea 0x740f580ff042e))))) (q (q (q (q (w 0x39c02f8075007a 0x164033802b0096 0xd34183401d800e 0x1fdc0cb8ac88057) (w 0x88a025c01d000e 0x92c2ce895508b2 0x84511811b123a 0x1c02c8b170096)) (q (w 0x7405c87cd1086 0x8409a88a68043 0x74003802b128e 0x741838349060e) (w 0xd3c06980ce8043 0x9c01484b10c62 0x3b2010c01d0042 0x12e003802b8236))) (q (q (w 0x8600e802112fa 0xb6138802d0a25 0x82029c083060d 0x14044984021842e) (w 0xb625a802d09b6 0x364071827112a5 0x25f4025801c80bf 0x2b24436401d8042)) (q (w 0xe2c0cd80a68043 0x86c385404b871a 0x1c030801c80c7 0x12c05d401d8182) (w 0x34dc71580ac8097 0xbc0d786490726 0x1e00e80070096 0xd140198aff1239)))) (q (q (q (w 0xfc01380031bf2 0xd14011401d806a 0x154009801d12fa 0xa00ec059000e) (w 0x172025c5e506e6 0x343b9406182d2 0x174027800b0262 0x18400b834501e6)) (q (w 0x32c0a18347068a 0x2e009801d05d2 0x2c0098c4d0039 0x5c06d8360802f) (w 0x2e0058013003a 0x1fdc00e89bb12f9 0x234183400b8016 0xd140008035001a))) (q (q (w 0xd5c02b8d96802f 0x4a00ec4eb0a82 0xca027c00b002e 0x3444481030082) (w 0x106027800b11c2 0x40c47080970065 0x23840068889004a 0x1041a1804f0016)) (q (w 0xd2005c04f11c2 0x30c0a340338566 0x13e01180548083 0xd202ac00b095e) (w 0x190432586ab006e 0x15e01389a8806f 0xd40068307095e 0x15400580130002)))))))) (q (q (q (q (q (q (w 0x4c00b804e8017 0x94008800a802f 0x344448001006a 0x460278013002e) (w 0x4a00bc4690b59 0x15c183404f818a 0x4402780b5001a 0x4c12b800d8026)) (q (w 0x13e6fd8a8a8023 0x1565138a250db9 0x4c00680c9009d 0xd4000831f0022) (w 0x2e4a027c013001a 0x114027405d9376 0x4600880130016 0x11600981230019))) (q (q (w 0xd40e981f100a9 0x1745c98a3705fa 0xd600980590192 0x1066548a370081) (w 0xd402080010065 0x1c0098045006e 0x2e008800d0016 0x4c00583430019)) (q (w 0xe3404580148017 0x461a4800d82ca 0x111a009c34f12f9 0x2c51381030022) (w 0x2bfc4bb40118462 0x92c2f28118802b 0x1d1c3b2833906e6 0x77c257897d180a)))) (q (q (q (w 0x2c57f80111082 0x18c2008c059002a 0xce42080159ac2 0xd6008800b001a) (w 0xd40a583310041 0x44019800b060e 0x22943b2805a8043 0xa9c68084410e8e)) (q (w 0x25dc48d85c915b6 0x440058007002a 0x1640108231060e 0x1bc519800c802b) (w 0x360058015095e 0x34010c03f1081 0x2cc4bb400d802a 0x25f448587470eca))) (q (q (w 0x3411885811236 0x1640038011095e 0xc1c08d8246801b 0x13346b040118016) (w 0x564bb86310c66 0xe2c1c9816d005d 0xd60aa806c8067 0x5bc1c640378496)) (q (w 0xb041cf803f805e 0xcdc020c0210066 0xa01bc021006e 0x34040994015802a) (w 0xdc1188015007a 0x1640058011095e 0x34c2668028802b 0x25f431886331ac2))))) (q (q (q (q (w 0x8c400a834f0fee 0x3400884af006e 0x104005400d8016 0x169400940158022) (w 0x4400680150042 0x26ec0014013895e 0x5600884af12ee 0x228a01bc4af12f1)) (q (w 0xcc01e829b11a2 0x24644a88039069e 0x25dc00184131406 0x1fcc01b86410ba2) (w 0x44006800b002a 0xe02c801303be 0x3437184af12f9 0xde064807e802b))) (q (q (w 0xeb43a5866f00a1 0x25540148ae309ee 0x25f448e8ad31376 0x1c00a8037095e) (w 0x172400981df0462 0x5600880590006 0x34257843b12f9 0x247427887f6806f)) (q (w 0x1642e481df095e 0x540098003054e 0x1c344394041806e 0x279417b82db0382) (w 0x44020802900ea 0x11603480068083 0x1144be80850fed 0x10400a80110052)))) (q (q (q (w 0x7242c680ba808b 0x255469888a702a2 0x18c401c81831406 0x12bc4be891d0fee) (w 0x540208037008a 0x44006800b000e 0xc153805903be 0x46407b40038026)) (q (w 0x13d404c87630096 0x4c008800b0052 0x1c00180590c82 0x3403a808e801b) (w 0xc1a780030022 0x2b401f81dc8007 0x36001800b0066 0x80a008c00b00a6))) (q (q (w 0x4e0138021199e 0x36400b40158006 0x60c151810d12a6 0x32ac0544017815e) (w 0x1a5434b89b3133a 0xd4c0178071002e 0x30dc48d80f50182 0x8c0f688a504d2)) (q (w 0x1c02c80571262 0x34dc01e8649004e 0x5600a800b0006 0x4400a802712f9) (w 0x8c00840158006 0x4c00840178006 0x37400840138006 0x279408a40218006)))))) (q (q (q (q (w 0x19bc60d402985fa 0x16b411a84570356 0x2ec2f282910c02 0xcec125815519b2) (w 0x1d8c086811301b2 0x24c48d89530d2e 0x240405780050702 0x13ec2e280270f92)) (q (w 0x1b9431340058306 0x1cc0aa8cd905b2 0x144a2833b0496 0x5c0098021001a) (w 0x164003800b002a 0xce0088003004e 0x25144a98dd9096d 0x1ce40f2801c806f))) (q (q (w 0x1a7c3a28781013a 0x246c01b8d290d2e 0x13ec2e2809f1656 0x251401980290306) (w 0x9c009800b000a 0x8402c80030022 0x1c00b800d002a 0x24408a8c14800b)) (q (w 0x31b40a882d7062a 0x440138005114a 0x4e2001c00b0006 0x210451b8be719e6) (w 0x1e1a38030800b 0x122005c5630005 0x333c2c982f900c6 0xc1c420851f03fe)))) (w 0x6c0030206 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,228),(2,136351588876316),(3,105565599539229),(4,119860459208856),(5,101),(6,9150544383359150522393),(7,120960239009888),(12,12953034805),(13,138555109621805),(15,163424709428498568361369796612),(17,12147064856),(18,12013019161),(21,12953034781),(22,9150553451590025674848),(23,12953575568),(26,106115422920873),(29,106114684026908),(33,589328677599179778157496287328),(35,8338892208197959377074),(38,12953485437),(47,9150544380060816842775),(50,8449568168489088360492),(51,106113677393948),(58,117110136283164),(59,16913465409),(60,1031441424804110380),(61,125906229420180),(62,115460868956262),(64,8449568162992670687328),(74,16040452198),(77,106115422896298),(80,10330559517483923038216),(82,16644571189),(85,1031441426817654949),(89,111225787599524400567001129),(91,1135012671293653037),(95,12147957804),(96,190),(104,954846693886672925),(107,14020088513050138386517),(114,1017933926604660917),(117,139103053766684),(118,12483272733),(121,102815276302364),(122,103),(124,16711983206),(125,1117018613817426073),(126,127243943961394303509946423),(141,1581243),(144,842272646120177692),(149,1062946280089681964),(154,1581239),(158,1031440325292490898),(169,130307497500716),(170,12953575611),(175,102266259726381),(181,106398385283835412284178462),(184,121510732496924),(186,121509792972828),(194,13614260135730873016340),(235,12483272827),(238,106114751643692),(244,15369789542),(247,2028404384168011847711556643110916),(256,125906229436460),(264,1031441426414854188),(268,138551351525421),(271,1031440325292630162),(293,1523770),(297,1765436344710070278),(298,1031427131152957484),(304,125906632220716),(319,1657386792527724591),(320,1769972933713297474),(323,8707894637618642337836),(326,100067035119783),(348,16644743292),(372,138550948823105),(387,1474612),(402,69219341984063878125723757),(443,16980418604),(460,179227241136199),(508,124258908299445),(513,8707894643664815759462),(518,12544200348022356516869),(551,114912723607648),(582,128108474212454),(712,1031442525658071142),(713,1031441426146426982),(824,3547417),(829,136354810798145),(862,3547433),(890,3252551),(894,3449161),(895,3481969),(901,1117009817724272789),(907,3449173),(926,3514721),(953,98966919331892),(956,16644325522),(1084,119860459110452),(1101,1117023015085490220),(1110,124258908332215),(1176,16644784332),(1184,139104865722396),(1231,16980574304),(1241,3383607),(1264,124259109585043),(1267,1661896990164615260),(1279,14094344355),(1319,125908712857797),(1320,3763523139640452431888),(1344,1117018613817319570),(1364,1139547061073256666),(1377,11437512782895236112425),(1411,117110136520857),(1429,279803768724151291762180300820),(1502,99136086609449551411879961),(1508,34155733455309677091069977),(1614,14020088513050473832525),(1616,10330613560679854186504),(1623,12148170810),(1634,37783433354953238614933524),(1635,124259512262803),(1638,106390084321065884673318929),(1639,16644481203),(1640,27808430166968156451012616),(1641,100617461989524),(1646,125906229297196),(1703,292170473846215003929512673288),(1789,12550840468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1bd40c4872f02d5 0x189a008c39914a2 0xc16c82fb0156 0x1ec03c87788027) (w 0x5e0018075002b 0x1d400b80130035 0x3b2009c00303d2 0xa00bc00304aa)) (q (w 0x27c00b4015802a 0x8042c9891b1656 0xd3c00184fb0306 0x1c2c032807c802f) (w 0x560018201002a 0x278200ecccf05f5 0x7a400e8a81199e 0x2540af401d8006))) (q (q (w 0xb6c102804303a2 0x27c3858d4f03f2 0xb443168015003a 0xb4125803912a6) (w 0x17c040811b1236 0x229408181e9002e 0xc1c009800312ee 0x844004400d801a)) (q (w 0x189c23384650ee6 0x7a443780b7004a 0xbf2009c0030206 0x56001820100ea) (w 0x1d400a8dfb0431 0xc1308006802b 0x340098015069e 0x3374001400792fa)))) (q (q (q (w 0x2c1c19c8cae801b 0x1c3fa80cd001a 0x22b2003c97d060e 0x4d4003400d88ca) (w 0x1dcc10888788027 0xb7c006862708ce 0x21bc174800303d2 0x21bc1a280070026)) (q (w 0xa006c8890026 0x54c00140158afa 0x762bd8002802f 0xa010caa90005) (w 0x293c001402584aa 0xa633d8002804f 0xa016c21f0005 0x123400140318b22))) (q (q (w 0xde0f480028067 0xa01ec0f90005 0xddc001403f850e 0x10e20180028083) (w 0x7ba022c13d0005 0xc94001400b8016 0x12e44d80028093 0xa027c2010005)) (q (w 0x119c016400381f6 0xdc03a83f905fa 0x2400b8014805b 0xa446f4009804e) (w 0x5e01b80e4802b 0x22013c0cd19a5 0x260278027009e 0x5c00483430059))))) (q (q (q (q (w 0x4c00a803711c2 0x1e01e8007001a 0x190400380a50032 0x4d405240078572) (w 0x1e01e80068013 0x25f2006c3490081 0x3b40024013809a 0x25f41188013006a)) (q (w 0x5e0908024800b 0x6605985cd13cd 0x34466280f303ad 0xbec663809f0ef2) (w 0x333c2de804b074e 0xdc019803f003a 0x13c05f8007128a 0x2b0c6668252803b))) (q (q (w 0x55c4d987390502 0x1be437e860f08b6 0x4ac1f58cd103ba 0x17040248043074e) (w 0xdc06b8c9d0b7a 0xe402784f5000e 0x3f2012c63f0882 0x2c00881bf08b2)) (q (w 0x7c024823b04fe 0xfac2068ccd074e 0x1cf465080a1177a 0x1af437e87170dfe) (w 0x1e143c387890ce2 0x92c31f80250f16 0xe45e48441002e 0x8c4bb801d1236)))) (q (q (q (w 0x229448087c9006e 0x2104003894509ea 0xa34018400b85d6 0xdc0aa809b008e) (w 0x2c667801b000e 0x46002801312fa 0x2cc2e6809f0309 0x11c2358977008a)) (q (w 0xdc16c81550c4e 0x92c003894509ea 0x246c4bb80190c7e 0x2104009800b0022) (w 0x25144be84f5000a 0x164be8015000e 0x2e00289410c9d 0x2c01080eb0c95))) (q (q (w 0x14183800d000a 0x331c4ff87788017 0x1924325802109be 0x16002800b006e) (w 0x24c2005c1751261 0x14060802f089e 0xea006c005001e 0x304007802f010e)) (q (w 0x32007c06702e2 0x2c002800f00ce 0x25f2005c005001e 0x237a005c00b0056) (w 0x144cf800b00ee 0xc1a005c135000b 0x1fd2004c0050012 0x2c46f80010006)))))) (w 0x2416b8007128a 0x7a803d000a 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h63 h64 h66 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u37 Z1879 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4028,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),(R (R Z2143 u44 44) u58 58),Z3386⟩,⟨⟨Z545,(R Z4097 u60 60),Z545,Z545⟩,Z1358,Z2356,Z3658⟩,⟨⟨Z770,(R Z4167 u63 63),Z770,Z770⟩,Z1604,Z2594,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3979 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z441,Z4045,Z441,Z441⟩,Z1189,(R Z2193 u44 44),Z3463⟩,⟨⟨(R Z595 u92 92),Z4114,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1495 u94 94) u125 125),Z2376,Z3718⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3907⟩⟩,⟨⟨⟨Z184,(R Z3996 u60 60),Z184,Z184⟩,Z1000,Z2028,Z3158⟩,⟨⟨Z469,(R Z4061 u120 120),Z469,Z469⟩,Z1225,Z2256,Z3545⟩,⟨⟨Z679,Z4135,Z679,Z679⟩,(R u30 Z1513 30),(R (R Z2461 u44 44) u64 64),Z3764⟩,⟨(R u1 Z823 1),Z1752,Z2755,Z3928⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 Z1091 30),(R u57 Z2080 57),Z3322⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,(R u121 Z1276 121),(R u101 Z2311 101),Z3615⟩,⟨⟨(R u7 Z723 7),Z4151,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1581,(R Z2537 u117 117),Z3826⟩,⟨Z878,Z1819,(R (R Z2802 u117 117) u120 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R u101 Z1891 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z386,Z4032,Z386,Z386⟩,(R u71 Z1163 71),Z2156,Z3405⟩,⟨⟨Z557,(R Z4101 u63 63),Z557,Z557⟩,(R Z1364 u28 28),Z2362,Z3670⟩,⟨Z776,(R (R Z1653 u92 92) u94 94),(R Z2618 u52 52),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,Z1957,(R u57 Z3013 57)⟩,⟨⟨Z450,(R Z4049 u63 63),Z450,Z450⟩,Z1197,Z2205,Z3488⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,(R u30 Z1501 30),Z2381,Z3724⟩,⟨Z801,Z1723,Z2677,Z3912⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4000,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1020 u92 92),Z2033,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z478,Z4065,Z478,Z478⟩,(R u57 Z1239 57),Z2260,Z3569⟩,⟨⟨Z689,(R Z4139 u63 63),Z689,Z689⟩,(R u30 Z1517 30),(R (R Z2485 u111 111) u128 128),Z3780⟩,⟨(R u65 Z847 65),(R Z1762 u66 66),Z2766,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4016 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R u121 Z2102 121),Z3331⟩,⟨⟨Z515,Z4083,Z515,Z515⟩,Z1282,Z2330,Z3619⟩,⟨⟨(R u71 Z736 71),(R Z4155 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1585,(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z883,(R (R Z1843 u44 44) u52 52),Z2810,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3971,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,(R u37 Z1906 37),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z415 65),Z4037,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1171 71),(R Z2167 u122 122),Z3424⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4106,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1388 u92 92),Z2368,Z3696⟩,⟨Z782,(R (R Z1657 u92 92) u128 128),Z2626,Z3897⟩⟩,⟨⟨⟨Z157,Z3988,Z157,Z157⟩,Z970,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z454,Z4053,Z454,Z454⟩,Z1202,(R (R Z2221 u111 111) u123 123),Z3506⟩,⟨⟨Z631,(R Z4127 u60 60),Z631,Z631⟩,(R u30 Z1505 30),(R Z2406 u63 63),Z3754⟩,⟨Z806,Z1728,Z2688,Z3919⟩⟩,⟨⟨⟨Z293,Z4004,Z293,Z293⟩,(R Z1044 u5 5),Z2055,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z488 u66 66),Z4069,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u57 Z1248 57),Z2266,Z3577⟩,⟨⟨(R Z702 u94 94),(R Z4143 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1525 30),(R u57 Z2490 57),Z3786⟩,⟨Z859,Z1787,Z2771,(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z334,Z4020,Z334,Z334⟩,(R Z1123 u94 94),Z2117,Z3339⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R (R Z1312 u28 28) u58 58),Z2336,Z3641⟩,⟨⟨(R u71 Z748 71),(R Z4159 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1590,Z2571,Z3835⟩,⟨Z891,Z1858,(R (R Z2853 u117 117) u120 120),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z945,(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z424 65),Z4041,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,Z2187,Z3434⟩,⟨⟨Z583,(R Z4110 u120 120),Z583,Z583⟩,(R (R Z1392 u92 92) u123 123),Z2372,Z3712⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2639,Z3902⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,(R (R Z992 u28 28) u52 52),Z2011,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,Z1213,Z2252,Z3512⟩,⟨⟨(R Z651 u69 69),(R Z4131 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1509 30),Z2439,Z3760⟩,⟨Z810,Z1735,(R u37 Z2703 37),Z3924⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4008,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1072 u69 69) u117 117),(R u57 Z2067 57),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,(R u121 Z1268 121),Z2271,Z3609⟩,⟨⟨(R u7 Z710 7),Z4147,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1564,(R u57 Z2503 57),Z3801⟩,⟨Z871,Z1813,Z2798,Z3941⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4024,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1128 u94 94),(R (R Z2138 u44 44) u58 58),Z3359⟩,⟨⟨Z540,Z4092,Z540,Z540⟩,(R (R Z1338 u92 92) u122 122),Z2343,Z3652⟩,⟨⟨Z764,(R Z4163 u120 120),Z764,Z764⟩,Z1595,(R Z2589 u122 122),Z3861⟩,⟨Z899,Z1868,Z2863,(R Z3959 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z913 u66 66),(R u37 Z1880 37),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z368 71),Z4029,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2145,Z3388⟩,⟨⟨Z546,(R Z4098 u60 60),Z546,Z546⟩,Z1359,Z2358,Z3660⟩,⟨Z771,Z1605,Z2613,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z956,(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨Z443,(R Z4046 u120 120),Z443,Z443⟩,Z1191,(R Z2194 u44 44),Z3469⟩,⟨⟨(R Z596 u92 92),Z4115,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1496 u94 94) u125 125),Z2377,Z3719⟩,⟨Z798,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3908⟩⟩,⟨⟨⟨Z186,Z3997,Z186,Z186⟩,(R Z1017 u92 92),Z2029,(R u30 Z3167 30)⟩,⟨⟨Z472,(R Z4062 u60 60),Z472,Z472⟩,(R Z1231 u120 120),Z2257,Z3563⟩,⟨⟨Z680,(R Z4136 u120 120),Z680,Z680⟩,(R u30 Z1514 30),Z2474,Z3775⟩,⟨(R u65 Z840 65),Z1755,Z2758,Z3930⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4013 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,(R u121 Z2093 121),Z3325⟩,⟨⟨Z503,(R Z4078 u63 63),Z503,Z503⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3616⟩,⟨⟨(R u7 Z725 7),(R Z4152 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1582,Z2541,Z3827⟩,⟨Z879,Z1822,(R (R Z2803 u117 117) u120 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3968,(R u65 Z33 65),(R u65 Z33 65)⟩,Z922,(R u101 Z1898 101),(R u57 Z2919 57)⟩,⟨⟨Z387,(R Z4033 u63 63),Z387,Z387⟩,(R u71 Z1165 71),Z2158,Z3408⟩,⟨⟨(R Z568 u44 44),(R Z4102 u63 63),(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1365 u28 28),Z2365,Z3689⟩,⟨Z777,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2619 u52 52),Z3879⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,Z966,(R u37 (R u7 Z1962 7) 37),(R u57 Z3014 57)⟩,⟨⟨Z451,Z4050,Z451,Z451⟩,Z1199,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨⟨Z602,(R Z4124 u120 120),Z602,Z602⟩,(R u30 Z1502 30),Z2383,Z3750⟩,⟨Z802,Z1724,Z2681,Z3913⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4001,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1021 u92 92),Z2035,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,(R u57 Z1242 57),Z2261,Z3570⟩,⟨⟨Z696,Z4140,Z696,Z696⟩,(R u30 Z1518 30),(R (R Z2486 u111 111) u128 128),Z3782⟩,⟨(R u65 Z849 65),(R Z1763 u66 66),Z2767,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4017,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1112,(R u121 Z2106 121),Z3333⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,Z1288,Z2332,Z3620⟩,⟨⟨(R u71 Z739 71),Z4156,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1586,(R (R Z2565 u52 52) u58 58),Z3831⟩,⟨Z884,(R (R Z1844 u44 44) u52 52),Z2813,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),Z4038,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1172 71),(R Z2168 u122 122),Z3427⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4107,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1389 u92 92) u123 123),Z2369,Z3707⟩,⟨Z787,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2627,Z3898⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,Z973,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,Z1205,(R (R Z2222 u111 111) u123 123),Z3508⟩,⟨⟨Z635,Z4128,Z635,Z635⟩,(R u30 Z1506 30),(R Z2408 u63 63),Z3756⟩,⟨Z807,Z1729,Z2693,Z3920⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4005,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1050,(R Z2058 u120 120),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z489,Z4070,Z489,Z489⟩,(R u57 Z1250 57),Z2267,Z3578⟩,⟨⟨(R Z703 u94 94),(R Z4144 u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1553,(R u57 Z2493 57),Z3789⟩,⟨Z864,Z1788,Z2777,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4021,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1124 u94 94),Z2122,Z3351⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,Z1322,Z2340,Z3644⟩,⟨⟨(R Z754 u111 111),Z4160,(R Z754 u111 111),(R Z754 u111 111)⟩,Z1591,Z2580,Z3837⟩,⟨Z892,Z1865,(R (R Z2855 u117 117) u120 120),(R Z3956 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3976 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z431 65),Z4042,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1182,Z2188,Z3436⟩,⟨⟨Z585,(R Z4111 u60 60),Z585,Z585⟩,(R Z1393 u123 123),Z2373,Z3713⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123),Z3903⟩⟩,⟨⟨⟨Z162,Z3993,Z162,Z162⟩,(R (R Z994 u28 28) u52 52),Z2022,(R u57 Z3110 57)⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,Z1219,Z2253,Z3514⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,(R u30 Z1510 30),(R (R Z2456 u44 44) u64 64),Z3761⟩,⟨Z811,Z1737,Z2722,Z3925⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4009,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1073 u69 69) u117 117),(R u57 Z2070 57),Z3317⟩,⟨⟨Z496,Z4074,Z496,Z496⟩,(R u121 Z1270 121),Z2276,Z3610⟩,⟨⟨(R u7 Z713 7),Z4148,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1565,(R u121 Z2516 121),Z3811⟩,⟨Z873,Z1814,Z2799,Z3942⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4025,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1135 7),(R (R Z2140 u44 44) u58 58),Z3382⟩,⟨⟨Z541,Z4094,Z541,Z541⟩,(R (R Z1339 u94 94) u122 122),Z2345,Z3653⟩,⟨⟨Z765,(R (R Z4164 u63 63) u120 120),Z765,Z765⟩,Z1597,(R Z2591 u122 122),Z3866⟩,⟨Z901,Z1869,Z2869,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4030 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),Z2152,Z3390⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,(R Z1362 u28 28),Z2359,Z3663⟩,⟨Z774,Z1606,(R Z2615 u52 52),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3981,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u101 Z1940 101),(R u121 Z2944 121)⟩,⟨⟨Z444,(R Z4047 u60 60),Z444,Z444⟩,Z1193,(R Z2195 u44 44),Z3471⟩,⟨⟨(R Z597 u92 92),Z4116,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1497 u94 94) u125 125),Z2378,Z3721⟩,⟨Z799,(R u101 (R u65 Z1704 65) 101),Z2675,Z3909⟩⟩,⟨⟨⟨Z187,(R Z3998 u63 63),Z187,Z187⟩,(R Z1018 u92 92),Z2030,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z473,Z4063,Z473,Z473⟩,(R Z1233 u120 120),Z2258,Z3564⟩,⟨⟨Z683,(R Z4137 u60 60),Z683,Z683⟩,(R u30 Z1515 30),(R (R Z2482 u111 111) u128 128),Z3776⟩,⟨(R u65 Z843 65),(R Z1760 u66 66),Z2764,(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4014 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1106,(R u121 Z2096 121),Z3327⟩,⟨⟨Z509,Z4079,Z509,Z509⟩,(R u121 Z1279 121),(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨⟨Z728,Z4153,Z728,Z728⟩,Z1583,Z2560,Z3828⟩,⟨Z880,(R (R Z1839 u44 44) u52 52),Z2806,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3969,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z924,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z389 1),Z4034,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),(R Z2164 u122 122),Z3410⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4103,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1366 u28 28),Z2366,Z3690⟩,⟨Z778,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2621,Z3881⟩⟩,⟨⟨⟨Z155,Z3986,Z155,Z155⟩,Z968,(R u37 (R u7 Z1971 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z452,Z4051,Z452,Z452⟩,Z1200,(R (R Z2219 u111 111) u123 123),Z3501⟩,⟨⟨Z605,(R Z4125 u120 120),Z605,Z605⟩,(R u30 Z1503 30),Z2389,Z3752⟩,⟨Z803,Z1726,Z2682,Z3914⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4002,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1022 u92 92),Z2048,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z482,Z4067,Z482,Z482⟩,(R u57 Z1244 57),Z2263,Z3572⟩,⟨⟨(R Z699 u94 94),Z4141,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1519 30),(R Z2487 u128 128),Z3783⟩,⟨(R u65 Z851 65),Z1765,Z2768,Z3935⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1114,(R u121 Z2109 121),Z3335⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,(R u30 Z1293 30),Z2333,Z3632⟩,⟨⟨(R u71 Z742 71),(R Z4157 u63 63),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1588,(R (R Z2567 u52 52) u58 58),Z3832⟩,⟨Z885,Z1846,(R Z2832 u63 63),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3973,(R u1 Z44 1),(R u1 Z44 1)⟩,Z938,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z421 65),Z4039,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1174 71),(R Z2169 u122 122),Z3432⟩,⟨⟨Z573,Z4108,Z573,Z573⟩,(R (R Z1390 u92 92) u123 123),Z2370,Z3708⟩,⟨Z788,Z1659,Z2632,Z3900⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,Z982,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z456,Z4055,Z456,Z456⟩,Z1209,Z2250,Z3509⟩,⟨⟨Z644,Z4129,Z644,Z644⟩,(R u30 Z1507 30),Z2435,Z3758⟩,⟨Z808,Z1732,(R Z2696 u120 120),Z3922⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4006,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R Z2061 u120 120),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z490 u66 66),Z4071,(R Z490 u66 66),(R Z490 u66 66)⟩,(R u57 Z1251 57),Z2268,Z3579⟩,⟨⟨(R Z704 u94 94),Z4145,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1554,(R u57 Z2497 57),Z3791⟩,⟨Z866,Z1791,Z2796,Z3939⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4022,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1126 u94 94),Z2126,Z3352⟩,⟨⟨Z535,Z4090,Z535,Z535⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2341,Z3645⟩,⟨⟨Z758,(R Z4161 u63 63),Z758,Z758⟩,Z1592,Z2583,Z3841⟩,⟨Z895,Z1866,(R (R Z2856 u117 117) u120 120),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3977 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z436,Z4043,Z436,Z436⟩,Z1186,Z2189,Z3437⟩,⟨⟨(R Z593 u92 92),Z4112,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1447,Z2374,Z3715⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123),Z3904⟩⟩,⟨⟨⟨Z163,Z3994,Z163,Z163⟩,(R (R Z995 u28 28) u52 52),Z2023,(R u57 Z3111 57)⟩,⟨⟨Z465,Z4059,Z465,Z465⟩,Z1220,Z2254,Z3515⟩,⟨⟨(R u30 Z664 30),Z4133,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1511 30),(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨(R u1 Z814 1),Z1749,Z2753,Z3926⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1075 u69 69) u117 117),(R u57 Z2074 57),Z3319⟩,⟨⟨Z497,(R Z4075 u120 120),Z497,Z497⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3613⟩,⟨⟨(R u7 Z714 7),(R Z4149 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1577 u63 63),(R u121 Z2523 121),Z3820⟩,⟨Z875,Z1817,(R (R Z2800 u117 117) u120 120),Z3943⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4026,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),(R (R Z2141 u44 44) u58 58),Z3384⟩,⟨⟨Z543,(R Z4095 u120 120),Z543,Z543⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2346,Z3654⟩,⟨⟨Z768,(R Z4165 u60 60),Z768,Z768⟩,Z1598,(R Z2592 u122 122),Z3868⟩,⟨Z903,Z1870,Z2875,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,(R u101 Z1890 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4031 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),Z2154,Z3401⟩,⟨⟨Z551,Z4100,Z551,Z551⟩,(R Z1363 u28 28),Z2361,Z3665⟩,⟨Z775,(R (R Z1631 u28 28) u64 64),(R Z2616 u52 52),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u101 Z1941 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z447,Z4048,Z447,Z447⟩,Z1195,Z2200,Z3475⟩,⟨⟨(R Z598 u92 92),Z4118,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1498 u94 94) u125 125),Z2379,Z3722⟩,⟨Z800,Z1712,Z2676,Z3910⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3999,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1019,Z2031,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z476,(R Z4064 u63 63),Z476,Z476⟩,Z1235,Z2259,Z3568⟩,⟨⟨Z685,Z4138,Z685,Z685⟩,(R u30 Z1516 30),(R (R Z2484 u111 111) u128 128),Z3778⟩,⟨(R u65 Z845 65),(R Z1761 u66 66),Z2765,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4015,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1108,(R u121 Z2100 121),Z3328⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,(R u121 Z1280 121),Z2329,Z3618⟩,⟨⟨(R u71 Z733 71),(R Z4154 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1584,(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨Z882,(R (R Z1842 u44 44) u52 52),Z2807,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3970,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,Z1905,(R u57 Z2921 57)⟩,⟨⟨Z410,Z4035,Z410,Z410⟩,(R u71 Z1169 71),(R Z2166 u122 122),Z3413⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4105,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1379,Z2367,Z3691⟩,⟨Z780,(R (R Z1656 u94 94) u128 128),Z2624,Z3896⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,Z969,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z453,Z4052,Z453,Z453⟩,Z1201,(R Z2220 u123 123),Z3505⟩,⟨⟨Z628,(R Z4126 u60 60),Z628,Z628⟩,(R u30 Z1504 30),Z2395,Z3753⟩,⟨Z804,Z1727,Z2687,Z3916⟩⟩,⟨⟨⟨Z287,Z4003,Z287,Z287⟩,Z1023,Z2052,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z485,Z4068,Z485,Z485⟩,(R u57 Z1245 57),Z2265,Z3574⟩,⟨⟨(R Z701 u94 94),Z4142,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1520 30),Z2488,Z3784⟩,⟨(R u65 Z856 65),Z1773,Z2770,Z3936⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4019,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1115,Z2112,Z3337⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,(R u30 Z1305 30),Z2335,Z3635⟩,⟨⟨(R u71 Z745 71),(R Z4158 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1589,Z2568,Z3833⟩,⟨Z889,Z1852,Z2850,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3974,(R u1 Z45 1),(R u1 Z45 1)⟩,Z940,(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z422 65),Z4040,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1175 71),Z2170,Z3433⟩,⟨⟨Z576,Z4109,Z576,Z576⟩,(R (R Z1391 u92 92) u123 123),Z2371,Z3710⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),Z2633,Z3901⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,(R Z991 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z458,Z4056,Z458,Z458⟩,Z1210,Z2251,Z3510⟩,⟨⟨(R Z647 u69 69),(R Z4130 u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1508 30),Z2437,Z3759⟩,⟨Z809,Z1734,(R Z2699 u120 120),Z3923⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4007,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,Z2064,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z491 u66 66),Z4072,(R Z491 u66 66),(R Z491 u66 66)⟩,(R u121 Z1265 121),Z2269,Z3601⟩,⟨⟨Z705,(R Z4146 u63 63),Z705,Z705⟩,Z1559,(R u57 Z2499 57),Z3792⟩,⟨Z868,Z1799,Z2797,Z3940⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4023,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),Z2135,Z3353⟩,⟨⟨Z538,Z4091,Z538,Z538⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2342,Z3651⟩,⟨⟨Z762,(R (R Z4162 u60 60) u120 120),Z762,Z762⟩,Z1594,(R Z2588 u122 122),Z3854⟩,⟨Z897,Z1867,Z2862,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z440,Z4044,Z440,Z440⟩,Z1187,(R Z2191 u44 44),Z3439⟩,⟨⟨Z594,(R Z4113 u63 63),Z594,Z594⟩,Z1484,Z2375,Z3716⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z3906⟩⟩,⟨⟨⟨Z164,(R Z3995 u120 120),Z164,Z164⟩,(R (R Z996 u28 28) u52 52),Z2025,(R u57 Z3112 57)⟩,⟨⟨Z467,Z4060,Z467,Z467⟩,Z1222,Z2255,Z3524⟩,⟨⟨(R u30 Z671 30),Z4134,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1512 30),(R (R Z2460 u44 44) u64 64),Z3763⟩,⟨(R u1 Z821 1),Z1750,Z2754,Z3927⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1076,(R u57 Z2076 57),Z3321⟩,⟨⟨Z499,(R Z4076 u60 60),Z499,Z499⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3614⟩,⟨⟨(R u7 Z722 7),(R Z4150 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1580,(R u121 Z2529 121),Z3823⟩,⟨Z877,Z1818,(R (R Z2801 u117 117) u120 120),Z3944⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4027,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),(R Z2142 u58 58),Z3385⟩,⟨⟨Z544,(R Z4096 u120 120),Z544,Z544⟩,Z1341,Z2348,Z3656⟩,⟨⟨Z769,(R (R Z4166 u60 60) u63 63),Z769,Z769⟩,Z1600,(R Z2593 u122 122),Z3873⟩,⟨Z905,(R u37 Z1873 37),(R (R Z2880 u52 52) u64 64),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
