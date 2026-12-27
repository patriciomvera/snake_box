import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201137176) (lf 155653) (lf 155653)) (lf 6644097059) (lf 954875284410613892) (lf 16980484331)) (node (node (lf 918820095555379332) (lf 13893009460) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390243469) (lf 62127843385361) (lf 8523833435)) (node (node (lf 30238650343447) (lf 14362992726) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 6376087579) (lf 3326223)) (node (lf 6375612447) (lf 4362592287) (lf 140202833862815) (lf 3318163))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 16040943791)) (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 6715326495144419672198) (lf 139652204838996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 531458844581576742) (lf 68725718605909) (lf 3277089)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 123710025212121) (lf 3342703))) (node (node (node (lf 319495) (lf 1597480) (lf 319495) (lf 319495)) (lf 12282290339) (lf 7315497029) (lf 974899)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 35737416622121) (lf 121510599237829) (lf 9445881521099734106334)) (node (lf 119309428007049) (lf 105565532897460) (lf 123709890977949) (lf 3244349)) (node (lf 53330676293649) (lf 106115691389089) (lf 15906414757) (lf 12885426183))) (node (node (node (lf 84122371432581) (lf 11543314476) (lf 84122371432581) (lf 84122371432581)) (lf 96218878664867) (lf 663631) (lf 8121147447)) (node (node (lf 46731190509587) (lf 16912449603) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 8191327264458147414166) (lf 3195139)) (node (lf 119857371898002) (lf 1024045) (lf 9298154428528259072156) (lf 3244363)) (node (lf 123708011454621) (lf 581699) (lf 16040960235) (lf 917511)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 963883583311200390) (lf 16980484269)) (node (node (lf 385041) (lf 12080513076) (lf 385041) (lf 385041)) (lf 792728653582860428) (lf 123709085556881) (lf 17114833147)) (node (node (lf 47832447049751) (lf 1695856) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 16846135515) (lf 3211543)) (node (lf 6375596055) (lf 69823350956079) (lf 8265145767599913156766) (lf 3260771))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 1925325) (lf 62129856946257)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 12819243183) (lf 1744981) (lf 140754468831452)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 105015777091751) (lf 53332555767837) (lf 3309861)) (node (lf 35736342749209) (lf 140200551833759) (lf 141302345441441) (lf 10200743943))) (node (node (node (lf 1368199) (lf 14227767336) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 14027432133) (lf 679987)) (node (node (lf 1543675923) (lf 1597519) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 120960574963908) (lf 9445881518900173848766)) (node (lf 972878684850667656) (lf 516147) (lf 123709890928845) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 106115288670369) (lf 1630375) (lf 1597575))) (node (node (node (lf 42334217707533) (lf 117659287601196) (lf 42334217707533) (lf 42334217707533)) (lf 128654538801323) (lf 1712335) (lf 2089207)) (node (node (lf 46731190542357) (lf 647240) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 9076798001593970114710) (lf 3260675)) (node (lf 6241361941) (lf 8389140533) (lf 53332690034719) (lf 3178833)) (node (lf 123708011454609) (lf 1630403) (lf 1126030764565946538) (lf 16912449543)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (lf 12013887651) (lf 43985364631620) (lf 1957999)) (node (node (lf 9961593105864873607174) (lf 105565330604086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693858444) (lf 5839167571) (lf 17114816731)) (node (node (lf 100615582834835) (lf 16913129596) (lf 100615582834835) (lf 100615582834835)) (lf 101167217918116) (lf 14967070875) (lf 3162395)) (node (lf 12819112095) (lf 8523341879) (lf 53332690051153) (lf 3260781))) (node (node (node (lf 13221568645) (lf 10469965852) (lf 13221568645) (lf 13221568645)) (lf 810742502000967812) (lf 1925315) (lf 62129789829200)) (node (node (lf 5436088337) (lf 12885549120) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 51132995510293) (lf 572024230805094494)) (node (node (lf 18143619751945) (lf 138553498501216) (lf 18143619751945) (lf 18143619751945)) (lf 9076653869361651925142) (lf 68725718556749) (lf 3309863)) (node (lf 35736342732825) (lf 1144019871287591070) (lf 9445746397716005126304) (lf 327687))) (node (node (node (lf 40133852209157) (lf 983080) (lf 40133852209157) (lf 40133852209157)) (lf 26391030841352) (lf 14832738501) (lf 2023603)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 62125695672337) (lf 531476438915366982) (lf 141304358772929)) (node (lf 1946378259) (lf 532533) (lf 123709890863261) (lf 3342661)) (node (lf 106113677910169) (lf 869299194036617376) (lf 7315742819) (lf 1105999))) (node (node (node (lf 86321394720901) (lf 138550008840236) (lf 86321394720901) (lf 86321394720901)) (lf 3020251173) (lf 1712209) (lf 2023607)) (node (node (lf 46731190509573) (lf 15033172040) (lf 46731190509573) (lf 46731190509573)) (lf 3557187603) (lf 123709622493337) (lf 3350935)) (node (lf 120957017759898) (lf 3557138461) (lf 69825364451415) (lf 3178845)) (node (lf 8265006124671624741008) (lf 46734143692805) (lf 68726792478765) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 29139809902627) (lf 745549) (lf 69826438324271)) (node (node (lf 1695889) (lf 12214460470) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 5839151123) (lf 141304224768237)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 12349513892) (lf 1810525) (lf 3326235)) (node (lf 14966579355) (lf 69823216672799) (lf 53332622934096) (lf 3211631))) (node (node (node (lf 882795696314450053) (lf 12080021544) (lf 882795696314450053) (lf 882795696314450053)) (lf 30239724216359) (lf 5436448837) (lf 62129655382064)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (lf 8781505959783715651750) (lf 414377900465750036) (lf 572022031244836926)) (node (node (lf 17593863929864) (lf 17046683760) (lf 17593863929864) (lf 17593863929864)) (lf 106115288719541) (lf 105181121531399715726917660) (lf 3178801)) (node (lf 53330676293661) (lf 4362592289) (lf 1594332548849745954) (lf 12080021511))) (node (node (node (lf 40134926016521) (lf 100067101294636) (lf 40134926016521) (lf 40134926016521)) (lf 7181017131) (lf 14832738445) (lf 137455463973042)) (node (node (lf 945853788618670227) (lf 917571) (lf 945853788618670227) (lf 945853788618670227)) (lf 62126769446929) (lf 119311441748167) (lf 141304291655872)) (node (lf 87421711769747) (lf 434221) (lf 139103053717661) (lf 3293511)) (node (lf 106113677893785) (lf 9445602264933327044768) (lf 8255299691) (lf 14362001415))) (node (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (lf 7315234853) (lf 53331750395921) (lf 8389615723)) (node (node (lf 1237015) (lf 17046683720) (lf 1237015) (lf 1237015)) (lf 417827) (lf 123159866671256) (lf 3211535)) (node (lf 1302559) (lf 11658900736126092673052) (lf 105785658223678075989245982) (lf 3162463)) (node (lf 2885984291) (lf 14295867589) (lf 68726792233005) (lf 100065759117336))))) (node (node (node (node (node (lf 286725) (lf 10201194520) (lf 286725) (lf 286725)) (lf 6644129827) (lf 1630279) (lf 15906726061)) (node (node (lf 918828891648401540) (lf 116560312827956) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577765) (lf 62128917192721) (lf 1040507)) (node (node (lf 47830836387863) (lf 15033172047) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 4501428942933745877018) (lf 3227925)) (node (lf 2080595991) (lf 8523358271) (lf 140202699612375) (lf 3342687))) (node (node (node (lf 2483101701) (lf 10469572636) (lf 2483101701) (lf 2483101701)) (lf 99517413499043) (lf 1695949) (lf 140203773485231)) (node (node (lf 1695919) (lf 12214730806) (lf 1695919) (lf 1695919)) (lf 4058562945784431853606) (lf 14430134419) (lf 140754468946156)) (node (node (lf 7895918115861830975622) (lf 123159664394326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 531458844581576726) (lf 51133398294557) (lf 3326241)) (node (lf 1318945) (lf 140200686117039) (lf 141302345490649) (lf 3252619))) (node (node (node (lf 581639) (lf 589864) (lf 581639) (lf 581639)) (lf 12282355879) (lf 5167947789) (lf 1007699)) (node (node (lf 14027071633) (lf 589891) (lf 14027071633) (lf 14027071633)) (lf 62125695688745) (lf 990910679573217476) (lf 9445881521099734106302)) (node (lf 828750302635278472) (lf 101717040857240) (lf 139103053766869) (lf 3309885)) (node (lf 87045020344130017658339344) (lf 141300197744825) (lf 15839297700) (lf 12886007872))) (node (node (node (lf 79174032212100) (lf 11543371820) (lf 79174032212100) (lf 79174032212100)) (lf 129204361732267) (lf 647239) (lf 8523800663)) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 9076798002144061571222) (lf 3219847)) (node (lf 1286173) (lf 1024029) (lf 1826911) (lf 3260747)) (node (lf 106113677861009) (lf 680003) (lf 15906726059) (lf 1106032)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 12013838499) (lf 44535120453701) (lf 15906480301)) (node (node (lf 253959) (lf 12080578612) (lf 253959) (lf 253959)) (lf 1062946280693907620) (lf 114912791199888) (lf 16980599019)) (node (node (lf 84022336846697872777953286) (lf 983119) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557072917) (lf 14832853147) (lf 3227927)) (node (lf 6375858207) (lf 69823350956063) (lf 9371954918371161129118) (lf 3309923))) (node (node (node (lf 2508919334607006007301) (lf 117658213859356) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12148121765) (lf 1794255) (lf 62129856946225)) (node (node (lf 3288473609) (lf 12885450816) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 51132995625029) (lf 2089087)) (node (node (lf 18143619768341) (lf 139652339056726) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 68725987057741) (lf 3326245)) (node (lf 53328528793625) (lf 864796144030826654) (lf 9445746397716005191888) (lf 10201653272))) (node (node (node (lf 1630343) (lf 14362001448) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 14832771277) (lf 549504032302579762)) (node (node (lf 1812127763) (lf 1695939) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 120960776315076) (lf 9408965512754617893054)) (node (lf 7969822190145161576584) (lf 516139) (lf 139103322218709) (lf 3178821)) (node (lf 88521357631641) (lf 141300197695665) (lf 135255903748262) (lf 589831))) (node (node (node (lf 24740957888517) (lf 123156845821996) (lf 24740957888517) (lf 24740957888517)) (lf 128654538793122) (lf 1695943) (lf 17114783959)) (node (node (lf 29138736029701) (lf 1695816) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 123709622509781) (lf 3285391)) (node (lf 121506572230797) (lf 4362444829) (lf 69825498701911) (lf 3211601)) (node (lf 8264866511433774596240) (lf 1728707) (lf 1941613) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 801734203301724323) (lf 40136872591368) (lf 69826572574827)) (node (node (lf 1187975) (lf 12214362166) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 6107603027) (lf 2072701)) (node (node (lf 118207768879251) (lf 17046683727) (lf 118207768879251) (lf 118207768879251)) (lf 12349513906) (lf 14698569883) (lf 3195163)) (node (lf 14966595743) (lf 8523341871) (lf 53332690051105) (lf 3309933))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1925339) (lf 62129789829168)) (node (node (lf 5436219409) (lf 13893107776) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 50583239802948) (lf 572024230805094462)) (node (node (lf 17593863946260) (lf 139653010145376) (lf 17593863946260) (lf 17593863946260)) (lf 9076626847213796245654) (lf 51132995575837) (lf 3195179)) (node (lf 53328528777241) (lf 1144019320927797406) (lf 9445746397715736690848) (lf 1105960))) (node (node (node (lf 40134925950981) (lf 16912449576) (lf 40134925950981) (lf 40134925950981)) (lf 26391030824968) (lf 15906480325) (lf 2056403)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 531476438915366934) (lf 141304224555201)) (node (lf 6107144219) (lf 532525) (lf 139103322218653) (lf 3211591)) (node (lf 123705863954585) (lf 1153027620231119024) (lf 8255283307) (lf 1695879))) (node (node (node (lf 95118293082253) (lf 139649520484396) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 53331750395977) (lf 16577650871)) (node (node (lf 46732801187861) (lf 917576) (lf 46732801187861) (lf 46732801187861)) (lf 450611) (lf 123159866687700) (lf 3178761)) (node (lf 990879889489084556) (lf 8389042221) (lf 69825364451359) (lf 3195229)) (node (lf 8265006124671490523280) (lf 46734412128261) (lf 68727060930637) (lf 10200875032)))) (node (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (lf 29140078370853) (lf 876621) (lf 13503521126143666798638)) (node (node (lf 1302663) (lf 13893025846) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 14430150867) (lf 141304224768221)) (node (node (lf 100615985488019) (lf 14227996756) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 53332555817045) (lf 3178785)) (node (lf 12819095703) (lf 96114251527134608588390430) (lf 53332622934048) (lf 3244399))) (node (node (node (lf 1105927) (lf 12214255656) (lf 1105927) (lf 1105927)) (lf 10846892702916925472774) (lf 6241787981) (lf 1007735)) (node (node (lf 14026940557) (lf 12885819456) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 50583239688212) (lf 4686022498755334094910)) (node (node (lf 119307817394327) (lf 16912449656) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3309873)) (node (lf 35736342700049) (lf 4362477601) (lf 1941701) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (lf 3154468899) (lf 15906480269) (lf 2023543)) (node (node (lf 15944596496403) (lf 1597552) (lf 15944596496403) (lf 15944596496403)) (lf 91880723694654925561987088) (lf 122610110881991) (lf 141304157438144)) (node (lf 120407194837147) (lf 434205) (lf 139103053652125) (lf 3342663)) (node (lf 123705863938201) (lf 1153027619828400288) (lf 7449960491) (lf 14362402902))) (node (node (node (lf 112710479093893) (lf 13087703092) (lf 112710479093893) (lf 112710479093893)) (lf 3984712917445207425036) (lf 62127843418129) (lf 8389615707)) (node (node (lf 17044108140563) (lf 14227767375) (lf 17044108140563) (lf 17044108140563)) (lf 417811) (lf 1794139) (lf 3244303)) (node (lf 2214846491) (lf 1564735) (lf 123710025195735) (lf 3211615)) (node (lf 3422855203) (lf 117111747289221) (lf 13429788193594314407980) (lf 105563317338136))))) (node (node (node (node (node (lf 286727) (lf 13892780056) (lf 286727) (lf 286727)) (lf 3615787041520735256611) (lf 12027628456416746422278) (lf 139104127639725)) (node (node (lf 139271) (lf 117659824472116) (lf 139271) (lf 139271)) (lf 130304007577741) (lf 101553310987325458780586000) (lf 1007723)) (node (node (lf 47832447000599) (lf 15034081376) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 14967087323) (lf 3277077)) (node (lf 6375596059) (lf 35738356211743) (lf 140202699612319) (lf 3195235))) (node (node (node (lf 4630585349) (lf 10469629980) (lf 4630585349) (lf 4630585349)) (lf 11611185315) (lf 1679555) (lf 17114718383)) (node (node (lf 927837191354318982) (lf 12214796342) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 14698569875) (lf 140754468946140)) (node (node (lf 7896026205551489900678) (lf 14362214486) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 531454995955236886) (lf 53332555767885) (lf 3178789)) (node (lf 18144022470681) (lf 140200686117023) (lf 141302345474265) (lf 3187075))) (node (node (node (lf 1122439) (lf 647208) (lf 1122439) (lf 1122439)) (lf 819750800901554310) (lf 7315628109) (lf 1007667)) (node (node (lf 14027202705) (lf 1597512) (lf 14027202705) (lf 14027202705)) (lf 62126769446959) (lf 120960776315090) (lf 9445881521099733975230)) (node (lf 972865490711134344) (lf 105565532897432) (lf 121510733455517) (lf 3326269)) (node (lf 87046200935750735069642768) (lf 141300197744817) (lf 1958087) (lf 1597447))) (node (node (node (lf 83572548509830) (lf 13892943916) (lf 83572548509830) (lf 83572548509830)) (lf 129204227498147) (lf 778319) (lf 8523800631)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 97318457409680) (lf 9076770979996205891734) (lf 3227907)) (node (lf 2214830101) (lf 4362510381) (lf 53332690034775) (lf 3293515)) (node (lf 123705863905425) (lf 811075) (lf 16846282987) (lf 983047)))) (node (node (node (node (lf 1204357) (lf 10201464856) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 40136939708425) (lf 139104127393965)) (node (node (lf 385055) (lf 138550545711156) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 123159329751184) (lf 16980599003)) (node (node (lf 84023517438318590189256710) (lf 1695864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140413874196) (lf 14967070931) (lf 3277079)) (node (lf 3468267126628559306774) (lf 4228309039) (lf 9371950412022486253726) (lf 3178861))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 11611185285) (lf 1925327) (lf 62129856716849)) (node (node (lf 5435957257) (lf 13087801408) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 51132995624981) (lf 69827243663423)) (node (node (lf 13745439023113) (lf 15033303136) (lf 13745439023113) (lf 13745439023113)) (lf 7010591510958326464662) (lf 53332555702301) (lf 3211559)) (node (lf 53330676293663) (lf 1144019871287656622) (lf 8302034753247350751392) (lf 10469212167))) (node (node (node (lf 1122313) (lf 15033172008) (lf 1122313) (lf 1122313)) (lf 26391030841380) (lf 15906513101) (lf 2056439)) (node (node (lf 3025491222364862709779) (lf 14227767363) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605713) (lf 1761367) (lf 141304359002337)) (node (lf 972878685320454280) (lf 1007679) (lf 123709890928797) (lf 3195205)) (node (lf 106113677910173) (lf 141300197695649) (lf 1925227) (lf 1105992))) (node (node (node (lf 42334217674757) (lf 11543642156) (lf 42334217674757) (lf 42334217674757)) (lf 1417261) (lf 1827023) (lf 17114783927)) (node (node (lf 46730922074117) (lf 14227767368) (lf 46730922074117) (lf 46730922074117)) (lf 434227) (lf 119311441764505) (lf 3293443)) (node (lf 87971467575436) (lf 8389140525) (lf 53332690001951) (lf 3244369)) (node (lf 8265006124671624773784) (lf 1613893) (lf 68727060930667) (lf 17046683655)))) (node (node (node (node (lf 1335431) (lf 10469310492) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 43985364631560) (lf 62129856929839)) (node (node (lf 1302673) (lf 13087719478) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 5704933395) (lf 8389501021)) (node (node (lf 100615985504407) (lf 17047347326) (lf 100615985504407) (lf 100615985504407)) (lf 101167217918116) (lf 16846119067) (lf 3244315)) (node (lf 10671579287) (lf 8523341855) (lf 53332689952801) (lf 3342701))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 25841275035683) (lf 1053962173398220994) (lf 508967238280806448)) (node (node (lf 2951695242168969035784) (lf 116561118134336) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452263) (lf 50583239802900) (lf 572024230804963390)) (node (node (lf 13745371906056) (lf 983152) (lf 13745371906056) (lf 13745371906056)) (lf 9076653869361651826838) (lf 68725718556701) (lf 3244331)) (node (lf 35736342732817) (lf 1581121) (lf 9445746396616225063072) (lf 11543085063))) (node (node (node (lf 22541666230281) (lf 17046683688) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 13758931085) (lf 2056371)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 531472590289027094) (lf 141304291885280)) (node (lf 6107160603) (lf 532509) (lf 139103053717709) (lf 3227975)) (node (lf 123708011454623) (lf 1153027620231119008) (lf 7315742763) (lf 14227767303))) (node (node (node (lf 112710479126669) (lf 100067638165556) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 62127843418185) (lf 2056315)) (node (node (lf 46732801122309) (lf 983112) (lf 46732801122309) (lf 46732801122309)) (lf 3691405347) (lf 119311374647448) (lf 3244301)) (node (lf 120956816408716) (lf 8389042205) (lf 69825364418591) (lf 3277149)) (node (lf 1335331) (lf 11953832472922519257092) (lf 68727060930605) (lf 94568200896536)))) (node (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391493) (lf 876611) (lf 13503584176538449985582)) (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 14698586323) (lf 139105067180253)) (node (node (lf 118209782145171) (lf 14228062292) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 68725987057755) (lf 3211553)) (node (lf 14966579351) (lf 106115691372719) (lf 53332622835744) (lf 3285391))) (node (node (node (lf 73735) (lf 12885426216) (lf 73735) (lf 73735)) (lf 10846928735012479320070) (lf 7315529805) (lf 974947)) (node (node (lf 10805715081) (lf 12885884992) (lf 10805715081) (lf 10805715081)) (lf 26941189365801) (lf 119311307530437) (lf 141304358985951)) (node (node (lf 119309428007063) (lf 17046683768) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 123709890978005) (lf 3178813)) (node (lf 53328528744465) (lf 35738289045536) (lf 1941669) (lf 12214255623))) (node (node (node (lf 79791760533807327459983364) (lf 11543273516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7181000739) (lf 8707854109071898083468) (lf 8523817079)) (node (node (lf 29138736029715) (lf 983107) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 122609976631447) (lf 3162371)) (node (lf 120407060603027) (lf 1024053) (lf 9298167940976811344076) (lf 3162443)) (node (lf 106113677893777) (lf 1597507) (lf 7181459499) (lf 15033171975))) (node (node (node (lf 112711552835717) (lf 12080185396) (lf 112711552835717) (lf 112711552835717)) (lf 97318390292621) (lf 62128917192777) (lf 1024123)) (node (node (lf 30238247673875) (lf 14228774996) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 6376104027) (lf 3260687)) (node (lf 2214846487) (lf 4362592311) (lf 140202833862875) (lf 3244383)) (node (lf 6644080675) (lf 13758931077) (lf 13429788191944845393964) (lf 10201096216))))) (node (node (node (node (node (lf 286739) (lf 116558433779736) (lf 286739) (lf 286739)) (lf 11208532131) (lf 12027664488512300269574) (lf 16980484301)) (node (node (lf 253969) (lf 123157382692916) (lf 253969) (lf 253969)) (lf 130303739076749) (lf 101553901283135817486237712) (lf 1007707)) (node (node (lf 47832446984211) (lf 917583) (lf 47832446984211) (lf 47832446984211)) (lf 819754100241744018) (lf 14832853203) (lf 3162391)) (node (lf 4228112407) (lf 69823350956087) (lf 140202699579551) (lf 3228003))) (node (node (node (lf 4630683653) (lf 13892812828) (lf 4630683653) (lf 4630683653)) (lf 12148056227) (lf 1794253) (lf 1144045712696787118)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 8043744303020015894674) (lf 139105000063196)) (node (node (lf 7896026205551422750854) (lf 14362280022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 531458844581478422) (lf 68725987057749) (lf 3227941)) (node (lf 53328528793629) (lf 140200551833775) (lf 141302345474209) (lf 3219847))) (node (node (node (lf 1237127) (lf 1695784) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 3984911095072614285324) (lf 811091)) (node (node (lf 1204243) (lf 1695811) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 118761551708356) (lf 9445881521099197104318)) (node (lf 972878685320454294) (lf 105565532881048) (lf 139103053766813) (lf 3309887)) (node (lf 87046201075363972919820312) (lf 141300197744801) (lf 1958055) (lf 1105987))) (node (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (lf 95669055742114) (lf 909391) (lf 7986667575)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 105564995960976) (lf 9076798002144061472918) (lf 3252619)) (node (lf 6241394717) (lf 4362510365) (lf 69825498701915) (lf 3342667)) (node (lf 123708011454617) (lf 1614019) (lf 16040943787) (lf 1106040)))) (node (node (node (node (lf 1335429) (lf 10201530392) (lf 1335429) (lf 1335429)) (lf 12013854883) (lf 44535120437257) (lf 1135037413930401964)) (node (node (lf 647199) (lf 139650057355316) (lf 647199) (lf 647199)) (lf 1062944631225090188) (lf 1728595) (lf 17114816747)) (node (node (lf 84023517546408279781031942) (lf 16912449615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973740197) (lf 16846151899) (lf 3326231)) (node (lf 10805829783) (lf 4228309023) (lf 1843297) (lf 3195245))) (node (node (node (lf 11074084997) (lf 10469900316) (lf 11074084997) (lf 11074084997)) (lf 12148056197) (lf 1794243) (lf 62129722499121)) (node (node (lf 3288604689) (lf 12885491776) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 46734814781461) (lf 69826438225983)) (node (node (lf 18143619768329) (lf 15033368672) (lf 18143619768329) (lf 18143619768329)) (lf 9076653869361651925158) (lf 68725987057693) (lf 3227943)) (node (lf 18143888220177) (lf 1144019871287656606) (lf 9445746397716005191840) (lf 10470088732))) (node (node (node (lf 22541666164741) (lf 917544) (lf 22541666164741) (lf 22541666164741)) (lf 22542538801160) (lf 14027432077) (lf 2023635)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 52232641470487) (lf 141304359002305)) (node (lf 1269787) (lf 549473242755448858) (lf 139103322218701) (lf 3227973)) (node (lf 123705863954589) (lf 141300197630113) (lf 7449976939) (lf 1695751))) (node (node (node (lf 9887797121271134789636) (lf 11543707692) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703019) (lf 1958095) (lf 2023639)) (node (node (lf 46732801155093) (lf 14362001480) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 123709622509721) (lf 3326211)) (node (lf 990879889489084556) (lf 8389140509) (lf 69825498701855) (lf 3342673)) (node (lf 8265006124671624773776) (lf 46734412161093) (lf 62129722712109) (lf 17046757502)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (lf 24741763391523) (lf 43985364615176) (lf 69826572574767)) (node (node (lf 1433745) (lf 12214403126) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 6107619411) (lf 68727664902236)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 12148162724) (lf 9224371956933029675162) (lf 3277083)) (node (lf 12819095707) (lf 69823216672815) (lf 53332555735073) (lf 3162479))) (node (node (node (lf 13221798021) (lf 11543085096) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 1679437) (lf 62129789599792)) (node (node (lf 9731940489) (lf 117660629778496) (lf 9731940489) (lf 9731940489)) (lf 16040583343) (lf 46734747664404) (lf 572024230268092478)) (node (node (lf 17593863946248) (lf 16912449648) (lf 17593863946248) (lf 17593863946248)) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 53328528777233) (lf 4362592305) (lf 7181459491) (lf 11543830572))) (node (node (node (lf 40133852274697) (lf 98967589650476) (lf 40133852274697) (lf 40133852274697)) (lf 3020251171) (lf 15906611405) (lf 1728691)) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (lf 62125695639569) (lf 531476438915268630) (lf 141304291885248)) (node (lf 10404368998033204142098) (lf 1024065) (lf 121510330736797) (lf 3260743)) (node (lf 88521223381137) (lf 1153027620231053472) (lf 7449960547) (lf 14228185172))) (node (node (node (lf 112711552868493) (lf 105565196386356) (lf 112711552868493) (lf 112711552868493)) (lf 7315267629) (lf 62128917192781) (lf 8523849851)) (node (node (lf 83417800140907063963435012) (lf 16912449608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 123159866687640) (lf 3162383)) (node (lf 120957017759884) (lf 8388976669) (lf 105784551419033653416149022) (lf 3342685)) (node (lf 2617548835) (lf 11953868503918561476612) (lf 62129722466349) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 876635) (lf 17114718443)) (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 14295916691) (lf 141304224653533)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 279253416822489110) (lf 53332555816989) (lf 3244321)) (node (lf 14966841503) (lf 106115691372703) (lf 53332488618016) (lf 3309935))) (node (node (node (lf 188423) (lf 548904) (lf 188423) (lf 188423)) (lf 100617059360931) (lf 6241755205) (lf 974931)) (node (node (lf 14026940553) (lf 138551351017536) (lf 14026940553) (lf 14026940553)) (lf 62125695688749) (lf 121510330785989) (lf 140204578693311)) (node (node (lf 119309428072601) (lf 139654889193596) (lf 119309428072601) (lf 119309428072601)) (lf 106115288703129) (lf 139103322218715) (lf 3195197)) (node (lf 53330676293657) (lf 106115691389105) (lf 1613989) (lf 12214919222))) (node (node (node (lf 79791760605864921497911300) (lf 13087637548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736874783114616866) (lf 1695823) (lf 8121147479)) (node (node (lf 46730922074131) (lf 1597560) (lf 46730922074131) (lf 46730922074131)) (lf 91882494649641645491191824) (lf 9076798002144061571270) (lf 3187075)) (node (lf 86871888846994) (lf 368669) (lf 8265136760400524181660) (lf 3195211)) (node (lf 123705863938193) (lf 565315) (lf 4501501009324950700074) (lf 15033491552))) (node (node (node (lf 112711552966797) (lf 12080242740) (lf 112711552966797) (lf 112711552966797)) (lf 95119232770189) (lf 53331750363153) (lf 8523833451)) (node (node (lf 47830433718291) (lf 14362001487) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 6241869851) (lf 3293455)) (node (lf 4228128799) (lf 4362592303) (lf 140202833862871) (lf 3277151)) (node (lf 2886000675) (lf 14295801989) (lf 13429788193594314162220) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167a4a0c35310dd 0xc8a4a1c4770a5a 0xe144a2c4d30c92 0x10d21c2c1090ada) (w 0x724a3c5470ab6 0x7841eb44318862 0x77c0e780a49293 0x1bdc3d28738839f)) (q (w 0x1b943d1876083bf 0xeaa4a5c0090842 0x13a24a6c095012e 0x1b9c372494f8942) (w 0x1be2373c0090dcb 0x2404886e10f4e 0xa34104826a92a3 0xfb425b49538522))) (q (q (w 0x7540f480a492ab 0x2566297859a92af 0x1bc604886f10e01 0x1cc14847018eb6) (w 0x257628c869692b7 0x17c37b87a50de5 0x794052405f8122 0x258624f84c492bf)) (q (w 0x1a9a4b1c49b09bd 0x15ac2cd49658ab2 0x654067812092cf 0x25ae337865892d3) (w 0x166a4b6c3ff0b85 0x1b624b7c5290372 0x25c62c783b50d56 0x13924b9c3010625)))) (q (q (q (w 0x1a2435149758936 0x25e62ac86a492ef 0x1d7a4bdc3ed098d 0x24421086f90f4e) (w 0x25fe1c886b492fb 0x1c1a4c0c6510625 0x22e2383c74b0f4a 0x23f405249838d9a)) (q (w 0x233c00e49858fae 0x261e32a86a6919f 0x1a8a399c7a70e65 0x1e9c38949898c12) (w 0x12ea4c5c7090e27 0x19ac271498d8a52 0x264624884b6931f 0x13124c9c1e70289))) (q (q (w 0xbfc1884995893a 0x26661ce832c932f 0xcd24cdc1910149 0x26641ce83358ca2) (w 0xe8433686c29333 0x267e175830c933b 0x1a823abc79d0ead 0x146435049a18d12)) (q (w 0x88c18849a38bd6 0x269e1118316934b 0x26a61b2836910e1 0x167a4d5c3691021) (w 0xe9405249ad8a4e 0x1a3421a49af8746 0xba419849b18d16 0x26d62b586b49367))))) (q (q (q (q (w 0x26de2ac849b0989 0x26e62bf866b0d89 0x17741a749bb8d9a 0x26fe3368330937b) (w 0x25da4e0c75f0841 0xe4419149c38d9e 0x76c45c49c58cca 0x191435a49c783b2)) (q (w 0x18ec35b49c98c82 0x192425b46b78d72 0x104c05684108d73 0x273624884d29397) (w 0x273e0cc85110b15 0x274605580a90779 0x7b60f6809503e5 0x18e20f9c5110d95))) (q (q (w 0x275616c89d38906 0x10824ebc7a70dc1 0x1d2a36fc6df0eba 0x1d761fa875d0f4a) (w 0x276606082ab0149 0x2924edc49d0985 0x127426449dd822a 0xbac0fd822093bf)) (q (w 0x277e2a189de93c3 0x278e01f80410649 0x10524f2c1190665 0x74c4af49e788fa) (w 0x27a620185ca92bf 0x18dc20889eb8c22 0x27be02d813493db 0x9aa4f8c19502c1)))) (q (q (q (w 0xc824f9c2ad041a 0x2444fac239071a 0x2437086e30df2 0xbcc07e81010cc2) (w 0x27de03f82908dc7 0x1bae21086eb0ec5 0x87412947638eea 0x27ee1fc85c293f3)) (q (w 0x5da4fec60d0d51 0x11542e149ff88b6 0x280e077830c9403 0x854502c3ed0b85) (w 0x223c1ad8834940f 0x3144a94a098d12 0x5da505c48d012e 0x11742df8291079e))) (q (q (w 0xd64439807f1416 0x3bc25b4a0b922a 0x283e03f8176941b 0x282a508c16102e1) (w 0x23044d886a90da6 0x2454345894706a2 0x1a244478a0911ce 0x239c48a89b10c0e)) (q (w 0x7640bb4a098d12 0x4e2509c07f1417 0xfb425d4a1580b6 0x28660d98a14942f) (w 0x27c250dc1190661 0x6fc09949f1819e 0x287e0268252943b 0x1392510c5930265)))))) (q (q (q (q (q (w 0x1d842104a238232 0x289e33088a8944b 0xc4a514c47d0b3d 0x3a450c4a2b8caa) (w 0x8ac1af8872945b 0x251c22888350b86 0x181c504868b0d52 0x1a2447389151362)) (q (w 0x28be10a8316928f 0x21cc518c22b062d 0x282432a8a3386a6 0x16c4094a358d12) (w 0xc441f6833f082e 0x28de42a86550b86 0x16c409833f1455 0x8ac43982cb04a6))) (q (q (w 0x11f442a8a37042a 0x230436989391266 0x26c43038a09146a 0x251c34488e7122a) (w 0x26c619c8312928f 0x1aa2504c4910969 0x1b8a515c44d0896 0x251c47c4a3580aa)) (q (w 0x1e9437b49478d12 0xa3a51bc0910ed2 0x6640b04a3980fe 0x28f61fc84c89477) (w 0x167a37cc6f90121 0x77c0484a3f8366 0xb8c17080a483bf 0x41433383229483)))) (q (q (q (w 0x291611982509487 0x12d2523c56309d1 0x170a524c30d0c92 0x11f420b4a4b8bd6) (w 0x2542527c05b149b 0x12d2528c10101fa 0x1345224a538c86 0x295629384b4948b)) (q (w 0x131a52bc0ef0271 0x296e18a8a598cae 0xccc19882b31335 0x266e23f84148567) (w 0xc9252ec5590989 0x17ac3534a5f85d6 0x298e119833694c3 0x4e23b3c7670841))) (q (q (w 0xda44604a6581ce 0x132c24d84f694cf 0x29ae2ac8a698992 0x162a536c4590101) (w 0x29be27284e70942 0x4d2538c0fd0269 0x3cc0e14a73820a 0x1e8c3a74a7581de)) (q (w 0x1e9436e80088e9f 0x1cc0eb81768dbb 0x29e633b86b494ef 0x29ee07c856309c5) (w 0x18e253ec0f909c5 0x10cc2ae4a7f88fa 0x2a0e24884d49503 0x5b2542c63f0969))))) (q (q (q (q (w 0x19343634a87829e 0xe7405246c78d92 0x141426f46c9873e 0x44c2714a898a0e) (w 0x2a3624884b29517 0x26bc05282e107ad 0x2a461bd83d6951f 0x2a4e32f8661113d)) (q (w 0x289a54ac4570ab9 0x17ac34b4a278cba 0x120c16b8636952f 0x1bf63ce86fc9533) (w 0x108254dc6df0e95 0x193c273475d8eba 0x11a42d944e189c2 0x184431b44e788da))) (q (q (w 0x187c3614a9d88e2 0x25c04a83b2953f 0x1bdc3d2871a9543 0x2a9604881c31547) (w 0x172a553c65109d1 0x2aae3378aa98c22 0x1382556c66f0b95 0x1342557c7db0ac6)) (q (w 0x242205c5990816 0x100c4f34aa39546 0x2ace32685ca9563 0x25f255ac2331559) (w 0x138a2bac5750ae2 0x3bc5244ab78cde 0x2aee33b86969573 0xcda55ec61f0d95)))) (q (q (q (w 0x11c02487ef0cda 0x142428286c4957f 0x2b0632a86c48a13 0x2b0e339811f0661) (w 0x1e62562c5ed10d9 0x108430d875f0f4e 0xebc04f83ac8ebf 0x243728714875b)) (q (w 0x99410943af82ae 0x2b1e08e83308dcb 0xc82564c5271491 0x149c34b4acb85d6) (w 0x2b3e2b186ca959b 0x9941454ad18b32 0x1d843d1878695a7 0x25f23b0c4210b72))) (q (q (w 0x18c431c861305ae 0x2b5e1f2864a95ab 0x2256cc6710cb1 0x292c56646e18dc2) (w 0x12ec32183ed1497 0xae256dc52714aa 0x12543254add8486 0x244eb870895bf)) (q (w 0x242570c10d13af 0x173c35846fd8dfa 0x124408284d295c7 0x1b1c54e85b095cb) (w 0x26bc3688581153b 0x25a6023896895cf 0x10224e7c46d139d 0x11b42c4440987d2))))))) (q (q (q (q (q (q (w 0x1636236858c8b13 0x129a313c46f0c4d 0x11b42c544a787d6 0x91602482448b17) (w 0x482092c0470249 0x11c0934121808e 0x48e0238122824f 0x122a246c4690919)) (q (w 0x114032448b88d2 0x18e022806280cb 0x2692200c3e70801 0x11bc4ec49a585fe) (w 0x43601f810c93b3 0x1212087c03f021d 0x10c202448588c2 0x101e0218406880b))) (q (q (w 0xfda02ec03d00b9 0x11942bb43f787be 0x15e623285788aef 0x186a30ec4670c39) (w 0xf7c1fa461b88ce 0x121e230848687eb 0x8ea1f2c3e50b71 0xfc085423b8082)) (q (w 0x8f6020823c8217 0x269a2dcc2f31389 0xf402f49a785fe 0x1d7e233875e80bf) (w 0x29421c2c6670709 0x1bbc00449c5807e 0x1ba637480088ddf 0x242004c6ed0011)))) (q (q (q (w 0x1bdc04846ed8df6 0x24637f80908def 0xf92210c7650841 0x1e241f246fb8f0a) (w 0x1d963c383e48dff 0x1de21f2c78b07c9 0x1e9438847798f4a 0x1e163d287968e23)) (q (w 0x1cfa37bc7a50ded 0x1e9c3a6473f8f4e 0x1dce3d387728e9b 0x1b823c3c7a70f1d) (w 0x1e9c4e046e18f4e 0x1bee3d386fa8f13 0x1c0a3aac7a30ea9 0x1e8c38547038f46))) (q (q (w 0x1c9e3d187268e17 0x1d92397c7a30e5d 0x1e743c847658f46 0x1ba63ce86e88f17) (w 0x1d6237fc79d0dfd 0x1e0400447598f02 0x2463c080908013 0x1c3a210c7810841)) (q (w 0x1d2438c470f8e92 0x1c8e3a487228e33 0x1d12395c7490e55 0x1d2437747458e92) (w 0xf9e1f3801c8ddf 0x72212c4250039 0xf7400e43eb87d6 0xfa61f4801c87bb))))) (q (q (q (q (w 0x72217c42f0039 0x232400e47498f8a 0x1e3e465801c8f03 0x723c8c8c50039) (w 0x210400e479790be 0x1e8e473801c8f3b 0x723d2c8210039 0x21ec00e47a791a6)) (q (w 0x2086456801c8f8b 0x72420c8950039 0x1ffc00e485f91be 0x21ee471801c8fff) (w 0x7244ac8d70039 0x6421a401d91b6 0x4600884348033 0x10d200dc01b0869))) (q (q (w 0xf8420244358f92 0x101e1f08406880b 0x101a202c4630809 0x1f4c3c7440788c6) (w 0x102623584088f1f 0xfa21eec7c707b9 0xec3a443e98096 0x1e063e887808e93)) (q (w 0x1e4221ac7d30869 0x1edc3cb47918f9a 0x1e763d9879c8f2f 0x1e923d1c7ef0f45) (w 0x1f6c3d347a58f5e 0x1f263eb88ce8f4f 0x20823e2c7bb0f89 0x1efc42047d78f86)))) (q (q (q (w 0x21063f3885e9043 0x21ea3ffc7ab0ffd 0x1f7c44a485f8fd6 0x763f1801c8fbf) (w 0x1b8a43dc66715c9 0x643eb46e3807e 0x20601a8080912b 0x1f22456c3e70991)) (q (w 0xbac19148c58032 0x232e32b84c89193 0x5340a184ed024d 0x234e22a84c8919f) (w 0x1e061ee878112a1 0x131246bc61f0bd1 0x20fc4a848db8ca6 0x199419048df908a))) (q (q (w 0xd541a9881691c7 0x118c380840691cf 0x8dc10b824e8e03 0x8e415e82509383) (w 0xb2c31c4a51938a 0x2ba61f884ba95cb 0x2102575c2371389 0xeba576c01b0032)) (q (w 0x158c3624aef8a02 0x2bc6521887b06f6 0x166a579c77f0aed 0x8e45754af58ac6) (w 0x14c10e802a95d7 0xae078806b07e2 0x279a035c01b1189 0x2bac47148c580b6)))))) (q (q (q (q (q (w 0x2bde46a89031266 0xf7c5758a850641 0x14a42cf84bb08c2 0x4cc027805515ee) (w 0x1e92542c0e90272 0x1ffa57bc01b0032 0x2bee00d8af98032 0xc8257ec3551061)) (q (w 0xbcc2dc8aff95d6 0x2bb2580c3910cca 0x1aa4345868d0c1a 0x17ac31c4b038d4a) (w 0x105c258859e960b 0x2c1e02d847d142a 0x32c0ab898b0219 0x6400d87969317))) (q (q (w 0x1a3430680109613 0x2c2e35286a90d16 0x2c36004873704bd 0x6c1f54b0f8bb6) (w 0x138c02584a10946 0x11dc4be4b1189c2 0x2c561f884169627 0x217a58bc6050bd1)) (q (w 0xc4c06a8b1985fe 0x1e7c30d4b1b82e2 0xa6c2ed8b1d8122 0x2c7e34186b3069e) (w 0x5dc32a82870d4d 0xd1457e83130632 0x24ec445831b076a 0xc82590c3511282)))) (q (q (q (w 0x2c963328b238472 0x6f41bc873f0df1 0x2252593c1b30356 0x18144598b0b0036) (w 0x1a9434686a90c1a 0x6400887d69653 0x443e24b2b8036 0x12d2596c01b0032)) (q (w 0xb5c1294b2f892a 0x2c260088b089663 0x1a94345868d0c0e 0x2cce1ac88650d52) (w 0x2a162c781b31509 0x2cd624a80fd0199 0x4e409980551389 0x2ce6304886e966f))) (q (q (w 0x8a40bb807f15d9 0x1a2c32a890d062e 0x23d259dc6a70d1a 0x2cec4188b3d945a) (w 0x1b4c497886f1672 0x94a59cc8bd1116 0xfcc2234b3b80b6 0x1d9c23b852500da)) (q (w 0x16e40808b010de2 0x111e0de813880db 0x1b60368b3f80aa 0x19c5a0c4830169) (w 0x4ac09681771602 0x159c309806d01da 0x23742dc86b50d66 0x2c94332890b0fca))))) (q (q (q (q (w 0x1b616582f30d06 0x2d0e2b3856f12f9 0x158c5a2c4f909c5 0x16e435a892701f2) (w 0x1a9c329864d1486 0xd7c418806d0bd6 0x199449a82f31672 0x24bc367893d0d06)) (q (w 0x247440788bd0da6 0x97c0ab834e80db 0x1bf439b87171673 0xbcc1ad8b478122) (w 0x16e408080fd0d06 0x159c3328acb046e 0x1ad43598613167e 0x2c94332890b0fca))) (q (q (w 0xd6407782f30d06 0x24f4497893500da 0x247445e86cf0da6 0x2c2c581406d901e) (w 0x182435447e5921a 0x2bb60088aec9607 0x1a2c3468b0b8c0e 0x2d2648686a50d52)) (q (w 0x1b3c352406d80da 0x24f45a6c9471697 0x2c8445e806d0722 0x2c86238863880db) (w 0x2c6c0bb80330631 0x101258dc0e91066 0x24ea5a7c6ed0eaa 0x198c4da406d80da)))) (q (q (q (w 0x2d462018410936b 0x184c3c44b5387da 0x11fc2398b4296ab 0x2d6623885b096af) (w 0x1d9a5adc6110c65 0x2d7e28d8b5d8a4a 0x26d25b0c2fd0621 0x14a425a4b638d06)) (q (w 0x6fc1de4b6581d2 0x20825b4c2d516cf 0x226c00d80110032 0x6fc0d8882c96d7) (w 0x2dbe10a831496db 0x26d2596c8811659 0x2cb25b8c6830706 0x1bb25b9c6070c02))) (q (q (w 0x13421c5c3890716 0x86c59d4b75880a 0xfc01e813496ef 0x2bde0088af696f3) (w 0xcda595c8b31655 0x29025bdc23301f2 0x2df61ed83d5073e 0x1a9a035c01100d5)) (q (w 0x25025bfc68b0c02 0x2e0e17e8b819462 0x27e04f809505cd 0x22925c2c663124d) (w 0x8ac1884b839706 0xbf45c4c339170f 0x2e0c4d888bc9717 0x21ba5c1c8a505fa)))))))) (q (q (q (q (q (q (q (w 0x222c3048b8d86b2 0x2e461ca86b4971f 0x1ada5c7cb8f0d4d 0xcda5c9c6370b2a) (w 0x12d25cac3330786 0x1ada5cbc4930a36 0x5ca5ccc59d0c5a 0x29044188331032a)) (q (w 0xa4451683c50796 0x170c437845511ea 0x1f9c48682150436 0x1a3434c8aed061a) (w 0x2e3c32a864d0d16 0x1b4c49782ed121a 0x222c0778351117a 0x2d2448e880f114a))) (q (q (w 0x5da036c06d1706 0xaec1ed4285850a 0x1b6036893a8d33 0x4400d80190f39) (w 0x2e0e1c186b49693 0x2aa25c7c2290631 0x1a2c3534b9b8466 0x57418b8019050e)) (q (w 0x1fc03c879d0602 0x211c0b88177134e 0x2d264238b48973b 0x2542036c06d10a1) (w 0x182443687b50c2e 0xfb41ef84950b86 0x11942c984bb096a 0xfd25cfc6b50d66)))) (q (q (q (w 0x12d425b8ba18a4a 0x1d343708ba3892a 0x163c27c4ba58df2 0xccc2e484e8974f) (w 0x22bc27a89ef01f2 0x1a9c32a86530c9a 0x168c1a3885b0c12 0x3bc1ac84f90da6)) (q (w 0x2ea630b86b28b47 0x2d525d5c6830726 0x2d5631c863308ee 0x2d542f785f70f11) (w 0x1b4c27c4bad8596 0x2e422d1c5a310ee 0x43a5d7c6830ade 0x1bf43a6870d1746))) (q (q (w 0x4e459f804f0df2 0xb5c5a04ba38266 0x184c3584b4180aa 0x12d429285930f12) (w 0x2e5c37c86e1092a 0xfc4f787ca9763 0x2b5e1f18ad69767 0x2ed623384650d61)) (q (w 0x2ed45d58bb31761 0x2b5c186821f0432 0x2cfc5d7868305da 0x9425d9c0ef0cba) (w 0x16c16f8bb7847a 0x2445d287390e62 0x2e7a5dccad70dee 0x2ed45d98bb90726))))) (q (q (q (q (w 0x8541ac831b0d06 0xbb4186821f0432 0x197459f8baf16f2 0x32c1d74b9f81de) (w 0xe4c5d58b1f1767 0x2e7c50a8133174a 0x2ed45d78b97167e 0xc3410f821906b6)) (q (w 0x2de434182ed15ae 0x7225cfc65d01de 0x60435a4ba59546 0x1bfc3254bb982fe) (w 0x1b9c35984950c32 0x2e9438f87210726 0x2b5c5da8bb90392 0x10fc1fa46ff8d06))) (q (q (w 0x12545ddc4b5096e 0x1bdc37c874b0dc2 0x1a0c0c48b90977b 0x2ece2808bb29723) (w 0xe4c5d586b5163e 0x28540998b91177a 0x1a0c56b8bb50dfe 0x275c08746ff96f2)) (q (w 0x2efe248849513af 0x1dcc37d841f0a71 0x10fc128823d0e5a 0x2efc32584b5096e) (w 0x15409a8139015e 0x2e7c37f8089010e 0x86410f8ad716f2 0x3bc176830d06b6)))) (q (q (q (w 0x2e7e18d865d0d06 0x1ac4271856b1109 0x5cc30989cf13e2 0x2cb421b807f0f12) (w 0x1a9c329864d0d1a 0x21e45da86ab16fe 0x2e8a5e0c609110e 0x28b40d985291412)) (q (w 0x2eb442b8bc11032 0x2ed45cb8b3f0df2 0x2ebc43c87b90d06 0x2f0e32e8bab110e) (w 0x140a5e2c21706f1 0x2f1e249851b0ace 0x2ed45d68bc110ad 0x5c40a78bc710f2))) (q (q (w 0x2d025e0c683110e 0x2f0437c8bc9837a 0x3a440c817700ce 0x22245d78bab1786) (w 0x1ee443b86d3110e 0x1a0c5da85a3173e 0x168e18d806d0cba 0x1aac5cfc58f0db1)) (q (w 0x124c27e84b49783 0x282421f89909787 0x2f2e3c4877f0aee 0x2eac30986f90dfa) (w 0x1acc5da89711112 0x2f0c1a888790f72 0x197434183830d6a 0x6a40c48132979b)))))) (q (q (q (q (q (w 0xb4c0dd83bc979f 0x1ad45e78bcc97a3 0x19741c18bd10d06 0x2cb43458b16979b) (w 0x1f141a7815d04aa 0x2c5e0a781f505f2 0x65c0ca86711365 0xa4c5d580a5163e)) (q (w 0x1eec3418bb50df2 0x26ce0a788810f72 0x6a41de82d51111 0x1e458b86e11366) (w 0x5dc0b8807300fe 0x2f445e680df01da 0x1ee443c881910ae 0xd4c359861106a2))) (q (q (w 0xed41c18355068e 0x1b432e86830b46 0x2ec450a8bbc8b47 0x2c0437f88a31756) (w 0x2b5c1ad8219043e 0x1a0c5da82ed061a 0x2eb437c49b396f2 0x184c11c8a85168e)) (q (w 0xc44388891786 0x1ad4359832101fa 0xe442dc8b010da6 0x21d443c887705e6) (w 0x1a0c5da86ab1366 0x4ca4d9c65d16f2 0x2a163418bb91722 0x26ca58bc157163d)))) (q (q (q (w 0x26ce32e8a85179a 0x2ec644886d31141 0x290c370877b0aed 0xc3456b8219043e) (w 0x1b4c4434bcd85da 0x1ad45e18bcd10ee 0x6ec5d8839101fa 0x15459f81350272)) (q (w 0x1a0c5bc8a851366 0x19c5a049b38cba 0x1b4c443888902ee 0x2c045e8812b10ee) (w 0x21e440c83910b72 0x3bc07480ed10ea 0x1a0c5da85a31366 0x101a2d1c06d0cba))) (q (q (w 0x27bc23e841501fe 0x2ef4370875500b6 0x2b5c5bc86f90dda 0x2f3630486a69367) (w 0x2f3442d4bd390e6 0xd645e986cf17ab 0x223c367887697af 0x2f6e367893897b3)) (q (w 0x2f5c5ec4bdd9176 0x13c087813497af 0x1d2c38683f50002 0x2f7e5bc86f70dfa) (w 0x2cb40b9861103e5 0x181430680790c66 0xc0c35387c50bd6 0x21d43368331060a))))) (q (q (q (q (w 0x20641de837b06fa 0x3e41a9835510ae 0x22240df82d50266 0xd4444786cd110e) (w 0x251c5eb83b5068e 0xc14067833083e7 0x19b437081f50f8a 0xe045a088750df2)) (q (w 0x1e41bd837d06fe 0x5c442b83bd00ce 0x6fc16a835302ee 0x1b341a388871112) (w 0x223c5ec88190d9e 0x3b43dc887910fe 0x7cc07780e901be 0x2b8c3c441f38b46))) (q (q (w 0x165c2c983df15aa 0x2ed425a84b70a4a 0x2eb41bc45a3972e 0x6cc2d183e315c7) (w 0x1be437b873d0612 0x2a143418bb51756 0x2d0632e8b9716f2 0x2e8c5048ba11321)) (q (w 0x2de437b874b1602 0x2e8609c804f142a 0x2e8e1f183df096d 0x2ed45ebcb411741) (w 0x2eac5d18a850d06 0x8f41274bd98cba 0x2f0c2bb4be1809e 0xe4452186b517c7)))) (q (q (q (w 0x8ac4354be58d06 0xce4188835f17cf 0x1b4c5f28bb105fa 0x94c1658be697d3) (w 0xa419c804f0622 0xbec25b8bb10dc2 0xba432482f305f2 0x2fa65d186d317d2)) (q (w 0x192c29985b70f11 0x22ba299cba3096a 0x14cc248810f13de 0x140a299c65d176a) (w 0x124c0a985231786 0x12540b384b482a7 0x43c0b38a0897d7 0x14cc370804f026a))) (q (q (w 0x54c5428be517d6 0x19743418b791746 0x1b840148be08a67 0xbe417d8be1896e) (w 0x2fa4299864905e6 0x1c6c37c8ba30392 0x1dfc04887310dee 0x2de45d586fd0e1a)) (q (w 0x19745428683176a 0x2fa617e89b08a67 0x13c5808bb1115e 0x2f642998a150272) (w 0x19745d18683176a 0x1e242eb86b08a67 0x12d432585250b26 0x2f665cb8ba3176a))))))) (q (q (q (q (q (q (w 0x2fae5808be91145 0x1a0c5da8391163d 0x13c5f588ae97db 0x2fb408789ef026a) (w 0x2f64248849502ae 0x1c4c0d98b971746 0x2de437e870d0df2 0x19745428683176a)) (q (w 0xfc45ba8bde97b3 0x12dc37085250b26 0xbcc17c82fb096a 0x1bb43aa8bd90c92) (w 0x2de43418bb50df2 0x2f6632e8ba3150a 0xde4373821704f5 0x1cf41f984430882))) (q (q (w 0x1c5438b87110dd6 0x192424a8b1f02ae 0x186414c84bb096a 0x1ad435985930536) (w 0xc240d98bd90726 0x2a145bc8683176a 0x110e32e8b971746 0x1c465d180071779)) (q (w 0x43c248856b16e9 0x1d5437e870d0e22 0x1c463418bb50dda 0x14944c684390b3d) (w 0x1c24389878902ae 0x2e5c5d180cb021e 0x2d763778b5c8e2b 0x192417c82fb096a)))) (q (q (q (w 0xa6c30c8715069e 0x1c441c986b316c6 0x4cc09c804f1602 0x2ed45cb8443142a) (w 0x2e8c5428b790d06 0x1b4c49644438cba 0x110c38ac8bb0e23 0x1bec39644438a66)) (q (w 0x125407e864b047a 0x2f9411e453383ee 0x17f237dc72d0ef6 0xa410e84bb088a) (w 0x14cc37d87870dc2 0x14ce0fb8ba30d06 0xa45bac6e10e59 0xbcc17d84b7047a))) (q (q (w 0x173c0fb85330c92 0x18e4128863704a6 0x2245d18a8516f2 0x2c40578135167e) (w 0x14ce32e80550272 0x110e2218b3f0e2a 0x1be437e858f1795 0x1aac5d586130db2)) (q (w 0x1c5632e8683176a 0x264425a843f0a71 0x1dc43bf85770922 0x1dc65e186f70dfa) (w 0x2f2e37587750a71 0x12444c884b5087e 0x10fc25b4bd99746 0x125458b4be5896a))))) (q (q (q (q (w 0x1c4c3c48be50c92 0x18645ec85770ef6 0x2f0c38a89710ee2 0x1ad43598bd106aa) (w 0x2e8c22183b50706 0x1a0c5da8b79150a 0xbec4d944438cba 0xde238ac0070002)) (q (w 0x175c2e886330596 0x2d943258be50f12 0x166258bcb971746 0xe6a5ecc4770a4a) (w 0x2f141a78205046e 0xfd44c64beb82ae 0x1b8412e8beb145a 0x1c4c5bc8b971746))) (q (q (w 0xc74165825097d7 0xde25f6c34f06f2 0x6cc0ab8bed04b2 0x13c09a8139021e) (w 0x15e45ec878917d6 0x2e5c58b86470922 0x2f82323cba30e26 0x191c32482f305f2)) (q (w 0x1d2c39e8ba30e2a 0x2443a387310dee 0x1bf4386877f0df2 0x2f943c4464796f2) (w 0x191c32186850e7b 0x2de45cb8ba30df2 0x244c36788b08c8f 0x18dc23e83f4962f)))) (q (q (q (w 0x175c2e8863297c3 0x192c3b0c76117d7 0x2fb6161800705f6 0x2fbe11a81fd0499) (w 0x2fc6027802904a5 0x1d861618bef0ec1 0x28943a5861517c1 0x192c17c86e70dba)) (q (w 0x2f945f68bf10ec2 0x2de45cb8ba3096e 0x26345e247618586 0x944126805b07ea) (w 0x1d145d186ef046a 0x94411c810e978b 0x1d2c5e24bed826a 0x2e5c5d187670dbe))) (q (q (w 0x2fbe5308632978b 0x13c5e24bf38c2a 0x12542bc8bed17b2 0x2de45cb87610922) (w 0x1d863bd87090586 0x11f4128829f0c6d 0x2fb6161805b178b 0x1d725fac74b07e9)) (q (w 0x190c25b8be517e2 0xb0c5cb8ba30ec2 0x110425d476197da 0x2fde23b85250c72) (w 0xb0c5f987610f12 0xc2458b8bdd0c8e 0x1d865cb8ba3128e 0x1254087837d15fd)))))) (q (q (q (q (q (w 0x2eec57fc6490922 0x1bdc37e874b0e1a 0x11942ce4bbb9746 0x2de45dd4bf988c2) (w 0x4e40278a15143a 0xef25ddc1bf17f2 0x2ff61608bfb86fe 0x1d863b081bf1776)) (q (w 0x2fd24dec9bd0c95 0x26f417c8bbb8dba 0x2ffe5d184b70eba 0x1d14377825706f1) (w 0xde4004874284af 0x95c3b3825904ba 0x2e8c5ff8649069e 0x1a143ae84b684b3))) (q (q (w 0x9665d182590c86 0xbe4342825d069d 0x1db43b586e70f12 0x9641de82d5090e) (w 0x16742cd85290a4a 0x62407d8183009e 0x28540998139030e 0x2de43b0808f0356)) (q (w 0x23e5cb8ba30612 0x1be43a58bed07e9 0x2e8c3c486df04b3 0xfd23a1cb79172e) (w 0x1bdc380874b118a 0xb0c5f9474596f2 0x1d0e4a387430e8a 0x2fc41f882c317bd)))) (q (q (q (w 0x198432f8bdd0e86 0x23c31f8be5096e 0x1d161f586588e87 0xef450a837f17bd) (w 0x1d86330865f05aa 0x121c5f9c5790b39 0x1bdc37e87690efe 0x1f840df8a1517fa)) (q (w 0x2e5c3a181bf0ec2 0x18fc5f284b70cbe 0x6fc5fc4743811e 0xef25fecb170ec3) (w 0x1d3c1fa4bff85aa 0x1674243876d1803 0x2ffc0d58a15179e 0x21b25e7c1ab0702))) (q (q (w 0x13c09c4c038c12 0x2f3e0d58bcf180b 0x13c12b875107e9 0x60c1a78a150272) (w 0x2f3c099818701f6 0x2f943a1808b0356 0x18ec31f84b716ca 0xc245d1808f0c82)) (q (w 0x121431c408b97fa 0x1bdc35387690bd6 0xb5450a8bff06fe 0x1854375408f96f2) (w 0x14e629c87750dfa 0x1d0e048879f0c39 0x107c27f834f0536 0x1a9c2f586330a72))))) (q (q (q (q (w 0x2f9404781b10772 0x190431d863f096a 0x2de416a8ba3128e 0xb5429c8bee8eeb) (w 0x9440fb823c8a73 0x1cc45fa805b1676 0xdf41bf86f70122 0x2eea5e7c2d517e2)) (q (w 0x94417c82fb00b6 0x1d0c14d829f069e 0x2f3c35385eb0c66 0x14e420f868709fe) (w 0x251c25a84b717e2 0x13fe0d882d51746 0x2fd43868aff13dd 0x2fc45bc86f70dfa))) (q (q (w 0x1c640ab474385aa 0x185414d8767069e 0xdfc35385eb0c66 0x125429c84bb0e86) (w 0x13fc32486430926 0x2e8c4a3808f0362 0x23e3ba8b7905aa 0x12ea27fc1ff0499)) (q (w 0x18e429cc43b0872 0x23c35385eb0e33 0x2ffa047c2d5128e 0x18da3a1c3810352) (w 0x23c3bac46108ce 0x24b2047c2d50e86 0x2f3e49c8aff8d9a 0x24ca4c1c9831181)))) (q (q (q (w 0x260a5f7c6cf0da6 0x22c5e78bef011e 0x23e0dd81388117 0x15459f8bef1306) (w 0x7cc03684430116 0xc6417e83448117 0x8ac4304443862e 0xed41a98b070886)) (q (w 0x8ac4364bf5837e 0xed4603c3530886 0x15a42cd4bf597ea 0x1d9c373851b0dda) (w 0x9ec2ed825703fe 0xa1c126885b053e 0x110c0bb821500ce 0xc243e0881d1156))) (q (q (w 0xc0418b42578bd6 0xa1c03c87a304f7 0x1b3c47c4c09934e 0x18e4319847704ae) (w 0x2f744a386a70bd6 0x1b3c47286e084af 0xa7c0fb84430df2 0x94c12882150082)) (q (w 0x11f412b81ab0262 0x3b406f86390c66 0x1a9c2f58bdd17fa 0x95e4a380e917ea) (w 0x216c5fec28702ed 0x5da605c81d0886 0x1b3c41a88731812 0x120c12b4c099816))))))))) (q (q (q (q (q (q (q (q (w 0x17ac60482cb0c72 0x251c5fa8bdd0d4e 0xf409b425781d2 0x146c2cd4bf5807e) (w 0x2b5c17988929813 0x53c5e38ae2981b 0x206c37c81710e7e 0x2ebc1848b010f7a)) (q (w 0x2fa46068bab176a 0x184c5ae473f8d06 0x18dc2cf81f70ace 0x120c12982510b3a) (w 0x21402a81bd05ae 0x1b645f48c0d0e7e 0x1a0c5da86ab0b1e 0x2c04451473f8cba))) (q (q (w 0x93a571cbe911b2 0x2b8c36c4b5d80b6 0x1a0c5da86ab01da 0x176c1a74ae38cba) (w 0x1acc0a7861b181f 0x1b841c881710f32 0xbf456b88a3105e 0x8540fb831705d2)) (q (w 0x3046341825304a2 0x1fc345868d1129 0x5dc01986a7134e 0x22cc2218c0b10b6) (w 0x26f43af4895903a 0xbcc1c8814f0d66 0x20bc46c88a302e2 0x12b4292889517d2)))) (q (q (q (w 0x2cc2ce859f0ace 0x304404486830592 0x2140448055037a 0x19744b8873f15c6) (w 0x37c074858f04ae 0x106c30e425781da 0x2443b4879f090a 0x118414f803d0dee)) (q (w 0x18cc59d8253049a 0x110c2f582150c72 0x1b3441a473f8d4e 0x29c0414971905a) (w 0x1cfc143845b0066 0x25c40bb86a70886 0x2fbc4c182d50e86 0x94a39fc947179e))) (q (q (w 0x110c5ff82150262 0x1d0e1da838305aa 0x110c10a8b3b115d 0x23545808bb092e3) (w 0x25c24dec6d317d2 0x1d0c4de88950596 0x225632e8683176a 0x17ac31c848111e1)) (q (w 0x110c32a86d30d4e 0xb5c1298215062e 0x6244ac89500aa 0x74353815d0d16) (w 0x269c03f8229050e 0x2424436817702e2 0xd4c45d49bd905e 0x22543888443137a))))) (q (q (q (q (w 0x3a407682570e7e 0x22e03681f30116 0x7ce1c081ad17fd 0x95e126802304a1) (w 0x5dc14383530fe9 0x1cfe3fd86a70886 0x1cfc44ac3510fed 0x1b3c3fd83550fe2)) (q (w 0x2f2a4dec813128e 0x2f0c25a8ae397ca 0xcc03f8af89763 0x269c221868b0d1a) (w 0x1fdc3f8873f02ee 0xd4c3fa835106aa 0x1fe239fc3b5100a 0x1be257cc39117d2))) (q (q (w 0x2f2e31c8b550906 0x1a340b889f11689 0x1b4c2f586a70ca6 0x2d16404866f0ac6) (w 0x1c6c29281c30b3d 0xb5c31686f71686 0x2d8c3098b451796 0x1fc457c86b50d66)) (q (w 0x1a0c40187a90ffa 0x19744068baf1756 0x2be63fd86d31016 0xc4411982150499) (w 0xe443fc8339065e 0x6dc2cf4b4586f6 0x184c3148b43179f 0x19345a286b50d66)))) (q (q (q (w 0x17ac22086a70caa 0x200c3d487fd1796 0x2d165d78bab0d06 0x8ac605c6090b85) (w 0xfb45a282cb0fea 0x2e5c57c898d0a52 0x1b4c405865d101a 0x184c54c4b458ff6)) (q (w 0x1b8437787670df2 0x12dc25d84950a4a 0x87c30485c307da 0xc343fa82150432) (w 0x2d143fb82ed06b2 0x200c3d487fd172e 0x19744068baf1756 0x26f43fd86d31016))) (q (q (w 0x1c2407886e0968b 0x3242b3810d15f2 0xc8411b86b516c6 0x1fe417983910b72) (w 0x1a0c3d487fd17d2 0x1b4c405865d175e 0x1a3457d40f18ff6 0x2f3457cc8050d16)) (q (w 0x1fc40bb807900fe 0x1fdc1ac80f30fea 0x1cfc4de8b4501e2 0x2cea045c06d0116) (w 0x61c09940f1842a 0xce4188473f8356 0x4b412849bd85fa 0x2bee11b82f5064a)))))) (q (q (q (q (q (w 0x2d161cc83970df1 0x304616582d510b5 0xd0a609c66110e9 0x30561ed83d70742) (w 0x2cca60bc9470d49 0x216a599c8770c12 0x6fc5a04c199652 0x2ed42998ba31742)) (q (w 0x19745d58a850d06 0x1e240a98ba49683 0x14e42428613142a 0x2e8c34186390c66) (w 0x2de4378876f0df2 0x2ca65948c109837 0x15dc30984910e79 0x2ed435a86b31786))) (q (q (w 0xf5c594473d9746 0x1aa42f58c1b0576 0x2d0439e837b0706 0x14cc37887830df2) (w 0x2ed45428b791756 0x2ae25a0c65d0d06 0x184c593825f0432 0x1ad4359834f0b26)) (q (w 0x55c0df8bad0e66 0x2e5c0d987130e2a 0x2e8c5d085a30c92 0x2eac5da85330df2) (w 0x1974542868316f2 0xaec1eb8b328b47 0xdec35485eb16aa 0x2e5c5d081bf0b46)))) (q (q (q (w 0x2ed429986f91746 0x2eac5bc8a850d06 0xaec1eb45a38cba 0x17ac5998c1b0e2b) (w 0x1cf41bd83830d52 0x1bc43c18b410b46 0x14cc5bc8a850df2 0x19743418bb51756)) (q (w 0x25c659489708b47 0x27fe5b589ff1035 0x16e4580812d1661 0x25c45f48c0d13fe) (w 0x1a2c3468317042a 0x1a9435487430caa 0x1d0e32e8683176a 0x25c6345868d1659))) (q (q (w 0x1aa40bb845b0d4a 0x3a407687431032 0x168e60b85a301de 0x723a1c65f1399) (w 0x242400d80110032 0x27fa593c60713ff 0x1a345934b298c1a 0x2cce35486a50d16)) (q (w 0x2d0602a81af0271 0x2caa5aac2c904a5 0x2cca5d0c68b0d1a 0x168e045806d0b46) (w 0x1a2c402801115f1 0x1a943038af98d1a 0x22e04585a30d52 0x166c29d84fb00d5))))) (q (q (q (q (w 0x18443b986cb0ac6 0x18e431986f908ee 0x17ac306860513aa 0xdfc44e86a70cda) (w 0x2ffc433837b06fa 0x6fc0f9835306aa 0x22d448c891b05aa 0x1f5434486cf0d9a)) (q (w 0x1aa0f9c8fb11fa 0x2ebc5e5406b91fa 0x22d436989191756 0x1ac16584fb06a6) (w 0x182430388671236 0x23343ea85eb16fe 0x7cc490865d11f6 0x2cce507806a8b47))) (q (q (w 0x20a45d6c1b117fd 0xa42599c3831666 0xc4422a8bc38796 0x2ccc45a822b0b86) (w 0x1a2c346806b0caa 0x293c4764b338d4e 0x2cec4764c1d87da 0x246460e85c3042a)) (q (w 0xb2c1a988b50da6 0x246c4908b3310ce 0x219a0f9c1f30b46 0x20a22d1c3590c12) (w 0x170a599c0e7141e 0x2ccc1868215183a 0x1a9c345868d00d6 0xd4445a86d31232)))) (q (q (q (w 0xd6443382ed0b46 0x7ce0f9891b1106 0x1aa2d1c073135d 0x1a94345868d0c0e) (w 0x158c35a4b338d52 0x201c0f98b32983b 0x217a045c06d0116 0x244400d80110032)) (q (w 0x28de51b848483e7 0x110a599c29b069d 0x30861da8c1f8456 0xbf419c83a10661) (w 0xce41d0832e9847 0x309e3368c2585fa 0x4ca614c7990c39 0x229a615c0df01f6))) (q (q (w 0x30b65c885b917d2 0x24a4453866b1845 0x308e07c81030202 0xbcc617c38f0645) (w 0x308c5f488a70cc2 0x30ce19c88a69863 0x30d61bd839107a2 0x30b261bc25f069d)) (q (w 0x30b6618893f0cba 0x2f7c618c7011189 0x197c3308be5096e 0x2f7e59f86470c7e) (w 0x2f7c61ccbed11ed 0x2f7e355890f0fd2 0xbfc0bb807910bd 0x3a418b88330602))))))) (q (q (q (q (q (q (w 0x1b445ef89309877 0xf2c5b04c3d917e 0x1cf41c88c35114e 0x163c37e86f90efe) (w 0x19743418bab0a66 0x30ec61e893f0daa 0x243c3f48c2d0456 0x247c61088bf0612)) (q (w 0x2d86036808b1022 0x94238cc5f70e31 0x8541294b7b96f6 0x30fe30a86329877) (w 0x2e945f88a1507e9 0x1d9c2498153096e 0x1bc460d874b0bde 0x2eac299858f0dee))) (q (q (w 0x24fc36a865d0d06 0x243c1658719187a 0xc9260dc7e911c2 0x198437686e30472) (w 0x9c41a74c3d85e6 0x1b4449f8683186a 0x1545e482531262 0x53c03386e7187a)) (q (w 0x5dc33082f315f6 0x20cc1e588a702e2 0x37c0768b1b17d2 0x23843f48c1b01d2) (w 0x22fc1658309121e 0x21c41a988bf185a 0x22c408891f16c2 0x30c45de4b1b80da)))) (q (q (q (w 0x23843f4865f1872 0xc3410c821f121e 0x2d860778b3f05da 0x1bc44d986850ecd) (w 0x2fdc5b08c1b9872 0x23843f48b97167e 0xc3410c821f121e 0x1bfa616c0ef05da)) (q (w 0x1b4449f865d0a66 0x1c02618c8bf1262 0x4d44f386e701fe 0xb0c1258bbd0dda) (w 0x243c47087e9185a 0x87c10c8c31167e 0xbb41a8835b061a 0x17543194c2d81de))) (q (q (w 0x2894342834f0bb6 0x92c373818317ee 0x1cfc52b8c2b0266 0x30c45cb8c2d0356) (w 0xc341ad821f0432 0x223407782ed06a2 0x243c47087e91636 0x1b40458811123e)) (q (w 0x1cfe0df8bfa8bab 0x2c6e1c081a90779 0x24da542c65d1509 0x9422eac08b0baa) (w 0x1d9a0fbc25303ee 0x190c342868717ca 0x2fee60f88708d0f 0xd4444683b506a6))))) (q (q (q (q (w 0x30c61a98870985b 0x16c261ac07302ed 0x2dec09b4c398afe 0x31060dd86ec96f7) (w 0xf52616c08b1859 0x2d844468c438672 0x2a725b0c661114e 0x24a45b089310afe)) (q (w 0x198445383a10cbe 0x2d861ac888c953b 0x29041ea88710672 0xf5c15d8a9d02f2) (w 0x244433088a70742 0xc245ef4a9d8fd6 0x86460d4bdf927e 0x2234176830d043e))) (q (q (w 0x2fdc5cb8b3f17be 0x2f7e48788e10fd2 0x23da547cae7151d 0x1c040278bf10826) (w 0xc8c190823915d6 0xe8445382f31486 0x29c17183d706f6 0x243c47087e9151e)) (q (w 0x1e2260dc7eb1222 0xfd42f784b70926 0x4e4242804f0c72 0x13d2622c719142a) (w 0x11c42d885b50afe 0x54c3c485ef0c72 0x1da43438c45174a 0x1be437b86f10e9e)))) (q (q (q (w 0xf520a9c7190dda 0xdec1c687199866 0x310e1d08c42988b 0xaac494857f0d8d) (w 0x4d405283d7020a 0x29c02a8ae7135e 0x2c8a573c7eb1222 0xbcc5738153188a)) (q (w 0x306c4388c43114e 0x243c47087e9123e 0x24dc49888bf1022 0xd6460d887082a7) (w 0x2f7c4988153111a 0x22fc49b893f153a 0x2c520a9c91f1022 0x15fc2d888f708e2))) (q (q (w 0xc8c124892915d6 0xdec17983211486 0xce41eb8931114e 0x238418486990c8e) (w 0x22fc49f8a9d121e 0x305416b82c30576 0x204448f81530576 0x54e49f8937117e)) (q (w 0x229c0bf82f30645 0x191e6118c430266 0xd644388a411829 0x54c0bc8647111a) (w 0x24fc54e87eb1222 0x247c40888bf126e 0x191e32a831682a7 0xb9415586690d86)))))) (q (q (q (q (q (w 0x24c41eb8215151e 0x1545e489af04a6 0x2bec3738c3d014e 0x244448788e10fd2) (w 0x37c49b8a9d0fd6 0x229c0bb806701da 0x223407488331886 0x168c4384ae781de)) (q (w 0x244415d82cb07ae 0x308c61745a38fd6 0x229c17985a315ce 0x223441981771886) (w 0x2a740a980ef01d2 0x22fc408891f127e 0x23845eb4153926e 0x19745d5890f0a66))) (q (q (w 0xdec1c887188b47 0x1a0c45f85a30e7a 0x14cc37e877f0df2 0x243c3f4865d1756) (w 0x1c6639282208b47 0xd3c36e825304e2 0x2c041c88afb00aa 0x1fa45f488a705e6)) (q (w 0xc24341890f11c2 0x9c645f80ed01be 0xb5c34c8b011865 0x20cc0b8814f04e2) (w 0x23842d180e901da 0x9c632e88bf121e 0x87c10c89b30dfd 0xbb4186853306b6)))) (q (q (q (w 0x243c138888d01de 0x9c632e8bab0d06 0x4dc299c05b11ed 0x1a0c1388b911772) (w 0x247c49b81530cba 0x2bac19141539022 0x8dc12642718642 0x13c4fc45a3842e)) (q (w 0x1bfe2d186e70d33 0x1b40458c2d02a5 0x40c099408b8baa 0x1756162873e82a7) (w 0x1bf4207877f17e5 0x20da39ec02500be 0x1cf458d82cf173a 0x205435385eb13aa))) (q (q (w 0x18fc32f84b716ca 0xd4441c87b1108a 0x6fc09c8b97128e 0x2644087473d8baa) (w 0x1c2c00080250e7f 0x27524d9c6ed00be 0x8ec19049f994c2 0xc179837d153b)) (q (w 0x1bb4397805f1366 0xbe42db864a95cf 0x1e2424880ff11be 0x28a42ce85250af2) (w 0x1a1c573805108fa 0x1be437e86f10efe 0x2e5c41f87b1108a 0x17540df8139143a))))) (q (q (q (q (w 0x1a1e25086588bab 0x1a9c30686051692 0x20ec41b866b05fa 0x54c08082cf1096) (w 0x1cf44fc85d51636 0x1b3442681bf143a 0xd4441c8855128e 0x1dc44e8808e82a7)) (q (w 0xd5436c86b50b1e 0x1a0c5d58383150a 0x21140a986ab0cba 0xed442788530f62) (w 0x54e1a98836811f 0x23c0748815173a 0x1fcc42983511072 0xbcc1c88a9c811f))) (q (q (w 0x4cc02f89b30006 0x2eac376872f0272 0x89c3ce45d58cba 0x1acc1c8883a8e7b) (w 0x14945a1861317d2 0x1a0c41f8a290b3a 0x2eac3d8884508fa 0x1c0420a48df8cba)) (q (w 0x16e4082812f1367 0x1ec446f8be91076 0x11f432e8baf1756 0x6f402b8138825f) (w 0x1752097c843025e 0x18dc358847d0b2a 0xb6c5fb87890c26 0x1a0c37c86f70e72)))) (q (q (q (w 0x2e5c32e8baf1756 0x10843c985fc85b7 0x14945e586370c26 0x6f409c859f0156) (w 0x20e41ac82db0906 0x1ec44228b97025e 0x2ebc5d5883d107e 0x9bc5e5412f8cba)) (q (w 0xbcc1c8834f04ea 0x20dc0a7883b178e 0x20545ce817117d2 0x4bc07780e91072) (w 0x19743418bab175e 0x1b3c3698855109a 0x2114427808f107a 0x1fcc429883f0f62))) (q (q (w 0x18340a9408f9092 0x1a94345868d1692 0xce441d426f8d52 0x9d61bd839107aa) (w 0x2d0c5d782d11795 0x184c2d8884d0ace 0x9d435a86b30ac6 0x10dc515860d106e)) (q (w 0x1a2c34685eb1692 0x1ec442286a50d52 0x9d65d58683107e 0x1ad436480a70ee1) (w 0xf5c1ed837b0686 0x1aa441b8815050a 0x2a14097835906b6 0x2eac13a883901de)))))))) (q (q (q (q (q (q (q (w 0x20f460b865d0d06 0x1ec442287b304de 0x1fcc0478853108e 0x26e2047c84f1092) (w 0x22c047412f8742 0x2e8c4be406d80da 0x185437b408f96f2 0x1da4373878901f6)) (q (w 0x18cc242876d0ed6 0x18543c440fb8c72 0x9be0e48ba50e3a 0x1b9c17d84950199) (w 0x285c2e140cd8eda 0x33213ac5eb0d2a 0x27bc09a8485009e 0x2c4137817d02f6))) (q (q (w 0x216a066c6390c66 0x17561b082db983e 0x1ce623084670c61 0x2a1402a8a3715a9) (w 0x2eac5fa8a150272 0x13c1fa476d8cba 0x237e50a81390976 0xfd24fcc9e30f79)) (q (w 0x19246074a1d97e2 0xfd424284b70c62 0x60c36e874b0ed2 0xb0c5de8c2b030e) (w 0x4cc50a8bf501f6 0x3ee09c8055009e 0x28ae0c38183069d 0x18e412582490409)))) (q (q (q (w 0x28ac37b8769090a 0x16dc12e85df0c2a 0x28545fa80fb05f2 0x3ee09c80550266) (w 0x18c431c82c30c39 0x1e243cf876b090a 0x28543b680fb0842 0x121207dc13900aa)) (q (w 0x22a2102c6391676 0x228435b876d8da2 0x4dc3718189030e 0x2a76242862d00b6) (w 0x2162573c661112d 0xba417983170456 0x1dbc16b8484962b 0x175c37786330c62))) (q (q (w 0x2c6e573864b0b6e 0x2a7418082ff0f01 0x81418b80790586 0x206c110822b02ee) (w 0x1b8c3b7872510b2 0x2fd418486ef0dba 0x1c02102cbe90e72 0x177c515865f0c2a)) (q (w 0x8142db825d0c96 0x104c09b84170902 0x2c545fa8b1b00b6 0xc9444b420597d2) (w 0x8040fe824f025a 0x93a371cae70c96 0x25f451581ff03f2 0x105c24081f70586))))) (q (q (q (q (w 0x1bbc371805b026e 0x2fa458a82050ece 0x37c07684b1095a 0x7e639c8bf501f6) (w 0x23945f4865d1819 0x14c40fc88d50da2 0x19f434b85270a42 0x237a0fcc36306c2)) (q (w 0x8165d18b971536 0x12cc31f8afb112d 0x1b7c377874b07ea 0x1b8e07680df0ece) (w 0x96c151838d112d 0x1d2c36e86f7046a 0x124c2b484b3143a 0x8d607680df0dc6))) (q (q (w 0x96e1f183df0965 0x18bc1028be90469 0x2fe458384830c52 0x17cc5fa89ad0b36) (w 0x8d634a825b0bda 0x240c5da86d11225 0x124c3a586df0547 0x96c25a88df0c7e)) (q (w 0x1e0618088208dc7 0x8ac0bb831700f2 0x25f254dc8591036 0xc9416182d7030e) (w 0x2a7611b8afb0642 0x1bbc0fa8a9b0cc2 0x4b41274b1b8ece 0x7f454d8325025b)))) (q (q (q (w 0x1d2c36e81f50402 0x2fa457383f50c96 0x1be412f8a2a9647 0x88459d82c305ae) (w 0x1b7437087350e4a 0x4044d947358dce 0xb0c16b862f020a 0x1cd40fa81f71536)) (q (w 0x12cc591805b026e 0x2fd41848b1b0926 0x2c5407680df04b6 0x2ed448949b397d2) (w 0x240c44c86d10cc2 0x8d43718be91366 0x7e42f985ed0d2a 0x7e61b183610cfa))) (q (q (w 0xb0c5f6874b1439 0x166211ac97d0dbe 0x8d24d9c46108ca 0x96c5bc84bb172e) (w 0xb0c0fb4a2b9366 0x1c0254dc6dd0dee 0x11f44f385990aca 0x2a6c3a583f517da)) (q (w 0x96c58d84930966 0x28ac07680df1366 0x1ef433089e29537 0x4c45f48b151536) (w 0x1a5c2f985ed1456 0x19f429381ab037a 0x228254dc36306c2 0x4d412483270eda)))))) (q (q (q (q (q (w 0x2e94542817f02fa 0xd3a3b6cb790586 0xbe40bdc17f02f6 0x18cc066826f0bb6) (w 0x2282137c73916f2 0x2c8e3308a270da2 0x1ce4591876d04dd 0x2f1e0588638973b)) (q (w 0x16c2424bd785ae 0x1e240fb876b17bf 0x1db45ce8639019a 0x1a5c39c852117ae) (w 0x2e8c5bc8b230cfa 0x28740be89ee819b 0x1db6591876d0392 0x7dc50e8bf10e69))) (q (q (w 0x1cd602a82d7026a 0x1b7c391874b0eda 0x124c24a8b790ece 0x1a5425d84b50c92) (w 0xd8c1b080cd0bda 0x2e8c33e8b230546 0x1db62f98696819b 0x1c6c0e44b9d8a62)) (q (w 0x16dc2ee86dd02f6 0x1484256864b1636 0xd8c5ce869717ae 0x3b406f867d181a) (w 0x17761b08b1513f2 0x216436885b910e5 0xfb42e1822b17ce 0x1a5458d84930966)))) (q (q (q (w 0x27e42ee85eb0bda 0x37c076812b162a 0x2c8c1518c0d019a 0x17540fc8a9b17d2) (w 0xd8433e8b9d0612 0x6ac51540cd86c6 0x7e64d98b3f040a 0x81618c828107a1)) (q (w 0x9c41c786e71879 0x3ea151c66105e6 0x148439c8ba3173a 0x1bea07dc67d0d2e) (w 0x8845f884b70c92 0xb5c0fb825304a2 0xe844df46fb80aa 0x14de3b185368e37))) (q (q (w 0x9423b1c6130d65 0x104a4dfc2c30472 0x23b41f68a2b80b6 0x40409b4a9b8b86) (w 0x1b241024b238356 0x1f22102c0730672 0x8ac18b830105fe 0x219c414817700f2)) (q (w 0x3345f9c36106c6 0x1cfa066c06d06ae 0x13c5de83f5000e 0x4cc09c874d0e16) (w 0x2e9437c86ed142a 0x186630c86b2800f 0x13c2bb875d1321 0xe4c50a81390d6a))))) (q (q (q (q (w 0x2a1432e808f0392 0x1e243bd87670e46 0x1cfe24984b28727 0x170a3aec3571175) (w 0xbfc00e49918456 0x1e45fbc3170602 0x20bc43681770456 0xc0417f87a2981f)) (q (w 0x5dc1158079062e 0x303a60ac83510e6 0x5da60dc36306c2 0x20d44398205840a) (w 0x197451387ef122a 0x308e39d82de983f 0x1aca615c391069d 0x33460d4c2d8722))) (q (q (w 0xd7443b40cd80da 0x16dc3734c3386ae 0x1c2ef80df01da 0x62c1c8834b0dda) (w 0x18cc35886b305ae 0x223c32e8bab0c26 0x1a5c29388870da2 0xed433e8b9d0bda)) (q (w 0x21e43dc83631866 0x3ea003c35d10fe 0x149c5ce839317ae 0xd2e33e86970a42) (w 0x294131862115b9 0x56436480191482 0x2a743e2887502ba 0x1e403f81f505f2)))) (q (q (q (w 0x5dc0b886e700e6 0x19741a580df01da 0x221c51286d1111e 0x2e7434b85270a42) (w 0x215c61983b50cfa 0x21fc43c87b906c2 0xd8c40c88810f76 0xfd2310c00706ba)) (q (w 0x8d43a581ab160e 0x1a3c55e42358dbe 0x13ec2818b2d0ac6 0x196c31f84b3046a) (w 0x3b443f88790f72 0x98c2f44add83f2 0xcdc052868f056a 0x5740ac80cf0032))) (q (q (w 0x1f1443a866b01aa 0x7d417c8a9d110a 0x1d9c11a86ef151a 0x1eec43f88790f72) (w 0x7e407680df1102 0x1b8436e8258846b 0x2940ac87c503ea 0x221433586cb0c46)) (q (w 0x158c2b485650d1e 0x124c2818b2d0966 0x26bc56e823509f6 0x1e403f814f1792) (w 0x5dc0b8806700e6 0x7e436a80df01da 0x21fc43c87b90b1e 0x1bba033c8810f76))))))) (q (w 0x1d9c02a8bf103ee 0x124c24a808f015e 0x12d425d8a850dc6 0xd3c31584fe846b) (w 0x12cc2f90d66 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,5213024964336018519841994155827225),(4,14942159955973048942596),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,89070240825456),(21,3136275280045185146885),(46,9740205143287027277828),(47,193140408490553001469529890820),(49,9664798852),(50,10201727113),(51,7095844579916532582863163426316897683209739823034000102088271534273929241),(53,1053962173800874068),(54,990908476992716924),(64,918842636349079693),(69,8117522243524337041449),(71,17614096571487847502423012084151386128),(72,14942214005766452543494),(79,12886352031),(102,5213124025835511747864939695775769),(120,743134073912107033),(125,20771641885508445784026510711901593620),(133,10256632915856673923090),(134,10256777031044749778962),(135,10256777044239291965458),(144,819742003801809042),(145,963857191877664914),(146,963870386419859607),(147,963870386419851410),(150,1512804170622910521365),(151,77380661420837475383255223),(169,11543257128),(189,549466645148737567),(231,8301962670360853979270),(239,11252865191024542220294),(246,1008911880453062808),(249,1135035763589218428),(251,26391030816776),(252,2292174757820812967936390573793300),(258,4462640202436976189925140146135174),(282,105733360431565962295490112498294353075557468090462197438222598150),(285,1324083581899038754),(286,1324087980348203042),(290,100067236438178),(299,26391030841349),(300,21103969179245190433562970584969928730),(301,6174711875),(311,50193564160383723174914063845899701671239753224703780270798700560),(312,19607695129203419520865495694713159684),(314,738659065681059860),(317,12148048019),(322,8744747580174739177629),(337,164709626901468338884109904173419689197572),(345,4989982849411836513297456413409414),(365,864790644458520620),(410,7010591510958393573526),(421,95044101796695189120003922086430112370919821849862164),(450,436896996973273119),(453,119688341966159519812812806),(457,6378283311529443164649741053907140589310390696158908475670544),(470,139650863194294),(471,1825580282690812405835944039596036),(494,89070240825411),(498,222108463161378),(499,887298196832829572),(500,109412279795844),(501,950348591616016516),(506,1459208065542299652),(507,1459212463857246212),(512,116561924366468),(514,21878079559),(515,21878194247),(516,14362927238),(517,292183169190877664491053064261),(528,14942340130748496445506),(530,923326993851793540),(535,986377388634980484),(536,1058434982672908420),(538,128657491853447),(545,105565264314520),(547,436862909092601864),(578,12396644407632368042000),(579,12396716465226405969936),(581,14027423888),(582,15034097808),(595,981902380739747986),(624,999917878962077846),(627,1153045214162182304),(644,9445881518899032973502),(665,1134975278569955337),(667,2150173130585465956269840052797468),(668,46734680629268),(698,21103644603738431038246131263311314950),(699,12913153249393756520478),(700,12913288357382577635358),(708,1008928926708973726),(709,1144037465621479582),(710,1144036915530088606),(721,247724370804678691),(732,8523276310),(746,864790644459020352),(750,90511891222439564546080028332801835682387016928194608398191501333),(780,4686022498755132506159),(781,1648379043718709294),(782,1648386740300103726),(784,349846830615838732880122433121625028501529),(787,139654017663150),(803,16845807780),(835,1126035161471443122),(844,216197523877076997),(859,69826371108926),(860,46733808001044),(867,1153061708313116862),(868,7600927858112060326022),(878,14351864145614343290884),(879,14352044320389790793794),(880,14499438098204019703812),(882,8670771450496058425507),(883,14647012050793696116740),(884,14794586003383372529668),(885,14794766178158820032578),(886,14610172612439680614406),(887,15089733908562725355524),(888,15089787958356128956422),(891,14351918195407746891782),(892,14462598659850004201478),(893,2403171520020486393320108790623194636822593844760098799633),(894,14794640053176776130566),(895,8052280037359399938320097612021766),(896,3173159761542367019014),(897,3252501),(899,2662679),(901,3252503),(903,3350807),(904,1157564205408059488),(905,3219739),(906,1153027620230922289),(908,14314907612570974437380),(909,9408708773487305965718),(913,3350817),(915,3252517),(917,3350821),(919,3252519),(921,3219755),(922,133291996287078737028888998493368394116894732264196482501213036550),(924,7584186447),(926,815242252062326824),(927,50583642480708),(929,544987237797502998),(930,75566940325728392431321220),(932,89070240825351),(934,3219781),(935,3252549),(938,3252551),(939,3285319),(940,3318087),(942,12885926000),(943,33854018603825024037568558),(944,53331616079897),(945,4686022498755535527998),(946,218260172464162),(947,15053020595190753755202),(950,563017031214661709),(952,168796006655774282597646573956035632037894),(953,3219805),(954,7583948848),(956,3187039),(960,6715430092779994251318),(962,3187055),(963,3219821),(964,14499618272979467206722),(965,3285357),(967,113810326306948),(968,89070240825416),(971,774708206148550700),(974,89070240825384),(977,1144003375592931454),(978,729668911339962396),(979,963859390498111574),(994,810737003167514676),(996,954852191243370580),(1003,864780198695960640),(1007,1008895386771816544),(1010,1153060607593128056),(1023,729666712316706840),(1040,819744202422255670),(1056,89070240825464),(1071,1134996176338190460),(1085,423386199433338905),(1098,98966247579672),(1110,66498779337624996866474116),(1122,4169401049959085973529),(1124,531458844581601302),(1125,120960574849203),(1127,527418074038609775691406917768),(1129,990909030104408205),(1131,1148555359772565674),(1133,138003475005653),(1135,802212953887066343250090729492),(1137,571991241227911206),(1139,11544002625),(1184,11543707713),(1185,508960089374457885),(1186,4353854987593344016406),(1187,16980598910),(1188,9445746381771072995485),(1189,2150158270771006118228631549427716),(1190,105565935550609),(1191,9076798003793328914582),(1192,1582191371073917402547305542893572),(1193,8707917141872414662796),(1194,108307600261140),(1195,8301962680807086891142),(1196,563003286043754525),(1197,8707655931444088512657),(1198,121504424476780),(1199,8301962670360853946502),(1200,120960776315027),(1201,9076798002144061595846),(1202,1139548160517644445),(1203,572010485164728352),(1204,100065961246871),(1205,137453383598258),(1206,129756667609221),(1207,436900846606229533),(1208,1139548708125704244),(1209,12349513875),(1210,9076770979996407218326),(1211,140754603188460),(1212,1153060609606721693),(1213,118761551708229),(1214,2150158270771006118235229424582662),(1215,572024230804963383),(1216,16577396917),(1217,9482765970154007035968),(1218,954858789118541908),(1219,139104060407987),(1220,140754468946093),(1221,27204003916433218269806615),(1222,436895897662758932),(1223,9408839395470833500310),(1224,129755526897837),(1225,8302007716801951219848),(1226,120960977666261),(1227,101167217803427),(1228,7121271975400382447766),(1229,436889300727111688),(1230,9445881521099196866743),(1231,30240126828564),(1232,1153061709319864540),(1233,1153060609605869661),(1234,101167217877155),(1235,12148121763),(1236,138550008356917),(1237,1134990673343586328),(1238,563003285440167968),(1239,9408767325230800699526),(1240,106115154485426),(1241,6510313551),(1242,572024229395619902),(1243,1139529467410686109),(1244,9445881521098324631742),(1245,9408979025751650787518),(1246,106115154485412),(1247,508936997617082376),(1248,247722721268752392),(1249,140204713017537),(1250,1582191373794443236556237485244420),(1251,725165861937872960),(1252,69825297104947),(1253,40136872591377),(1254,531476438915391510),(1255,139653010940059),(1256,35738288791561),(1257,508966138030718993),(1258,508966138030858257),(1259,1744450650320982405170890815881220),(1260,1076457628526428294),(1261,990912329042010308),(1262,62266432002194838129868934),(1263,139102919499972),(1264,10773146265066383122436),(1265,64874877435911),(1266,74356870835014338048475289),(1267,508960089106333704),(1268,135255903486023),(1269,135251071197255),(1270,74355062734282909073047600),(1271,328785314464317460),(1272,14631002263),(1273,15704875175),(1274,531454995955310633),(1275,8707786537483153735837),(1276,100063477383175),(1277,129756667945124),(1278,1153060607593390253),(1279,128657491853424),(1280,129756130738317),(1281,382835108740366361),(1282,15839035461),(1283,15838257189),(1284,50583374045204),(1285,990898031430934668),(1286,382851052867067929),(1287,990904629574500509),(1288,8117549265122504188050),(1289,8117490736470296862873),(1290,328785314934104084),(1291,108308070047764),(1292,3578997135614385790996),(1293,74356870862036485904154777),(1294,97925795618181276546441241),(1295,75319768064036),(1296,3579096243393221804052),(1297,74356907868128918665355417),(1298,14610298737421724516418),(1299,139650191532151),(1300,508960090381426720),(1301,328801260268757017),(1302,3579051196402905620505),(1303,12148162597),(1304,12148162733),(1305,1144013823100829761),(1306,164709626901468338884109904176167998504964),(1307,1947311891813782304172406491709446),(1308,8707786535833684967581),(1309,122610177499282),(1310,120960574963917),(1311,436899746758762521),(1312,7600927850414807957638),(1313,391847256133091353),(1314,91818415226921),(1315,9076766473646993752159),(1316,414377898519330836),(1317,7231862335960697806933),(1318,508960089106317320),(1319,4169401049958951755801),(1320,106179065725941981353646033718396168765444),(1321,67626139820052),(1322,563003285440184340),(1323,382835107532316680),(1324,118761551593651),(1325,7969952814327645249700),(1326,1139529467276443805),(1327,531454996156563478),(1328,139104999932013),(1329,9076653868811560337447),(1330,238708374383042568),(1331,1144019866925113397),(1332,1008927277105840280),(1333,9335061424724707090584),(1334,995381289220677764),(1335,5152341173534668555024111376777366),(1336,247711724743057416),(1337,391843405828882440),(1338,713079154663467799570886598672),(1339,990887036314656913),(1340,572025880072405054),(1341,9076770979996205047831),(1342,9076798002144061571095),(1343,508966138030923824),(1344,9298217482222181187788),(1345,531472590490353686),(1346,572023675210113044),(1347,87971467460635),(1348,9076793500193768792262),(1349,74357129233564152391475347),(1350,50583374045252),(1351,2854842510815179141002500113578596375842398256),(1352,1153027619291398207),(1353,117659958976631),(1354,9298226489421435977940),(1355,130300517498972),(1356,508967237542289425),(1357,71334445515386897232633881),(1359,9445881521099734081726),(1360,139650796011665),(1361,10662569380665836568582),(1362,1582186419313723367543556622385158),(1363,8191322758108935512214),(1364,135253219131503),(1365,118210788900975),(1366,130856313733286),(1367,7969885235041178214486),(1368,896278454763855880),(1369,138004682817702),(1370,130856313733159),(1371,999917878962176150),(1372,414377898519330841),(1373,69827377856604),(1374,9408965512754416566462),(1375,855784546460819582),(1376,9445881518899099844787),(1377,7932955736791659724959),(1378,774687862700204076),(1379,74356870862036485904154771),(1380,4612122914324044087316),(1381,531458844581601318),(1382,563017030879158357),(1383,9408965512754617630815),(1384,631424986976139899958501015632),(1385,8707921645471974850723),(1386,1416251145682946391727679633520972004805820422),(1387,67078128689202),(1388,137453047832754),(1389,738659064875753492),(1391,4501537032622934736915),(1392,1744450644276205706123557501714436),(1393,168797668211071234014984479319514989953044),(1394,508966136889843753),(1395,100063679275080),(1396,414377899861377029),(1397,1582191373794258791633498526580740),(1398,1053962173398220920),(1399,1926992330709070757955680296026116),(1400,5192928283521803088329183917916185),(1401,14757827656764711682078),(1402,122602056810528),(1403,8634058124478226071580),(1404,1139548708125474840),(1405,35665341036674993155678229),(1406,10469965889),(1407,1157565308946219104),(1408,314460346467187013344116736004),(1409,140754468700333),(1410,130299711848496),(1412,8634058124478226202668),(1413,9335119983066211795064),(1414,2150098839976533167854894152990724),(1415,2251510887994791519974630409420804),(1416,4990052185540049432698621602742404),(1417,153825244086824920865670534109678828388358),(1418,100067705249836),(1419,1157564200911495232),(1420,9297974263098257735804),(1421,49759438425534385855006230884832777113643958524623340437332645937057024229380),(1422,277332120402480537225142599686),(1423,21103888034740915520487091319685120006),(1424,114906549289008),(1425,436879402505281544),(1426,4685752248139048673321),(1427,1139541013557887088),(1428,9335119983066211524720),(1429,1053962173263904832),(1430,1053962173263806516),(1431,50583239294995),(1432,508929300297293832),(1433,4501505487631985008666),(1434,25691703033853254710755347),(1435,12961311734124079252163651856108781572),(1436,27223612566436468823339090857851767654379073798162),(1437,328789163828871193),(1438,4427655473586143207449),(1439,436871705521192977),(1440,184663529318678545),(1441,21103644608692609047026881621257224198),(1442,118479416146543790589607942),(1443,91300921726224549449396644689578194371657057188315142),(1444,128657491853352),(1445,1148557009979408577),(1446,1148557007965921406),(1447,23576710133412747406344198),(1448,109406776270916),(1449,109414628065353),(1450,202684525636100104),(1451,21103644608692609157716357112402395142),(1452,9445746397716004733009),(1453,131399223705648),(1454,328785315336847385),(1455,123314344747336099095494722),(1456,138550545711149),(1457,69825498636350),(1458,436895898602283033),(1459,436884902143983641),(1460,4169401045560502591513),(1461,1053962173263822902),(1462,1008892082800304153),(1463,101167217917989),(1464,69825498636353),(1465,1139541012483833908),(1466,10883876259756947587076),(1467,2693463351933144473625),(1468,1677885447),(1469,4989943235028162873250335076589576),(1470,633887566915096829551097151622),(1471,16980467932),(1472,99517748674625),(1473,572024230804963393),(1474,117656267980919),(1475,101167217918125),(1476,869295345544609965),(1477,106115154485421),(1478,11543707701),(1479,101167217877125),(1480,69826907463703),(1481,38387564232374424141430817),(1482,77682560577619534917451926),(1483,53332421550100),(1484,38387564173825979718180896),(1485,135253218680871),(1486,563017031214604365),(1487,141304291393633),(1488,1139548708125802560),(1489,5704802324),(1490,1947304459941199242945950717706246),(1491,119311239938145),(1492,4686022498755535159343),(1493,69826908135471),(1494,4169256928721749909529),(1495,69826908004383),(1496,20605184107797385774398638651963834388),(1497,1926992330709070757955680631570436),(1498,69827176611919),(1499,88858040206233278605443080),(1500,572024230804463647),(1501,188188649182078803550041849860),(1502,115708966186574893959315558650360472059908),(1503,1724210334306181784301373176725508),(1504,141300130111585),(1505,77682191642739159902486668),(1506,34155733401252738070028296),(1507,508966134742261777),(1508,4169401032363879833612),(1509,172882219932017626141809767078320173989894),(1510,139104999932077),(1511,436899746758762513),(1512,292768063391211537),(1513,9372085537603895410732),(1514,9335178522163040223276),(1515,508966134272499729),(1516,508960090515742797),(1517,1157564205408174192),(1518,1157564200911765568),(1519,831924723608161131886698168329),(1520,802219301670051118574847000580),(1521,105784551419031454325391380),(1522,46734747738132),(1523,1008905833407053868),(1524,12953510069),(1525,62129588428848),(1526,4169401049957542469657),(1527,1157564205408174176),(1528,310774765319299077),(1529,8117522255069746012244),(1530,2147688455),(1531,99516809248880),(1532,6510207008),(1533,9298023803794073026604),(1534,8744747577975179051165),(1535,508942496181854240),(1536,1787970838340345860),(1537,139104126631980),(1538,184665178586120197),(1539,864790644458913857),(1540,436900847009046560),(1541,139101375668388),(1542,100063746375747),(1543,8117382631933203546140),(1544,864785694038827049),(1545,819754096349077556),(1546,76774906928160886736912412),(1547,140754468700286),(1548,9445872497404179644460),(1549,990891434562265200),(1550,1004372544080232510),(1551,5152276791282159093406566797639708),(1552,99517413392449),(1553,122105640140007374858846224),(1554,9408947469215358951590),(1555,1148524020133961894),(1556,1765480330611736622),(1557,4686022464116690862106),(1558,572024230805094455),(1559,531454995955179542),(1560,138550008840257),(1561,12886376573),(1562,990887036516016273),(1563,6044460151296605260381442472689690),(1564,77380661308244735920046240),(1565,90712930852872),(1567,508966138701807663),(1568,980472087565787576298069237766),(1569,9445881489759424389280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc402a82d703ed 0xa2c10a8259072a 0x6452080a504c6 0x7d43e2815d02b2) (w 0x21fc43c87b90dde 0x2eac2f588810f76 0x43c09b4259829e 0x2c0437e8ba50e1a)) (q (w 0x12042038414856b 0x15c41fa805b056a 0x124c28184b30ae6 0x9643ad87510ece) (w 0x1cc03c807f029e 0x37c076817702e2 0x223c32e8bab046a 0x1a5403388870da2))) (q (q (w 0x206400386210bd6 0x215c3dc887910fe 0x1a4c1b0835d06c6 0x30cc1da867d173a) (w 0x2a1437d8392800f 0x2eac3b3872b0f12 0xd7444440678cba 0xd744414007800e)) (q (w 0x1b40668007046b 0x3361ab87fa800f 0x1ffa12cc2f31855 0xc5c03c830105fe) (w 0x1fd43f8822b02ee 0xc6215ac36106c6 0x2e1c3fa4393845e 0x140e1ae87f689ff)))) (q (q (q (w 0x1e0368007056a 0x4ca2b4c5271575 0x2ea44be45738202 0x942310c789168a) (w 0xd5c2ea4623863a 0x25f2371c06d0bab 0x8f237dc7ad103e 0x1cae02080910e62)) (q (w 0x2b9c1248327112d 0xce40be89ef026a 0xf5c1ed8ba506f6 0x2f5c13782bb0586) (w 0xd8c1da8b7901f6 0x1a5c29885210a4e 0x9be20e87390cfa 0xd3c32e86610735))) (q (q (w 0xbe42db825d0c96 0x1c4c370874702ae 0x97620e86f90122 0x104c1028ae70bb9) (w 0xec3d687b517ea 0xed4021803d0f9e 0x1ce4293836306c2 0xe6e33e86970962)) (q (w 0x9c22eec2c3187d 0x20843a3c661071e 0x2c5418b830105fe 0x5dc03c822b17d2) (w 0xdec33082708ea3 0x2fa41eb8b151036 0x1d443d788271482 0x1d1c42c475182f2))))) (q (q (q (q (w 0x9743a88be9162a 0x1c6212ec41d076a 0x1d1e12987198dba 0x15416b87af83ee) (w 0xe6c2ee825d150b 0x9bc06f80ed095a 0xd8c1b08309083a 0x1ce433e86970a42)) (q (w 0x121430e863084bb 0x724046817d13de 0x2f5c38e876b0f32 0x2e8c07d834b0f12) (w 0x14c4290852706c6 0x3ee39c867d0d2e 0x9be60686611125 0x1bbc17c8be91635))) (q (q (w 0x814137434b8ece 0x231c3e3885d103e 0x9bc39c834a84df 0x3ec06f80ed0736) (w 0xd8c1b083b504ba 0x19f434b85310a42 0x27bc0be8a1484bb 0xbcc0808c2e8737)) (q (w 0x177617989f4883b 0x303a4fac2bb1521 0x9761b0836304ba 0x1002548cbe91131) (w 0xc12f4a9d806a 0x2341cd817b07ea 0x1cdc3a588df0392 0x1e2421086df0e3a)))) (q (q (q (w 0x264443140038976 0xc3a58734811b 0x12541f6808d0dbe 0x12ec1b186490926) (w 0x2e8c34a81f9096a 0xed4184867d16f2 0x17cc2fa85ed0bd6 0x236137834a8007)) (q (w 0x1040028221049d 0x1084394808d007a 0x9bc07680df0612 0x264442c400581d2) (w 0x2363308c1f1886 0x1be419c875110b1 0x2cec15d82c307b6 0x1c943a5822107ea))) (q (q (w 0x5ee18486dd0dc2 0xdec37b8155069d 0xb0c1fa83d70e96 0x93c126805b0576) (w 0x192c100820303fa 0xa8c0bd415585f2 0x2c544fc415582aa 0xec3d687b5040a)) (q (w 0xfb404681550f9e 0x37c00284930966 0x16074826f01da 0x3052042c0851509) (w 0x1cc1eb8bb5135e 0x2a440bb82bb0cc2 0x1f44412877510c6 0x1a54042800508be)))))) (q (q (q (q (q (w 0x3a406f80ed04de 0x17b42fa85f30006 0xe2f583090cfa 0x1614f82990499) (w 0x306a046c2fb15bd 0x1c371825d0006 0xd5c45a400380da 0x1b40018bf282ab)) (q (w 0xaec1718a8e8007 0x5f40c4859a82f7 0x1b400182b48407 0x8cc110824c8007) (w 0xc0c36e82130e4a 0xa040ac87c503ea 0xf5c15d8a4104fa 0x5c403c80730d92))) (q (q (w 0x7e406f80ed02ee 0x215c29386970bda 0x22043dd88790f72 0xaec59041f9973a) (w 0xe842bf89490b62 0x197432f888f110a 0xe840bd8948840b 0x18cc4fa86b282f7)) (q (w 0x56452089488443 0x1e403987c50d92 0x1bbc0bb817103ea 0x3ec3b380df01da) (w 0x148410282210c26 0x21e43dc83b50d2e 0x5ec4478b9d10fe 0x206433e81f9110e)))) (q (q (q (w 0x215c3dd888106c6 0x21207dc35d06c2 0x19c4be80df01da 0x2872033c65d1756) (w 0x21402d86f90e9a 0x12d401380df0f5e 0x5e403384930966 0x2eac1da82bb1482)) (q (w 0x30d436440678cba 0x1a542f6806707ae 0x221c0bd888f01f6 0x1ee41b0885703f2) (w 0x22043dd887f10f2 0x2e741b1835d1032 0x65c0b840678cfa 0xd0c1ea83db1482))) (q (q (w 0x1eec1b0885700ce 0xd8c1ae88191102 0xc619835d1112 0x1b411a806d000e) (w 0x1b400185030006 0x1e171895a8007 0x19e25283010cb1 0x2161c7838d0dd9)) (q (w 0x166a07dc39116c5 0x15ac52a84d30256 0x5ee29384910cc6 0x192a0fcc6d11871) (w 0x6f44d642058bae 0xbfc42042218906 0x8bc3cb42358602 0xc0417f822b04bb))))) (q (q (q (q (w 0x25f212fc3130632 0x9be25d8b9707de 0x9f6331856b0d61 0x1b82151c105064d) (w 0x254215ac2f505ee 0xf9a07fc10301fe 0xcca081c303060a 0x277217dc2fd0676)) (q (w 0x1b2419783310486 0x1914359434b867a 0x13c0728138894b 0x4cc53d859a8a07) (w 0x1c963aa8a248dc7 0x1ca617583870645 0x170c39ac3ff07cd 0x1d4618b830105fe))) (q (q (w 0x1ebe26485c10d4d 0x131246fc68b0cb1 0x158c55b49498cae 0xbfc39a495b81f2) (w 0x1cd618a8a5b0602 0x2776112822d0861 0x4ca4fac2d51675 0x6e42cf4a7b8366)) (q (w 0xb2c59d4a8588fa 0x1a342a186a4951f 0x2b7623e86369523 0x2b7e324863f04e1) (w 0x2c4a50cc0e71431 0x1a043584ae78906 0x2c4e2a184c4960f 0x2c5626380310291)))) (q (q (q (w 0x130a58dc68112f9 0xb141de4b218936 0x124426842c58712 0x2c6e33f8b1a8713) (w 0x29bc32b819f1585 0x94a561c4e109ca 0x11142cc4ba98436 0x1a044be8bcb15ce)) (q (w 0x6b40e086170c26 0x11161de86b7136a 0x18b4573867f0d65 0x303e23e859c97e7) (w 0xc0c3388241066d 0x2b065608330982b 0x27d260dc0c90215 0x184c4be4c1f842a))) (q (q (w 0x64c5604c358c2e 0x15944be4ac1831e 0x10e44be4c398ada 0x188e3118136987b) (w 0x30fe06f80ed0dc1 0xad437c4c43826a 0x311e293859a988b 0x4d2624c19d0241)) (q (w 0x8dc4a84c4b848e 0x5fc52149518472 0x290a626c105026e 0x56c28b4c4f85d6) (w 0x2b4054859c98a3 0x315601283f698a7 0xf541e98ac113b1 0x18e24ecc3a10cda))))))) (q (q (q (q (q (q (w 0x20a560c0ab015a 0x11660b8816d08b2 0x315e0ee81cd0149 0x316631283a30d85) (w 0x102a1a5c6710695 0x159c2cc4c5b8aca 0x5a42cf4c5d8a3e 0x19a462c416982ca)) (q (w 0x19cc276897498b3 0x11f42cc4c5f8232 0x147c2b3859a98c3 0x3196529869698c7) (w 0x2822625cc4b0649 0xc1c3a24c6781e6 0xc1e00c8011086a 0xc1a634c21b1075))) (q (q (w 0x19ac4a743078036 0x10bc3d383e9008e 0x31ae19f8312929f 0x89c4cb4c6d8602) (w 0x280622d8a00932f 0x1a1e348866b0d0d 0xeca637c6091385 0x20d2638c0a10146)) (q (w 0x18045854c7386c6 0xe1c35a4b0b921a 0xcd41964c758cba 0xcd64138af6865b) (w 0x2822413c30307d1 0x9041994af78a6a 0x1a443624c778606 0x6540914c798afa)))) (q (q (q (w 0x31ee0df8a148247 0x12e61f183df0971 0x1b0208dc11b0661 0x29263ec46f08da) (w 0xc043d1411b8236 0xc14364811a98ff 0x1be42b786b48237 0x42a640c665168a)) (q (w 0x3d407183f50e0e 0x42e25a84b30406 0x215a067c0cf0245 0x21c2091c35d06c2) (w 0x48c446870786b2 0x32161b1881c9907 0x321e02380490665 0x1b0c360819f0b11))) (q (q (w 0x32262538658833f 0xcba645c9cf09d1 0x1342646c3330336 0x323e2b589b50c86) (w 0x1672648c47f082d 0x7042cf4c9388fe 0x4742744c9588fe 0x156c3544c978946)) (q (w 0x326e2b58c0e9933 0x1a8a204c04b0811 0x15545964c9d8c02 0x328615d8638993f) (w 0x13e2651c6090521 0x32962748ac30936 0x1aa2653c3051081 0x126c4934ca98c0a))))) (q (q (q (q (w 0x11242454cab923a 0x6c00c87a28893 0x2f40314cad922a 0x1042657c1470292) (w 0x41453d4cb188fa 0x32ce30286a294f7 0x311602a804f1889 0xda41b28bd3127d)) (q (w 0x24540088cac97a7 0xd3c12a828c995b 0x2b4a0b5c14f02d6 0x11540404ad3844a) (w 0x2bb64868aec8103 0x235a584c8651611 0x2fbc4c148d78d1e 0x2fbe3008b269307))) (q (q (w 0x325a594c6051651 0x2ca44364c978ce6 0x1c0602187009653 0x2b4a511c6731445) (w 0xbdc59a4ad38c06 0xace64382b2966b 0x2efa37dc8250df5 0x4c08d4bbf807e)) (q (w 0x2d0e2328b428237 0x3fa2bac4650ae9 0x199c15140ff807e 0x2b7e1f18ade8547) (w 0x25124a8c04112a1 0x119461c49458cce 0x2b9e2308ae69873 0x323a61ac4671869)))) (q (q (q (w 0x11945ab4c8f8cc6 0x311601e8c4496af 0x280a62dc49718b5 0x11945d84cb585d6) (w 0x1dc623287709763 0x2b52137c4b904dd 0x2ed431044b98e72 0x2b565d18bbc8c43)) (q (w 0x2cd2222c56b0889 0xf8c5df4b3581be 0x2efe02b899a977b 0x18825d8cba31761) (w 0x11845f946218cca 0x251c2a186a097e7 0x1ca63328728996f 0x71265cc105080d))) (q (q (w 0x13bc2d741c59546 0xcf41984aa38afe 0x87c10c86e69977 0x1bf4386810e997b) (w 0x2a2e2518a8a997f 0x5da660c19702c1 0x225a661c1dd00e2 0x15409b4cc580b6)) (q (w 0x1ac2664c1bd198f 0x1e02665c6b50542 0x89c18b478185fe 0x333e1ff88ca999b) (w 0x334618c822f0f01 0xc4a60bc553182d 0x1cb411e4cd199a2 0xf340014cd38dc2)))))) (q (q (q (q (q (w 0x1ac4314859899ab 0x2d0a66bc6810ace 0x185c2cf8599037a 0x37c59746298c52) (w 0x336e07784b499b3 0x3376304868d0d4d 0x337e2a1855516d5 0x238a540c4291501)) (q (w 0x2e40414ce18722 0x266a05cc17102ea 0x261c18b499b80b2 0x1a8c22b86a4930f) (w 0x180c305801a99c7 0x339e33b89b499cb 0x33a642682d51259 0x27ee112860b13f5))) (q (q (w 0x33ae44482d51071 0x33b61128ce5051d 0x266a677c3691121 0x2e4c1de4cf1880e) (w 0x33ce077880e9727 0x25f267ac2ab0c4d 0x190418f4cf782fa 0x68c1de431f864e)) (q (w 0x33e623e8630864f 0x23f267dc6cf18f9 0x33f628c855919b6 0x16c267fc6cf0d8d) (w 0x340636981e10aa6 0x340e2ad85470035 0x31f2670c2f319c1 0x3f41924c7d8cd2)))) (q (q (q (w 0xe1c47142f785ee 0x79c27348e385d6 0x341607c84e889cf 0x341e11182290f1d) (w 0x11ac2378ab50641 0x11ac2378ab29a13 0x342e11985ca9567 0x3436326846b08de)) (q (w 0x1bc2687c11909d1 0x2ad418f4d118382 0x11bc27784e101f2 0x16e255ac46b08da) (w 0x19d44da89011a0a 0x11ac23686530c9a 0x286e3398a1a9a0b 0xbf4689c33b0625))) (q (q (w 0x345e08883329a2b 0x346617e833b0629 0x240268dc1b314c9 0x1b268ecd091486) (w 0x8341224d1f8346 0xbfc12285ca841b 0x11ac051846f05fa 0x32f45124d218ca2)) (q (w 0x8cc33485ca9a47 0x3496235846f0642 0x3492693c68918f9 0xdf4486866105e6) (w 0x201455a89009a4b 0xcd40b281b11412 0x10b421185190aa6 0x307c1884d298856))))) (q (q (q (q (w 0x20141a282e911d6 0xed44848ab51a12 0x2ad648686610636 0x93468685bd0d4d) (w 0x307e48482d5042a 0x31d43a1868119ed 0x11d430b86130aea 0x117c31c86330162)) (q (w 0x242416a88c70f9e 0x17ac4c34cf7921a 0x24044758c1f19ee 0xb541de8d29156a) (w 0xc4255ac3871212 0x13c41a28c1f1a42 0x2ad447e854b0b5a 0x11a423683bd0346))) (q (q (w 0xc6c48482d5076a 0xbcc1904ab5870e 0x243433089791a1a 0xcd40dc8bfe983f) (w 0x10ac2168423183e 0x2d0a60fc9051212 0x272415a84b307e6 0x1be468485190c92)) (q (w 0x185c30989010d4a 0x6b45c984451a0a 0x307c47e8bff0382 0xb5446387cf08be) (w 0xe1c48686611212 0x245455a86d9120a 0x24441a888811a4a 0x17ac35143f3876a)))) (q (q (q (w 0x307e36c8988956b 0x27d267bcd151101 0x23ac68a8805145e 0x24241a8888105fa) (w 0x172a1f9c3f31136 0x6cc2cd48eb8ce2 0xcf40ec83d09a0b 0x32f459f86ec9a43)) (q (w 0x125455c80ef1a4b 0x14642ac8cfd11fa 0x34044828baf179a 0xd6c1ac833510ca) (w 0x10b4234846d0846 0x231c3e7845f0856 0x2eac1f988b31222 0x33f6484890d0cba))) (q (q (w 0x245467e8be91101 0x24441f988b319f6 0x12d40798cf699fb 0x23f448085190922) (w 0x79c27884ef0b62 0x11a423686d309ce 0x139e1f988b31222 0x33f4402835b19ed)) (q (w 0x24042478d0e99ef 0x156447e8a09096a 0xd644328bcd0a32 0x3454440846b08da) (w 0x5b401680629a53 0x4640b081431a57 0x28404c846d192e 0x42a04cc46b0856)))))))) (q (q (q (q (q (q (q (w 0x1d0c2488a8d0816 0x2d7a085c65d0ad6 0x1d0c60d810b0e1e 0x15ac463845f17b2) (w 0x2424486827d0c26 0x156414286a68217 0xdec1e8810b11fa 0x219404c890116c6)) (q (w 0x22045d78d2906b2 0x34040ec89051a2a 0x201419e8cf7066a 0x245432e868319fa) (w 0x11a4236842319f6 0x2444486842b085a 0x26618d83f31166 0x108c68084e70669))) (q (q (w 0x10ac216846908da 0x26633880988217 0x254a142c609051d 0x9340ba82bb0d3a) (w 0x1e3c03c8285042a 0x9ac21580a102c2 0x1312142c42d0146 0x139e47e855909ee)) (q (w 0xdec19880f90e86 0x325c480856b16c6 0x21946808905050a 0x108c1ad8359066a) (w 0x10ac216846908da 0x19541f988b308d6 0x1a2448a864d0ca6 0x904119890d1222)))) (q (q (q (w 0x219247ec0991566 0x85412682cb170e 0x8cc47e8881137a 0x19541f988b31566) (w 0xc3247ec9090132 0x231c3e7845f1a4a 0x117c07784e688bf 0x11ac23680c7192e)) (q (w 0x117e48288050ca6 0x11ac2378d0b0509 0x10b41ad83350c9a 0xd6443284230856) (w 0x139c1208ab289cf 0x34044828baf08be 0x22041ad82ed066a 0x108c5d588fd0672))) (q (q (w 0x10ac216846908da 0x197448483f31166 0x244404c8689122a 0x11b4687445f921a) (w 0x42c459446b88d6 0x42e22f891107e6 0xa14273c35b0669 0x22041ac88650482)) (q (w 0xcbc08882331a2a 0x24145b1837b0662 0xcf423589010216 0x1934344891508be) (w 0x108c04c86550ca6 0x22cc488842b085a 0x19a467d409987e6 0x349a085cd0d122a))))) (q (q (q (q (w 0xfcc45989110d9e 0x241468084e6850b 0x342435a89010ad6 0xa1448a83910d06) (w 0x10b4234846d0846 0xfcc45989110856 0x226c175890d0cc2 0x1bcc02e42858132)) (q (w 0x94c36e847d0906 0x298202ec5a30c72 0x33844a3445f8a32 0x244404c889b1a1a) (w 0xf5419f880488d3 0xbcc1c88c711a3a 0x26444d86d30cc2 0xfcc45982851102))) (q (q (w 0xa16355890d1222 0xe440f38d1d1009 0x31f448a82f3050a 0x226c33086d308d2) (w 0x24441f988b30132 0x33fc48a4285921a 0x11b4237837b0722 0x24045b1810a88d3)) (q (w 0xbcc23483211a12 0x226c14289050cc2 0x24441f988b30132 0x19a43654099921a) (w 0xa164a883248217 0xd844408a3110c9 0x3541f9c09906ba 0x28621580a102c2)))) (q (q (q (w 0x262234c0630285 0xc041f9446b86ba 0xfce04c835d1102 0x97a236c4010b85) (w 0x108c236446f8796 0x11ac44083f31a0e 0x1e4135828e88db 0x28c3a8846d001e)) (q (w 0x10b41b183350fa6 0x219468384230856 0x11ac440809906c2 0x1e40ba40a387e6) (w 0x1b7617f831688db 0x1a5c28c846d0f1e 0x19f405080a30bd6 0x10ac2168363066a))) (q (q (w 0xd844328d070846 0xfcc23588810132 0x13b439a4099908e 0x28e2418bce8143) (w 0xfce2fd841b0bfd 0x15642a185550669 0x155c2a281f28847 0x1672215c91f1066)) (q (w 0x24ea216c59b0876 0x11ae48e88310ab2 0x24da2fdc6d90d51 0x150c21545ff9806) (w 0x6c453246f38866 0x1e3e10d830c8ea3 0xf3c3f247cf90de 0x336c49d851900da)))))) (q (q (q (q (q (w 0x4a431f835910de 0x24741ae8351117a 0x1a2c65947d38cba 0x1f942a7853f15da) (w 0x211e1f68a0c900b 0xc32432c2cb1269 0x197448e80ef0c82 0xd450084009103)) (q (w 0x22ce2e182911137 0x24ec44082150c12 0x1f3c3e9865d06ba 0x1974320891d01de) (w 0x1f4e16582528f9f 0x2dfc3468a3d15d9 0x86c3e94881979a 0x23d402d888110de))) (q (q (w 0x198c3e784a91956 0x1a3457647d38cba 0x1f4c49a48818d16 0xd6c23547d38cba) (w 0x1f3c254893b0fa6 0xf1c19847cf8cba 0xfb420b47d3879a 0x1f3e1ae87ce918f)) (q (w 0x336a287c50f0cb1 0x155457648fd8c7e 0x201443749018a86 0x19743e78850900b) (w 0x2416533893e8f9f 0x26a445f837310b5 0x24364e784e29213 0x5b40bb850b02c1)))) (q (q (q (w 0x245667788a69223 0x2920e7c099039d 0x2644ab40a58132 0x257e04c895e92af) (w 0xaca4d4c09914dd 0x2644d742b38132 0x1b2604c86c8935f 0x2c4200dc0990035)) (q (w 0x2645204a658132 0x6604c80189483 0x2df2008c0990021 0x2641a54a678132) (w 0x29be04c8c568697 0x46a559c0991585 0x264183411b8132 0x2b0e04c8cec860f))) (q (q (w 0x3292588c09919c9 0x2646814b638132 0x167c27e85788133 0x2e1e62484de96fb) (w 0x2caa5e7c4bf0b85 0x1a244c44c038aaa 0x4da60dc91f10ce 0x151c0354c49830e)) (q (w 0x24cc2a9883498af 0x24642a9882898e3 0x32964a3897898fb 0x32ae3e788fd1241) (w 0xcb2672c5e10869 0x2672676c0470092 0x12c2724cef93b2 0x231449c4cf7808e))))) (q (q (q (q (w 0x4dc07c8ab30806 0x289c32d88f900b6 0x6fc49e865f1256 0x2ace3e788c11266) (w 0x43c27d81790b15 0x1dcc387859b0a76 0x2d8c3a9875b0ac6 0x104c2398403080e)) (q (w 0x1a4c53583ed082e 0x20d448280f90952 0x31ec09b80e701ba 0x2acc47c84f900b6) (w 0x4a432d8933037e 0x24ac33088c1144e 0x1dce3e7893d0cbe 0x251c1b38c7117a5))) (q (q (w 0x13125b1c7cf1567 0x2f4e275849b0a96 0x1dcc2c78b631209 0xd1c3e788c110aa) (w 0x22f23b9c1290612 0xc2c63d4b6386a2 0x23bc49282d51676 0x17ac53f886099f7)) (q (w 0x208a67ec6a7179a 0x33f428c85591452 0x6fc16a836706ca 0x20bc1ff8a6a99fb) (w 0xc0c18280e7003a 0x33f447988a318f6 0x126c32c81290cc2 0x197c344865b19f6)))) (q (q (q (w 0x29ac40e4c7b96c6 0xc143eb83ff06b6 0x224424d86590606 0x1a2432d8c7b116e) (w 0x4a45b186610cbe 0x1d44535882c98f7 0xc0c18287df07fe 0x248c02d849b0cb2)) (q (w 0x31ec45c88f11142 0x198432f86890cb6 0x1d463b9812916c6 0x1d44535c3511079) (w 0x31ee10a85c28ea3 0x1e42653c303194d 0x30cc45f4cfb8036 0xc2467fc35119fb))) (q (q (w 0x4da3a8c7511a03 0x14645ea4d0381f2 0x19041868cdb0436 0x2f5634480ef0c7e) (w 0x3bc5ea8a55117d 0x18fc1a888b5107a 0x22e23a8c7510ee6 0x1d463a88bd586a2)) (q (w 0x1a92683c3691275 0x305c40e4d098a96 0x1f3c686c6cd06b6 0x34761ae88be9a1f) (w 0x1d443b983511a1e 0x1dce1b488528ea3 0x1a94671854315d9 0x34961ae893a9a1f))))))) (q (q (q (q (q (q (w 0x1a244bc8d1b1061 0x34943e7893d0d9e 0x1d4448e88f500b6 0xdc44184d27925e) (w 0x2624585886f0a8e 0x34a636786a51386 0x24ea696c6891a49 0x3bc6968d2914aa)) (q (w 0x18fc49e892f1a4e 0x2f32693c7510f9e 0xd6c43988350ab2 0x24fa696c7cf06b2) (w 0x1f3c6968d2f86ba 0x28540d587009a5b 0x110434b4d31967e 0x3ac26483f70a32))) (q (q (w 0xfb43a9874d1a62 0x2fb44628417080e 0x16c32f863b08fa 0x24ac24d88f91272) (w 0x1f3c49f89210cbe 0x24cc4908d2d128e 0x25e2696cd270f9e 0x187c5684d338d9e)) (q (w 0xffc26485190856 0xc0c49b885f08fa 0x126c32c88f7060a 0x24c445389290742) (w 0x197c32d81631a66 0x187c4ce4ad18cc2 0xd6c19a881b1a6b 0x198435285550a86)))) (q (q (q (w 0x181c4d04d378d9e 0x349c69b87509343 0x34e61ad88329a6f 0x349c3a88ad11a6e) (w 0x34c44624ad19a5a 0xd745684bed97da 0x6400d83e695a3 0x34c61ff83f9086a)) (q (w 0x166269bc35b1059 0x160c0354d3b890e 0x26743628ce30c3e 0x1a5a69ec3a10d9e) (w 0x1d341fb84410a56 0x105c07584070ea6 0x16c23e8bed118a 0x196c69e891f11da))) (q (q (w 0x246c32f89170c76 0x24643a88661113a 0x2b466968d2715a2 0x34c40b1842b0991) (w 0x34fe00882309a7b 0x1a24329835d1a79 0x34b4568868f0d22 0x20cc2998d1a9a7b)) (q (w 0x34f4344835d1262 0x247a69ecd2d15a2 0x1a2469e8d4186ba 0x2f72568cd2d15a2) (w 0x14646554d2d97da 0xed447c8d2d0d4a 0x3bc254865f0ea2 0x1f3c4a389331a4e))))) (q (q (q (q (w 0x32ae3e7893f15a2 0x1e44696c21b151d 0x4400d8b09164e 0x338c30085470032) (w 0x1b3c4c489c30d4a 0x2fb65f68936964f 0x197c3a88b2711ee 0x32ac6938ad101de)) (q (w 0x1a9428c88fc964f 0x2c9c49888fd8d9e 0x2c9e6558ad10ea2 0x23dc077865f17d9) (w 0x2b4459386891262 0x2c9e1ae8cab1a4e 0x23da5f6c51919b5 0x23f647e8833145a))) (q (q (w 0x1d4447e86891a71 0x23f66558b2715a2 0x64008801b0fbd 0x187c2c18ce31a7b) (w 0x1b3c344899d0d8a 0x248c45089310742 0x197c3a8865b11fa 0x23f66558d270cc2)) (q (w 0x20b252ac0ef14a9 0x2c9c47e8a5506ea 0x34a247ec63f15a2 0x1f3c49e893b0d12) (w 0x94c165893894ab 0x16c4c488730436 0x24fc369894711f2 0x154c3524ad18f9e)))) (q (q (q (w 0x6400d87a6964f 0x4bc4944cab8022 0x153c4d0412f914e 0x31e430f8caa9343) (w 0x196c54983a1133a 0x57a693c6d10cbe 0x1284343851701aa 0xe9430f8b6b0a7e)) (q (w 0x15fc4dc86c10742 0x196c59389a11a4e 0x197c09786d10cc2 0xcda097c6d10cc2) (w 0x1224052811f0b8e 0x7e42a88d38823f 0x1b1c3128957023e 0x1fac0f983a10afe))) (q (q (w 0x1a3c34888a71252 0x1b4409786550d12 0x295432f866115a2 0xd7447e87510cb6) (w 0x1d603a8176823f 0x34d2097c0190039 0x338c5a4415f8d1e 0xe8434486c50b06)) (q (w 0x57c32f884b0cb6 0x198441d88530d9e 0x1d443e7885510a2 0x101c208411f823e) (w 0x47e1ae811e83f3 0x209a244c35d10a5 0x128c32c4687860a 0x12a4211842a8ea3)))))) (q (q (q (q (q (w 0x209e2aa8d3c8f9f 0x170a47ec68f0cb1 0x156c57649578c02 0xd6c40e49a18a8e) (w 0x151c2ad8b6a9373 0x2b461a888b494ab 0x22d4593c369123d 0xc243448cfe9a4f)) (q (w 0x34d61ae892899ff 0x34e6367868919dd 0x172a4dcc3511371 0x1b343604d438c3e) (w 0x160c3624d458d12 0x35261a888c09a8f 0x34c24d5c9ab0ff5 0x19943fc4d4b8d1a))) (q (q (w 0x19944484d4d9026 0x19944524d4f9182 0x354e16a8adc9aa3 0x1b6a6aac0610299) (w 0x18446a94d578b1e 0x21ac3028d3c9ab3 0x1e7e004879e9ab7 0x75c0524d5d8c3a)) (q (w 0x358600c87fe9abf 0x2bb26b1c4ed136d 0x20c26b2c60b0c06 0x173c30e49a19342) (w 0x78c0e880a49acf 0xcb412181471ad3 0x51a6b5c33d0fce 0x249c08c8d6b078e)))) (q (q (q (w 0x1994452833d0cc6 0x2d8c08f880f127a 0x5dc01681429adb 0x35be28c85291062) (w 0x35c620b804d0285 0x2d8c19e8d6f0b31 0x229433189270232 0x35a408f880f0cca)) (q (w 0x90c2e484e90ac6 0xcc41968657194e 0x2d8c19e87e70cb6 0x229433189270232) (w 0x47c407893d0cca 0x1840a14d6f925e 0x1f9c25183eb00c3 0x13a4346858a9ae7))) (q (q (w 0x17241208d730cb2 0x329a6b9c1190666 0x1b241e38d7300c2 0x24d423e8d6f073e) (w 0x2d8c19e87e70cb6 0x24bc33288a50232 0x35b447a84ed123a 0x203c49e8663124e)) (q (w 0x51a030c6d5023e 0x46403084ef03ce 0x198c4528927067a 0x203c5b1893d0cca) (w 0x8b42e14061823e 0x1b3c69243c787fe 0x1572030cb6300c2 0x11440bb4d6d88a2))))) (q (q (q (q (w 0xcb26b7c40100fe 0x74409d80a50486 0x160c36541d183c6 0x299c5c64d738d22) (w 0x1994452833d0fce 0x203c49e8b6300c2 0x7446b54061823e 0xcf43f381e30d92)) (q (w 0x2294493811900c2 0x2d8c49e86650cc6 0xcb2030c11f101e 0x34a45b141d18b8e) (w 0x18669280610d12 0x34c254fc68f153d 0x2e3626384c50a12 0x2442694c6911a8d))) (q (q (w 0x163c5594d6b80e6 0x197446086d90dae 0x2ad431c4d7580c2 0x19744a388f908fa) (w 0x105255ac06105aa 0x2ad44824d778e02 0x35d4030865d1182 0x18432e8ab2956b)) (q (w 0x35d61ff84c69567 0x230455a8ab31209 0x197442a80610cba 0x18432e893900c2) (w 0x46419e81469567 0x204c32f892b1566 0x184513865d023e 0x1e8c1828750956b)))) (q (q (q (w 0x18242e18225045a 0xfb44398d2f128e 0x196c23e8d7106b2 0x197c4958a270232) (w 0x1974499811f1026 0x23e4277893900c2 0x289c559833d156a 0x47c409865f1256)) (q (w 0x266255ac0610cba 0x266619e8d690486 0x24ac08c8ab51566 0x47c40987ef0cbe) (w 0x24ae0308a270cba 0x1fea559c6030b85 0x34be08f8ab586a2 0x1a3c35e86bf1719))) (q (q (w 0x317c27186870cb2 0x1a1e24d8d750232 0x18432f8351116d 0x182460886388d7b) (w 0x13455846bf8bd6 0x68c2b1814509c2 0x1a9c28c8a290b32 0x46445d847d0d7e)) (q (w 0x33fc68086611122 0x1844958d2f115e 0x2ac635e83511172 0x2a8c2a7801114c9) (w 0x1384250804b12be 0x257e2bf86cd131e 0x263e31283a70d95 0x299634786910035))))))))) (q (q (q (q (q (q (q (q (w 0x257a551cd0d1a01 0x257e2bf8d450c3e 0x197455883511545 0x1042551c0611256) (w 0x9fc5434ab18e02 0x8241bd8267069e 0x187c46b86cb04aa 0x263c2a3855b1656)) (q (w 0x68c2b1881d0b86 0x28a42cc816507da 0x1a9c28c84b50966 0x196c45d847d0d7e) (w 0x224431f863b0c82 0x22e449586890cc2 0x1fec45784ed116a 0xd4435e8aa3023e))) (q (q (w 0x8261a88d1d00c2 0x1af410484ef1569 0x33ba104c11f1546 0x20241d0833d19da) (w 0x18432f811f1526 0x24ac10486cf0d12 0x4400d8d6084cf 0x57c6948ce30c77)) (q (w 0x47c32d87f90742 0x1b3c34480610cc2 0x57e133892b0412 0xe8419e8ced1a71) (w 0x29541b8881a84cf 0x1a8c352860110b2 0x57c13386419312 0x1b3c34480610cc2)))) (q (q (q (w 0x7420afc92b0412 0xd7440841d18232 0x263e0af811f0d7b 0x2182343c4ed0d0d) (w 0x29044368639081e 0x17ac2e386cb0b0e 0xc2c25b83ed0b86 0x93412882150436)) (q (w 0x8cc31f86871a82 0x26641e882bb065a 0x33b469a865b0232 0x197c0af83a1067a) (w 0x8244958061131e 0x34d408c8cbb0caa 0x57c030865f0cb6 0x24ac10483a1131e))) (q (q (w 0x18fe1ae88a68413 0x57c03086610412 0x8262aa863a82bf 0x47e0af811f0fe5) (w 0xfa2343c15f14d5 0x4642768c5f162a 0xcf40e8884a931f 0x1a1c36783a1133a)) (q (w 0x57c030865f023e 0x198441d892b0d12 0x1222030c15f00c2 0x24f2030c06102be) (w 0x2dfc6a5411f970a 0x243406c415f8f5e 0x74618284a3023a 0x5c2244c1d70565))))) (q (q (q (q (w 0x4ec24440998132 0x332c3af86b08277 0x1a1e51489348913 0x6440a1802f00c5) (w 0x65c6954063812a 0x50c12183b1012a 0x19c409d83330662 0x24361a88b728277)) (q (w 0x1b6435286a30a8e 0x26761a888389257 0x4ec52ac6551255 0x4ee25484f30232) (w 0x29ae1ab8d011119 0x35bc605413b8276 0x2a4e0d6859a950f 0x1a8a551c3f10965))) (q (q (w 0x2e163008b158db2 0x442ad807b02ed 0x1f1203dc68d0d16 0x24ac03d8b8d86a2) (w 0x12844868b1480f7 0x4fc03d490d8cb2 0xd4c42b407b8276 0x116c2fd492b86a2)) (q (w 0x57400c855b02ee 0xc1425188df01b2 0x13cc08c867100f6 0x1ee09d813f0952) (w 0x1a2c3468cc10131 0x1a0c3594099802e 0x13642e5861118bf 0x30541bd80990cb2)))) (q (q (q (w 0x19c403d83030482 0x4fc25484f30232 0x1dcc41c407b8276 0x1ee03d8a6a8133) (w 0x13a209dc67118ed 0x11f435f47738b16 0x251c36c89390d46 0x223c42a88f9120a)) (q (w 0x356448d407b80f6 0x31de5b88884920b 0x1ec1a8888309da 0x248436c8ca49983) (w 0x24a203dc07b1982 0x1ec5354ca596e2 0x330636c86a480f7 0xb041de4ced8a32))) (q (q (w 0x20aa1c5c6ed0716 0xd5440a4cef96e2 0xd441aa881899ff 0x1c9203dc07b1a1b) (w 0x19fc34084050872 0x26d46478a8d0b32 0x2a0c3ec47258ad6 0x23423ecc03f0086)) (q (w 0x2d3a541c3e1191e 0x15ac1c44b4f88c6 0x10b428d8788991f 0xd444434d1d8b36) (w 0x101c3ac87309a53 0x3d4373423d847a 0x1ee03d8d288eb3 0x1bf4695cbab1175)))))) (q (q (q (q (q (w 0x22c45d781c30e42 0x34be45c88c10f82 0x266c0fb823d04a1 0x34bc04480af00b2) (w 0xc6c27988af099a 0x8f609484a91172 0x177a697ca291175 0xd3c5ab83f30d5e)) (q (w 0x55c2cd859f1452 0x8043258493095a 0x10421f9c68303fe 0xb7c23e8a290962) (w 0x3d437383f3049a 0xd64176830d01c6 0x170c24a895485bf 0xb7c10a830b197a))) (q (q (w 0x1c043ca87130e76 0x1bc437686f90122 0xd6442d86091a56 0x58c11e8d011866) (w 0x22c425484f3099a 0x21dc46088ab0f82 0x1ec45c883d115e 0x22e45d788c085bf)) (q (w 0x194c66043f380f6 0x149c2b188bf09d2 0x167c2ce84030a32 0xfcc16f847f1336) (w 0x19c427988af0232 0x58c11e84a91172 0x94211ec07b107a 0xb7e05780591a16)))) (q (q (q (w 0x184416f8baf1549 0x4a4341827d1996 0x58c3e088b10ce2 0x22e446088b70ad6) (w 0x14ec20f861a85bf 0x1bc21f9c7770f42 0x9f466583f3175e 0x167423f8c330d06)) (q (w 0xb7c607859b085a 0x102445b88af0ad6 0x58c11e88b509da 0x230441e87c11162) (w 0x21dc4dc807b1172 0x6dc649407b80f6 0xb7e2948c66847b 0x1adc33b856b1251))) (q (q (w 0x8bc42f43f38d66 0x1ee68a807a88ff 0x1e92256c22f0fad 0x18c18a453b86aa) (w 0x1dde2b587428bbf 0x88c3cac2290fbd 0x319e1b188be92ab 0x5b2649c2270959)) (q (w 0x20620cbc911032e 0xb542224d0b86a2 0x10b4160875e888b 0x10c26b4d2b877a) (w 0x156c6564d35807e 0x356605481c49a97 0x13426b0c77710d1 0xf841f188d10ad6))))) (q (q (q (q (w 0x35c61dc859a9adf 0x2ee46bcc0b11549 0x35ee665859b0b32 0x22b26afc1cb1abd) (w 0x159c60448ad87d6 0x35f621188289813 0x33026bfc0b30b39 0xaca6c0c55911b6)) (q (w 0xace0a48147017a 0x32926c1c6730232 0x35f42624ca586ae 0x35f6254849b11be) (w 0x2e0a6c2c36f1251 0x194c33a84e30ac6 0x19cc03d8119121a 0x24365358d0d14aa))) (q (q (w 0x3454486835118ed 0x12442058a8c921b 0x144c2714a5599da 0x5d40e589cf02c2) (w 0x30543eb807902ee 0x35ec35a851906f6 0x1a0c3e088b10252 0x1ec0e8811902c6)) (q (w 0x194c60f41d18ce2 0x158c0e84c7789c6 0x19c403d811918ee 0xb5c629825083a3) (w 0x172c244897d0466 0x1844292851b0bae 0x35ec665864b0806 0x15ac24884d104fa)))) (q (q (q (w 0x4a40b181d1116e 0x19c43e088ab1162 0x2ebc17686831a02 0x21dc45a835910b6) (w 0x243443b883d1372 0x34046c089b883a3 0x243403d887703a2 0xcec17e8d8280f7)) (q (w 0x12262a18c0283a3 0x221a03dcd1500f5 0x345403d890d97aa 0x300e3418c1c80f7) (w 0x134263bc5bb0d4d 0x1140a44d7b891e 0x352603d8d488293 0x1ec6a48d15111d))) (q (q (w 0x3526249857880f7 0x3620a9ca3102a5 0x216206cc4a31916 0x324c18b4c8b86a6) (w 0x360e11788209927 0x1d7a39ec22f0e79 0x28c46454d878472 0x8cc26c8aac9b13)) (q (w 0x19d419086110cb2 0x19bc63a89c90d6e 0x2ab402483ea9b17 0x363633780d909d2) (w 0x642ad86070bf5 0xfa432c88df0d1a 0x1acc3088d8d09b2 0x30c226cc66f0d06))))))) (q (q (q (q (q (q (w 0x158c26c8c3186ae 0x21a26c5c13d1b16 0x8bc1138d8b06a6 0x36246c5ca31062e) (w 0x32425a4d8980f6 0x1b8415a84950646 0x142c6b64d8d84b6 0x1e40bb816d0072)) (q (w 0x27e42338b1c9adb 0x31d44e486b70cfe 0x1ec6c48340963b 0x362603d83411702) (w 0x146464a8d8d0df1 0x2ebc11b88711982 0xc8400f83570bba 0x27e442c88630f2e))) (q (q (w 0xd4c4304d8f86a6 0x217a6c7cd8f1b23 0x307c6b68d9386ae 0xc0432a82e91b1e) (w 0x307c6b64d8f85fe 0x1f241a988671b2b 0xbfc18086551b1e 0xc3c0a0813f00f6)) (q (w 0x13a42b18c749b1f 0x19443c083e90d06 0x365e17f83010cae 0x1ec1a08d8f1b11) (w 0x14943c44d898706 0x19fc34087250ea6 0x323c4da8463080a 0x2542392c4cd1506)))) (q (q (q (w 0x363e1908323020e 0x36246ccc4cd09e5 0xe1c6c583409b13 0x3624428807b1076) (w 0xd4c6ca88369b17 0x362c32a830f1b2e 0x4f40a0813f1096 0x1ec1a08d8910a2)) (q (w 0xd8445f41419b32 0x36442d84db09b2 0x324c518800d002e 0x2d7a06cc3910cde) (w 0x32040468d8d0bae 0x100c4cd86f112a2 0x8cc11b86110b96 0x17745d7801f0d66))) (q (q (w 0x1f5c341839119c2 0x22bc06c830105fe 0x22ac458813d0cde 0x22d403d88910f82) (w 0x4f60578d7e81b3 0x50441e80d909e5 0x1a8a06cc07b0682 0x195460f41418b7a)) (q (w 0xd4c43584d99462 0xd5c4984c819172 0x362645c8c811aff 0xd026c5c0b10389) (w 0x36606c807b1b12 0x363438580010219 0x325410186f90dda 0x36261a888748003))))) (q (q (q (q (w 0x307c354855b12e1 0x222423e892b0d7e 0x3da35fc3510db2 0x21f2374c6e90e0a) (w 0x30d2382c6bf06a2 0x22244b8c677173a 0x1acc64a85670ade 0x223433b852714f2)) (q (w 0x34043dc887910fa 0x1ad26cac7051b1b 0x11cc1de8b1b0b2a 0x1c0420984110492) (w 0xef26cdcc950406 0x104c20882490b2e 0x23b435f8d269b3b 0x17ea35fcd951106))) (q (q (w 0x1a343458b2b0ab6 0xd6442d8609183e 0x100c4cd8aa48bf7 0x18445ab8aad0b3e) (w 0x29e435982030b9e 0x22fc33b8527159a 0x58c27988af0bf6 0x22d43e088ab1162)) (q (w 0x2b2c11c82331192 0x4a435f889110ee 0x8bc6cb46bf80f6 0xc64174832301f2) (w 0x307e2798cd10626 0x8d2693c67718e9 0x365618c8313045e 0x36403d86bf183e)))) (q (q (q (w 0xbfc2564c1f8706 0x1afc18c89730626 0x1662256cc1f01b2 0x12b235fc59b1af2) (w 0x1ec60f88910722 0x151c5c28b48895b 0x20f25c2ccc10ab6 0x2e1260fc4ad133a)) (q (w 0x36460f83130caa 0xd5c4294b85895a 0x12b441e8b85183f 0xd4c114886a895b) (w 0x25cc18982ff0fbe 0x22e406c890d0632 0x8bc3ef40d9895a 0x34c426444ad85fe))) (q (q (w 0x2dfc486c6530d1a 0x15646bcccc1170b 0x34aa6cfc0d91b2f 0x2c7611c8b1d0382) (w 0x339c49d4d2b888a 0x360e1138d829b43 0x368e2768b71113d 0x13b46d2c3571251)) (q (w 0x1a0469583209b4f 0x272435b890f0cfe 0x34d41c28ce7136a 0x34ae2b583871506) (w 0xe1c6d38d359b42 0x349a6d0c4ed1b46 0x214442588530ad6 0x367c6d08da39076)))))) (q (q (q (q (q (w 0x368606c84ed00f6 0x22fc6d3c39119cd 0x368444888b71b3e 0x36606c84ed00f6) (w 0x36445c8d9f1afd 0x1ec26c885881b3 0x206c1b3887506d6 0x136440b4d9f80f6)) (q (w 0x21b26d0cd0d06a6 0x36a61c381b917fe 0x36ae01f8041063d 0x726d6c4d91a19) (w 0x36b46d44daf934a 0x36840dc83bd058e 0x367e06c8d9f070e 0x208c64a8971105d))) (q (q (w 0x29e435985670ade 0xe1c4b8c6770a4e 0x1eb440f88291066 0xdbc49b4da19036) (w 0x229a6d4c1b917fe 0x36846d4838706de 0x368606c807b1b3e 0x33fa688c1ad1a21)) (q (w 0x34ba67fc0d91b42 0x34be45a88af0a52 0x1a0419084731b0d 0x1adc2cc8c610cfe) (w 0x30d2239c6b51392 0x304456e86390bee 0x13643e088ab10b6 0x22bc23985671176)))) (q (q (q (w 0x1654455807b1122 0x34bc0db81a708e6 0x22ac45789b910ee 0x22d440e85291122) (w 0x125465e4d2f80f6 0x361e0798a49096a 0x1ec44883911a5d 0x33fc41e881d18ce)) (q (w 0x13644434cff81b2 0x22e41b5886b06ce 0xb4c0da83bc9b43 0xdbc6d08930836b) (w 0x33fc45c80d9105a 0x1a0458e832099ff 0x26d44e486b70cfe 0xe1c2b58445070a))) (q (q (w 0x1eb4412881f1056 0x368640d8831102a 0x256428c8d79114d 0x6e444f856b0b36) (w 0x367c69a8d8492b3 0x13b46d08959070e 0x256603d80d919fe 0x8f421682951635)) (q (w 0x19141908385077a 0x15ac1c381b918ea 0x20ec428884b1086 0x2564422883f0f62) (w 0x13b406c807b1b42 0x14b458d442d99fe 0x11cc0848321053e 0x25144da89c90d6e))))) (q (q (q (q (w 0x22bc1c8856b047a 0x224441e881d116e 0x10b445888ab0f82 0x33fc27680d900f6) (w 0x8ac26085c2885b 0x2c524accd790c12 0x209a58ac68b0c0a 0x256443548278a86)) (q (w 0x22e41b3888706d6 0x25641b7893092b3 0x33fc21688b9105a 0x1ec6c440d981b2) (w 0x1ec26c8c8a885b 0xd5c453442d885a 0xc82216c07b085a 0x1c144ce49599736))) (q (q (w 0x322e1c38d8c8e0b 0x10b46458b271105 0x19d467647058e0a 0x2c9e1c38c7508e6) (w 0xf841ef8d9d04b5 0xe1c4e48b270642 0xad43248aa2964f 0x325400086f90646)) (q (w 0x9246bb40019b56 0x164c2c883bd05a6 0x164412d80008b23 0x15bc6708239046e) (w 0xe1c5938aa388ca 0x133409484d91b22 0x8dc2c88000964f 0xc5a000c4650472)))) (q (q (q (w 0x2c9c3824c8b8452 0x1a0c63a4b27885a 0x164412d8000992b 0x15bc1c38ce10472) (w 0x41ab88f68003 0x16462668129192a 0xba432b8a7d0645 0x10b4593859094fb)) (q (w 0x2c9e1a988668b23 0x28c44334c9589b2 0x349c2b18a7d06da 0x325448f866f070e) (w 0x1c1421680d90b22 0x136626c89408b23 0x2506113822f1081 0x13662c884d90e09))) (q (q (w 0x136464ac3571275 0x34443b344d98b22 0x16642cd84b30872 0xc84660829f0a32) (w 0x19d4321867f0d02 0xe1c35a89c90d6e 0x54e18081528b23 0xc5c676c65114f9)) (q (w 0x16442b181530e7a 0x20fc422838701b2 0xb341de41538f62 0x54c60f42cd8382) (w 0x1c1421684d91092 0x1adc233859082a7 0x23ba26cc3871b56 0x4a426c856b0002)))))))) (q (q (q (q (q (q (q (w 0x54c21683871506 0x45b889168003 0x60a98ca502a6 0x31d4392867514a9) (w 0x2144425856b1b46 0x1ec0a980011092 0x1362000c42d070e 0xe1c4118aa3103e)) (q (w 0x10b440a8829099a 0x13620a9c0010252 0x10b40a9882b0ad6 0x54e0008829103e) (w 0x20a40a989711065 0xe1c00087ad103e 0xb72000c355085a 0x2cc0488bf30e76))) (q (q (w 0x10b6252832082a7 0x330428c82030d7d 0x19d419083230472 0x29e435a89c9117e) (w 0x2ada252c7c11162 0x21da26cc4a30226 0x33b42fd85919926 0x158c2b588b709b2)) (q (w 0x16422fdc07b1122 0x33b426c85fb1a02 0x12942b1856b116e 0x207403d88910252) (w 0x224406c883d0722 0x30f2252c00100f6 0x6dc0d384b30472 0x190c33f86810642)))) (q (q (q (w 0x1ad44e4859b0b32 0xdd42c845fb8a52 0x19bc5458d2f117e 0x158c2b588b719da) (w 0x1f0445588b10bf6 0x22d40b1807b1122 0x224441e84a50722 0x606c807b0002)) (q (w 0x432252c0e3165d 0x1aca2c8c491092a 0x266a2fdcc351636 0xc2468646bf8806) (w 0x1c1606c8001136e 0x366a392c95b0d69 0x23dc39488e30472 0xe1c47087e9121e))) (q (q (w 0x131c28c83ed06d2 0x126c2668915098a 0x406c87050132 0x343204cc07b0612) (w 0x1c1600083091b2e 0x11144718b1d07e5 0x232433f86810212 0x243c494856b18ea)) (q (w 0xe1c1b488e10fd2 0x1c146d189151a0e 0x29f204cc07b0132 0x26dc3378d7d1806) (w 0x337c33788de87e7 0x21d46ba84c50f02 0xbfc21844458936 0xe1c1aa83f28e0b))))) (q (q (q (q (w 0x36404c807b088a 0xd5c44643f38002 0x1ca61ab8870888b 0x8ac518827b0e09) (w 0x19bc67b83530e52 0x15142638d751a62 0x20ca382c49b098a 0x1114382872986ae)) (q (w 0x23dc5148936888b 0x6e41b784c50a32 0x29e2222c49b088a 0x1112382c32312b6) (w 0xfcc000809901b2 0x365c1aa8cee8133 0x1bc21f9c0990002 0x186c3af87a108f2))) (q (q (w 0xe0c673444595ce 0x369223cc8a7113e 0x339a23cc4791a56 0x229449d8927070e) (w 0x2641f98da308f2 0x2dfc584409980f6 0xe44175870487e7 0x324a23cc49b117e)) (q (w 0x29e42b184d919da 0x224423c88770722 0x369c45b4479917e 0x3646c088bf08f2) (w 0x1ec04c88910002 0x158c676896a88f3 0x126c45588af08e6 0x1a2c28c807b1122)))) (q (q (q (w 0x13142a185551656 0x224406c83910936 0x404c883d00f6 0x1adc201895888e7) (w 0x193c24784d11392 0x8e4222859889b3 0x19fc34083210a32 0x272435b84c50212)) (q (w 0x22c426c8945136a 0x13662b587c11156 0x136230dc5bf098d 0x36423988b70722) (w 0x26441e88910002 0x319c40e400180f6 0x604c84790002 0x2f5203dc56b18c1))) (q (q (w 0x320444340998002 0x22e46bf80010132 0x1e5418c40018002 0x119435b409992e6) (w 0x2cc2cf40d988ce 0x54a239c1c1077a 0x54e1de859f0532 0x2c6a23cc56f1525)) (q (w 0x127458944d9853e 0x1cee02c89508e0b 0x32b41b585471069 0x338c304860110e6) (w 0x1b643afc6a50d46 0x1e5600088c1128e 0x265c46fc3930f45 0x24561ab893e91c7)))))) (q (q (q (q (q (w 0x600088c10f2a 0x1a042b38d710d69 0x233450687fc8f2b 0x1ad24acc3e307be) (w 0x1ad24adc6810ace 0x19fc5d844fd89fa 0x54c35949718c86 0x16c10c8ad4936f)) (q (w 0x8e01180ef00aa 0x156c506c60d0d4d 0x156c2a3863a94ab 0x2a0e2b78c3494fb) (w 0xef42fd856f1731 0x11dc2cf42c5858a 0x77c16e4a8b8a4a 0x124c24a815683bf))) (q (q (w 0x2a4e629813685bb 0x2a0e3598a830d69 0x167c0de826f115d 0x15bc30b8613088a) (w 0x12d432186b50d66 0x2e5c3e088ab1162 0x151c5954aa381de 0x3041734b138ab6)) (q (w 0x22c51c89f7054a 0x18245bf8cdd1656 0x854349821b10b6 0x2c7630386a69473) (w 0x2cbe07782ed0619 0xd4445a80010ff6 0x28e43458b1296e3 0x86c42d89b91312)))) (q (q (q (w 0x2c4e3068b2a9473 0x436c8a391079 0x311a51cc35116e2 0x34ea5b8c56f02fe) (w 0x1dbe3788b430ede 0x1fec45f80ef1591 0x348a5ccc0011172 0x2a8a5eacb9719b2)) (q (w 0x2a8e45f88bb0a4e 0x25f43a7829717c1 0x8845b88a250052 0x17cc3148cd70976) (w 0x22ac4588acd0bda 0x18a629386770f82 0x18a25b8c0ef17a9 0x2e6455188bf01de))) (q (q (w 0x1fec45c88b51472 0xd4445d83510002 0x184c3ca8ae68c53 0x9345c98639053e) (w 0x1fd23cac47905aa 0x335c1158c350bee 0xb543ca84431726 0x1ea43fe87f70fe6)) (q (w 0x1fd23cac47308f2 0x2be4541860d059a 0x146c35286a90cea 0xe0c3ca85190a4a) (w 0x202c3d487fd0db2 0x16412942cd8002 0x203431482cc8c1b 0x1a6c04542cd8002))))) (q (q (q (q (w 0xef416c82c48f2b 0x43c0768aea858b 0x23409c8137049e 0x43c61f81329473) (w 0x55c58f82f305f2 0x30245a185d7011a 0x1bb438586f90ad6 0x2fe42b786fd0e2e)) (q (w 0x186217cc6b3037e 0x1da43c486f70cfe 0x1112243c4870ed6 0x36412d84870836) (w 0x2d5c2eb8a388837 0xe2c385841b00b6 0x1acc31681530532 0x30241de80d90d06))) (q (q (w 0x167c23c825b08e6 0x54e0df859b0ad6 0x20fc162438b86a6 0xd4c06c8b2917fe) (w 0x149435286a90d1a 0x2fd4604838b0a32 0xe0c16686d9037e 0xe2e15a8270859b)) (q (w 0x34f220dc3010f2d 0x22c2a3855b162a 0x1a4c67483bd0346 0x21ac426882d0002) (w 0x262166c383059a 0x121e1a28099934a 0x4c43b5cae314a5 0x190c33f868104a6)))) (q (q (q (w 0x8bc18b4a398d6a 0x2f9426c86b69507 0x191432189710642 0xd541a982cc89b3) (w 0x25c62ad8b1c859b 0x204223cc479136d 0x159c16249b786ae 0x19dc56686b50be6)) (q (w 0x2da4429883f108a 0xbe2162c1bf17ea 0x1ad447081530a4a 0xd5c0df8bf50d06) (w 0xb145b382d30582 0x1ad42b384788583 0x20fc42286770a4e 0x14a40a942c590a6))) (q (q (w 0x6fc5fa82c50582 0x214c1638b6682a7 0xb344db815306da 0x19c419b41538002) (w 0x54e1c181528583 0x32fa162c0ed1809 0x12a40a942d3807e 0x28c20a9c6ab076a)) (q (w 0x422142f985fa 0x54c10a86ab076a 0xe0c67583bc82a7 0x18a40a987f7037e) (w 0xed435580010952 0xb3410a844282a7 0x18a444383571262 0x1aac00081530952))))))) (q (q (q (q (w 0x6ec37c42cd876a 0x8a4111879c88f3 0x8bc00e4629906e 0x16c51b4aa3844e) (w 0x4c429c8a3780aa 0x7dc5db4539807a 0x2c560d48c4095c7 0x2c76302853f0669)) (q (w 0xcd24fec54f13f9 0x1a8a58fc68b0d1a 0x27f458f86a5163a 0x4467d4b1d91ce) (w 0x181c5844b1f8032 0x11e60d484789653 0x2d5e30586031659 0x35624f2c67313c9))) (q (q (w 0x14640014b67807a 0x13ec22585609727 0x13bc2bb85af0b66 0x282437889290f06) (w 0x58c0b28167036a 0x243c3f4858f0952 0x23da0dac5630346 0x8542e183ed082e)) (q (w 0x2d9c31c82530bd6 0x2ee430b81b51b16 0xb342c786b30d6a 0xef4408890f0fd2) (w 0x1b5c1c1868305aa 0x214c49b86ab076a 0x14cc5bd41b586ae 0x1dc413c8a388897)))) (q (q (w 0x2b8c29c81310c72 0x1cbc5fd86990716 0x163c1da8479162a 0x6c4094888d059a) (w 0xb541de81bb0352 0x1fa4470890f0706 0x9e4129438b90a6 0xe2c30b8c5e8a67)) (w 0xd5c49b81b50706 0xe2e321876a836b 0x1acc35a86170ee1 0xa73))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,8117522243524337016873),(2,61026049794084),(3,8707732492637753811089),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,89070240825456),(17,14124629614399364303871559000643411974),(21,3136275280045185146885),(46,10323059685930748125403900486127811574508193628164),(47,193140408490553001469529890820),(48,974901),(49,7047484989208865742998),(50,10201727113),(51,1126035161471164563),(53,1053962173800874068),(54,990908476992716924),(58,990904628702060689),(61,4685981954812607651913),(64,108312365498509),(66,14610172621787207172102),(69,8117522243524337041449),(70,549504032302604307),(71,17614096571487847502423012084151386128),(72,14942214005766452543494),(76,1008907483748868192),(79,12886352031),(80,64987621946023566655037574),(81,508960090381066257),(82,95668115996806),(92,8117486221324723634308),(102,105563317837848),(103,117658147291287),(108,8523472958),(120,743134073912107033),(125,69825498636343),(127,1764762774112797123438590556241924),(129,887309743919513732),(133,1148555359906676926),(134,10256777031044749778962),(135,10256777044239291965458),(141,74356059178275094559613072),(143,139652339007607),(144,819742003801809042),(145,12081004669),(146,963870386419859607),(147,963870386419851410),(150,1512804170622910521365),(151,8634058123375895674992),(157,101167352012950),(158,53332622581777),(160,140754468946085),(164,972878684850667655),(169,8264713367052251471937),(170,116561118470228),(175,9335043410327137460389),(180,53331682893845),(181,4787195889158277701776605744447538),(189,4686035998007800537113),(203,860275500295274636),(207,633902378359595186578265948374),(218,9297731035179180892212),(226,1947304454500553425822304321011718),(231,1013405584475791494),(232,972895729294418073),(239,2271823009066154195719340926566406),(246,1008911880453062808),(249,1135035763589218428),(251,26391030816776),(252,1468220762892083268),(257,53332488216599),(258,4501537039771236974642),(260,76473192162267170082062360),(262,100067236470951),(272,4612194978517299175441),(282,99517815881848),(285,1324083581899038754),(286,436900845800628241),(290,100067236438178),(299,26391030841349),(300,572024226576678938),(301,6174711875),(302,6678496064539347533868),(303,12349513772),(307,1148557006153900185),(311,144295842330118957532808900163662967341062),(312,19607695129203419520865495694713159684),(314,738659065681059860),(317,12148048019),(318,572024230268117079),(322,160626238498417080042890779954383341879300),(337,391847256132993049),(345,74356907728502485467472022),(346,14499438109751106387972),(352,855784546461073558),(354,382828510462550021),(358,1008876143438897217),(361,212949262803023434589264822288),(365,864790644458520620),(366,10404346509172259651611),(367,436896998315434013),(379,531454995149824019),(380,12282405037),(381,9076622342513851834518),(387,75566940577960761782354100),(399,34088551759894),(403,88515048620080),(406,855785096552431766),(410,1053962173263609884),(421,7121267469050499432582),(450,436896996973273119),(452,531476438915391558),(453,20605528933519751054439306446489485332),(457,12349513861),(461,328785314866995220),(470,139650863194294),(471,1825580282690812405835944039596036),(483,129756667682949),(494,89070240825411),(498,222108463161378),(499,887298196832829572),(500,109412279795844),(501,950348591616016516),(505,9335043413075513671724),(506,1459208065542299652),(507,1459212463857246212),(512,116561924366468),(514,21878079559),(515,21878194247),(516,1753287),(517,292183169190877664491053064261),(525,6678527593585029709868),(526,64874877280281),(528,14942340130748496445506),(529,1139539363417989148),(530,923326993851793540),(533,9298212976966775767068),(534,4686004479955556556838),(535,986377388634980484),(536,1058434982672908420),(538,128657491853447),(545,105565264314520),(546,18445188617121266254634220855740317702),(547,436862909092601864),(548,14027366544),(549,41875671810459878159685450154482335769),(556,6346400623618463760516),(559,139104999022685),(564,6789122479188201308292),(565,995363695423553564),(566,990887036314665093),(567,1157531219254452268),(569,436899745752399889),(572,118477608307068424572575750),(575,9297974255402750197884),(578,12396644407632368042000),(579,67706930267898187846189152),(580,9335106465120168443968),(581,14027423888),(582,15034097808),(594,50583239565331),(595,981902380739747986),(598,8264956594971798028384),(604,172882219932000291958871435740503964106758),(620,778600533812432116041094223078154927020079823078734036998),(624,999917878962077846),(627,1053962173263609909),(638,4686022498754193219646),(639,6789217068524404834328),(641,184665178854596613),(644,9445881518899032973502),(647,1108008118578200754),(665,490918750682685448),(667,2150173130585465956269840052797468),(668,11602052058593754274382316645613289365987657908230),(669,729668911339962433),(692,572025879401341013),(697,247715573772001300),(698,2576128491667288936085706539925510),(699,12913153249393756520478),(700,12913288357382577635358),(708,1008928926708973726),(709,1144037465621479582),(710,1144036915530088606),(712,10256772556582583205911),(721,247724370804678691),(732,8523276310),(746,105565264216189),(750,64874877411369),(751,57732997103667067967709334),(765,1416257952161052302910156332573775765222588422),(767,130300450308140),(774,328789163828871185),(780,4686022498755132506159),(781,118761551708325),(782,1648386740300103726),(784,172883715414947215111058485853499808677894),(785,19042611016973841802141704),(787,139654017663150),(788,815242252061605928),(797,1053962173263577112),(799,138550679355445),(800,9445872513896182890549),(803,16845807780),(835,540485287773020192),(844,216197523877076997),(859,69826371108926),(860,46733808001044),(862,138548666081304),(863,896269657059958801),(867,1153061708313116862),(868,869299743725060230),(878,12148048035),(879,14352044320389790793794),(880,14499438098204019703812),(881,4990007617582793082266799927664660),(882,8670771450496058425507),(883,14647012050793696116740),(884,1338767789881998520019520950681604),(885,14794766178158820032578),(886,14610172612439680614406),(887,15089733908562725355524),(888,15089787958356128956422),(889,8154447286004326498332),(891,14351918195407746891782),(892,14462598659850004201478),(893,386269332112014665571836854288),(894,14794640053176776130566),(895,8052280037359399938320097612021766),(896,387348603703902224),(897,3252501),(898,139102919524565),(899,138550008840245),(901,3252503),(903,3350807),(904,1157564205408059488),(905,3219739),(906,1153027620230922289),(908,163423802844805316831514509316),(909,9408708773487305965718),(913,3350817),(914,534855084482293100263378501655),(915,3252517),(916,138548934615068),(917,23576045938032255156076560),(921,3219755),(922,7969952807730374017158),(924,7584186447),(925,12961453738228705761251635348446978052),(926,99516876472360),(927,50583642480708),(929,544987237797502998),(930,75566940325728392431321220),(931,10967185769380489306516867143272808452),(932,89070240825351),(934,3219781),(935,3252549),(936,1126035161202704531),(938,3252551),(939,3285319),(940,982950083301467676342885695494),(942,12885926000),(943,9445877019149641695297),(944,53331616079897),(945,4686022498755535527998),(946,218260172464162),(947,15053020595190753755202),(950,563017031214661709),(951,11601918232341001958239300127667956401904984129542),(952,20604981281222445425494349635869868038),(953,5152341173534742342002605238239382),(954,7583948848),(955,4686017983609291055126),(956,3187039),(960,819754649997312054),(962,3187055),(963,3219821),(964,14499618272979467206722),(965,3285357),(967,238718271061565460),(968,89070240825416),(970,636377654011996462687779258409),(971,774708206148550700),(974,89070240825384),(975,13540207406371123019780),(977,1144003375592931454),(978,729668911339962396),(979,963859390498111574),(983,9335178522164450705573),(994,810737003167514676),(996,954852191243370580),(999,1053963823134769180),(1001,77682560577619534917410966),(1003,864780198695960640),(1004,117655663714311),(1007,1008895386771816544),(1010,1153060607593128056),(1023,729666712316706840),(1026,1153060607928238124),(1040,819744202422255670),(1043,9335106466769972928608),(1056,89070240825464),(1059,887255861339529241),(1071,1134996176338190460),(1074,65973986369577),(1085,423386199433338905),(1088,139105066909816),(1098,98966247579672),(1101,116561454334093),(1110,8117526748223073468548),(1113,1062966072104558756),(1122,4169401049959085973529),(1123,108307264643080),(1124,531458844581601302),(1125,120960574849203),(1127,527418074038609775691406917768),(1129,990909030104408205),(1131,140203572158634),(1133,138003475005653),(1135,9371774751292563538046),(1137,1144015472569761918),(1139,11544002625),(1141,130855172759718),(1150,1148553160681996466),(1152,1139539363417989240),(1154,72241139578356694281363497),(1156,138551351410741),(1158,1139548710139298005),(1160,720662812335161484),(1162,139654889193537),(1173,12081004609),(1184,99516876472440),(1185,508960089374457885),(1186,423386197889835030),(1187,16980598910),(1188,120960776315059),(1189,2150158270771006118228631549427716),(1190,105565935550609),(1191,77077212341178725563400278),(1192,1582191373794258791636246970105860),(1193,8707917141872414662796),(1194,8264956591673263145056),(1195,139103993102500),(1196,116558433640501),(1197,572022030372397118),(1198,121504424476780),(1199,5172640920948294274554240267657366),(1200,120960776315027),(1201,9076798002144061595846),(1202,1139548160517644445),(1203,572010485164728352),(1204,100065961246871),(1205,137453383598258),(1206,129756667609221),(1207,436900846606229533),(1208,139104999809181),(1209,12349513875),(1210,9076770979996407218326),(1211,140754603188460),(1212,1153060609606721693),(1213,118761551708229),(1214,2150158270771006118235229424582662),(1215,572024230804963383),(1216,16577396917),(1217,1157564200911634496),(1218,954858789118541908),(1219,1139540462862246052),(1220,140754468946093),(1221,27204003916433218269806615),(1222,436895897662758932),(1223,532378599941069271115811201170),(1224,129755526897837),(1225,8302007716801951219848),(1226,120960977666261),(1227,12349513891),(1228,7121267459704650645638),(1229,436889300727308305),(1230,12080128040),(1231,30240126828564),(1232,1139539363417227292),(1233,1153060609605869661),(1234,101167217877155),(1235,12148121763),(1236,628947897159993720095179522198),(1237,1135012669414613016),(1238,563003285440167968),(1239,1148524020670529670),(1240,106115154485426),(1241,6510313551),(1242,572024229395619902),(1243,138548666179608),(1244,12886179893),(1245,9408979025751650787518),(1246,106115154485412),(1247,508936997617082376),(1248,247722721268752392),(1249,140204713017537),(1250,1582191373794443236556237485244420),(1251,725165861937872960),(1252,69825297104947),(1253,40136872591377),(1254,531476438915391510),(1255,139653010940059),(1256,35738288791561),(1257,508966138030718993),(1258,508966138030858257),(1259,1744450650320982405170890815881220),(1260,77380661371280285215678598),(1261,990912329042010308),(1262,1058441031262027910),(1263,139102919499972),(1264,10773146265066383122436),(1265,64874877435911),(1266,7932928714643804045465),(1267,508960089106333704),(1268,135255903486023),(1269,135251071197255),(1270,74355062734282909073047600),(1271,328785314464317460),(1272,14631002263),(1273,15704875175),(1274,4169292959168036372505),(1275,8707786537483153735837),(1276,100063477383175),(1277,117111747092643),(1278,1153060607928934573),(1279,128657491853424),(1280,13758660749),(1281,382835108740366361),(1282,15839035461),(1283,15838257189),(1284,50583374045204),(1285,990898031430934668),(1286,1139548159443837101),(1287,990904629574500509),(1288,8117549265122504188050),(1289,8117490736470296862873),(1290,328785314934104084),(1291,108308070047764),(1292,3578997142212260896793),(1293,7932955736791659724953),(1294,97925795618181276546441241),(1295,75319768064036),(1296,3579096243393221804052),(1297,7969961829224420925593),(1298,14610298737421724516418),(1299,139650191532151),(1300,508960090381426720),(1301,328801260268757017),(1302,3579051196402905620505),(1303,12148162597),(1304,12148162733),(1305,1144013823100829761),(1306,164709626901468338884109904176167998504964),(1307,15952379017738503676527144149654249478),(1309,122610177499282),(1310,120960574963917),(1311,436899746758762521),(1312,869292046472691846),(1313,391847256133091353),(1314,91818415226921),(1315,9076766473646993752159),(1316,414377898519330836),(1317,7231862335960697806933),(1318,508960089106317320),(1319,4169401049958951755801),(1320,106179065725941981353646033718396168765444),(1321,67626139820052),(1322,1139548158436941981),(1323,382835107532316680),(1324,118761551593651),(1325,7969952814327645249700),(1326,1139529467276443805),(1327,531454996156563478),(1328,139104999932013),(1329,9076653868811560337447),(1330,140204578537635),(1331,77378373727311667429376134),(1332,1008927277105840280),(1333,138551351476289),(1334,995381289220677764),(1335,869290396399935622),(1336,247711724743057416),(1337,391843405828882440),(1338,713079154663467799570886598672),(1339,990887036314656913),(1340,572025880072405054),(1341,3579060193705750372372),(1342,9335106465116410019864),(1343,508966138030923824),(1344,1135036313747824852),(1345,12148162693),(1346,4169401060404647960605),(1347,76472380289325454377328772),(1348,9076793500193768792262),(1349,508960089911697440),(1350,50583374045252),(1351,4169292948172920094745),(1352,140754468692181),(1353,3579091706258489786385),(1354,9298226489421435977940),(1355,130300517498972),(1356,508967237542289425),(1357,71334445515386897232633881),(1358,116561924366477),(1359,1153061708850094270),(1360,139650796011665),(1361,99516876472432),(1362,1582186419313723367543556622385158),(1363,8191322758108935512214),(1364,135253219131503),(1365,118210788900975),(1366,130856313733286),(1367,7969885235041178214486),(1368,25994856929566480065085456),(1369,129205771018404),(1370,105563317248024),(1371,999917878962176150),(1372,414377898519330841),(1373,69827377856604),(1374,9408965512754416566462),(1375,855784546460819582),(1376,62129654865929),(1377,981879837932413068),(1378,774687862700204076),(1379,74356870862036485904154771),(1380,4612122914324044087316),(1381,531458844581601318),(1382,563017030879158357),(1383,9408965512754617630815),(1384,116561118134325),(1385,129204428841123),(1386,14124629661441085538430061719322673156),(1387,67078128689202),(1388,137453047832754),(1389,738659064875753492),(1390,508967237542551600),(1391,205521622862499596563317391364),(1392,1744450644276205706123557501714436),(1393,10846928736112460767240),(1394,508966136889843753),(1395,2292174757820739162940200003551238),(1396,414377899861377029),(1397,1582191373794258791633498526580740),(1398,128657491853432),(1399,1926992330709070757955680296026116),(1400,5192928283521803088329183917916185),(1401,14757827656764711682078),(1402,122602056810528),(1403,562997787881611284),(1404,1139548708125474840),(1405,35665341036674993155678229),(1406,10469965889),(1407,1157565308946219104),(1408,314460346467187013344116736004),(1409,140754468700333),(1410,130299711848496),(1411,572022031244836955),(1412,1053962173263740972),(1413,139104127500408),(1414,2150098839976533167854894152990724),(1415,2251510887994791519974630409420804),(1416,130306759041187),(1417,76473302901278406086074432),(1419,1157564200911495232),(1420,9297974263098257735804),(1421,2576170576490284032236265043787782),(1422,9445872500150542802972),(1423,128657491853384),(1424,990910679707459780),(1425,436879402505281544),(1426,4685752248139048673321),(1427,116559775957057),(1428,9335119983066211516460),(1429,1053962173263904832),(1430,1053962173263806516),(1431,46732801245209),(1432,508929300297293832),(1433,4501505487631985008666),(1434,382836206641291283),(1435,12961311734124079252163651856108781572),(1436,27223612566436468823339090857851767654379073798162),(1437,328789163828871193),(1438,4427655473586143207449),(1439,436871705521192977),(1440,184663529318678545),(1441,2576128492272046993798200480104454),(1442,118479416146543790589607942),(1443,91300921726224549449396644689578194371657057188315142),(1444,128657491853352),(1445,1148557009979408577),(1446,1148557007965921406),(1447,2656650927478499573766),(1448,109406776270916),(1449,109414628065353),(1450,202684525636100104),(1451,1067472970535247924),(1452,9445746397716004733009),(1453,131399223705648),(1454,328785315336847385),(1455,123314344747336099095494722),(1456,138550545711149),(1457,12885884981),(1458,436895898602283033),(1459,237708063293524588113074257929),(1460,4169401045560502591513),(1461,1053962173263822902),(1462,1008892082800304153),(1463,101167217917989),(1464,1182071540368334500109677942478795286432129030),(1465,1139541012483833908),(1466,10883876259756947587076),(1467,2693463351933144473625),(1468,1677885447),(1469,4989943235028162873250335076589576),(1470,866596112242180292797012377630),(1471,16980467932),(1472,99517748674625),(1473,572024230804963393),(1474,139105067040981),(1475,4990007617582793537179848369430674),(1476,869295345544609965),(1477,106115154485421),(1478,810737003167514689),(1479,101167217877125),(1480,69826907463703),(1481,7822140146764233809961),(1482,77682560577619534917451926),(1483,53332421550100),(1485,135253218680871),(1486,563017031214604365),(1487,141304291393633),(1488,1139548708125802560),(1489,5704802324),(1490,1947304459941199242945950717706246),(1491,119311239938145),(1492,238717171549937672),(1493,69826908135471),(1494,4169256928721749909529),(1495,69826908004383),(1496,307041169819196846699693965332),(1497,1926992330709070757955680631570436),(1498,69827176611919),(1500,572024230804463647),(1501,188188649182078803550041849860),(1502,25692736069540179337207812),(1503,436889300727177233),(1504,141300130111585),(1505,77682191642739159902486668),(1506,34155733401252738070028296),(1507,508966134742261777),(1508,4169401032363879833612),(1509,172882219932017626141809767078320173989894),(1510,139104999932077),(1511,1062971022390223012),(1512,292768063391211537),(1513,139103322169557),(1515,508966134272499729),(1516,508960090515742797),(1517,1157564205408174192),(1518,1157564200911765568),(1519,831924723608161131886698168329),(1521,105784551419031454325391380),(1522,46734747738132),(1523,1008905833407053868),(1524,12953510069),(1525,62129588428848),(1526,995342252396421145),(1527,139104127500400),(1528,310774765319299077),(1530,2147688455),(1531,99516809248880),(1532,6510207008),(1534,8744747577975179051165),(1535,508942496181854240),(1536,1787970838340345860),(1539,864790644458913857),(1540,572010485097603104),(1541,139101375668388),(1542,100063746375747),(1543,508960090515644448),(1544,864785694038827049),(1545,819754096349077556),(1546,104465886896278),(1547,1153060607928541310),(1548,9445872497404179644460),(1549,9445881500200824635436),(1550,1004372544080232510),(1551,16911966248),(1552,99517413392449),(1553,122105640140007374858846224),(1554,9408947469215358951590),(1555,1148524020133961894),(1556,1765480330611736622),(1557,4686022464116690862106),(1558,572024230805094455),(1559,531454995955179542),(1560,16912842817),(1561,12886376573),(1562,2576145827663652890332513010057222),(1563,6044460151296605260381442472689690),(1564,2150175607069896720337866078683142),(1565,90712930852872),(1567,118780098020886115820675078),(1569,973046562987099060803037364230),(1570,1582191373794627758048966672064521),(1572,283744370790965256),(1573,292170473846228521325665894420),(1574,3209981194294838632456),(1575,391847256133115929),(1576,75566055071195379098968221),(1578,1459212463857246217),(1579,76473192162263870943240276),(1580,1153061709118185647),(1581,35666890761363059643064389),(1582,572010485097562141),(1584,508960090515800137),(1585,572010485097168925),(1586,563009333223923732),(1587,138551350525981),(1588,819684822552518693),(1589,106115020243097),(1590,106115020038291),(1591,140204712665261),(1592,9372085521654668328988),(1593,139648446742653),(1595,139104999932101),(1596,9445881518899301408958),(1597,15839297573),(1598,9335047913369357680668),(1599,9371761239394169684094),(1601,16912908460),(1602,105563586273344),(1603,1107986675685277831),(1604,75566940505900969258008722),(1605,99517749108869),(1606,9076626847213796245663),(1607,4686004472810408943686),(1608,436889300592893960),(1609,864790646204022848),(1610,16912416833),(1611,999917328065290387),(1612,1153060608667132061),(1613,4685981954812271992864),(1614,140754468946155),(1615,76473192162267170082291764),(1616,97314363244624),(1617,1139507474359156876),(1619,100617327509624),(1620,1153060608600146093),(1621,1053962173935091798),(1622,1144042962843959422),(1623,972878684850667652),(1624,508960089106333764),(1625,1153060609606901933),(1626,382836208453320729),(1627,9445872506202085826686),(1628,1468212514876760087),(1629,74356059205296692592320662),(1630,119988322805682997972582406),(1633,990898031430869125),(1634,819684821747048457),(1635,184665178586136593),(1636,436871705521209361),(1637,572024230804963375),(1638,12148162723),(1639,120960574709893),(1640,101167285051446),(1641,163424407381511107640194809860),(1642,636367678935053049598718189609),(1643,38387748713332559537995867),(1644,50583239335955),(1645,414377900465627161),(1646,139102986657965),(1648,8523276326),(1649,140754468946125),(1650,1076490617700843655),(1652,123151745294385),(1653,98960409002033),(1654,67103352950424095817187383),(1656,12027714032506381869073),(1657,684613119762669589),(1658,139654017663153),(1659,1108004270019068039),(1660,508967238280945737),(1662,138551351476288),(1664,16913006645),(1665,83015275585544),(1666,436900847075696665),(1668,1153060609606820053),(1669,98966516015132),(1670,12080873537),(1671,9445872513899673854072),(1672,123616244075262640916799494),(1673,100617462104217),(1674,12282405017),(1675,74355727132375418844422291),(1676,100617461989529),(1677,436878302859436040),(1678,973052910991620419142946406432),(1679,990908476455616545),(1680,7121298996998213705881),(1682,16912416821),(1684,123157382692929),(1686,4169292952571235082265),(1688,128657491927237),(1689,9408979025750845300893),(1691,123155772080181),(1692,9408978994412817670278),(1694,1053965472738410592),(1695,70730204146705235658973346),(1696,138552692867125),(1697,1148553160681898150),(1698,9408979023553500029150),(1699,77380661420849020523962558),(1700,105785658223675876898922526),(1701,76776124651994073097543806),(1702,1144014371111755800),(1703,1144019870683160640),(1704,100064081936503),(1705,4169459609948582846505),(1706,7969822190145161535621),(1707,141304157175905),(1709,76473302856242410617045036),(1710,2555858464787801225028059822866436),(1711,783714856385847430),(1712,529890325310404170320494034966),(1713,1139528917520195737),(1714,130306759041144),(1715,1648386740300128302),(1716,869290396399902854),(1717,6383294112315840020625),(1718,5111721881337272548901022252204165),(1719,963840147165290563),(1721,9408947493956786774206),(1722,118761551708293),(1724,9372085523310244962496),(1725,950324398870159430),(1729,819754649057902646),(1731,982952199622686833986762940422),(1733,1947311891812675323878802223988742),(1735,160627734123328491625226177951131058176004),(1737,1134996176338190401),(1738,12349513848),(1740,123159866671191),(1749,4161200135),(1751,6789217065775223832688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2e33f86810715 0xef20dac3510369 0x14e20ddc1bb05b2 0x6a42b942d989b2) (w 0x6ec166858f05b2 0x6ee15a83228353 0x121216cc5eb0c65 0x12163198637087a)) (q (w 0x1043d882d504a1 0x181c31d44d9807a 0x15862a98bcc8a73 0x1e021f9c97107e5) (w 0xab4106457385fa 0xab619f8318841b 0x350a2d9c4a90de5 0x19a454f46f38cd2))) (q (q (w 0x1dae3358d728e5f 0x29aa3c0c54b104d 0x18456547b1876a 0x232603088c8904f) (w 0x2d3a51cc54719b9 0xcec4b94a6b8086 0x198e3318c8e953f 0x18a4c7c49b131d)) (q (w 0x11846c540638336 0x2c561cb8b249597 0x28da4afc4ef12bd 0x66c2ef4a37807a) (w 0x2c965fc8d1c8bbf 0xe2a222c4670889 0x199c6c7438b8cee 0x2e6612d8d86969f)))) (q (q (q (w 0x17ea011c03d0045 0x26cc3b745fb81b2 0x2ede3448d328edf 0x257a5eac2251815) (w 0x118451b495f8cde 0x1b416a8326946f 0x1fc42a986930fe6 0xe0c0da84a906aa)) (q (w 0x34546754be1859a 0x28e421b8b2c97e7 0x1cb43c385fd16fe 0x2b2c5b3863915c6) (w 0x2eac3598bb90c26 0x163c1c180d909b2 0x2f845f9831b0d26 0xd5440c85530d06))) (q (q (w 0x24ac1a981b5059a 0x2fcc1de8d15133a 0x1e1e1a88be10706 0xc8a5f9c2d50fe5) (w 0x60e0c281831392 0x61630b82390859 0x2b2c5b385330c71 0x2ee43228322885b)) (q (w 0x8544c3453382fa 0x2d9c31c82530bd6 0xef40c088751596 0x1a0c35a8bab06a2) (w 0x206c3de88990aa6 0xb342c78383036a 0x272616a83550f0e 0xae614082b90149))))) (q (q (q (q (w 0xa441d7801f14d9 0xd3c17385010196 0xcd42f4825504c6 0x261c2a7869b0a7e) (w 0xbcc34185b90d6a 0xed440f8817163a 0x154c4c34bfb9b56 0x26e440c4bfb97f6)) (q (w 0x170c463887c9807 0x2fec1a882150bd6 0x7dc30885eb042a 0x18dc31c80a704a6) (w 0x2b2c0e28b67085a 0x36ac06c83bd0a66 0x6d416a89c9030a 0xd54166858f0706))) (q (q (w 0x716565863881b3 0x9ec0ac82550571 0x1e40a7879d069e 0x5dc0b889a714ee) (w 0x1acc1198611133a 0xd4c41b87b319c2 0xeb441d868305e6 0x76c2a986ab076a)) (q (w 0xd5406c881517c2 0x6d41c182cd0f0e 0xae6314831881b3 0xbec12185df0761) (w 0xbf408f8a1b0232 0x203a1d6c65b076a 0xeb2216c0d90cba 0x1aac44588a50676)))) (q (q (q (w 0x36432e866500c2 0x197464a40d9885a 0x6c3a241b5836a 0x2eb406c43ad8022) (w 0x184420485ca885b 0xc9c04545df8d66 0x272641887878aa6 0x1a4c09484a906aa)) (q (w 0xb3406c82d5036a 0x28c44734a1b8706 0x2ffc0d180030aa6 0x12a416683831436) (w 0xbf406c81b50252 0x286c32e8afc9437 0x1a4c09484a90f0e 0xe0c06c82d5036a))) (q (q (w 0x1e1c5b4892e8f0f 0x36450d865d0706 0x286e08285b88f0f 0xe1c4e483870859) (w 0x1a4c09484a9114a 0x1e1c06c82d5036a 0x10b46a882cc885b 0x30fc23c442d8f0e)) (q (w 0x207c0d4818515f6 0x13640da86931036 0x19741de81b10eea 0xa0d4c0d905aa) (w 0xef40d181a90aa6 0x10b432e82cd0706 0x4a425482d50f0e 0x21440d4c1b501b2)))))) (q (q (q (q (q (w 0xb3c11588368363 0x1b40d183bd0886 0xed440a85530706 0x6d434981290952) (w 0x197406c82cd0352 0x30320d4c3550362 0x6a4445442d8d06 0x33ac193806c88f3)) (q (w 0xb341aa88190aa6 0x4a425484790cba 0x6a40da869301b2 0x24d40d4c3510706) (w 0xc9e1178314859b 0x27b21c1c0310299 0x14c39d44798466 0xb36166891c89b3))) (q (q (w 0x132a01bc03707cd 0xd44445473b87fe 0x1a0c39285b88f0f 0x10c01e84148e4b) (w 0x10e2b38156807b 0x13a44e4c9690a2d 0x2eb61798a4295f7 0x261a5f0c03502ed)) (q (w 0xd4c43786090456 0x24d40d8891d0a96 0x11ac6bc41b1992a 0x54c1aa891d08d7) (w 0x1a4c1da81b1125e 0x1e1c355811f192a 0x54e4b48ab6823f 0x24d40d48bd31239)))) (q (q (q (w 0x11aa08fcc95023e 0xb341aa84a90d26 0x47c64a86ab076a 0xbe0178230823f) (w 0x6c600e822310d9 0xb36009800b0ffd 0x2032235c5210e7d 0x115454e473f8352)) (q (w 0xed40948c068f0f 0x6a41a888890352 0x2a761f8841292d3 0x1ad25e9c3511111) (w 0xe2e32e838b0ee2 0x1dc65da8677121d 0x18f631e82010649 0x2fee5bd805b1045))) (q (q (w 0x23e2602c6db0d89 0xd141894c079452 0x1d863b089029817 0xe26231838911fd) (w 0x21ba61ec37d1149 0xdf44514c419aca 0x44532812e988f 0x192a097c68f0d22)) (q (w 0x18f661f82b50c7a 0x1d0e0c3818b0e85 0x24c21c4c4650711 0xeb2532c8330aa2) (w 0x14242af43ad8032 0x14264dd866b19c6 0x17e09b80ed00bd 0x21aa629c4930969))))) (q (q (q (q (w 0x17c5cb4c5f9462 0x166c66c857905a6 0x1b3460b405f9452 0x31d61be88a685a7) (w 0x5c6444c8186ae 0xeb621a83ac9913 0x64c647c5190115 0x32962b185890b36)) (q (w 0xeb265fcbef0d45 0x17841d64cc194aa 0x2c9661c8b248bc3 0x178667185e10d45) (w 0x1b341bd8c790d86 0x25a44a3866d05fa 0x2bfc5b2882e99bb 0x25bc4174aff8922))) (q (q (w 0x2bfc3628563125a 0x25a44a3837b19ba 0x28e45964aff8cda 0x214a66ec5cd14aa) (w 0xdec64082fd0896 0x19ac1dc83b706ae 0x112e1ab8929111a 0x121466fc5d70c39)) (q (w 0x1bdc37887690f42 0x339e5bd805b00aa 0xd241bf864b10a6 0x19b417e8937069a) (w 0xedc1bd89691902 0x124448787e90772 0xd5c49d865f0e86 0x14346524cef8b1e)))) (q (q (q (w 0x214c32c8c05194b 0x4a4640866d05fa 0xee41bd84a9076a 0xd5c6778931099a) (w 0x30162258357111a 0x1bc431b87a119bd 0x24dc5bd8055146e 0x1fa41bd89690b1e)) (q (w 0xdfc3268655121e 0xdf445384370702 0xd5c348868f03e6 0x64c28c81729903) (w 0x158c2c4859b0332 0x1be42e88b248333 0x2dec30880550c66 0x66449b86db0d8e))) (q (q (w 0x214c3258c811262 0x229c49d807f0cbe 0xe041be84371066 0x7cc1a4835506fe) (w 0x19d4348868f1862 0x124460286550c9a 0x243c470844b099a 0xd5c1bd83b50fd2)) (q (w 0x20aa0ccc3b9076e 0x1b344dd8c1706aa 0x117c2cf444b928e 0x302a22fc48313aa) (w 0x298a4eac3b50252 0x6c408ec24d023a 0x21b46458317042a 0x1872531c66d109e))))))) (q (q (q (q (q (q (w 0x18443b583ad0b9a 0x1bc43b487a1090a 0x295402a805b0dee 0x19b4426886b16f6) (w 0x12163ba8bf5128e 0xeb431986110ed5 0x2d7c35385cd0bd6 0x20dc02f8a550a32)) (q (w 0x1bc43c18947107e 0x21823b5c77517ea 0x2dee3368b7b00b6 0x269c10a811d0e89) (w 0x1dac5bd8c8b062e 0x251c531848508be 0x25a44ea8abf0cda 0x4745188868823b))) (q (q (w 0x8a4221411d86f6 0x47417e857310b2 0xd4c1bf838106fa 0xee41db83b50252) (w 0x25a41bd81990896 0xd541be881a823b 0x2d923b5c11d090b 0x28544784a63891e)) (q (w 0xee4416884d01d2 0x112e4b4837b0896 0xdec40a866d17f5 0x196255fc3b9076e) (w 0x19b42258abf14c6 0x25a40cc8947023a 0xbf4242444b8ed6 0x21f208ec11d0896)))) (q (q (q (w 0x1dae31c844b88fa 0x28a42598a1d00bd 0x17344be8b5f0926 0x2a2c52a8879165a) (w 0x1bc43c186f90e9a 0x22144dd888708be 0x21fc3dc8969128e 0x17e49588891472)) (q (w 0x17a50ec611159d 0xee41db837f0702 0x4741be837b0332 0x1a9202fc11d1a1a) (w 0x120c2cf411d8a12 0x19b4673884c8a13 0xdfc1be864b1142 0x240c496834d0692))) (q (q (w 0x12441dc83b706f6 0x1f643a1896905a6 0xeb2531c4cd0cbe 0x32943658a390c3e) (w 0x19644368a55109e 0xd5c1bd84a90252 0x25a416984cd128e 0x2afc3368c46957f)) (q (w 0x2afe53183b906a6 0x117c37c8beb1649 0xd241bf8c0d0c96 0x25a44a383b7069a) (w 0x1f643a181990922 0x197c5458bf9099a 0xeb2567c3b900be 0x1be452a8b250b9a))))) (q (q (q (q (w 0x8cc126845f106e 0x34c18b8337042a 0x13343ec84a9094e 0x129e32f8a8b17f2) (w 0x1a9c36585eb16b5 0x196425385470a1a 0xd4c1a4837f15ae 0xee41db8acf069a)) (q (w 0x2afc531865f0e86 0x25a41bd89471702 0xede334819900be 0x2012253caff0909) (w 0x20c4497836b0d9a 0x20b43668b1c900b 0x16dc61f4a6386aa 0x28242cd86f91872))) (q (q (w 0x192c036851908be 0x207c1a6834906fe 0x2fd45b28bf91516 0x7b457e865f0e86) (w 0xedc2538a630b1e 0xd5c25483b50252 0x12444b489470772 0x22820f6c19900be)) (q (w 0x2b3c623434986fa 0x25a41698349187a 0xd260f682fd0332 0xd3607485291411) (w 0x7b417e83490909 0x1be466e8b2483db 0x21fc4448a8b08be 0x24ac1bf88790f72)))) (q (q (q (w 0xb4c443888b0e86 0x25a40cc89470772 0x7b468681ed00be 0xdf4454405f86a2) (w 0x223a0ccc96900be 0x146450441ed86a2 0xbf451943498d4e 0x7b402f89690332)) (q (w 0x122a02fc05f12d2 0x2d6431a4199889a 0x35141d38611039e 0x19b42a9857d18f2) (w 0x12842c18afa839f 0x25340cc85b0874f 0xeaa0ccc9bb0afe 0x6640c88d45056e))) (q (q (w 0x64633589bb0afe 0x31920ccc0e915ed 0x2da449a43ab8a32 0x17c169892f076f) (w 0xee64288969192a 0x21441dc83b71009 0x1e5a1dbcc9500be 0x543f583b986da)) (q (w 0x291a226c0130016 0x13a43ed445f891e 0x17c5e88270890b 0x16de58885c2894f) (w 0x22c28c8bf10975 0x13c09c81a30776 0x12a409484a701da 0xedc33088e1121e)))))) (q (q (q (q (q (w 0xd5c42988a705e6 0x55c342834e894f 0x1b9c389878903fe 0x15e4076877d0ef6) (w 0x4f4292851b0272 0xef44b4847313a2 0x30c209ec1bf00be 0x1ec425382fd1462)) (q (w 0x18d616783bc894f 0x2baa342c35310d9 0xa5409e81df058a 0x290c191832101fa) (w 0x23641a982f3083a 0x19845fa8761077a 0xedc02f88a3125a 0x25a425382d302c6))) (q (q (w 0xed40948442827b 0x2754180862903bf 0x17c09e863517fe 0xd4c243886a827b) (w 0x4a4169813d037e 0x4f64b484a7076a 0x2eb444242c597a6 0xede02f835110ea)) (q (w 0x1b342a981910d51 0x121e5ff899c8323 0xb1609e805f058a 0x6fc1db81911a51) (w 0x251c1da813d058a 0x1a1209ec969094e 0x64609e82fd1462 0x2ffc31a8a31106d)))) (q (q (q (w 0x4f417e805f0322 0x6fc1a98c5e8323 0x129c17e82d30322 0x2f4c0c8c13d12d2) (w 0xb4e2c28c50858b 0x64402f84870589 0x1eec0e78b2c858b 0x32a435485eb06a2)) (q (w 0x1b342a989fd17a6 0x6fc69483bb1256 0x129c09e8191058a 0x1b341aa8b1c827b) (w 0x20bc5ff88148323 0x6445b6805f06aa 0x20d202fc13d094e 0xd4c43983550ac2))) (q (q (w 0x17c1ab893f128e 0x1d7c1da86d912d2 0x17c1ab893f128e 0x115c307405f92d2) (w 0x6465238c0e827b 0xeb20e7c305158d 0xdf452142c5893a 0xf8c26a43b785e6)) (q (w 0x12042fd43bb87c2 0x5fc624448788ea 0xbf419c832e894f 0xe3c0c488c88ac3) (w 0x81c105832e8b0b 0x18d6278814c8c53 0x1b6624f849d02c1 0x1e5a3a1c6910cb1))))) (q (q (q (q (w 0x196424f8c9306a6 0x2fa417c8a83044e 0x1d7e17e83170cda 0x1a3c3e783571655) (w 0x155c2a28be902c6 0xd8442d475f8ebe 0xfaa3b0cc31117e 0x2a0c3a24805844e)) (q (w 0x19b417e8653093e 0x23f43a18d308e8b 0xbf43a289698992 0x1f0a3a2c75f0cda) (w 0x4c00587eb0772 0xee65f482f90e8a 0x1bcc2e582b104d1 0x19b412084090426))) (q (q (w 0xee411389690936 0x1d7c33682fd05f2 0x2dfc16287ae84d3 0x1a24162c31712e2) (w 0xee63af866d05fa 0x8bc402426984d2 0x16fc46583128e8b 0x201634486a68ebf)) (q (w 0x26760ba81cb02c1 0x5223afc75f0631 0x1a340b04149808e 0xeee08283ba93a3) (w 0x1ac435b82971635 0x13440848a6a93ab 0x13ac59049fd89a6 0x291e0748a7a9467)))) (q (q (q (w 0x298e42d8c1116ed 0x822383c35d0e0d 0x1cfc40342098a86 0xb5c161897c8e7f) (w 0x2b1e6a78000957f 0xa12567c0ed15d1 0x1d4a142c2f3083a 0x29ac20280551886)) (q (w 0x290c11b82390316 0x124426a887b064a 0x136c204418b820a 0x2b5e3028b1289b7) (w 0x2ba602b81bd026d 0x30b257bc21b0499 0xe443924afb8d06 0x2bfe16b825095fb))) (q (q (w 0x130a588c64f0759 0x4400c83e707d6 0x18e2589c4350036 0x2b5c42d42cf859e) (w 0x18432f888495af 0x1eec1b487ea9637 0x61c0864b1d8f86 0x170a0c3c3250642)) (q (w 0x32ea592c3ff045e 0x1bf25acc3a10222 0x28ea5adc2c305ae 0x8744a54a3b8a22) (w 0xa94135421d842e 0x1d8403c8291051e 0xc5c18082ff0fae 0xbfc1ff87d696d3)))))))) (q (q (q (q (q (q (q (w 0x2b1c47e8b6d8602 0x2cac33784c70b1e 0x13b426285570a8a 0x13b40e88d0110ee) (w 0x131a0e8cd0110ee 0x19a447e4ac796da 0x155c2a28b2b158e 0x23f66808877098a)) (q (w 0x28f23a1c6690e85 0x1b6c0cf4a3d8aae 0x19a4595868f0c3e 0x4fc5f087d68db7) (w 0x13243af830105fe 0x28f436d85450e86 0x22dc32f800111fa 0x340443b858f03a2))) (q (q (w 0x127c32b8c92827f 0xfe61fc84ca83a3 0x4fc68081d110ed 0x7461368760827f) (w 0x340443b813f05b6 0x167c0598252827f 0x2672059c1bd00aa 0x1e46b684331502)) (q (w 0x1f5c2e18b690062 0x8ac13d8443134e 0x340443b813f0b1e 0x9e459d42db8bd6) (w 0x9c1fa46db84ee 0x216c2fa88ba8e87 0x2b3216dc8bf05b6 0x4fc45a875f8cfa)))) (q (q (q (w 0x294209fc2db117e 0x277c00842db9382 0x2e23b0cb7f07fe 0x1b4c68448fd82ba) (w 0x1e563498794933b 0x186251ec529147d 0x1bdc36f8579072e 0x10e41fa874b0ef2)) (q (w 0x103c0568101004a 0x2e5c529859b147a 0x3a409c8133131a 0x1c02207c5290cc2) (w 0x6940994439852a 0x6bc66346198202 0x17b43578c288ef3 0x4d431c8637187e))) (q (q (w 0x2e9416b80550162 0x28fe14e82370d5f 0x72412b82b50e39 0xbd435780890586) (w 0x72643d8a3f064a 0x25fa0a8c1511669 0xe5c0c242578d06 0xe5e1658698830b)) (q (w 0x1a5a357c5f515c9 0x255a33dc67b0a3a 0x13b4262497f87da 0xb0c56e4a3f8936) (w 0x30d44ea863694a3 0x14b42ce823d034e 0x11f462e807b0ad6 0x33043028964847b))))) (q (q (q (q (w 0x181638088c48a5b 0x294e20e8b3f0bba 0x18e2540c5ed1295 0x1052241c48305ae) (w 0x29141964ac78152 0xaec52081150286 0x1b12522c33d07a2 0x19b434483a10d9e)) (q (w 0x1ac430888ea95cb 0x1f8a475c04b0092 0x2c00987c90352 0x2aa43594b35802a) (w 0x2da65ff87e29553 0x2614134836f0f49 0xce43eb83b100be 0xbec19b8c87059a))) (q (q (w 0x2c02380130ae6 0x26c0498049002a 0x1f8a5b6c7bf013a 0xd743dd4b77981e) (w 0x2db63f58b6d16f7 0x321a5c0c3570fd5 0x1efc00585730672 0xd1c1dc853a8ae7)) (q (w 0x1e8c3eb8b6d0f7e 0xd1e00a800b0026 0x1eac17d83510f75 0x1efc024804700be) (w 0xd1c17d8b8c8773 0x26143df8049008e 0x4c00587d70772 0x24c04e809b002a)))) (q (q (q (w 0xee617e8b8c868f 0x12402383470666 0x4c00587d70f7e 0xee419b4347802a) (w 0x1f5c1a386ab0762 0x5400580470026 0x1efc04e809b0092 0x15ac32b8484868f)) (q (w 0x1b4c1e187df066e 0x5400580470026 0xcde2b1804b0092 0x1a8c64c868b0869) (w 0x182451c88eb066e 0x151c21a433780c2 0xec652a86a51966 0xcdc196837b1551))) (q (q (w 0xd641ad87970f4a 0x2c02380130d06 0x1efc0258049002a 0x15cc3dd806116da) (w 0xd643db4337868e 0x1a242b987bb0762 0x4c3d18b6d0d9e 0xcdc1a380150016)) (q (w 0xec61ad87a4866f 0xd1c2b987bb066e 0x19c400a800b0026 0x150c21a43378f7e) (w 0x270c3528ce30c02 0x2c00987a30d9e 0x10d21a3c947002a 0x19bc4ba43b98de6)))))) (q (q (q (q (q (w 0xd02242c04b008e 0x193c296457383b2 0x1c1434487970cae 0x1f5c58e836514ba) (w 0x11c009814503b2 0x1eec02280150016 0x5400580130762 0x198412b452d8f76)) (q (w 0x1fbc2b587bf866e 0x2c00987df0a5a 0x14b624287db002a 0x193c1628a310899) (w 0xb1646d84c50cae 0x11362ab85450771 0x1f5c00081ef058a 0x14b40a48145067e))) (q (q (w 0x5400580470026 0x24c0258049008a 0x7be19b86610136 0x2c3eb837d16d1) (w 0x543d983370026 0x11c0a282c58346 0x2abc2cd452d808a 0x23ae02580471412)) (q (w 0x14b6296833f0291 0x14a42b9c5730f49 0x7bc3e487df0636 0x14b400a80130016) (w 0x15ca52ec149066e 0x52452e88eb01e6 0x1eec3ef831b0346 0x2c0f787c90a5a)))) (q (q (q (w 0x51419b80150026 0x28820a4c045008e 0x26a20f7c87b020a 0x11c32786531696) (w 0x1312296c09b0096 0x26142c984d3091e 0x24c08281ef0266 0xcdc330809d0136)) (q (w 0x19bc67b45738a32 0x149c3e187eb0a5a 0x1f7c24287c900be 0x146400a800b0026) (w 0x80406e894a890b 0xc1c32587bb0b9a 0x115432b848f1462 0xd8426584c50f2e))) (q (q (w 0x14ac28e867d130a 0x1b3c3f581750a4e 0x16e419287a30d8a 0x4dc010816105e6) (w 0xec0d181f103d6 0x27404987c70fa2 0x15cc08285190636 0x2c00987df0fb6)) (q (w 0x121404d858906f6 0x198400a8149059a 0x5c43d241eb866e 0x1b1436787eb06c6) (w 0xdf42dc87c30f46 0x54005801302c2 0x7ac1bd83370136 0x41428c809b0b12))))) (q (q (q (q (w 0xb3419b84850fb6 0x1e8a0f5c0150292 0x1fac2b586a50d9e 0x17c293887b0f86) (w 0x7ac4ca81f18f92 0xcdc24287db0a32 0x4c3ef8149059a 0x251a0f5c0150016)) (q (w 0x149c43d87eb0ad6 0x2c00988db0f92 0x14b628c8337002a 0x15ce3ed8bad066d) (w 0x7ac32784c503e1 0x12143ed852d0ae6 0x2c00987df0a32 0xcdc00a8149059a))) (q (q (w 0x19f431e86f883d7 0x1f1c3e8803b071a 0x19840f8c0ed066e 0x1e8c5a587eb066e) (w 0x1f0c00a800b0026 0x2e74540448580be 0x290c32282f50d2e 0xec3f18221090a)) (q (w 0x124408287c70fa2 0x15942b680df01da 0x15ac3d18b4b0fd6 0x54005801310f6) (w 0x17c3e183371412 0x1216179833685eb 0xc8c3f1822103e1 0x10d20f8c337090a)))) (q (q (q (w 0x156c2a3852d8c02 0xbd40f887eb1386 0x1f0c2b5856d0f46 0x282443d84910f4a) (w 0x4c3ef8a4700be 0x4140f586610016 0x540a482cd066e 0xbd6355834683e3)) (q (w 0x131432b85bf062d 0xd8c3d2844d0996 0x12c02482f50fd6 0x261400a800b0026) (w 0x24c04e809b03e2 0xbd407d87ee85eb 0xcdc00580130fbe 0x184c3f142f5802a))) (q (q (w 0x190c24b827d088a 0x15ac1cc859909a6 0xc9414e87c70076 0x1984627810505d6) (w 0x15142624347866e 0x12743f583750f4a 0x5400580130e0a 0x1e942ab83f8889b)) (q (w 0x1b1436787eb06ea 0x1bcc2268589086a 0xdec334804b0092 0x7c44c28337189e) (w 0x1334049809d0136 0xbd43dd83470f46 0x1f7c0a482cd03d6 0x1f0c00a800b0026))))))) (q (q (q (q (q (q (w 0xbd61be833683e3 0x6ec1de82950df1 0x8405682f5063e 0xe1409981370b3e) (w 0xec08281f1037e 0x4c3ef87c70fa2 0x540a482cd0016 0x2b60f583370cc2)) (q (w 0x273c2c5850502e1 0x1ecc4a8824e83e3 0x12d410a80270262 0x123c66c83170966) (w 0x25d427287c90cae 0x1f1c3e881f10cd6 0x6ac0de81a30136 0x158c2cd81b30f4a))) (q (q (w 0x7ac025804709c2 0x1f7c0a482cd066e 0xbd60058013002a 0x13943e4848f19b5) (w 0x2c023801312ea 0x7c218fc04b002a 0xbd43dd831f0cd6 0x166c0d181b30f4a)) (q (w 0x2b43ed84e10ac6 0x1f7c04d804b008e 0x524166800b0026 0x1fba056c1eb002a) (w 0x3ec19b41498f7e 0x11c32684e50fb6 0x1e5a0f5c04b0ca6 0xd741b087bb1462)))) (q (q (q (w 0x19540f589470fd6 0x2c00987df015a 0x6f454940ad802a 0x2b426684f683d7) (w 0x1c0446287e283e3 0x1f7c0d581bd0f66 0x1f340058013002a 0x2edc1ae87ea85eb)) (q (w 0xa7417a431f8f86 0xcdc3308323064a 0xa7600a82cd03e2 0xcdc18f83910fdd) (w 0x1f4410f8aea85eb 0x209c3d983370f8e 0x1e940df81bd05ea 0x2c00987df0366))) (q (q (w 0xb3414e812b133e 0x2b427c8337002a 0x5dc22a8a68853b 0x4c50842f58aae) (w 0x8ac559431f8136 0x244400580930106 0x26c21a831f0982 0x1e9405684f905ea)) (q (w 0x2c00987df0366 0xc7e0d18015059a 0x20c2888aa71461 0xc7c2a2817702e2) (w 0x1eec27c849b05ea 0x68c0d987a5053a 0x1f7c049804b008e 0xb34056800b0026))))) (q (q (q (q (w 0xa760f887db002a 0x16c59d8439049d 0x13a42b18b7685eb 0x1f7c02580470cde) (w 0x126c00a800b0026 0x7c43ed87cd053a 0x4c5a687a283e3 0x178214ec0150016)) (q (w 0x253c27486c10cae 0x1e8c4a3866b0d9e 0x5400580470026 0x13e218fc7db0096) (w 0xcdc17980ad03e2 0x1554672819e83e3 0x67e5a586cf1386 0x67a1a3c56b04ad))) (q (q (w 0xd1c3d18b4b0a86 0xc4c32a83630fd6 0x1f7c19b86611302 0x1e9405684ed0fb6) (w 0x11c19f814303b2 0x4c00a81f1008a 0xb5431c419f8016 0x1a9c3f185eb08fa)) (q (w 0xd543f587cf0d12 0x4c00587d706ae 0x12c02486f3002a 0x7c400087cd0f66) (w 0x5400580130fbe 0x67e19b8661033e 0xda43e786891799 0x1e5c3798367163a)))) (q (q (q (w 0x1eec025804906ca 0x4c00587d7033e 0xcdc3308001002a 0x67c5bd438583e2) (w 0x2edc1a387ee87f3 0x4c3ef83b1066e 0x13b43ed80150016 0x67c3dd80ad03e2)) (q (w 0x1fac1c283370cc2 0x2ac127419f87f2 0x366405640ab849a 0xcfc0a14347833e) (w 0x11402387bb070b 0x2aac56e43f983b2 0x1f8c54387b70596 0x1ecc0ec804b0092))) (q (q (w 0x4c005819f0fbe 0x10e60f887cd002a 0x124556861115f5 0x1fbc226c3370096) (w 0x1f6c21c823118de 0x19841fc8309068e 0x543d281f1066e 0x201221cc00b0026)) (q (w 0x1bcc21a854717fa 0x1a24025804914aa 0x5dc2a383b8886b 0x12421a89710106) (w 0x1a2400580930096 0x7c419b86610002 0xb5416c828a8773 0x1f8c173826b0c22)))))) (q (q (q (q (q (w 0xd4c3cb86f30b96 0x1ecc1a083170ca2 0x11402381430772 0x274049804b0092) (w 0x4c3eb81f10002 0x198418d80150016 0x4c3d282c5066e 0xb1621c80150016)) (q (w 0x2e0216cc6451599 0x2c00987d7058a 0x2bd427443b9802a 0xee41ae83f8886b) (w 0x7c43d282c50fd6 0xb1600a80130016 0x50c32881a30869 0x123c3dd833f0626))) (q (q (w 0x1f6c4c684b301e6 0x12c0228047151a 0x1f7c162852903e2 0x4c005819f0f92) (w 0x117c4b743b9802a 0x2a343ed866b0966 0x11c1dc87d70002 0x7c419b86610096)) (q (w 0x1f243ef82c50a52 0x54009800b033e 0x13a432b8a308773 0x13cc02580470cd6) (w 0x25bc2b1836b0f2e 0x1f5c00083670f76 0x7c405683370cc2 0x67c3e487df058a)))) (q (q (q (w 0x2b600a80130016 0x252c3868237030d 0x1f1c3e8803b0dd6 0xd7c3db4435866e) (w 0xcfc16283110456 0x157a21cc0ad03e2 0xa744e1858308ae 0x13a42b182570f46)) (q (w 0x2c19b804b008e 0x1f6a22ac0150026 0xd8c3f58455068e 0x58c21c86510cae) (w 0x1984056819f058a 0x189c5564347866e 0xfbc21a85cd18de 0xa43cb87cd0f66))) (q (q (w 0x267c3ed83710fd6 0xb7c2528375172e 0xd1c3dd82eb01e6 0x198404e804b0092) (w 0x14a40f88129066e 0x67c3e487df058a 0xee400a80130016 0x16e414e4029815a)) (q (w 0x66425a87eb0a32 0x124419b810501d2 0x1140238384815b 0x2b43d5802903ce) (w 0x7242428a42815b 0x103409b81810f66 0x1f1c3e8803b0f9a 0x41426a887b0b1e))))) (q (q (q (q (w 0x154c3f587e30922 0xfe41668519151a 0x5400580130f4a 0xa418483b5015a) (w 0x5da0cfc3370cc2 0x13d42d6848b089e 0x78426684a90126 0xb340cf887b0ac6)) (q (w 0x1e9419b830907f2 0x2c0098015015a 0x113c24540ad8052 0x7261ab87d6833f) (w 0x2b400a80130016 0x338c29f852c83e3 0x251c36686a30d4a 0x4c00580290f46))) (q (q (w 0x7c60f887eb002a 0x17c0f880d90fc5 0x2c00980ad0fae 0x15fc18f40ad802a) (w 0x5400580130f46 0x2d043d941f18fb6 0xa7c5f1877f0dfa 0xb34074841d19c2)) (q (w 0x163c3e8803b002a 0x1fac0f8825715f6 0x198401480ad06c6 0x13bc270403b866e) (w 0x7c412b85630076 0x12c02383630fd6 0x1f6c01483370cc2 0x28c422c403b815a)))) (q (q (q (w 0x253c27481610cae 0x4c3d1857f0cd6 0x12c00a800b008e 0x7843ed809b0126) (w 0x4c01d87a5089a 0x1f6c3e180150016 0xcdc3308029015a 0x15fc59a87ee8077)) (q (w 0x17c3d584ef09c2 0x12a405687db0076 0xee014804b008e 0x19ac2b182570fdd) (w 0x126c2758cf709c2 0xcdc330804b008e 0x26c01d89850052 0x18d2056c093013a))) (q (q (w 0x1e920f8c1e7067e 0x54005801306c6 0x31e43798d30853b 0xa742a684c90cd2) (w 0x524368804b0092 0x134c4a2837b091e 0x7c416681050cc2 0x27404d803b130a)) (q (w 0x5402280290126 0x12605687db066e 0xdec33486d10d89 0x58452187a30d22) (w 0x7840b882f30b72 0x1242b1829d0a9a 0xb34082800b0026 0xec4c287c303e2))))))))) (q (q (q (q (q (q (q (q (w 0xa4049809d0136 0x1f6c19b8015008a 0x16e44a34049815a 0x41402487eb133a) (w 0x543e181f1059a 0x26140148337008a 0x24c04e809b0076 0x1f6a024c0ad0fb6)) (q (w 0x12419b80ad076e 0x5140ed853a8097 0x12402587ab09e2 0x11c009803b130a) (w 0x24c02280150016 0xee014809d0136 0x1e5c36985531605 0xd743e183590fd6))) (q (q (w 0xec3dd802906a2 0xec400a800b0026 0x1eec00a800b0026 0x1484629400b8076) (w 0x5632e811e8027 0x1aea005c00b0fcd 0x1e9c27486110ac6 0x290c11980f90b96)) (q (w 0xfac1f48ce10b72 0x2c341839105e6 0xee5c384e48053 0x288c08c84ef0ee5) (w 0x1e0458940458ce6 0x108a023c58f09e2 0x1f2421888ad06aa 0x1260058d9300be)))) (q (q (q (w 0x11c3e481a90039 0x10c435580150002 0x1ffc1da8425085e 0x1ffa00ac00b0092) (w 0xc44410833f0052 0x543eb865d137a 0x166a014c64d0caa 0x275a023c56f1772)) (q (w 0xb6c09a404b807e 0x28ca049cb4100b6 0x2c052409b8a96 0x29600589ae813b) (w 0x1092056c00b0d91 0x2c1f541498016 0xa76005843083e3 0xf9a162c00b085d))) (q (q (w 0x2c52042cd8016 0xc7e0058a6685b7 0xd2a19bc00b0e69 0x2c4ee43478016) (w 0x40e00581028697 0x27621c2c00b14dd 0x2c05043b18016 0xee600589988143)) (q (w 0x34e21f3c00b1ad1 0x2c45643eb8016 0xde005803687f3 0x1d12212c00b1abd) (w 0x2c522442f8016 0x15542a189fe8017 0x10d624d896a8863 0xa9c0c780c10139))))) (q (q (q (q (w 0x1a2c69e443987aa 0x18244c48c991472 0xd641ad886b105a 0x113e04a8d6a889b) (w 0x2bda22ac1150659 0x27bc47844578596 0x2bbc1a7445981de 0x3d407980e3161a)) (q (w 0x12041c5445f85da 0x170c1f688f1082e 0x854123835b0c12 0x184c2c2845f133e) (w 0x2bec1c88257046e 0x1f7446a890319c2 0x1845d586831262 0xe2e497835910d6))) (q (q (w 0x170c5c88bbd108d 0x8541c5806108b2 0x21ac304821f0432 0x2a22cc93106b2) (w 0x2b422c880b138e 0x22e41ad882d000e 0x182410a838b1142 0x1166498835910d6)) (q (w 0x1cc34f816b02d9 0xdec1e280ad14ee 0x202c41689c70016 0x116418680ef01e6) (w 0xd64435838b1142 0x1c4442682ed0d06 0x24c41a888b91306 0x1134498416b9232)))) (q (q (q (w 0x63c1eb416b82d6 0x1a9a0cdc1210336 0x34da1c5c781121a 0x18241c5868b12ca) (w 0x19c418186588717 0x8ec07e8b74889b 0x271211dcce10b72 0x4e609c8135035e)) (q (w 0x5ae498838b02d5 0x5ae0b5835910d5 0x6be19d82fd064d 0x255c69e86070b85) (w 0x221c11783ff13be 0x221a193c93102d6 0x10521c5c16b1a2a 0x2d9c565863713d6))) (q (q (w 0xc8c119866902fa 0xd541de85dd0642 0x1f7448182f306fa 0x24b4094884d11e2) (w 0x2284330800119d2 0x21aa000c3b50716 0x5ac44383531842 0x18043c040018002)) (q (w 0x24c41c5c6a50d46 0x31ac256831888b3 0x5ac443833f18da 0x1f7a242c0011172) (w 0x221c17f8301064e 0x286c491432782d6 0x260c5f488a1086a 0x24c419384851016)))))) (q (q (q (q (q (w 0x22e422c816b110e 0x1e0448643278002 0xc9e49883270d16 0xc4c22cc33f19a9) (w 0x195442683270d52 0x221c00088b90d4e 0x24c4303893102d6 0x1a3422c86a4892f)) (q (w 0x25cc1c987de88b3 0x34f422c84ad932e 0x445c884d16fe 0xc9c498816b110e) (w 0x2644434459892e 0x260c08e449782d6 0x24c40008933128e 0xdec580811d864e))) (q (q (w 0x2d0425a892315be 0x240c41680e91412 0x228422c851911aa 0x22e40b588870672) (w 0x202c19389190002 0x14b600f884d090a 0x356c32a8bc31965 0x151c64580791a7a)) (q (w 0x445c852d0ab6 0x1164498816b110e 0x269c3ef452d90d6 0x125c0b588870a5a) (w 0x5ac443895510d6 0x2f9c443449790d6 0x125c180831702d6 0xa1224bc16b110e)))) (q (q (q (w 0x934129805515d6 0x2c02296c6990cc2 0x252c2fb863908f6 0x270c25989330926) (w 0x8544ab860107da 0x168c34c8cd90a5a 0x22e43ee88d51206 0xc9c48c85190002)) (q (w 0x125c16584851016 0x151c69e85cd109a 0x11ee22c89310ab6 0x22e423d8be91141) (w 0x11ee0b588870002 0x1b841bd8b450239 0x1a6466c84b515be 0x28244918b410b46))) (q (q (w 0x20b45f480e91142 0x202c24b82cb08f6 0x240c22c8519090a 0x5ac44387dd11aa) (w 0x246400088b9109a 0x6497892d064e 0x47617f83010fbd 0x208ac115028d)) (q (w 0x30920b5c86b06c2 0x345a193c6690482 0xd5c0004459860a 0x142c54a85c288f7) (w 0x35b4001816d0062 0x1e4000884d0d26 0xf3462c448582d6 0x195408e8485070a))))) (q (q (q (q (w 0x9b45f384ad1462 0x20b40b5847b1172 0x1216000892f06c6 0x121419f8be70631) (w 0x5ac136847b1172 0x12161ae800088f7 0x28c223dc47b110e 0x290c2b1892319da)) (q (w 0x2284179839104ae 0x197427c888717d2 0x22e4000816b06ba 0x24b423d89330352) (w 0x125e49789190252 0xd74443833f0131 0x6a445c84971016 0x24640b5847b1266))) (q (q (w 0x2e3a04cc92d0002 0x146454b447b867e 0x125e1ff88cb0b86 0x26433e8317023a) (w 0x2f9c0008485110e 0x5ac1368485110e 0x27406081728003 0x16c20a409993a2)) (q (w 0x79c36883d6823b 0x1dd415d82d51162 0x2264464837b120e 0x15fc55b80f90232) (w 0x130a0b5c8ff0936 0x26c2a588ff1af6 0x26e232846309e2 0x13444128d6311fd)))) (q (q (q (w 0x16645fc864302ce 0x1dc404d8001176a 0x1194231846100c2 0x2c8428c89b282cf) (w 0x1464264417389da 0x123c23284610b32 0x118c0b988ff09a2 0x22c20b9c06108ca)) (q (w 0x243c07c83691326 0x13c40b5809b09ae 0x59c48981730002 0x1841f6846508c6) (w 0x59e1ae890e8137 0x3e408c88c91131 0x35141bd82b712be 0x244c4a3857f1376))) (q (q (w 0x1a0c5da416b8cde 0x59e030816702d6 0x12c456e824b0619 0x2ed42cc89070c8a) (w 0x59c000846508ce 0x13404d88fb0712 0x47440184150822 0x5ae030846108c6)) (q (w 0x18c42cc8b171345 0x11844a389071aa6 0x26ca0b9c46508ce 0x5ac0b9890f0a4e) (w 0x23ec1c481670002 0x1054208804d0136 0x1184030811d1006 0x204dc84508c6))))))) (q (q (q (q (q (q (w 0x78400041678da6 0x5ce368800082d7 0x20f0c6cd0001 0x13c4000424b8a96) (w 0xe262d28000856f 0x2232c5a10001 0x76c00044678aa6 0x12162a6800083b7)) (q (w 0x2256c54f0001 0x152400044c38aa2 0x13c62bf800089af 0x227cc57d0001) (w 0x13bc000452d8b02 0x14ee2d4800089df 0x2275c4eb0001 0x14f400041e783ce))) (q (q (w 0x15262d380008a7b 0x229fc53f0001 0x15ec00045418a82 0x7560ea80008a97) (w 0x20e9c1d30001 0x79400041e983d2 0x15362da800083cb 0x22a7c5ab0001)) (q (w 0x16c400045518b5e 0x62d680008aa7 0x162a2b9c58f0b11 0x163c246457b8b1e) (w 0x13de2c784f6891b 0x157a2aec58f0ab9 0x163c279455f8b1e 0x15f62c786d489e7)))) (q (q (q (w 0x95a2bfc24b18f9 0x199457d42578cca 0x60e33281828b03 0x14ca0c2c6650309) (w 0x199c4fe453382fe 0x162633287248b07 0x2112207c1b3081d 0x162e483877505aa)) (q (w 0x1a0c5da865d1215 0x17ac39c89068b1f 0x163c48986890d46 0x164c2c58b168b27) (w 0x12b4354458b8b1e 0x1544061854e8b1f 0x52e0f3814a8187 0x1b5a2c9c1e7028d))) (q (q (w 0x17ac4c845a18d56 0x1abc39c83ed10c6 0x243c23184610822 0x241c04d887f0b16) (w 0x216a04dc8e9108a 0x130a230c7f500be 0x1962231c55b027e 0x143a289c5130a2a)) (q (w 0xeac001450d8a1a 0x2a7443043ab8952 0x139a287c2390e02 0x34fa273c68d0d16) (w 0x108c26445158036 0x1a2c3468d310ca6 0x1a343038b1e8b17 0xd6c2c545a58d16))))) (q (q (q (q (w 0x6c00880148b17 0x181c2d3cb2b0032 0x16ae2aa84c88b53 0x1a3434586530022) (w 0x89c2c5887c8b5b 0x1a2c3468d310b86 0x16ac00c45a58b4a 0x194c2d685a50f22)) (q (w 0x1696345868d1a62 0x1a343458a8f13fd 0x8ac6358b0915f2 0x543eb858b165a) (w 0x195400c801b1692 0x16b410a85a5128e 0x16ac345868d1a62 0x1a2c3468d310ca6))) (q (q (w 0x170c34e84c88b17 0x1a2c3298d310b16 0x44014458b8d1a 0x1a3434580190036) (w 0xf340364029928e 0x170c22889868b4b 0x2f4a014c0290c0e 0xd4444145ab8352)) (q (w 0x251c2d5c5ab0b5b 0x2622d7c58b0052 0x27c152826b002e 0x1a2c4dc8291051e) (w 0x170c228835910b6 0x2cac43b86071402 0xa4346868b0b5e 0x27942e480448133)))) (q (q (q (w 0x172c3088580808b 0x27c43e945af8466 0x32642d8c17502ee 0x170c3048b088b6b) (w 0x6c00882cd06b2 0x1786346868b0032 0x228c31ac47d13d9 0x53c615864d112e)) (q (w 0x45c0a384db0342 0x32342e582ed0812 0x33d412a89f300da 0xb6c1e783cb078a) (w 0x1954148828f0576 0x11e20d0c6750c9a 0x326a23cc4570596 0x16c02c8701154a))) (q (q (w 0x105c04d87b5106e 0x11f45d78bab0822 0xd6c1ac886d10c2 0x114435481670342) (w 0x181c50085c307da 0x1a2434586930bc2 0xed42c589470cba 0x3a44f741a18132)) (q (w 0x136e07c81190fee 0x21e411e81670d51 0x1a2c59684510f72 0x8f604d887d0d1a) (w 0x195411e85b51031 0x1a2c59684510c9a 0x1c0211ec65d0d1a 0x11f4208841700b2)))))) (q (q (q (q (q (w 0x17865d58baf0b6b 0x139431ec4ef0fed 0x104420b840300b6 0x307234ec64d0ca6) (w 0x100c38084e9072a 0xcf4277814a8d3f 0x104c026805b0fee 0x136c34e84810d3e)) (q (w 0x17840b38c991032 0x1934329823d110a 0x1a343458b2d0cea 0x220c5d5883907da) (w 0x18f20a5c65d10fa 0x104c57e847d00b6 0x172c20184090822 0x33842c082330c22))) (q (q (w 0x222441c814b10ea 0x251c32e864d0ca6 0x21f41f68a010132 0x1a2c5968b730b86) (w 0x162c01481a10d1a 0x26608f88bc8053 0x1e520a5c029128e 0x170c22886a9079a)) (q (w 0xcfc585888110a2 0x1a3432a814b0622 0xa444580290b16 0x124403085e08297) (w 0x282c41841a1896e 0x68407780f3101e 0x2474354893502ce 0x21444a3811f117a)))) (q (q (q (w 0xfb4500814b0b16 0x2c2c2e188f508a2 0xa601488810d1a 0xa208fc0f31319) (w 0x2a3c48d414b8b7a 0x201c1158867042a 0x8bc11387c918da 0x23b4014858b1092)) (q (w 0x28d412941a18b16 0xe441918ce1046e 0x225c165869905e6 0x26c32e87cb10c2) (w 0x200432e8be9085a 0x8f6115821511e6 0x8bc11e8c6d0f21 0x210c0148947044e))) (q (q (w 0x2194129423d91ea 0x21bc636880f00b6 0x8ac10a894110a2 0x2a7226dc23d0052) (w 0x4140808aeb0e02 0x23646368323101a 0xbcc1c8824f1546 0x18f604d865d042a)) (q (w 0x228c34ec6551361 0xb2c01489470c7a 0x360a31ec2c9057a 0x33845f487f918da) (w 0x251c014805b0492 0x16bc12642498c7a 0x8bc10a83e91b06 0x62426c45af844e))))) (q (q (q (q (w 0x93435a832304a6 0x1fe43fe82f30722 0x18f604d865d151e 0x31b431e8b3b1019) (w 0x9245f485af018e 0xa410a86750c9a 0x68411e84db128e 0xb5c28789508493)) (q (w 0xe4420e8a4310da 0x93c34e885905e6 0x31b43fa805b1676 0x92442e8797018e) (w 0x8ac113822f042a 0x136c4a3865d0052 0x92604d81a1047a 0x326226dc1670b1d))) (q (q (w 0x20544b9855b0b4a 0x213c26d847d147a 0x2d2439e8c6d0fe6 0x1a4c0d0823d0492) (w 0xa42c5868d0d16 0x280c3f941a18296 0x7645078836847b 0x1a6c1ad881506b2)) (q (w 0x162c42482ed047a 0x205211ec029042a 0x20e411e8c9906b6 0x2d2211ec14b0342) (w 0x8c2124c68d0d16 0x92200bc00d002e 0x8dc570423d847a 0x92667085b901f6)))) (q (q (q (w 0x21643fc855b1425 0x2ebc1ac82491036 0x38c07980f500c2 0x10b44fc830d01de) (w 0x136c1768061042a 0x11740ee848c8a1f 0x1fc2ad85bf02ee 0xd641ad88671052)) (q (w 0x162c01489470a1e 0x11760a584db047a 0x222427486bf0bf5 0x3e444285630ace) (w 0x16e45d780fb04ae 0x21f432e83910bba 0x222c43c87b910ea 0x194c21b84db08ba))) (q (q (w 0x6840a589470c9a 0x184c22f445d847a 0x160412b82371722 0x2c544cf8ce10b72) (w 0x1974136839113fe 0x2dac3a483dd05da 0x444408b2d0a2a 0x117403580190036)) (q (w 0x251c346868b0cea 0x162c0d08029042a 0x764227445d847a 0xc3407787ff068e) (w 0x2cb428a82ed09ce 0x1ac00c801b0022 0x854346868b0caa 0x11742c581a10052)))))))) (q (q (q (q (q (q (w 0x326403f85b0889f 0xb8c4a9448d8ab6 0x1fc41a3809700ee 0x76403a44e7891a) (w 0x1fd42ad8075868e 0xc3407784e7102e 0x139e176835b06b2 0xd6c433848d1051)) (q (w 0x193432a84e706b2 0xa410a868d0d16 0x52c227845d0b16 0x28240228884891b) (w 0x11f444440458a52 0xd1c04a804502d2 0x195451687f7067a 0x220c344868d0ca6))) (q (q (w 0x340c3e940458b16 0x1fdc3ca805b0346 0x20642ad8c9900ea 0x136c246887d008a) (w 0x193432a845d089e 0x8f42c581a10296 0x1d6679891c808b 0x2d1a0d0c09b1389)) (q (w 0x26c580423d8136 0x117604d8b36889f 0x2892246c09b0dd9 0x26c57544db8136) (w 0x143e04d86f689cf 0x1be2048c09b0121 0x26c37e458f8136 0x16be04d86f08b4b)))) (q (q (q (w 0x1e222d8c09b0ecd 0x26c375463d8136 0x1a6e04d86de8ceb 0x23a210c09b0841) (w 0x26c29b408f8136 0x1a7604d897c8a6f 0x2b5234fc09b1689 0x26c13846bb8136)) (q (w 0x1afe04d8ba484e3 0x2f2a042c09b0109 0x26c07f46c98136 0x9be04d826e81ff) (w 0x2d7a366c09b12a1 0x26c62246d18136 0x1b5604d8aa48da7 0x2d3a36fc09b1a21))) (q (q (w 0x26c01146eb8136 0x1bb604d8b708047 0x252a26cc09b09b1 0x26c10e46f18136) (w 0x1bde04d89d4843b 0x2afa142c09b0509 0x26c5ad46f98136 0x1c4604d872a8dfb)) (q (w 0x24a207c09b081d 0x26c09c40938136 0x251c2c585aa8137 0x16ae0d486848273) (w 0x8ac2c58947164e 0x76a09cc1390052 0x1fc3548177173e 0x22f41ad881d08c6))))) (q (q (q (q (w 0x8c41768a030ff6 0x22ea231c21510ee 0x22bc0148215151e 0x16e45c884d88d0b) (w 0xbee08882fa8d53 0x94c11986a91122 0x1fec45d8c11049a 0x118c115885b0d0a)) (q (w 0xa410a86890c9a 0x22d432e88ab018e 0x22f40a4883d0b16 0x1a344a385a7115e) (w 0x4e4022814b0d16 0x52e1ac88768273 0x162e495846390b6 0x114014822d045e))) (q (q (w 0x89c112858a8b4f 0xa402285a70272 0x11605486be8053 0x2aea09cc357123d) (w 0x11f45a8458b8bea 0x18045cf86a28b4f 0x1a163448b4a8c9b 0x2122354c74f09b5)) (q (w 0x18e400c82cb13be 0x29845bf86070b82 0x28f451485190d4e 0x1c9623e80290366) (w 0x8543928a8f1029 0x93c16b86cc8e4b 0x16c59d85031646 0x205c42e88370366)))) (q (q (q (w 0x1c9610a80c70e4a 0x1cae42c8a8f1075 0x1cd642d8a8f1079 0x2dfc4b888fd0031) (w 0x214a392c0290e4a 0x1464392873986c2 0xe4425185888e8b 0x270c42a856b1096)) (q (w 0x151c00c8ba70c02 0xa439289710ab2 0x6cc40a836110a6 0x1e743a28a290b32) (w 0x11f4094822f044e 0xc3c51883390e56 0x1c9610a8a8f042a 0x1b3408280270269))) (q (q (w 0x93c20b82d705ea 0x16c59d88c51646 0x1e5c42e8837018e 0x85419c872b0e4a) (w 0x8bc113830f1462 0x57c42942f588fa 0x146424f836d0992 0x1245148849106e)) (q (w 0x1cd402f89f5037e 0xc3c518821505ea 0x620afc22f044e 0xbd60148b7f12e2) (w 0xc3e05c88d302e9 0x2b62392c7570efd 0x15fc352472b85fa 0x1cd62fb863c8aff)))))) (q (q (q (q (w 0x157217dc67105f5 0x354518474588a2 0x5d40bb81cb02c2 0x26223abc42700fe) (w 0x7a404e4767928e 0x1c0454d41d583aa 0x76414183da83d3 0x2482141c33f055a)) (q (w 0xa2436282551856 0x11b403c814f0a22 0x269c32886550f92 0xc1e483c11462) (w 0xa0c18c827b0a32 0xd8c45a88290d2e 0x19f4179884906ae 0x182c301806b0456))) (q (q (w 0x26f40aa4283923a 0xa0e1158283113a 0xa0e1418609123d 0xa0c1e0c0290d45) (w 0x11b41b1891e88db 0xe1400188488ee3 0x1d5c11589f705c2 0x22d433e86970a32)) (q (w 0x247c3b8882906ae 0x282a3abc28308da 0xe1400182ad0502 0xcfc001428185c2) (w 0x9ec3e4477187b6 0x1e4115828b04c2 0x57403547739052 0x88c13187c902ea)))) (q (w 0x1dcc148828d0452 0xa043b88829070a 0x1a5c28c82830eae 0x247c33e83631052) (w 0x247c0aa884908da 0xbac91d08da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8191345279406278180960),(1,8117522243524337016873),(2,61026049794084),(3,8707732492637753811089),(4,14942159955973048942596),(5,58337681383407717612462121),(8,128657491853445),(9,68725584338964),(10,9334782164709875376193),(11,98967590576275),(12,128657491853459),(13,128657491853475),(14,89070240825456),(17,210465826642909663278395498505),(20,2072827),(21,3136275280045185146885),(23,810742502000967817),(27,108312969625746),(29,609131789255712101706524459154),(30,5369307143),(33,698236569130823448278209880082),(34,237703832053155936910962663430),(35,4686022498754461663263),(36,729663412841750553),(37,212945636025510547506212257796),(46,10323059685930748125403900486127811574508193628164),(47,5704785945),(48,974901),(49,860288694971785369),(50,10201727113),(51,1126035161471164563),(53,1053962173800874068),(54,990908476992716924),(58,954846691939754005),(61,4685981954812607651913),(64,108312365498509),(66,1783460090746109958),(69,8117522243524337041449),(70,549504032302604307),(71,2150158272886626212480041504374800),(72,1823983139865886726),(73,1480779325776148022475750358810628),(76,12885942392),(77,1338775221149233074594139678507012),(78,11678236816),(79,12886352031),(80,7933059319582954913945),(81,508960090381066257),(82,140200686117008),(85,22542538801169),(86,106115691372688),(89,3579082704007775592465),(92,8117486221324723634308),(97,9445732885817342435424),(102,105563317837848),(103,117658147291287),(108,572019280787808280),(120,743134073912107033),(125,69825498636343),(127,215421515808933400127878594564),(129,108314177724548),(133,1148555359906676926),(134,10256777031044749778962),(135,10256777044239291965458),(138,7969822202790015131801),(141,74356059178275094559613072),(142,360328107062009881),(143,436895897662955549),(144,819742003801809042),(145,12081004669),(146,963870386419859607),(147,963870386419851410),(150,1512804170622910521365),(151,140204578537584),(156,138552692867137),(157,101167352012950),(158,1135037413930541228),(159,9298023790597852897344),(160,140754468946085),(164,112710814679172),(165,105565196386349),(168,382836206842617875),(169,67103352950441142543147160),(170,116561118470228),(175,55919497621687349621104665),(179,141304224292960),(180,53331682893845),(181,106113677893728),(185,141304358510688),(186,9445687828377706004564),(189,4686035998007800537113),(193,571991241227755547),(194,572019278774394921),(195,688330328327437770552456183826),(197,19607877717934596599143690807701348358),(200,4990005140191114753832524116992032),(203,860275500295274636),(204,562997787881611289),(205,77378373718300618474578066),(207,14026932365),(208,163424709612943488351884935172),(212,69826572361793),(215,100617461899397),(216,6678464528894581932076),(218,138546988621889),(221,973056536625236998775969464324),(226,18777536178398127435049539423862718470),(228,864780198695960701),(231,9076766462650938220691),(232,16913006637),(233,88521357598816),(234,106114550341728),(237,88521223381088),(239,99516808699929),(240,141304359002208),(242,88520954880096),(243,106113677860960),(244,39216526152561320294778822297777283088),(245,436900842579345425),(246,139650057355329),(247,29319882611912367979831316),(248,116009349562500),(249,1135035763589218428),(251,26391030816776),(252,1468220762892083268),(257,53332488216599),(258,4501537039771236974642),(260,9335106465120168116248),(262,12215214247),(270,2150158270166174178968100162125830),(272,4612194978517299175441),(282,99517815881848),(285,2576029444373375114356198498942980),(286,11145132046655611497069162152996277232159678398470),(290,100067236438178),(292,21103461990241803122837092631513710596),(293,139103053717600),(299,8523595831),(300,572024226576678938),(301,6174711875),(302,6678496064539347533868),(303,12349513772),(307,1148557006153900185),(308,1148535015250239645),(311,17614238565688349123615164721960976390),(312,2393487760056462351299445629517828),(314,738659065681059860),(317,12148048019),(318,572024230268117079),(322,2393487757940325545539344191848452),(334,129203489095812),(337,391847256132993049),(342,106115020128409),(345,74356907728502485467472022),(346,14499438109751106387972),(347,119311307055200),(348,828761847036739624),(352,855784546461073558),(354,120407396073604),(358,108312768168068),(359,508966136890007597),(361,77078245363381793302241437),(364,563009333559468083),(365,106114751766686),(366,10404346509172259651611),(367,436896998315434013),(378,1139531666634809491),(379,531454995149824019),(380,12282405037),(381,824258248752439443),(387,75566940577960761782354100),(391,66498779337630495162974340),(399,9445602261634725028000),(403,1148524020133961891),(406,855785096552431766),(410,1053962173263609884),(411,972894629849899172),(419,869295345343078544),(420,9335178530952086986772),(421,129204227448978),(422,436896998315237401),(449,7969880750134926712965),(450,106114550341789),(452,141302077005920),(453,1153060609606721632),(457,12349513861),(459,508931499656159237),(461,328785314866995220),(467,5172633493307874108342654270357656),(469,396186756364698057237990809620),(470,9224480051020600803506),(471,1825580282690812405835944039596036),(472,9445881515048862941367),(475,47833118335001),(476,869295344202227862),(477,531472589282271257),(480,17181941996),(483,129756667682949),(494,89070240825411),(498,222108463161378),(499,106114550341785),(500,109412279795844),(501,1148557006153908407),(505,76473782453573926408921132),(506,1459208065542299652),(507,1459212463857246212),(508,990909026882699396),(512,116561924366468),(514,21878079559),(515,21878194247),(516,1753287),(517,292183169190877664491053064261),(519,2454411748404514850545819638243334),(525,6678527593585029709868),(526,64874877280281),(528,1824016129241743426),(529,1139539363417989148),(530,95668317429913),(533,9298212976966775767068),(534,100064081920067),(535,116010624786578),(536,1139539363417989232),(538,137453383622834),(540,77378373754333815217905815),(545,105565264314520),(546,2251609938613435822092305500979206),(547,436862909092601864),(548,14027366544),(549,810710061843882036),(550,137453047832739),(551,38385829990702727129333764),(554,7010591510957521100953),(555,508935897971236902),(556,9076626847212990832787),(558,1338775221149491351533018375421956),(559,11145132053465080690533983515608105822424936914950),(560,864785696656367660),(561,105565197271104),(562,122610379333728),(563,139103053258848),(564,6789122479188201308292),(565,68725584339012),(567,1157531219254452268),(569,436899745752399889),(572,609100654434619060477833355305),(573,869294245495906437),(575,9297974255402750197884),(577,508966138030661649),(578,121510330343520),(579,172883050800909705851671127187664360685574),(580,9335106465120168443968),(581,14027423888),(582,1783450743219552262),(587,7859119209902448287866),(594,50583239565331),(595,34636696854536),(598,139103053652064),(604,172882219932000291958871435740503964106758),(609,121509793472608),(619,121510330736736),(620,180759195041015678651917811721),(621,1783483732595408962),(624,999917878962077846),(627,163424709428498565612926271492),(629,119311441764448),(631,119311441272928),(632,140202699579488),(633,119311374647393),(635,119311374155873),(636,140202699612256),(638,4686022498754193219646),(639,6789217068524404834328),(641,184665178854596613),(644,508960090381090833),(646,135254897287346),(647,1751925545827958790),(649,135254628515995),(650,8634058123377103962277),(662,140202699120736),(665,572022027553349663),(667,262472305979671137239836409884),(668,9335119983066211352600),(669,141301808111712),(670,121510733455456),(671,139103053766752),(672,121510732996704),(676,141302076547168),(677,122610245099616),(678,9445723876418527690848),(679,9445732885817342951520),(680,9445732885817342558304),(681,9445732885816805687392),(686,9298154428528259072097),(687,8154442781860312612961),(688,9076667383459068944550),(692,572025879401341013),(697,1004422578033639521),(698,2576128491667288936085706539925510),(699,12913153249393756520478),(700,12913288357382577635358),(701,1144036915529629793),(702,141304291885153),(703,9445872513890411773980),(704,8523726903),(705,28412966863747366621921296),(706,52230493741087),(708,7969961829219655204919),(709,572025879736844333),(710,1144036915530088606),(711,1765436344710070278),(712,10256772556582583205911),(713,7969862735735947444320),(720,141304157175935),(721,247724370804678691),(722,1805968741356404742),(723,896278454763855940),(724,9335119983066211680383),(725,94566523510849),(726,116560312827969),(727,1841997538375368710),(728,1837526928123854914),(729,995415928467324956),(730,279803768502790377722012311582),(731,981892482517467299),(732,8523276310),(746,105565264216189),(750,64874877411369),(751,74356833860430607252635710),(752,314472437459566278491144486953),(765,172883050800909704340255580229150282219526),(767,130300450308140),(770,2292152471574858675216783537020944),(774,328789163828871185),(780,247715023881969684),(781,118761551708325),(782,1648386740300103726),(784,172883715414947215111058485853499808677894),(785,19042611016973841802141704),(787,139654017663150),(788,9076653869361651818659),(794,74355062734292254921883696),(797,1053962173263577112),(798,1769972933713297474),(799,138550679355445),(800,9445872513896182890549),(803,16845807780),(806,9372085537604902584417),(817,572010484829167686),(826,1806001730732261442),(829,68726725288027),(834,140204712886465),(835,540485287773020192),(844,216197523877076997),(845,1751958535203815490),(846,262470491963644309505084358662),(847,14462819345579271913478),(852,1463728159052103746),(855,563012081197359145),(859,69826371108926),(860,46733808001044),(861,1724183093579950520079334603014148),(862,138548666081304),(863,237703832053155936910962720774),(867,1153061708313116862),(868,21103786612795120378584834491535310854),(870,163424709428498568361369796612),(872,15053020599040051159106),(873,163424709797464981081071755273),(874,158470228893074475671022075910),(876,117112149622939),(877,490932494578032665),(878,12148048035),(879,15089873537195483340806),(880,14499438098204019703812),(881,4990007617582793082266799927664660),(882,8670771450496058425507),(883,14647012050793696116740),(884,1338767789881998520019520950681604),(885,1764733062343260568157081175195652),(886,144295842330118956928087767470562292736006),(887,15089733908562725355524),(888,262470491963644302907209203716),(889,140203504746662),(891,21103888029793991583204930840321720326),(892,2292174755704602402217194485432326),(893,386269332112014665571836854288),(894,14794797680813739851782),(895,8052280037359399938320097612021766),(896,387348603703902224),(897,3252501),(898,139102919524565),(899,16912842805),(901,3252503),(903,3350807),(904,1992455546986249306128),(905,3219739),(906,1153027620230922289),(908,163423802844805316831514509316),(909,9408708773487305965718),(913,3350817),(914,2875719),(915,3252517),(916,138548934615068),(917,137453047832757),(919,140754603040958),(921,3219755),(922,118781131232248614313541677),(924,16911802408),(925,120960776315013),(926,99516876472360),(927,954846692409614360),(929,1459208065542299669),(930,9298154428528259014753),(931,10967185769380489306516867143272808452),(932,89070240825351),(934,3219781),(935,3252549),(936,1126035161202704531),(938,3252551),(940,982950083301467676342885695494),(942,12885926000),(943,68726725288021),(944,1139531666299650181),(945,4686022498755535527998),(946,218260172464162),(947,140754468315262),(949,6641336832673469333552),(950,563017031214661709),(951,1416249784221313715604778705854924835998793734),(955,4686017983609291055126),(956,184663529318694929),(962,3187055),(963,14228693133),(965,3285357),(967,238718271061565460),(968,89070240825416),(971,774708206148550700),(974,89070240825384),(975,13540207406371123019780),(977,1144003375592931454),(978,729668911339962396),(979,963859390498111574),(983,9335178522164450705573),(984,16912908353),(994,810737003167514676),(996,954852191243370580),(999,1053963823134769180),(1001,77682560577619534917410966),(1003,864780198695960640),(1004,117655663714311),(1010,1153060607593128056),(1023,729666712316706840),(1040,819744202422255670),(1043,34088551882790),(1056,89070240825464),(1071,1134996176338190460),(1085,423386199433338905),(1098,98966247579672),(1101,116561454334093),(1113,1062966072104558756),(1122,4169401049959085973529),(1123,108307264643080),(1124,34088551882774),(1125,120960574849203),(1127,527418074038609775691406917768),(1131,140203572158634),(1135,9371774751292563538046),(1137,1144015472569761918),(1139,11544002625),(1152,1139539363417989240),(1154,72241139578356694281363497),(1156,138551351410741),(1160,720662812335161484),(1162,139654889193537),(1173,12081004609),(1184,99516876472440),(1185,508960089374457885),(1186,423386197889835030),(1187,16980598910),(1188,120960776315059),(1190,105565935550609),(1193,8707917141872414662796),(1195,139103993102500),(1196,116558433640501),(1197,572022030372397118),(1198,121504424476780),(1200,120960776315027),(1201,9076798002144061595846),(1202,1139548160517644445),(1203,572010485164728352),(1204,9408947484060779430066),(1206,129756667609221),(1208,139104999809181),(1209,12349513875),(1211,140754603188460),(1212,1153060609606721693),(1213,118761551708229),(1215,139103992840261),(1217,1157564200911634496),(1220,140754468946093),(1221,27204003916433218269806615),(1222,436895897662758932),(1223,64987621946024666032447634),(1226,120960977666261),(1227,12349513891),(1229,436889300727308305),(1231,30240126828564),(1232,1139539363417227292),(1234,101167217877155),(1235,12148121763),(1237,1135012669414613016),(1238,563003285440167968),(1240,106115154485426),(1242,572024229395619902),(1243,138548666179608),(1246,106115154485412),(1247,508936997617082376),(1248,247722721268752392),(1249,140204713017537),(1252,619037123143232545580291129495),(1253,40136872591377),(1254,531476438915391510),(1257,508966138030718993),(1261,990912329042010308),(1263,139102919499972),(1264,10773146265066383122436),(1265,64874877435911),(1266,7932928714643804045465),(1267,508960089106333704),(1268,135255903486023),(1270,74355062734282909073047600),(1271,328785314464317460),(1274,4169292959168036372505),(1277,117111747092643),(1279,128657491853424),(1280,13758660749),(1281,382835108740366361),(1282,15839035461),(1283,15838257189),(1284,50583374045204),(1286,1139548159443837101),(1290,328785314934104084),(1291,108308070047764),(1292,3578997142212260896793),(1293,69824827285529),(1294,9408965512751395758175),(1295,75319768064036),(1299,139650191532151),(1300,508960090381426720),(1301,328801260268757017),(1302,3579051196402905620505),(1303,12148162597),(1304,12148162733),(1307,237708971094752496350132379657),(1309,14966546578),(1311,120960709206169),(1313,391847256133091353),(1315,3579060210200169652249),(1316,414377898519330836),(1317,7231862335960697806933),(1318,508960089106317320),(1319,4169401049958951755801),(1320,4169459609948582699049),(1321,2393604136999399900396350502805524),(1323,382835107532316680),(1324,118761551593651),(1325,7969952814327645249700),(1327,531454996156563478),(1328,139104999932013),(1329,475420963065122413234861973529),(1330,9298154421375527026716),(1333,324298208920715280),(1334,995381289220677764),(1336,247711724743057416),(1337,391843405828882440),(1338,713079154663467799570886598672),(1340,572025880072405054),(1341,3579060193705750372372),(1342,9335106465116410019864),(1343,508966138030923824),(1345,12148162693),(1346,4169401060404647960605),(1348,9076793500193768792262),(1349,508960089911697440),(1350,50583374045252),(1351,4169292948172920094745),(1352,140754468692181),(1355,130300517498972),(1356,508967237542289425),(1359,100617461899411),(1360,139650796011665),(1361,99516876472432),(1364,74356243564620248546983998),(1366,130856313733286),(1368,25994856929566480065085456),(1370,105563317248024),(1371,999917878962176150),(1372,414377898519330841),(1373,69827377856604),(1374,9408965512754416566462),(1376,62129654865929),(1377,981879837932413068),(1378,774687862700204076),(1379,360328107061944337),(1380,4612122914324044087316),(1382,563017030879158357),(1383,414377899861417989),(1384,116561118134325),(1385,129204428841123),(1387,9335119974268372779052),(1389,738659064875753492),(1390,508967237542551600),(1393,10846928736112460767240),(1394,1148557008100139191),(1395,2292174757820739162940200003551238),(1396,436889297707253777),(1398,128657491853432),(1400,5192928283521803088329183917916185),(1401,14757827656764711682078),(1406,7969961829219655663671),(1407,508929300431511560),(1410,130299711848496),(1411,572022031244836955),(1412,1053962173263740972),(1413,139104127500408),(1414,2150098839976533167854894152990724),(1415,2251510887994791519974630409420804),(1416,9224425999028509573298),(1417,8634067138275356352716),(1418,571987392601645097),(1420,9297974263098257735804),(1421,117659824758903),(1423,128657491853384),(1424,990910679707459780),(1425,436879402505281544),(1426,129756667748485),(1428,9335119983066211516460),(1429,1053962173263904832),(1430,1053962173263806516),(1431,46732801245209),(1432,508929300297293832),(1433,4501505487631985008666),(1436,27223612566436468823339090857851767654379073798162),(1437,328789163828871193),(1438,4427655473586143207449),(1439,436871705521192977),(1440,184663529318678545),(1441,2576128492272046993798200480104454),(1444,128657491853352),(1449,109414628065353),(1450,202684525636100104),(1451,1067472970535247924),(1452,77078097667812220329992339),(1454,328785315336847385),(1456,138550545711149),(1457,12885884981),(1458,436895898602283033),(1461,1053962173263822902),(1463,101167217917989),(1465,1139541012483833908),(1468,1677885447),(1470,866596112242180292797012377630),(1471,16980467932),(1473,572024230804963393),(1474,139105067040981),(1476,869295345544609965),(1477,106115154485421),(1479,101167217877125),(1480,69826907463703),(1481,7822140146764233809961),(1482,77682560577619534917451926),(1483,53332421550100),(1484,119989282180496616283414534),(1485,135253218680871),(1486,563017031214604365),(1487,141304291393633),(1488,1139548708125802560),(1489,5704802324),(1491,119311239938145),(1492,238717171549937672),(1493,69826908135471),(1494,47832917008409),(1495,69826908004383),(1496,307041169819196846699693965332),(1497,1926992330709070757955680631570436),(1499,1148557007496159389),(1501,188188649182078803550041849860),(1502,25692736069540179337207812),(1503,436889300727177233),(1504,141300130111585),(1506,34155733401252738070028296),(1507,508966134742261777),(1508,4169401032363879833612),(1510,139104999932077),(1511,1062971022390223012),(1513,12080513089),(1514,139101375668387),(1515,508966134272499729),(1516,508960090515742797),(1517,1157564205408174192),(1518,1157564200911765568),(1519,831924723608161131886698168329),(1521,105784551419031454325391380),(1522,46734747738132),(1524,12953510069),(1526,995342252396421145),(1527,139104127500400),(1528,310774765319299077),(1529,684609270129762328),(1531,99516809248880),(1535,508942496181854240),(1536,1787970838340345860),(1537,105565197139996),(1539,9371513505126418186272),(1540,572010485097603104),(1541,864791196161425560),(1542,100063746375747),(1543,508960090515644448),(1544,864785694038827049),(1545,819754096349077556),(1546,104465886896278),(1548,9445872497404179644460),(1549,9445881500200824635436),(1551,16911966248),(1553,122105640140007374858846224),(1555,1148524020133961894),(1557,4686022464116690862106),(1559,531454995955179542),(1561,12886376573),(1562,2576145827663652890332513010057222),(1563,6044460151296605260381442472689690),(1564,2150175607069896720337866078683142),(1565,90712930852872),(1567,118780098020886115820675078),(1568,130306758606892),(1573,292170473846228521325665894420),(1574,3209981194294838632456),(1578,1459212463857246217),(1579,76473192162263870943240276),(1580,1153061709118185647),(1581,35666890761363059643064389),(1582,572010485097562141),(1584,508960090515800137),(1585,572010485097168925),(1586,563009333223923732),(1587,138551350525981),(1588,819684822552518693),(1589,106115020243097),(1590,106115020038291),(1591,140204712665261),(1592,9372085521654668328988),(1593,139648446742653),(1594,1135007169977524287),(1595,139104999932101),(1597,15839297573),(1599,9371761239394169684094),(1601,16912908460),(1602,105563586273344),(1604,75566940505900969258008739),(1605,99517749108869),(1607,7822140146764435136553),(1608,436889300592893960),(1610,16912416833),(1611,999917328065290387),(1614,140754468946155),(1615,76473192162267170082291764),(1616,97314363244624),(1617,1139507474359156876),(1619,100617327509624),(1621,1053962173935091798),(1622,1144042962843959422),(1623,972878684850667652),(1624,508960089106333764),(1626,382836208453320729),(1627,9445872506202085826686),(1628,1468212514876760087),(1630,119988322805682997972582406),(1631,1153060609606762608),(1633,990898031430869125),(1634,819684821747048457),(1636,436871705521209361),(1637,572024230804963375),(1638,12148162723),(1639,120960574709893),(1640,101167285051446),(1641,163424407381511107640194809860),(1642,636367678935053049598718189609),(1643,38387748713332559537995867),(1644,50583239335955),(1645,414377900465627161),(1648,8523276326),(1649,140754468946125),(1653,98960409002033),(1656,12027714032506381869073),(1660,508967238280945737),(1662,138551351476288),(1664,16913006645),(1666,436900847075696665),(1669,98966516015132),(1671,9445872513899673854072),(1673,100617462104217),(1674,12282405017),(1676,100617461989529),(1677,436878302859436040),(1679,990908476455616545),(1680,7121298996998213705881),(1682,16912416821),(1686,4169292952571235082265),(1688,128657491927237),(1696,138552692867125),(1699,77380661420849020523962558),(1700,105785658223675876898922526),(1701,76776124651994073097543806),(1702,1144014371111755800),(1705,4169459609948582846505),(1706,7969822190145161535621),(1707,141304157175905),(1710,2555858464787801225028059822866436),(1712,529890325310404170320494034966),(1715,1648386740300128302),(1719,963840147165290563),(1722,118761551708293),(1729,819754649057902646),(1738,12349513848),(1749,4161200135),(1751,6789217065775223832688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373421 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c20b848103d1 0x17741f68a43083a 0x21242e188ed100e 0x17ac48d822b055a) (w 0xd5c45a866105e6 0x170a0f4c175123a 0x17ac45942239136 0x269c135428182ea)) (q (w 0xa041708223051e 0x8ac39781750bd6 0x7a41bd83911242 0x7a644e8357116a) (w 0x7a417e8b8902a9 0x5541e0891e82ab 0x27a20aac1750bd6 0x12b435041758466))) (q (q (w 0xa0611989e483d3 0x265c4b983930f91 0x17ac53f88ec8507 0x219c16580290d46) (w 0xa3648d884902aa 0x17d4236c2cb14fd 0xa3448f88ed0e5f 0x246c0aa88671092)) (q (w 0x1ac29f86a4851b 0x1d5e01483c10c02 0x1d5a3b8c0290d49 0x1d5e1468771095a) (w 0x219c3ab8377123d 0x7a23abc82902aa 0xa42bf41e98c0e 0xd84433457f82c6)))) (q (q (q (w 0x1d5c2bf891f02aa 0xcfc1414155851a 0x15fe2fa8632851b 0x30da2d6c1550b59) (w 0x163c11e87330a02 0xc0c18287a2847b 0x1d5e12586a08e67 0x1dce31b82770c61)) (q (w 0xea3bac5471a95 0x2bfa3c0c6570602 0x18452f478980aa 0x28c44d38c7e8f2b) (w 0x1eae115860912da 0x25cc5c789a50f45 0x4dc0d286cc8f67 0x8dc04d84e701b6))) (q (q (w 0x265c4b988de81b7 0x87c075899e834b 0x139e180875081d7 0x1e923a8ccd110e9) (w 0x1dfa3dbc973171e 0x19d457947bb8cea 0x1acc19186130312 0x4d20c4c67714f2)) (q (w 0x20ba022c133008a 0x26943db47bf8352 0x166c05885988f6f 0x12cc20585828f87) (w 0x29aa205c7c30922 0x15ac26887c318c2 0x1f1e3aa84da8b07 0x175e32585d7080a))))) (q (q (q (q (w 0x175a09fc13f1039 0x19fc31e45d78d5a 0x175c202827d0ea6 0x1f0c36a859a8baf) (w 0x126408384d28d5b 0x1f361ae883289a7 0x180430387050669 0x1f34014824b0d4e)) (q (w 0x205a3e8c0fb056e 0x1f6e0148bcd06b2 0x12b429f8c9d0669 0x36440e81670fb6) (w 0x1f3441780291052 0x1f463e880fb0252 0x80411e80a708d1 0x205c309864b171e))) (q (q (w 0x3e40848107099e 0xd8412b85811756 0xe4417985b919c2 0x198419f81e7105e) (w 0x1f4440c87ad01f6 0xd5c40e42018cee 0xeca100c8330402 0xf6c154831900c6)) (q (w 0xcfc0f3816707aa 0x80407d86ab0636 0x20ba031c7d11032 0x30aa06cc82901b2) (w 0x7c2b883af161e 0x1a0c1a982570b02 0x4240838239046e 0xc041918321002a)))) (q (q (q (w 0x207c36e831705d2 0x258211ec3870f5a 0x5406c82b70496 0x8f411782270252) (w 0x206410080fb0cc2 0x2054031881d0fa2 0x14fc3008334802b 0x18e67186a30d4a)) (q (w 0x5600a8a1b0fe1 0xcc01a88cb062d 0x12b429f89fe81b3 0x8f624f81f08403) (w 0x74e0f281d30139 0x258451f833d024d 0x25405f814d028a 0x53205fc4cb0892))) (q (q (w 0x1152093c1e7056e 0xbf415941e5873e 0x8cc17d42b38676 0x89c3cb42fb849a) (w 0x1a921cfc1af0456 0x144c28b43b383c2 0x133e15b859288ab 0x276a2b8c5ab10cd)) (q (w 0x28742cc45938a86 0x2ca236ec47d15ba 0x1a942a387d18c02 0x1b323edc0290d46) (w 0x6f40d047dd81ba 0x12ec10a897e8fbf 0x2ae23f3ca490fc7 0x12e23f5c0ef0fc6)))))) (q (q (q (q (q (w 0x17f423e8bab175e 0x10843a7879307ea 0x18442e87b509b6 0x1f0c02386d487eb) (w 0x159c3408c091996 0xfd41f788608973 0x50c181802e87eb 0x123c33981190cb2)) (q (w 0xfd454684b310d2 0xcf40ec85cd12ae 0x12e43f380f5106e 0x1fac3fa826710e6) (w 0x1ed4030851908ce 0x156c584868b10da 0xd7443888170a8e 0x40a017c857076a))) (q (q (w 0x46432c81430062 0x12cc434848f0ce6 0x1a2c01783ed151a 0x1fac3fa833d03b2) (w 0x205c2a3855b1612 0x215c28c835d10e2 0xbe42b886706b6 0xbf41888973073d)) (q (w 0x215c23082678676 0xfd61ab885a873f 0x89c12e467390e2 0x215c17e865884bb) (w 0x2f3c35347938ce2 0x127424f842f0fa2 0x215c1cf88670f26 0x2c821cfc6730052)))) (q (q (q (w 0xc24495467389d6 0xe7e42d839f0f27 0x2e23f7c0290e0d 0x13243b081030a26) (w 0x15644b883f3093a 0x200e1ad88168a27 0xe2a289c7ef0a26 0x19c428947ef82ce)) (q (w 0x201618286588a27 0x219a405c9df0fa1 0xd7443845138a26 0x105a289c513104b) (w 0x97221ec441087a 0x20b619c89bd12e6 0x144e2898857073e 0x3582422c9bd073d))) (q (q (w 0x144c43780f90232 0x1a9c2f586c8908f 0x2ebc5d583f309f6 0xaec1ea816710da) (w 0x21743da8d2103b2 0xe7c1f5887300c2 0x8c0d18a56909b 0x2eac41b84a90006)) (q (w 0x21cc0b3886d175e 0x1fd4077830d07d6 0x144c176839f00c2 0xa9c1c2486390de) (w 0xe7c43183d307aa 0x3e468f8132854f 0x1fd407782a7065a 0x144c254802f109a))))) (q (q (q (q (w 0xe7c091887110ae 0xf4a091c8571006 0xa441242a78872 0x2114196c12310ae) (w 0x1c1c4de88568873 0x154c4de802e908b 0xf6c06286b50ac6 0x2b41bd85130952)) (q (w 0x21cc341886f0cba 0x3161cf84390742 0xe7c06281671089 0xc3465e8836818b) (w 0x2a2c39084a514ea 0x30d424685a50a4a 0x1acc5d58baf0ace 0x26f442b82ed0d6a))) (q (q (w 0xed442e87b510da 0x21bc32e8513073e 0x29c1bd88730d06 0xe7c21c83a1015a) (w 0xd6c42b40c5818a 0x77440b839f137a 0x10e4062839f015a 0x10e60148658818b)) (q (w 0x8c41ad8cc3102d 0x12a41cf8857005e 0x2b4062882d0a26 0xccc103882d873e) (w 0x81e33880c50662 0xbf4181882d0245 0x144a091c2070caa 0x142c74207965e)))) (q (q (q (w 0x2ebc3fa89ef187e 0x20b40fa88470d66 0x2b40538683106e 0xe7c42e87b506f6) (w 0x218406282150a26 0x48c07c886f0cba 0x1e5c117885683eb 0x21a43fa81cf040e)) (q (w 0x8542898777108e 0x18a409180f910de 0x48e33880c503ea 0xe7c17e8b5904b9) (w 0x5dc40b41f58cda 0xbc11883750066 0x26b40d181f510ae 0xe8431485130952))) (q (q (w 0x21cc33680c5073e 0x2184436847d0246 0x7d61f588708067 0x48c439839f0066) (w 0x3bc56481f48067 0x21cc06282150a26 0xcc3fa839f0246 0xcc12f88568067)) (q (w 0x19b415385608067 0xbf438d803302e6 0x205a091c39f0742 0xf54438816b06ea) (w 0x5cc091885707d6 0x48e019839f0742 0x7d615d8b3b106d 0x205c0748a15106d))))))) (q (q (q (q (q (q (w 0xcc1cf81a302d6 0xf42103c51310c2 0x8541cf820703ea 0x9720fac861018a) (w 0xcb4103c0c5153e 0x2aea0fac1f50fea 0x59c438886d0c56 0x2cec28c82bb07b6)) (q (w 0x31410a84a90006 0x1fd4019839d03aa 0x1a0c28988610d66 0x19740fa837b073e) (w 0x20dc437812310e6 0x59c3b840c5840e 0x215c01787070247 0xcc28984a9018a))) (q (q (w 0x1dc44124033873e 0xce442b84a9005e 0x33542898033073e 0xbc41b886f067a) (w 0xcc19c85130952 0x17cc436402f873e 0x3f418e8b388067 0x1543c4804503ee)) (q (w 0x177437c869d0442 0xbcc33e841d06c6 0x108439b805f0f6a 0x198442e86750e2e) (w 0xcc437802f10b2 0x9c2019c86d106e 0x4c01940458d3e 0x129465e4033958a)))) (q (q (q (w 0x216a062c99f0d2a 0xfd20fac35718da 0x7d60fa825d055a 0x4c26d80c510ae) (w 0x21b42f685f3106e 0x21743da80330fea 0x215a019c02f10b2 0x7d60fa80c586ba)) (q (w 0x11740d080af178d 0x3ac50182191896 0xeaa103c66105d6 0x205c0fa846102d6) (w 0xcc63285270a6a 0x942019c86f106e 0xbcc42c41f58576 0x2a5c2e14221805e))) (q (q (w 0xf94110864a8463 0x2434b886d0bda 0x2164330885d0f6a 0x9c258886f005e) (w 0x1fd2004c033095e 0x8544308b5d18da 0x20dc11b83f504ba 0x8c4004802f10b2)) (q (w 0x31c1f680330962 0x12c41f6823104ba 0x5ac00140098066 0x12a443785190a4e) (w 0x12044364231902e 0x104c20b84910e02 0x16c2ee841d0966 0x216441b866110c2))))) (q (q (q (q (w 0x19f4004886f005e 0xfd412f833f0fea 0xcfc3fa80e90462 0xfd441b803304be) (w 0xa463b4009818a 0xa440586a68067 0x10bc18b40338066 0x1314118cc83018b)) (q (w 0xa9e019894912c2 0x1bcc2dd820d11ad 0x132424f8230863b 0x102418e82319196) (w 0xadc07d88730066 0x21a40178859054e 0xcc118431d947e 0x233c19f8c828463))) (q (q (w 0xc3c0ec82d301aa 0xd5c1b1885b102e 0x1a44026866912d2 0xffc25e8d31082e) (w 0x21cc18e823107da 0xa9c15b80fb08fa 0x21a4436803310e2 0x8c60178859147e)) (q (w 0xe9c2018cb110d9 0xbc11884f70cd6 0x1b12153c69107da 0xedc1bd885b02e6) (w 0xba401788591486 0x13e411887f512d2 0x13ac4348691093a 0x26541538669132a)))) (q (q (q (w 0xbc5218858854f 0xc3e17f841a85a7 0x104402d847d109d 0x13a427584030826) (w 0x3e42b1886909c6 0xe442dc825705a6 0x216411887f505e6 0x12741538873005e)) (q (w 0x286c42c431d87da 0xc743378869005e 0x1fd469882a710e6 0x183c2e142a78462) (w 0x132424f80c4863b 0x1322196c2a71196 0x216a198c8690936 0xd6c40b8bb706a2))) (q (q (w 0xcb619688571906 0xcc2199ca53106d 0xcb4439839105a6 0x8c43fa82a705e6) (w 0x36a153c02f10b2 0x177419286bf01ca 0x4dc09a82f3083a 0x39658285c281b7)) (q (w 0xb404142d388fa 0x2c242a381771542 0xfb44ab802912e2 0x2184026847d082e) (w 0x267c07c82150286 0x1b3c1e1886d1192 0x2443887db02ce 0xbc42c837b03b2)))))) (q (q (q (q (q (w 0x8c42ac8706805b 0xb4433808390c2 0xcb619f825e805b 0x2e44086433190ae) (w 0x1b3c464887301f6 0x1984004887102ce 0x219c017885910de 0x2e44021834e873f)) (q (w 0x21cc0ff868304ae 0x1c4c0dd86e1104e 0x21c438481670d9e 0x21743da8009073e) (w 0x216443782eb0cc2 0x219c07180f5005e 0x20e04183308087 0xb409481630085))) (q (q (w 0x764198837b07b6 0x179c2e5402d8106 0x2e441f786208087 0x184c2dc85e10d06) (w 0x17ac31c863105ae 0xa41f986a709f6 0x21b4439847d01f6 0x2443881670d9e)) (q (w 0x21743da808310ce 0x21bc01788590cc2 0x17ac07782068377 0xa415386a710ce) (w 0xbc42c885d16fe 0x21b4439818510de 0x21640dd87f50d9e 0x127c21741bb805e)))) (q (q (q (w 0x81e4338857098a 0x4321cfc4670765 0x165420584b50192 0x18da1d3c5910b2e) (w 0xe9c43686391ace 0x1b7c24687a10e16 0x6b40e085dd0646 0x20dc2b88873073e)) (q (w 0x1ed4433805f0052 0xdf4179886f0cc2 0xa9a1cfc02f10b2 0x156401942a796fe) (w 0xef4473839f0067 0x21641ab887106fa 0xb5441b439f805e 0x3da1cfc39f10da))) (q (q (w 0x12d401380c906a2 0x1c0c38585910966 0x17c2398203091a 0xe9e23386a481ef) (w 0x4040c1856f0319 0xeae0e085088203 0xece3e8853f0ee1 0x1312102c5d90409)) (q (w 0x1121dbc49b09d6 0x6cc51440458dc2 0xe7c156885a87d7 0xe7c42d8c6d04ba) (w 0x59c1d983c084bb 0x103a156c39f10b6 0x4021d9c0e914f6 0xc92080c1ab0732))))) (q (q (q (q (w 0x291c40b43f58d9a 0x3ec43986cf0fb6 0xbc42c8867055a 0xa9a205c39f10b6) (w 0xab443683eb0a32 0x106e1b1887110c2 0x104407d81850e01 0x255c4e183ed10e6)) (q (w 0x21644cf82150fa2 0x11f41cf885b005e 0x6dc1988861106e 0x2c245148165034e) (w 0x92c2a1855510da 0xe7c42d82310a32 0x8c6430836310e2 0x205c118841b0fe9))) (q (q (w 0x102c20782ac8463 0x200c42b825d0fea 0x8c4433800910e2 0x2164437885d0f6a) (w 0x1772118c817005e 0x21bc01788590cc2 0x19f424b4331906e 0x97c0af8317061e)) (q (w 0x216c11880830fea 0x21840048867073e 0x1afa20dc85710da 0x4146268137015e) (w 0x81c59d84eb10d2 0x3641878317042a 0x106c0b5848502ee 0x20dc02d82210662)))) (q (q (q (w 0xbc42c87b510ae 0x219c04187f502c6 0xe7c42d88610012 0x126c27b40098462) (w 0x21c4383800881b3 0x81e2ac82a68013 0xce00480330461 0x97c42b80ef0665)) (q (w 0xf0c439886d01f6 0xcc43387db0d9e 0x216c01788590cc2 0x21bc0048231073e) (w 0xab4004422190c2 0x1f6c11842218442 0xf1401642a78012 0x8843fa82a70786))) (q (q (w 0xb6118839f10b6 0x1f9c36a830b0c19 0x20dc5148b090a66 0x25c435385190a8e) (w 0x18dc2f586170052 0x58c33087b50c72 0x21b423e825d10ae 0x2184118808310ce)) (q (w 0xbc42c86cf10e6 0x216c3fa82a702ce 0x20e4378009073e 0x146451485330da9) (w 0x20dc0c281bb05ae 0x21cc43688570106 0xa9c367816704ba 0x216433087b50fea)))))))) (q (q (q (q (q (q (q (w 0xe7c42d886f005e 0x24118816310c2 0x156c3f58b088107 0x2411885190a8e) (w 0x27241f941bb8106 0x123c2b18029156e 0x282466d859910d2 0x2e9c07780090462)) (q (w 0xbc23e81290952 0x8860dd88610106 0x12a45d3866115f9 0x8840f788690252) (w 0x20c017885901de 0x19ac6a3425d90de 0x128412e88730d9e 0x241cf885b0d1a))) (q (q (w 0x8840f78869005a 0x20c017885901de 0xb401483f2805b 0x21b400482310376) (w 0xb41038866805b 0xb643080090462 0x11f441b84070239 0x1d54019840b10da)) (q (w 0xe7c01683790e82 0x24349823102c6 0x2415688610106 0xb62ac81228013) (w 0x116c265853b02ed 0xadc221402f88a6 0x2cac24e87050f5e 0x25e44b28559005e)))) (q (q (q (w 0xce2408638805f 0x118a041c3590011 0xb45bf8029005e 0x6c0f8402d8ab2) (w 0x2dfc4ef84c905ea 0x132a017c5590ec2 0x2a3a06cc4c901b2 0xbfc1fc4123842a)) (q (w 0x34c42e0815d062e 0x25c43b0802f0172 0xa44b2855916fe 0x18e41658838805f) (w 0x17ac017888908fa 0xb4004802912ca 0x3ec442402d8106 0x1a2c64e40b990ea))) (q (q (w 0x1dc44b88c570377 0x1d5467841ef8052 0x1ec63084db1686 0x17dc353851919ae) (w 0x18e430986170bd6 0x11f432e82cb15ba 0x1b3c0b389211236 0x212448e802903de)) (q (w 0xb445a88cd0faa 0x3ec44e402d8012 0xb447641ef922e 0x81e07d880883e3) (w 0xb444e942219026 0xbc1ac887c8463 0xb60f8802d0012 0x84a0f8c4870c71))))) (q (q (q (q (w 0xa7420482410086 0x10bc2e18d3107fe 0x193c24d849f093a 0x119c5e6404385fa) (w 0x13ac57e425d8052 0x125424986f0854f 0x146c25942ad8966 0x6b40e0858e85eb)) (q (w 0xc2e2b38b068383 0x1232187c4eb12c5 0x4da198c6e70212 0x15e02b84150162) (w 0xcce1ef86a907ed 0x23ba153c49b054d 0x232a1bcc9251452 0x332c3b7439f8aaa))) (q (q (w 0x17c3fb43c38f86 0xfce2388552878b 0x163a18fc31f0011 0x2f8a205cccb0f86) (w 0xcca20dc0130f76 0x105401280a9135a 0x1a743a984071396 0x1db2012c47d0c7a)) (q (w 0x335c33d44538a56 0x175c268445b8a3a 0xc2c35b86450c86 0x71213ec56b04fa) (w 0x2c456341c594fe 0x7cc23383348163 0x11742568a6488bb 0x1186662883a88bb)))) (q (q (q (w 0x2622231c2430139 0x17c48b44738052 0xcfc6ca44879012 0x4400c83e88963) (w 0x89400444bd8036 0x6fc0828136844b 0x13462a0845c837f 0x14265ed80fb02cd)) (q (w 0xcfc6368aa30631 0x15bc4cd85ae8a27 0x60c299818c8a57 0x14ee2b783990406) (w 0x105c38480270dc1 0x32409584d9021a 0x1042086c2370082 0x328a2b0c41518aa))) (q (q (w 0xd611685c3006a 0xa6631c82990c61 0x13222b8c24b0d4d 0x193410445c181ae) (w 0xa4409873f076a 0x175e5cf87708413 0x1aac4db83b50412 0x17665e680088413)) (q (w 0x16a22f3c9a50011 0x15c439f45a98c02 0xbc1b587f08c1b 0x1cfc30686090012) (w 0x1fdc30487928c1b 0xa439f85710c1a 0x826104860d936e 0x183e1de8bf31019)))))) (q (q (q (q (q (w 0x65c51d8abd14f9 0x1ffc03c816d02ee 0xed460586510602 0x1a2430781a30fe2) (w 0x244d382091026 0xbe41ab881106a6 0xc8a0cbc3530012 0x1a2427342f981ee)) (q (w 0x65e1aa81968c1f 0x1fec17e82c106f6 0x1fdc32e8813184e 0x28c4004462180c2) (w 0x1fec16a857f0c53 0x19160f081731022 0xd5c3fd83390761 0x191436286891022))) (q (q (w 0x1fdc17e87f30cb6 0x1974409861100c2 0x204435784fe8763 0x354c3fd8ae50672) (w 0x204c30883b108fa 0xbf43f988010cba 0x26f21d8c0610fee 0x240e787ff0452)) (q (w 0x355c1b08339064e 0x202432e88130cb6 0x204403087f70cbe 0x73c0b980cc839f) (w 0x1b2c36386891022 0x1974409865b0762 0xe840cb87fa839f 0x197440981cf06f6)))) (q (q (q (w 0x1ffa0cbc0610fee 0x137431082411506 0x196c344860f0e56 0x65c03087f705fa) (w 0x1974409865f1012 0xc9e1158008839f 0x17ac2fa83398b86 0x11f429385988763)) (q (w 0x1fc4297859889bb 0x204426e880704d2 0x158c278847d039e 0x1843fb8801032e) (w 0x197c404865d1026 0x12b431d4197901a 0x73e3b881bb0a7e 0x122a26ec6090011))) (q (q (w 0x1fea061c54f0186 0x7840b388130c1a 0x153e179864a89ff 0x73a306c0ad07a5) (w 0xd4c31441cf89fe 0x70a27fc89505fa 0x1a743908c0f18ba 0x183e23e85a51686)) (q (w 0x1fc2310c5190bb1 0x24304896506b6 0xa45f487f706b2 0x2012322c4ff0ff6) (w 0xb5c36a464d847a 0x2ebc57386370b3e 0x1fc453e85cd1756 0x2f3428c87a90ffa))))) (q (q (q (q (w 0x31bc409830b0052 0x2922327c1cf0ff6 0x2a4598465181e6 0x2ebc222859f0daa) (w 0x12e432786130c2e 0x14645c587f70ca2 0x1ff46378bcd1026 0x73c3f987fb0f52)) (q (w 0x201c0418029032e 0x20e40684ff0c8a 0x1fec0418be90fed 0x11f40fc408389fe) (w 0x170c40083ed00f6 0x146425286e10ea6 0x18246378bcd1026 0x87c10d82190012))) (q (q (w 0x8544de80290fee 0x1ea43fe87f30106 0x191440384ff0ff6 0x1fea041c1cf101a) (w 0x20c40741978412 0x184467c88008107 0x1a8c40685eb0d82 0x6ec31d8505039e)) (q (w 0x7e601486a519c6 0x11f42718ca10335 0x17ac0338801174e 0x141c28286a3101a) (w 0x1a9467181bb0c76 0x1fe40fc82210052 0x66e2a181cf0106 0x35341108ba715f9)))) (q (q (q (w 0x141c0cd86cf1026 0x20c3fc81cf0a86 0xfbc560860e8337 0x2ebc20884150c26) (w 0xec20185811756 0x1ffc3b08807174e 0x11f432c806705fe 0x73c3d487fd1002)) (q (w 0x128435385eb084e 0x353440980830ff2 0x20c3fc8221101a 0xed40cd8685039e) (w 0x180429c403b8052 0x66e01d80290d4e 0x88427380c50cb1 0x20c3fc81cf0052))) (q (q (w 0xec31d86011386 0x195c5d3858883f3 0xe440e7822103f2 0x18ec30089c31026) (w 0x7e604187f90076 0x196417f8b250ffd 0x88427381f90936 0x73c31d86011386)) (q (w 0xec04187f90052 0x89c11787fe8077 0x270c11085c309ce 0x66c01d860708a2) (w 0xa40e780830ff2 0x66e16580088077 0x308a0fcc2ff1999 0x1b5454540918122))))))) (q (q (q (q (q (q (w 0x18240cd86328443 0xb342e1419b8bd6 0x31b423d89a5088b 0x2df42ce44ff867e) (w 0x296c21784c68a73 0x16dc004459d867e 0x183e0aa88828b6f 0x16c2100c1bb0401)) (q (w 0x164624985910e1e 0x1b5405480af04a1 0x2be636885e8153 0x18ce19f8b8f134e) (w 0x265c2ce83ff0599 0xa0e19f828318da 0x17f22cec67f0ec5 0x191634d863b8f1a))) (q (q (w 0xbd4630874d0e85 0x1974023840b172e 0x124c2b386810832 0x102e16684c685eb) (w 0x22144c2890011 0xd4445d447388e6 0x13bc2a8464f9112 0x17ac1f683388cb7)) (q (w 0x3a463284bb06ee 0x31219cc91b0a6a 0x7ac14240c58946 0x137c272856301f2) (w 0x213c46c8781018a 0x242062c31b0252 0xc9414b81a1042e 0x170c2f582d904e2)))) (q (q (q (w 0x1b345ae8251042a 0x100c2098bbf07da 0x2c8c66c8acf018a 0x23643f08527174e) (w 0x19a402f86610252 0x213c48d88f300b6 0xf5c36681f48123 0x316138837b094e)) (q (w 0x2cec0fb826d0e31 0xf5c31282bb05ca 0x31405380a50d8e 0x16c33088d90fc2) (w 0x5cc27882f3109e 0x29c2062c05f1176 0x14641f940df81be 0x3141f88acf082e))) (q (q (w 0x2440b5817309e2 0x37c02f88bb0612 0xce441788f300b6 0x4ba048c91b109e) (w 0xbcc2a88af10986 0x158c02f88bb02e6 0x332414240c590f6 0x3b40d180c5025f)) (q (w 0x13d40828a73026e 0x16c06f8091124a 0x4a446c866911e6 0xce44178661109e) (w 0x142c3a240919236 0x170c111816d02ee 0x1a4c36d80090456 0x22ca062c5eb109e))))) (q (q (q (q (w 0x241c2822b05c2 0x17ac47986db018a 0x22ec19c882f159a 0x24e433b891b00be) (w 0x30aa062c84f0122 0x954518814f05d2 0x8ac111828f02da 0x5ac33b86db0012)) (q (w 0x22ec19c882f018a 0x246c55d85eb00be 0x23cc42780911272 0x20bc062816b1726) (w 0x22ec42781290672 0x22ea048c91b00be 0x31617e805f1362 0x24648d80911146))) (q (q (w 0x1a920f5c05516a9 0x3ec28481f58402 0x19a43378939124a 0x101c05842018052) (w 0x2c602d8a73142a 0x2efa10bc167074d 0x20bc10b8cc91972 0x12343ad80b101d2)) (q (w 0x23643f086e70dde 0x16c06f805f1176 0x2c642780c51146 0x85e0048bdd0ecd) (w 0x2c411b89c119c2 0x23cc02d85dd083a 0x17c4278bf7003e 0xa406288a30cc2)))) (q (q (q (w 0x2c648d8091126e 0x24945f785090d45 0x2c455184e700ce 0x17c45d80290402) (w 0x24449b80c51146 0xa40fa40919236 0xd5441740b183c2 0x31601486a708ce)) (q (w 0x24e406286090b55 0x246c28988bb0162 0x22058c091101a 0x144c45d40c586a6) (w 0x24440680c503eb 0x31b423d8dae8403 0x2e3c00e422b867e 0x2fda14bc973134a))) (q (q (w 0x182410041b18362 0xdf42ee82f88403 0x1f8464582e906aa 0x198411588bb109e) (w 0xa5e14b833b1146 0xa5c0d883011461 0x9b401486a70a32 0x203410081f5018a)) (q (w 0x31648d80b10122 0x24dc3ae85131019 0x24d4048c091018a 0x6c61718008818b) (w 0x220fac22d0011 0xa4400442018452 0x8b614580088453 0x22145c60b0011)))))) (q (q (q (q (q (w 0x1f4004407780ee 0x1fe03f800880fb 0x22147c28f0011 0x9b4172429192a6) (w 0x1e603c8008852f 0x2216cc6030011 0x9940044287850e 0xb86170800884cb)) (q (w 0x22130c2610011 0x98c004427f84fe 0x1ce039800884c7 0x239a171c9a70011) (w 0x1f9400442e584da 0xb6e16d80088673 0x221d3c26d1821 0xd2c0044007800e))) (q (q (w 0xfce63780088697 0x22253cac30011 0x2b4c004450993f6 0x144e13689088a17) (w 0x24aa2d5cbd50011 0x1b94004460384da 0x182e1368a628c13 0x2209ec26d0279)) (q (w 0x9b400b400b8016 0x14561368514802f 0x2223dc47b0011 0x1eac004465f9916) (w 0xf1e1e380088ceb 0x2233fc7b30011 0x1d9c00446818f6e 0x1a5650680088d0b)))) (q (q (q (w 0xba354c26d1905 0x974004402f84da 0x1b1e651800884bb 0xb218ec26d0639) (w 0x2d5c004402d84da 0xd601a800884db 0x2227fc4ff0011 0x8ac00446338c66)) (q (w 0x8ae25480c48013 0xa22370c3571909 0xa22154c2af0552 0xaa436182ab0562) (w 0x806100823c8553 0x44024c0490ffd 0x80418b42ab8032 0x232c264820185c6))) (q (q (w 0x1b9626e85c28563 0x38425a46ef864e 0x80c61740e1892a 0x9942f446f385e6) (w 0xaae00d82aa8e07 0x1c16400805f11d9 0x1c1e408805f123d 0x19ea384c16b02ed)) (q (w 0xc04314427784ee 0x16de11285b68e1f 0xf9c1ce82e107a5 0x1e921cec33d063e) (w 0xf9e4cb8c6d0726 0x117629f81bb08b9 0x197c4b985e70f49 0xb9460182fd0676))))) (q (q (q (q (w 0x1efc41a45e7903a 0x1a9c28c80f703c2 0x20542ee84dd0d46 0x19841be82f30646) (w 0x1eb417285e71036 0x1fc401483b51062 0x66c40a45e780be 0x157c28286c10c22)) (q (w 0x1b3c34486690952 0x20bc367869308ba 0x1b3c4e186a519c6 0xfbc2d8445d8d12) (w 0x208c201852b0bc2 0x197440f87ad155a 0x1844418882b106a 0x256c2c0859d0466))) (q (q (w 0x205458a832104ae 0x19741c882f3002a 0x1e9232fc831106a 0x128c2db85c303ea) (w 0x160c259882b07da 0x20c432e848f0a0e 0x2a342f045838a32 0x7d42e183ed1046)) (q (w 0x113432c83050f4a 0x176426e85190b06 0xa45f4881906b2 0x20d432e8bab175e) (w 0x197c40d86711062 0x18a22ec81508ba 0x207422e81670052 0x1b52031c82f0bce)))) (q (q (q (w 0x20aa22ec701118a 0x19a43378835002a 0x17b456645839062 0x18c3e645e78cf2) (w 0xf9e19f83e68cbf 0x19e603183611065 0x16c2358c910df5 0x1fc4330841d0bba)) (q (w 0x206c40a882307da 0x2fa419385c309fe 0x206456685eb0bda 0x19f45ce86790cbe) (w 0x18c4198831105e 0x1a7424084168d13 0x10742ee805b08d6 0x208c1f687f10cc2))) (q (q (w 0x170c27f881b102a 0x17ac2f68be9064e 0x197c40c881f0f5a 0x20bc33e8b9d0cf2) (w 0x13fe03188331062 0x75462c86550c51 0xc40a41d582e6 0x20c4254812903aa)) (q (w 0x197c40c86790d12 0x7541f387f083ab 0x1a5c28c865f1032 0x18c419867d09fe) (w 0x2074031872883ab 0x2aea0eac83503aa 0xe440c4852109fe 0x2fa440d801505e6))))))))) (q (q (q (q (q (q (q (q (w 0x197432f8819103e 0x20cc4188677173a 0x7540da881d0d12 0x2eaa00ac063105e) (w 0xb8c3d240638cba 0x1c3c26e8189878e 0x1b8441980151052 0xf9e2c1881a83ab)) (q (w 0x342c40e835303a9 0x19c41f341d5903a 0x13fe17f865887cf 0x160e1658a7f1045) (w 0x54414870f0311 0x196424b87a48313 0xb6419a849d09fe 0xc9c33e81890516))) (q (q (w 0x5441483610e1e 0x191c1f3835d1032 0xd7440c8361064e 0x1ec22e8a288313) (w 0x208c5d78bab014e 0x1eb44ab82290102 0x20bc28c8167076a 0xfcc41a865d08e6)) (q (w 0xa42ec87cf102a 0x20cc00a882909ba 0x20641881d50312 0x11f42dc810d19c1) (w 0x208c40d807b1452 0x207c1f38659060a 0xbb4086c30d0052 0x20bc28c8167175e)))) (q (q (q (w 0xfcc41a865d08e6 0x1c3c40c823d102a 0x1f3c1e3850b0f4a 0x20a426e80290bb2) (w 0x7540c48833002a 0x20604082151062 0x1782132c265094d 0x255c1f6882300f6)) (q (w 0x20d432e851902ce 0x20c4417881507e6 0x20a42ec87cf08e6 0x20cc01481d5002a) (w 0x85408643358312 0x9943d2823d066a 0x29b4340881905da 0xb6c0d883cb02f2))) (q (q (w 0x20bc1e388150102 0x20d428c87cf0b66 0x13741f985d902ce 0x75400a882908e6) (w 0x2060c488330052 0x1d5a086cbe903a9 0x5fc35b417982ce 0xc2c5a186fb181e)) (q (w 0x1a8c36788350cba 0x18dc2fb82d1057e 0x207c3d6847d0c62 0x20a40ea81791062) (w 0x1844411882f002a 0x18042e680810bd2 0x5fe0c488330052 0x262a132c3590101))))) (q (q (q (q (w 0x159c06583af17e2 0x30ac11b82cb0bc2 0x95c17985b919c2 0x1ec5d78683102a) (w 0x20d440d8a270a32 0x20644e1810d16fe 0x20c440f87ad04ca 0xa430081790102)) (q (w 0x20a40ea81891066 0x20bc0bf8255002a 0x160c3f740cb9046 0x1a9c41785eb0102) (w 0x20cc014842303aa 0x5441480cb0312 0xb2c3644015902a 0x32e61a827c8103))) (q (q (w 0x4364088bad1251 0x1a520bfc02919c5 0x2e7c0dd4189895a 0x520eac4670eea) (w 0xcfc33f426582d6 0xb465268166857f 0x5429f81b3180d 0x6ec28c8775195a)) (q (w 0x24e401486a502fe 0xb9601782e482ff 0x19d20bfc17f1025 0x230402f892105ca) (w 0x173c19942e59026 0x2b74526851f0c72 0x23e402d8a2908fa 0x5434c81b31286)))) (q (q (q (w 0x248433a802f0596 0x204c49c82e502ce 0x22a017c17f10aa 0xf340af89570eea) (w 0x293400a83ed034a 0x59c349805b145a 0x2154409893905ca 0x23e401784a902fe)) (q (w 0xcfc63688e2805f 0x52017c02f02ff 0xd4c1aa81a584ba 0x752172c02f1182) (w 0x2e7c34241d5805e 0x175c0ea801506d6 0xbe172802f1182 0xfb452641d5922a))) (q (q (w 0x23e4490805b1496 0x19f43d18939092e 0xb8c31488130602 0x24fc42a8327057e) (w 0xafe0ea88c1005e 0xafc0178361127d 0x24fc1ab88c0857f 0x7dc15642e5805e)) (q (w 0xec411483ed0576 0x16c34b85eb0bda 0x248447c8519173a 0x7c03c84970e12) (w 0x9ec31487a30cfa 0xafc47287ed064e 0x204c49c802f127e 0xb941b081f910aa)))))) (q (q (q (q (q (w 0xafe017893f002a 0xafc0ea817f1181 0x5fc0b18c7282ff 0x2e5a017c02f127e) (w 0x286447c417f81e6 0xbc1ad888e83ab 0xbc1ae888e857f 0xc2e4a385d885cb)) (q (w 0xcd62548559005a 0x280c01186210405 0x295c0b5894705da 0x223c07781a30266) (w 0xd641c28293005e 0xbc44783351242 0x2304172893f002a 0x1f8c501416b857e))) (q (q (w 0xc17685190eea 0x248440980ef02d6 0x24fc017888f066a 0xafc00a893d05ca) (w 0x1c056800a82d7 0x13ca149c4dd03b2 0x51c026824f0502 0xd2c39981110286)) (q (w 0x1dd4149821503ea 0x76419e89470bb2 0x230419a839d1306 0xb9449f816b06b2) (w 0x54454802f111e 0xbc0f6416b857e 0x984109416b82d6 0x2e7c12e41ed847e)))) (q (q (q (w 0xa42ac85d88427 0x93e2428014847f 0x520b5c16b10a9 0x1232016c371005a) (w 0xd94016425d8bba 0x8fc1ad8014805b 0xbc447802d04c3 0xa06172893f0952)) (q (w 0xa4e0178359111d 0xa4c1728473127d 0xd9c638830a857f 0xa4c172893f1306) (w 0xc2e017888f057e 0x1e6c246861d1531 0x2ac5458c38866b 0x1d62054c0a9030e))) (q (q (w 0x32f4054899f046e 0x1bcc35683350e16 0x543ba85cd0bba 0xbac03088e50fda) (w 0x12941da89390252 0x2e7c14985d90a32 0xafc172893f128e 0xbc447816b10aa)) (q (w 0x2a614089210616 0x3cc08f8a070619 0xa4c18584dd0152 0xb9449f82811242) (w 0x5ac017888f05d6 0x9c41c681a08153 0x3bc55c8b3f1896 0x2ae07582eb00c2))))) (q (q (q (q (w 0x86c11f82e5127d 0x47e00a802f111e 0x47c059808504e1 0xbac03088e50fda) (w 0x5ac017888f01d6 0x75449080a91026 0x23943f686e70156 0x5ac017888f01d6)) (q (w 0x1e52042c0a91026 0x86411b899f025a 0x3f4625830c8157 0x2ce175806101ba) (w 0x24fc06ec0290bb1 0xbac186835d0436 0x47e0b5802f111e 0xd7449f802d047d))) (q (q (w 0x39c07780151242 0x2cc0428519023e 0x5ac017888f0156 0xc2c42a80a91026) (w 0x2160be88c8805f 0x303a054c1db0029 0x2ce03085850a66 0x14fc5d08ad70d45)) (q (w 0x212a08fcc19095a 0x444657412d81f6 0x5f6334802e82d7 0x520a0c0290281) (w 0xd8c1a2884904d2 0x61e3f983b500be 0x1c3c31484970f39 0x75633e82e3064e)))) (q (q (q (w 0x1e436283cb0451 0xb8c314879d0caa 0x28ec00380a504f6 0x2b342f5832704f6) (w 0x540ea88490cfa 0x1e0c3883d06c6 0x5b41e682a90709 0x7e432a879d00f2)) (q (w 0x1c193827b0c52 0x20f439c8363002a 0x1e3348853030e 0x20ec5f48b831079) (w 0x214432e856b01f6 0x19bc42540a58cee 0x2e9c27140a5814a 0x16e412b80f90ac6))) (q (q (w 0x20ea0c3c0fb1096 0x125c0c38443137a 0x7e432b83010f3a 0x2960528677062e) (w 0xbc0528361064d 0x30aa003c853000e 0x1c4c31e81570bb6 0x29617985770ef6)) (q (w 0x224444e81a91145 0x61e30085e882af 0x22f2030c0611825 0xe9c45d41d5827e) (w 0x1cbc44441db858e 0x11f447b423f90fa 0x22345d4885284d3 0xa4e0b184d08503))))))) (q (q (q (q (q (q (w 0x9a631b857f04d1 0xaa616682150dc9 0x22d215fc487116d 0x1c1445742e58b5a) (w 0x14fc2568b2a8617 0x20f402f884886cb 0x92c15b8b12870b 0x63c1db8124871b)) (q (w 0x3a40738882824b 0xe762a5865a831f 0x16221d3c707117d 0x40c32c43af8722) (w 0x152c0a985168207 0xd1c0188a5882a7 0x53619e8d55029a 0x1d5c30386010719))) (q (q (w 0xf362a28014871b 0x193a149c2930029 0x1a3439543e78122 0x151c00a43f3893a) (w 0x24a407d88a68847 0x121e0898cae890b 0xcde15b833f066d 0xf1a253c20d0bd1)) (q (w 0x329c1a344d185b2 0x5de0bb80148a17 0x29c53c859d0ae9 0x109413d89108a2f) (w 0x8a400a809f054a 0xcfc45e8355051e 0x12a4193822304be 0x9ec26e8c9484f7)))) (q (q (q (w 0x9ee12f833f117a 0x10a421989110abd 0xa94173826b0182 0x1b2a060c229013e) (w 0x14141358625055e 0x1e403e855f0866 0x1a9c4bb81e10182 0xc5c18082e30cd2)) (q (w 0xadc29e84c480fb 0xffc42042a5893a 0x132417182af8e1e 0xb9e13d891d093a) (w 0x24ec2a2836f0029 0x22f421982e71202 0x9ec48e825f067e 0x13144a4820085cf))) (q (q (w 0xabc62085c28403 0x9ec48e82e3064e 0xd5c45e427b85ce 0xb9e309857e855f) (w 0x109629885f90d2d 0x300217ac51b05e9 0x13c4017451f804e 0x14c616a891a89e3)) (q (w 0xd541a982130029 0x247c35583b505ca 0xed436b85ac8427 0xb9610986930d56) (w 0x1aac1da86d70c1d 0x4e2109c2130d26 0x114435341398052 0x8546ab86070b86))))) (q (q (q (q (w 0x151609c83b5049a 0x173c3a587850c39 0x354c53f8561053e 0x172c1f3840308fa) (w 0xbc33483b50466 0x306a2a3c91d05ca 0x934307821b06d2 0xbc29885470a8a)) (q (w 0x2b421b4c43705ca 0x1f41474437876a 0xc9c37782230802 0xb9401784371106) (w 0x29fc2f583690272 0xf9c2d68d5705aa 0xed448e88ed120a 0x151c13c824c80fb))) (q (q (w 0xb5453f807d0bee 0x241448e83b507ce 0x16b203ec84911da 0x1f41ab891f03c2) (w 0x220a03ec2e5005e 0x2a1443e413986ea 0x18e42208a8c849b 0xb545ec84770af2)) (q (w 0x18e213cc5250832 0x165c36886370b9e 0x19b436e887c85cb 0xbcc1be82f886d3) (w 0x1ee41b4806110ea 0x6a4017888d0052 0x18dc308810a85f3 0x158c1bf8bff0b2a)))) (q (q (q (w 0x6b41c083bc8217 0xa408582f886d3 0x42e0d4802f111a 0x192432182dd1665) (w 0x1dfc25987130b4a 0x6a413c84410ef6 0x1e2c2fe42798756 0x2a346a484b285bb)) (q (w 0x85416e877f140a 0xb762e785eb000a 0x9e416e850f0c75 0x165431b86390b9e) (w 0xeac085837b17fe 0xf9c1b487b90352 0x180c03e8357076a 0x188467583551072))) (q (q (w 0xd5c44686030052 0x9e601486208217 0x223413c844b0b31 0xd5c1da810b07ce) (w 0xb9407b410b8c06 0xd4408540f78dbe 0x816102869c8217 0xfc02087950f79)) (q (w 0x59c34686a4807f 0x7860f0802e84f3 0x17c0e7810b101d 0xb6415542dd80fa) (w 0x14f40f942e58516 0xda627c802e85f3 0x1f409482e5078d 0x2cec47a437d80be)))))) (q (q (q (q (q (w 0xa6e14d8b0e86ff 0x10221c0c23d098d 0x2c444443ab899a 0x1a842568306877b) (w 0x10de03e88b48833 0x7920cfc0bb033d 0x14fc13c41e5867a 0x61e345818684f3)) (q (w 0x10da225c23d0989 0x199c269428d851a 0x7b611281ec895b 0x60a262c0290c81) (w 0xf8c2c841838732 0xe36014838c87c7 0x14ca269cb850f5d 0x83c64444f98cca))) (q (q (w 0x143e1a8860a841f 0x5aa01ac4dd0069 0x1994153416b801a 0x62e333818a854f) (w 0x14ea156c25b0559 0x2e8c20d45318cca 0x117622e86be8837 0xba299c66d005d)) (q (w 0x1a3c017453b8cd6 0x151e348802e8a8b 0xba2a5c6cf005d 0x189401743a18742) (w 0x15de2c3802e8ac3 0xba1d4c3a9005d 0xe9401743a38746 0x160e30f802e874b)))) (q (q (q (w 0xba0b9c173005d 0x1b0c017452d8a5a 0x1626362802e8b0f 0xba2c8c6c1005d) (w 0x1aac2c6402f8d96 0x165635586268b1b 0x15f22bdc6ab0af5 0x57400a457d8d56)) (q (w 0x5660ac801482bb 0x520adc15b0029 0x155c00a455b8ab6 0x1fe03f80148aaf) (w 0x522acc5590029 0x75c00a41d983b2 0x7760ee801483af 0x52038c0710029))) (q (q (w 0x1cc00a407980f2 0x7360e6801480e7 0x520e5c1cb0029 0x130c00a45418a82) (w 0x119e23380148987 0x520b8c1710029 0x5b400a416f82de 0x58e0b1855e802b)) (q (w 0x2caa0b6c19f02ed 0x13c4204455f8846 0x165e2c185910b96 0x169607786ed1491) (w 0x15ea2afc55b0abd 0x16420cec4e5033a 0x15622bdc6110ac6 0x111a2d6c51907d6))))) (q (q (q (q (w 0xccc34e8051004e 0xcce2f1822880a3 0x2652223c24f0995 0x2dfc69844cb879a) (w 0x22fc1ba813e8b67 0x8452645d7917a 0xa43534021804e 0xbd436445d98ab2)) (q (w 0x178635c830c8bb7 0x126c27584f1156d 0xd3c5d986b48bc7 0x29840f8434f8d06) (w 0x17e61b0893a83e3 0x17f629983a10b11 0x2ada155c2ab1655 0x182e25e84090a0e))) (q (q (w 0x187e1d283a30139 0xc3a25ec4bd0b95 0x1642187c4f10a76 0x1f229dc4f10a76) (w 0x826104807d80be 0x15c2100c24f0401 0x156435246218052 0x185630a8a508c4b)) (q (w 0x2ba313c35b1119 0x2d8419e81af132e 0x5dc05b8346815f 0xee419e83050286) (w 0x18ee03c8176816f 0x51c1c480b710be 0xee419e813b063e 0xe840b983d8816f)))) (q (q (q (w 0x76400588528773 0xf642b082968c83 0xd6432043d98b0e 0xd1c17e888d015a) (w 0xd1c17e86268c83 0x6c41e846418c82 0xe8419e864103c6 0x191e2a28d3083c7)) (q (w 0x160c2a284a70b95 0xd44442464982fa 0x1564667465b916e 0x19962ac80dc8cbf) (w 0x180c3d8805f086e 0x10da333c355076a 0x1241da805f199e 0x199c09482ff0602))) (q (q (w 0x19ae2c185e88cd3 0xf32144c3330511 0x124334837d06aa 0x199c09482ff0602) (w 0x1261da805f086e 0x156217fc3b503a2 0x17c21b82ff06d6 0x1260248669076a)) (q (w 0x24a217fc3011631 0x19341a5433389de 0x40a1bec225078e 0x161a081c4bf07fe) (w 0x1f1a299c3a10a66 0x4742cc84070ace 0xf0e02383c28c9b 0x1832333c49d1659)))))))) (q (q (q (q (q (q (q (w 0xc7c0e681dd05b6 0x19840828324863f 0x3b414d834e864b 0x8dc07e859d0836) (w 0xe442c0841d04ae 0xd846708a1b0b72 0xd8c33b8b9d05e6 0x8dc3a3441b8cc2)) (q (w 0x1bc2306c78905ae 0x1b4c1fa4669846e 0x1fc0bb43f580aa 0x9dc34e407f8aae) (w 0x3f466442778592 0xf0a164c69d0de2 0xf0e33b851d0ace 0x9dc34c85a30591))) (q (q (w 0x8e417b86fe84ef 0x198426d8277057a 0x6f461c845c84ef 0x11f451483ef0b32) (w 0x6844f742f7949e 0xda42fe451d8d76 0x62c02d8a728cdb 0xe720c5c0ef05d6)) (q (w 0x1721cec53f03ce 0x8842fd405d8596 0xed41bd80ad014e 0x68c64784a48443) (w 0x8c2468a570dce 0x4a459f821f0432 0x1172011c0ef0952 0x2cfc4f78a1501fe)))) (q (q (q (w 0xbc42928bba81ff 0x280c55c85e105de 0x13b41d745fb81de 0x19e65488cbe8ceb) (w 0xf6c1ea83a505b5 0x1a062b0802e8cff 0x16643be81a70af1 0x1a2e4ae81768d13)) (q (w 0x165e0be85450b2d 0x1a92346c1cf1021 0x160c2c8468f88ce 0x1a56308802e8d23) (w 0xc7a34cc27b101d 0x1514576431f867a 0x178c09285508d57 0xf62092c4eb09e2))) (q (q (w 0xf521ecc17d0c3e 0x5cc0f3833d0742 0x79c19f867e8d5b 0x160c2c3467f82e6) (w 0xf5a2c3c17d0a8a 0x140c14246b584ca 0x1ad41eb87790346 0x4144a284ad06f6)) (q (w 0x14b427882db1252 0x214c47081730ac6 0x5da142c8a70cc2 0x338c18344ad80e6) (w 0x177407b83228a07 0xb545ff81b905e6 0x10dc33088e10fd2 0x5ba07bc8a718ea))))) (q (q (q (q (w 0x29220b7c4c90db2 0x18c235bc0f30a52 0x1ae623e8c0f0af6 0x75e0eb81cb0139) (w 0x80e101856d1399 0x56e0e5815b02e1 0x277c4658b110991 0x15b62a583d48397)) (q (w 0xf4c1ed81dd0c3d 0x187c0e683d483bb 0xf4e1cb8270839b 0x24ea1edc3a10ad9) (w 0x251c312456d8a96 0xdfe1bf880e8c4b 0x27235dc42300d5 0x4ac0c846818d02))) (q (q (w 0x14640bb412b81f2 0xb6c0ca84688323 0x1e430f817107a2 0x76428c819100e6) (w 0x6c40e682da8323 0x24406419583ba 0x7364b982b88013 0x5c20eec5470d55)) (q (w 0xac215cc3cd0a22 0x1121fdc55707f6 0x197417580ab01d6 0x11a6276897a808b) (w 0x14463f98d151075 0x22da2a7c6830a9d 0x432355ca1b054e 0x1aea086c391054e)))) (q (q (q (w 0x67426f46bb8ab6 0x1aac448419d9512 0x43608688a689bf 0x30ca19cc24b0671) (w 0x133a100c3630402 0x61404d44cf8222 0x238447b88a700b6 0x41e08383308137)) (q (w 0x118a019c2d70065 0xce20acc2c102b2 0x292160c93b02ce 0x16e412b858101fa) (w 0x29632e8a1b083a 0x95c052850104b1 0x36ac11d81ff0663 0xd3a0ffc68319c2))) (q (q (w 0x8ee2dc83911722 0x209a19cc0911111 0x140a231c69f0472 0xc32280c6a50846) (w 0x1d42071c2f101c6 0x1fe4178c875067e 0xb5c57145039122 0x156396858f00aa)) (q (w 0x104a34fc3cd15d9 0x8dc3c446ab80a6 0x2232164c69d0592 0x4ec4c746c18c66) (w 0xcf4276811902d6 0x20e400381cc82d7 0x1e720e6c12906c2 0x1c3c0fc82b107fe)))))) (q (q (q (q (q (w 0x7341b0824f1072 0x17b401941cd86c6 0x21f446280250e02 0x61407d810108a6) (w 0x1b0e3dc867708b6 0x1d540de877d0a71 0x1f1229cc4070e02 0x16dc136849f078e)) (q (w 0x133427b84cb098e 0x2c8c1f689bf0a72 0x16c52788c508fa 0x4a4361887d0e5e) (w 0x22122dbc06110ea 0x1b0e43a82a71436 0x1b0c0b983610329 0x4a41a188890b6e))) (q (q (w 0x14bc1f5887c8b6f 0x29cc0b281368a5f 0xa9c4424137820a 0x4de43e805b026e) (w 0x100c07c805701b5 0x21d43dc830f0bc6 0x1de406d405780b6 0x221206dc05b020a)) (q (w 0x4dc43e80db00ae 0x1842db88890a5e 0x15e1da87b910ea 0xc9c314849717ed) (w 0x1a5a09bc3610cfa 0xfe416685190762 0x1c3c314867d092e 0xd84153c1f9064e)))) (q (q (q (w 0x2f5c35f4137826e 0x28dc12886230082 0x126426a40418732 0x4d4202804f07ea) (w 0x15a027c10513de 0x1a7a02bc1cd026e 0x21042688ccf07f6 0x4de0fc870f0c52)) (q (w 0x23d2187c21506fd 0xfd62fa82cb14fe 0x125e09b83fb926a 0x93c1db8a1b124d) (w 0x196224bc8a5092e 0x1b6418085c10c8e 0x154c29683691476 0x5cc0bb8171033e))) (q (q (w 0x24d41fa824f04ca 0x4de09b849702fa 0x4da0cfc68711e9 0x1a4409e413786c6) (w 0x135c264413d88ca 0x15c09b888a87eb 0xd5c43b4057839a 0x4a41938442826f)) (q (w 0x11961b6813e839b 0x15c09b83610399 0xfb428c82b080af 0x333a158ca4f07d6) (w 0x18a442f84d10856 0x125e38784a905c6 0xf1c667828b05f1 0xb8c314885f09a2))))) (q (q (q (q (w 0x125c15882f98e1e 0x223449b885311ee 0x18440ba82508563 0x23dc134805b118a) (w 0x19bc49b81758596 0x214c45380fb1252 0x9a4094810c84d3 0x12660be817484d3)) (q (w 0xda429e849d08a9 0xa8c49444558a8e 0x161c21a823306f6 0x131a151c5450b2e) (w 0xffc2e188cb027a 0xc5c32a865705fe 0x7ca09ec17302fa 0x8f422a82a307ea))) (q (q (w 0x8bc11385bf05fe 0x24dc24c8173027a 0xac4429826902fa 0x2cea09ec88d114e) (w 0x214c16388f716de 0x22fc02481cd068a 0x4a402b888d027a 0x4f624d867480af)) (q (w 0x2134c0fb110a 0x5c44b08a3b017e 0x60f382b7049e 0x21d413480bf86c6) (w 0x131c26586468547 0xac624d84ed086a 0x8f413686490035 0x151459643f5893a)))) (q (q (q (w 0x134400844998a8e 0x126432c849d07ea 0x76403f82b10812 0x1f12158c36302fa) (w 0x16ec0ae822d0422 0x333c465817105b6 0x5760ec83cd02b6 0x2cb42e18b530c91)) (q (w 0x76403f815d04da 0x19ac596415d90fa 0x541e6828704fe 0x7d43e280d502e2) (w 0x7640ae807f044a 0x11f4158865506c6 0x165a0aec87d1112 0x34c4324822d8b92))) (q (q (w 0x57405f42878b86 0x20e205fc3610546 0x2fc09b415d847e 0x2205fc0570fee) (w 0x8bc3d34009854e 0xa0c0fc831909da 0x8fe19f84a912e6 0x22151c4ed090d)) (q (w 0x2605f805706c2 0x4fa141c2b70505 0x307c41e413f86ae 0x80615b8200854f) (w 0x154422480950b19 0x2a42238a3f0a9a 0xac615282b7049e 0x1a641008363027d))))))) (w 0x2fc02b8009019a 0x10242dd86488013 0x93c2238a3f1a62 0x5fc2a5056e))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,959372833770438684),(1,8117522243524337016873),(2,61026049794084),(3,9297992278596681211944),(4,76170185768420894363254828),(5,58337681383400570316226601),(8,128657491853445),(9,68725584338964),(10,87971266134044),(11,98967120666669),(12,128657491853459),(13,128657491853475),(14,89070240825456),(16,508960089105932293),(17,168796172606402610398334815195111520149510),(18,1393950400152250771268359146093710458164068358),(20,2072827),(21,3136275280045185146885),(22,139093858492461),(23,9224480053219892379774),(25,508966136420048913),(26,139100033163308),(27,108312969625746),(29,9335160492920386289688),(30,5369307143),(31,12214247431),(32,95043005525489203464662585027091748040117252723539993),(33,1062966624209264821),(34,21103948768072291205698665280230785030),(35,4686022498754461663263),(36,12013019161),(37,212945636025510547506212257796),(39,54168434367990068858969008928817618964),(40,1182071540036007213801178581815201488355663878),(42,970579144946597796880591298566),(43,9298118379930231668761),(46,1260139121817718277025936479099335716674519044),(47,5704785945),(48,100067638714487),(49,69827109462063),(50,10201727113),(51,1126035161471164563),(53,1053962173800874068),(54,990908476992716924),(56,79724056453148),(57,79724055724060),(58,954846691939754005),(59,112709673787436),(60,77524495597596),(61,4685981954812607651913),(62,14227611673),(63,959379431309541404),(64,172882219932017626141366955146908994355206),(65,139100503080984),(66,279253417023774751),(69,8117522243524337041449),(70,549504032302604307),(71,2150158272886626212480041504374800),(72,116560380239984),(73,1480779325776148022475750358810628),(76,12885942392),(77,343034868369383140954362274316969926885380),(78,11678236816),(79,12886352031),(80,7933059319582954913945),(81,508960090381066257),(82,21103969186667692033628679399362756633),(84,88520954478620),(85,247727119315263513),(86,106115691372688),(87,9298028308493279133741),(88,9335007363931959066720),(89,38387564173814434376359967),(91,5111645120289386730284778520936476),(92,7896026217644439642164),(95,7859132714653546446876),(96,321263278597095724447284363232995302973484),(97,9445732885817342918752),(98,14228562032),(101,1416257952161194309491267752099738689372028934),(103,117658147291287),(108,990909029164449889),(109,160629229687382768458256107399401739329542),(110,16980344876),(111,382836206574133256),(112,50583239368723),(113,46732801245203),(114,882795694502051888),(117,247727119315181573),(120,743134073912107033),(123,41874982213484809936315818368614015017),(125,69825498636343),(127,84565499897160082760525930583794818567671381965717508),(128,572010482681241625),(129,9224480043873439621303),(131,1764733060227308270370662765346820),(133,954862085170012225),(134,76170185768435741864460384),(135,10256777044239291965458),(138,7969822202790015131801),(141,74356059178275094559613072),(142,360328107062009881),(143,9445872482004574404652),(144,819742003801809042),(145,6087934491217239547929),(146,633891798967252823834457260128),(147,7859182271293690019936),(149,40878122108445610698264905320493146133),(150,963840145755660328),(151,2393564513547823823949925609259012),(155,105565196886068),(156,954862085438341149),(157,101167352012950),(158,968391028141711415),(160,17181941925),(164,112710814679172),(165,105565196386349),(166,65289853441460719838240901),(168,382836206842617875),(169,5071147160726861759037939098255456),(170,140751716917332),(171,954868686333665334),(172,470472529852430904402491080732),(173,990912325216313372),(174,810716658913411117),(175,55919497621687349621104665),(177,8154442781860312129565),(179,141304224292960),(180,53331682893845),(181,968391030826524825),(182,120960306118684),(183,66498779274573503377014812),(184,120957017735196),(185,141300197212256),(186,623996133313039448610598887449),(187,120957017620508),(188,9335178530960543588448),(189,4686035998007800537113),(190,2023550),(191,436899197338689565),(193,69822679605275),(194,572019278774394921),(195,139104194748586),(196,1139548158436311084),(197,215427258944540923551386116102),(199,954862078995406869),(200,58337459887345001256288284),(202,9445602261630898765852),(203,105563317854232),(204,562997787881611289),(205,1139541005436829737),(206,609133300449902632736692101217),(207,65977207980064),(208,163424709612943488351884935172),(210,139094663725084),(212,69826572361793),(215,100617461899397),(216,106114751537196),(218,138546988621889),(221,17181941995),(223,3579060199205053341704),(224,14462684238689358585862),(226,18777536121452885627922046778503004166),(228,864780198695960701),(229,76473782516625423455584452),(230,105565263331353),(231,139098422247448),(232,16913006637),(233,95668317397088),(234,1135012665723715612),(235,95668317397020),(236,106113677860892),(237,105556404969513),(238,138002400526456),(239,99516808699929),(240,141304223744096),(241,76169447903176942798471212),(242,869295344537821337),(243,106113677860960),(244,1153060609606656096),(245,202684525636165649),(246,824256600089059372),(247,7896161326732772384852),(248,189339914509633990659698906338610200363172046477443078),(249,1135035763589218428),(250,11074052140),(251,26391030816776),(252,1482915),(255,1416262032724561879679527950644331367819845636),(257,4353868501142683164703),(258,160631722050744379929568263652048187293702),(259,7895891080516546781208),(260,116558434132033),(262,12215214247),(263,75566940505900969257918627),(265,954832945628586036),(267,1139479982474002476),(270,2150158270166174178968100162125830),(272,1183229497433925297235184200971335617615349769114650607622),(273,129756600500365),(274,11074297900),(276,1062946280089681964),(277,12147621973),(278,1153050710578806880),(280,508966138030694417),(282,99517815881848),(285,21103887920843480140011437544320319492),(286,117112149655684),(287,959372835649953878),(290,100067236438178),(292,21103461990241803122837092631513710596),(293,139103053717600),(294,54405831283718716972761117),(295,121510329843740),(299,8523595831),(300,572024226576678938),(301,6174711875),(302,119688009821170205257236486),(303,12349513772),(304,139102515535916),(305,129204361715756),(306,106113677393948),(307,100617461899308),(308,64381941411466107477745716),(310,1067472970534256684),(311,17614238565688349123615164721960976390),(312,2393487760056462351299445629517828),(314,738659065681059860),(315,11419330881028032440698202443908332659660655108102),(316,139102919336032),(317,99516070953004),(318,314472437348885814598844350530),(319,94019318292524),(320,9297969729255483219976),(321,7859182269644422250580),(322,41875205322466330257061733829875957785),(323,633896634781211746794218700896),(324,1058442680462311468),(325,15906480172),(326,116560380502100),(327,1062942981554798636),(328,8707917141872414392364),(329,1053963817161850908),(331,97318457180205),(332,62129655382063),(333,274842637620885214372311384068),(334,129203489095812),(337,7933059319581075726468),(339,16913006632),(340,9334782164709874696229),(341,1053962173263904920),(342,262471096758640558237613604868),(343,12885926008),(344,9445692316581083480092),(345,9076770962402073321622),(346,14499438109751106387972),(347,119311307055200),(348,1004423127722360860),(351,963886881375977558),(352,7859182238306126266412),(354,120407396073604),(356,10323037385189537704743284238626641938723347939332),(358,108312768168068),(359,508966136890007597),(360,77682818831998076896968712),(361,7231862329361950122032),(364,15906725932),(365,106114751643692),(366,1139527266038120513),(367,436896998315434013),(368,106114751782956),(369,12148039724),(370,1067472968655314988),(371,4686036006805235433517),(376,869294793908731956),(378,38387859393790404322828294),(379,84566322259475416631715851355914291452246656358227974),(380,9298118379384368529452),(381,55315034657855527914381348),(383,1135006623913246844),(387,75566940577960761782354100),(389,116561118691400),(391,743177509453299753),(398,9298212967625759424557),(399,9445602261082954891292),(402,4464503909245218242585),(403,12148056108),(406,106115020038188),(408,21103969186667691517074803291035238425),(409,9298136378389715222614),(410,8032146198092026954443742073044998),(411,7859182269645160915040),(412,116556353634356),(419,869295345343078544),(420,9335178530952086986772),(421,129203690422316),(422,436896998315237401),(423,1416257944351269850869954082308273219141943300),(434,9335106465118758371392),(436,122610244370528),(444,963823652745953312),(446,619044377288518102957417603116),(447,684613117279543332),(448,972894630655049860),(449,7969880750134926712965),(450,116561117773849),(452,141302077005920),(453,1153060609606721632),(454,9445872496306078031968),(457,12349513861),(459,508931499656159237),(461,328785314866995220),(462,77380587494244093061701728),(463,1139527817472016563),(464,106115691372670),(465,106115691307134),(466,106115691176062),(467,1135023667216056444),(468,105015642677374),(469,1630295),(470,9224480051020600803506),(471,972895731105914935),(472,882805041156464749),(473,299610809094431441627621040134),(475,120960709206112),(476,58337460022480482365063264),(477,531472589282271257),(478,9335007330946006122548),(480,17181941996),(481,172884213976872542589718755775333335056390),(482,810731501515186228),(483,129756667355180),(486,121510733455388),(489,19608405013539547329330336048605241360),(492,633900865099112577825688764461),(493,9334921797192467611774),(494,89070240825411),(497,32039670540120756280557591),(498,222108463161378),(499,116561118437488),(500,109412279795844),(501,4169401060404647665689),(505,1139531116543664309),(507,1459212463857246212),(508,990909026882699396),(509,563015930628907049),(512,116561924366468),(514,21878079559),(515,21878194247),(516,1753287),(517,7969952822022749962372),(519,2454411748404514850545819638243334),(524,42540427933791409094052686690048704608),(525,172884214037722244257994954311845284093958),(526,64874877280281),(528,1824016129241743426),(529,139103053766684),(530,563017029335490605),(533,9298212976966775767068),(534,100064081920067),(535,116010624786578),(536,1139539363417989232),(538,137453383622834),(539,14228652116),(540,139104731414706),(542,59928551694344),(545,105565264314520),(546,1062939682885746820),(549,990910679572824196),(550,137453047832739),(551,38385829990702727129333764),(553,563017031214702669),(554,9076784489693428301920),(555,508935897971236902),(556,9076626847212990832787),(557,4686036009554417557595),(558,153821920529993244626839215325955626237958),(559,11145132053465080690533983515608105822424936914950),(560,100059182211081),(561,970583376223891464726786473990),(562,76169410748462422859030556),(563,139103052759068),(564,968391031967129669),(565,68725584339012),(566,4169450602749327941673),(567,1157531219254452268),(569,17181941804),(572,609100654434619060477833355305),(573,869294244153565228),(575,9297974255402750197884),(577,508966138030661649),(578,9298122883533953269857),(580,9335106465120168443968),(581,14027423888),(582,1783450743219552262),(587,9298118379384368103452),(588,1130515668736655412),(594,50583239565331),(595,9224444023324234137767),(598,990879888682876956),(600,106115020038264),(604,21103887997606946652363135228766781446),(606,9076870069633905426598),(609,121509792972828),(610,1153060605042016309),(615,64382421166454402459000928),(616,129206911541292),(617,1139531666299699365),(619,121510330736736),(620,180759195041015678651917811721),(621,1783483732595408962),(622,16980484140),(623,64382384263928265633693721),(624,999917878962077846),(627,1126035161202729107),(629,119311441764448),(631,119311441272928),(632,122609975935072),(633,119311374647393),(635,119311374155873),(636,69822679621663),(638,4686022498754193219646),(639,1126035160867184803),(640,633901773896685377061836455964),(641,819690320177823768),(644,117111747010604),(645,7121267455306000007288),(646,135254897287346),(647,58032608634454771620978713),(648,99509426520088),(649,138551350435885),(650,8634058123377103904813),(651,197384876844170782809334252877749489614854),(654,947871514621794174654047158322244762959134724),(655,1787970838340345877),(661,8295819993983468025814271247327238),(662,122606217838688),(664,572010485164466207),(665,9445858996500970266750),(667,262472305979671137239836409884),(668,311990209524241791716048486425),(669,9445858996502446194784),(670,121510733455456),(671,139103053766752),(672,121510732496924),(674,16846250110),(675,16846119038),(676,141302076547168),(677,141304224292990),(678,9445723876418527690848),(679,572022030439432247),(680,9445732885817342558304),(681,9445732885816805687392),(683,121510330736668),(684,139103053717532),(685,139103053651996),(686,9298154428528259072097),(687,9335106465118758109212),(688,16040452222),(692,572025879401341013),(694,1157531215563030648),(696,1139548160517644384),(697,1004422578033639521),(698,2576128491667288936085706539925510),(699,122609976205438),(700,12913288357382577635358),(701,9445859000894519894111),(702,141304156643425),(703,563012083210649645),(704,8523726903),(705,16040943742),(706,52230493741087),(707,140753260494974),(708,9445859000900962992254),(709,572025879736844333),(711,1765436344710070278),(712,9445859000902036996222),(713,1139531116745236676),(714,131407344418943),(715,1153050708364214368),(718,572022031446270014),(720,141304157175935),(721,247724370804678691),(722,17614238565688349234385713802558775302),(723,896278454763855940),(724,1139541012483932287),(725,139101375586348),(726,76472712510834724469022745),(727,1841997538375368710),(728,1837526928123854914),(729,1139531666635268293),(730,279803768502790377722012311582),(732,8523276310),(746,105565264216189),(747,1135012665723715637),(748,139104060350492),(749,172883549261452695872683740113797480955910),(750,64874877411369),(751,74356833860430607252635710),(752,382843355278901268),(755,563012083009724501),(764,16912416813),(765,1967604203123990507761244169093124),(766,9445858987704877244542),(767,130300450308140),(769,12080128045),(770,2292152471574858675216783537020944),(772,8670771446647633502252),(773,70730351797238812357746838),(774,1260081947401344600522924795559505173709635588),(775,140751716122676),(778,4169446099149700587561),(780,247715023881969684),(781,118761551708325),(782,1648386740300103726),(783,106115691053182),(784,139104060350560),(786,1153060607122980892),(787,138550545711133),(788,12148162604),(793,9298028307393767505964),(794,74355062734292254921883696),(797,990879887877570588),(798,1769972933713297474),(799,138550679355445),(800,9298028308493279297660),(802,37480722275692616723480620),(803,1130523367533224062),(804,1062978717964746878),(806,172881056634402428091007760192380848119833),(807,12886376560),(808,414377898519330845),(813,117660630548566),(815,1139527815726669852),(817,572010484829167686),(818,139102515462172),(819,8634035609228868485172),(820,17614096549201299243041559101837459460),(822,77380476813767555505176672),(825,990910129817288800),(828,1153060609606721648),(829,68726725288027),(831,7121258448105537011756),(832,75566940523902170003800190),(834,140754467930156),(836,8032146193255807135647956965007389),(837,5903588676262553288732),(838,83571205996568),(839,1153060609605763100),(842,9224480044421651349615),(844,99513855737880),(845,1751958535203815490),(846,262470491963644309505084358662),(852,16912908333),(853,328801260268756997),(854,869295343665135712),(855,563012081197359145),(858,9445602264932789518364),(859,436895896656183325),(860,5192915902908057313440352973692960),(861,9335106465120100450332),(862,138548666081304),(864,9298028291998657970220),(867,1139507473754980396),(868,21103786612795120378584834491535310854),(870,163424709428498568361369796612),(872,15053020599040051159106),(874,158470228893074475671022075910),(877,490932494578032665),(881,4990007617582793082266799927664660),(883,14647012050793696116740),(884,1338767789881998520019520950681604),(885,1764733062343260568157081175195652),(887,139101375733804),(888,262470491963644302907209203716),(889,531478088518131743),(891,21103888029793991583204930840321720326),(892,2292174755704602402217194485432326),(894,14794797680813739851782),(896,387348603703902224),(897,9224444023324233981996),(903,12147908652),(904,1992455546986249306128),(906,1153027620230922289),(908,163423802844805316831514509316),(913,3350817),(914,2875719),(915,3252517),(917,137453047832757),(919,4612194978516494032937),(922,118781131232248614313541677),(925,120960776315013),(926,99516876472360),(932,89070240825351),(935,3252549),(936,101167284011060),(938,3252551),(939,9445872513899808071776),(943,68726725288021),(946,218260172464162),(949,6641336832673469333552),(953,62129789599789),(963,14228693133),(967,238718271061565460),(968,89070240825416),(974,89070240825384),(975,13540207406371123019780),(979,963859390498111574),(984,16912908353),(993,53332622934033),(994,810737003167514676),(995,1472735358306844738),(996,954852191243370580),(1001,77682560577619534917410966),(1003,864780198695960640),(1004,117655663714311),(1006,10967246628987793886212243917952385028),(1007,1967557156263824974615633440464900),(1015,1139548158973976672),(1023,729666712316706840),(1040,819744202422255670),(1056,89070240825464),(1071,1134996176338190460),(1122,4169401049959085973529),(1123,108307264643080),(1125,120960574849203),(1184,99516876472440),(1185,508960089374457885),(1190,105565935550609),(1195,139103993102500),(1196,116558433640501),(1197,572022030372397118),(1203,572010485164728352),(1206,129756667609221),(1209,12349513875),(1215,139103992840261),(1222,436895897662758932),(1227,12349513891),(1229,436889300727308305),(1231,30240126828564),(1232,1139539363417227292),(1237,1135012669414613016),(1242,572024229395619902),(1243,138548666179608),(1247,508936997617082376),(1263,139102919499972),(1264,10773146265066383122436),(1265,64874877435911),(1267,508960089106333704),(1270,74355062734282909073047600),(1271,328785314464317460),(1274,4169292959168036372505),(1280,13758660749),(1281,382835108740366361),(1283,15838257189),(1284,50583374045204),(1290,328785314934104084),(1291,108308070047764),(1292,3578997142212260896793),(1293,69824827285529),(1295,75319768064036),(1300,508960090381426720),(1301,328801260268757017),(1302,3579051196402905620505),(1303,12148162597),(1311,120960709206169),(1319,4169401049958951755801),(1328,139104999932013),(1337,391843405828882440),(1343,508966138030923824),(1348,9076793500193768792262),(1350,50583374045252),(1351,4169292948172920094745),(1352,140754468692181),(1364,74356243564620248546983998),(1368,25994856929566480065085456),(1370,105563317248024),(1371,999917878962176150),(1372,414377898519330841),(1373,69827377856604),(1382,563017030879158357),(1383,414377899861417989),(1389,738659064875753492),(1390,508967237542551600),(1393,10846928736112460767240),(1395,2292174757820739162940200003551238),(1396,436889297707253777),(1398,128657491853432),(1410,130299711848496),(1413,139104127500408),(1414,2150098839976533167854894152990724),(1418,571987392601645097),(1421,117659824758903),(1423,128657491853384),(1424,990910679707459780),(1425,436879402505281544),(1426,129756667748485),(1429,1053962173263904832),(1430,1053962173263806516),(1437,328789163828871193),(1438,4427655473586143207449),(1439,436871705521192977),(1440,184663529318678545),(1444,128657491853352),(1454,328785315336847385),(1457,12885884981),(1458,436895898602283033),(1461,1053962173263822902),(1465,1139541012483833908),(1468,1677885447),(1471,16980467932),(1480,69826907463703),(1481,7822140146764233809961),(1482,77682560577619534917451926),(1484,119989282180496616283414534),(1485,135253218680871),(1486,563017031214604365),(1491,119311239938145),(1493,69826908135471),(1495,69826908004383),(1496,307041169819196846699693965332),(1502,25692736069540179337207812),(1504,141300130111585),(1506,34155733401252738070028296),(1508,4169401032363879833612),(1513,12080513089),(1516,508960090515742797),(1518,1157564200911765568),(1519,831924723608161131886698168329),(1521,105784551419031454325391380),(1522,46734747738132),(1524,12953510069),(1526,995342252396421145),(1535,508942496181854240),(1542,100063746375747),(1543,508960090515644448),(1546,104465886896278),(1562,2576145827663652890332513010057222),(1565,90712930852872),(1568,130306758606892),(1581,35666890761363059643064389),(1584,508960090515800137),(1585,572010485097168925),(1586,563009333223923732),(1587,138551350525981),(1588,819684822552518693),(1589,106115020243097),(1590,106115020038291),(1597,15839297573),(1608,436889300592893960),(1611,999917328065290387),(1615,76473192162267170082291764),(1619,100617327509624),(1621,1053962173935091798),(1624,508960089106333764),(1626,382836208453320729),(1627,9445872506202085826686),(1636,436871705521209361),(1639,120960574709893),(1641,163424407381511107640194809860),(1644,50583239335955),(1645,414377900465627161),(1648,8523276326),(1649,140754468946125),(1662,138551351476288),(1664,16913006645),(1666,436900847075696665),(1671,9445872513899673854072),(1673,100617462104217),(1674,12282405017),(1676,100617461989529),(1677,436878302859436040),(1682,16912416821),(1686,4169292952571235082265),(1688,128657491927237),(1696,138552692867125),(1705,4169459609948582846505),(1710,2555858464787801225028059822866436),(1719,963840147165290563),(1722,118761551708293),(1729,819754649057902646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2373421 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282004c3610011 0x24a424d84ed0c36 0x85450f40a181f6 0x214c0508337024e) (w 0x31c3cf40a1867e 0x1442f80530c3a 0xc5410a822704a6 0x17ac2f78b2505fe)) (q (w 0x11f42d18add0c72 0x28414182cb0fd2 0x1b0419f89370596 0x23dc42988a70952) (w 0x1cd424b40a1911a 0x6b40e281c112b6 0x2ffc30b86130372 0x33616a87e91aa6))) (q (q (w 0xac4093c36b05f1 0x19842d08387019a 0x24dc408885311ee 0xc5a066c93b117e) (w 0xd4c19383c705fe 0x24dc16a8a7f0bd6 0x1924698413f917e 0x49c05f41ad8b86)) (q (w 0x28445f80cd027e 0x2234408885311ee 0x2602b8009114e 0x14430985ed0c61) (w 0x293c23e8baf1756 0x12a422d845310fa 0x1fdc44488390f72 0x146445865d0cee)))) (q (q (q (w 0x56202bc363049d 0x2b460a83f9060a 0x5dc067807900e6 0x2861db826502e2) (w 0x14402bc05706c6 0xdf42e1405186c2 0x155c1368b2d0932 0x293c1f680d9079a)) (q (w 0x1fdc338836310fa 0x5cc2a3866c817f 0x20e405f8056819b 0x1461b080511112) (w 0x15e2be8363063d 0x7b430485950b95 0x1f1411283030482 0x79c267814d0812))) (q (q (w 0x22343388057056e 0x2b7202bc16b067a 0x126415d85630d2a 0x64403f83d10b32) (w 0x2fe23e836303b2 0x79c1dc811505b5 0xe8443e80bf056e 0x2234338888900ae)) (q (w 0xdec2ef4057867a 0x1f141818241065e 0xadc0f384cf029a 0xcf4338867702ba) (w 0x2fe445816b1636 0x33e41c82cb0ed5 0x2fc44486ad0bea 0x2234004805100ae))))) (q (q (q (q (w 0x15e3d8887680a3 0x25cc39e405180a2 0x245f48050817f 0xd840e68196824f) (w 0x170a09fc2fd1a26 0x53669882ab0516 0x5662a280430cb1 0x13220aec36308c9)) (q (w 0x5ba0b8c72b0c8e 0xe403280bd012a 0x14b4017403987fe 0x172c1218329013a) (w 0x2804038831d0b06 0xedc20483150072 0x115412781710ca6 0x10bc1ff82fd0ce2))) (q (q (w 0x93c0b8849f047a 0xe617e867108aa 0xaaa032c2fd062d 0x1cac0b8854509ae) (w 0x1154032822f047a 0xbf433881cd02ba 0x1944db87fa80cb 0x5640a64065827e)) (q (w 0x194157407185ca 0x151c24e872a80cb 0x344c0fc8064817b 0x28bc59d406585fa) (w 0x65a09fc2d511ee 0x24dc429813f1a26 0x1c209fc8bf05fa 0xc9c68c832705fa)))) (q (q (q (w 0x5d40fc803880e3 0x24dc429881106d6 0x22fc09f80bd00e2 0x49c0328d130ce2) (w 0x26004805105fa 0x203402d8c910089 0xe642788a311e6 0x3322022c35d0011)) (q (w 0x1c0424d866f0256 0x231407f89290806 0x3ac08680fb0202 0xed442981850156) (w 0x23dc00487e9114e 0x3ac04d40519022 0x14407388530156 0x229c0048811126e))) (q (q (w 0x5d44294051808a 0x19607d89290cde 0x24a2038cd2d10a5 0x204dc0fb027a) (w 0x229c004809b06b6 0x175a028c051008a 0x137a04dc00906a2 0x14404d819706a2)) (q (w 0x144680409b8012 0x231c2e140518012 0x5cc1a18194817b 0x436349804481ff) (w 0x230c209805b107d 0x49e3fe83df07c2 0x293c444410d821a 0x4ae41c87f710fa)))))) (q (q (q (q (q (w 0x4f638782e30599 0x6cc1bc866f0dc5 0x130425f855901ce 0x28c558413f8a32) (w 0x2004406847d030a 0x156409f85310fe6 0x4ac07d80dd0a32 0x13741f683c7027a)) (q (w 0x225c52788a2827f 0xfb409f87f91076 0xa42b884dd0b86 0x346c2ac413f89ba) (w 0x18120a6c0dd00b6 0x2cec444829505ae 0x21f407d810116ba 0x15620acc8751072))) (q (q (w 0x39e4cf80dd01ce 0x39c41d814d112d 0x59451440e782b2 0x14642ac880d133e) (w 0x1fe43fb880101ba 0x4fc193821501ce 0x39e26e80290ae2 0xb4a09fc2070ff1)) (q (w 0x222441c83ed0596 0x225a0a6c12b10fa 0x228c634883b151e 0x576016814c82b3) (w 0x59604d80e70952 0xffc66789570861 0x10d427384ff003a 0xa4492866f0936)))) (q (q (q (w 0x2f24034821c82df 0x256c2ce80fd03d6 0xe5c1c885b9089e 0x392034c7cb1086) (w 0x11f452782cb07da 0x1e741af865e81cb 0x126c21a84e709fe 0x1a4072884b0cde)) (q (w 0x197401480fb02de 0x225c07288a280d3 0x39c0b280691076 0xec0ae40698136) (w 0x65c07d88090cde 0x39c25480690ff2 0xdc444440698136 0x21f431e846281fb))) (q (q (w 0x28c4a18ae71086 0x318c2cf80fd07d6 0x6cc2e6810113c6 0x277c28c85590a2a) (w 0x82c01b839f1196 0x5e00b865d05d2 0x5c21a802d1109 0x5e07d80290952)) (q (w 0x12a400b802d0fed 0x225c54788a2802f 0x5c3fc80379076 0x26c034821501ce) (w 0x23bc1808434802f 0x2a3c21840fd8f22 0x139c39e829d07f2 0x89c10a80290cde))))) (q (q (q (q (w 0x2a3c492415d845e 0x3ec07e815d1096 0x8bc11382150052 0xde10a80e7006e) (w 0x65c09f866f0075 0x26c0348017006e 0x12742758152802f 0xa43f7865a806f)) (q (w 0x19cc01b85b280d3 0x222201bc24b0052 0x286c03440fd805a 0x1a40ac887480d3) (w 0xde07381cf006e 0x137a034c0290fdd 0xdc03481cf03be 0x134a0a9c09b002e))) (q (q (w 0x54c113822f047a 0x26c00b824b006e 0x86c165837e802f 0x39c445893510a2) (w 0x2c2a0a9c0170136 0x8d41ff896d13be 0x249a0acc029086a 0xb2c187815901f6)) (q (w 0x2294073815310a2 0x1fbc00b809b126a 0x26c01480170132 0x29cc57487dc802f) (w 0x26fc29c8105064a 0x3ac462805b1646 0xbac49b847d10a6 0x5c47b8009114e)))) (q (q (q (w 0x3fa04dc10d1022 0xd4445f830906b6 0x1c449b40e7821a 0x2404d88f701ce) (w 0x1c600b810d1022 0x13741e3813d0ddd 0x39e5e982168137 0x133411e84f7098d)) (q (w 0x2c8c4df85390b56 0x11f402d88c507da 0x21d443e88390256 0x137404d80e7078e) (w 0x4f62a5847281ff 0x4f445785ad01b9 0x26c07380ff06a2 0xa42a5867881cf))) (q (q (w 0xd14024831281ff 0x54e07f88891176 0x12a40a9830901f9 0x48c0a640fd81ce) (w 0x39c091c87d1072 0x1ae458f414d81fa 0x338c54885eb0366 0x152c35186250376)) (q (w 0x39445741538052 0x5660ef8153107a 0x10e459d8049115d 0x8bc05f823d0596) (w 0x5641a28215044e 0x39c0be814d02a6 0x12a4073802d01fa 0xb3c2ac8a60817f))))))) (q (q (q (q (q (q (w 0x1fec406847d06d6 0x1fdc01d809b1002 0x39e05f802902fa 0x39c016813d1569) (w 0xe2a05fc4a9017e 0x3f601480e783c2 0x1c401480bf01cd 0x6ec6874071802e)) (q (w 0x39e49d80290ada 0x6fc58581e10ead 0x10d421c8927093a 0x16c07388bd0092) (w 0x5c0be88f510a2 0x24ec014880f114a 0x236200bc10d00e2 0xf7c1f088c31962))) (q (q (w 0x16f43104071802e 0xdc03488ab03be 0x1ff408688e100e2 0xeec4684037802e) (w 0x2fc12581e1024a 0x1ff44498661006e 0x43400b88dd11c2 0x17cc2f6864c802f)) (q (w 0x10aa01bc47d1576 0x172c11e86590bca 0x217c119830501b2 0x170c10a822516ba) (w 0x293c46283ed0806 0x19c425483c7126e 0x1c647b801710a6 0x10ac52783ed01b1)))) (q (q (q (w 0x286403882d90bfe 0x12a4022885311ee 0x34b449b40718012 0x2fe1b9885311ee) (w 0x2435e800900e2 0xd6c12780a080e3 0x5c0228351117e 0x2405f800900e2)) (q (w 0x10e2022c0090d7a 0x8f43e28071860a 0x13741e3809b0ce2 0x1824333844c8143) (w 0x14241818241044a 0x28604d80290142 0x210c06e85ad109d 0x170c1be8b1e817f))) (q (q (w 0x15542ac81031432 0x37426e80290a86 0x15c40508671017e 0x2a3a05fc02909ba) (w 0x4ac44483ed18f6 0x20c5f4883910fa 0xa4021872a81b3 0x39e30188768087)) (q (w 0x20c05f80d90086 0xfcc5a4410d802e 0x49630086071072 0x13ec5d58baf0d91) (w 0x1ee44448b730596 0xeb20a6c5eb0cba 0x4940a682fd07e6 0xa408686070c02))))) (q (q (q (q (w 0x1143388083017e 0x12443b410d802e 0xaac24e83f30872 0x181c30080690093) (w 0x19c4041810d0c42 0x2fc1ac8017008a 0x1a600b80450106 0xb042ec851907d5)) (q (w 0xb434984dd01ba 0x2fa447a888b126a 0x11404180690132 0x230a034c0170952) (w 0x2fe1ef83e11456 0x6a034c12700d1 0x6e12082250c12 0x21f2022c1270089))) (q (q (w 0x14cc165861115ba 0x2fa42a580ff1072 0x27d2086c0a10052 0x21dc44483ed18f6) (w 0x10c43e812b1072 0x1a40228083021a 0x18040244125802e 0x19c408681250c0e)) (q (w 0x5c03480450106 0x181c30083ac8093 0x11402480fc821b 0xd6409e404980d2) (w 0x1a603480450092 0x1224081837d12ad 0x12a401680dd09ba 0x1a407ec0290ce2)))) (q (q (q (w 0x5c022804906a2 0x237432e842c802f 0x2fa443c404580a2 0x15f400040498012) (w 0x12400b835b063e 0x1140248359008a 0x12643c80088003 0x99c02480011a01)) (q (w 0xf72028c017008a 0x346410a822705f6 0x22ac28881af058e 0x5c09480090092) (w 0x402885130636 0x19f46064001808a 0x237444988e10cc2 0x14f42a840098012))) (q (q (w 0xd74004404586d2 0x1cc30f868080a3 0xf340ad82b902ee 0x5c0ec817d0a8e) (w 0x1024234841080d3 0x1924381823d0806 0x160c2a282d909a2 0x76403f806903e6)) (q (w 0x22fc47b847d06b6 0x400b893706a2 0x7ca034c00900a2 0xe0203fc28b05b2) (w 0xf1c14382250b7e 0x5cc0f3804500fe 0x1a415b8351117e 0x24000801700a2)))))) (q (q (q (q (q (w 0x122004c00906b2 0x14600480171a2a 0x400b81e306ba 0x340402883590012) (w 0x2400b82670092 0x41ac80508003 0x5c13488748003 0x4f426e802902f2)) (q (w 0x2600082610136 0xd6c43b83550cc9 0x4004809b0cca 0x32ac03d8b1e8013) (w 0x40c2e1837d0862 0x5e428c85430aaa 0x5c09e816b01ba 0x137400486710052))) (q (q (w 0xd4407e40498002 0x400480a10092 0x126096883a8013 0x8fc01683af10e9) (w 0x12a426684ed0936 0x1460008009002e 0x8fc18c80fb1b05 0x1a6635833f0602)) (q (w 0x144034802d0171 0x400480170952 0xe342dd859280a3 0x14415b816702f2) (w 0x1460008029002e 0x28fa034c3c10001 0x1804183807f8a86 0x133411f80690c0e)))) (q (q (q (w 0x152c0be8029002e 0x327a034c00100a2 0x17ac3508cb70c92 0x102423e82cb0c72) (w 0xa407f887d1072 0x1a4000854b0012 0x24254802d00a2 0x50418c40698002)) (q (w 0x152c00b8069067e 0xe32034c00100a2 0x1a415b81e7008a 0x400b80510a96) (w 0x2a442d486a2808b 0x11400080291782 0x12a401680e680a3 0x114000800900d3))) (q (q (w 0x2862d485708137 0x1cec04d81f90895 0x5c028824b056e 0x16cc59040518002) (w 0xd0415183e881ff 0x160c2f486490422 0x3fc2aa83070c02 0x35d40148435008a)) (q (w 0x5f403f84ed0936 0x1fe00b800100a2 0x1fc27384ff0815 0x5c276849b1aea) (w 0x1440be80010052 0x2dfc30383ac80ff 0x192207fc0290d4e 0x333c16241038c02))))) (q (q (q (q (w 0x19c21c84ff024b 0x49e014849d0a86 0x127c21786070359 0x34c401484c90396) (w 0x49e081817d024e 0x49c2ac836b0911 0x1fc04d84090206 0x14402280090002)) (q (w 0x10e41828124808b 0xa424e8543089a 0xa408640518ce2 0x26e1ac888880ff) (w 0x114338805101fd 0xb43e2410d8002 0x4341818305199e 0x402280090952))) (q (q (w 0x221403d887c821b 0x12a40b5809b005a 0x43428c8009002e 0x3f204dc0450002) (w 0x43404d855906ce 0x21da07ec001008a 0x26c32780fd049a 0x408685190ab2)) (q (w 0x64c04a83d88137 0x5ac2a585fd0ae6 0x240148017067a 0x204ac00100a2) (w 0x2404d809500d2 0x1fc0214009808a 0x4028867105fa 0x59c05081e08087)))) (q (q (q (w 0x1440218009071a 0x40148017008a 0x261ae89368003 0x1fdc43e8a2d1071) (w 0xb8413540179106 0x1004114828f001e 0x170c21984270f0e 0x2314444400f8002)) (q (w 0x10e3fb887d1072 0x11644185691119 0x92028c5f50671 0xa7c2e7888908a6) (w 0x114379858110fa 0x21d4266865d19c2 0x220c29387b910f2 0x9644686770002))) (q (q (w 0xc34201824713cd 0x16742b1845f09d2 0x1774341823701f2 0x16e4059839104ae) (w 0x229c42988f719c2 0xfc004835d123e 0x401282ed085a 0x1212022c66f0cba)) (q (w 0xa02034c0b906ba 0x159c12b409589b2 0x136a012c875004a 0x117c5f2854f0eca) (w 0x1142ce8237091e 0x2cc3418ce11756 0x214c17a839104ae 0xd7448f88a711ee)))))))) (q (q (q (q (q (q (q (w 0x94216803f0012 0x26034865d0002 0x444180511599 0x252012c3730cee) (w 0x238416584570166 0x23dc49b8853111a 0x2234429821b01c6 0x4012891f114e)) (q (w 0x15f430740098012 0x40048309004b 0x10a42ae8002808b 0xb84135800f000e) (w 0xa3c12f82e30792 0x419382230452 0x1462fa80c4800f 0x40228acd000e))) (q (q (w 0x92022c6770012 0x1112034c3090002 0x14404ac32708f6 0x1a45668c6d132e) (w 0x433b8045067e 0xfb452740458012 0x23dc11585c310a6 0x146000891f064e)) (q (w 0x229c02880650455 0x303a028c001123e 0x266c295858f09f2 0x16c431e8755080e) (w 0x18e430985f709b6 0x61417a80658c6e 0x214c115847d0596 0x144408863311ee)))) (q (q (q (w 0x247c3f488e1114e 0x13340048001008a 0x19dc5668024808b 0x17ac00483090002) (w 0x10fc17b4025808a 0x184c4298a4f0df2 0x11f414c86310c72 0x40411582f511ee)) (q (w 0x17ac26683b5081e 0x448f88e10fd2 0x18e4165885280a3 0x18cc11588f708fa) (w 0x247c45380511022 0x402285eb004a 0xf0c13b40258012 0x17c42fa86db113e))) (q (q (w 0x4fc003817b084a 0x19dc02387d91ade 0x2aec2f580490cba 0x40f784850a4e) (w 0x265c1b08094800f 0x17ac003833f18da 0x7bc24285271576 0x1e0048001004a)) (q (w 0x26636873d0631 0x33f2012c1170285 0x5a2022c0010216 0x2b6c0ea88af08fa) (w 0x10dc19381b5018a 0x752023c0450002 0x11e023837706da 0x11c028c1b5117d))))) (q (q (q (q (w 0x1e0008007086e 0x1912023c1bd08b9 0x173402c8483087a 0x233434986bb08ba) (w 0x267a034c0010faa 0x10440b483ed18f6 0x25623e80a30e02 0x159c04a802d00d1)) (q (w 0x1a9c28c8a290b32 0x11f40598849030a 0x246c1da802911da 0x1a6000889d01f6) (w 0x220c034802d09b9 0x173459640698002 0x1a9c54482c90ab6 0x100c0c283f107de))) (q (q (w 0x20e409582f50202 0x1fdc43e80170086 0xa443c87b91112 0x83431a88008137) (w 0x1b1c14780ef0576 0xfb43c384bb0072 0x129400089590b86 0x138a050c0dd0a32)) (q (w 0x128c2b1843901a2 0x20043ff880d18c2 0x85411281f51406 0x19bc06e85190142) (w 0x6742d388008143 0x12ec01c848f01de 0xe628c84a50966 0x3d41f7866908ad)))) (q (q (q (w 0x200440687f30972 0x1454501899f0b9a 0xe41f685c3042a 0x1464211855b094a) (w 0xbac05083710d4e 0x2e9c04d803f12b2 0x1a41da80290cde 0xe600380010cba)) (q (w 0x3bc0808b3f0a39 0x249407581850156 0x12409f87d91ade 0x1a407d80390172) (w 0x191201cc0070cba 0x1c041f782990c2a 0x34b44628a4f0736 0x224c266889708fa))) (q (q (w 0x26e41d80ef167e 0xbd404d8349113d 0x1fe443a88a301de 0xa434980390f7a) (w 0x92201cc00700d2 0x16ac0fa87c5018e 0x16d41f683f10b86 0x3ec06e85190a62)) (q (w 0x22240c287b910f2 0x26c16580648137 0x20e417a847d030a 0x21e43dc888910fa) (w 0x9416d406581f6 0x1b1c01883cb079e 0x170c3c384510802 0xa435186a70002)))))) (q (q (q (q (q (w 0x267c07a8248804b 0x23640948025042a 0x146429884a5109e 0x26e1ac80290d4e) (w 0x54050c27f030d 0x10e427480d50b8a 0x128c08985630147 0x210c3ce8b4918c2)) (q (w 0x9240fa82250cde 0x3d40ec84230ab6 0x1294298899f01e6 0x9428c821504b6) (w 0xd6404d812901ba 0x4a40348065007e 0xb5c61d85c2807f 0x25422e83ed00b2))) (q (q (w 0x14c447783790b6a 0x24940c286a70a32 0xfc05c80490fb2 0x1a41da802901f6) (w 0x11e4012403f8cba 0x11f433785c307da 0x128c08980a280cb 0x30d204ac66f0696)) (q (w 0x18dc4f680590882 0xb2c11982530c72 0x158c2b7809508ae 0x108c2ad8c6116d6) (w 0x1adc0ec86a70a32 0x225c23e8065042a 0x224c17a80290cde 0x32a032c8a30f7a)))) (q (q (q (w 0x146403d82030f86 0x227c2b58bd90d4e 0x21d445182f500ca 0xfc3de88931076) (w 0x1c03480290072 0x48c3fb40398cba 0x222201fc4dd1112 0x19626e85eb019e)) (q (w 0x196032835909b9 0x9f420286130f8d 0x1c032803880d3 0x28a41f580468073) (w 0xa4353851911da 0x11e00088490faa 0x1ac16584fb0d91 0x17ac303860109ba))) (q (q (w 0x21240c28101008e 0x446687d5100e 0x11bc363404781f6 0x1a8c00083270446) (w 0x17dc36440658052 0xbd42e685a30de2 0x2c7c0c282cb072e 0x26e08088430f96)) (q (w 0x28e25d813105a1 0x170c10a8a8f0e79 0x1a8c51480a307da 0x28e01486a70a32) (w 0xecc211855b0135 0x336403280a30f96 0x244353851904b6 0xa433784e70002))))) (q (q (q (q (w 0x61416585da8137 0x28e42187cb1186 0x1054514813104dd 0x16bc380883f0da2) (w 0x18c414c82cb0c26 0x28c23e803d0c72 0x26c2f584dd0462 0x3ec337803b0202)) (q (w 0xed40008091008e 0x173417b88ee807b 0x1464211855b1956 0x20204dc7d9081e) (w 0xbd404d80dd14c2 0x35bc0248101030a 0x11c01e813f0fb2 0xed4014865d01f6))) (q (q (w 0x19201ec0010122 0x39444b404789ba 0x20ec33784e71b06 0x392024c0010122) (w 0x1d445ec806902be 0x12444f856b0cc6 0x1ef444987f905ea 0x197401e883b113a)) (q (w 0x404883090052 0xf60038039008e 0x12f2024c33f0725 0x2b7467086110466) (w 0x524162866f0f22 0x3ec3d38997053a 0xb2c0248821132e 0xcfc63689970012)))) (q (q (q (w 0xe40488047007a 0x1b22004c0070002 0x76c0c284fb0a62 0x20f42f585a90a32) (w 0x1a8c35288ab0f82 0xf9c5e081a908e6 0x2400384370052 0x400481570002)) (q (w 0x10344df82f6800f 0x4ac00b80430fee 0x1ee443c80011106 0x2643e88891072) (w 0x2b7415a82a10641 0x70c11c82c30e3a 0x279c4cd805308ba 0xcd404481c28073))) (q (q (w 0x101c3ad87550e46 0x4a41b1803d8072 0x179c2cc81810012 0x133443e8a2908fa) (w 0x1ee443c8061076a 0x444188390a4e 0x278437540099112 0x187404480050542)) (q (w 0x1be43cc872715ba 0x316c1f7863d09b6 0x2a34101802710fa 0x242f388851412) (w 0x1ee443c80611112 0x444188390a4e 0x147c2594005911a 0x19ec23b864309b6))))))) (q (q (q (q (q (q (w 0x179c3578acd18ca 0x1444485f50e5e 0x223443c88390a4e 0x14e2002c0011106) (w 0x16c4628b23137e 0x46a0400988fa 0x1c1ae80048087 0xe3c0428c0e80a7)) (q (w 0x81431840658b0a 0x174c32540698906 0x20603486450ba2 0x177403285b50956) (w 0x11f447087e905d6 0x247c292851b126e 0x19404040858002 0x149404284910bba))) (q (q (w 0x23843f482eb0a36 0x24dc23e8001123e 0x101c392857880cb 0x2401e8039083e) (w 0x19142e78adc8073 0x177436a806905ae 0x62c546856507de 0x16642c280390922)) (q (w 0xbac1da80651452 0x448f88e10fd2 0x28a201ec93708fa 0x14a45cc817f0d12) (w 0x24dc23e803d05be 0xf6000891f0fd2 0x8e4032c5ef1ab9 0x115c02e87730b46)))) (q (q (q (w 0x3d449b847d0596 0x86c071899f1406 0x238442988f7007a 0xbac029891f0fd2) (w 0x40308007000a 0x229c1ae8874800b 0x108c5964005800a 0x338c01481bb0d4a)) (q (w 0x15ec2cc403d8052 0xb2c43e847d15ba 0x4f4014817d1072 0x152c01e85291112) (w 0x1c00280011106 0xa40dd8500807b 0xf41b880538a96 0x1c002813d02fa))) (q (q (w 0xf62628874800b 0x19f43a7845307ed 0x29cc2418021091a 0x26fc1f680090762) (w 0x24402d8a4f1646 0x2124476828d100e 0x8600087d5123e 0xefc1fe85870021)) (q (w 0x8a400782cd0796 0x42f583b10446 0xc043af805d864e 0x24412f862903f2) (w 0x9c09740698002 0x293c539810501be 0x23dc408800900b6 0x1a4470863310a6))))) (q (q (q (q (w 0x8433080010122 0x8600080c48013 0x31b44cb847f0631 0x2064088027867e) (w 0x841b0885302ea 0x1a2004c17d0012 0x20ec45188970e5e 0x4004889d114e)) (q (w 0x2c7a004c005000e 0x862118b4908da 0x13940d9834d06f1 0x48401d8ba70c16) (w 0x162416283a50092 0x19c283850509fe 0x17ac28c802102c6 0x1a8c35281bb19c6))) (q (q (w 0x4f42a5809102aa 0x400280090052 0x114002c00702fa 0x861d580388013) (w 0x28a42cc86490b0a 0x137406e85190abe 0x20f43e088ab1122 0x41f388af08fa)) (q (w 0x8e407a80648073 0x267c07185a30c72 0x86c0ed84570ee6 0xf9c457847d0072) (w 0x22440308437107a 0x42c43b87c11156 0x281c4c640398002 0x3cc1b884dd133e)))) (q (q (q (w 0x21dc44880090072 0x1421b80070216 0x3dc1f340098002 0x415383570073) (w 0x214a01dc00503aa 0xec633836f0072 0x30201cc001000a 0x100414782e3001a)) (q (w 0x1bbc06e822308a2 0xee00084dd064e 0x166432481810041 0x298428c855f1452) (w 0x22bc23e86390bd6 0x22ec41e803b03b6 0xe401488ab0f82 0x198400380050012))) (q (q (w 0xe4004803b06a6 0xd4c4484007800a 0x24002803b000e 0x1b9c12e40078072) (w 0x6dc01585a301c2 0xf9c0ed8a29034e 0x22ac3e0883d115e 0xec00084370a52)) (q (w 0x8601d836b0cc2 0xec010836b1121 0xe40048005000e 0x144458d25000b) (w 0x26692888a800f 0x16c56688c70761 0x24d447a867d08fa 0x2144000891d0d32)))))) (q (q (q (q (q (w 0x214400383fb000a 0x1f7a003c0051276 0x28a409a821f0432 0x203c03a805b196a) (w 0xbac58a891d11ba 0x26840ec80948043 0x31842b1865101ba 0x249c0108025042a)) (q (w 0x23d41c88683136a 0x137406e88510a32 0x26449a88a5123a 0x4002888b000e) (w 0x19bc25084388043 0x222c1ac80208073 0x2c1405e4021800a 0x249c33784e71282))) (q (q (w 0x23d423e805b01f6 0x11c40788510596 0x26449a80210962 0x1c0148005114a) (w 0x5f40298b628043 0x1444580070042 0x22f43c7813c808b 0x214402280f306ce)) (q (w 0x448e888b05d6 0x840038005114a 0x1a940dd89a0808b 0xea024c0290a96) (w 0x1402488bd06a6 0x1260228021000e 0x210400f809311e9 0x141c074806709fe)))) (q (q (q (w 0x1a8c352880f1616 0x237409e854b0962 0x5f40148001123a 0x196283816280a7) (w 0x14c45e81b9033d 0x114024852910a2 0x247445280070042 0x21da002c001000a)) (q (w 0x106c4444007878a 0x444187b910f2 0x1443a88390fee 0xfc43554021911a) (w 0xfc406486e8808b 0xf94210846b0026 0x2e441f182370a9e 0xe442dc8ce10b3a))) (q (q (w 0x1ee443c8889173a 0x4a400088830cee 0x223443e88390042 0x1ba009c06110ea) (w 0xb5c01980b50be6 0x12340e380590902 0x4a010c6f50e3e 0x2c3411d40438086)) (q (w 0x267c5d8821f092a 0x16745c8823708be 0x1a0c2dc8ce104ae 0xbac49b81850722) (w 0xd7442988e10fd2 0x1403080130086 0x247a021c0130c7e 0xccc0a2404986e6))))) (q (q (q (q (w 0x60c0c680f90212 0x1342c2839909f2 0xb2c22b828109b2 0x23dc4708265126e) (w 0x214c10d80e31022 0x214c175821b1406 0x10c0248373114e 0x4e00080050026)) (q (w 0x421b81b510ed 0x165a009c0131a02 0x2cb42c18043894e 0x1504261826d0932) (w 0xb6c30f86b48093 0x9940b9852d095a 0x14e0b68552809b 0x5cc0248059809a))) (q (q (w 0x4dc1b0800504ca 0x1542024c013111a 0x1361328173009a 0x160c2a282d90085) (w 0x1641ae82928087 0x1413281730086 0x340402480130d52 0xd8c44640138092)) (q (w 0x4c1ad80130093 0xec45c98aba8027 0x10dc048828d04ca 0x95419840598002) (w 0x1e1c20b828f08ea 0xc9c02c83ed0b76 0x16c04888cd0cee 0x4146880711da)))) (q (q (q (w 0x14dc02084fc80b3 0x162c35782e70876 0x61402c82cb0bea 0x21241468091100e) (w 0xc2400088cd0426 0x7fa020c6770cba 0x294031846b07e2 0x19dc19687f30722)) (q (w 0x2e744218361107e 0x53c12c40598cee 0x88c147801504aa 0x146455d85eb00cf) (w 0x4193832d0006 0x1641b0867704ca 0x16602080010122 0x22bc01087650119))) (q (q (w 0x8dc5c8834f0536 0x16e42c0801f0b3a 0xc043eb839119c2 0x4a4171862905d2) (w 0x22ac3e081850886 0x197419381b50122 0x16415380410cee 0x7e0008013000a)) (q (w 0x14009805903a1 0x7dc156401f803e 0xfb407684610576 0x17b413a82230452) (w 0x146455d85eb0762 0x20ec3de83270006 0x19dc000889d173a 0x2b8c0438bde8043))))))))) (q (q (q (q (q (q (q (w 0x18f43b4873100aa 0x148430b869b0842 0x162c35782e70afe 0x228c5ce80210596) (w 0xed413282f10a06 0x444e86770612 0x55c41d88930f7a 0x4c0028001003e)) (q (w 0x1834227401f86c6 0x37c0458519159e 0xc2404888f700b6 0x247c34688e10fd2) (w 0xca010c2650002 0xba4227823b04e6 0x197447b8a8f062e 0x168c1cb88e10fd2))) (q (q (w 0xce00080910596 0xcc10a8b3b11ed 0x214c01080910596 0x86000868d114e) (w 0x11d40fb862d0ded 0x27bc08e80450342 0x101c5f188f700b6 0x16bc3ad8783009e)) (q (w 0x2440c28b410c32 0x1974346802101d2 0x448f88e10fd2 0x14401388a710a6) (w 0x14000801f123e 0x1e4345401f8026 0x86387879d0cfa 0xc28c867d0d2d)))) (q (q (q (w 0x4048805d0042 0x1c3c0b9819504ca 0x17541b1836105c6 0x860028013003e) (w 0xa22013c3610cfd 0x130c0b08011013e 0x1e431d80150a82 0xb8c0e480338152)) (q (w 0x9c1b083270e1e 0x4c002801f0042 0xfc4306402186c6 0x133406f84170e02) (w 0x11c427a805b023a 0xa4c2a9804d11ee 0x23843f4830904ca 0x107414281730086))) (q (q (w 0x244319868d0bba 0x214c3308001123e 0x229c0028013003e 0x1c5412840278042) (w 0x11413886cd06f6 0x16c06d81a30e02 0x5445a088f7142a 0x10742ee802701d2)) (q (w 0x5cc319868d05e6 0x23843f4891f076a 0x7c42986610002 0x8445380050026) (w 0x18a401982fe804f 0xe9c1aa83270e1e 0x4c0028027117e 0x172a013c0010042))))) (q (q (q (q (w 0xf5c20182970ac2 0x29c240861f023a 0x944119841d0d9a 0x99447b805b01be) (w 0x5cc16588e102fa 0x229c48f8661072e 0xce000809110a6 0xcc074809311ed)) (q (w 0x24448f88e1072e 0x20445388530002 0xcc1a988be8067 0x4c00f8021004e) (w 0x59c2394013800a 0x6a41ad8876803f 0x69400f843707ce 0xa434740218002))) (q (q (w 0x220a019c167004f 0xd7c019402d805a 0x1400980210083 0xf9c0d4814a808b) (w 0x4c0108045086e 0xc1a010c001000a 0xa42c4858706d2 0xc1a022c1e102fa)) (q (w 0x8cc4428597073a 0xc8c19080a7020e 0xa4022837b0c3e 0x1ee443c81e102fa) (w 0x13641c85dd05e6 0x132027c02903d1 0xf4c015868d0b46 0x20e443e82cb05e6)))) (q (q (q (w 0x444183bd10f2 0xcc09e80610d26 0x11430f80a706f6 0xca015c1e1009e) (w 0xf4015813d06e2 0x14009802103c2 0x1a8429f84188057 0x5f401484dd0086)) (q (w 0x784013403d83c2 0xf40738371000a 0x1400980210056 0x9e02080468043) (w 0xe2401881450885 0x62406e84010a92 0x419386ef023e 0x14fc0f8402b8052))) (q (q (w 0xb2c1c8802909f6 0xd7c23386a68063 0x2e4401580310b52 0x61445785b901f2) (w 0x55c45587c1107a 0x2c4014865d0352 0x840138001086e 0x66a015c0050026)) (q (w 0xda435085910c22 0x2cac0f080290a7e 0xc60f0804f107a 0xf60f0822d0205) (w 0x1a1401e83530061 0x9c015817d03c2 0x400980210162 0x860048013800a)))))) (q (q (q (q (q (w 0x12ea013c5351575 0xc9c007402b81d2 0x5dc03c8234801f 0x1413285410c52) (w 0x4c2fc80210132 0x3c2f580268063 0x24ec04c85f90062 0x4c0108001123a)) (q (w 0xc9c6208066801f 0x449d8677114a 0x2640028265001e 0xaa013c0210026) (w 0x9c2e1853507da 0x3c2fc83271882 0x448e893b101e 0x9ea007c0130042))) (q (q (w 0x24ec010800f06c2 0x2c2c351400f8026 0x9e0b3802904f2 0x4c0028099001e) (w 0xe8c1078244801f 0x160c2cb85870a76 0xae26181dd15da 0x154c30f80bb02ed)) (q (w 0x151c1b485410b12 0x14a018c26502e6 0x14007826502e6 0x13d40b6854c8083) (w 0x5cc000804109e2 0xac002800f04ca 0x5cc0be80010062 0xd8c0098005001e)))) (q (q (q (w 0x9ea015c0131276 0x4c010802b0bf2 0x84157893a8043 0xd6444540218026) (w 0xc601e8aec8057 0x158424581d30aa5 0xda42c48591129a 0x13c014817d0a7e)) (q (w 0x17c407803103c2 0x7840278027117a 0x4c48e800f0042 0x220a002c001000a) (w 0xdc19c400f9a82 0x1fdc41c887d02f6 0xd74000852704b6 0x18c01188528027))) (q (q (w 0xbb45d7830d126e 0x2384446881101de 0x3a009c0130fd2 0x3e32e80130002) (w 0x105c156862f03ed 0xe6c0474013887a 0x192c16b8493095e 0x1c640fd81fd03ee)) (q (w 0xe54380402180b6 0x47435886b30aea 0x2cec317862b05ae 0x222403180130042) (w 0x2b3c596843d0b9a 0x130c55d836119b2 0x16c00185190a82 0x1fdc43e86771072))))) (q (q (q (q (w 0x220c43c87b9111a 0x4e132865d0002 0x2ef466d851900d9 0x87c10c839b026a) (w 0xbb4429805b1406 0x247c34688f701de 0xc6c132801306ba 0x33f40078001000a)) (q (w 0x4e2007c0010412 0x1bf444440138002 0x12c08781f70e1a 0x27bc1cd819901c2) (w 0x20e40c78acf00b6 0x21e43dc87f710fa 0x4c000853506ea 0x3c00286270636))) (q (q (w 0x2cb42618002801f 0xe13280011072 0x17b417b82c31789 0x28a40d5867d159a) (w 0x1ee443c83b51112 0x4441852700b6 0x5cc2c380028027 0x21f441c8013019a)) (q (w 0x3c1ae83a10fee 0x2fb2001c363000a 0x87c10c808b177a 0x3bc18d82ed061a) (w 0x4d41cd891f1022 0x23dc50a81a300b6 0x214c000891f01de 0xc0028811111a)))) (q (q (q (w 0x3e1c287f28007 0x1c4d5807d19f9 0xe0008003086e 0x22242be872f063d) (w 0x223400180051072 0x13bc0a3400790fa 0xe2431d40138232 0x46c08a83030f8a)) (q (w 0xb840d882db068e 0xc7c0ec833d0ce2 0xdec28b80ac8043 0x21e4031802107a2) (w 0x220c32e8b9d0f72 0x4c44286770002 0x22241b0833d03b2 0xc002888d000e))) (q (q (w 0xd642be831e800f 0x4e0038003000a 0x10241bd832b1551 0x6c408c83d10d06) (w 0xd7432080af016e 0x19c432e80070026 0xc0ec8005067a 0x15dc2e3802e800f)) (q (w 0x79408a865509e6 0xf440d882db068e 0x76419e86710002 0xd84009c0050742) (w 0x860018007111a 0x840098373015d 0x4e0018005000e 0xe84009817307a9))))))) (q (q (q (q (q (q (w 0xc19e81d9000e 0xd6c0244003800a 0x340402b40038006 0x17541d340038006) (w 0xc002800117d2 0xe00280031a2a 0x1ac52781f512fd 0x23b4424891b0f92)) (q (w 0x1f141548ab8800f 0x4ac07784ba8027 0x7d4008895707da 0x282003c0070026) (w 0x2e543e980150b8e 0x10e44ab80d301ae 0x3418280190802 0x108c23986710002))) (q (q (w 0x6a006c0dd0ab6 0x156c00680070606 0x406e85190846 0x246a003c0330106) (w 0x220c47688491a5a 0x4e1ac88388023 0x2d7417782bd19a5 0x38c2fd8a031676)) (q (w 0x66077821b16f2 0x23ca00dc03f01b1 0x642f0839707e2 0x2fc00d80ef0436) (w 0x20c18d80110026 0x1400380010066 0x17245ca40078006 0xde455b84e10cae)))) (q (q (q (w 0x3e42cd89670ac6 0x6cc5d385190266 0x4f400f847301ba 0x1400086710106) (w 0xdc400b40198006 0x9440fb8710802f 0xb2c02d839b00c6 0xdc45a083bd10fa)) (q (w 0x40c780170026 0x341429480108027 0x13c1ad8b2c8023 0x17f42b18011019a) (w 0x4c1d0854b0b0e 0xc6c003818f0032 0xc04180010052 0x17342d24007800a))) (q (q (w 0x293c28c855f07de 0x13740d286a7001e 0x10dc3e088ab0052 0x143c41e40118002) (w 0x418583e70022 0xd6c00280030106 0xc16e800710ee 0x9448b40078002)) (q (w 0x246c35d807b0696 0x1374019800111da 0x1002008c0dd0a32 0x942e184f30706) (w 0x1374002833d0002 0x12e4110800a8027 0x1e7400e8bab175e 0x4c11281f50e92))))) (q (q (q (q (w 0x14642ad801104b6 0xed409480dd001a 0x7641ed865d0066 0x140038003067a) (w 0x1d5403d84068017 0x1a7426d85191336 0x18e430985f714c2 0x11f45d58baf0c6e)) (q (w 0x222443e82cb05ea 0xa443c87b91072 0x2c01683590cba 0x401981d907b6) (w 0xc0028007067a 0x325c2e484588017 0x4ec0fa85630f8a 0x221408c80250b32))) (q (q (w 0x222443e847d00f6 0x137400f833d0ce2 0xd6c06e8519027a 0x1c001800b06be) (w 0x35c038400b800a 0x274039801502c2 0x16642b1802f0752 0x98c0eb88af08fa)) (q (w 0x157c21185830bd2 0x1a9c5e08bdd0a32 0x19c40d2810b0d46 0x2c00280070052) (w 0x1e00184dd0002 0x1c1ad835510ed 0xd6407340078016 0x10ba003c0070016)))) (q (q (q (w 0x2e68c82b30222 0xec0ed80f101c9 0x2e6a008c0010122 0xe40cd82510812) (w 0x69407f86a703b6 0x16c048801108ce 0x3454041800f0616 0x2fa401482fd0ce2)) (q (w 0x2d9404140118002 0x25cc2174015886e 0x139c27940178622 0x5468c800b085e) (w 0xa4395848f0022 0x19c4001800717d2 0x170a005c001000a 0x148c10a8c350336))) (q (q (w 0xe6c5a084b5151e 0x12dc1f683ef0dde 0x13d4061401581d2 0x1a8403f80390a1a) (w 0x540f0804f05fa 0xc2c03e88ab0f82 0xef43388083001e 0x1cac24780110612)) (q (w 0x145f484370052 0x2c00180070002 0x160c29d82be8033 0x6428c83651412) (w 0x22ac3e0801503c2 0x3c185807d01d2 0x123c5f484370106 0xef400880290e56)))))) (q (q (q (w 0xc00583090002 0x5a005c005000e 0xbf4395800b0676 0x140018029000e) (w 0x255a003c0090007 0x14006834b142e 0x2684000891d0a32 0x1d4003800301ba)) (q (w 0x2cf400080031116 0x2144000891d101e 0xd2c00940098006 0x7644d0855b001a) (w 0x2e06e8003000a 0xb6c01284f30229 0x401a81f5079e 0x1419e847309ba))) (q (q (w 0x10a403b8290801b 0x10e404b81b100ca 0x2c0068ca70a16 0x19c400080dd0012) (w 0x1c26e8003000a 0x26001888b16c6 0x222c004801f16c5 0xaa003c0070006)) (q (w 0x2fa4003c0070006 0x344c4074009800a 0x247400488bd00be 0x1c17e80010006) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h30 h44 h58 h64 h74 h84 h93 h94 h100 h116 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3948 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),(R Z1760 u100 100),(R u114 Z2784 114)⟩,⟨⟨(R Z295 u69 69),Z4024,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1114,Z2030,(R u57 Z3117 57)⟩,⟨⟨Z499,Z4117,Z499,Z499⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3390⟩,⟨(R u7 Z714 7),(R u29 Z1556 29),Z2418,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z889 u50 50),(R u37 (R Z1888 u5 5) 37),(R u115 Z2845 115)⟩,⟨⟨(R u71 Z331 71),Z4043,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨⟨Z540,Z4139,Z540,Z540⟩,(R (R Z1363 u28 28) u155 155),Z2335,Z3472⟩,⟨Z754,Z1586,Z2462,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3986 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u115 Z958 115),(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1187,Z2154,Z3258⟩,⟨Z592,(R (R Z1442 u84 84) u124 124),Z2359,Z3601⟩,⟨Z778,Z1638,(R u114 Z2586 114),Z3909⟩⟩,⟨⟨⟨Z178,(R Z4005 u100 100),Z178,Z178⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R u57 Z3003 57)⟩,⟨⟨Z447,Z4099,Z447,Z447⟩,Z1210,Z2218,Z3319⟩,⟨(R (R Z651 u69 69) u93 93),(R u30 (R u29 Z1509 29) 30),Z2380,Z3665⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),(R Z3931 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),(R Z1813 u100 100),(R u114 Z2797 114)⟩,⟨⟨(R u7 Z305 7),(R Z4030 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1123 u94 94),Z2052,(R u121 Z3132 121)⟩,⟨⟨Z512,(R Z4125 u120 120),Z512,Z512⟩,Z1288,(R u101 Z2310 101),Z3424⟩,⟨(R u7 Z723 7),Z1562,Z2430,Z3771⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,(R u101 Z1892 101),Z2862⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1163 71),Z2117,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z546,Z4145,Z546,Z546⟩,Z1372,Z2342,Z3495⟩,⟨Z764,Z1598,Z2480,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3990 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z389 1),Z4083,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1194,(R (R Z2168 u74 74) u122 122),Z3262⟩,⟨(R Z596 u74 74),(R u30 (R u29 Z1448 29) 30),Z2366,Z3613⟩,⟨Z782,Z1649,(R u116 (R u115 Z2630 115) 116),Z3914⟩⟩,⟨⟨⟨Z263,Z4009,Z263,Z263⟩,(R (R Z1073 u69 69) u93 93),(R u101 (R u71 Z1988 71) 101),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z453,(R Z4103 u100 100),Z453,Z453⟩,Z1235,Z2222,Z3323⟩,⟨(R u30 Z671 30),(R u30 Z1513 30),Z2386,Z3689⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),(R Z2748 u113 113),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z854 65),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2806⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4035,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1128 u94 94),(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨⟨Z522,Z4129,Z522,Z522⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2317 101),Z3441⟩,⟨(R u71 Z739 71),(R u29 Z1566 29),Z2437,Z3814⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3977 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z911 u84 84),(R u101 Z1899 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),Z4068,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),Z2135,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,Z1390,Z2346,Z3505⟩,⟨Z770,(R Z1603 u93 93),Z2485,(R Z3899 u84 84)⟩⟩,⟨⟨⟨Z156,(R (R Z3996 u84 84) u124 124),Z156,Z156⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z427 65),Z4087,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1198,(R (R Z2191 u44 44) u171 171),Z3300⟩,⟨(R u29 Z605 29),(R u30 (R u29 Z1501 29) 30),Z2370,Z3641⟩,⟨Z790,(R Z1653 u94 94),(R u37 Z2706 37),Z3919⟩⟩,⟨⟨⟨Z284,Z4015,Z284,Z284⟩,(R u30 Z1081 30),Z2011,(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z458,(R Z4107 u100 100),Z458,Z458⟩,(R u57 Z1245 57),Z2262,Z3328⟩,⟨(R (R Z701 u74 74) u94 94),(R u30 Z1517 30),Z2394,Z3742⟩,⟨Z809,Z1727,Z2762,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,Z866,(R u37 Z1875 37),Z2821⟩,⟨⟨(R u71 Z322 71),Z4039,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z3186⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2329,Z3449⟩,⟨(R u71 Z746 71),Z1572,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3981 u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,Z922,(R u37 Z1906 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),Z4072,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1177,(R (R Z2142 u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4164 u120 120),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1421,Z2353,Z3545⟩,⟨Z774,(R u30 Z1609 30),(R (R Z2511 u50 50) u51 51),Z3903⟩⟩,⟨⟨⟨Z160,Z4000,Z160,Z160⟩,(R u29 Z1032 29),(R u101 Z1940 101),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z436 u74 74),(R Z4095 u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1202,Z2198,(R (R Z3315 u120 120) u124 124)⟩,⟨Z626,(R u30 (R u29 Z1505 29) 30),Z2374,Z3649⟩,⟨Z796,Z1657,(R u37 Z2714 37),Z3923⟩⟩,⟨⟨⟨Z290,Z4020,Z290,Z290⟩,(R u30 Z1094 30),Z2026,(R u57 Z3110 57)⟩,⟨⟨Z493,(R Z4113 u100 100),Z493,Z493⟩,(R u57 (R u29 Z1253 29) 57),(R (R Z2275 u100 100) u124 124),Z3384⟩,⟨Z705,(R u30 Z1526 30),Z2408,Z3750⟩,⟨(R u1 Z817 1),(R u114 Z1755 114),Z2773,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3949,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z830 1),Z1765,(R u114 Z2786 114)⟩,⟨⟨(R Z296 u69 69),Z4025,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1115,Z2031,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z500,Z4118,Z500,Z500⟩,(R u121 Z1276 121),(R Z2299 u173 173),Z3415⟩,⟨(R u7 Z716 7),(R u29 Z1557 29),Z2420,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3968 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z895,(R u101 Z1889 101),Z2847⟩,⟨⟨(R u71 Z332 71),(R Z4046 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1151 u151 151),(R u121 Z2106 121),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z541,Z4140,Z541,Z541⟩,(R (R Z1364 u28 28) u155 155),Z2336,Z3475⟩,⟨Z758,Z1588,Z2467,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3987 u84 84) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u115 Z961 115),(R u37 Z1912 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),(R Z4079 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1189,(R Z2164 u122 122),Z3259⟩,⟨(R Z593 u74 74),(R (R Z1444 u84 84) u124 124),Z2361,Z3603⟩,⟨Z779,Z1639,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3910⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4006,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1053,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨⟨Z450,Z4100,Z450,Z450⟩,Z1222,Z2219,Z3320⟩,⟨Z652,(R u30 (R u29 Z1510 29) 30),Z2382,Z3666⟩,⟨Z801,(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101),(R Z3932 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z845 65),Z1819,(R u114 Z2798 114)⟩,⟨⟨(R u7 Z311 7),(R Z4031 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1124 u94 94),(R (R Z2060 u100 100) u120 120),(R u121 Z3136 121)⟩,⟨⟨Z514,(R Z4126 u124 124),Z514,Z514⟩,(R u30 Z1305 30),(R u101 Z2311 101),Z3425⟩,⟨(R u7 Z725 7),Z1563,Z2432,Z3773⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3972,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u114 Z908 114),(R u101 Z1895 101),Z2863⟩,⟨⟨(R u7 Z340 7),Z4065,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2122,Z3211⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,Z1384,Z2343,Z3496⟩,⟨Z765,(R Z1600 u93 93),Z2482,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3991 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u1 Z398 1),Z4084,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1195,(R (R Z2169 u74 74) u122 122),Z3263⟩,⟨Z597,(R u30 (R u29 Z1449 29) 30),Z2367,Z3632⟩,⟨Z785,Z1650,(R u115 (R Z2646 u113 113) 115),(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z264,Z4010,Z264,Z264⟩,(R (R Z1075 u69 69) u93 93),(R u101 (R u71 Z1997 71) 101),(R u121 Z3037 121)⟩,⟨⟨Z454,(R Z4104 u100 100),Z454,Z454⟩,(R u57 Z1239 57),Z2250,Z3324⟩,⟨Z687,(R u30 Z1514 30),Z2388,Z3690⟩,⟨Z806,(R u101 (R u65 Z1703 65) 101),Z2753,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z859 u113 113),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2808⟩,⟨⟨(R u71 Z319 71),Z4036,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,(R u57 Z2070 57),Z3158⟩,⟨⟨Z523,Z4130,Z523,Z523⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u101 Z2320 101),Z3443⟩,⟨(R u71 Z740 71),(R u29 Z1568 29),Z2439,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u101 Z1901 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z344 7),Z4069,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4152,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1391,Z2347,Z3519⟩,⟨Z771,(R Z1605 u93 93),Z2486,(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z157,(R Z3997 u84 84),Z157,Z157⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z428 65),Z4088,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1199,(R (R Z2193 u44 44) u171 171),Z3306⟩,⟨(R u29 Z609 29),(R u30 (R u29 Z1502 29) 30),Z2371,Z3644⟩,⟨Z791,(R Z1654 u94 94),(R u37 Z2708 37),Z3920⟩⟩,⟨⟨⟨Z287,Z4016,Z287,Z287⟩,Z1083,Z2022,(R u121 Z3041 121)⟩,⟨⟨Z459,(R (R Z4110 u100 100) u120 120),Z459,Z459⟩,(R u57 (R u29 Z1248 29) 57),(R (R Z2270 u100 100) u124 124),Z3351⟩,⟨(R Z702 u94 94),(R u30 Z1518 30),Z2398,Z3743⟩,⟨Z810,Z1730,Z2767,(R Z3940 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3963,(R u65 Z33 65),(R u65 Z33 65)⟩,Z875,(R u37 Z1876 37),(R Z2829 u51 51)⟩,⟨⟨(R u71 Z327 71),Z4040,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1145 7),(R u121 Z2093 121),Z3187⟩,⟨⟨Z531,(R Z4136 u120 120),Z531,Z531⟩,Z1341,Z2330,Z3469⟩,⟨(R u71 Z748 71),Z1578,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩⟩,⟨⟨⟨Z88,(R Z3982 u84 84),Z88,Z88⟩,(R Z940 u51 51),(R u37 Z1907 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z364 71),(R Z4075 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3237 u191 191)⟩,⟨⟨Z579,(R Z4165 u124 124),Z579,Z579⟩,Z1423,Z2354,Z3550⟩,⟨Z775,(R u30 Z1620 30),(R u116 (R u114 Z2579 114) 116),Z3904⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,(R u29 Z1034 29),(R u101 Z1941 101),Z2999⟩,⟨⟨Z441,(R Z4096 u120 120),Z441,Z441⟩,Z1203,Z2201,(R (R Z3316 u120 120) u124 124)⟩,⟨Z629,(R u30 (R u29 Z1506 29) 30),Z2375,Z3651⟩,⟨Z797,(R Z1658 u94 94),(R u37 Z2716 37),Z3924⟩⟩,⟨⟨⟨Z291,Z4021,Z291,Z291⟩,(R Z1099 u150 150),Z2027,(R u57 Z3111 57)⟩,⟨⟨Z494,Z4114,Z494,Z494⟩,(R u57 (R u29 Z1254 29) 57),Z2276,Z3385⟩,⟨(R u7 Z707 7),Z1553,Z2409,Z3752⟩,⟨(R u1 Z819 1),Z1756,(R Z2775 u50 50),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3950,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z833 u145 145),(R Z1788 u51 51),Z2788⟩,⟨⟨(R u7 Z303 7),Z4026,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1118,Z2033,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3417⟩,⟨(R u7 Z720 7),Z1559,Z2424,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3969,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z897 114),(R u101 Z1890 101),(R u115 Z2850 115)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4047 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),(R u121 Z2109 121),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z544,(R Z4143 u120 120),Z544,Z544⟩,(R (R Z1365 u28 28) u155 155),Z2340,Z3488⟩,⟨Z759,Z1589,Z2473,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3988 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z964 u84 84),(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),(R Z4080 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1191,(R (R Z2166 u74 74) u122 122),Z3260⟩,⟨(R Z594 u74 74),(R (R Z1445 u84 84) u124 124),Z2362,Z3604⟩,⟨Z780,Z1641,(R u116 (R u115 Z2626 115) 116),Z3912⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4007,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1056,(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z451,Z4101,Z451,Z451⟩,(R (R Z1231 u84 84) u120 120),Z2220,Z3321⟩,⟨(R u30 Z664 30),(R u30 Z1511 30),Z2383,Z3668⟩,⟨Z802,(R u37 (R u1 Z1678 1) 37),(R u101 Z2740 101),(R Z3933 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3956 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1822,Z2799⟩,⟨⟨(R u7 Z314 7),Z4032,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1126 u94 94),(R (R Z2062 u100 100) u120 120),(R u121 Z3137 121)⟩,⟨⟨Z515,(R Z4127 u124 124),Z515,Z515⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3427⟩,⟨(R Z728 u143 143),(R u29 Z1564 29),Z2434,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z909 114),(R u101 Z1896 101),Z2869⟩,⟨⟨(R u7 Z341 7),Z4066,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2124,Z3226⟩,⟨⟨Z548,(R Z4149 u120 120),Z548,Z548⟩,Z1388,Z2344,Z3500⟩,⟨Z768,(R Z1601 u93 93),Z2483,Z3897⟩⟩,⟨⟨⟨Z141,(R Z3992 u84 84),Z141,Z141⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨(R Z410 u137 137),Z4085,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1196,Z2170,Z3293⟩,⟨(R Z598 u74 74),(R u30 (R u29 Z1451 29) 30),Z2368,Z3633⟩,⟨Z787,Z1651,Z2700,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z266,(R Z4013 u120 120),Z266,Z266⟩,Z1076,(R u101 (R u71 Z1999 71) 101),(R u121 Z3038 121)⟩,⟨⟨Z455,(R Z4105 u100 100),Z455,Z455⟩,(R u57 (R u29 Z1242 29) 57),Z2253,Z3325⟩,⟨(R (R Z699 u74 74) u94 94),(R u30 Z1515 30),Z2389,Z3691⟩,⟨Z807,Z1712,Z2755,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3960 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2810⟩,⟨⟨(R u71 Z320 71),Z4037,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R u30 Z3178 30)⟩,⟨⟨Z525,Z4131,Z525,Z525⟩,(R (R Z1338 u74 74) u122 122),(R u101 Z2322 101),Z3445⟩,⟨(R u71 Z742 71),(R u29 Z1569 29),Z2444,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,Z918,(R u101 (R Z1904 u69 69) 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R Z360 u136 136),Z4070,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1174 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z4162 u120 120) u124 124),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1392,Z2348,Z3521⟩,⟨Z772,Z1606,Z2487,Z3901⟩⟩,⟨⟨⟨Z158,(R Z3998 u84 84),Z158,Z158⟩,Z1023,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z430 65),Z4089,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1200,(R (R Z2194 u44 44) u171 171),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u29 Z615 29),(R u30 (R u29 Z1503 29) 30),Z2372,Z3645⟩,⟨Z794,(R Z1655 u94 94),(R u37 Z2710 37),Z3921⟩⟩,⟨⟨⟨Z288,Z4017,Z288,Z288⟩,(R u30 Z1085 30),Z2023,Z3105⟩,⟨⟨Z460,(R (R Z4111 u100 100) u124 124),Z460,Z460⟩,(R u57 Z1250 57),(R (R Z2273 u100 100) u124 124),Z3375⟩,⟨(R (R Z703 u74 74) u94 94),(R u30 Z1519 30),Z2401,Z3746⟩,⟨Z811,(R Z1735 u50 50),Z2768,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3965,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z876,(R u37 Z1883 37),(R Z2832 u51 51)⟩,⟨⟨(R u71 Z328 71),Z4041,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1146 7),(R u121 Z2096 121),Z3192⟩,⟨⟨Z535,(R Z4137 u124 124),Z535,Z535⟩,Z1358,Z2332,Z3470⟩,⟨(R u71 Z749 71),Z1584,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z943 u51 51),(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z365 71),(R Z4076 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1183,Z2145,Z3240⟩,⟨⟨Z582,(R Z4166 u124 124),Z582,Z582⟩,Z1426,Z2356,Z3598⟩,⟨Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u116 (R u114 Z2580 114) 116),Z3905⟩⟩,⟨⟨⟨Z163,Z4003,Z163,Z163⟩,(R u29 Z1041 29),Z1957,(R u57 Z3000 57)⟩,⟨⟨Z443,(R Z4097 u124 124),Z443,Z443⟩,Z1205,Z2209,Z3317⟩,⟨Z632,(R u30 (R u29 Z1507 29) 30),Z2376,Z3661⟩,⟨Z798,Z1659,(R u37 Z2719 37),Z3925⟩⟩,⟨⟨⟨Z292,(R Z4022 u100 100),Z292,Z292⟩,Z1105,Z2028,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z496,Z4115,Z496,Z496⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3386⟩,⟨(R u7 Z710 7),(R u29 Z1554 29),Z2411,Z3753⟩,⟨(R u1 Z821 1),(R u114 Z1757 114),(R Z2778 u50 50),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3951,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),(R Z1791 u51 51),(R u114 Z2796 114)⟩,⟨⟨(R u7 Z304 7),Z4027,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1121,Z2034,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z509,(R Z4124 u120 120),Z509,Z509⟩,(R Z1282 u93 93),(R u101 Z2307 101),Z3422⟩,⟨(R u7 Z722 7),Z1560,Z2427,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z899 114),(R u101 Z1891 101),(R Z2856 u120 120)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u71 Z1161 71),Z2112,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z545,(R Z4144 u124 124),Z545,Z545⟩,(R (R Z1366 u28 28) u155 155),Z2341,Z3491⟩,⟨Z762,Z1597,Z2477,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3989 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R Z1931 u166 166),(R u57 Z2926 57)⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,Z1193,(R (R Z2167 u74 74) u122 122),Z3261⟩,⟨(R Z595 u74 74),(R (R Z1446 u84 84) u124 124),Z2365,Z3611⟩,⟨Z781,Z1642,(R u116 (R u115 Z2627 115) 116),Z3913⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,(R (R Z1070 u69 69) u93 93),(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z452,Z4102,Z452,Z452⟩,(R (R Z1233 u84 84) u120 120),Z2221,Z3322⟩,⟨(R u30 Z668 30),(R u30 Z1512 30),Z2385,Z3670⟩,⟨Z803,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),(R Z3934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3957 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z851 65),Z1831,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z315 7),Z4033,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1127 u94 94),Z2064,(R u121 Z3142 121)⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1316,(R u101 Z2316 101),Z3430⟩,⟨(R u71 Z736 71),(R u29 Z1565 29),Z2435,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z910 114),(R u101 Z1898 101),Z2875⟩,⟨⟨(R u7 Z342 7),(R Z4067 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),Z2126,Z3231⟩,⟨⟨Z551,(R Z4150 u124 124),Z551,Z551⟩,Z1389,Z2345,Z3501⟩,⟨Z769,(R Z1602 u93 93),Z2484,Z3898⟩⟩,⟨⟨⟨Z155,(R (R Z3995 u84 84) u120 120),Z155,Z155⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,Z2183,Z3294⟩,⟨Z599,(R (R u29 Z1473 29) u157 157),Z2369,Z3635⟩,⟨Z788,Z1652,(R u37 Z2703 37),Z3918⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4014 u124 124),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u30 Z1078 30),(R u101 (R u71 Z2000 71) 101),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z456,(R Z4106 u100 100),Z456,Z456⟩,(R u57 Z1244 57),Z2256,Z3327⟩,⟨(R Z700 u74 74),(R u30 Z1516 30),Z2392,Z3696⟩,⟨Z808,Z1723,Z2757,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z865,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2815⟩,⟨⟨(R u71 Z321 71),(R Z4038 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z526,Z4132,Z526,Z526⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2325,Z3446⟩,⟨(R u71 Z745 71),Z1571,Z2450,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3980 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,Z1905,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z361 71),Z4071,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1175 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4163 u120 120),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1393,Z2351,Z3524⟩,⟨Z773,(R u30 Z1608 30),(R u57 Z2506 57),Z3902⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,(R u29 Z1028 29),(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z431 65),Z4090,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1201,(R (R Z2195 u44 44) u171 171),(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z621 u5 5),(R u30 (R u29 Z1504 29) 30),Z2373,Z3647⟩,⟨Z795,(R Z1656 u94 94),(R u37 Z2712 37),Z3922⟩⟩,⟨⟨⟨Z289,Z4019,Z289,Z289⟩,(R u30 Z1091 30),Z2025,(R u57 Z3106 57)⟩,⟨⟨Z461,(R Z4112 u100 100),Z461,Z461⟩,(R u57 Z1251 57),(R (R Z2274 u100 100) u124 124),Z3382⟩,⟨(R (R Z704 u74 74) u94 94),(R u30 Z1520 30),Z2404,Z3749⟩,⟨(R u1 Z814 1),(R Z1737 u50 50),Z2769,Z3942⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,Z878,(R u37 Z1885 37),(R u115 Z2843 115)⟩,⟨⟨(R u71 Z330 71),Z4042,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),(R u121 Z2100 121),Z3198⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,(R (R Z1362 u28 28) u155 155),Z2333,Z3471⟩,⟨(R u71 Z751 71),Z1585,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3985 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z954,(R u37 Z1910 37),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z367 71),Z4077,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1186,Z2148,Z3253⟩,⟨⟨Z591,Z4167,Z591,Z591⟩,Z1432,Z2358,Z3599⟩,⟨Z777,Z1637,(R u116 (R u114 Z2583 114) 116),Z3906⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,(R Z1046 u5 5),Z1958,(R u57 Z3002 57)⟩,⟨⟨Z444,(R Z4098 u124 124),Z444,Z444⟩,Z1206,Z2217,Z3318⟩,⟨(R (R Z646 u69 69) u93 93),(R u30 (R u29 Z1508 29) 30),Z2377,Z3663⟩,⟨Z799,(R u37 (R u1 Z1666 1) 37),(R Z2722 u181 181),Z3926⟩⟩,⟨⟨⟨Z293,Z4023,Z293,Z293⟩,Z1108,Z2029,(R u57 Z3116 57)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,(R u121 Z1270 121),(R u37 Z2285 37),Z3388⟩,⟨(R u7 Z713 7),(R u29 Z1555 29),Z2414,Z3754⟩,⟨(R u1 Z823 1),(R u114 Z1758 114),(R Z2779 u50 50),Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
