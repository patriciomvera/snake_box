import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2459265 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156845821996) (lf 155653) (lf 155653)) (lf 15503515811) (lf 745539) (lf 69826438324327)) (node (node (lf 139271) (lf 138551887888456) (lf 139271) (lf 139271)) (lf 1062946280693858444) (lf 46734814781461) (lf 17114816731)) (node (lf 262152) (lf 3557179412) (lf 12913288357382577569822) (lf 3293455)) (node (lf 6644080675) (lf 141300197744801) (lf 57731273498697) (lf 3211631))) (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 6241787981) (lf 16040960209)) (node (node (lf 5435957261) (lf 15435874388) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 6376087579) (lf 139105000063196)) (node (lf 414348759850500108) (lf 12416622761) (lf 141302345441489) (lf 3162411)) (node (lf 29140078338083) (lf 1630403) (lf 128108474212521) (lf 13422362631))) (node (node (node (lf 319495) (lf 109964048269376) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 15906480269) (lf 1007715)) (node (lf 14027071633) (lf 106114751783085) (lf 51133398294557) (lf 1153061709118423230)) (node (lf 2214846491) (lf 1126004372998078618) (lf 15772475619) (lf 3178821)) (node (lf 95119098552483) (lf 125907840311429) (lf 15772442795) (lf 10469629980))) (node (node (node (lf 109962438189188) (lf 15033172035) (lf 109962438189188) (lf 109962438189188)) (lf 216197523944275980) (lf 14027432137) (lf 8523800679)) (node (lf 3556941829) (lf 1466419) (lf 123709890977949) (lf 3195139)) (node (lf 4362346513) (lf 140200686117051) (lf 1044961022799544484) (lf 3293521)) (node (lf 6641602578041397330052) (lf 468418346611163204) (lf 15906726061) (lf 13892911144)))) (node (node (node (node (lf 9518817198302440767492) (lf 139649520484396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 1695949) (lf 13503584176538449985582)) (node (node (lf 385031) (lf 15033172047) (lf 385031) (lf 385031)) (lf 4228259887) (lf 46734747664404) (lf 9372081034554964132026)) (node (lf 32437539397651) (lf 101716973740181) (lf 17114587355) (lf 3195163)) (node (lf 3615787041520735256611) (lf 869299194036617376) (lf 7047258185) (lf 3342703))) (node (node (node (lf 9463472261) (lf 13087752250) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 7315497029) (lf 17248919729)) (node (node (lf 3288604689) (lf 126458870415456) (lf 3288604689) (lf 3288604689)) (lf 8781505959783715651750) (lf 16846135515) (lf 69827243663423)) (node (lf 121506840682651) (lf 1531963) (lf 9445746397715736690848) (lf 3326251)) (node (lf 24741763391493) (lf 55530505183301) (lf 7315742819) (lf 15301640199))) (node (node (node (lf 4899020805) (lf 123158187999296) (lf 4899020805) (lf 4899020805)) (lf 129204227498147) (lf 647239) (lf 811059)) (node (lf 3422724115) (lf 12953460911) (lf 53332555767837) (lf 141304359002337)) (node (lf 6375858207) (lf 35738356244527) (lf 59930162520133) (lf 3211591)) (node (lf 125905692565667) (lf 12027628456416746422278) (lf 68726792478821) (lf 125354795368476))) (node (node (node (lf 42334217805837) (lf 15435874371) (lf 42334217805837) (lf 42334217805837)) (lf 486413501586505740) (lf 15101206729) (lf 8389615707)) (node (lf 46731190509573) (lf 3959840803) (lf 139103322218653) (lf 3285391)) (node (lf 87046201075363972919820304) (lf 12819325103) (lf 61029808136231) (lf 3178845)) (node (lf 25841275035683) (lf 468418346611146760) (lf 16980484325) (lf 126455112319016)))) (node (node (node (node (lf 13020446852) (lf 13087703092) (lf 13020446852) (lf 13020446852)) (lf 57727649128457) (lf 1794255) (lf 17114718439)) (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 122060287918278) (lf 8389607532)) (node (lf 120409073885339) (lf 828761849185206420) (lf 53332622934096) (lf 3178785)) (node (lf 15235063971) (lf 9445602264933327044768) (lf 15638257893) (lf 10469212167))) (node (node (node (lf 10000375941) (lf 12482936890) (lf 10000375941) (lf 10000375941)) (lf 32438613270563) (lf 14027432133) (lf 1071986469257216176)) (node (node (lf 9731940489) (lf 138553766936676) (lf 9731940489) (lf 9731940489)) (lf 35737416622121) (lf 14698569883) (lf 572024230804963390)) (node (lf 88521223348365) (lf 549473243359428634) (lf 7181475939) (lf 3326257)) (node (lf 55528088969221) (lf 55531042086981) (lf 7449960491) (lf 92369446043676))) (node (node (node (lf 40134926016521) (lf 139650862661696) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 1695943) (lf 2056403)) (node (lf 3556941843) (lf 106114751766673) (lf 68725718556749) (lf 141304358772929)) (node (lf 4362346527) (lf 69823350956063) (lf 59930162274341) (lf 3195211)) (node (lf 125905692598437) (lf 1646665) (lf 68726792429613) (lf 94569274638376))) (node (node (node (lf 95117487743109) (lf 17046683715) (lf 95117487743109) (lf 95117487743109)) (lf 130303739125925) (lf 8265082710607389065360) (lf 8523833403)) (node (lf 99516339626117) (lf 12550840499) (lf 1135030266232520860) (lf 3178761)) (node (lf 123708011454609) (lf 1581121) (lf 4353927053985891008550) (lf 3211615)) (node (lf 10847144907794660253702) (lf 8560262142083443769540) (lf 16980484269) (lf 102266124582956)))) (node (node (node (node (lf 2483101701) (lf 12080283700) (lf 2483101701) (lf 2483101701)) (lf 468400752277372936) (lf 1925339) (lf 140203773485231)) (node (node (lf 13825851536) (lf 17046683727) (lf 13825851536) (lf 13825851536)) (lf 11879702699) (lf 6376104027) (lf 141304224768221)) (node (lf 1286173) (lf 1515687) (lf 53332488618016) (lf 3309861)) (node (lf 1351717) (lf 581699) (lf 15638257833) (lf 12482723847))) (node (node (node (lf 13221666949) (lf 138550948364346) (lf 13221666949) (lf 13221666949)) (lf 58827831861283) (lf 15906480325) (lf 1007735)) (node (node (lf 10805715081) (lf 139654889193596) (lf 10805715081) (lf 10805715081)) (lf 35737416572945) (lf 53332555817045) (lf 140204578824415)) (node (lf 990879889489084564) (lf 102816351084699) (lf 7181459491) (lf 3244351)) (node (lf 55528894275589) (lf 97926681115943859833552900) (lf 15906726115) (lf 105563585773596))) (node (node (node (lf 110512261111941) (lf 1597519) (lf 110512261111941) (lf 110512261111941)) (lf 59926672416811) (lf 53331750395977) (lf 1728691)) (node (lf 46732801122323) (lf 12953460905) (lf 105180088500219139439820828) (lf 17248821441)) (node (lf 4362346525) (lf 11732696719620923834398) (lf 486445941139210276) (lf 3342667)) (node (lf 99517413499013) (lf 57729259986953) (lf 13429720636300764741676) (lf 11274838056))) (node (node (node (lf 112710479093893) (lf 13422461000) (lf 112710479093893) (lf 112710479093893)) (lf 792728653582860428) (lf 12470404363979179180050) (lf 16980599019)) (node (lf 2214764553) (lf 12550824099) (lf 69825498701915) (lf 3162383)) (node (lf 1335331) (lf 35738289045536) (lf 1071984270166769830) (lf 3342687)) (node (lf 127004935774371) (lf 8560262142083443753096) (lf 130307497500845) (lf 109962706092076))))) (node (node (node (node (node (lf 286725) (lf 125355869110316) (lf 286725) (lf 286725)) (lf 15503581351) (lf 876611) (lf 69826438324271)) (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 1433647) (lf 51132995510293) (lf 17114816699)) (node (lf 2147647496) (lf 29140413874196) (lf 15101321435) (lf 3326223)) (node (lf 2886000675) (lf 141300197695665) (lf 57731273498665) (lf 3244399))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 7315529805) (lf 16040927441)) (node (node (lf 2214731785) (lf 16912449620) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 4501428942933745877018) (lf 140754468831452)) (node (lf 414348759850450956) (lf 12953526441) (lf 9445746397716005191888) (lf 3195179)) (node (lf 55528357404707) (lf 1728707) (lf 15638012073) (lf 1695751))) (node (node (node (lf 581639) (lf 12885549120) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 8707854109071898083468) (lf 1007699)) (node (lf 14027202705) (lf 11879702701) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 4228128799) (lf 1126004372998013082) (lf 15504007331) (lf 3195205)) (node (lf 99517145063587) (lf 918844288368394372) (lf 16846250155) (lf 13892812828))) (node (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 486415151055323172) (lf 15101206733) (lf 2056315)) (node (lf 5704425477) (lf 3959857203) (lf 139103053766813) (lf 3219847)) (node (lf 6509830161) (lf 12953575599) (lf 1062975421309026468) (lf 3342673)) (node (lf 8412490009117514285188) (lf 360328107062231048) (lf 139104127639781) (lf 11274977320)))) (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (lf 57727112241161) (lf 1679555) (lf 16040943847)) (node (node (lf 385055) (lf 15034081376) (lf 385055) (lf 385055)) (lf 7449485359) (lf 414377900465750036) (lf 2072701)) (node (lf 50031738724379) (lf 101716973625493) (lf 1144037465621479630) (lf 3244315)) (node (lf 11208532131) (lf 1153027620231119024) (lf 7047258153) (lf 3252619))) (node (node (node (lf 10000343173) (lf 109963645616186) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 7315628109) (lf 17248886961)) (node (node (lf 5436088337) (lf 138553498501216) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 14832853147) (lf 69826438225983)) (node (lf 86322065875085) (lf 279255615845777434) (lf 9445746396616225063072) (lf 3178801)) (node (lf 55528357437477) (lf 55531042054213) (lf 7315742763) (lf 15435874311))) (node (node (node (lf 40134925950981) (lf 125357211287616) (lf 40134925950981) (lf 40134925950981)) (lf 129205167038635) (lf 778319) (lf 679987)) (node (lf 5570207763) (lf 106114751766697) (lf 68725987057741) (lf 141304359002305)) (node (lf 1318945) (lf 35738356244511) (lf 59930162520101) (lf 3227975)) (node (lf 125906229436579) (lf 12027736546106338197510) (lf 59930565189677) (lf 126454307012636))) (node (node (node (lf 9887797112474236461060) (lf 15436636262) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 486415151055273996) (lf 123709085524113) (lf 8389615675)) (node (lf 46732801187861) (lf 3959840787) (lf 139103053652125) (lf 3293443)) (node (lf 106113677893777) (lf 17114325179) (lf 4353927054535982596166) (lf 3195229)) (node (lf 56627600613411) (lf 114912455614661) (lf 15906676941) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 109963242962996) (lf 1089541) (lf 1089541)) (lf 216195324652584968) (lf 1925327) (lf 16040911023)) (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 15101272265) (lf 8389607516)) (node (lf 12483526811) (lf 99517749035156) (lf 436900847076114464) (lf 3211553)) (node (lf 11476983971) (lf 1153027619828400288) (lf 128108608659657) (lf 11274616839))) (node (node (node (lf 11074117765) (lf 123157785346106) (lf 11074117765) (lf 11074117765)) (lf 58826892337187) (lf 14832771277) (lf 1153052362329948336)) (node (node (lf 10805715085) (lf 139653278580836) (lf 10805715085) (lf 10805715085)) (lf 35737416605737) (lf 16846119067) (lf 572024230268092478)) (node (lf 121506840682645) (lf 549471593488007194) (lf 6778806307) (lf 3195187)) (node (lf 29140078338053) (lf 55531042021381) (lf 7181459499) (lf 94568469331996))) (node (node (node (lf 4899282953) (lf 13422362691) (lf 4899282953) (lf 4899282953)) (lf 1053944579064430763) (lf 1827023) (lf 2056371)) (node (lf 5704425491) (lf 12953460909) (lf 51132995575837) (lf 17249050849)) (node (lf 6509830175) (lf 69823216705583) (lf 486445941139456068) (lf 3244363)) (node (lf 99517145063557) (lf 44535120453701) (lf 59930162339885) (lf 98967321215016))) (node (node (node (lf 112709673787525) (lf 17047249022) (lf 112709673787525) (lf 112709673787525)) (lf 130303739125901) (lf 1728595) (lf 8255266875)) (node (lf 10470203524) (lf 12148170915) (lf 1135028616763637916) (lf 3326217)) (node (lf 123156108116112) (lf 35738356162593) (lf 1071984270166999238) (lf 3244383)) (node (lf 10847144907794593103878) (lf 7969930299079227113608) (lf 15906480301) (lf 105564659515436)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 468400752277356552) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 1187857) (lf 17047347326) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 6241869907) (lf 1153060609606910172)) (node (lf 144131132739452940) (lf 1564839) (lf 123710025212065) (lf 3211559)) (node (lf 24741763391523) (lf 680003) (lf 128108608430249) (lf 12885426183))) (node (node (node (lf 13221798021) (lf 139650460008506) (lf 13221798021) (lf 13221798021)) (lf 10994736874783114616866) (lf 13758931085) (lf 974947)) (node (lf 11879456905) (lf 11215841098488869093392) (lf 68725987057755) (lf 140203773386943)) (node (lf 990879889489084556) (lf 138001260044443) (lf 15504023779) (lf 3277119)) (node (lf 88253503491431971867082756) (lf 125907840344261) (lf 15906726059) (lf 10469531676))) (node (node (node (lf 110512261177481) (lf 1695939) (lf 110512261177481) (lf 110512261177481)) (lf 59926403964965) (lf 53331750363153) (lf 137454121795762)) (node (lf 1946329093) (lf 11879653521) (lf 105181121531399715726917660) (lf 1157564759124213952)) (node (lf 6509830173) (lf 11732696719070832476190) (lf 1062977070778040516) (lf 3178833)) (node (lf 125906229502117) (lf 44535120437257) (lf 13429788191944845393964) (lf 13087604776))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907620) (lf 1794259) (lf 16980599003)) (node (lf 2147647496) (lf 1482805) (lf 53332690034719) (lf 3211535)) (node (lf 2617548835) (lf 35738289045536) (lf 1071983720075411622) (lf 3178861)) (node (lf 11745435815) (lf 630851) (lf 139104127393965) (lf 11543371820))))) (node (node (node (node (node (lf 286727) (lf 126455380754476) (lf 286727) (lf 286727)) (lf 1035923583082487970) (lf 876635) (lf 69826438291503)) (node (node (lf 385041) (lf 688207) (lf 385041) (lf 385041)) (lf 3288719403) (lf 50583239802948) (lf 16846250171)) (node (lf 1269787) (lf 29140413874196) (lf 140202833862875) (lf 3227925)) (node (lf 3422871587) (lf 141300197695649) (lf 7047274569) (lf 3285391))) (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 5436448781) (lf 16040927409)) (node (node (lf 3288473609) (lf 17046683732) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 14967087323) (lf 2089087)) (node (lf 88521223397525) (lf 106115288703145) (lf 8302034753247350751392) (lf 3244331)) (node (lf 55528894275619) (lf 1859779) (lf 1925227) (lf 688135))) (node (node (node (lf 1122313) (lf 13893107776) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 1695823) (lf 1007667)) (node (lf 7674638256168252833928) (lf 106114751783081) (lf 53332555767885) (lf 1148555359906676926)) (node (lf 6375612447) (lf 1126002723126591642) (lf 8634112179769926238370) (lf 3227973)) (node (lf 125905424130211) (lf 1026932878448541828) (lf 9224444023324234498218) (lf 10469670940))) (node (node (node (lf 24740957921293) (lf 15301640259) (lf 24740957921293) (lf 24740957921293)) (lf 3984712917445207425036) (lf 123709085556881) (lf 8523849851)) (node (lf 5704687637) (lf 3557187619) (lf 139103322218701) (lf 3227907)) (node (lf 6510092321) (lf 17114341567) (lf 1062977070777794724) (lf 3277139)) (node (lf 8412526037914533249156) (lf 468414498119122952) (lf 130307900350637) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1794253) (lf 17114718443)) (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 4228243499) (lf 50583239688212) (lf 68727732019293)) (node (lf 10404368998033204142098) (lf 101167217918116) (lf 1843297) (lf 3277083)) (node (lf 11476967587) (lf 1153027620231119008) (lf 57731139051561) (lf 3187075))) (node (node (node (lf 11074084997) (lf 12482895930) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 7315496973) (lf 1153052362330144976)) (node (node (lf 5436219409) (lf 139653010145376) (lf 5436219409) (lf 5436219409)) (lf 26941189365801) (lf 16846151899) (lf 572024230805094494)) (node (lf 121506572230805) (lf 549473243359494186) (lf 1859683) (lf 3244337)) (node (lf 29139809902597) (lf 46734143692805) (lf 7449960547) (lf 16912449543))) (node (node (node (lf 2751602697) (lf 126456722931776) (lf 2751602697) (lf 2751602697)) (lf 129205167055019) (lf 909391) (lf 549504032302579762)) (node (lf 369322658980069395) (lf 97318390276241) (lf 53332555702301) (lf 17249067233)) (node (lf 2214846493) (lf 69823350956091) (lf 55531981545509) (lf 3342663)) (node (lf 99517413531813) (lf 15503794375) (lf 68726792478765) (lf 138548935098396))) (node (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390292645) (lf 14027399313) (lf 8523833451)) (node (lf 46732801122309) (lf 11289668610479358230546) (lf 1135030266232520908) (lf 3326211)) (node (lf 123705863938193) (lf 140200551866543) (lf 4353927054535982596134) (lf 3244381)) (node (lf 56628003282983) (lf 128106595147973) (lf 15906676909) (lf 139649252048936)))) (node (node (node (node (lf 872488965) (lf 12080242740) (lf 872488965) (lf 872488965)) (lf 468400752277372964) (lf 1794243) (lf 17114718383)) (node (node (lf 1695889) (lf 16912449615) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 15034163400) (lf 68727664902236)) (node (lf 14631010459) (lf 101167217803412) (lf 53332622934048) (lf 3326241)) (node (lf 15235113123) (lf 1597507) (lf 128108608659625) (lf 11543085063))) (node (node (node (lf 13221601413) (lf 125356808634426) (lf 13221601413) (lf 13221601413)) (lf 58827831877675) (lf 15906513101) (lf 1153052362061512880)) (node (node (lf 11879456909) (lf 138553901154406) (lf 11879456909) (lf 11879456909)) (lf 26941055115281) (lf 9224371956933029675162) (lf 572022031244836926)) (node (lf 121506572181645) (lf 4501284809600976371738) (lf 7181492323) (lf 3309875)) (node (lf 55528894341157) (lf 97926090784102505085681668) (lf 4501501009324950700074) (lf 98966515908636))) (node (node (node (lf 79791760605864921497911300) (lf 13423370312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064422562) (lf 1958095) (lf 1859795)) (node (lf 29139004465171) (lf 11879686289) (lf 68725718556701) (lf 17249050817)) (node (lf 53330676293663) (lf 69823216705567) (lf 486445941139456036) (lf 3260747)) (node (lf 125906229469349) (lf 40136939708425) (lf 68726792233005) (lf 102265856147496))) (node (node (node (lf 95118293082253) (lf 13422420040) (lf 95118293082253) (lf 95118293082253)) (lf 97318390243469) (lf 6107603027) (lf 8255135803)) (node (lf 12080873621) (lf 1532083) (lf 1135030266232406172) (lf 3178765)) (node (lf 123158188531868) (lf 4362584112) (lf 1071984270166999206) (lf 3277151)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 139104127590605) (lf 11543273516)))) (node (node (node (node (lf 2483134469) (lf 125356405981236) (lf 2483134469) (lf 2483134469)) (lf 97318121824421) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 1140957193) (lf 15033172052) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 8255152219) (lf 140754468946156)) (node (lf 3394345040695296950284) (lf 104465954128038) (lf 141302345474265) (lf 3227943)) (node (lf 29139809902627) (lf 811075) (lf 15638241481) (lf 548871))) (node (node (node (lf 7231862348606289805445) (lf 12885450816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609451) (lf 15906611405) (lf 974931)) (node (lf 14026940553) (lf 11215908654132681342992) (lf 53332555816989) (lf 1153061709118554334)) (node (lf 990878240020267148) (lf 855786745484361882) (lf 15772459235) (lf 3309887)) (node (lf 88255274378863047984037892) (lf 112713432342661) (lf 16846282987) (lf 13087506460))) (node (node (node (lf 92368641532036) (lf 688195) (lf 92368641532036) (lf 92368641532036)) (lf 26941055082509) (lf 12396576851988690042896) (lf 1040503)) (node (lf 3557007381) (lf 12953460881) (lf 105181121517887267174711324) (lf 3162371)) (node (lf 35736342732817) (lf 12953575611) (lf 1062977070778040484) (lf 3211601)) (node (lf 125905692565637) (lf 57729259970569) (lf 15906726117) (lf 109962437656616))) (node (node (node (lf 918820095555379332) (lf 125357748158536) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062946280693907596) (lf 51132995625029) (lf 16980598971)) (node (lf 262164) (lf 29140480991253) (lf 69825498701855) (lf 3244303)) (node (lf 2885984291) (lf 4362469408) (lf 1908841) (lf 3195245)) (node (lf 15503532199) (lf 876621) (lf 9298226494919463764140) (lf 13892943916))))) (node (node (node (node (node (lf 286739) (lf 138550008840236) (lf 286739) (lf 286739)) (lf 1384489) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 253959) (lf 1695828) (lf 253959) (lf 253959)) (lf 3288719399) (lf 50583239802900) (lf 16846119099)) (node (lf 32437673631771) (lf 3557064724) (lf 17114603743) (lf 3162395)) (node (lf 6644129827) (lf 141300197630113) (lf 7047274537) (lf 3309935))) (node (node (node (lf 2508919334607006007301) (lf 12482797626) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8560118005452542083208) (lf 6241755205) (lf 17248919785)) (node (node (lf 5435957257) (lf 125359358771296) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 14832853203) (lf 69827243663455)) (node (lf 88521223397517) (lf 105565532881064) (lf 9445746397716005126304) (lf 3309867)) (node (lf 29140078370853) (lf 1613893) (lf 7449976939) (lf 15033171975))) (node (node (node (lf 2751537157) (lf 12885590080) (lf 2751537157) (lf 2751537157)) (lf 102815948431523) (lf 663631) (lf 811091)) (node (lf 1812111379) (lf 11879702697) (lf 68725987057749) (lf 17249067261)) (node (lf 4228112411) (lf 1564735) (lf 1876069) (lf 3342661)) (node (lf 99517413499043) (lf 1630279) (lf 1941613) (lf 123155772080156))) (node (node (node (lf 24740957888517) (lf 15302418532) (lf 24740957888517) (lf 24740957888517)) (lf 486415151055323148) (lf 14027432081) (lf 8389615723)) (node (lf 29139004465157) (lf 3557187603) (lf 123709890863261) (lf 3252619)) (node (lf 53330676293649) (lf 140200686117039) (lf 1892455) (lf 3342675)) (node (lf 1368103) (lf 468418346611163144) (lf 139104127639725) (lf 125355600674856)))) (node (node (node (node (lf 1597603) (lf 12080144436) (lf 1597603) (lf 1597603)) (lf 57727649128485) (lf 1925325) (lf 16040943791)) (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 7449468971) (lf 1827015) (lf 68727664902236)) (node (lf 10404369013426501148690) (lf 101167217918100) (lf 53332690051105) (lf 3326235)) (node (lf 12013838499) (lf 1153027620231053472) (lf 7047028777) (lf 3219847))) (node (node (node (lf 13221568645) (lf 13893058618) (lf 13221568645) (lf 13221568645)) (lf 32438747504683) (lf 3984911095072614285324) (lf 1153052362330144944)) (node (node (lf 2951695242168969035784) (lf 126459138850916) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416622125) (lf 14967070875) (lf 572024230805094462)) (node (lf 121506572230797) (lf 549473243359494170) (lf 6913040483) (lf 3309873)) (node (lf 55528894308389) (lf 55530236715013) (lf 8255299691) (lf 17046683655))) (node (node (node (lf 4899086345) (lf 138551351017536) (lf 4899086345) (lf 4899086345)) (lf 129205167022243) (lf 1712335) (lf 2056419)) (node (lf 1220629) (lf 11879686313) (lf 68725987057693) (lf 17249067201)) (node (lf 35736342749213) (lf 69823350956079) (lf 59930430971941) (lf 3162443)) (node (lf 95119098552453) (lf 1035941177416278210) (lf 68726792429645) (lf 139648446742556))) (node (node (node (lf 86321394720901) (lf 16913031292) (lf 86321394720901) (lf 86321394720901)) (lf 95119232770189) (lf 15101206673) (lf 8523833435)) (node (lf 83418980840616371454885892) (lf 1482931) (lf 1008927827197264028) (lf 3350935)) (node (lf 123708011454621) (lf 17114325167) (lf 4353900032388126785574) (lf 3277149)) (node (lf 10846892702916925472774) (lf 128107668906181) (lf 16980484301) (lf 98967589650476)))) (node (node (node (node (lf 1409359877) (lf 13893009460) (lf 1409359877) (lf 1409359877)) (lf 468396903785332744) (lf 1925315) (lf 140203773485287)) (node (node (lf 1695919) (lf 16913129596) (lf 1695919) (lf 1695919)) (lf 4058562945784431853606) (lf 1794139) (lf 8389492828)) (node (lf 14631256219) (lf 1564857) (lf 53332622835744) (lf 3178789)) (node (lf 8338730055520019054755) (lf 565315) (lf 15638257865) (lf 12080021511))) (node (node (node (lf 11074183301) (lf 126456320278586) (lf 11074183301) (lf 11074183301)) (lf 32438747488291) (lf 14832738501) (lf 1153051262549885104)) (node (node (lf 14026940557) (lf 139653412798566) (lf 14026940557) (lf 14026940557)) (lf 35737416605713) (lf 1810525) (lf 141304358985967)) (node (lf 720662262378037388) (lf 105015911211163) (lf 6913024035) (lf 3211583)) (node (lf 55528357404677) (lf 97926681079912863791333380) (lf 16040960235) (lf 102265050841116))) (node (node (node (lf 92918464454789) (lf 1695811) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 1712209) (lf 1859763)) (node (lf 46731190509587) (lf 106114751733905) (lf 68725718491165) (lf 141304224555201)) (node (lf 2214830097) (lf 11732417495893935505438) (lf 468429893160960036) (lf 3293515)) (node (lf 125905424130181) (lf 44535120453641) (lf 13429788191944845590604) (lf 105564391079976))) (node (node (node (lf 95118293049477) (lf 13893173320) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 5704933395) (lf 17114833147)) (node (lf 12080816260) (lf 1466531) (lf 1826911) (lf 3326221)) (node (lf 123158188531856) (lf 4362584096) (lf 1044962122311188646) (lf 3318163)) (node (lf 11342766243) (lf 8560262142083443769480) (lf 139104127590573) (lf 13087637548)))) (node (node (node (node (lf 4630618117) (lf 126455917625396) (lf 4630618117) (lf 4630618117)) (lf 128105521160357) (lf 5436448837) (lf 17248936173)) (node (node (lf 2214731789) (lf 15301640276) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 6241869851) (lf 140754468946140)) (node (lf 414348759850500116) (lf 12953526453) (lf 123709890896033) (lf 3309863)) (node (lf 55528088969251) (lf 1614019) (lf 15638241449) (lf 1597447))) (node (node (node (lf 73735) (lf 13087801408) (lf 73735) (lf 73735)) (lf 10994736881380318601250) (lf 14832738445) (lf 974899)) (node (lf 11879587985) (lf 97318524526761) (lf 68725718605909) (lf 1153061709118554302)) (node (lf 990879889489035404) (lf 1126004372998078634) (lf 15369789603) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 125907571875973) (lf 16040943787) (lf 109961632350236))) (node (node (node (lf 109960827576452) (lf 1597524) (lf 109960827576452) (lf 109960827576452)) (lf 59926672416805) (lf 12396644407632502292496) (lf 974951)) (node (lf 5704491029) (lf 7084346957107568115856) (lf 139103322218715) (lf 3187075)) (node (lf 53330676293661) (lf 106115691405487) (lf 8707908163813707907236) (lf 3244369)) (node (lf 125906229436549) (lf 57729796874249) (lf 16980484331) (lf 11274936360))) (node (node (node (lf 918828891648401540) (lf 126457259802696) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062944631225090188) (lf 51132995624981) (lf 17114816747)) (node (lf 163848) (lf 3557179428) (lf 12913153249393756454942) (lf 3260687)) (node (lf 3422855203) (lf 141300197744817) (lf 7047274597) (lf 3309933)) (node (lf 11745419427) (lf 876623) (lf 1957999) (lf 11543412780))))))
set_option maxRecDepth 524288 in
private def p2459265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28f633b8a2506fa214251dc809141301ec50449c793ea19dc512885110e6226c4b38653061e033c2f789c7141622b251cc809146f0acc1be4a35892614aa519c677043e1f3a518c5ef138d087e33b87530fda2894428867d1076087c439889b12ce10743d788990bde271c45684c902be28a415c82b106ee14641a5845d01221d6c3c686f8945f17ec4ee4a2d864228ae0fe831c9453057c1be49c78da6271a50ac1cd142924264398908944b27d43298a25144f0c7c1864a2593ea0c7c36a867713ea194c18786791446226c439896591762592511c03701e527a60678486843f27a433b821f0daa2142510c65314330754192830c843f19dc10f88b313ea194c50c87ed143b075450a4a198cee21cc44d8967043e22cc2fa89f5143a286250fc1db0625287632782ab056620240ed8281143710ec2b14a198cee014c4fa821f116627a42c78a190ca6086c0cc89d793ae0c4a50cc653061a06640ed880900a6285e159821a942716442ae49e98cee21cc44d8967043e22cc2fa89f50cf2193c35189c7117610dc45687cf0ac607543f689b981be27ea10fc589043d230e029821a843f19dc3a987ed13a619dc3a987ed043e0eac32788c3033224fc45b8053042e0f940f383c70aed230e4fa8653019e0c4a3a9c9f50cee21cc4618a168e9f194c186421f8756087a371c753080d1b7e0ac8376843f284c33b857d13ea21cc44d8967083a21c43d788990d16194c18783130332087c3f685ef0aae15643238531090a12dc35189e90da6214445684b9080e1d3c3a886df0dc61dec37d85db0566086c4dc8214942719dc4fa88731426230c5098a1793ea194c50ac3210619284e06786770afa21cc44d89670fda17bc5098a03091a06ac25b88090d4618ac3698281115a01ec49487ce9427033c0cc8a02942314bc2a94a0f83ce0852506c0e51417059407e4a09822e04f2503c0eb140b13244ff4a038aae191c2444a0182b603f24ffc3ab091927f60b289f893f7056c4fcc053020527de32f88b693eb19dc411867d107627ce17189f181ca0c024f7c5950ab927b603d813e93d7039424449e98daa25924f3c8e3107527962d1863693c717ec35149e183ee0c724efc1a904351d563b786e9880e1ba43aa49dd80f60a024edc29f032609524ebc31f13ae21424ecc15901f9275e06780fd02ca275636988ac93a7014c07f48d38c9e14f4469869a93a30efc2b049cf8d2a2736320855493970b8c47a49c983ae089c2ae8561087200bc1e149c78d461a7433c88d2938b14ec1e685930aed270e2ca8222938315543208690937f0cfc19e8687022926f64b2869d086e259a4ddc0e5060d26e61be837501460a440a18090936f0bd41ae8340936b12ac08a49b385e20c324d8c09106b626be37f87850e7526b60eb8226935702fc04c49a98c22231c28386bc934f18444cc8634934b17bc31649a38bbe18b24d0c14b06ed0b1e1638098933f18440fe8574933b0d942b9864f0d7d266e308893c929719dc4a5499985ba0b2404c4997817e0a7404c49958dbe1d3c20349938a5e15524c8c6650d212596351869f0bbe17bc4b2498f8b4e16b42a9498d895e142a35ac0e5044b0c04058c64b091100a611280290162017a359c6b50c721aca4c5c6710659262631f86450d61261e369889c92631b4c49849858c8a1a4a4c1c09912f3090c4bc4981848602624a0c3251281242e365890a92ff14fc2ae497d8ea2101a4bdc1d5062525e61b4833e92ef09cc09d45b38b660cd24bac5e9109525ce36489718a0e1b024b7c3cd103d25b6123834492d70d7c04c495b8682256c1a2496984c209ac2d5823e92cf19e44b2c67b0835258e1b3809892c3091c13d495f859e0744115495d85f200424adc2a10131256629d855a92af071c189495583b617dc2ae4953838e0c324a8c5e90ab9253e21c84370d35253633b869a9297184435f49498cca251e2e88690928b19ac34949438c861a4a4a0c2cb039a08aa49fc52f0afe155a49ec3650d7d24ee16281fb045124e61628098926f070c186493586c20d02499c2f3061924c62f8869c925f17b4169892d88d21b6431b492b879a15da494c4c909191c263c78708924f0b2c0e683250441249616782d90fe5248e2fb869c8e471e3c39149218ca61a8248fc1cd1005217e42f8010923b221c04c491b9052004248cc59d1039245e16c8634922b11ec32d491385de0c32488c2ef0625243e04884070df624363c78750921719dc34e490991860c32483c53b0b2a15d2482c2b3120705641be490189ee1ab247fc5ed05aa0a0405b863691fb171c34848fb89aa1a4a378c09100aa1be43c686f091f301d414047038e9a1bbe04886ef0e0523de267851491eb069c17f48f380ea0312478c1b505fd23be0b5809891db0b4c1c748eb82e20262474c3a70911239e2f681db0ab923960d782fe91c70b8c18048e1850209f40c6825491bf05941bb48d983aa236246ec46f0a4d236e192838a91b3167c16d822b017a18da0c8c1910a89235e00480910dc21e3c37d46e780121b9637386e491ab0b8c17f48d389be139420d48d18762233e00484070dca1e2c3a948cd8cd61a42465c46f05b618d2464c33704f9231e33f8681083523160b680989187070c0e98010918316640fe8228917f0eac24248bd831a094420bc417002122ee27184eb0835) (ReplayFast.packedGroup 6 0x1bac00446ed8dda002253cca791509272600689c8934f1b444d3498385ea260a52fc6d915411d462268750947b0e7451e49bd873e26f2378c03f0de1234e1d288d294b7168c52d455f8b2a157a52ec57f132525e617a897892af0bcc4ab495f8b3e257a49dc323127524be2ce892e83e701040f941ef808207ba0f8c04103e111e61cd84788c131134304445d888e11721dbc397076d181e22686068a03112c28044ff889613fa1dcc39707710ed61cb83b480ab00fc02a43cb80860f2a1e4c0430791117e223845e936b115452f499786d62c3a4c6c455132d254e179895287870e7c1e14471889e11c2285c4530a1506461d281908a8b0e942a2461d88aa18721e7c3a1079d26061518a5c825b04b44da497788a6263219ec977067a2602554ca330d25260657e89f30f6d0cf64bb833d15fa1f0a19ecafd067a0d741c48323071e25dc3d88aa90f9e197433280e50f821eec3c887bd0db21f1c2638a3b16062c142468473033206bc2e38429074e26043e44aef879a15ca37fc6ff01212aa63678aa892ef25dc0728aef11c620ba577c97701ca0cf41ae838f15de1b644454aef95de2c0a587c6830d8925de19e8ac512ee2c445874b1385ce0b940d686e68f0b1e141ab4b118db20e3c543807511ba04ec2578116961f25dc5714aeb86ca1b3c1c74ae393e620cc55dc4c71585260655d85650b4e16742c88ae292ef0cf456282fb06ba2bac17a838f001a03dc072813f00ea260c36c868310c62c0c4bb898095df066442d8a3b0c862c142e38aee921b13fc203890d0ee11b86370800892ef171c4bb886310e62c363328b0496170eac1f24b09849209ea583c5ff0ad92c16263868e930306644c0827a9607131c5184ae5898e29a2559c53f032d0cf619e884515810cf6072833d15f125763278574867b2acc57e87b915ca211441f82f515aa2574263884902da23144c182430d0e0cf420d8127160317cc13e4aff8c9215524aecafd0f722acc56a82f515ca211441f8ac703322bbc2e3895d04f2091c56888510d060d0408881250836004421c803d0172260a559c0e515f22b9457e87b9108a0dac1b488510132231433280b31092131c563819915652bde283852695cb0394422883f158a0bec57e87b915ca2be4575c2f515aa2bac57b807b04de106c088833c95d72bbc4ae8aea95fb039457dc4d514c52b960728845158a0bec5728af991c62092572c369013201d45728af7827e2bd601b80f68dbb00240de86dd0f1a1c5a579c4c712892bc628384690926148a4aec07b12b92bae575813f027609e408885bb01ee106c015843501892bbe13d8281048e01dc0084aed821a0cca54fc247067d257603b827312ba0d0c19f8111153d2bae4c0827892ef17cc2f0841b022225dc1a14ae98d0a0cfa573c3a709091b9608680090dca1c2a3a8c4070c0e1d443c7878095cb04ec19bc33704f12b8e24a83cf0d5a13dc2484ae1895212943604adf887a10fc13e4add896e1a4a56dc65306392b66366897095af12dc4a24ad585ea1a14125833e95a7183435f4ad18cca1a3a567ca6910a12b36219843d0c652b2e0a58ac981ca03f2563c0e514612b1625b8ac381ca298a560c2d50586026255fc5ed0ac92af64cc8aa8957728c424381ad033a11dc23a88ce95732a742424ab78d9e1844317471181221be43c68710956b17b40e88564935f185c35f4785935e024237fc7850dfd0d0e1a1865306792ace14085c70d1d23ce169816b11e52ac60d78802955f10f42764aad895212ac1a04aab8812104427648f388da23ca549c5f30c652a165428a92878b0e7c1e24aa986c20e3a553c5970c2218d2552c14b071d2a8e30685e10c652a8628d817111d6258c30a86c2950311a45404a9f8d0a106a54ec6470902155a54dc5c70ac9157e0e8853b0abd2a6625b8a68952f11542288578952b07ec18e4a938c6a18dc21e85b708352a461a38a8f8bfe1aba546c4a7094a12424fbc65d13ed2a2e21b843307e12a262ff8900950f0d8c04c4a53836a069c3f349a98da2164429d8a53074211444d3846313512a0e541858f0b0a1fa2542c39f07420fc2541c7dd0b0e21fa540c57d0b0e18b4308884c94ff0b5c49c4a7d86de026253dc0cf060129e622a844f0c6929de17a834094eb1a4c539c643090929c620c84ec94df261447a44f58b3a156a278c4f5081a13c24d6c059135929b6219863694d718fc1804a698cca1a4a533c53b14a5231e341897090531a0c41488c694cb03945124a63930a0c02530c36b0d81297e29d853d0c3929762df825094b70b6c52cc05b0451295e33286b094ab1e3436e80088e8b1e2c3a24a538c2215ca528c0b90056017a527c0eb144b28941804a4d8cd6292e267869294930c9418a47598eb2101a523c2f1062529162e386a0948716fc3184a4181ca040a51fc35d063928f629a8537119d28ee26384869467190c2434a1187562842518c303144b192c24349f583d615ba4ebc38905830b441608098938f033c4e946fb8df602424b3c0cf01f92596297856a917719dc10f88a48617045c09d421f843e0c2c33b8873113619e44b287ce861719dc18589f50ca6275c186475380f609fa185c6770ea61fb4512885113ea21cc44d89670cfa19ec33c8a331176271c1858a31056628ea518c67710e6226c512885112ce28f40b28a311159)) (q (ReplayFast.packedGroup 6 0xdf25e3c37d05662f1a5f1c0cf01a6038c10f8bed02ca0df415986a11222171c0cc8be30c7619041ce8bc7174a1564373848307620eac3af8bf588ba14625f1c6a10b8e15545e3c6c7178d082e1058be313ab1b1c4ea4bf38842107c2464bf182b22de41a486fb0e12043419980ff008e1b840be818304292fbe023810297db1b1c3d74beb82ca27e45f0cbe117d31be437f875b0eea1174280851697cf0e8c1d2865a8b6716cc3264be58eb22654376874105d2219c1db4be394162f225f0c2b117bf0d241bd4bdd888e112c28b4bdb885212325ddc047004a086a105c65d0ce22ea45bc8bb917aa082c1a686b10d5e2efc36f8bb714162ca4302860309fe1dc4384875717b2192c23b8bba97b3121c2138488975f1ba43b784da96532edc594420b975a082a5bbc71b03e5082e10586d509471b4c424420b81fa1974338820b06a61ac4357850f051e121c325832c841719745ea8bb916f219c45d486fb0416192c17482eb090e122437084c5075a0ecc5e7420b8cba2ee43388ba916f21bec38486f90e56056c5c98bd50946191c23b810d01fe011c3708baf0daa2f642be858b0416212c0c48b7704621fca5eccbaf066608c40c182bd0429128e5c98bd51752121c32684c50a1e1d5c2d686ac821711d408584c1176e128a5ebcbb709fd288e177831f061e288c1864bd587360e5c2444bb197622f5c0728bd497af238c5eac6c710452f4e0a8834b06ed2f463698888979f2de437c8741076e2f3602380fe97970ac41a4837497931b543638850978f20244598bc58bee1a825e1c9d317552f063b884fe9777043459f4bb98ce2051407e4bb18cba19c45d8834d0dbe2ccc35889f30f2e203c3da87ef177e2eec06780d301c604fc03a807717821b845e184fd17712f0e40b87970ce22ea437d828301312f060bc87bc977f0ae40b0837a977b054407e4bbb93e6282c5dcc6d310352ca637f8b28976f11d424c8486976b01340b1810097672e943704bb193e61b544064baf85d205f41994bad809a03fa5d5c6f90df61d043708477090e122421383b6828b050c0a286b08e231c440b44ba9889a112c3564ba787360e743264ba585d22e925c8c67109fa2e425d2c19f0a662a74326454d833e06c437084770c9a15342444ba393a621025d0c7e1001a003c3be4b9f88ba145a5cec3470d5d2e6e4038b9983b2071c3fb4b9783961fda5cac34d06e928d62348a34972711d425c848697230d5435844f5877613d25c7c0df01f92e3628486bc97170eec2c9855a9713037c5054b878aaa085429681e70ae92e1603d830a970719e42f186a0965700345954b81869a1b7a5bfc9950de92d064228b40965b00345964ab1834e2ac25bec4630c6d2dee2f4869a96f300fc07f4b778bee1a84327855b0aba00ec0e487da96eb0d3c1a886ea96e714bc2c1855496e311744ca875a96df05941be4b43902e2d0a5b6c1ab0aa92dae06780fe96d30eac1f44b6782ca05643e34b658396077c3ed4b6381be13242434b6181b203b44674b5f8756155a5aec6ed097213143ac4b5b88b611645a84b598a5e15ba5abc58d0756280a597c00d165d2d562f886a296a7024437f87270e1a08ec086833496a313e427e890e969f01340b18102969b08c429b81889697011c10b4b49856a01941354b478ffa17bc59bc00d166d2d1623b84869687003c00687bc9683003c00687da894312840864b31905e2cc259fc6710d5e0cd414785b1167302443c3860696632ce45984b3d81e204fa585c58d16152cee004872704752ce634f86a30cf219ec2fd800c966f003c3bb4b35879a15cc32a849096670acc1ba4b318d3e1a8c33c867b0bf62cbe007891a965b003c3c74b2b801e217a594c77509fd2c9e1d6848c964b112438183ca9647171c2aa44398ac2157421c83c2964306ac10d4b1f914e162c3f24b1d8fbe1f6446b4b1b90c222243d388d69633199452b837706ea1a4c0a2849909fe02a458bc6ef0ef12c561ca876511ad2c4616986d9071d2c3e34384b4957b14f432d4aa188d21492542c2f9082925f60888687136d24d617282e70dcd21ce02b80c490df1a0c49a486b89f21d6437487010dda219e299864c90c71a5c34884c309ae199c371485b8f6206bc3e44859910e091c125800d10bd215612182470ece026203ec03500f920fe52a86e70e2e1b8c2e781bc902309f413c85e10bda003c00681e488371b3c55e43cf88a20f3a1e5c44907950f2622483c887970e641e543c987320f22007c00f08350036006841a8023218c00847f790de00423edc83f00211ef640880108f3f21ac008478f8f7a00423c6c86700211e2e43980108efb1f6c00847778fee00423b5c85500211d9e42d80108ecb2164008473f8f3e004220ac41500210e861d08010872b0e5400843a387460042205c40b00210e7e1cf8010874b0e9400846ed8e7e1bb2398c73f0e611ca639f87288e2b1cfc38a470f8e7e1c3a37bc73f0ded1bce39f86f2880f1ddc20340918eee0242004c77700111d863bb87608e3b1e2c38e47058f161c123a5c78b0e951bf63c786fc8eaf1e3c4be46e18f1e1b823a1c78f0ef91cd63c7876a8e671e3c3a146f98f1a1be2390c78d0e411c1e3c6870688f31d9c23c47018eca11e2203c757080d0bb639a82ec8dfb1ccc17640918e02024237cc6f901211bae37e80908013) (ReplayFast.packedGroup 6 0x201c03a807701320aa424088b90db619c4358810109ee014c44084931541120608280e301a6225443687ad0d9a22ac24086430ce619d45df875f0dc616cc26284848903038c069886d0f5a2e9437387250ebe120432485b30aae083408045b387620eac2418bf489030cd411d85ab0a6216cc24085528553225c31f86390cba197c19a88b9116a08b453e861504060aa2608cbeb11721b3436788ab1416213a5f5c65d177115361a5815106f509de62782770a9a033c06f80d301c61f3409c813f17d622c46088c51856624440ed880697d704143e682ab112a21b43d68beb1836213c36788b90ce22cac5d286af0dce0a2c39286eb056a0cc42d8823a98370ae41588c5497d7225443687ad0cba22e4367884f05660ae415888070dd601dc5dfcc1b0dcd15365f5854d177e22c25f5c8950f5a22ac36c86cd109e22e460a82b10cba19c41a68b290d6115361558b93169e2fac505884f0d9e22e43388c511656301a13bc54d116209dc0678c5311561b64366884f122222e40cc834d1801314e0678b6f18232fdc4274277912a21b43d68bbf11561b64366884f1172240c60a865d0ce22fb41a687cd100e1ac435781db176e2ca4301891105262ebc07884ff04ee11dc3fb877302f21b9a5dfca0b109e0bbc18f8bf7061a00dc5cb454d912a21b43d6854d01a6038c60888ab0db21b3442788b90cba19c41a68bbf06f61abc62a80f905260862608cc53176a038c06980cf112a21b43d68c5517be213c36788b90ce20d4c357831f0526304418a4bdf82ca2f7a62ac6ef0dd61b9c299819f174a155c339867507621d62629c65d11721b3c5b7884e983705e43fb454d912a21b43d68c1b11561b64366884f1172240c60a865d0ce20d3435886af176e2ca41498603042a2ebc27f864b0a9a1dc260dcb93169e2fac505884f0d9e22e43388c5106a61abc1498c1a98a319c444a886d0f5a1bbc37586fb18a606c46284c538ce222544368a0307621d6429885550b96169c40386af05a62caa628c19f188615325f5cb93112a1eb431e865d17b222e45f586cf109d313e4f9882097fb033c5fe4c4d8cbe15aa625c0d301c62e943734c4981a603fa623c0cf17ed311614986ea98870bac3734c3f912e003c00687f69873076420b4109821230e461f4c4189ee1ac261fc6a30bde177c105867b0d3d30f60d788d498771abc2ff8aee987320c436388a5130e1b544238c37869a237a61ac1df0396217a595c3471839082e4438b2a8213082c084882f0d3e19e433d8b2f185f17bc3514be5835e26ea084cc230212162c351869f0cf219ec3c4c5e90f11042632e810901c6034c072867117521a8c2e38c350f2e203c61785df0bde17c45a187ef092e06ac2ac8a9d0aaa0ec41d5853117c930d635180cf0d3e17c433c867b168e2fb45fb8c3098670ad410d4c318bde2d025a4c4630a4d2cfe4e983b684cb01340ab8102821719c41a982ad0d5e0a4c10a41098cba2f545bc8bb90ce22ea4351869f0b8e19e433d85e90f12099408585f1168e06ac5ab8a0314ba15545a483b10766192432385310eae2f9437d810906a62cfa132c6a30d3e19e433d85e90f12171c2f88265168d1e2644785ef001e00343c642658cba2f545bc8bb90ce22ea40d58a0314ba15541d883b30c8e14cc298848704ca2ebc35686b106a6181c3c187890e3a1bbc0f982b5042909965bc84b9169e1d5c3ac86fb0dee0ab4117806b04c930be2f4881c985b11a457b4c2b88d2149a614c61115dd309e2f48802984b0aac1c74c23843e1a7a5c5c7ef0bf6179c5a1420b84162e2c36a8824984324d43714c1f833e155260ec31f0711306e10a8c198332289e1778a26982f03c448d4c1382a603f25c5c82d104e1e646098b8b1016039460a86d31066059408189f9008e305c1a7835116ea24d4181819d035e2eaa60bc103008e30541bd82b1041a0c0c49a8bbd0dd5301617282e7035a30625c5cc13105e305c06780df01a6038c3db813f027230142c5858f0b0e20d45c5882a980b033c4888c050066066441688270f3217bc2f885e900fe1fc40f1809b056605e46008c198dce2dd260bc6d3141620ca5c5c8370bd22e0c29d8b8b0d4219ec5974c15809a05840814c138d8e20ea608c1990429303e0af83769763071c4ee800e975f2edc24384a397b22eba13bc21500320862105cbb10416033c13b89d50daa24446078bed0945303e3698801181b255c605c1d90021302640081db114d300610d80f906f52fb61a68b32978f026c03f4277978e19745c88c01176a037c0678bf70f72244409f803304ee162c42581cb0fb509de06780e30cba19c45d480df17ee1ee409c80d317da09dc6024c0785161aba5d9c053042d09de41e879b019e09dc2f482ad1766212a5f6c0df019e1ee409c8bed180b1a8433d8116980712e428a4c018cba19c45d48b9101a6037c1a681650d622efc1bd84f905622ffc37d8709021a30041088100980319c45d48bff0dd61d2c04887870df61abc07180d30202014c10483c918021b841ce84030ade181a600c67117520ba459f85370add2ffe01f810097672ecc37d4bc7978e2f2213bc7b912221fcc13b813e97fb03e410d8bfb833224425fcc0770f152fde177831f061d2fb62e387b9122204fc0cc806304ee09ac3f94be389f614525e3c21f02ca2f1c2c58be30572))) (q (q (ReplayFast.packedGroup 6 0x31fe4438c7e93af19ac2e685a70ffe275c3574c7f98fe0b4c5c88885110e1e945a786ef06a61ac42878103008a014c43c88f3063e2a1c1c44c7f819e3172634c88510ba1e94335884717962f4c63886910d261bbc2158c690eb212ec24c889d0d9a229432e834d14ad31a6423866b0d2217342d385c90ffe318c44f81db114a1b3444e8c1d82ca061e4b38910810b19ac0c388cd0d261354263842b097e31a41b880850db21b3c3d3888910c21f1c456875918ee033c06980e302721bb408282e904620cca042c085019e034c0718c7f183a113436c886118f931fe06786d90d9e1e9c444886118da1d645d286ec98d317342e486d918d131f62ec84070efd02263ac87310dda00fc020808101120af410c4c6d8cba226c3e78c5d101130763678c6d0cba1abc1a38c1d18b6200a60ec2d3183931b63e788b3101204fc0ed807706260bcc3c54b7780ee0042042c6d917aa2de41b888890eae1b8c36788ad0cba31b4042804d020602a413b821916ee31a662d88a698bb317409f41878cd62434421883d0f361a4434984d5098e10ac25f87b910921b34428865d18d21d643878c7701a6038c23f86ed05d219340c38333065a051c0864c698b8e17342e487f31096076c48880f118d21f6a63dc475090931e65c98b4f13fe1d5c3ae877108ba146428881530a0131de5d68c6c96ef1c9437382eb08ee19342978b7698db1d6438a8beb02d203f2635c1db1221180e1a986030d5d24363358bcb0d221a4c26a84c7085612fc6358bd318da31c463986cd18ea19741a686b116321e744864c758f5e21c44874c738f4e21844874c71857231be0b0837c98db11344448c630d9a2262635c5c70cd617342d385c918c6319463586cd10121f3c0ed891101e231a43c54c6b8f8e2004604891118c203c4634c53f0ac61574633c62b0b3a27741e14bcf982a2de431f863d0cbe0cb4244834b0df22f3c592875b00a6117c1f34c65914e1b344594c638cba0d343574c5d80ea0c7c5438c5c87cb014c1f249d7910e0d1c18f89d68eab1d5426c4c618f8e03c40084c5f81f209da62ec31504ea0e2262dc31f05de0c3462cc1df03b6315e0e5877698ab111c225851098a70e6c1cb848498a32eec1db4c4f93f2040c2468047076d307e2998c1e987714ec2c9855c98372de45ea890e98231fec3ca87f5121d3006488856311d3033c4744bf1911a21943d4890e97c3072c3be454d800215343ea4aa186ca25c22a6c54d0fd61a8c34f85ef0bbe19ec5d0454d8fd61b5436986c70fae1f9461b87ec82130d341bb408b809e040a000c109114620e404580010afa162c2c785871162220445a854d109e14ec61488b90cba19c444b83cd0ae617fc35783471541153629d854d100e239c62740018116042445188390002313c427889717852f7e1a38a870d6213dc46e4bc3863e26641c949df808e277a550c99915412efe3298312972f0d9418f838c95430e4418f8c4e80030424451808b107200045e980e301a6033c4f98821112a21b43d68aa1117219741a68bbf019e2fec6004aa181c6034c06789f31042225443687ad15422e5c5dfcc1b18a222c25cbc0e301a6225443687ad16de22ac283852708d22204029821b043205ec3738bcb06fa2d4e0b086ea95ef01340804aa181c6034c06789f31042225c44a886d0f5a18ec32f88b50c222cac455816506fa0ae415886f90dd61d6c3738c511162067c2d9855680032ef400047698a7e0e92000c1091146022c41c88950f5a2a840008671069a1ac435784f70ed20ac41498bdf043222ac029852708d222023b4c671069a1ac460a8a0b1651000608488a31072022c5058af71796000233ac3c3037f14fc2b14001914627cc41088b1112a21b43d681bf0026011c08181590f9a000415582b3100e17b40ed87f713ba14fc4738563000716741e14001808e040c0ac80010006305437786750df21da45dd821b091212340d4864b08ea136c5f883fd16a506fe4518c15116227cc41081bf05560acc62888070bda076c140803101e622c40ed82810062225443687ad114627743fb81790a7e2eac2b183d1078506fe60a88950f5a1be437a89f310da240c3e681bf100e2f0c461c19b0462098c130842d00d506fe44a87ad0df21c5c41088b110da095c0ed891101e21fdc0bc8bab037e230a57bca0b115622e457b845708d222045b4c05316d10c2e282809900ea0c2a550c8970c7a197432f8bd9117222d43088aa113f205944558b2b8a0e237453e86c2954322e43088c15112a1eb44408597079a15cc32786bd0a0e22ac0b28b9317c11c9602381b1043519d632186730cea2f643ac408b8212228c41c808b0afa162c2c785871162220445a853b0e4a213c36788b90cba2cac1aa86cf11722204458853b0db222ac5958353112a21b43d68b97154220825cbc0e505c62d3c18181ad033a2eaa550c6cf1172220429d8aa1165719c461d4aa1965618a42ad855d00762e5a392c58b1162161c45a853b0b1e22042be854d100e239c41080e50b1622c42c388b50a7615f42c788810a9a201c47388e3104115366148bed117112060ad8b8e85531b9c13bc21b02f60862045c109114620e413b808b109e1b6436788ab117219745c8408b84ee304406780df0f9a04e4082813f01ca2084041808b112e0dc41a581510a9a314459982ab1162) (ReplayFast.packedGroup 6 0x31f462e8888847319ac11c869286b3169c18f8359173a0e32301c747076d08e604683ff119a0dc433584c7097e134411c85cd18da05065d6814084731cf411c8ba906b108e639e8beb17aa31f42d485ab0eba2eb45bc83710472011c08186030e2108e61b8860304721bec3848aec8ebb0bac23b864c811b0ffc046866b119a1d7434948fb85260a2c10a475d8ba2173c2e4866b098e12fc63680cf066a038c06983710eae1b8c389875d174a1b9c0408169810e05a45ff43ff8cd623ea046c8cd0b9e17242e8866b179a121c2468c010c7a191c23a83ab07fe1124226808d011e31545d4856b154d0ffe243847518022f545bc86e307fe306c5f5cbeb06b12f3646685d10b9e172426384bf179a31b62228bc2979b2f541b88c7706b11d765cb8c6c82832f543ab80fd0eba1c4c24481690c96050c0a0832e8ebb2f345ea89950eb93226145875098bb111c22487fb111a0f844978874954f306c6088889113221d444882d308d22a9a301c60306b1313629885528e7b19741acc31f172e0e4c1698808866b215c3fa8c5d0f7508e620186fb01221c24370873d021a0ba429c82390c9a0cd432e835898970c7c1c940058a9a19ac00286929893183433f86bc9803013424681030aa202a410d43ff98a60ffc06980e30dce08de174819f0a6608da1ffcc53090e12344eb864b0c8e11dc2a886e7046f07a411b8188800b153464485c70cd6135426384bf09a200142e885cd07fe210c41e879b0eb22a8c38a804d056a09dc10d81a918921bb2551c6e31546034c07186e705d208c4199814706592a8e3ac80fd0286050407f8331065e011c11882eb0dd91c563ac87150dee1b8c3778169055a03f406980e311861b9a1ffcc7117962f4c1598bf107fe0df213ac449088e09d2394c44d089214b429d8c4d11210ffe5fe8c1b0f820ffc394891103be1d92394c0f10ec90ffe2248447039614fc13ac5630aba0e9c2ce83e110e900162a684d1097e131c26a8c890cd6021413a8005108620f43cd87b910921fcc428865d07fe31f43718c4b18ed0ffe2e385a70b921ab442584f703b631ac29380f108d2118c33a87da8617169c63140058cd616cc6388bcb17a60c2c1ff80048b6711346318898800b2f4c5e58c7109a212fc26384d50cd61c1c60d8c75019e19741a68139020a00143ce8b1884eb153426884bf098e1354644808504ea210c41e879b0f7221243f985b3019e034c071848318d6244442581990b92155c23ec6e30a661b9a13acc7117962f4c13a830b89a212fc26384d50cd61fec3ca87f518221bac37f85a90b5617243868bbb01a6038c373810d179d09d66388bcb17a6324426884bf09aa19ac1ff830b019e120c6358bf108fa111c22487c107c2244409f8875033209d4234893f154e224223ecc6b17e211f4383c7910f76243a23ec139020a00141ce8bfb0aad00164878759007e01040028bff0e52086411d837306610c2e2e38c1b0f820c2c5f885d903b61dec48887070e4203c43b281790a7e08ec600430b8b8e2a8c23e8a0303320c2a595c61116552a8e24483ab185a21d2185c445122203c43b289d310ea11a42938aa30a0a0c2c1618bb087ff134425f84c709aa19ac1ff84030b5216ac2e48bbb019e034c0718c6b0f921ea409c86eb0dce04145e7c2e906652eee5bc8bcf0dd61bfc3868aed0912193417482eb0dce04340238bbb0662324e1b981029923134425f84c709aa171c33587a711121bfc639870d0b5617244538c091222318429f8c0198022bb6325847715d93226466854c8b6721142d985e11546115c234884100a60fa41d383ab1096076c29e85629547149c55182c3061516ce2d9852708d22e8a2d9c505170a2d02042c54d010a20c42d98b3f967e202a63cc2d306792cfe07288270f320c1c4f88a63035a06740d7864b05ce134452a89eb0ebb1d0459f45b3810a20c42a685b30db21b3c4198ae5107516ce6448085104a20c441688270a9a16cc41a875d14d21a4c53a883b0cce19a421486cd18fa20cc633c2b316dd1d76412883109aa10ac3db8c9118ce17343f845b398e220b441385c90b9e3244534869314ea20ec33486cd0eae20cc3ae81650b6631e2648cc71105a209c3cc84c7097e20cc366883b191f3234487815106a20dda646c2b1069e0dd2645c6e30e960f22644c085106215344c886971076131c366883298cf17b40ed891101e2305c29f88e718ce158a643cc17027e01dc48d4c858a8608042ba4c83861a0c541798c1698ff076c18649d7876606c450140858a9a02144eb87a510ba221440c8c7f051b0b8c33589cb11c60bfc4a2869101a203840ce842b00121b9c39386e3093e0ccc197828d047532064238c4385c62f2c5e98c7111c60bfc37d80d101c2310a63fc2e310ba1e94335840518fe211c36788a50cba264447182ff0b520344070819d08f31934376847898ff221442e87a50cd631fc44e86cd114a318c2d3899098ff0b8c0b2830106fa034407082b905622f4c17f8c698df6310e0ce86e093af19ac4f986910d261e5c4078815098e10ac25f881b0db21b34406882317962f4c6388c630b4e243a085c24104f502162a6866b010a1e9442e888518d21b64367889d114a19745c888cd0d2610ac26784bb0f8a275c3ac86e318fe1ffc0858bb50ddd042e1a9810b045e066c0d48c430659)) (q (ReplayFast.packedGroup 6 0x1e6441788e70fe20a3426384bf09a220cc23c883b0c1e0c2c412460f8cca1a442e6835888f311a441786cd0c2230ac31685050bd61774597428d8e2a29a441d4169800a161c2c7858b0afa15340b4860f1032227c43c88a10a760a3444e8479125e1ca64e587fe88f31ca4423428d85c6221442e87a50cd630a4452865d14d20c0425d828d01a2038417f8691033a16a423c4729910a21743d28c428c1f19ac2c3858f0b1615f43a38af30e52183c4f98691102e204c40f881b0b8e11a436c862d0a4e269c2ff84f70d5a208a307c57d0cba183c2be873d0ff626a454147fb8d9e30b23a3c66b0b0e163c2c5857d15e61ca44f986910d261e5c40788151026203440d842b097e31c45e58bd3121e169c63188230e8e30b2307c60f11591ca64f9881c8c1f19744fb888308d2124c4e283cd04020fdc1f8802f073d16ce26a8a6885bf1bbc2ea85cd097e1d620b4c54d000a161c2c7858b0afa05a416f889e86171b645e142df914221e429d866b061505a62a6800505be19ac2c3858f0b1615f42d9860f15e61ca45cb886707fe1a4434985c7097e13443fd85cd02d214ec29e8a83115211a431b862d059218720b4c8670aba077c0e5876b0aba072c0ef837109ea05a42348c2b0c5a13dc2ff86ad0f1505a644488610f8e31840b48bc7027d1fee3fd87f50ff220244008c7d1856169c48048678cba2432394c88f17850fae1f5862c8c1f0b4c62545b38b16163c2c383710cd61b3c36c85b315e622b44008889163e21ec45488610a7629a426a84bf09a21f1c34885c70b9a30ec27a816903be072c04d8c6100fe04fa2d9c6d90afa095c2d98b1f10f622a460485ed187516ce16985b303b6239c2f68abf050214ec29f80350f3d16ce26386cf14d222ca185c8c30d210b7e2a680050cd6183c4338693098e12fc26888cd0b8e19ac2c7857d05be0c2c4208851109211a4615865d151218b2185c66b18e22f2c5e985b306162fb42e68c7486173044185880885bf171c2c3858f0b1615f43948a8118e22f2c5e98aa305be201444887ab10d217344874aa39002173451a4a818b1e2104540884885bf14ec30885750c5a18bc237829b05bd28d64448c72921b22b451a888291a30f3443d48c38b8e230a433c54d000a162c2c78587119a219c2e3857d121a2104426853b118730ec2ad81df03960e7a433c90d109520a626386928e8f1b3439ec87b11521c561e68a668c1f162c2c785870cd615f412b86930d22131c25f84d10b8e183c38a873d111a21943948c7d061622ca39ec1db18d6239c55f853b0a7e00e43cf47298afa21f44578b1f08d218443164715921a183e425884d010b14ec47340058a9a00144188085167d023641289bb034e31e43f84085800a0214307808c8e271edc382c0df09aa2aa2307c82f1785033616888f8811b153406686690cce190c0028825106220b44138799011a1a3453a84870852008c06987590dda183c3f882b318be0df2307c0050f3220c42a680cd0c860234346848714ea008c41688270cd2199c214875901a61bb40bc80df190e1eda046c0050a9a0334332883b10621a5c263808d1065033600288310a9a1a4c26884bf0d222094638882d104e1e6406687f1056617342e8837d06ea277c4ca875902a21d044878bfd0522086410a80530336314437684d988ee1222066c0050a9a20c434984c7106613543db84d1097e1a44412882d104e1e640668359011a20ea1accc71191d03362e480cd10690cd62988b6c866301d409f4141983e2342066cc6b019a305a046c005010a0232066c1c7001617b429f88e70ac616741e1840d17090236417850711ba149c53e846310521b02040c60f0c650016002854d0cd6021404680810f4a2174442881905c60a340668690810315340428005011a0dc433589f30d26203c40a84c71036020419887ee810319ac34984d1097e131c34883ff0ba217340a080d301c60202198c81716220d94411865d17bd0aa61c6839305a2258a077c0770f79023604687a510ba22146408818811b19ac4f983ff0d261a443cb880f102a203426384bf09a231c45e58bd30df6243c38485a90b5617245dd80d301c604345e786e0800b0214002808d110e2f0a066c66b0b56173419687ff068e23b2046c005010a15344238bd30f4a22146388bcb0df21bd433586910d2610ac37d885d05f603bc04685cd0566243c1be89030936127c4ef833105d6033419980f905510cc646186e0819b0bac06642a984b6086a11cc0f110bd023644f884717a61e944428c71179602443bf85c708561ffc2ec81db080a169c2d48c63011a033c635408d8f4a22146388bd317961bfc3b78239113a136404681591206040c10480530ada21e461d88a0847322143d281650206014c5f440ef8f4a221404887270dd61c14215885d0cd617242e8890f098612ec24d849f113a023413a823b04720ccc32482eb01de008c010855684eb0ba4433423984760cc419982eb0dce011c6498724811b221c32e865f114a2cac45040058a9a19ac0428005119a023411c869301c6034c06783ff0b8e0dc433584c7097e1344241833504ae17341548081088e11243e0888d0e5222241f0813f04ea21d40ef859d08d213d431b82dd00fd0aa642b8bc281031b8c0b48081009a0ad415441698eae1c4c0b48aa30e290cd639e833506b2) (q (ReplayFast.packedGroup 6 0x2cba435c44b10d52eae5ea8baa9653112c5944baf88962eba66acbdd19a9310631e8c4096b7112c5ad4b158e7e2c525a8c44b16a124ae191892a9917112c6454939864624e263ac39719b92c7644c8c748e0f1f043834001840e00024e4c793163926b64d689c8965b165459642c586460b1265bc5f3196d355e3348478969b0b8c4804a1185d22d322c0c5811421345e2d08d169a171b3c6854a138a76284a27ac5eb09e92c960218b24968f17c45a34cbd8b2e32f2661c5e91985309e2f88c269aab1b545aa4b378ffa2cda597c82f165d286e3428a1a80fb10ec03e4d5397f204fa6a5c89b001a352a6a8c1930409353e125834491af014402588d69a9b0ebc0dc85569a97226c007878a9a93179c351427180e200ec016826d04e20d040628443025204526a3c35f068a06341284d4585ae34126a1c0e51a830eac2444d1d86ba0bd418e492b94fe07f42cd8d1d1255322e27c8c8a935b16844d64d1d8cae07f42cd8d1c962316545884d3f8bc61a72162c93b03f60b1469f802d044534fe049805f1275089e67d805f044d34f617a81fb06d20c7269dc4eb0d4534e616b8057045534de1c5838d058a23ba5acc0df140916d62c08b58846b08d42da4d3583a600425afc5810a5e2d7a699c45b02ce1462698cceb192934be22d83e89a5b1a0c1b586be9a570e4c1c5836711dd34a60e18d2783a61fda692c36b12e1348e0fd836f06392786111802d04510bde17b89e09a430b8c68fc0e50609347618e822900b62a1a68dc661069e346630286ae9a2f01640eb822a926f0bcc49b4d1581e21f6a689c67d05e20d024a8c1d512a1344647783889a1f1cc43ac4d0d86ba0e2a685c3670c2a1afa684c45508a61af2683c5b70c39341602d822a9a07059c1b9832d02fa0a1446b4d018dfe1c34487810d0ce60cba4dec5e9137a1a74327856299ff141434086c0805f00bc1e24cfd85ee0e8267dc2230176089a67cc115068933de3328a4a965b14ec0eb81c5074215da3e1c7c3165933d636a8916996b166c65a4c4188e6190c62084b4943719f43438c3e922b1a0448a44418882286a679c1cb12652c262f08b0899e328cc3474cef8d9e0d941c54ced835e0b9c068830299d7199c2e4869099d317440da8c8099cf12243238552897b12f427c851499cb064c110447d8a6211f24ecc9d91066280606e8a0099c7133c670c0dd14c531de1d584d514e927663cc8827105a276441c886399be06940dc8c770602035437388630b9e17243718c978986325a63bc645130a24d463b4cdf860e0bfc06a80e70c8a0b944c286e718ef1a4426184d718ed317e0da85d105fe2cc6322869093b3276441286d701ba0c1c0da81a503721fc44188b31105e1e64413882d096e139426f8487091a2cbc23b84750762317a66eca550e820ed266dc61b06ce1afa66cc4c9149d335e05289b099ab0a2428c8515015a05243754cd38e3a1baa668c28b050e15b24ecc0dd13b1252e363894a999f19244724ccd834a06e449a86e1199703541804cc985fe19242ab4cc5835e3312663c1a50dcd33160da82ba998716444ac40858b220212660c4eb0bde1a8265fc611195d32f6305854115dd32ee16c8325044532e630585410ae9246e190891a996f0b3c4ee4cb5879a15e248dc91b190532ce1b2838d131a0e2a658c14b01f9299e2c88a66995f141c36686bc8147029c0518516995b141c3614cab859e18ba654c1a1190d329e33385cd0d21329637487750a01250e26389431475328e2638514994317240cf88ce993f034c07186e0993b12fc48740fb819e03ea64dc1990445326625d8c978cd21a4a64ac6930d2210ac25d86e299270ae45fe4c91860e0bfc647c0e11269321e37d86eb0dc224d4068830099032bfc17f42c182d62a1c1604c778b921b8a639c1af0ab131b60d7830698d706641834c6987720fa2631c34f06a2243a62fc5a5119d317614082790b76095247bc15b11ed315e1808b13060d31466388b7498971a7c31386a0988706641894c2d8c5a263431b42c185820e2a615c1a7043530a627b851697bf2f7c2ad4c178df21bd40354beb8cda2faa600c3af12692ff60b3837c97d719bc48743f38aae01141f94be98cde1ab214ec6370c5a0a7430e49fb81ba27ea5b9c1af16e52d8625c84c516c12f7e01d83c2979f2cc43f84bcd81ba0c1a5e3c16506f52eee0b28bad80a604025cec6510d3924e65cb8a8712720e2a5cbc16b05ae0e4a5c2c6790d392cfe0da8306965717a434e89bd0c9e156a48dc1d30386246a588c53b0aed2bb645d8b7a954f014c1f44aa38b3e254254fc15506ed1476230844289e314742784a81853e2a02549c1b906052a2617c8a9e9503064c12842c785b60b1a4d4c1cd13650fce1d383f2934f014c06f80fe925f06b463447038ada15ac0f687030791011e02380db0205240606e8300866b172c19a48c388ae18c2433c2d508ce2a4a30cc6190d7d1fee16983928e8f17445b6473d83b62afa38ac5530c8e1212387c53f11cd16b6196832f0b560434387875888f312fc349430b83be315a146c30f062a0bcc0ed81df0eed083e0ef80f282d31f2c078879e811b16b432640058a9a00142be858b0b1e161c0b48799104e20b44188835105620dc146880b01ca1c5441d808d18e20c1c18081ad041e24d45ba8374851b14ec415882d104e) (ReplayFast.packedGroup 6 0x317c44d888f0b3e16743f08877191a069c47a82b305ca0b9c1ba821b06a2235a3b3c08906b2205c42b87a30ece224c28684511b62226c4c8842b16322eec3b98c91037206b4447859f0fc12eee25f8886963336c444d8991085612dc6da850d0c4e215c3d18411012a104c2048bbb11c60c041838b2f126a06643b98c9714772c643e147738ee6199442b844514752eee0728886963309ec140807710a928ee37185a70d5e1ab41a884fe912736cc2be8359102e222c3b38b190fc2167c2cc85a3111e224c43b852f1a9a28ec6224b1981120d6440b888b10ae1e8c2228b1911262eec2ce888f1a6206bc17f8307127e008c49a4bbb91162eec43b4b198afa222c42b87a3088a16442cb888f10ee34c40d78ccf1a9a24d417f47679b661a4a307c1db148d0d6663f80891b660bbc44584510c4e1044209840906b21f842cf85a30642223c43b860f128e1ff40e683110ece1f0c63b88868ecf073404a80f100be1d9c672827a8c1f167c44782cf128e1ff2228c65d08a21b3444d43599b66222c42b87a3088a104420984090d221a4c2158db11136221c26a84bf0f860d6430787fc86b3222c6d98693096e36d46d8889b0c4e32346d9869308560bbc42b87a3088a1044209840916320d345978dc3111e17241ac4dc3812a076c189827b01e221526ddc5a709fe1ab26dac44f08a60aac315837d0296149a6d8c627089e114c22a86cd0c661b0c1558dc298ff36cc63f4d7d82ce1bba684c4c7075629d2044c627089e115442280890fc20b6431986cf0db21b5444d888b112e199463fc829110d311e0e78d7c988b215c3d184451a6224d41804a3b897614bc32f88570f4611146748d4d1a6233ac348893505fe19340d280cb107d283e0e68a488e93069c54b80e1060d02262be8845141e222c313844f08aa221c6848817063e0bbc62287fd05a631fc3198cef111e1b5444d89d7112e19746d98b050b9e172404480cf1b960c52044c845089e189c22a87fd05a618cc36a8897098e36342be8857088a2e4c4ff8a3b01121d5c43b86470e92165c1e489f5112531166238887169e311444b8db31051311618f88870c4e215c3d18445089e115436a8dc11b7a288c319889b0d46289c5fb869d02660aac25b8199006e198c33e838d042a277c3b3882f068e36340bc8b910d5e1b9c6224d09910e039468487fd1a6f069c1834d0981ca2114313844f08aa0b4c31986d5112e32c419e4a9790ae1e8c2228a6f11ea329c25d84cb1841283e227862708aa1b6431982d30ffa104420984530812283c44b8d370f861a8c25b888701be288c40b81a71461283e2be86d905a61ff454b889b055626442e8888f0b3a21dc029821b0332069c6dd46278b8e283c3138db50bd2225c6d88d090cc61a42228c45108a6115432e865f1136224c3618d090c9e0c6c2bd4dc18cba37126dac88f141e15f46da85c70822104c6e08b471b9a224c2cb81ab10ee114422a8b6d0a5a15ec0f38bb29b9b06ac52e4db98756156254bc45308aa36e2507cdb50b8e114422a8dcd111e162c5078a971126373c2b9852d0aa92a5e4478a971b9f06640d78dbb944e205a54bca5d111d283e6da8dcd0b8e104450785f11b76356a507c845111e162c2e387fd03560acc52e8893141e2a5a6e6c5c70bd236ec44b4dcb83b2071c3b34dbf82be04226d9c4110826114c20484550cd619946d98b2e9b730d9436149a9864226a26dacdb5082217c46df8d5a9b6b1f846da87fd0b8e10442098dbf112e1e240fe8db914ba224a6e4c2b7121d371e2e389909b8b36f444d4db58ffa36d46e04dc3868e0dd26e0c8971b7f171c6ddc4110826114c204845513221a4444d866b132e2cba6dbc59f03aa32ea6dac41108261e246da88930b8e36ec6db4dbd8cee1b1c6844dbb86420bbc1878937061a00dc3b34db9833206d440b89138642244a6dbc817036a29726dac599152d36ce4cb889a9b63264444d4daf827e03c43b34dad89d6138c0074d378dae05bc2748526972f2e5c4b58d369b3f20742c587d292db091c6cf8b0112d93666072889e96032b04580496d848e367c6cc800b12da17840074dab915e06bc40f4da9958a211a6d3c7e30b16227a6d2cd9f048e002c4b68d991b3a356a6d1c27d04f2171c6d0c1990aa9366e0e4827f0bca366a6cfc00b12da01ec03a800f0d0a260a6cec5fb0bce003a408c27d0be620426cdc5f9001d3666560827c9b2f00ec1cf4d958d3a10f434f492192420c4a538c40f14e1364e178830e9b23039c49a496d82221a1c542896c9b1f2bfc18149d781c6275a6c6c0d31689362e1c2800486bf0d7c1a14c2389d2308a6c4c6831a15361e31a84350c5d096e171833305fe096c3484d85836624d26c1c5891b030eac673407f806201fa6bfc4c7091935f603b82809af71ac414a86ac9af302443c34d778d0a09361af824d067d35d62e8869495a719fc56940038ac6157421b80029ae717742ae4d71848609e26b7c6871adb04441a04ae98b762ba2037c06f027d35ae2ef869c9ad306bc41f4d6790ba22143d281af191e35960d7864505fd358e2e784cb0d2d323e18382ff191e34c26b0c1ad033a1b9a6afc5eb0bba30fa590c58d1641357630a862e9ab717cc2f08c3e9ab3092c2f0860b0b892c3e0888b0e90d72e9c4354baf97aa2eba645c39919153376341867f0d02))))) (q (q (q (ReplayFast.packedGroup 6 0x27dc2328aa112560c8c0fe85990daa0b6411489e100be02e41c94aa18cba21446a188ac927b138c34f446588ca2eea461c67f127911964618cb306ca32cc32f8db51746230c2328ac511421b4428386110d8511964618ba319662a84340867f0d06197c23280e51b86238c41b4dc38da2141c361861b11d60012232c6d10a0e1b0c450820b0c36119447585269543230c5d18aa1196537064e388829b7b124c2944db591862e8c31f8cb313e236d2232c4650131366e2728d9a9b6b2a8433b88a295431b445504dad801a003c0084ba3902e230c5d18dad0cee1a0c33f8681113a228c1058ce30f8a20c431c863f13960bfc34887ff0332171c16989dc9b67052c5d64db18b1e162c43e4daf801a07826d6cba30cbe230c4cd88a09b4b11742884d9d801e00343cf4d9b8bea253249ec61712792e8e32e88a493371b3c4cd4a798d9e0f3430885971339285e16e846d14f1230e5dd88c31966285c42380e51746211c6cd884f158a141c32f884d079a124c24886510d9a148c360846b1331366e283865f109a19dc36486110d79285e40b88c31966366c6ce8a1691cb239444f4a178a0e1b3432f88a110f218442c78053195e1b0c50b867f0d0226643ff88670415367631c86cd08d2141c2498add0a45366e4618cb30d9a228c32f85070cee1af430888a09a8f366c4504bc38c22165c31648c38c7e230c4f8889c9187334c5dd8d9d11862f0c4588d471145230e0b2865f196618fc4f888a114ce18442c88d9b078e21e42c78053146e0df43ff82ab0bda230c1f34d9d996618fc6ce8dad13e2227c61e8da49b5b197c45088af1a8f03946a34da590620dac4a54d9d8d16059431f89f10d8e28dc5cb4d9b879a299a6c8cc8f198e34c26b3c00f0ed530c62ef8c309ab31b1c5bd4cb38cba32ca6a3c63f035e0c0a6a1ca0d114934ae4cc86bf1a23185404c4bc395762f0a672c3cf0921334e40b88469967205c4524c7f996624f231ec63d113a350c4534c45913a13a43e24c37915a13a43e74c278d3e179c271820a97fb0d1c3604bc38fc6359c44f4bbb902e1f8a50bc1a7142d2ec63088574972f228c3ff867712452e5633f8c3e965705940804b1994a62ac43e84b13836632a2025c04b1b592c3e0258b9692db012c4b64b0180962c02495c04b12552b060258d9c9023012c4084aab809634aa54bc04b1b352a1e0258da494ff012c68849ab809626aa4dec04b137924e602589388583012c16048ef809623ba154c04b055129f60258b2a858f012c1634a6b80962ec252fc04b17850036025800c801f012c0074a3b80962a1a4ccc04b14f9258e02589629307012c52f441b8096106a4b5c04b1581256e025899891a7012c46948eb809623aa46bc04b12b5231602589829137012c4b540998096026244bc04b1189224e09b813f0956045a447c07b04f22b7c01b813e878317e40ee83c10ac9222e0258aad001a2f9a113c595044d221e0258a7e844f14ec59689ad044d02f605e80c304511cc615e87310e9921de2a086851ab1215e06886ec908b11ec587481781ca29aa3fec4b71aa91f8605c805c8f47309c2f688068843145421085168e932eb422e46278be21a8222ac3d50ad51146165833c889f01f4140444586420c52209c291042910466a38340881306bc6c743a39b220c1a0f9ccd303e50e1e33e86a0812b072c0ef83a2811314cc0c4407f82961532025c08908aa113c313804b0c5a18c4222807f11160aac1698b6f108901fe44588970822025420984090ffa1dcc42282d9070e0e0c36787e111361d2440b866519ee1f0c4438aab000a2c1417885d1111e33cc6d7807f061d1116044889708aa113c313804b0c5a18c415588570f46111436c86cd108a226c22887fd14d20df40b0815106ea2644653834f0baa2eec48744518c4e113c22a804b0c620b3c3f08089112e18b4366889b0cca1b6442284510a1a0aac42b87a3088a29a41be8c8d132231c421581450dde1bec3bc8887097e36ec3ab4767962626ea1accc9f0df502260258627089e1154318862d0daa1b4c44587731089012e0448359112e012c227862708aa1b4c31982ab0822104c2048dbd11362e5459784538cfa1a7204bc4e90d45012e1ac80890096225c6e0888b0c4e104420984091b7a226c04b881708a62cbc33e876703321a8425b8ac7110d20be24185568ecf104c20884091b82222c6de889b08a62cbc17a867d0c4e104404a8767068e0cfc1a08855022a01dc140877385562dba3b3c411012a104c204837506ee0aac0af8a3a88a7215c3d1844505c62e4446a88e3069a19c4197802106ea0ddc0638d02812f225c6de889b1116025c61b882e812f189c04a867d0d3a18ac6e58a4704f60a040188854809702241ac88971b821ff40258817111605943fe86270822025c209844f081211541be837705560acc1a386330fc21b1c44d834d165e19f4178833f064224dc128404b911615f442b87a3088a1044209845308121154025888f036a0bfc18388d50c8a192457f8b2f0aae174c2e589970046226c49a86e309f21ac45ba82b717f9012e2be88570f4611142cf859d0fc221dc0d388f5056628dc1ba82150436059c0aa8291009624d4375435981120d6440b87670ffa1dcc445857d18be223c2cf859d0fc221dc0d382b3152e012c10d47738afa215c3d184451b62) (ReplayFast.packedGroup 6 0x81c19381650f6a081c46f8347069a202c33e82f5068233046f481111686040465e805310251a6634c800094cb00e4079497589d630ba287c321126d047e08f8849108e143c55d884e8bef1bbc5a887631b49143e08f884701ca2be408f8849108e2fcc0cc850f068e19f42fb87d714ca13243dc8e03109606d43f989250be22a2471582808bef047c423884901ca2e4c5f981990a1e1e6c41e8843035e2d3c4258975142621342fb8587090e12346c68c130c8e0e9c6b08e2f0dd638c6148856c9c5b17ec5a04bf3823e1bce4dd88468a1f047c424884701ca143c53245f79092211c26487b9098a12dc0cc82fb035e069c2fb884b0fe6380c7164055891a146408180a717e60f6c22e80550de61d8a717c79b107a210c0d78b4f1ac2212c3758cc30c0a2132716c6a10cf619e45a0807b0ea6277414c8255001603dc4d5813e9c5701dc3ed495189d6138c5a0450f8a1e0c022fbc5c70f3620f44218951034e212c2fb87f29c5319f434f4e27876624d2287c9890a1e03f26e4cca71b9138960d781a718f930866538c209c4710ac2d38a35897e28d2707c64f1ba537962d987c69ba7231416a88f89843298c18084bf1841371633e8e0e9b0b2dec6e28cc2999b27c46c289ba98a30ec42464baf8a7a1572589c4eb0bf61a8208fc11f175e22743d2885d110a228c0b2837d1bca205c155883111be264458985c704be06643ff827b11f2090c48e4baf823e283444488610f4e22ac07283010cca2b0c32582e505ce12fc268830713d626440128551126a29543718717194e169c0de8c510d5d136e00c80e5035e0134029819d1755047e08f888910c21e9c44e80e513e620cc1808307144a192c5ec89eb004a24d426d8b6706ee0df408180a516e9136e3b684b70cfa1e9c444868b0232136c6f08499114e26240da8b751ba62002517c6430cda2eba08fcccd0736373c08f84b7141a22140b288df102e0df41a3834f10620aac17a8b13145e1f1406e830102060b946c7c0a50032321a517c67d1bc2227c0d781b50fc628bc3ff4b1382ca32445ba8a87814a040208fcdcf0736333462a8817150e29943e2816511be332c1be84bd069e047a543c39b199a315440b8dcf14ca20c40b288df0cfa0df428c8347069e0aac66a80ad08ae0bd41a081111b1e1ffc5898c90945f1a2c543867d06820cfc088885f10b2073c5174d8f85ea19f44bc891d0d162a1c56a833f0416217c2fd827111f1349e33784f90d610e6e1cd839713d62172666ca0d0f4925462c581af1b1e15642aa802319da11f22f1c53d0bc51c3618a89371a4d10962cc895082431bec3758ccd0745047e28c8cd5015a0e8c37f86f90e1a1bd4087811f0242039c212825d00d9254629d895092cb15fc4b24e218b122ae26dac4fd1b69387e05685189c3b074c18a44d981b2136270dc44d08961aca6b8c2bf1ae1386649a81a105fd385e2ef8dac9c2b0efc2b24e1389c630c25a2c0d9168938460e3878e9c1f1a7c6ca869d09c638362ef820a9c17120c704c47d0aad380e25b84c71c05381e048872f057525860e389609bff06c46ff4e0583b20c4a4aac5930a7625526bec1551af9380e427867d1bc138062fb84529bff0ecc2ab4cd380ee04fc09b803d0956334a5f0c1df17c137565b28312925f2f2c497481791c6205c46a4dd3813623126e8cdd3199637426e9cc8d1ba60ddc6ea837c9bfb0acc3f845838a5e160c3a34c75885231d26fdc4f51681300e27c8c029bf3286c46b4df78f02182269ac1c31a6937d6370871b03dd37ce0e181d30fb537c60e181d310bd205e01082e3069a19c41978109102e0dd2353c6410d4e15b26f7c1df039600426f6c5ed1bd725ac1404de985ea0cfc6f3c31d1aa30a7c6a84de58f8a33dc4514de397d619326f0c5e90d41377e15b837c9bbb17bc5a14ddb8bd216742ae4dd9992e329c51b8759029e05743774dd783be1fda6eac2b916e9374e0a7815d0dd537466b083a299970b9c6654dcf86a22a7a6e5c66d0dc50e8e1d182fe9b8b10dc01d4b61875606bc5b04dc383ce0aac10a4b618aae2ae45ab85310a662d8255cc3ab157227fa6dac1550a2900ee66185e9078600ec5094d919af61d44356495d8a862572550c02d00760fd22cac65703fa16545504817818e205a6a1c67f0d02003a573c4b715cd07ce02081f28c7f1a0431f49af8cfe26ba681c2dd0c6d334e21b84ec996b115c1f44cab8b3232aa5c6c681171932ce284884499130034007878c97770b1c46049ad9a56266e31680c3818618ba4aec2010aed205e0aa8d028b2b16544d646cb8b4e322231fc5090d8108a631f82290cbe27c445044658cee1b2435e4229996608a4232859903fa18444ae8cae8453197c11488168c7b1b2c33b8c7e8453266c32f822908ca2eec45481fd0b32184465a857510f614ec31e4bbb8cbe2eec40bc81711412eee11484650c7207f46a18cd3102e228c442885d0f4a282c07080d11b222eec44f4d438c7e27c46a1834711be211a6a1c94b04510b3616685fb11f133f616c838a8bc7178c2b14c9b8cae07f42bb89e119f9266e114846503fa0d94191831d0ca6266a5ddc5950a762ec255ec67f15792e8e363869e962304446d64aa183fa33f458842298cba2a8423289f703fa0c8c495888306e218fc11488b9044e22cc2c48ce9124a166464d82fe8453)) (q (ReplayFast.packedGroup 6 0xc8417688ab1bc608ca176c5b314290b361458e06823b058437d40a7814e2ccc1b886a5003e029c103811f1036200408e88ab046610b40cc87c70c4e24444198c610de2012c1bd814b000904761b8801f014e047c40d86651bca16cc357811d106629a45e98c8d18e2388c348411d92da318408e41a98bc236b208ec96d18162442082c1cb12fd029e053819906e2047c00f881b069a20cc1788351069e04744008105035206ac0cd867d114e0c4c6f080cf096e30546c68b1a823b0dc400f811f10360d3441980a7085a06643e3896d18c22442053c01f0d4a0dc411988ab069a20cc08f881b0b661f1c053810512da3184307410591560d441a7880114d231c465384d11469029e1b886a5003e08cc455866506a20d3c10388610f4e222458f88a7014e305450183b10d2612fc48785310b921552053c3710d4a007c11988ab114e081c58f89d710c21e9c44480d3014e134425f8e0a814f0dc4352801f046629a4455401f91be059407e8c1d0d4a0dc408f80a703322b944108ac10fa60d1c1a6880b0f2e205433e82f50682041400f87b5023a1fbc4bb81651806203c06980e3059a12dc262847f1bc220740d1847d0dce00241768dcb0c990b363e98347069a202c33e82f5067e0d3c0b2880f0f2e145428c8a4310262d6c2d28844823b19f417a834115aa0b3200fc16501be132408e8929003e380a166c67d022223141668b429583059468080a6809704d4271804b1582092413f47a38f461f3260ec0a703323072701c16500a937b619087ea9bc706644d94d01820208341be4c39806a0f0a053c6a506e2029a606c79313920ba46804bef838e1df25e7c13105012ce650f865711cd2be60718bee9023090c4084a3383ba37b2417c5ed0c6d029e08f82331116029c46f834715ca0c8417b8a0b0fee033c70e47a381e21fda053c11f0466222c46f80a718ce2b943f5423d80a6163c10d40a782ca2ffc1a78351069a08f43f587d10fb21f7c3ea84c70b660bbc29c8a1f0fce14640538a32847b1e8c264816517fe08f23d1c16517fe20bc3d14a33898e199460188d1121e28be2e4868e91a3173c347482f898e19940b28b05175214642118bb5069e0d4437787630e911e8e0b28bff069e0d441a6886d112a1f3411e8839098a12e4649837d121e380c57c88810f46162c41747a3900e22c43d181db0b3a383c473488b95ca2082151cadf087e2b3415188e0846708cc216c159171d08ce119888b179e1e9c44482ef142a1f9446882b317da0d1c1a8834f106619f419f822d145e305413182610b8e10b43508c17096e007c2464a2f8fca1e9c4308889019e038c0698313031a00440ef88a7163e085410d8a9d009a2c6c60f8533030a174c6f14a1585de0c8449b8c61061d23463d3886111121a2c3f282b306f605840a88a33167203e40298b29145e1abc68d85ff142a22a42be8b1f0a7623442b94b398fca084c10d81e70afa2c7c2c78587115214ec468857694671ac435986430cda19bc59c80f90947128c5194b398426086c14985871671189e1788626979f08cc400888b05de189c419834d0466222c40082ef0c4e20cc33887270fca1f1c3d3868b0d5e1ac4378837b029605840a8800109c613ac6d68a150afa2c7c29e88e6942b086c47d80f916511bc633886b110021c9c3f287a705720ac437880cf177a2ca2378c80105de303418946278f8e19f44b68627162631842718313187236b229cc7b10fa225b4078877c87af00dc5f3423391be05944458bff142a08cc26284c9096e0d3c1a8834d068e05945ee8b6f056e0acc37c86f50a72040c00a83d70f6e246c3ea4539869a0d1c06780e300d60f5c3ea83df85de0c8418743d78cfa0bc419f86a1045a171c1344015802a305a119ca1511be05945ff8519014e059428a86ab0a322f74629834f06a22dd437d871d141604040718c9f16de0acc37883db16b60f5c1ef8485046614e45e74e0985e20cfa5e7c56b0c9607c40c44a1591be05945ff834f06a22f7450a8bcf150e2dba1f1c3e307d216141e54bcf9c0e0df250acc9314292e0e34f867d179d28560b280fd02ca285446f834d17fe0d441a78bdd06fa222c25c84c5096e038c06984831c06145c57c84f7020208445c18e2b0c4e19f441a88271c1138ae3fa8e091005380e5ee84c51c06040250ac16517fe08f446f472785de285211ec1650a32029c0b2851917ba314c1a78351069a024437d8727141604041be8c9f1c0e380c10483fd083e08f4242864b0c8e0622701c6ef0ec6381c029845c814f029c0804c07980e381a6d2c59d0c61304e2c68ab897e70acc5904b839bc22e0c32786510cf62fcc2ce84f511ce2cda5f9c4950ff202146724af980a6163c4fe848307d1222e08f881b15f2059444587b501be2e2626489290206006c02a488b823e206c57c87d302ca222c4098377068e0d3440582f50cfa0cfc1a08977148612dc33e88450bbe1a82521c2c70b46146422b8a4310892d76151861c9487177c52148458cfa21146608b42908b138c422488b9036059440a880f0f2e2e241a3834d069e202c33e888b096e37845ae488b85ea19f440787971036145428c8e2116b620742d28de1009633044454b8991be206a5aec81d075616242ab8a030a6614c407180d316b92be608f881b17122be2417ca0b0a6220ba57cc11f1036) (ReplayFast.packedGroup 6 0x2ea4118435998e214e2118c65d003e0124216834706fa0aac07e8065132229a424184d1097e199407180d317fe0d3c1a8850d1c0e1bfc37c87750ef604041068211024236ec2ec4121873a155a04bc3510cba162c1ce86fc80cb0bc43e6880715aa019203fca6909a219744c8837d020602945ea8bff069e0d4400f850d0946381c5ba8af913f20834104874508f2306c67585a90b562eac1db80b1031101965cc8a348093197400f850d0092048448d806507460d3433889f317a6386c1ba83770d5e1e5c407809701520a2c03f823106b10e8e3db880b1bae26ec3f88199036a211441a406592360484024820717020e8c032880a9237012448d8bef16f1246e32e8121009210b448d8375003e081c1bb80a902a2143449882af13c62fbe06783de84630ba4118898a93c7386c5ea807e9263386c49887f10f2a19c460349318da624c46eb8c02821f2dd458d8dde80cb197406f8bd502b22ffc1bb89f1021e01921d1c15901be0ddc1be8bff02060d441a780a50576381c39683a31029048632e801f085a38e203fc65d09462ca435840498cba007c02481210d16278c03f87b10faa13a41a689a10a9901fe345807f069a2fb41bb8c1d0f6501fe34587b70fe213a403f8a3693c705645c0837d1bfa1f52090c68b13c60d345c083770296153427484e517c224c2024c65d003e19f45f7812100921ec43e98e3b09d226ec6e48a528093393c5f78c71191a012470d837506ee0acc0a887ef0f2a1fd43b386ea8093197400f8bef0da604845a987c10f761e4402487b49c731b4c33e869d0d3e36545a98e389cab069c4dd41219c9e2fbc0ac80df06ee0df45ff8103014a39543e987df0241395606f815902060df4159820d1ca726ec3f74bef8cfa197400f86d317de39462f4869c9c9f19f432e8931003d278e369893113c619e433d8b2e97df1b4c5f742cd8cba0b343574dd789d2375a02cc05b018900f602c803c977b0c844bf42a1854202622ddc6850b750b365de82cc994331ec1ce85571942154a6a7c6851a9d37e64b682f10f4630fc27081111bf139364b68c3f17321fdc125807704fd37e609e807b00ea37e2198c24306622152725c07703b237aa6ebc6d316a9369662387bc902303bc09e8897022225ac4084c4188d23692474c7cd05e216747248dd71abe177427081111ade0d141a382a11882094444b853f039604e447485609baf167408287a31bae2442724c64f09ea286a723c14b13f130e621d8c3896fb2df45efcbdf0ab90e8e07583a3044939163ce87569c8719ec26f8dc89c8312dc5274e3f83660c1a70cce190dcd38ae1dd8e2a9c7b19e464440978da61ed404b87ee9c771b4c3e880970f6131ee25f8c7a9c73177c5ad4e378b02097c5af4e3587560892667c1af199e155a719c4d118f927d61e489f4820f19c408384fd13120cba717c05317e516ee2dd83449c5717ac2b246cb932229a421584990d9532a66548c909c4712ec70e4a1d85ea28721d6c0e50d6a0eb46104e1d8baa17343ac445f8df21d6c22f46fd8dfa1932708c6870cb5358662b8b1a823f08a408f4c57992235840688c569c1f25b411c860e946b35bc51a8d5b13b9382e2e78c629c070f540804de5862a0c3417982389bc707640e3885e9b9725b411c4d738a7a35ca6e4c6d316f5057615c815c9b73068446740978be2025a4e4c64b05fd010e02180410add1c2e2e78552821f19145d4406586a2100406f8159199a1c2c5ba80650236048c260810e92370d3448d87b68b83052c0a8813f139200cc0bc877c87af0c84186830f126e0f5a2a2c5c1032a15125fdc0cf17f50cc644b833096c300340078be684e31f7c5b040db881a09c2013c0db004d362e2c48db884b719ac12d4015807e0052606c6d514f92d863ec8c0c8bef31542fb44db807e136a251c665094511f62c68b6087470e5c1d14027875e009a04ec2071b15005604e8014873b0e7423e4d5392da354a002c20700091a9e31c86a6974719dc5d14d9b8d92366a6adc5f11ab5357e2f48d5e8917191c245440181b20fee1738300824303ac18082e705ca192c183867d06a20d3c5ba83fb0fb2272409083a303661f9c2458dc90fa10fee33e80eb1ba2069c0d7839707f6100420187f517e23724245415d82ba0df26e4c4b717890e8e1d1806706010afe15f80989adb07342224c8386fa0584631466d906a0c840ea8c82894719b43378643094527b63e682f112da2b543d18a3509ce27b264ecc71193a29a2468c4d111a1359e70887b29a0b17e42f28b429a0317c4229411d82a2047260ec4e900fd30160068d669807278c5f04bef8cfa0bc45a989310d3e1a746ca84df0bbe003400781e301e60c4a5f0c6790cf61f0a4f1c4e513c52d6e26f87c296a713a471446fd98e2323437d86fd02fe061410b4b1b82a22d4a29cc2330a72291a560c397073a154a077c96d01de04fa521c053043128d650d8d6d187d1d9e3b389f080cf009449a404998e227c460289ba804f019c0db8049004d25fe2d182c712fe07ec111497f8b460b1c682809892ef07dc11148458da617a44698aa28de31ec40e9878e8c4f07545f0423384660dee0e681c303a61dda119c7d103b22fba053c2af1b91007e00f80a70fca0dc408f881b04660bb408c8a1485db2d9c1bb4233803e029c3f286a506e2047c40d834d1066))) (q (q (ReplayFast.packedGroup 6 0x1fb42e88268846303f426884c71aae033c06980e3194e095c178833f047e1b8c3738179130208c434885d104c21fb4134ca1d116509861308caf0fc909862e88caf143a229a118c68d046108fe4308ad910e108c64ca86f500d60bc419f822d188609a2108c35b1362391439b40678e0a019c0c1c28906f902266ab8ceb0426243a033c06701f9020e6ab89850312233a03fcd570d261a5c53a8c530cce10a43744067868e01fc04380830292038c06980cf002a0df40808ca300ce134453a83b10461019e0c18d57019e0bc40338a750d26261462986970cc6199c20386e3067e1cbc373822d04620aec2a882090111019e06784b70906019c1068211024208c617880ef143e22cc63288c7114d019e17887b100ce1f940b68402842713441d88a748307033c6b680ef9012200404bc68315b101fe0248329002a2ffc4d840678fda1f4434188c480932a1c1be401f8f9e1f1c65f87ca802b1974024806500ce0dd41bb80a902a200543328a69132201fc35784bf09a2169c1458c1b01ca1e5c407890e802b1974033837702a205641ba80a9002a0124032801f0a1a1eb441c886d0ce21abc358828b13c62c6c08e80d301c61b9c38482e909420cba03fc65d00ce0ddc0a8815902960dd40548015009201943328a691322295c35784b7097e13442e384f70bfe0a2c2d380051836034c071807f12922fc404b82710fa9025e32e801f055631042cf81d50c5e18c42ae8a130a421954672407f9c0e0aec3ce8d0e80cf005432e804900ca0d341a78799104e20e42d98a69097e13440778097101603944f8822500fe019c58d40ef86a2329c0538c82812f012400a834d107229a426884bf096e16cc3db88270f320d3c1a8865d00ca1fc404b807f02960584002890f0faa33ac3364097802a0d34024883905de29a426884bf0cca209c3cc834f06a20d1c32e8065019e034c071848308fe287c41a8ceb073a32743ac864d0faa1bb40bf8a2d127e20da00ac65d0092019400f850d002a0dd41bb80a902b2054404b80ef0f5a2084436821301ca0ac415784a3059903be04b865d002a0ddc0a8815902960dd4054804900ca199453489910d5e12dc25f84d10516169c60d80e501de1e5c40780a6812f197400a837702a205641ba80a90092019400f850d012e1eb43e6886d03061fac64682b313c62c6c40380cf01a6038c373860f12da22c43fb858b033e14cc5918e4a8307012432e801506ee056404b87ad02a20dd4054801f0a1a081c0c18807055e278c0678ded0e19060e3e681cd196e37e420c85e11c99025e32e801506ee05440ac814b06ea02a4155804900ca007c3328a6913221abc25b84bf09a2171c14585a718361c1c06780d301c6120c09f80970306304415985c11221060e4b0860f00ee2fc43be83950e7e162c650409785e2025c4a4897b17e1025e10382ab182208cc623833104f500561a8834f002a084c2d98351069e00541098a69097e12dc32e89910092019404b814b02c2060c07280ef0f2e203c3778e1c830705841a8834f042629a426884bf0cba2644332804900ca11e400f409786a20d3c00a8213030629a425b83470cba0124032801f012e01fc06780e50f6a1fbc17a8d6f102201ec56a8b428427197402480650f5a208443680e5137627c411282e5004a019c6438b1b06fa02945204183802a0d3c1a8865d0092019453484bf09a2060c653821302c2306c0728797101e318a109ca6909a212fc32e8991009201941be8bff04be029c4dd880e830719744c88a6909a212fc25b8665002a0d3c1a8804900ca007c28681830296058407783a280cf019c4dd40ef819e03943da80ef0fdd060e32e89910b8e0054024806506fa01fc15580e50f6a1fbc4b68da4802b0d1c32e804900ca00542168207030637b438682f70f45060e0c182f10cba01240328015069e0d445348ca7129212fc268821302c2306c5f880cf12f5084e653837d056e28745f84183885a19740248065002a0d3c1a88347003e060c0a58161046229a425f84d11352304450e8ceb1005060e32e804900ca0054103834f06a20df45ff8a871c0d01965d4866511290056032809706e605840a5834f06a20bc4216801514d2329c4a484b7097e13443838bf11836033c06980e301f20c4c09f819903be072c2e08063042609840c18b14802b019404b837302c2095c1a78351065210b432e8049003e14343d6886d0fd62c6c08e874b002a03e464f819b04ee08f42c5888111d222c200ac0910f0e1c8c3a1865d09462ca4356801507fa2f64303864708ee161c4ef89d313ea1b8200ac23f002a03fa11fc23f0b4e175c2c581ab04c208540c18968847f09ac133819b0b6208fa04bc34f06a201241be8bff146e0adc3f587df0fb229a416f899080cb0d1c21680490cba007c032814b046219945d4865d003e012419482f1085a0d1c032814b046229a426884bf096e2644332837305f60d6406780d301c603e423f8403012e01043ca82190c1e162c3d4409786e60d3c58d811d0e86025a201c7b10fa235bc56a813f00f62e8204bc65d012e176420185a90dce19340c2817f04250d6632e801f009210b41a38065029608c453484d1097e26443328359069e0d4423cc50d07472de460d86ff0b4e1dd45eb86ac846327b440340658cba10b41a3835900920df415580650cca) (ReplayFast.packedGroup 6 0x5c00a80091172308c11fc42d0f9d025e4a785f512b101ce3638b54802f005400b821f068e25cc1a38017002a08fc0b2816102a201cc072822910c21e9c44483010c92192c17182e505ce27ac4d889bb004a0a5414886ed0e9a03fc04b894b115108fe56480728463039400a823e802f01cc07280090462238c00b4231801222543d6807301ca005411888ab02ca08fe180837d05c60a2412c8cd71481074e11f869e83372c5c280408f91c201d404c407f8bde13ac4a64001896e0002039c07300fe023c1a38015043e25cc40d81650f2e20541a583490d8e252c69586c10d7e207c04d84f70a1218343778b430ec610741be85170a2a117425b8b5515da1fbc71b881c82eb11d4243408f868e005410f817502ca023a0bac3470336005410f8973065200241b881d302ea153400a821f0d8e08fe4b98d9515c213ba0e9c2ef0d8e33045d186bf15c218345b0408f92e6023a0cdc2ef002a087c19082f717ce074c4b38310830f066c0f58a1080e701fc0048821047e002419486810cfe30fc1a58349068e01cc0c3814b02b205942a682698f9a139c455407385de0c8417b8d2304d21fdc04c814b058e01cc02b8467018908fe004882100fe0d241a5823f02ca00241a38269030f0df400487eb0566201c5cc818684d30bbc44a87ad040e28b419082f71a46026445a87f7058e34a404d8057177a0df411588811c0e167c71b88b0847f00241a38ad9115501fe1a3800900fe00241a3823f002e20e436386c10d7e14243068d95165d08fe0048017068e0bd41ac80cf01be08fc41087b50d8e35bc13486be847f0bd411f816506b61b1c36086bf1b2a1a7419f85090c2a183400785f104a10d6e17a83d706261fac5cc8a37100d0d660048017068e282c11f42698c1a25d45a1423f9156023e36386c10d7e3654284860d1b5901fe56c80178cee1a0c41c4009802a005c03f8009104501fe047823f0d062b8c03f423f811e01fc0decabb0f4e218444480e50602298c32282e309a2135441987c7137608943488199004a171c6108dd3100101fe00b808f10362bcc00b808f1036205403f408f847e002607280150602298c32282e305ca0b9c26889bb04b22de41cd82250d2200942a886e10012295439b87190e820d6c1db808f05220a241d6806f037909660a180fc847f005c1a382310d06202c11f86810cfe09c45a1423f87fe1ed205dcd57119d025e2b8856d07b20f2200bc347002a005c04b8259002e0d1c11f8349069602ea11fc259002e20b411f425984b20d1c00b82cd06920d2c366867f0d02198c28386c30c2a0264382809b08de0cc413486cd0a0e1b0c30887050bfe198c20e82710f221f043d887cb0cbe161c3488d570d261c1c25b85a90a4e36cc38143318d9a141c3618615013211bc33f86810cc60c8417b82c7066209a63e18add04d10cc6103846f0ca609c420586f100e60c4443982df819e32c2166ccdd04e21c4a13bc96b0c6509c6366850704d7118c27382698d86149c30a889684c7225c27388dc84b3005c1a3801504b2025e41d83490696005441d866b10e222643d78d570d26134404b8809107619ac34885c70d2612dc1ff87cf04c60df40a580050fda0b3c134426390760ffc3e7866b0d22171c34984b705de21c444c87af055609a43f682b9000a022413188b284d30c8417b8c470f15096600b834704b20d241a58ad9017719ac1ff8d570d261a4425b84c709a2171c44488610f4e025c400826706fa052c00287e5059e02ea133c8010f8e1e9c430888905de0aac05d87e50572001404488a718122f3c50f40bb90021f1c103832105ee311c63080ba84c7287c0ed8bce84b3005c4168231047f20cc03fc16516de0a2403f8149194501fe263801506b601fc39d4231868e2b6204bcca7014e31bc4874059858e016200bc017068e025c444822d82ca2f7204bc015012e22620f8c4af022903be0788e04817708cc222877c803b17cc725401785e20d1c00a8017029605640b2801d04620cfc0f88347002e00740a5815902ca0054118825905e208c43458d6f01de2a244628075045a3184008813f03b22abc66980bb11f108b61188ad8832b03c45f3401d802e0dcc0b081510652005400e864f0cc61a0c34286870f5e352c4d88291047e1a442e888b309ea220c037c58f1485007612b801706e605840a8815905e20ca41a38015067e08b403787af10e21f3c4d88d6f0506355c65380670eb21bdc00e85d1116628743f682610f1622f41278195001e244427a8dc084c303c40ef831280df0d1c00b837302ca05840a8815902960054037825995b22d9a037c2f1068e35bc19f822d04ae0ca43458ad910c21e9c4d882830132355c65380670eb21bdc00e85d1114e28743f2806f031a093c0ca800f122213d406789d310f501be1288c61002229c4037406789a2019a118c6830d0a1a1c45688090f9e352c4b684e71aa60846078878a83e322b440487cf1512092c6b78d4b0f16139c03d8b3c80d7065432d401d84ce098c00e806a830716fc54040178e0a005a033c5d50d2d005e0c1837d00ce005415b82b30652355c65382310d261a5c31c86410baa174412f8259042229d40438397020203f46c684070dc6005c041871f0f0e1d141db81f10c120f7422a4231847e329c6ab8329068e13441088087046108fe33186830d22)) (q (ReplayFast.packedGroup 6 0x128e1d5858914060364076812115711286332815d192e382c34844798ba22702233c84b0fe606ac3eb44658ba22332210cceb194e200a1ecc5d10d2d0eb60ea859f0455063e0c5818f06390d6e177831f0639050e0a1810084e311346bc860880af0d6c0d98c90803f1a9400488850f4a21743ff88a3003e1b3444e827100ae2062138c16506fa0adc15788df194e09c437589b106b60384471427182ca052412c84210a2a0eb407080d1097636e202bc1650012228c177832100ae20c43358a4d0d221f142e383d903aa167c18881050471015e19082ef1a46026416d836b145a0bdc18e88a11be2217c0f3865f177a015c43c822b0b0a167c44f83d9020214bc2da83d50aa5007e00488a30ffe119440c801f113a05941be82ab11be317c1a3889f0b3e09c441888cd04be2352138c6830d821afc284860d1a56082c23382638bd618da00fc01f1062141c62488e301ba1f14138836f04c62472138c507189233fc138820a88cb002445187ff05de0c84691809908ca20c433586910b8e23641ec446585de1a0c22ac36b0d7e0c740c1833e87fb37c4186426382da098c1fe88dc888b2c4c613869c885b178400644038bca2eba1fec4e104150afe67d82bf04450f760e2822287b3228c2e8889e87af1b8c3348c9486b724d41ad43ad85fe324432286e309761a4a1b9c6771ab10d6e18080d11c310cae0dc8cc685db03c43bb42cd85ea0f5a090c4c50972120c0904231808a03fa09ac9d3110102262ef8b46803f1a0c692401587561ad2004c01f002a002445c801f002a0f6409a88ad13aa056461187ce8013005400f887111321ebc00482cd0fda0224459823110460dd409a82b11ac1022600a801f10e222643d7800906ee0dd4638815105620222118c2ed05de007c00a87050f9e1674118880901de1cf4387839e85db0bbc00f801500120b343f687050f9e21c444c87af06ee0dd46388b3302a20aac1588809011203bc45985ed03b6277433a878a859b007c00a87050f9e22643d78009040e0b3441189f106ea04d41188645055605440b088091c0e26ec34882830332171c47c8098859b007c00a80168463005400f887111321ebc004813502a208c202cc46d00b10a5e23689e4803f10b400f41138132266430d86be814f11ec08984b4803f029c363801e847f12dc512401f803e039400a80a7043e08be51284b70d3d08962628c50803f029c363801e80ff08bc14b401f803e01fc1ec881a826b00241bb407f803e1ed405384e9129a01fc2ef8b430a0a119430a8621112e149a00fc009003e04d417641bd8bbe1e2209ac0a70d8e0bbc00a821f0d3e1a746ca84e30bbe2d8200fc015014e1b246118225002a1b2461186c90a1a087c00f8507189204d43e485810b8e06f434d42258f7e1b24283826b189206f62728b5a826b366c72187c2814f04d405387cd104206f450688aa831328f42b685b1031106f641089f10d9a0b8c41c836b06b5029e09a80a707b2206c4f881bd05c61a0c41940a7826a029c11f80e5001227c41ba864505c626ec1128691033215442e3825f14261f2440188350d06374a11fc23f0f69099e1558374847f00241bb814b0c221b342838cbf171a08fc33f8b42814f099c053426b8d9a2bc2133c00906ee052c086c6cd08d2141c6de40a7821a029a0bfc837118a2012086c5070d9a00241bb8ac3029612dc46e89991a5627c434182e30599029e00488150f2e203c409881f0cbe16141bb837502a2029c0bf8cd10a0e04320bfcd570c8214bc29a86931c661a42086c00906ee05840a88d570b0a197c4078797102a099c37d80530e12274c0698c9f021a14dc0f5856d042e17fc0be817f132e0cac405426780120ddc1ba815102c2029c703413585de04d43e68267001209ac46f88aa84d7141c366835b06de0dac4cc8897000a098c2708373187d099e6f687eb1a520c3209ac3d905de002400a826b10c222243d387c7075a0f741bb837518e22ccc0a882ab056220040448c65181217b450f828104f6318403a8135048e266413343dd8f8e1e9c444886105de00241bb837518e22ccc0a882ab0562200404488a7181217b450f828113ba318403a8d431a550f6600488de875b28543f2426b85de002413587bb0f221f041bb837502a2058415580a70f661c9c3d882b101121f242f681db143e0a041acc03101e509ae366826b0a0e0bbc1b78999112e237425b84e106b20cc6331869284d733fc28386c304d61b0430686150cc61a0c44b833117420e8e56e800486e719fc1ac435b92e233fc1388b9486b31af43068b61047f139c5a4423186ea029e0338d57014d005e17783211211002600b8015047e208c1ac8015002e002445c823113a908fe00b8015001222e41ac823f043e0bbc1eb87ed06e605944ea423f802e005411f882301ca005400480171172087c51284b70d4108fe00b8015047e005c1ad816505de005400488b9043e0f5c3f68a0b019e28dc40480ef12ae1e2a1adc017002a002445c821f085a30dc3504231802a005c44c87af04610d6600b801506b2208c44c87af06b608c60b2823086b7005c00a8359104622643d7835b02b208c21adc015002e22b4072800911721f3c5a989e686b3005400b8359115a002445c821f02ca0bbc1ad837307ae1fb21b9c5f114710d6e00a8017001222e410f869c86b3) (q (ReplayFast.packedGroup 6 0x207c4f9883706ba34f4475839081eb04fc07a847e82fb19c40be43b786ba0bd419f433792da1e7a0f2c1cf1ae1074e4438388832b3864033412b86561b8a07ac0f5024a04ac07b82d3006e0cdc1c74125824a0d7a0bfc393071a0b4444d413985c629ea066c00b103e22443d58411032a1fa40d780cd10fe128c45040cd8016207c20881950fd206bc2a4884d03a61b5445a858b11aa20dc44888690f56337c3e58c5f100a1b3c45b86650a8e0edc2558303019e03342e385e10be61a3c6ce84b702220d7c09c40cd8016207c20881950fd2152442681d3035e224436a88b510d21eac66f87cb18be201446a883712da151c1db817f03ca0332255c96d0016207c3f481af0a8e19242aa85c71ba623140f2c1e5005a23ca0e9c00b103e10440ca87e9035e074c46a8836849b09340b588ef11361bca126c38d09560e4a0e9c549109a21cc0e9868505ea09320e9c549109a074c42281d306521524426897d1b3a25d40ca87e90822162c2a3800b103e22d41db8ce902fd21ce2a4884d03a60264422c2dd02d60d741c744ab85ba226a0e9c7cb03a622dc2a4884d19ee22d433e869f1b2a1a742ef8d9d095626da0e9c7cb0016207c20881950fd206bc45080eb03a62c0c45a41d38d061524426836103a506562a4884d0016207c208889110d21eac42286d50d9e22d445b866507f60652422c549109a0c8c16c83930a92213420888450f961524426832305b2002c40f8b4d1a1a20da422c3230016207c58782c1106e18e4402429788da024c2d186351a0e0a5a1eec1f707b91e7e03b879e8ea323bc1af8243024e09f2208c8af0a922134005881f0ea21f2c4508411157622d2208c5e90daa34ec208869c86670b8c199453580ae14d23b0c0e11c7d1d4645787510016207c3b088b50bd2114c5a688368ec3002c671881e8ea3152442686d50d9e22d467b88b68e57324c497471f9c0e315c375470d8cd212ec34745bb805a0312135c15715ed0436086898304d5104633d86791b3904b61788d93136604b42dd84108de70b241c546998d161a62136c26d05320942166c2ef0cfa0cfc1668de682d3221c1c9400b8de62fdc379831f001620dc1ae89b3006e063c3cf400b8de6289c00580370f3d002e06788a10de60c7c434800b01e604640b4893712a633cc0cc818f0fd22014457834706ca162c45b89f7140619c41d883350d621abc5db88fb0ea11bce2a4884c86ab12d4607428d8b160a32083c355020d152600488a082d30c5418682f302d111fe1af813a8827238c1718693085608a405d847f10890ede45a88af0b160bec6d58663199e0c1c349848311410c262ee85eb00190af63498e230d210a362e881ab13810a160ac80dd0dbe0c041be8351069e0b941838d8f02050656698832b191d050608180a506f9038e1958c908107020c4278847098e1bcc406879b108620f458286430cce19a46788d8d090a033c07188731096162c0a04083909e211c421883d01061fcc2e885cd0baa065441484c70cd2265453a87411552008c1db4195909e020c3f985d1109617542e68847098e1bcc4068d8d0e1a23744394083909e211c04181951a12212a0cac6f3101a076c4e389108107210420985c70de6203442781950b920a142e78082850b162c4eb884683d30ecc0718a02832b095c425828d0b3a1c7c0f48105061206520f4c59d1671020e42084130d4a1bcc40682570b8e211c427879b108620f4041884b03b6167448881051a29020e263858b1b1a32842a48551015a020c0f482bd04360a1422e8b710eb62e4c37c80f917c50a1628c8153118d07a6395872f0df21d840a98bf48107131c6c681e9050a0a1c04148c78a22146407c8b93194907a60568d8d042a086c0f488cf0dce2e4c3af80f917e9104e4278847098e1bcc406879b108620f4428865d0cca3634463884b0b16275c46886f7112e32842a880ad11c223ec35782890825238626385f716a2054c65140ad82c6013428c80ad043523763cd8843107a033c0788b930fb605e446748c783b6244445ec0cf1285225e46883ab194121ce5b28910908b16a432646f38de6212c42380e511c620944228e550fe521164b687db00ee28ca417c19d05ca0bfa1fdc0d107f502ee20080ba8de706bc379482d85c627c4408c66b05c608a44a28ceb0d2210ac3aa854b0f83126c32645b18a7627ba033cca700ce355c37143c58b42385201ac03508760f12197c1d71a710a3e2cc8c9b145505f6147802113160cbc35785b102fa031c59d479d8016072c00146198cfe186239bc7370fe51bf60108c86851b0a3407886fc8efb1844696473b80f604f419d8b008e6f179c716422b833206d4492822a8e3f193c33f86811bf51c6663a85568e27167453e41218b1a275c6098b5701a60482386c0e3164d1c2670987b88e0f047c42846fd99e61f6a37bc667145d1bd611c87c48de311b431a46cb869a1b26332865d14ae1abc36583748d67162464046758daa26f2336cca70d2e132c371463985c623c21afc8ef04860d7a2f2c67d0599175e177897a849f093c19f45c181ca211a147c353065a0a3c3574571806e1f6a29cc8250cd61a5229bc6ad0d660a245f54535994e3252290c59f105d13be2cc899e8337059428a814917ba2ffc0cd44b582ca133c5348b6f05122ffc52688f70a322f740a480ad1361) (ReplayFast.packedGroup 6 0x49c0f28010832b1ff40f8884905960cf444e413983e21d441af85f30bc22c42085c959109224e408581f51035042e4ac88490272042c1c0819482171ff446681f112b22124165825b03e2256442482cb0b8e311c47780110382042a12dc323071106563fe81f1032a01d451d419595ae04fa07ac19501e907d639381f183e2256442441f184b6206c18f81f506ae033c12d881b03e20bbc18e8365115a123c3f289d30e721fa443d448f83e207d412d881b0b32262a0f8c7fd03e220cc33581f506ae096c40d889d0402318426a894714d222b4367861106ca123c46041f183ea0d5c12d881b113a1ff468e820106ba31840f884d514d222b20fac357019e096c40d889d0ffa20042c183251156229c2e8857f0a5e278c6c0855518c221ec0cc85a31a8a32ec0fa80989157096c40d8583064a0b641ab83ad143200ac455458384b6206c40087e50ffa160c45389e79bde289a4f1c4d519e127560cc897e931734d465d435784b62fdc40d41f18d9e36241ab81f086230bbc18f8310928f20043fe85911aea229a0fcc1c303f2166465d448f891e1b0a2bdc5ff0af524ee19289b292670c9449947398ffa19944008947114d106e2e881b50afe2702197cb3111e9096e400825b065e1f921abc8ef08350cbe0d389bb1139096e3fe880104b6317c453425b8ffa2004114888910c21e9c2cf80570e720cbc456866514d2264465385d50dc6325c24c849f0f8e295c6bd825b068e043c424835706460b640a18a7f008a24ea197c7fd0d160cbc00f8848865f167c19182d907ba262c1628099065e00424c5c32305b2167c4c549c5852a18224e1c6190c2a361c6d6492d8b2214ec49649af8c221afa4d5c4d50d2d267e26a8d7491570bcc00847fd9156256442486d5133e1ff427584e31b5a385c5c249a98b2230324cfc959109222ac36a899f0d3e1a8c33d8e168ffb256442487fd1446206a4cfc6d5185d26762f4887e932f184435e497b8b321b5416c85df0c1618ba4b3c1cf038200420c0c611171905ee2ff817b030215b20a7c34b029e0dda3fec89d0ffa0024424495d8c2216644d647fd92f6257445587e5113a03944b387fd14621f1c18184b705c20b8c35188330bde385c1ae8d6e93170f7468b8010846308c43e5498391360d024bdc89d01ca2574455830106460b8417188330cfa0d7419f81691a1a25d614c89aa92e70e344b8c39305ba28ea3fec96701d634dc51887fd1001259e0cc81af0cea229a4aec8ab12b21b5442449598012227226cca91063903b626c80ed0739255e1c6829b13552556123896d19f12326263869686730ce437ec2b718dd0cee3358691128a096c24f8e1c86730b8c17f81a106022f4c37e8349055e0dd2094c9d70946363446740db886610f403b812905a6223c14088c904860cec19c80db013113f627e81450a29253e4988a270fb5253667583fb18be2614349869705fe104433481a51ad1252e3ed89318012217a497c95b071d1a562cc81fd0aed159e19283928a6b199429a430589aa03ac18286450d2903362b380cc852f159c14b477d8ace2d72166c567059915162b3854480171df400545b18b62002a147c28f001513be277800a925b2ec400541138226002a04bc097001524ae59a800a923b36140054425884a002a48dc5671bd124264aa800a807700ec0054907920e002a2cac595001523ce655800a91e32eec00548eb935e002a461c8c3001523a65e1800a91c329e400548dd92ba002a469c5671aa1089e113800a918f24ac00548c1933a002a43bc877001522de596800a916b336c0054085810a002a14ec567053922be577800a9153256400548a1997a002a448ccb9001521fe509800a90e7252c005486f9986002a434ca670015213661d800a908b2adc0054837990a002a40fcb87001520462b38a828abf157c00548059386002a3f4c9c50015080e101800a83f307e400542018402002a1e6c3cd0015184e309800a8c37186c00546178c2e002a305c60b0015150e2a1800a83fb07f400545998b32002a2cdc59b0015164e2c9800a8b2f165c00542058ace08122bdc57b001515e62bc800a8aeb15d400545778aee002a2b9c57300151846308800a8323159c0c845418a82002a29dc53b001518762b3861c879f159c1e747cb9182002a2c8c59100151b5e178886e8a93177431644a3897e05d2209c215014a085a208c0e115250cde0078254832b19ac1718e350d2203b417f81a50825036618080ed01b206520f8c6830d7e1b0419b898103e20d0a19bc2f903e20d02126c2c31ab9002e00588a081eb0b8c40882fe819b0a9c30e400b882222d4004884d0016207c072824d019a22a457d87cb02de0cdc40280f507060cf219bc009109a0934005881f1376069c25140f58012213406688a90016207c0728411116a2bec3e5816f11c620dc562833701e9128e19187e8849b2284004884d0016207c07284a3116a2bec12687ca89472284208c009109a033445486d70945093606688a90db210443f4800b103e093441b89cb100a0b4c2a447ab834e2f323cfc0dd0b92173c1fd8301060e0b940dc88cf0986298a379c34d02f915260b783928823104445044ab8bd2234c4968b7c8947002c40f80e5144a12dc4f98e29106d10462088009109a033436c88a88823002442682d90012213406688a90016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43440a8707110907c6032810d102a197c3b281f080cb08b444688850892111c03282a910e90d5e234859706230f3424983f0845b14ec032887506ae20542c8876510ea0d5c40a88850ac210e401c831104591d960ef876483eb00e42eb406583ea0194442800911c2210a3efc597115d1f1e2cb8611115d1e9e0d5881e80cb019444c476583961d92032c65d00c907c6446857f0a5e07c239cc4e50d451cbe23486368e0f289c116444d94be05c44ad844b94760e2a0fac1f508961c1c22386d5089a1a7c25b8510889b112c22386790cf6113428884b7185d1c1e36a87070e5e19ec22684e5185d1cbe34f8d9509be1132383c6d50db719e46b546d98b2e11a4249852b031305c404c895b0c2618d2003c00703111b4e1b88c7888a30dc4228447d86ae11f2368c0411be905a619181688a53167c55a411f8daa047a286c50d0db51256286849482e714340b941778a1a05da276c50d09d911c628684708a17143428540118a520042292c5250021149e29380108a47148c008452b8a5600420b8c1710021140e281801089c3138400844df89be0042249c4930021147e28f801088df11bc008446b88d60042234c4690021146e28d80108a0b141400845078a0e0042231c4630021139e273801089cb139400846cd8d9a00420b6c16d002113a627480108c331b6400845838da60042255c6d1002105be0b78010891f182c4d1411f8d8e1b4c08f444d801e00343b243e1879a15da1abc44d00220d5c3ef810d0b320f8444c86110d9a232c247896303e9123e366861119590f86226822900ca2f440fa8229021a0d5c3ef844d002201942cc8449088e123c446858907c20eac442448f85b212aa226c3570fbe08a4286844d0d4a047c16c80651c362f7436a83471549113644c844d1109113e2e388cc889b1124223844d111a0aa62c482a8889b043429d83570fbe043427743578892111c15dc58f00a60f9a154c3ab07c108b60048842821b043432489f111090436114810d111a15fc0f8410d85521f7c2cf822903e2161443a810d00ca30340fac1f51085043644c822d110a00240868842845b0044116884311321b3c0088c55096e2bb444a84c711090aa6114858703e107d6004888483e31124226856a83cb05945ee8bff06fa237c0f286970d26146466a894d0cd2108c02b8c7c83cb05945ff8bdd06fa237c14484cb09760f5c20380570e5e2a1c15d41c18976132c0b28bdd17fe0fec2d281e5104e1fc41eb81c1192220d40cc859f08050796114866b05c623544668ba7025507061fd80e2832b25b41678c471261043e0b2837d11be0a246e78bdd17fe065408741a98012228a0cac16506fa0adc5ee8bff14160384654411f8e0e002408f88a4825704ac63e41918a5a195c6d0831282531184474412381560402085c1af19bd01b60c8891480c7092c34283b6802301b4419801103e2018c44e800910921f1c3fe810b0fca222443087a70246052c4778129115a2be407e80e5032a206c04288a6832b19ac468858b01a632842418a6882732be44fc80d3112d04a630981f100122124169810b0fca1b3c1b388b50c321a046d689c30be615f42cb85910c6621ec453845716d1048e44e81f100122124169812915d622b2036c89d0012048a008c89d0012048c419801113e6206a008c10b0fca01b4456889d0012048c42480630f8e04a4477858703e2095c1698c5b114e14bc00885e1048a09f40988bf6802307c412b8c5b114e0c7c3e388ef06c604e403b8131062a071c008413985de07c46d189db063904a644e80090ffa048c0f8806310920b4c3e3810b0fca1a2c0028c79096e29c440d8ad10b8e0c7c1c48363011d048e0f8806310920b4c3e3889d0ffa1a2c4b6813918f2206c6308123025204dc09f811109d904a60f8896d16ed048e0f8896d0be6302c4ee406d913a07c4031800910920b4c3e386cf1556002442486cf03e20b4c18f8365103623b407288e3027220ca031c89d032a206c03681990ffa135406f81f100122124169812300c60a042e38cf080db06a445387fd09aa037c08c81290afa0024424810b0fca07c412b888910c2280c1d883b30246273c13284a30b922dfc03641238ffa29a445686cf0246052c52f41a98012279c4244129801221243fe8a69115a1b3c0f882d30252076c2f6873d11fe113a094c00910921ff453488ad0d9e07c4169810b0fca222443087a7114e2c7c0948611108a2e346c381a88253197c297848d19e210a42e385c9025218bc0f58b06832b1ff457e889c821707c44b3895910920654419810b0f8e070419281e4838307d404981c112b2212436781951066042c3e381f105962d3440d82a9126602cc62e41f5838207d44ac884903e217842f98dad0d02342c04c41f58382256442486cf03e20b2c0fa835710360c9414080b305510d5e0ca883302162d343e341f58382256442486cf032a20cc08587c703e2258c0f282cb11b507965a6881a83831ff4456810b0f8e16cc44e419592b221240f881951036073449d4195821606540b98959109207c419182cb06ba0e2c08587c7016603740e086cf115907063fe81f112b2212416589910b8e31ac140419592b221240f882cb04b625641ae8848821707c44ac88490232042c419896d038207940ca881a83cb07c46308a0e838307c44b688ef06be) (ReplayFast.packedGroup 6 0x123c1a68831113a025c44f8877115a228c2c185f111b61a8a456c847069a20c417a83470f4a217425087c51ade082c44c84e7115a206244cc8470f4a217444c44a199d61282456c96d1ade22b2247c84710ba123c46748ad8416118c2f9807b1c960e7c221448f908e227404b889f0b06123c43c805317e61ffc2f8845316aa20c45c08c44891f160c423865d08d2165c24788db115a198c33d86af07da17fc4d248db89be13941f648ad8d3617c459987fe812f164445688db08d2025c42e86c891b7217446588cf8d92228a456c5910f4a0d3c1a888ad10f2014c46588a30cca1a4c4c88c710856171c22f83e9074e22a2465c09d0b06247204bc8a3013a160c04b88ca915b11a4456853b09ea228410548ad86a20d3c2c887a510ba103424b88cb115a228a44ec8470f4a2174103857d0b0e163c6d388790a7613d444e84691196228c467820b092e1b241a78351115b31c44c887550dde315c42488ac919f161c2c788a110f1232e04e858316f6123c455c4df041522762c382071b4e14ec2c788790afa211c44e88a30bd2376c45483bf11562064460c1051b2d22ae455853b1bb6081c17d81e1116b062c3f448ab813a242440c811f088a38043e28dbf106122761038da70b0e211c3d2885d113a206415e88aa915b2064455c0850ffd0af633286c9069e0d4464986ef0579229e34286870415227608788df02ca0df4649834f06a21c7a44ccc7118ae1d5244bc6130c611e7629f879c912b05bc52f431188d2165c24983cd03120c4429583f7151600ba446ca3b0132080c1ad41898c320622164c99b05920262444c09d1ca12216452821f80122f2410f869f0d3a36542ef8d4b09c6137c24087ce8cb70bbc32d45498c1615223f9c3b50e531d1433a44b19a8e22920e2c6e70a99045e2ad83a70919027604e867d022e12c444281cb038a072439488250fe620344e587d68e53002440c88310e521f8a258c117013a066433e81df1112002425888189113209446a880c910b19e433d811708160fb243dc87b0012206243dc1d507af00243f1406580ca0f5a095c0650255042e032810a8273019409c40f580ca03d2431c06510c5036603280d881db019407642bd80ca0af23cfc0650f3d1c7e032871e850b0194142433b80ca0cea29ac0650a690ce603283388e57019439541f380ca07ca05dc065017519b6032866c80cf0194033482d80ca20b229bc0650a6d21d60328b708243019409044a180ca1282003c065000d21860328ca09093019470e484380ca233a22fc06508bd20fe0328c62823b019408e483380ca2c6a40fc0651c0d206e0328e2489b7019426d481780ca376240ac0651ba10e76032839c900301946be478580ca1e123fec065102d1f960328d308ecb019464a475980ca321a3abc065182d16b603285ac8e070194381471180ca1c423aac06516e91d4e032890e8e9f019463e473980ca1d52383c0651835101e03284068dff01944ca46e980ca1ba237dc0650ead1be603287588ddf019437746eb80ca1bfa371c0650df5024603280908d33019437c467580ca1b8a2a6c0650dd512b6032883e827b01944d84117813a066433d86790cfa0b7c08b820b165e34845a14117895a0b7c2f4809d033219f42358675022e04f41c2c0dd01ca1f1209ec30305c620c43db84c91461045e33d867d1a761a640a580fd1a760e041c284eb040e033c0c7854d022e0784019813c8ceb17a423582df103219d424087b48ceb1b5469d45f5829604022a6c4eb141108160c582048963235441844ad895a12c2259c1fd120d12c62f4809d0cf619e4327800f1742365c2cf855a895b027425681d7038a102a256c2df0fa602740cc87e30cfa34843ea446b8daa1ce2224cd3b14450b7e36a8bf705be297a04ec67501390fbe06e89f10f89027604e867b0cf219f432783ef08922d043eb880d108e20942fa844105c6158c21b89cb0fe60c0406780eb0f7227743a98975027d11261f7809d117619f400484478cba20643d2885d10621f8c17188d5069a238c4e5817c87df193c551409d813a0fbc32785f50ac610dc490409d87de193c2fa8563086e19f4345874f0d46027451083850a9902763a78447013a002419087d6888f193c04e8aa30fc5099e42387c5120a1ffa04ec3ef0bea193c2b183bb086e033c33e874f0d46027413380091082391c34c426787de193c2fa8563086e22ec3a7867d0d4602742208831108e0d3459987ff04ce0a021f7c67b0cf2003c006894e87db2d04160c00f001a24c2154c00f1b5d06fe16087fa809708b400482a9009502fe28389968097012c05f85f30bc22d0205fc0f10fb625ac035c1c7161229aa025c1bf01e21f6c17981c7009604c4035816d013209044b5827880d704c423d83ed0cf605dc05f806b04f10fb64b68825109e19ac582404b8fae03c43ed81c707da020c4b6804b07dd0fb61f687d687df1a2c2a643ed81e21f6c270896d00090bde25884b30cb506fe2e387d701e21f6c0e381bf05ee09244b58a6a85ef171c1f641bf81e21f6c4b682f3038e06fc17b85430a8a0fb64b5827a85ef11ec32d84a9000a04c46f541bf88f60bcc29f8105037e196c328840d095a0f0c1f683ef09210aa6393822d80121fca110c1d5123d07c623581710021043619081c303ee0bdc51d888700b60882032c1f100ca)) (q (ReplayFast.packedGroup 6 0x5cc44f806b0ffe37342e385d111461a7433c867b0892082a0b9c1db0fc502161928567010a05ca13fc2db052d095644f806b0ffe0dc44a488a30493226446d86791155076e19082ef07f9073616c844a82ff0fcc10d4177915619e433d873308d6082a036c89f00d61ffc036831f0642211c71787e280db0bbc44f806b0ffe01b42e889490d222294331866b08aa20c2036c2ef114605dc45288bb061a1a7439985df00d905de451817705de0f441e7889f11320c340cc8a5d0b8e1a7433c817f092a236a0bfca8d0d4a194433c84910a16236a0bbca2717ee297c067814b13f237c43f140c192b633ba05bc1b7075e155a047ca3b02e205a2042cdf11bc901ae03588a304fe171c416406b82fe20c403581bf063e1f143fd82d3071628ec526817080d7211c0358085108e076c035868b04fe171c0bf8831039a18440bb89af12d6044c13b836f016e219c23780c1011e09f420c824909da08e409f417784fe171c423806b02fe20c40ae81cd0c221f8c44f85c90b9e076c33586810cfe082c4338693096e2424002817708c50936308824d13360262094c6110b2e04a44d686810cfe082a0edc1db0f89082621b84f283b701ac0bf88310cd609fc2e381cd0c221e7c525850504ee11bc231820b133223aa0e6c85d0d9622920aec1cd064207f42cc82be80d701ac39387e280d7076c0bf88310cd609fc2e38693096e10ac0ae87c500d621e41778a1f019e391c002415d84fe05fc418866b03b621e42c2865f0d2610ac5e587a510ba29340a7815d192e082423186eb0ea61dd42d285a7041613fc35686d71149076e0bf883105de19ac13f85c70f4a217439387e317961a4c21589030e1e1f14526814f02ba325c3a985a519d6227c0ed859d0aba095447f829d0c9e082c4cc85050d811c3e0bf883105de1c9c3f1827f0cd61a4c21584b70b8e1c3c035c89f0b9201ac725885e921312dc4188bcb0f4a21740028bd318e2052c3a9837706fa12ec1a682ab02da2294688863280d720c45e587a510ba00145e98c7102961d4c1be8497055601aa481c66b0d262f2c3d2885d08d2293464984bb0f8a1cac3a98ceb113e1c3e50f859d0e1e08e2395c34b153d10ee16789e4841319ac349842b096e325c0a787a510ba2f2c0ae86eb0d32117c3a987750e8233ac2d385a90ada13fc35688a50a0e149c0a5837d0412011c63442a18c2223ca059c28104f602cc150427f82fe20c439588cd1145095620781db0e7a1c3c21d828104fe0b0c12a472b8e5620b634e88bb0d4619e433d820b09d61f140bf883105460b4c5c088468e571cac2f888a28e5705fc46688308daf1a041aa86df0a0a2ff20dfc31f037d12861e68a8c82ff05fc25088468b5b124c29144b58a3212f443a44a186ba0c7c169838a8883128436f417f82fe22946f18a471b961f140ac844106fa0aac14089610062217a220c5c70be22644451417f8d06298425a8507114a05fc2d684f70e561aec42382f1068e0d043278683114e2294393890903b6383c2fc84410f8a0a0415589028d77197452b44b5896a16b61948257114616b42528b82896b05fc35d84f7114a211c32e8a57096a20b20bfc72b05e21b5c1ae83410d0e142c395835d0686090c0bf891582e202620bfc31f02fd242644f865d0f4a21743f18a57094220b607787c48b5b228c33e85ac8d7734b435d868305e20d04395c4af01de04522d6c8a30d3a36542f3820a8b57125c1b885ab069a2d3448487c51146138c44c45ab892e229434081810b56227c1968505113e0b8c42e8bd3169a0fec5cb866b0d2623342158bfd0b590cb63ff82e30f4a217418080d1172e2f4c46a88cd0e560cb22d5c7ff05c608a43d2857f0a5e20b40b282ff06fa06bc6688bd30b5520b63d2885d105a137c27088a310c61f12416c2e310ba0bfc5a68073105a228a44cc8a30d3e228c33d87330d45212604e8b7a8e6717bc70643e386e2227415981190f4a26444a485c70baa227c5998a37191a0d4417a8849097631c44ef8899023a20cc22f88190e661d2c13083b907c6243e2ce810510bd0f8e43c805307c521262e685d50f4a217442488010e712426332884713221a4c21586650cba1e9442e837706ea02a435781450b4e0a2c3a948ab930e1a7434f8d950bbe22aa483c5d114b924160b7838e91d3256c1c548cf8bfe28ec2378632918b256c68648ad9892082a40dc5f30bc2082a3cfc6c313321af462488670d02082a397c5a30e5d1b9628386c0865b095c2e381990f4a0cb4418816511be0df41a4834b0b572a1c40f432d8d06374c1aa87c4818f00840ce881b0b560ccc1968147018e1b9239dc96b058e1ffc59987e28e3f17742f5820a885b08a4195854b05ce1934065830081df25b417880ef10bd007600e842d1c95065611482570f4a21741b8873b113e26442e3871f11321e7c1a687e30f8a0654418473b94d2151c332822904ae217425b88ad132210ac2d388910bb2125c25d84c30ef61f1435885ed0f4a0d1c1a6834f06a220c434c896d15aa026c10588c508c601ec39d8443007224c2456c66510ba126434888918856169c3a7471f8cca0dd41bb80a90516051438f448f83ee2aca04bc89d108e025c44f848f069a0d3c1a88831115a1ffc4a481ab0566228c11e8215043619f443c81e7009a165c44881f311b6291460f48ad908e) (ReplayFast.packedGroup 6 0x2fe414041b183622d2a0e0c8d51075065651d8a950131060630c87fa8227174c2e5811282f716241d585531b02156462686470a66008406b84850dda130426986f882ef1214246847508ee03a454e81138346210a06cc6fb1bed00960128023060d025e2008d570d2629d434b89850cce10a417f80d9025501ce418807300d620643d2885d012e099c03588190f4a21740c083390ffe044c40d82a10fc5044e308806b10320b8c0898b8d1035044e0358819049a1644472409780d620640bb8097114a18440bd89cb0ffe1e7c2828113032a19fc231820a832b206c13b41138c2226bc089834708de2ccc39d87ff103618ca0bdc7e309de193c4ae81811036007a04bc177114619ac035881906e208a404b834d0fc61abc2ff81950966041c3ff417780d620643458899169a3112094c6bf08de2662084c46f013103d6306827680e701ac40c883105c61e9442e817b00e6081c18084471796235447a8c3d114a067444f8b970cd62514466842b018e101424f85d906661dec390823a80e705ec035881910620b8c11487a510ba1f8c084889f0afe14bc18088d50c72070443c80730de62292039c06b10321f8c084889f0afe18e43ff88d505c60c043d2885d00e603d467581e480e701ac40c8bd301a2008429788a3025219dc0398c451a6605940bb83768383227c2d1806b103220c431c87ff059e235417183010b56206c31b872f08ae11840b2851904160704094410980d620643d2885d058e04240fa87ff0bda1cbc19682678ffa22920fac06b10321e9442e833882130b1c43c858500d62064171830110f2167c3d2885d06721ffc2d585ed0a52148431783a708ae10c41f4820b01f2183408488a482f720c40358b4d103105de035881904521e9442e834706921b8c370817b0d7d04a60358819036a1ffc25b88a305c608a43d2885d1a921a8c2e385fb0aa6082c213849709ba1db43b7832b0dd2032c339864c80df05b404c406b80de2294177806d025205dc55e82670a121c7c105806b0c9e1ae4060c55b086218b2035c0c1108e01ac3ff806d00de229413385090e3e141c695829d03e9099e036888904cd0a7619088d884cf0304423806f114a01ac3ff88a304ce007c3f1426785660df40a58b33068e1b0433186830745095625b8004825301bc45282550a0e04a212ac06b0ffe0304423806d0b3e07d663387e2825301b42cf87e300de2294060884700d61ffc0fa88a302520dca0fac2b306fa052c59983470d861b04311866315ba149a0bbc65508f61c7c04a855c8253137c28382da818301bc452831f018101be03681291112228c33281770fc601bc2ce81f510f2014c124c693096e17d400241f5863e2312037c06d186a01ba0edc89b067d01be094895b00da01bc0bb87e30b0e2224451806b0ffe076c1e886650cc2264465385c70baa157431786370a5a17fc234856b19161ab20edc87900de05dc3f1858700da222445186a500a6371c0ed4177825201b444488a30d4a07542cf8db705b2371c2ae862f054a26d2094c84703ea20c41a6806b0ffe2ccc423812900da05dc2ce810505f61f8c43d825483eb01b409481f511461994423806b0ffe05dc2ce810500de26442ea8d1b04921f8c0ea8255878a217a124c6650d261e9442e881707c61f120fac09d0d3905de03587ff108e05dc3f182b310f201b411e819903ea26f445141f5908e1ffc5f6883114d20f8c13341db8aca35cc1d38cb5053905de037806d02521a940ea859f0aca35cc14e843103ea0f0a094c06d0bd2371c451406f80da01bc0ea85b10e3e04a40c088a4825301b40378425114607546e385b080df01b403587ff0fc601bc45185e913520274423891d056605dc4528b6f012d01be3f1806d0b2201bc42381290c222e3438f82c9108905de30888690b220fac4544129914a1994036853b0b221a442e3855d010b2304454406f80d61ffc3d2885d06e201bc45282bd012d01be03587ff056601b449681e7010a01bc43c40859a8e01b603587ff113e0214345806d108e041c452801f051a1f8a083c949113d01b6042889f00d61ffc0368949114901b6042806d00d6256c308889f0ffe1a2c14687e30b3221146c388c30bf90216451808502ee0922042c1070fc602144238165114601b409488a506ee0d342f28830825319dc5d189970d3a1294399408580da0c9416c80850ace02e447841079146227c03587ff0f4a21742c58129108e05dc0ed82ab055a0ad412a87331216114c34e86a3114a20c433c865d0416107469d8acd0f8a17fc083833516a214da12ac06b0ffe076c15a82ad114604a44238177113e06ac2c5806d0f4a217424b867b0d3e1a7425b84a509c6171c4cb87c5114a056c32e89cd09fa0cd42ac8519083e1d4a0edc8a30252211c0bb806b0ffe227c0d5858b10ba076c24b867b0d3e1a7425b84e30b8e1f140ad823d066a15640568519083e21d20edc8a30252211c0bb806b0ffe227c0d5858b10ba1ccc485869d0d46229433c84b70416107469d87c5047a0cd4056815b096905ce43a85188253227c451806d00d61ffc1b882b316de025c45288bb132e141439981291c5e21e2036c06b0ffe05cc0ed884705662dbc03587ff03b6211c44f806d10f2095415f88a485b7139445642bf88d2124c2838523189212dc1ec88a3052f137c272820a83b7))) (q (q (ReplayFast.packedGroup 6 0x2f6a0c7c7950fea1ffc016822d06461f4418f87ef0136201c05a87670b8e00d411480e50cce16a42d386190d9e2d3c6bf84c710120e9c27e86af0aca15347188590816b1ffc116802d063e1fbc072809b100e00d467884c70956115204dc22d0daa00d63ff802d045a0c7c3f780e506461f4401a8ab1060d0246249852a806b08b401687ff063e1fbc07283eb1092201c47187f106ba151c19187d10fea1e540488035158e363424681ad033a10a452a8741189e052c49740358ffe00b4116831f0fde039457d87b311c61fc41ae803481231ffc016822d063e1fbc0728afb0f66238c3f8835d19e200d6263803392b62412016c033045a00b410887d0805b00d4116802d0ff200cc1b18915016a066411e82ab0c320e4a01ac38d006708b4019880906ca00d43f7805b86b61b3c2794035845a00cc40480b503321ffc0728b030c7a201a019c22d00661fc468e81e7016a00d40c7802d0ff206643ff877700b21f440fe81d716be200a02cc58f176500ce05a8035031e00b43fc81990ffe1e5401987d100b204843bb87ef03be200a01ac65d005a1fe405a81990ffe08b43fa8795068e0d7451d87f1013619c401987d1006a163c0bc86af1722274c64f88fb0dc500ce05a8199040e00cc02ccd210ffd00d6116802d0ff202d43ff87d1006a0bec4dc82ec806b066446a87ee805b00b405a818f0eee00d41e68059063a080c04c859705b5016605a819905c20bbc17f87ee806b197c01683d1016a06641168371006a081c2c3805903ce081410a84130506016c18588030a5e15bc39883c880b702d40cc8e530ffd016605a81990ffe08b41ad831d0fde0b8468f4035805a02d40f881990ffe08b43e882330fde347c170864b063a2d8c10e81fb14fe1eca019c2330fdd00b61168a3b0ffe00b40a5816b171e1eca016c22d12e208b41c0836510120d743f881f10cba28ec1a380b5005a0244236849f0fde00cc11081d50982016402d85a314b614bc01a83f503ce0b22019c22d06ba1b541bf838114761f440198005018a13c40228b6b11250246116836510120d743f886710cba28ec04d834703321ffc3fa8795065a1f4400284b707d61abc5c88d8d0616200c2c589d711f6153404886e70f0e08ec60f402d845a0e041b2880906ba1fc433881f1005a0cb426987d0805b08b41c0802d06fe0d94404835d0fe228ec1a381f10daa11b424f80c50fde00cc1d685a3006a0fe2019c0b5006608b41b2880906ba1fc41a3849f0fde1ffc40384c70ce21fd43ca87d1000a161c21f8777061613b40bc8803092e363446889d70dee210a016c22d06ca20241ae87f10ce207c432e8a3b01360d1c05a81990ffe1fd43ca802d00b61f4426980050b0e12dc1f5830b0eee200c0bc86af172236344eb86e711f61532269c3cd0cba0d1c00284a10a161244357831b0caa15ea0f8c22d0c3208b41c68a3b092607c427b822d06ca20241ae87f10ce219741a386b0871b08b414dc61911d102d611680b506ca20241ae87f1068e127c51387ee816b134c3f787ff071a194c18e85b1016a1ecc4df80eb0b5502d6269838d0ca60c7411687ef09e614dc1c4829b07d6079c0e987d10b36033c09f80b5013116c62e18a808b370aac2cd858f0b16161c3fc88030c5221322cdc2070ffe08b410a8b19013a201c4a186188a6f2b2c3ff44f392ae0e2a1c6c22d0fde1ffc27987b301d614dc1c5838d0b3616ae47187f08b3725d41db45378ffe1ecc075822d15f61b5440344f3845a13cc3f8829f09ff256c1c4429f876e0bd4477829f147d13ce3f782e313e21ffa269ca27045913062be8a3b063e0cb46a2857f044112d630c8a5e893f0b8c11487f50f2a05f646a817d11c50cb60fe859b0659122e30c872e88ff13f42fb86050e0511564c88808888f2454293443792b618ca21ac11f1b891096297856d19a20a441ba428b8c120a541458374880315ac2b7829303dd0ff617f8cc919020b94173802518e908b611687fe827b0a2402982b9028604f21f0c2010a86165c1f043f38d9a1b921f5c7ef0ffe2b1440384b707d61ecc27184eb09d22cdc5a285a50fea1e540728ac7172612340cc83a70bc6200c112832b0ce90fae72087fe87c70e9c54d42ed8fde1ecc1768bf687b31b542b3435f8c3224541c8405994760e0402c43338b4a210a196c3231476221c52c42db88da2a82164c3c70add0b1e267869680cb1a4c2c484cb0d221724032842d0ec90afe1838ca70366210a033cccd00cd025e2638096857b0dac6b742b588c6149a14ec4690c59020e04187b884df38a42298aad037902ae055851484cf162c4258d551005093629d855c8477169c30340a18daa222204fc09f0142145a055c0ab0a21023e19186d5011e33f2108c32305b2084430c838a8423186404740659382172417f8cc9180201920fac32303fa34720f2ccf304221e2c0ef831481d303a41d9848b1bfd049637b8c1f0d1e19042a98dff0762210a06dc2d100e20a02031c06301b60b4c0f2812503ea352c343811108fe01d403b8a85130507d64b6807b0f1600dc447802b0502090c21a80c50131079606d8d5306be23bc093811104862c046a540db81b610f44be8d4a81b7036c16981e481b70d7406d834304de07d206dc11101b6352a0fac2d30ea207d206dc96d01b61e2a0fac96d026e00dc3c541e592da) (ReplayFast.packedGroup 6 0x23cc01645218a4200b2233c25708cd1aa66b6802c8cdb35c401646679a0200b2201c403005914a6294802c888b111401646619a9e00b232acc470059060e12b81828c7b28cc016462992da00b2311ca0f0059183e307802c8c13287c01643c1878200b2303cd5b005918166d1802c8bfb2a2401645fb952e00b22fcc257150117de476802c8beb1cf401645f390b200b22f8cd55005917b642a802c8bcf2b7c01645e391f200b219ec33d0059178612b89808bb325ac01645c395aa00b22dac9dd005916c64bc802c8b5f257c01645ab928200b22d4c927005901d603a802c80e301c40164245848a00b2139c27300590906120802c85ab0b5401642c3858600b2125c24b0059169e2f3802c80ef01dc0164247848e00b2165c2cb0059078e12b81e283c3095c0f0425184ae0942129c25704a509f613e802c80f701ec016459b8bf200b22cac5fb005909ee13d802c85030a0401645938bc200b22c6c5f3005915ee2f8802c839f073c01641c7838e00b20ecc1d9005907760ee802c859f0b3c01642d185a200b21c6c4870c8e2db212fc04d186501fe47d82ad03da0e3403f421980a6016410c825f0d21155e2ea8e19031d0afe17282be8a8b35140ca433b92c200b20d0c2e3034100660728b03098e290400c8054836710c445441a185fe238c19d81a10366215a228c451005914de33d893c86f30de40164243848600b213cc279005906060c0802c8a0311a42ce863689f701ac40c42d38dde1d8a0bbc589075605dc1998c4c854717ec36a82d305463552278c3a7125109fe36a827f118d029e28180a689bb0a9c04c418988d2165c0c44317871e0c5c1c944d98b3e2f7a269c415013201c451940518afe0144260c1b507f9031e26580c689731644060c5eb018102fe36680be893f077c2c989d0893b199468d834f0d91126e29d865a88b7254c016445596aa00b2210c5ed0059101647f802c8803002440643f98cbe25921f3cb0505a6171c3a8833c87c7138413443db85ba18c2059c2d30be202cc1c541c9839200b21e9c00f001a0e821d7c8e700590e762a183a4870321e4263888086f3027449141d183a200b21b1c40b082a13b2134c36309ca09a21b1cc3f09d21f0a15bc4b303fa165426c42af9af602ac37142718332097655f802c844f027448e41ef8ff600b20e9c1fd044d02d62c683ab13ae02d4242418581a613441ce412985a600b207ac60d025203d20b3c5df1bb903d62f080f4824b131c6c6870d024905560568874828f1c9c016411b864618f444240b786460bd41ae867d076e0c740a380b7150214f408d41478cfa0edc0fa85450235048e06e8b3e82370bd433e89b703a6036617b8114816f2f1417a835d136e074c5568114815f013c09183e68147172c2e986fa811b162405b405180a2303c0c282af00a2057c32f8589146e0e041d783a9072e14bc05180d91b9e05240a3851707a616d42b5808d14ba172c37d8781138902360d1825d03de1b4408d871b0192032c04686fa8147197c2c4852f015e028c0aa40d98a5e162432f804307020e5c0c282af056e153438e805102be28dc0b383a901b21d4a0b3c52f0b12197c0218185056e0abc377877900a2057c51b83810b6a15b41e981670a2e1aac2804185945201420aac3d30ad5014632f858900a20abc29783e281b3172c52e81a303dd014632f8589070214bc028856b07aa2caa057c0d90a31027e27c8be880a30e041d783a9072e14bc2c4865f0086027c0d5833505660854590856903d601441ed83630a2e055405782710eae1c8c5f68968813f027c0b2816787020ddc051c65f0b12059c202852f00860de438e80a304e21aac35485150a2e126c1e9864d0b6a061420040a38cbe162429784fb0146145428b849d09360f4c32681850b690de63c187550c11059e699845b01b3126428b40a38292028c28b40af82aa059c371409f8cbe16241c08397075203641d5852f00860de42e5865f0b1214bc0218381072e0eac1d480d906f2180452e81a3013e1cd426e80af02aa0fe428a40af9a66010c30086ef0a9a1de438e85010a22028e1e98400813f197c021871b0ee2108428086e3013e0adc0b3845b014602ba210c65f02aa10041e9851707f305241bb43798df61ba41bc87810ede0adc30484dd1b6a1d4a06cc2570a8e17444a4870d084203621bcc6fb0dd21be43c0876f1002182426e83791a6620fa1c0c16507010fae25c848487c70e341ba43b5890a11dc23a8842871b0a5471843818a5e16242a9855704be0df21bfc29103dd0d8e29780430b6a15ac1498b510c1209c43c084fb0df50cce2e985cb0b120eac6298176865b131c581819919e20f8c6bf430b8cda1a4470c864503660bfa061c0c308e10bee6e687d2853f0a7c42387e305b6206421a82ed939620c216dc6d500d50a7e42386d51271074e191829f06ba074a164c6791a7d093e5c9884284771a1417c824e84670694199422d924a168c31742218cca26442e485cf05fe29a4216854b0f8219d2046c5af0119008e1da80230036040a102c6f70d1e173c37c4095812a0c4a0f8c11f1091063e33386690ce902d6323847701371c2c430403589aa2b42016c7f50f2a08b43ff802d06460c7c3e887ef01ca00d404d8807094602d42e3876703e219d430c8b031afe066458c83a7031e15f42b241f189a2)) (q (ReplayFast.packedGroup 6 0x18444d788eb0d021f0c2c6846304ed04ae30c86d880fb03643e6805b025616444dd8199034e0974210800901ca1ee419681290c32101403e82808257081c0a440d98256016c00487b90cfa26dc17a813d0a76036209ec13d0f6a04ac02d80090f7207d40a4c85b137504ae3db812b027b002451187b880b7016c064412d859e1cba059c1d50f91016e09687b5063e05243db835d027a02cc3e6805b0cca2c1414d4149827a02cc46687cc827b171c09687b5027a1f246798149062a077c3c74149825a1ed4079803700720c3432b8562827b171c05987cd025a1ed42e8813d062a07646b3413d825a1ed4368812906b20a0202dc13d0f9e04b43da836500b504f6096831f0f6904b605987cd0f761e4403380e501661f3465886ac816702cc3db8a23025727cc3da40b381661ed41ae831f059902ce059809d06ba047c71482c91b2a1f0c17a8aac819b167c60640b3816602dc06687b501661f2442d86d514ba171c22940cd816619f436a87c91c52114c33385c7025a0c946e687b081671b543e487b702561ec416c8323029202cc3da813d12161a8c1c58679019a2f82059c6d505c6347c0cc81b5016607ba0a4c7c90f6e17bc2bd8be1027a1ed417181b51a3d04f609587b106460b6436a87c9144e1a7c63f838b033212dc51d8e2104fe1efa095c7b70f9204ac51188d50f6904ae0cc81af144e1ed2003c52f1bfe09d45d28c1f05d207ac0cf8475140610a45088007024b176c203877e819300243dc40ab845213f40648d2709f2027c14a80ab0f09032633a8935045213f437d82af02562b1c435406d9a4e13e46bd878480c715ec34e837900da002433c845500c606fc511406391b6254424087b8802f04f444288b9029205940ad88510f9e018c45980170fda05540f28822802f052444288b9002e208c55d88a480c704f40a4815b0f9e05944288885117221c43d780c90fda005c41183fb18be063c031832b0381032609e814902ca214444288b90296162c0aa8823024a18ec3a3831f02520322092c8851172052409e815302c60594428815b0f9e162c43887af024a19a438685d100c620ec45284a318f603e45d28551042e327c10d82870dc504962c588710f5e06042e881251149060642888710f5e018c41d866b114a131c4eb8d8d11a21bdc10286ed046e2c720aacc990e35052644288b9029222cc37987ed0b1605544288181104606bc640830711aa174406e883b00c61f3a0c0c13d110a22e40a486f30fda055442888b30296066c25b858b063e06040d585d1139d066e0cd87cf114a04f444288b902921bcc3f6815510a21864459814b10e21ebc26a80b51219066e0aa819a82930524452421f86ba17da0a4c8851172087c06f81490e3a2bec41141498012214430c8149027a052c486421f8012214430c8149027a052c48687cf001221441e8821f10460394380423185b20c8c118470191c61c2c41d87ed06ba1c0238fc95b04c51c3e2818526843f00240cdc21f10a105260aa88510c32052441188a50e1e066c38ec017134e1fb2387c70f114a221445c815510a2052441186191106087c28087cf0b8e26aa387c15512b6214210fc6191129055600488a48293221445c8ac5114904f60a4813d02aa1c3c265851908461a5a09ec8a5027a208c387871d0012087c42888b9098e1bdc62d88b282ab04f4411870f0e3a005c3f688710f5e1c7c452821f15f222e426385191b1a210c0aa874f0d2d0556263858b016a067c0aa471f8e1e221464c88b88e3b04f441180170fda1c744598a3710a21c7c3e781e5863e079238fc70f110a22e426786930c862d8c452471d827a208c0a48017051a1fb2387c13d1046229400488510c322e3c0cdc8950f9d04f6387813d110a22e400c88a4827b1c3c09e8149910a22e209ec8710f5e338c64c871b10a20df446f82b10572315c375819b0a9a1d7c2658149027a2e7a38dc3fb19c61f3c43887af0e160384063883b00c60c2e1858ca71c32155c3b240c785c623343358945018e2352385c30711c61c2a387c8a50012039442886f30fda087c45c8afb137627cc3e7870b834e018c41d46f3914a0024379426388c6098a380c2d90b3e0c8c162835e809f0a244fc810304b2013c40f46f384222142377c5bf04f51bae64c865585c619ac46a88e3128a031c46645ed8caa24c2212c3fb084914de2e18d6f05811096071818e86ff14dc0de869d1a7638f20c7c7e51ac6063a182c5d1060903360668acc8517176431b411d801221e2065c0cb0e01032645c838906ba20ec57988a4817706bc0d281b90a5e15fc114804305ce24d4370872d0f061c6c05d837506ee33440548cc4817727141bf856c804b08a42bf8ceb0a5e010c52e893f060e0bfc2e78397004a0b94064893501761b843c183fd051610941fc811d1c05178e2f186550bda0cfa372c67f01e91b5e2c583ab10c1035e23b80d7090d1b4e0ec885e8da3076407942a3913e0024425404b87fe012c3dc402d854600b2269c4d300590f9e1f3802c816702cc01640f581ea00b2365cd05005910ee707802c80c7018c01640ef81de00b213bc27700590a8621d802c837f06fc016401d803a00b206dc0db005905760ae802c84af0a84016401f84ae007a364c95500590aa612b82a88abf157c016412d84ae04b235cc87700591ab6369802c8d57) (q (ReplayFast.packedGroup 6 0x1a2c2638090806714ec27a8b41075e211c00b8081109e00cc270812b000a01bc309829a8257199429d865d05e21a1c08883451ade17e41a38a8f0ae902464278ad10b8e00d608287da80670204427805b09aa2b3a001c02d002e161c2c780350006024409588130c32095400b80811042186423481890cba171c54c8ad10a4e135427b805b14ae0d1c019416f82520cf2095c57d002e163c2c3802d0006024430c808102de04ac3d088531102019c09484210d5a18bc309891482df18642c3857d158a0b740c4846902de1294249801082df18642348549037e02041048356812321e430c8469031202440408a991145000e01a8587005a14ec2c7820702de076c0e588a310f21b5443785e9133a000c0f841db8a76208440986d510de17a44ce884900070de41df88b50005072e0b7802d0afa30342be81db04a6072c138826f034e2b1a138c3a701ca1232137c25d039207741b1425381d624a469b8a31074e09c20e5c58f1102161c29d857d00b6094c2c781cb1101076e2c3858f0afa12dc26481f100b622040ed853b04a722bc30988ef0009076e2c784b703e2220426481cb8b0e14ec14a88a109ea30fa0b7c017006a00b42c5858f0cca20a440c8879002e05bc67b805b10ba1e9429a842110ba32645348991096e132c3a785a504160eec17d416f802e33dc02d885d0f4a125c4be805d8caa20c201ac587005a163c2be803500ba05bc20c857d0b0e14ec1d781db05e6072c18f8837040226cc30982531565076e29d849f082905be29d84f502de171c2ee820b1abe2c3400b416f8a76127c082839f1151021623683da80bb028400b888100ba17ac042405d8cca21e429d8bdf0b8e2c1201ac02d014215f42c3853b075e163c00b861900d60174440831117be0c342e385dd04de076c0b7803500b5076e2818619062e18842ba85f9000a0bc4343846f03b50c5e13785268623186438f430d97be1774602426f894e12a432d405d805a161c29d857d040e127c23481890c320f3424983f70a5601742508a16805b162c2c3858f059221f4425802d04cf1864188402d802e162c164884b005a081c6d38d9f0b162b9404bc8b10daa0dfc511402d8b1600b445888650f52081c04b8da6805b161c2c582c910961b542c7887d114200b417a835d04dd00b62c5884b106a272c133802d19122d34185c4e300b50c162ec889701310bee03d851c85d706fc02d42e985ea384216ec58f059b020444042c9802e0dc4004889c832b0c8c0ca429b840615d214cc1a9109d0a5e2838016852b25f402d427f844203f2134c5030b59088606f80dd1031029e17d881c804f0bac17480270dcd02062c1808109be19ec49e8e29014d078e18e82030131044e1a98752819b06dc08940818102160c06683ed11b630ba066c5830db502060408583019a08842bf881103c606f412ac95b0a0108862c18889019a02042c182210fce0c446d84221819a02042c1858b0b120c443ee41e38afe161c3f340cd810203344bd81e30bde1e24007800d073e16241ab876a83c703344bd82d9010215f42c181e30c6e232c2318c890b123012066c2d9010215f42c185850afe06f40f1863710fa118c1108c0481030204066425183562d7a120c1ab16ad000e0f080028103256c2c185df0d460c5c48a851f010108862ef840f0a7a13620f1c2d90e5d03ce29885cb0aa903362c18221019a081c12086a304a2160c27484e5001e00345a188890d3a078c0798bbe84a3160c2f884e500c62d0a120c0cd0b0609042f8837909ca0a5c5f28c88848303340d382211376160c14b86a2819b0334110846a819b2e84110858305b21cbc602868b0d46033425b8269052e322406f89fe8443088411bc5ef001a003c1d083a50f1215ec2f485c70d2a2e840f181ab144e2bfc17f8166844317bc00687890af6171c4c98dcd033206d45d08b4305b229241ec816f01e5083e5a687d4840b0f5c3eb411d823a21020ffc073108d079614c8250838320346d4884e837f04641f140338c3200ca0cfc82118561faa0cdc0830fad05ee199817a830306d4182417181d62cfa0b1c11f06f105260ff8241156505060b7805a827b186448a85f6827319741718220810b021443f40f987f61d8418540d990660502064c9910cca1abc35d8499112102f617a86830b6217f41a084d3022901f6159807c8167015c2a6405b80b61f1203ec1a71a6e28dc07c821a80b7016c06440198032052c19e405b81b21f3403e87b105b2016c2cc81f503fa231c19187b713c21efc3e5822300be02f40598619089e18da059c19901b21f342638d211c4202cc3da407d80fa1ed402d80c902721f2429d814902c61f3c30886cf097204f20b1c14900b603643e6835b063e080c0b187b71366083c6c9416386522bcc534891504a9052602d859101b21f341a383650f9e199432e86af0bfe0d7451d87b705ba233457985c70c3218ba09ec9af11d61a043e141398b16032403e87b501b21f3402d87bb0f22052409e84b5029605c40c489630f7e1f3c3328138827b256c30c805b027a1efc0c4838e827b03643e6813d02ab06ac2e88d8a827b18642c580d90f9a1eec3c8813d071e052c09c413d81b21f3402d86650cd61f3c3db83610279052606480d90f9a131c0a48a690f9d052606c87cd098e016c3dd879111c202d43df413d8d9a) (ReplayFast.packedGroup 6 0xce41be8301019e0fbc03b872b06ee0d2403e8879077e00f203ec2070b0a167c12e881f074e0294697404f803a1dcc059800b0b3e000c00b836b05ea1a0c00e807d0bd602fc451804f06aa07442f1805a817f17ac3638a6d06e502ce001801706d61a0c005853d0bba18342e28ad304961b1c027407d8016000c00b836b0d06082c05986c7017e1b1430a804f00fa134a064cce3103102fe00180bd8a12005a059c003002e0dac31f407d83a20bd4123848e803b000c00b801d0d060dac1f94057887602f200ec003002e0dc400e40518f8e005a01dc00b0076000c258403b8076000c00b8051017d00ee005803b0fc614ec00184ef002d00ee43c800b0a76000c00b807d00ae164401d8bdf1146171c21085dd119a1a5c1598a29041620c425b8cb300b501f600180738c22005a02bc58f00e6015c0058003002e079c496407380160aac15984210b2206cc3184057801608540cc85eb10fd0146005853b0006005c1b8867f0d061a040ff820b0d6e24b42c884f50bd6079c12688a910f206642188631055608743f1858f0429007636681fe8017007444f800b0fc6014402b828d1145015e00180170d8e21cc1b5807280a3227c00e800b0fc606ac00180170f4a015c028890709f6007e36388a28017007444f8003002e1e9400f80810d8e13ec03980510015015e00e889f0006005c04086cd1146106c27d404f8006007c00b403186d6170a00ec003002e0074451867701021b1c2bd816500e61a8c25b851509ee2982012c36b002d007644f802509f6206400180170d9a0d5402d8031106218a417882bd003a217a018c89f004a13ec00180170d9a05941bb889f004a206427d8003002e1b340b2885d0f4a0d2c1a48b6f19d632646b1875318e202943f18103019e1aa2001c0310006227c012804f0062041c001c00310ba1274018400390ba00c42a380ef00ae000c332865d01921a4a001c7a510ba00c4001807d0fc603bc02b82cf03a2108406c834701c60a1402d40578f4a217400180b300ae1d52059c7a510ba000c059837681df05841bb87a510ba00c4001807d0fc60d1c1a6883101de016c37e842103a20b3c07140ef8f4a2174142800281c70bd42da853681670544059407d893a31c462b88330eaa0dda001c0310a8e199434586a510ba1e941b8881909f6143403e87e30006127434885c718e21a4c177842b009e0acc599881713be0d443aa805b08be1d141dc80e304c2243a071caa710f1013e1b880310d161a9427d850d009e036203ec031103219942cf81d50d22171c08285650bae08e453240319146020445180e3106219f442e807d0062206408f810f088901f602d885d0f4a0a1440c80319146038c41880310bca1f8a018c8a301c620c433e88ab01ea038c418807d05e2228c35280030062227c33e87a502ca2f1c1a3834f06a2344c19f815901f6107420f842301de154c0d5852d05ee17ca0acc06b0d4a000c33e8519096e0e1c62585c70af6187c6e687a681f703ec0cc8313019e27f460a818881f708f410d804d031103d6071883100fa0bc4451806b0d4a000c018889f0cfa1e9415982b10572261c2bd81650d4212dc6da85190d321d6c07a80ef0e9103d60cc820d01f60c4a077c41f0846156203ec8190f4a217440a805b1146038c21a883080631a9400188a30062206403e8162807311ec174403181c620c417888a300d619f404085e91bc21e7449881df04c2244402d80310072057c2b2862b146e0a02071c34d11be228c1b88329130e07fa06cc831069a19c434984b701b2268400240d990620d3442e87a506ee12740b08151103e0dd2027c4fb0d9a005c04088a30cca23f440c80ef00b6056404088a309f61b3400b885d0f4a1b7c1be80d910f2013c067860f0d52227c22087e281b3020445184fb0d9a206423480d9113e005c42e87a501de016c0ac84410dbe0df43f183470556168c1bd815d0b8618c43be827a81b316740828c59080617d471583bf082a082a05dc6cd002d0126114866b05c62e9a012c00910ba00940b28bff0849010605f8016804b0e6c0128301034a0e12012cceb18be002432282e505c6261434885c70b9e02ec18380dd0e72125c24c8041002e009436686110bb218cc2318cdd01ea0b02020c30701c21a4424e86bb06a20124638858b0eb200fe01f8041042d012618380dd00b6171c62f80490f261e6416786290bd9012624e830701c20fec07187591066012205dc6450d2226141728ceb18be0fec0d781b905fa2de407184ad092e126405d8017093a1aec06c87548177191434881af0b8e33ac62f86a50d9a02ec30882570dca17643198463174106961148ceb18be0fec08c800905fe10440ed86630c8219943348017034a1a5c39c84270aa615fc05f41a5834a06bc114854f095a010c05f41db99d61a4c34885cf0a961f0439c41cb81ba039414f805a837f0dc43328cf707ce016a05ec36b0179030e061862c827f04fc02d418985a61172095c5cb0469024618f8619089900ce2368d02805b28044104003805a005c2c3858f059215f41038003108e2104019880d006a0244427886f133a07c41d38199096e272424240918d1616cc0cd4035840e020423481c111420f34249835707ee0eec1df87e11682140c2924033914214ec24f8847002e00cc048884f0bd200d2048c53b093e))))) (q (q (q (ReplayFast.packedGroup 6 0x33454e41c1810206a414c81a90102228c0e086071abe22c421e8c3f0b6e0ae411587eb0356162c2e38aff0122347c41042b9810207040d48d5f0b8e12dc18b427f85721f5a0d4c1a90b8e12dc568400f8bba0c241e9800f073e0fc20e0c2530352171c25b8081038209fc5688091149e20820e0cad1114506561708194835302040e082f70351070605d8319064e1294254808105e6025c0e0432786320bcc2db843d010230fc5a1831b958a082a18cc0bb087a0a340b28163063102e648a81ff01710c6614b821b03660fb218bc8811162228c2c483ab0e290c460e782288173186428d80b912290c3614b821a85f7274c3f542f7896e171c34b427f801209fa179c091010216dc30f843d0b8e12dc1f684a509520bcc4278ad10452009429c42f38d2e06a213fcad1109d08de0ff80988457168c2348619122d059e05d801681d718640d9839106be146c05cc1a50435025e0d982288127193c0b2816307a615ca019c1b30439003604983cd001900be1f8802f07ed003636a800d06360c64474400d801a19ec04986d50b2e1a742bc86210aee150c34f830b0102056c20a8aa1144e09fa006c00d0126165c46e83cd0125003601980930daa165c04088a1079a003423085ef05d20ef41fa8aa1008a289c110815b020500ce04986d50e26105c1ce83a108161e343ef86130b2e1b5434a8ba10b1608dc019809880d3174c2668069075210ba049c6d5044e03ac04980970172171c2bd8167113e06d43594167810219ec36a8cd905ed02e607580970daa0bcc17e409782ce020404986d509f603ac1138097103a281417e85c71b05025e04081670daa13ec04b809301d619ec113869f061628143f382d90171059e36a84fb01d619ec36a80df05ed025e04980eb0daa089c0b384fb05f6037c04086d509f61a2c26489ff012e20720b3c6d504560bf40b3830d13720202186c8e310620bd41ae8aad0d45059e0b385f101ba0c2a182c17715710bf618586a2845715ec0b38d370af506f608889b6812703ac33d86d5044e21f443c81bd01261f746d8822b18da204a115c6d500c61a7c34e84b70b8e0e32049c6d505b2024c40980b9864a159c5fb8a510f95024e36a822701d621f443c832305b21664040840d02d20e2c17d84c90172024c153847119e902e61b88099017208ac56342fb8cf61b5417bc30b0d3d06f643c80cf17ee0394409416786e2072a075c6d50db61b5411380eb00c601ac0b38c89180a0eac2c481bd0b8e339c2ac80cf033206ac5248ba0837b05dc7108bfb13fd059e36a85ef089103ae36a822702ce06f443e8c0510f217bc0bb80eb036a2b1a075c6d50bde0ba407585f1025210fc6358280837b1b541138167037a082c39982e905e7280404041bd8daa089c04082f3037a322450082e885e7020417983d3001e00341ce873f072a11f434a8ba085e7020436a85ef140e0ba612686a282ef12dc35141678f2e203c40c8b43102620740b3841d0daa1a8c25b843f049a38840bb819902520a0216ec5970de10a3e19182d9051d0b4e4a48820832f091c0cb80fa85930204427411380ea04ea058c0b10605027e2c5865d01e6097c41e879b172204844208597115e17fc04f81130d5d0b061378075027d0af60b68304853b165c14e42b985720ac442542b98a8e20f43cd800301ca20bc4e983fb01ca26ec4f881ad0c961bb42448bd90c050ac60d782af81ce0c1a14fc161004a087207dc24701f604441a2429b8e0a213a136c24d04d90a3614b8016850b0a5c01281610451065e327819684e301ec140426f81e21f6a136c30b1681098612a8b40826f05b412985268233069410e41158232045202dc13700b504ee09d805a82db05b402d425789d2016a12ac4e700b5094e270805a80eb01d402d407780ee016a078c0f100b504ce099805a82d705ac02d407b80f6016a03cc07900b50936275805a8223044402d412f825e016a093c12700b5092e352868884731a9428542358d4a187200bc6bd002d08a63608016843b1afc00b421b8d86005a10bc4ab002d083630b801684130db400b41ff86ce005a0edc36f002d075e30d8016839f0d8400b41b386ca005a0d2c615002d0626306801682fb1b3c00b41658d02005a0b1c67f002d0586341801682bb13f4157415998a60ed20a8c0430e0504ae339812a82930e5c3f9413188ea0faa04ac6590129043e33286ae820f07240a440fb85f21b2207ac53b093d03be16c848a81cf002c2e040e3859e148206cc59d1c5503560eb83c4817f063413640038006211a037c06f00b502ce4a2882a814b141400b40318062005a03ec0e701aa210a02bc31f09e60d6a01ec2e3045205f201dcb930606280c7138674803f115c13b401d859e01c40e7828080170024001c03b0016000c00b8371003e00f400e805706d61a0c193891a803b00f400f87e3003a002c42e87a5106201f4451866b149a108402d86eb0d26206425b82ef18b20014189813116de0aac140407d86e207fc001804f8d8e005a01ec01f0fc6319c00e401f803e217c0278207001605e403e803d1062002c2a3885d0f4a2064171830101c2034436e88d480fb013c418800b10ba1e9419c8819007b0c84679401f803a0dc402781ff1062002c0018017007a175c078805b149a007a01ec00b03ae00740b28831007621743d2881905c6) (ReplayFast.packedGroup 6 0x4b439b801d07d901961d981b9127d006e1d887148013002400d884e80ab1a34032401d803a102a00dc02f002e081c001821502b6037c263810300aa006c6bf4215840e000c492801905ba20320c7c66b031e235200bc20504b600bc09d821518ce2f2445d869d0d3e171c6188dcd094a005a0b9c58b0356037c50183b1099226e40ad8265172603cc0b9421584b604ec00482f305622032012c0250429022634e869f06160222146c8bb17921a7c384869c84b7081414c8009027600bc41e819b0006133c0ad85190dee037c4dc82130946099443a418f831e10b4466421582220d020ebc29b033502d60eb821c805f00bc45d80b5042e0cb2017c0b5033a00ba0c2c9d9101500be05a8217027608540c282970366025c10d816502c630fc01781a508c6111a10ac0b5042e04ec0c285d1042a06cc02b87d3036a0a5c10d8a5d00e5085609d81850ba202d410b81b3052e086c6e68072830b02d40d98185016a085c0d985f6841b05041c741a982c6083410e4185842e24540d2830c81730584704401188d20a5c2498523017200420c0c161062102d600480b4825b085404c40b5830a04b405a813b00060b240c0880d035221046f98bbc830b020405d884f025a02d409d8297030a21042d184690926096c291418580061e6c0c2425b84a609540e08b41031218b20c2c3ab0b12174463d8d8b1b061c542a981b7030908a614b8161051a137411441a989aa267c32188be825b0b2405d800304b602d409d8c77108211a409681a90b2616345a080a50b59096e05d825a85bf01cc355425b816a04ec49282f905be000c103837b107a1e6c18485c7050201d412d882500961aa2193c0d309110c261d585890e2a31ec268802085f32494001880d002a0b7e42085a308d204b431a85930b1a06945a080a5026e026216ec6a904de012c1398824816b02d4102407d992e01f216bc0811041076e2cb8574816b002405a40ed834a076a05ac2c9027603b405a80028583163422140b589aa037c05d8297107a1e6c05a8841092620f43cd80b5108211a40aaccb1002103b61028009059204ec07685d10006373403981551082165c2498297125503b607680098012000a152c0f1126103b60dd880d017603b40b68099034a0b02076c2a501d90b0614b81db83b6086a152c0bb04a609541f682a382c6062414641bb856204ea076c00502c203ec160825a80430eac2c48d830ab2154c62680210a6603b437f8717037509ce0b080fa84e3058407d87bc84b70c9c04c409b8c8e11dc6ff809a841305841048118845705f42cb82dd1b0e0a920cec323045606cc10b8323122a07ec56d832c82770b7c40e813b1162067457e889e839b052c2fb419d833a0b7c40e813b116221943d48067113d01c669e809902d60b5c1c4405b80ea04fc02d811109da179c038824706c5067609d88b1033a227c16f8abb103906b6165825a833b002c4258141113e212c09d88b105be1ab440e413b85461b540e6400181ca2d3c0d6819d09b6153452086e7029600045a2403780ea05ac126813b006e04fa117c5b90b6e22ba07dc2f901f504ee2ca827082270444089813b113609cc1a141cd85be20741848a01045e0c8c0b4816b03990c26047822f85be20741178a531376227a117c2df103a0c242d385951912366444f867b045d0cce2578129022608dc1c74309970a0c22122c12904f60a04122807501310c2616f881d08a620d4171830919122404174432d852e025a184c67b0d390bde36a806285bf0c2445882f705be212a184c2f710960c7c184432b828224ba193c2f104290c6604c816b071d0c2617b884b0612186418c80cf1286227a18cc2f717ee212a115c88704550c26193831906120bdc4258a3b19ee05ac4b9432785ee23a4425431985ee212c02bc1b300ad07be0f7816b0252112a18bc16b01310c2617b809110950bde1b882a2842b0584104821485e7013c03140c39142002c305840f10960bcc42780810bbe047c061859904fd0bce41e879b0272317c35c882485c313540a042b988da18ca159c1b303120872153c15b0a290a9603982370126099a011ca5d004624fa00bc073002d01a622c8068853b0a5c114407180e210f421985bb0501036e0ee859b01b5099e039817d043908d65cd8314845706cc10b8390842b090c19f41c39162002c3d681c3042a26ec1fe4215909e0c8c10a417180ea01dc44d8170842b06644bf8880838722c400a88a282ff0b8c0fa883882eb19246a641718bfa1fda074c0e90fed008e2e9802281d3070c4bb402f810203a401788a281d3020411587eb11020944451402f805e11a40e080eb01de03a2075c081053103a60748619086d03a604087eb0b7a16fc005884f012220844e583b7107100be234822b0a5e02042bf854705d608d40b8882101d217fc1fc83c7092600bc2d186250fd606ac0bf82b3109e0c7c075402f951600ba074c4b7038208d404082eb045615fc06b80bb08d221b43d6862d0c66168c15587eb035637340748335042a174c0f5884301be05d211ac2eb08d208ac04081c10016213c30c800b109e05c441084370016213c11a82a5054e0d6a115c0810a8e21b43d684b7114608ac305800b109e0bac0bd8267110108ae04088a30a8e21b43d681c1096e002c4278619053a220418b858907561214246847508ee)) (q (ReplayFast.packedGroup 6 0x94013c02317ee006a012c02510da04ec2bf80090cba14bc02180230036033c3d18b93004e06ac3f5810d110216046a084770199009e01187a3027600242bf852f03d20c7c436865d0086289c287818b0fd6097c01d8d1d10710096011801b17ee008c09d801b18321b5452e85c70d4604cc52f401b8006008c005884f005e1e6c09d8027008e0f7c3eb858b00360484420802500a2209433e8039114230c413686a080a3002409d8671013d0096296864f0a8200942aa40478276033c137850f0fae09041f08840804f008c017879b107a002432e813b0a5e15fc52e85c70ba6172c0f48b5f004e0f7c3eb825f007620941c384b71b1a02d201dc671030e2e4403f875d0389009e52e85d3019e09bc5c98179004d00be0cc891308cd009e2bf852f0f3620f407981e914ba210c2e38d8d096e1a841c386630eba2092011c0090276008c013808105a5009e01781230275008e004813b129204ec01d800900162034410800d0afe203c017815b097a008c3e980a7035605cc19a80470ba624fc5d68148804704ec004800b101a2084006865d02b612f4297880f0f2e02dc0c286710046014403480270c0204aa013c52f0cea1ba4013864d019603f2011c00b101a0c8c40989d50276002c4068821001a15fc4078a5d01e6023401185d30e5100ee500802f801200ec017880f0f2e002432e813b0016208440680810daa0034297857f1032006c05187d303560cd45b68dff16be171c0bb8d8d04be02d623f866f10ea210c28881eb0d4d028e017800b101a208436a813b010200342bf881900361e5c04681990146204c191897e814706dc0d183ab0b02171c2e5817702b1006e26285d30035023616c8009027600342bf80810daa29745af80f30b8e174c40981770b4618dc31784570bfe144464583f880b32524004402f805e013e004803b929204ea017c13b009e00bc0da80811376228a017c1bb0076002432e813b1396162c00581b5001a1eb4436825f005e08f402c8bad055a054c0f987850dc6307c69380a2805f04ec0da858b066a06ec01d800d0f5a21b41fe80e5044a00ba01dc13b036a002449f83970cba2dcc2e9858b0a5e010c19a803b04be02d411e805900a6023415681eb11ea2d443ac8143131102d62c5852f00861302027c04f027602f400687eb03ea02d205ec009001604ec42780c3023e09b431c8e291049013e005804f0102213c10887ea816b18e441c404f827615fc00481b50cba0abc01d804f03861faa027c7e305fe02dc1718830807715fc29781b514ba174c2e58043073600be072803a802f0d74155820c801300240a7800902fa013c0178017099e02d44a2801f91ee202c27b8180802f00bc05a8017001205f409481b3071e052c0b58099034a00cc10d816502c613dc5a185170b1a007a05ac0b5002e002405e802f009e04ec00b80e700110456093834281cf04540d788d5137604a40738830822b05f408a8119023605ac04c81a506460a7c3ea411b825205f40d9838e823301240c7411586461e4a05ec17d0252046204bc16b0259013e004814f009e025c41080b5940200ba04bc04f005e04ec05a858b012e20643d280dd035e056c67684090606011c4fd864905ca1c6204bc04f005e002445d86d50992025c27b82a6816b002408d87d311761b5404b811b0366083c53b80bd0229013e00b80090276013c0be88a310422f943f582cb06460462027c017001204ec36a88bb009e05fc0d98097035202d40af81cb17ca082c2ca82e882bf1b54185815e83972e2c1748b4282ff00bc09d804f1176002436a801702fe20640d78a5d0b8e1a8c25b81b3012e13dc0e6851482ff04ec004801717ca22ec36a857b05d20bf41598b42809f002400b811b0fa61f8c4dd81990daa15ec094804f01ce091417482fd066e09ea0bdc30b0415057e18b833280a313240bd401782be014409d81cb002e162c0d584791041005e02887d3002e00240d9828e80a3072c09d8017001201442c58ce90c72073c41c4051839604ec00b8009036a014467487eb02fe0bfa028c07302fa15f42c482150c9e024c0288d8705b21f7210ac07302fa00ca0ffc07303fd073e0b081cf04cd07fe4ad822a8397005c0068008802f005c0afc009029f05f402b411987160e4c0b58236803b03c420b4017801200bc09d801d02322084483801708ca06ac40587d3039e01c619180708233106c31c88390246035e4ad80e6803b197c09d857f0a5e002401786d51176053c10381190f2e203c05385c70ba6172c00e815b008e00cc2ff856d03d6206426480df01ae093a00ec8bb0daa0ba417e8b4309f6062410e8251003a204a08cc00906e204ec0d58118829f002409d814f02361f4a0a7c371036a04660e5830681cf05f40e782090631013e45d86d503fe046200ec23712b60ae200bc5d1058d00260058009101a005c19083df122624dc2b84009801204ec00181b51375002600b8207005e04ec00488bb003a0bcc2bd804f05be14bc073815f0afe197c333869b030a12dc1bb837d0086053c1448e1f103d039e02788bb01110196297804280430eac0988715098a008200ec009002e00bc09d8bc905e615ec40682df140220f43cd801d0d46209400184b701ce09b41718d1f00ca2e4c1128d8d046506e60a3880c804b09b4522401d917609cc17a80250062) (ReplayFast.packedGroup 6 0x4ec5b9852f19da005400d8009007213f409286010ada07b40f581510a9a013c37340399aca04ea012c0150012197409d8371000e19943d280390fc6369c01281af19da014409c8046804b001c01c87e3004a001c004865d002a1e9425b84bb0996010c002883102d62e4404c8283009a2ed43a94039800e1e9400d8009027600e441880550272206202ac01b028d011e34786f709fa02b402385cf00da1d4c39282870361014609d858b035e00fc6408015099612ec0048665000e04ec2e480550cea10b41fe404f82ea1042026cceb027500e6191835d0071011e09d8009002a04e4332801b15a21bdc2e780aa8087001c40c801b009a0bc4051885e806f05ac094889b0132090c08a827c800f0054240801b006e010c004800b109e1e6c41e865d02760054010858b13ae01fc40682ef008e20943388b91009e14bc003875d0dc22ed437183531a31013e004865d027600540218021006e002c00d884f107a01fc40682ef008e20945c886710b16013c42083ab00a604c45858d2f07d20f2c59284590e960d4c33a898f0d5d013e00580370036010c00a802100fe203417780a307c21f6a023c0a30cfa03ec3ed40378086006c01b886d18a612dc2f84037802a1204004865d0276005402180210b1600dc3d68065001900de00d80090cba04ec00a80430042162c023805913ae01fc01b800d009e19c45c8852f000e1d7437686e10e9a0f245da856f03da1b8a023c0090cba04ec00a80430042162c4eb807f10420bbc18f8051107219c45c880770a5e001c3ae86ed00c608945c98b4f13a6011c37c4077802a010c010807f1042006c0318135063e0f843d1823480c7010c18f801b00c5014600d8043025204ec00a80210b16081c1ae80511a3a0e240b581e30a5e234c302405980360bda01bc80b06ba01dc33e85c30bfa06f404c81290f7a00dc5a140478c020542021c043002b011c001809f0029013627d88190006071c12380fb114e26cc03d838304f1005609d804d002a011c001885d0f4a00244188059114604e430c84fa80b3000c0a082570009013602387e3008e084400140478012002c046879b107a04ec02c8015003601340538213016e026c1d383ab108211a405e8ad1096e023c406804701f61a1c34283ed00f60b0205ec13b00b2002c046883d0f36162c0538213013602dc00a804d0036171c2a889bb101a0bc405e804704aa094c1f686610fb604bc2ec81d9050102f617881c70676370c0cb404784de011a04dc58b13ae026c1938860816f0234004800b002a016409d804d014e006c0b680b70b8e16342c98ad107da023c0888687101a0bc446b40b780360054037804d0586090c13e812706d20d0a026c00900b2029c02680b595320012026c08d0012002c053813b00b2162c32e8825003620f43cd8139101a012c00a82130ce2275c0a5806f050602d442080b715a2307c0c880bd0a5e154c3ae84830dce2ee4081804d0a9902f6101861303b502de0468009001604ec02c883d0f36162c32e89d7014e084c0a580b5108200540378283104a19c400d85c70b9202dc297875d10c2154405e8d57108502f600486710276162c32e81eb04ea2e94209847517721c1a05bc4690b2e0af205ac6d701a627e2053c08d01d5028e0ec80f106250236046809f802a050400d8619043d0236046800900b200540a0801b0cba00140e081290c3208341a388cf021d023e2c58c7309061022046c059002a050403f861914be0b5a03fcbe50275018e067823480a301ec028405980fe01640058063101a1f5c00d892515960cf203fc06301d501de33e85b080c7018c00a814100360164356806b84221f4a031c0150282020430c81690fd501660058091002a006c3eb832106f60c5449b826e802b04ec031801500b220643d2885d021602044514063802a018c451885d0f4a04ec02c88631031016600a805900d31864035406380b2005404787e2802b016404880150b66002200ac01502762f9416b401580b2006c00a80810c3211a43f582a1038209a4303401582760b5c00a82cc80bf17fc13b405980160b2400485b30005014650d8170808f04fc03b87da8087131c012ca6900110086004801b0042228c00187e30af617c436a800d004a0f3c24a8b9d151a00ee11c8490804b000c36a801b0be212dc2bd80428043002c00d802500421fac3eb82f70fa5008600d813b124a011c1e8803b009e1eb4410802116b2188c1bd85c70f4603c4140827b032601d402f85a8809f04ec1d58589003615ec2f886d5060a12dc0318199091a037c18582450395011e00d89250076011c44088210b46188c19285ab005603a2023c01b0af617c436a84b700c6204c021c2a108ae14640a581688077006c0dc4025801600ec3f587d7003617c42bd8025137609341858199048a2e8201dc13b002a006c005813b007603940128323046207bc2bf811f038500ee00d8925109e21042bd811f01ca0094116803b060d008609d858900362b04010403b8d4609b40cc86ee807334f4017c3170359009e126817a804702641218342803704ec02c801b00160b2404880228037002400d8cf7004600bc0138003005f006c264813b18a605cc012c0df02b62e2200dc04f0046006c012802785b6228a012c02700360094006813b0046033c3d181f90fd609041f08880804b))) (q (q (ReplayFast.packedGroup 6 0x7410b80bf00360d8c05c800480630004005803105321e6c02d805d040a021c08e858f0cca19740928115009e08640f385770aea0f1c2ff817b021e0e9c148809b033202a2043c03101ea165c14c89910b8e03ec4a5405d83fa048409d405b800200c408f829880630bbc18f8047061e0334078801d082a2f9c125835d09fd000601880030532100457e8001008200c4000800b030e066a018c031000220840ff808680630004020803103162aec088403585a2036c07b805a8063010440c81b315e6202c0b0826680530bd414a8031025a2d0c06d827080470dc417a809702dd0006005802300020a6c00140018046000402e80351042220401487ea806b16cc01a406d8442274a01ac05d103221e43f1802981ba274a000c023000200a441088c70fd6165c3d580728053231c01480dd0b66165c3f18d3700e500a640c84d515a2171c03640238002002c0118003109e203441e879b01ca019c4718825006a210401489d30fad00a60fe812b0b32065c0b2806f131a00a433640358016165c01380350fad009e0fe8120804700040a08123004602bc013808791462204072805d05f5009e01381ad010e1142013c6650cba29a425b8005004e1f8a057c023028219744108665004e02d2054c65d047a2eb405481450e21008e0fa8023015e06840a0800b022502be0fa800b0cba1e5c41087d3102619942c7805301d608640808115028a079c09285770aea0f1c2ff80af0d5e0a4438840eb852a0d740a081330b862d0c12a813880470d740a0881910f21f8c01181a70c32309411e402390320a541ae81410046170c10580eb027301ec094813f15ea0a02091c0010282231c01681230272032c0d6cac5000a060e4f987d482730504463802d104202d605a87d28247165c40c88310fc60b8c00280eb05fe06641178122822705bc043c6650cba2644534842b0b9a12fc1cd80670df636440438bc0805b0d740a08619125d0006016800080bb07f42cc82c50646017404c40018002060c000865d0226228c0bf8665004f0c8c09c4001822600040fa802715ca20840d0c88101d31fac060c0e513a5009e089835d004e000442e87a51146206407c85c30416045407480c110bd009e0898295004e060e572811b9042032e4f9883880bb032c67d402782260a5424b885d0f4a228c40c883100ba06840fe832302ca0b2c08d4001805a044c46381ad004e05fc572800082db01fc0b6805882ff228c64c805c804f044c2cb812506ba06bc5728027115e04840c18105076d009e2cb86070b8630fc01380e902fe0162036c597024a25bc46e87bd00fe01b20d7c59710ba1e94451881901f2170c10580270b1a03a402c814710bd06b608981ad005b33dc01640c98192228a0d6c497118e0a5402e81ad0003165c32e81250f5a21b441087eb10720394171867117220c0c00088af06a62a3a0d6c497118e0a54572805d90ba1e94451881900ba1f8a0d5c6d5013a095c34f41a9811e0c520d1c2a504dd02b602680ac81d7094c12a831b05d5010608a804081830494075409384a609545a140238b1a164c011820a80e718642348129009a18da020c041024a01cc05d80c10125065e167833c8047094c01140eb828e03aa0c9c4c9024a06464648a750b8e0e9c08a806c831f026c03283a70b8e131c5398b04831701cc08a817d009a04a43174153949a20c208fcae50005044e001800b109e20f43cd880d03ae19940338b050b8e054c1d380e51afd044642e87a501f22062011c111022605ac44d8022815b02b461c8280800f047c003418780e604aa0c2c397073205ec429417f828e1fda0acc6d502b105ee2c783e481f3326407c413b864204ea0bcc05302b604020bbc0f50fed001e113800682eb1da400340db81b6001a007c00f000d05ce24d800681b303640034035806a001a0b8c263000d041e083800682db0774003416583a2001a0afc609000d057662c800682b30de400341538abe001a0a4c5fb000d051e0e480068277074c00340f581ea001a09cc2b7000d04ce3658006826307c40034095812a001a04ec09d000d0306060800681430284003412f9bc2001a095c4b3000d00260048890822f045c00341278e26001a092c53b000d048e426800682431fa4003411b900a001a08cc3dd000d04562c8800681ab0354003410d875a001a071c0e3000d042e2948006820b392400341038c7a001a07dc105000d03ce6ea800681d710e400340e98782001a073cdb7000d034e6af8006819b33cc00340cb916e001a061c86f000d02f65b28006816f13d400340ad84ba001a055c5af000d029e0048918813f1774003409b8ac2001a047c1df000d02362ce800680ff0efc00340778bd6001a036c55b000d01962ae800680c7158c00340598aca001a02ac53f000d014629e8006809f0ebc003404d8842001a024c59f000d010e2f480068073075400340278776001a012c5a1000d006e3138006802b05940b18b428013151c003c0070012280400a4007800e006c0018819063e289c22d86d28013001c001800710ba0022010c049104d0026012868b000e005400d8009027619743d280210b16013416d85f1103212dc01381af16e602b42d2893f0852010c01c404d801a0092023c16b11190086012868b00420052012c007004a228a021c66f09f2176c3a1815c8073) (ReplayFast.packedGroup 6 0x360038009002a003400d87ab000a005c0368010802f06cc10b8016803700340048007002a05040d98217003623d4322801e803704a4106400d800a005440980530036001c0048141042e0a5c151800d01260ad200dc22101fd00560038009002a006c10b82970fc606040c14017841204f200ac00700d5003600a8217052e0a741518237168611bc09b4009801a0024009c0070026005c3d582d6802f00040038013000a0b3402982070b0e06ac41089cb0c3220e400b819e8027001416682070c3204a40098141041a28ec2378075018a040c030401382b2208430c80dd169a27e441c814b043d00260008005001a06142c38007002600240d3832f05fe00fc18385cd0baa0b9403e86650282007e01683a28013004c006800700120004332865f0c3204a400f8021041a199406e89f902960e8a010c04d0c320d1c51d86af08de017a00fc61906ba007a004c001002600342c3865f000e00144298619025200841a3820d01ba338426189910602096413280090c920542010c0050f42214c01e882b06ba083457e88788027000400685870cca001c00287971026014c30c8013043229a40f68021028609241a3861906e20ca43c2826b0655008600084b7000a204c332865f0d5e1ac42b484f70576115c40c82e10a4d004e00380051026003400983470c32007e6d985f680270004094804d0c32001440986650cbe1abc2ff863308de28ec036820c80232d34415400f82ae022a006c011000e0204007800d00361fac3c987d919c2037426184d70025006e0038210801b00440038081001e00343f587930fb2019c3f14011801e000400880070102006c2c2801f0fd62bf43f1401f8c32042c07183a708ae0fa402283230155006e30c80050fba0374071830108de0652008c129000e1864108820d0f261f641a3835d007a1f52007c0070fa602044108665001a1a4c26a8818801b18640a08168800f0284003800d1402007a006c0070366003c00d800d02fa035c008883913961faa006c007036605f406b8011004200343d280f88037001c41080d710162bcc40c4011800a0c8c02482d907220b1418b400f800a001c00d800f004e007c00889fb0049009e0d9800502fa0134094838f029605ac18b81a5006618cc10d865308ae11c427b810700f6144c08184c70fed006e064801a804b338c440401f904205f4526801e8037001c0d9817d009a04a41c7814b062e0694319821b08ae30a2008cce30fd5001e0508007000a006c012801115ca039417d8a011576009c06540258036001c007802501d2131c0df8945035a1f540a580e513f100960028881070206fc059401b9116001a007c00505b2003a003c0a10002006c4518819000a33dc42e87a5079e125407c817f06ba0a542e1820b0b1a00dc00386510075007602a814700c9006e00282d911461e9442e881901f2003a008c88110a61e8407c400f82ca01240564005800a1b540934005801e0014046861908d2256c31b81c104d2034a007c00f0021004e66582bf0601004600282170021003e53484b7011a001430c8469002614ac4ad8c2d04d205c4007401389260016002801302b62e3c4514013800a004c00d800119ee06cc1ad88d301721c140a9401b85de0c7c01280390a89004e0028ce309022062002c0130122004c002882100361fac0208e551145006e0a084690c3203bc0e0870f01a50016009801b008200c40d389bb0c320504002801c8063004c00d81410c320014405866b0745006e0098031003600d410887930fb2019a01ac0350fc5006e0a08371003605bc3f14041811a01ca01ac14101de11a430c85c70382027c03b8527041626440524031802601aa00ec2ed1031004e00e801300620c7c5fb80cd0f4500c645e8bf6805f0c4c0c780f102e900a632b805501460e92011c15d009a023407d805902da0e7a009c013003a046c00e8abb003a004c579880a8037009416581650646088c6a281fb147600ba009c023003a0a54013801b10421fac07281a71a3e192c17282e7146202c45ec8b93096e0e9c00980d3020a036428e83b700f206340f0401390da1eb414a835d187e169411d884300261fda00dc295001a029c0148031055201dc230801b076e06342f081e50c6100c61ae82f504761a146bb8ae9076e02642f0808480530a541ae82f501b22d0c11d8ae90f7a01fc02c402786ba01c2006c4c70019008e00e835d052a170c0118607187e00dc08280068047009c0df8022804f2b94014401d803a0c7c5fb80cd0de9007645187a510ba206407c801d1062238c4668c990b8e009c06387e2804f0094165832301aa046442f401d914620643d2885d01f20d7414a85c30416163401b80070037193c05b400d94de298c34b86930fb21e4c06880e10aad001e2d88035013100161ae892e80030004002800d000602740b98473013a030c573812e800b00040058005101a001c002800b101a009c13f4005801a0006002800100ba006c00e88a305321fac06f813505de06cc18f831d040205da00ec001000a006c0208001000a00740c98002803b006c02081b3099e0cc4133401b8036000c2d982988037017400d88a30fd6037c09a801b01ea048410087f6803733dc2d98068800b00c402080010062001414c8003024a131c0c84005863e011c0d98a2717ee015c0668389011e)) (q (ReplayFast.packedGroup 4 0x24009800300221f5c14c819b002e02ec40680e511c6209400a811d13f2052c19e82d50451005605d804d011a11a41454013813a2f240444011800a000c024810b00260e9c35a880c80130014001800b00220b243828005002a0814004811d138e0062004c0050016002400882c9011a00640d18dc701f50066002800900160bbc0794017800a000c0ae804d05de057c01480a30046012c0d18063078630e44128247081a052200ac0050016004416480030b66001400480490016004416489910b8e03ec0d183de802700a40274011800a000c24080050016000c0088299013a0024009812f00a212dc32d847313d20252009c005013a09b40974011800a047a004c0050006002c2008009059216cc3cd883d00ce0394471882500220814060811d000a0134046816d003a1f6a008c005009a0b240b282cf067a09ec121806e801303940048007047e04c2004c0050d1616cc006801101060022008c0050d162034671819a801b001441e879b01f22032004c2cf0031001e14c8005800a02440034005800e053c0068009000a001c050831f02f21fac07382d9021a0f7c0fb802b0fed0026003831f01420022006c6651496001c18f80cd17ee033c4a186f4801303343fb87a30351001600280a11101001e0068009000e004c040819d0fd5) (q (ReplayFast.packedGroup 3 0x17542e686470df603fc07e83d5029a15ac2b782930dc50026002800301be002405d8469052e124c0aa400d8012001c05d829701da01bc00680130212149a009c00504a60982006c18902c6059a003c00500060044004800701be1324382884f008600343eb89b9149e24a4420880d074e023405e8058801b001400480110006001c382884f0086037c024800d007213c402c400d800a000c0048011000e132406f8a251019001e0028007051a066a003c0050092001c1468039109e063c32b802e800f0014406800d000e03940988043096e09b402881168023001400880090006120416480bb07fe0a144124011800a) (ReplayFast.packedGroup 1 0x160014000865f0f3620f40088003000e0b2400680df09aa002408e858513c6003c24684a3090e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459265 : (runProg 6 (evenMask 217) (s2459265,get4 s2459265 0) p2459265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h28 h30 h44 h56 h58 h60 h64 h75 h91 h94 h106 h107 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459265 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z958 91),(R u37 Z1882 37),Z2817⟩,⟨⟨(R u7 Z303 7),Z4112,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1128 u94 94),Z2126,(R u121 Z3143 121)⟩,⟨(R (R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2408 u43 43),Z3388⟩,⟨(R u1 Z821 1),Z1642,Z2650,Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,(R u37 Z1907 37),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z338 7),(R Z4135 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),(R u37 Z2291 37),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R Z676 u30 30) u142 142),(R u91 Z1422 91),Z2478,Z3517⟩,⟨Z869,(R u101 (R u65 Z1698 65) 101),Z2689,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1050,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨(R u71 Z369 71),Z1210,Z2336,(R Z3260 u123 123)⟩,⟨(R u7 Z707 7),(R Z1496 u94 94),(R u121 Z2525 121),Z3632⟩,⟨Z891,Z1757,(R u101 Z2745 101),Z3969⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4089,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R (R Z1097 u30 30) u150 150),(R u120 Z2049 120),(R u57 Z3010 57)⟩,⟨(R u12 Z454 12),Z1235,Z2359,Z3319⟩,⟨(R u12 Z775 12),Z1583,(R Z2591 u122 122),Z3694⟩,⟨Z911,(R (R Z1839 u44 44) u164 164),(R u120 Z2783 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,(R u101 Z1889 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z312 7),Z4118,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3155⟩,⟨Z605,Z1317,(R u107 Z2420 107),Z3443⟩,⟨(R Z833 u145 145),(R Z1653 u94 94),(R u60 Z2661 60),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4052,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1021,(R u37 Z1911 37),(R u120 Z2900 120)⟩,⟨⟨(R u7 Z342 7),Z4148,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1177,(R u101 Z2310 101),Z3226⟩,⟨Z682,Z1447,Z2486,Z3525⟩,⟨Z876,Z1724,(R u37 Z2706 37),Z3927⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4072,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1056,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨(R u1 Z395 1),(R u120 Z1217 120),Z2342,Z3293⟩,⟨(R u7 Z725 7),Z1555,Z2547,Z3644⟩,⟨Z897,(R Z1787 u43 43),Z2758,Z3974⟩⟩,⟨⟨⟨Z267,Z4093,Z267,Z267⟩,(R (R Z1101 u30 30) u150 150),(R u120 Z2054 120),(R u57 Z3111 57)⟩,⟨Z458,(R u57 Z1253 57),Z2371,Z3324⟩,⟨Z782,(R u91 Z1590 91),Z2613,Z3742⟩,⟨Z918,(R (R Z1844 u44 44) u164 164),(R u120 Z2790 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4021,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z989,(R u101 Z1895 101),(R u120 Z2837 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),(R (R u107 Z2217 107) u123 123),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z635,(R Z1338 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩,⟨(R u65 Z847 65),Z1657,(R u120 Z2674 120),Z3897⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1028,(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z361 71),Z4156,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1187,(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z689,(R (R Z1471 u30 30) u157 157),(R u57 Z2493 57),Z3551⟩,⟨Z880,Z1729,(R u37 Z2716 37),Z3960⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121)⟩,⟨(R u12 Z443 12),Z1222,Z2346,Z3300⟩,⟨(R u12 Z764 12),Z1563,Z2560,Z3663⟩,⟨Z903,Z1818,Z2771,Z3980⟩⟩,⟨⟨⟨Z285,Z4101,Z285,Z285⟩,Z1109,Z2059,(R u57 Z3118 57)⟩,⟨Z483,(R u121 Z1268 121),(R Z2378 u106 106),Z3351⟩,⟨Z804,Z1606,(R Z2620 u179 179),Z3752⟩,⟨(R Z942 u27 27),Z1865,(R u120 Z2794 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4025 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1901 101),Z2847⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4130,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3187⟩,⟨Z652,(R u91 (R u75 Z1375 75) 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩,⟨Z864,(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z365 71),Z4167,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1199,Z2330,Z3251⟩,⟨(R Z701 u94 94),Z1490,(R u57 Z2506 57),Z3609⟩,⟨Z884,Z1737,(R u101 Z2732 101),Z3965⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,Z1080,Z2022,(R u121 Z2944 121)⟩,⟨Z450,(R u120 Z1226 120),Z2351,(R u120 Z3310 120)⟩,⟨(R u12 Z770 12),(R Z1578 u27 27),(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨Z907,Z1828,(R Z2776 u56 56),Z3985⟩⟩,⟨⟨⟨Z291,(R Z4105 u106 106),Z291,Z291⟩,(R Z1123 u94 94),(R Z2086 u43 43),(R u121 Z3136 121)⟩,⟨(R u12 Z557 12),(R u121 Z1279 121),Z2385,Z3382⟩,⟨Z811,(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2645 u123 123),Z3757⟩,⟨Z947,Z1870,Z2798,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4011,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z961 91),(R u37 Z1883 37),Z2821⟩,⟨⟨(R u7 Z304 7),Z4113,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,Z2135,(R u121 Z3144 121)⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u107 Z2409 107),Z3390⟩,⟨(R u1 Z823 1),Z1650,Z2651,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u37 Z1908 37),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z339 7),(R Z4138 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R Z2299 u173 173),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z678 u30 30) u142 142),(R u91 Z1425 91),Z2482,Z3519⟩,⟨Z871,(R u101 (R u65 Z1703 65) 101),(R u120 Z2692 120),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4068,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,Z1957,(R u57 Z2924 57)⟩,⟨(R u71 Z370 71),(R u120 Z1212 120),Z2339,(R Z3262 u123 123)⟩,⟨(R u7 Z713 7),(R Z1497 u94 94),(R u121 Z2529 121),Z3633⟩,⟨Z892,(R Z1760 u106 106),(R u101 Z2746 101),Z3970⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2051 120),Z3105⟩,⟨(R u12 Z455 12),(R u57 Z1242 57),Z2365,Z3320⟩,⟨(R u12 Z776 12),(R u91 Z1584 91),(R Z2592 u122 122),Z3696⟩,⟨Z913,(R (R Z1840 u44 44) u164 164),Z2784,(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u101 Z1890 101),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z314 7),Z4119,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1139 7),(R (R Z2142 u58 58) u170 170),Z3158⟩,⟨Z609,Z1328,(R Z2432 u79 79),Z3445⟩,⟨(R u65 Z840 65),(R Z1654 u94 94),(R u60 Z2662 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4053,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u37 Z1913 37),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z343 7),Z4151,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R u101 Z2311 101),Z3231⟩,⟨Z683,(R (R Z1468 u30 30) u157 157),Z2487,Z3545⟩,⟨Z877,Z1726,(R u37 Z2710 37),Z3929⟩⟩,⟨⟨⟨Z157,Z4073,Z157,Z157⟩,Z1058,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨(R u1 Z396 1),Z1219,Z2343,Z3294⟩,⟨Z758,Z1556,Z2548,Z3645⟩,⟨Z899,(R Z1791 u43 43),Z2760,Z3975⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4094,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1102 u30 30) u150 150),Z2055,(R u57 Z3112 57)⟩,⟨Z459,(R u57 Z1254 57),Z2375,Z3325⟩,⟨Z798,(R u91 Z1592 91),(R Z2615 u179 179),Z3743⟩,⟨Z921,Z1845,(R u120 Z2791 120),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R u107 Z2254 107),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z1339 u94 94) u122 122),(R (R Z2457 u44 44) u176 176),Z3470⟩,⟨(R u65 Z849 65),(R Z1658 u94 94),Z2676,Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1030,(R u101 Z1933 101),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z362 71),Z4157,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1193,(R u101 Z2322 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z691,(R (R Z1472 u30 30) u157 157),(R u57 Z2497 57),Z3555⟩,⟨Z881,Z1732,(R u37 Z2719 37),Z3961⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4079,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121)⟩,⟨(R u12 Z444 12),(R u120 Z1223 120),Z2347,(R u120 Z3304 120)⟩,⟨(R u12 Z765 12),Z1568,(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨Z904,Z1819,Z2772,Z3981⟩⟩,⟨⟨⟨Z286,Z4102,Z286,Z286⟩,Z1112,Z2064,(R u57 Z3123 57)⟩,⟨(R (R (R Z488 u73 73) u76 76) u106 106),(R u121 Z1270 121),(R Z2380 u106 106),Z3359⟩,⟨(R (R Z806 u76 76) u79 79),Z1614,(R Z2641 u123 123),Z3753⟩,⟨(R Z943 u27 27),Z1866,(R u120 Z2795 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,(R u71 Z1161 71),(R u37 Z2281 37),(R Z3205 u122 122)⟩,⟨(R (R Z673 u30 30) u142 142),(R u91 (R u75 Z1384 75) 91),Z2465,Z3500⟩,⟨Z865,(R u37 (R u1 Z1677 1) 37),Z2683,Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1046 u5 5),(R u101 Z1938 101),(R u57 Z2920 57)⟩,⟨(R u71 Z366 71),(R Z1205 u56 56),Z2332,Z3257⟩,⟨(R Z702 u94 94),Z1493,(R u121 Z2516 121),Z3610⟩,⟨Z885,Z1750,(R u101 Z2736 101),Z3966⟩⟩,⟨⟨⟨Z186,Z4084,Z186,Z186⟩,Z1083,Z2029,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u12 Z451 12),(R u120 Z1227 120),Z2353,(R Z3313 u124 124)⟩,⟨(R u12 Z771 12),(R Z1579 u27 27),(R Z2588 u122 122),Z3689⟩,⟨Z908,Z1831,(R Z2777 u56 56),Z3986⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,(R Z1124 u94 94),(R u121 (R u107 Z2102 107) 121),(R u121 Z3137 121)⟩,⟨(R (R (R u12 (R Z567 u11 11) 12) u28 28) u140 140),Z1288,Z2386,Z3384⟩,⟨(R u1 Z814 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2646 u123 123),Z3810⟩,⟨(R u91 Z948 91),(R u37 Z1874 37),Z2799,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4012,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z966 u67 67),(R u37 Z1885 37),Z2824⟩,⟨⟨(R u7 Z305 7),(R Z4114 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1132 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨Z599,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2411,Z3415⟩,⟨(R u1 Z825 1),Z1651,(R u60 Z2655 60),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,(R u37 Z1909 37),(R u120 Z2892 120)⟩,⟨⟨(R u7 Z340 7),(R Z4139 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),(R u101 Z2304 101),Z3211⟩,⟨Z679,Z1431,Z2483,Z3521⟩,⟨Z873,(R u101 (R u65 Z1704 65) 101),Z2700,(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,Z1053,Z1958,(R u57 Z2925 57)⟩,⟨Z386,Z1213,Z2340,(R Z3263 u123 123)⟩,⟨(R u7 Z714 7),(R Z1498 u94 94),Z2537,Z3635⟩,⟨Z894,(R Z1763 u106 106),Z2748,(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,(R Z1099 u150 150),Z2052,(R u57 Z3106 57)⟩,⟨(R u12 Z456 12),(R u57 Z1244 57),Z2369,Z3321⟩,⟨(R u12 Z777 12),(R u91 Z1586 91),(R Z2593 u122 122),Z3703⟩,⟨Z914,(R (R Z1842 u44 44) u164 164),Z2786,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4019,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,(R u101 Z1891 101),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1143 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3166⟩,⟨(R Z621 u5 5),(R (R Z1336 u94 94) u122 122),Z2435,Z3446⟩,⟨(R u65 Z843 65),(R Z1655 u94 94),Z2663,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u37 Z1915 37),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z344 7),Z4152,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1183,(R u101 Z2316 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z685,(R (R Z1469 u30 30) u157 157),Z2488,Z3547⟩,⟨Z878,Z1727,(R u37 Z2712 37),Z3935⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4074,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1064,(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z410 u11 11) u137 137),Z1220,Z2344,(R u120 Z3298 120)⟩,⟨(R u12 Z759 12),Z1557,Z2551,Z3651⟩,⟨Z901,(R u107 Z1799 107),Z2762,Z3978⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4099,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1103,(R u120 Z2056 120),(R u57 Z3116 57)⟩,⟨Z460,(R Z1256 u27 27),(R Z2376 u106 106),Z3327⟩,⟨Z799,Z1594,(R Z2616 u179 179),Z3745⟩,⟨Z924,Z1847,(R u120 Z2792 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z322 71),Z4128,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1149 7),(R (R (R Z2275 u76 76) u106 106) u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R Z1340 u94 94) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3475⟩,⟨(R u65 Z856 65),Z1659,Z2677,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,(R u101 Z1934 101),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z363 71),Z4160,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1194,Z2325,(R (R Z3236 u64 64) u191 191)⟩,⟨Z696,(R Z1473 u157 157),(R u57 Z2499 57),Z3560⟩,⟨Z882,Z1734,(R Z2722 u181 181),Z3962⟩⟩,⟨⟨⟨Z164,Z4080,Z164,Z164⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨Z446,(R u120 Z1224 120),Z2348,(R u120 Z3305 120)⟩,⟨Z768,Z1569,(R (R Z2563 u58 58) u178 178),Z3666⟩,⟨Z905,Z1822,Z2773,Z3983⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1114,(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨(R (R (R Z489 u73 73) u76 76) u106 106),(R u121 (R u91 Z1274 91) 121),(R Z2381 u106 106),Z3372⟩,⟨(R (R Z807 u76 76) u79 79),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2642 u123 123),Z3754⟩,⟨Z944,Z1867,Z2796,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4028,(R u1 Z41 1),(R u1 Z41 1)⟩,Z997,Z1905,Z2858⟩,⟨⟨(R u7 Z335 7),(R Z4133 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),(R u37 Z2284 37),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z674 u142 142),(R (R u91 Z1389 91) u123 123),Z2473,Z3501⟩,⟨Z866,(R u37 (R u1 Z1678 1) 37),(R u120 Z2685 120),Z3911⟩⟩,⟨⟨⟨Z87,Z4065,Z87,Z87⟩,(R Z1047 u5 5),(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨(R u71 Z367 71),(R Z1206 u56 56),Z2333,(R Z3258 u123 123)⟩,⟨(R Z703 u94 94),(R Z1494 u94 94),(R u121 Z2519 121),Z3611⟩,⟨Z887,Z1751,(R u101 Z2740 101),Z3967⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R Z4085 u106 106),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1088,(R Z2034 u56 56),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u12 Z452 12),(R u120 Z1228 120),Z2354,Z3317⟩,⟨Z772,(R u91 Z1580 91),(R Z2589 u122 122),Z3690⟩,⟨Z909,Z1834,(R u120 Z2780 120),Z3987⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4108,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1126 u94 94),Z2122,(R u121 Z3138 121)⟩,⟨(R (R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44) u140 140),Z1296,Z2392,Z3385⟩,⟨(R u1 Z817 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2647,Z3811⟩,⟨(R u91 Z952 91),(R u37 Z1876 37),Z2804,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z311 7),(R Z4115 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1135 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z602,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u107 Z2414 107),Z3441⟩,⟨(R u1 Z830 1),Z1652,(R u60 Z2656 60),Z3824⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4051,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1020,(R u37 Z1910 37),(R u120 Z2896 120)⟩,⟨⟨(R u7 Z341 7),Z4147,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),(R u101 Z2307 101),Z3225⟩,⟨Z680,(R (R Z1446 u76 76) u124 124),Z2485,Z3524⟩,⟨Z875,Z1712,(R u37 Z2703 37),Z3925⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4070 u106 106),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨(R u1 Z392 1),(R u120 Z1215 120),Z2341,(R u120 Z3292 120)⟩,⟨(R u7 Z719 7),Z1553,Z2541,Z3641⟩,⟨Z895,Z1765,Z2753,Z3973⟩⟩,⟨⟨⟨Z264,Z4092,Z264,Z264⟩,(R (R Z1100 u30 30) u150 150),(R u120 Z2053 120),(R u57 Z3110 57)⟩,⟨Z457,(R u57 Z1245 57),Z2370,Z3322⟩,⟨Z778,Z1588,Z2594,Z3706⟩,⟨Z917,(R (R Z1843 u44 44) u164 164),Z2788,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4020,(R u65 Z33 65),(R u65 Z33 65)⟩,Z983,(R u101 Z1892 101),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1145 7),(R u107 (R u75 Z2214 75) 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z625 u5 5),(R (R Z1337 u94 94) u122 122),Z2439,Z3449⟩,⟨(R u65 Z845 65),(R Z1656 u94 94),(R u60 Z2667 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1025,(R Z1931 u166 166),(R u120 Z2907 120)⟩,⟨⟨(R Z360 u136 136),Z4153,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1184,(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z687,(R (R Z1470 u30 30) u157 157),(R u57 Z2490 57),Z3550⟩,⟨Z879,Z1728,(R u37 Z2714 37),Z3937⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4077,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1067,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121)⟩,⟨Z440,(R u120 Z1221 120),Z2345,(R u120 Z3299 120)⟩,⟨Z761,Z1562,Z2554,Z3661⟩,⟨Z902,(R Z1814 u67 67),Z2770,Z3979⟩⟩,⟨⟨⟨Z284,Z4100,Z284,Z284⟩,Z1108,(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨Z465,(R u121 (R u91 Z1265 91) 121),(R Z2377 u106 106),Z3328⟩,⟨Z800,(R u91 Z1597 91),(R Z2618 u179 179),Z3746⟩,⟨(R Z938 u27 27),Z1858,(R u120 Z2793 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1899 101),Z2843⟩,⟨⟨(R u71 Z332 71),Z4129,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1151 u151 151),Z2276,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u91 (R u75 Z1373 75) 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨Z859,(R u37 (R u1 Z1666 1) 37),(R u120 Z2679 120),Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1034,(R u101 Z1936 101),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z364 71),Z4161,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1196,Z2329,Z3239⟩,⟨(R Z699 u94 94),Z1487,(R u57 Z2503 57),Z3608⟩,⟨Z883,Z1735,(R u101 Z2729 101),Z3964⟩⟩,⟨⟨⟨Z179,Z4082,Z179,Z179⟩,Z1076,Z2011,(R u121 Z2943 121)⟩,⟨Z447,Z1225,Z2349,Z3306⟩,⟨(R u12 Z769 12),(R Z1574 u27 27),(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨Z906,Z1825,(R Z2774 u56 56),Z3984⟩⟩,⟨⟨⟨Z290,Z4104,Z290,Z290⟩,Z1121,(R u57 Z2074 57),(R u121 Z3132 121)⟩,⟨(R (R (R Z490 u73 73) u76 76) u106 106),(R u121 (R u91 Z1276 91) 121),Z2382,Z3380⟩,⟨(R (R Z809 u76 76) u79 79),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2644 u123 123),Z3756⟩,⟨(R u91 Z945 91),Z1869,Z2797,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4029,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1011,(R u37 Z1906 37),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z336 7),(R Z4134 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),(R u37 Z2285 37),(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R Z675 u30 30) u142 142),(R u91 Z1421 91),Z2476,Z3505⟩,⟨Z868,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4066,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1049 u5 5),(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨(R u71 Z368 71),Z1209,Z2335,(R Z3259 u123 123)⟩,⟨(R Z704 u94 94),(R Z1495 u94 94),(R u121 Z2523 121),Z3613⟩,⟨Z889,Z1754,(R u101 Z2742 101),Z3968⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4086 u106 106),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1089,(R Z2035 u56 56),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u12 Z453 12),Z1229,Z2358,Z3318⟩,⟨Z774,Z1581,Z2590,Z3691⟩,⟨Z910,Z1837,(R u120 Z2781 120),Z3988⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4109,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1127 u94 94),Z2124,(R u121 Z3142 121)⟩,⟨(R (R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2404 u43 43),Z3386⟩,⟨(R u1 Z819 1),Z1641,(R u60 Z2649 60),Z3816⟩,⟨(R u91 Z954 91),(R u37 Z1880 37),Z2806,(R Z4008 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459265 ok2459265)
