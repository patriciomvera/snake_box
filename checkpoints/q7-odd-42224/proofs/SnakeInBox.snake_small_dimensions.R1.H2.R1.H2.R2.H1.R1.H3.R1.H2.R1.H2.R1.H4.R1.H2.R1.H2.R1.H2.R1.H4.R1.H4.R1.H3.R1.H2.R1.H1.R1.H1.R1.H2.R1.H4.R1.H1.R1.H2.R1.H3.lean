import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2289809 : Store4 := (node (node (node (node (node (node (lf 141841429315590) (lf 17046683706) (lf 141841429315590) (lf 141841429315590)) (lf 1433647) (lf 531476438915366934) (lf 17114783975)) (node (node (lf 2214731785) (lf 139652339056726) (lf 2214731785) (lf 2214731785)) (lf 4228341787) (lf 121510330736797) (lf 3326217)) (node (lf 119307280507029) (lf 5167980613) (lf 4353927054535982596166) (lf 3219847)) (node (lf 53328528777241) (lf 13758931085) (lf 110621361574202983892762670) (lf 13892812828))) (node (node (node (lf 1105927) (lf 1597519) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 119311441666201) (lf 8255135803)) (node (lf 5570224147) (lf 35738356211743) (lf 123710025195679) (lf 3326241)) (node (lf 10404369013426501148690) (lf 8486430125394151096454) (lf 7047274569) (lf 1105987)) (node (lf 88521223381137) (lf 53331750395921) (lf 508967238281003088) (lf 1695912))) (node (node (node (lf 110512261111941) (lf 13893173320) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 14832853203) (lf 2089087)) (node (lf 954848893111279748) (lf 140200686117039) (lf 53332622934096) (lf 3350935)) (node (lf 121506572181645) (lf 128107668906121) (lf 7449960491) (lf 16107233392)) (node (lf 1324087980348203014) (lf 8265082710607389065360) (lf 1007699) (lf 14228488276))) (node (node (node (lf 385055) (lf 16107044943) (lf 385055) (lf 385055)) (lf 64874877337622) (lf 53332555702301) (lf 1148553160883421374)) (node (lf 118209782161559) (lf 106115624272048) (lf 1859683) (lf 3178845)) (node (lf 10805829783) (lf 1925315) (lf 139104396091597) (lf 116558433779736)) (node (lf 1044931881915957384) (lf 14698569875) (lf 1859763) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 12885549120) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 122609976533143) (lf 16577781943)) (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 532539) (lf 1826911) (lf 3260687)) (node (lf 119309428007061) (lf 117111747322053) (lf 9076870068535266394310) (lf 10470088732)) (node (lf 53328528744465) (lf 1695823) (lf 132507192058031) (lf 126454307012636))) (node (node (node (lf 581639) (lf 14362894422) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 123709622395033) (lf 17114816747)) (node (lf 10403111059) (lf 34638576148527) (lf 140202699612375) (lf 3326247)) (node (lf 86871888846994) (lf 40136939708425) (lf 132506789404873) (lf 1695751)) (node (lf 123705863938193) (lf 62128917192721) (lf 132507192107241) (lf 15436415078))) (node (node (node (lf 110512261243017) (lf 126457259802696) (lf 110512261243017) (lf 110512261243017)) (lf 106114751733905) (lf 16846119067) (lf 572024230805094494)) (node (lf 47830433718291) (lf 864796144030826654) (lf 53332488618016) (lf 3227975)) (node (lf 990878240020267148) (lf 8560262138234951729288) (lf 16040943787) (lf 17046757502)) (node (lf 100617059377319) (lf 5839167571) (lf 2056437) (lf 16107536496))) (node (node (node (lf 1433745) (lf 17046683727) (lf 1433745) (lf 1433745)) (lf 7010591510958326464662) (lf 139103322218715) (lf 3195139)) (node (lf 6715326495144419672198) (lf 106115221553312) (lf 15772475619) (lf 3211615)) (node (lf 12819095707) (lf 5436448837) (lf 1135039063399416012) (lf 131951596797976)) (node (lf 1400875) (lf 6174711890) (lf 16913440980) (lf 12885426234)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 9076770979996205891734) (lf 8523849851)) (node (node (lf 14026940557) (lf 138554572243056) (lf 14026940557) (lf 14026940557)) (lf 532509) (lf 53332690001951) (lf 3277079)) (node (lf 7969822190145161576596) (lf 954875284410613892) (lf 9076870068535266164902) (lf 1409159)) (node (lf 87046200935750735069642768) (lf 909391) (lf 140203773452463) (lf 1409192))) (node (node (node (lf 1630343) (lf 15436636262) (lf 1630343) (lf 1630343)) (lf 97318524526761) (lf 1008925627905540248) (lf 68727664902236)) (node (lf 117108525670547) (lf 69823216705567) (lf 8265145767599913156766) (lf 3178801)) (node (lf 51129505521691) (lf 468414498119122952) (lf 131957033582792) (lf 14228185172)) (node (lf 123708011454617) (lf 132505178579145) (lf 1085498367919587504) (lf 12215222326))) (node (node (node (lf 95118293082253) (lf 14227767375) (lf 95118293082253) (lf 95118293082253)) (lf 12282388643) (lf 68725987057755) (lf 572022031244836926)) (node (lf 47832446984211) (lf 4362592305) (lf 123709890961617) (lf 3244363)) (node (lf 2214846487) (lf 12175328519692063703106) (lf 8389501035) (lf 100065759117336)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 2056439) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 126458065109076) (lf 1433759) (lf 1433759)) (lf 9076653869361651826838) (lf 139103053766813) (lf 3260675)) (node (lf 18143619768329) (lf 680003) (lf 893027) (lf 3342687)) (node (lf 14966841503) (lf 7315497029) (lf 69826572574827) (lf 11544002588)) (node (lf 129204361732267) (lf 8117540287063797563540) (lf 974935) (lf 647226)))) (node (node (node (node (lf 13221568645) (lf 139650862661696) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 119311441764553) (lf 8523833451)) (node (lf 14027071633) (lf 1423205656265441308) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 860263) (lf 1105978)) (node (lf 123705863954589) (lf 1958095) (lf 1974385) (lf 1376323))) (node (node (node (lf 1188989885118226438) (lf 16913031292) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 132503030849705) (lf 6241869907) (lf 139105000128732)) (node (lf 117108525670533) (lf 96114251522628260181950494) (lf 53332690051153) (lf 3244349)) (node (lf 86322065875085) (lf 119311039013063) (lf 1925227) (lf 15033491552)) (node (lf 11476983971) (lf 132506252353737) (lf 1007735) (lf 1597612))) (node (node (node (lf 918828891648401540) (lf 15033172047) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638307581975) (lf 53332555767885) (lf 1148555360443678942)) (node (lf 100615582834835) (lf 35738289045536) (lf 1013431976714764448) (lf 3342673)) (node (lf 4228112407) (lf 1925325) (lf 8389501005) (lf 13087473688)) (node (lf 128105521225897) (lf 14698586323) (lf 2056419) (lf 13893025846))) (node (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 101717107875993) (lf 139103322218701) (lf 3350935)) (node (lf 17593863946248) (lf 1728707) (lf 892997) (lf 3309935)) (node (lf 35736342749209) (lf 15906513101) (lf 69826572574767) (lf 10469531676)) (node (lf 96768634470540) (lf 9003002018649834291348) (lf 8523800631) (lf 15033172026))))) (node (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 3288719403) (lf 531472590289027094) (lf 17114783959)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 8254906427) (lf 139103053717661) (lf 3162383)) (node (lf 88520954929289) (lf 5704851525) (lf 4353927054535982596134) (lf 10200743943)) (node (lf 53328528777233) (lf 15906611405) (lf 132507192090855) (lf 116558702215196))) (node (node (node (lf 73735) (lf 14227767363) (lf 73735) (lf 73735)) (lf 16040452263) (lf 123709622493385) (lf 17114833147)) (node (lf 45081721749523) (lf 69823350956087) (lf 140202833862871) (lf 3211559)) (node (lf 87421711769747) (lf 8486466157489704943750) (lf 925801) (lf 1597575)) (node (lf 106113677893785) (lf 62128917192777) (lf 508967238281003056) (lf 14228455508))) (node (node (node (lf 92919001391241) (lf 116561655005256) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 16846135515) (lf 69827243663455)) (node (lf 1237015) (lf 140200686117023) (lf 436900847076114464) (lf 3178821)) (node (lf 720662262378037388) (lf 8560262142083443769540) (lf 4501501009324950700074) (lf 16912449543)) (node (lf 1324114368627269638) (lf 8855378520966094717072) (lf 811091) (lf 14362706006))) (node (node (node (lf 9961593105864873607174) (lf 16107823216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015642841255) (lf 105181121531399715726917660) (lf 9408965512754617893054)) (node (lf 100615985488019) (lf 106115624272032) (lf 843875) (lf 3195229)) (node (lf 12819112095) (lf 1925339) (lf 139104396091565) (lf 117657945423896)) (node (lf 1044936279962468488) (lf 1744981) (lf 1728691) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 13893107776) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 9076798002144061571270) (lf 16577650871)) (node (node (lf 5436219409) (lf 131956831289446) (lf 5436219409) (lf 5436219409)) (lf 483357) (lf 53332690034775) (lf 3293455)) (node (lf 119309428007049) (lf 112713432342661) (lf 9076870068535266394278) (lf 1376263)) (node (lf 53330676293657) (lf 663631) (lf 140203907735727) (lf 131951865233436))) (node (node (node (lf 1122439) (lf 15033172035) (lf 1122439) (lf 1122439)) (lf 62126769446929) (lf 1008925627905638600) (lf 17114816731)) (node (lf 7748434236364146507923) (lf 34638576148511) (lf 122610245099679) (lf 3195179)) (node (lf 119857371906203) (lf 44535120453641) (lf 132506789404841) (lf 1105999)) (node (lf 123708011454621) (lf 101553310987325458780586000) (lf 132507192107217) (lf 16107503728))) (node (node (node (lf 6198790635083801870468) (lf 131954818023496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607913) (lf 9224371956933029675162) (lf 572024230805094462)) (node (lf 30238650343447) (lf 1144019871287591070) (lf 123710025212113) (lf 3342663)) (node (lf 990879889489035404) (lf 8560262142083443769480) (lf 9224444023324234498218) (lf 85772107743256)) (node (lf 127005338443943) (lf 6107603027) (lf 2007267) (lf 16912842876))) (node (node (node (lf 1695889) (lf 17047347326) (lf 1695889) (lf 1695889)) (lf 9076653869361651925158) (lf 123709890977949) (lf 3219847)) (node (lf 7895918115861830975622) (lf 1597507) (lf 15504007331) (lf 3244383)) (node (lf 14966579355) (lf 6241787981) (lf 1080994218401956012) (lf 138548666662936)) (node (lf 163831125229611) (lf 5704925252) (lf 2023543) (lf 548922)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 9076798002144061472918) (lf 8389615723)) (node (node (lf 10805715081) (lf 139654083887216) (lf 10805715081) (lf 10805715081)) (lf 1024065) (lf 69825498701855) (lf 3162395)) (node (lf 7969822186296669536392) (lf 1630279) (lf 9076870067985174806694) (lf 12214255623)) (node (lf 87046201075363972919820304) (lf 1712335) (lf 8855513644349823500462) (lf 12215189558))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 1008925627771322520) (lf 139104664527069)) (node (lf 86321931657349) (lf 69823216672815) (lf 9371954918371161129118) (lf 3309873)) (node (lf 6241361947) (lf 468418346611163144) (lf 131957033582760) (lf 14362001415)) (node (lf 123708011454609) (lf 132506252353741) (lf 1085498367919390896) (lf 1409082))) (node (node (node (lf 95118293049477) (lf 14228774996) (lf 95118293049477) (lf 95118293049477)) (lf 12282388627) (lf 53332555816989) (lf 140204578693311)) (node (lf 47832447049751) (lf 4362592289) (lf 123709890961569) (lf 3260747)) (node (lf 4228128799) (lf 1695949) (lf 8389533805) (lf 10201022488)) (node (lf 8486322024707362447494) (lf 6107586579) (lf 2023651) (lf 12214362166))) (node (node (node (lf 1695903) (lf 131955623329876) (lf 1695903) (lf 1695903)) (lf 9076653868811560468630) (lf 123709890928845) (lf 3285391)) (node (lf 17593863946248) (lf 811075) (lf 811077) (lf 3211631)) (node (lf 1318945) (lf 7315628109) (lf 62129856929839) (lf 100066027552796)) (node (lf 129204227498147) (lf 9003002018649834406036) (lf 974903) (lf 1695802)))) (node (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (lf 11745452199) (lf 119311441764505) (lf 8523833435)) (node (lf 14027202705) (lf 1564735) (lf 105785658223678075989245982) (lf 3326235)) (node (lf 50031738707987) (lf 98531217821735768159698950) (lf 7047274569) (lf 12885426183)) (node (lf 106113677910169) (lf 1712209) (lf 62129856946257) (lf 1597608))) (node (node (node (lf 92918464454789) (lf 17046683715) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 6376087579) (lf 139105000063196)) (node (lf 954848893111279762) (lf 106115691372719) (lf 53332690051105) (lf 3277117)) (node (lf 121506572230797) (lf 128107668906183) (lf 7449976939) (lf 15435874311)) (node (lf 1017911383730471075) (lf 123709085524113) (lf 974947) (lf 13423181896))) (node (node (node (lf 253969) (lf 15034081376) (lf 253969) (lf 253969)) (lf 34088551759894) (lf 68725987057749) (lf 1148555360443678910)) (node (lf 118207768879251) (lf 106115691389105) (lf 1013431976714698912) (lf 3227987)) (node (lf 6375596055) (lf 1794255) (lf 139104396091627) (lf 109961363914776)) (node (lf 128105521160329) (lf 14295916691) (lf 2056403) (lf 116560447045686))) (node (node (node (lf 1140957193) (lf 126458199326806) (lf 1140957193) (lf 1140957193)) (lf 106115288604825) (lf 123709890863261) (lf 3178761)) (node (lf 2147688456) (lf 1859779) (lf 59380608024644) (lf 3342703)) (node (lf 53328528793625) (lf 14027432077) (lf 69826438324327) (lf 13087506460)) (node (lf 129754184655018) (lf 1761367) (lf 7986798679) (lf 15435874362))))) (node (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 531476438915268630) (lf 17114783927)) (node (node (lf 5435957257) (lf 131956428636256) (lf 5435957257) (lf 5435957257)) (lf 8254873627) (lf 139103053652125) (lf 3211535)) (node (lf 119307817394327) (lf 5704884293) (lf 4353900032388126785574) (lf 10201653272)) (node (lf 53330676293661) (lf 14832738445) (lf 140203907735787) (lf 117658213859356))) (node (node (node (lf 188423) (lf 14228676692) (lf 188423) (lf 188423)) (lf 16040583343) (lf 123709622493337) (lf 16980599019)) (node (lf 10134659219) (lf 69823350956079) (lf 123710025162911) (lf 3227943)) (node (lf 120407194837147) (lf 1646665) (lf 860233) (lf 13422362631)) (node (lf 123705863938201) (lf 53331750363153) (lf 508967238012370992) (lf 14362673238))) (node (node (node (lf 110511187435657) (lf 117661166649416) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 14832853147) (lf 69827243532351)) (node (lf 17044108140563) (lf 140200551833775) (lf 53332622934048) (lf 3227973)) (node (lf 990879889489084564) (lf 7969930299079227113608) (lf 16040960235) (lf 16912539772)) (node (lf 100616656707747) (lf 8855446076609906966672) (lf 67078128943186) (lf 15033794656))) (node (node (node (lf 1187975) (lf 16912449615) (lf 1187975) (lf 1187975)) (lf 105015642742935) (lf 105181121517887267174711324) (lf 3162371)) (node (lf 118209782145171) (lf 106115624206496) (lf 876643) (lf 3244381)) (node (lf 14966595743) (lf 1053962173398220994) (lf 132507057627309) (lf 123155503644696)) (node (lf 8560118009301034123400) (lf 51132995625029) (lf 9224480056518695862450) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 116561118134336) (lf 1335431) (lf 1335431)) (lf 7449468971) (lf 8191327264458147414166) (lf 1144050110474928310)) (node (node (lf 2951695242168969035784) (lf 138553901154406) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1024059) (lf 69825498701915) (lf 3326223)) (node (lf 6789122479188201341064) (lf 117111478853765) (lf 8781695141208057757862) (lf 1376391)) (node (lf 53330676293649) (lf 647239) (lf 140203773485287) (lf 138548935098396))) (node (node (node (lf 1237127) (lf 15033983072) (lf 1237127) (lf 1237127)) (lf 1369129474381430800) (lf 1008925627905638552) (lf 2072701)) (node (lf 86321931657363) (lf 69823216705591) (lf 140202699612319) (lf 3244331)) (node (lf 119857371898002) (lf 44535120437257) (lf 128108608430249) (lf 1695879)) (node (lf 106113677861009) (lf 101553901283135817486237712) (lf 132507192107185) (lf 16912810108))) (node (node (node (lf 86321394720901) (lf 138551887888456) (lf 86321394720901) (lf 86321394720901)) (lf 132503030800529) (lf 1810525) (lf 572024230804963390)) (node (lf 47832447000599) (lf 1144019320927797406) (lf 123710025212065) (lf 3162443)) (node (lf 1302559) (lf 8560262142083443753096) (lf 1941613) (lf 11275534360)) (node (lf 127005875314855) (lf 5704933395) (lf 2007251) (lf 17047060606))) (node (node (node (lf 1302663) (lf 117661971955796) (lf 1302663) (lf 1302663)) (lf 9076653869361651925142) (lf 139103053766869) (lf 3227907)) (node (lf 7896026205551489900678) (lf 565315) (lf 15772442787) (lf 3277151)) (node (lf 12819095703) (lf 7315529805) (lf 1957999) (lf 139648178307096)) (node (lf 163834346455083) (lf 6174711876) (lf 1040503) (lf 1597498)))) (node (node (node (node (lf 873787397950718084) (lf 131954281152576) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 9076798001593970114710) (lf 8389615707)) (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 8389140509) (lf 69825364451415) (lf 3195163)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 1908841) (lf 12214919222)) (node (lf 88521357631641) (lf 1695943) (lf 9372026984762365821102) (lf 1376314))) (node (node (node (lf 40133852274697) (lf 16107724912) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849709) (lf 1794139) (lf 1139548161054703836)) (node (lf 117108525703317) (lf 69823216672799) (lf 9371950412022486253726) (lf 3326257)) (node (lf 6241394717) (lf 468418346611146760) (lf 128108541313192) (lf 14362402902)) (node (lf 8264866511433774596240) (lf 123709085556881) (lf 1085498367650955440) (lf 12886310976))) (node (node (node (lf 112711552966797) (lf 14362001487) (lf 112711552966797) (lf 112711552966797)) (lf 100067571941522) (lf 68725718605909) (lf 140204310257855)) (node (lf 84023517438318590189256710) (lf 35738356162593) (lf 1013431976714764496) (lf 3342667)) (node (lf 6375612447) (lf 1679555) (lf 7584194637) (lf 105563317338136)) (node (lf 101716705222823) (lf 102157552558725185994768402) (lf 2023635) (lf 13087719478))) (node (node (node (lf 1695919) (lf 138552693194836) (lf 1695919) (lf 1695919)) (lf 106115288719529) (lf 139103322218709) (lf 3293443)) (node (lf 2147688470) (lf 1614019) (lf 893033) (lf 3244399)) (node (lf 18144022470681) (lf 14027432133) (lf 69826572574823) (lf 10469457948)) (node (lf 128654538793122) (lf 9002984002601856041108) (lf 8523800679) (lf 14227767354)))) (node (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 123709622509769) (lf 8523833403)) (node (lf 7674638256168252833928) (lf 69823350956091) (lf 123710025195735) (lf 3178785)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 7584161895) (lf 12886007872)) (node (lf 123705863954585) (lf 53331750395977) (lf 62129856946225) (lf 13423149128))) (node (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 4501428942933745877018) (lf 1139548161054703836)) (node (lf 954846693886673028) (lf 106115691372703) (lf 53332689952801) (lf 3326269)) (node (lf 88521223348365) (lf 128107668971721) (lf 7449960547) (lf 15436144742)) (node (lf 1368103) (lf 132505178546321) (lf 974931) (lf 1409103))) (node (node (node (lf 385041) (lf 15435874383) (lf 385041) (lf 385041)) (lf 64875347238950) (lf 53332555767837) (lf 1148555360443547838)) (node (lf 100615985504407) (lf 106115691389089) (lf 1013431976446263456) (lf 3277139)) (node (lf 6375858207) (lf 1925327) (lf 132507057873069) (lf 10201194520)) (node (lf 828759099802173576) (lf 14698602707) (lf 2056371) (lf 117659958689846))) (node (node (node (lf 2214731789) (lf 131955757547606) (lf 2214731789) (lf 2214731789)) (lf 105565532897432) (lf 139103322218653) (lf 3211529)) (node (lf 88520954929301) (lf 1613893) (lf 1892455) (lf 3252619)) (node (lf 53330676293663) (lf 14832738501) (lf 69826438291503) (lf 109961632350236)) (node (lf 1062946280693907596) (lf 52232641372183) (lf 7986798647) (lf 16107044922))))) (node (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 122610110881991) (lf 16577781975)) (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 549473243359428634) (lf 8265136760400524181660) (lf 3244303)) (node (lf 119307280490633) (lf 11953868503918762827842) (lf 131407143297191) (lf 10469212167)) (node (lf 35736342700049) (lf 8707854109071898083468) (lf 140203907735783) (lf 123155772080156))) (node (node (node (lf 319495) (lf 14362001475) (lf 319495) (lf 319495)) (lf 1450033) (lf 119311307448473) (lf 16980599003)) (node (lf 10403094675) (lf 69823350956063) (lf 140202833862815) (lf 3309863)) (node (lf 120407060603027) (lf 44535120453701) (lf 7584161865) (lf 13422878792)) (node (lf 106113677893777) (lf 62127843385361) (lf 508966138500743216) (lf 15033761888))) (node (node (node (lf 110512261177481) (lf 123158724870216) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833297) (lf 14967070875) (lf 69826438225983)) (node (lf 30238247673875) (lf 140200551833759) (lf 53332622835744) (lf 3211591)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 15906726059) (lf 17046683655)) (node (lf 127004935774371) (lf 1728595) (lf 2023669) (lf 15436447846))) (node (node (node (lf 1302673) (lf 16913129596) (lf 1302673) (lf 1302673)) (lf 135802505322663) (lf 123709890978005) (lf 3187075)) (node (lf 118209782210711) (lf 869299194036617376) (lf 7181492323) (lf 3277149)) (node (lf 10671579287) (lf 1679437) (lf 139104127393965) (lf 126454038577176)) (node (lf 1044936280432255112) (lf 50583239802948) (lf 16980549845) (lf 139650191573046)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 10805715085) (lf 139653412798566) (lf 10805715085) (lf 10805715085)) (lf 8389091357) (lf 69825498701911) (lf 3211543)) (node (lf 7969714099905612644488) (lf 918844288368394372) (lf 9076843046387410583718) (lf 1409031)) (node (lf 87045020344130017658339344) (lf 778319) (lf 140203773485231) (lf 139648446742556))) (node (node (node (lf 1368199) (lf 15435874371) (lf 1368199) (lf 1368199)) (lf 1369155862660497424) (lf 977398781112287384) (lf 8389501021)) (node (lf 117108257235091) (lf 69823216705583) (lf 140202699579551) (lf 3309867)) (node (lf 1286173) (lf 468418346611163204) (lf 132506789159081) (lf 14227767303)) (node (lf 123705863905425) (lf 123709085556937) (lf 1085498367919587536) (lf 17047027838))) (node (node (node (lf 95117487743109) (lf 139651399532616) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607889) (lf 53332555817045) (lf 572024230268092478)) (node (lf 30238650327059) (lf 1581121) (lf 123710025179345) (lf 3195211)) (node (lf 2214846491) (lf 876621) (lf 7584194667) (lf 11543969816)) (node (lf 127005875298467) (lf 6107619411) (lf 2007219) (lf 12214288438))) (node (node (node (lf 1433735) (lf 123159530176596) (lf 1433735) (lf 1433735)) (lf 9076626847213796245654) (lf 121510733455517) (lf 3252619)) (node (lf 1253401) (lf 581699) (lf 860259) (lf 3318163)) (node (lf 14966579351) (lf 6241755205) (lf 62129856929895) (lf 11275567132)) (node (lf 96218878664867) (lf 9003002018649834406084) (lf 974951) (lf 13422362682)))) (node (node (node (node (lf 10000343173) (lf 138551351017536) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 123709622509781) (lf 8389615675)) (node (lf 11879587985) (lf 1024029) (lf 69825364418591) (lf 3244315)) (node (lf 7969822190145161560200) (lf 98530627489893313900199942) (lf 7584161895) (lf 475143)) (node (lf 106113677910173) (lf 1827023) (lf 9372022478413690945710) (lf 12886278208))) (node (node (node (lf 1188963496839159814) (lf 16912449603) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 106114751783081) (lf 6376104027) (lf 139105000128748)) (node (lf 117108257235077) (lf 96114251527134608856825886) (lf 1843297) (lf 3178813)) (node (lf 414348759850500108) (lf 110514274869385) (lf 131957033337000) (lf 15033171975)) (node (lf 8265006124671624773776) (lf 132505178579089) (lf 1085497268139327664) (lf 1409091))) (node (node (node (lf 918820095555379332) (lf 14362992726) (lf 918820095555379332) (lf 918820095555379332)) (lf 1499191) (lf 51133398294557) (lf 140203773386943)) (node (lf 84023517546408279781031942) (lf 4362477601) (lf 8302034753247350751392) (lf 3178833)) (node (lf 2080595991) (lf 1794253) (lf 68727060930637) (lf 10201096216)) (node (lf 101716168335497) (lf 14430150867) (lf 2023603) (lf 109963377180726))) (node (node (node (lf 927837191354318982) (lf 139652204838996) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288719513) (lf 123709890928797) (lf 3326211)) (node (lf 1677901832) (lf 1630403) (lf 860229) (lf 3285391)) (node (lf 53328528793629) (lf 14832771277) (lf 62129856897071) (lf 105563585773596)) (node (lf 130304007577741) (lf 9003002017000365523092) (lf 8523800663) (lf 14362001466)))) (node (node (node (node (lf 13221666949) (lf 1695811) (lf 13221666949) (lf 13221666949)) (lf 16040452267) (lf 123709622509721) (lf 8255266875)) (node (lf 1812127763) (lf 35738356211759) (lf 140202833862875) (lf 3211553)) (node (lf 10404369013426501156891) (lf 7896134315035445444742) (lf 62129454243913) (lf 1597447)) (node (lf 123708011454623) (lf 62128917192781) (lf 62129856716849) (lf 1376335))) (node (node (node (lf 110511187370117) (lf 13422420040) (lf 110511187370117) (lf 110511187370117)) (lf 97318390276241) (lf 14967087323) (lf 139104597410012)) (node (lf 954848892909928580) (lf 140200686117047) (lf 53332555735073) (lf 3277119)) (node (lf 121506840682637) (lf 119311039013001) (lf 8255299691) (lf 16107044871)) (node (lf 56628540203047) (lf 132506252353681) (lf 1007715) (lf 1695916))) (node (node (node (lf 253959) (lf 15436734566) (lf 253959) (lf 253959)) (lf 64875347238934) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 118208171548823) (lf 869299194036617376) (lf 1013430876934635680) (lf 3342675)) (node (lf 3468267126628559306774) (lf 1794243) (lf 139104127639725) (lf 13892780056)) (node (lf 1044936280432255142) (lf 14430134419) (lf 1859795) (lf 123157516910646))) (node (node (node (lf 5435957261) (lf 138552827412566) (lf 5435957261) (lf 5435957261)) (lf 101717040758936) (lf 139103053717709) (lf 3260681)) (node (lf 84122774184073) (lf 46734412161093) (lf 61029808136231) (lf 3187075)) (node (lf 18143888220177) (lf 15906480325) (lf 110620845065368920025317422) (lf 10469629980)) (node (lf 129754184654988) (lf 531476438915366982) (lf 7986667575) (lf 16912449594))))))
set_option maxRecDepth 524288 in
private def p2289809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc4f94a49857e09c2523c28d10011afe22689a28d431afc12f467986a219e4350469d8d3a018a0c7c063031e1a7634186ff0d3929162b685b0948715d43fd4a4193821fda51cc3e90b8228e251fc1db0689104e1cd856d0b49103620685d5082528f614687fc9477184451cc5530c6128de1cb839309b91afe0618110856f0adc35f80628d131bdc3444a35851a1f3a519c28d0e3128c61748a2f84f627fa516c27f05d125c62c3897113c128462268a10935b17b44d64a2b851a1eca514c39b06260d1a513c5f10be61f72512c7f91002123c3fb4a238496286a506c297051a1dd2503ca071419232e14b87708fdb1fb44658774944314a42c385b4943f0a5c3b94a1d82e60b9250dc27b05d12866491807704660b9250bc31d081528561e483e6942705b40554a1187da0fa427c85c10c61283e0618956924309b413580dd124128362da85b7070615141b24441888210fc205499d8bda2672505c2bd057601da504c5db0cb1281e17a82f7068523fe12488fe940b0b14163807694070eec26e4661851a1fca32fc6610ba2197a500c5c70cb127fe146879493fb0e641c985b493f70a343a944038792100a4fcc3a30b4d27de14687f893eb00b4018841493e71c6403b48a78fda229a4f8c28d0fd127be0618489081d27b62e385cb0396162428549eb808e07924bbc5c70b9625da4f4c3cf09160ffa4f3c6110c99279602881a10295199637f866500011b1637e86c493c708142d149e18c02161c284490184ea24024efc41108260f7425949dd847a0b824edc3f707e20f5c21846d58daa0d424ecc5d507dd24de2f38419126d275e24183f293ab0f5c20c83f2920709bc136822112050fe62ef851287e30fc42e683f893a7030c07a49d18ba209aa4e7c3c9139b0c0c1f549cb80920d224e4c45b07d1271e2e083e8938b032c06388a893570c0c4d549c387460cd246cc1c511b1270606689bf8bfe097a4dec243046601da455c22d1156018a342c68500c526ee18a89b989c614020b5c16b025926de2b38996936b073413549b387920fa24d8c3a3099126be072826e935b17cc3f346d18da20d424d5c4e309f526a625d80f4934f062c07a49a588ba268a261c4890985268e18183ec93430384136499f8346052a4cec5ef111d266e1448800925b0a2c400463f8c46200441e886b125a18942e4863e9333092c2db41038206077244fc52f0b6d18fe435883d05161e3c3e6889f0ace18fa369c1c504d519ce1a886730da5265e02a81fe918b0674462499587460cca4c9c0e104dd2646012802704c1262e236898a931f06b4124898d84f60b9a15cc06305721afe34486f70d7d262e1ec83f69313037c20749878ab616ba4c2c58309d214224c1c49d13030f74205497f893e19624bec3d907dd25ee151864c847308e403b49798c2218c24bbc1cd0a1d25d605b83f492e700fc186834892e3176432d496f857e196a48bc623122d25b6127823b00ed25ae1de80768d9b025c10c80768ccf199c366835092d3038418e841092cf15d4247864e92cb097c12e80d1037e22a2334c7010cd1258e11583a90b4d2586191852d063d257e18e89150bbe143a4aec08301020b624adc53b0a7a13ea4acc16b088e12ca4abc3c90801194627185f50a05193e32885b90c9d25560d181a51021254e2fc82ad04bd25460d882e88c7718ec2e4863e926f120c49b494f8f2e2536144879492970a2c3ca49498aea16824a3c28b0ea5251618e841492871b3c1a8494185121d4a49fc52d102524f625186030cb924ee05a89398906179c49bc3d707e519e633c86d4926b123c326493385220a243ba49318b8e18e2497c5df07e524b6312862706c924ae2f388d6925311f40d283b90852137a493c2890f652496171892385820b0c03b4921839201da48fc2930f95247612085630b6d18d61bf837d0c69246e0e681e29233188c31a49178b0e196a48ac31d0c0e1042489c5070cc524460e2825104dd243e15f86050cb5243600a890b85ea0bdc1a449098be60972480c1c912020aec2ebc5d704e1241e0e2825104d1241610b890382c601da480c2bb04d123fe11b807691fb158c31b431186960d241ba831091f7180c20748f9863a143a47bc68f0d2b1c0434a48f591ea08f4120881491eb1ed412587c88d5707b435586a291e7109c057811291e311741f646ab8e021aaa477c27b11db08f40ee4825904a0052475c73110a601da474c3c907d5239e1ed80aa91cb1fb438c801491c7092c2d848e1849616d246fc2ad0c9923762bb856f11b7018c1a886850e021b3a46cc26b04de05b407548d7890618e246ac3d70821059e22e8185098902a60b380a901d1234e24784c491a30f5c20748cf890618f2466c54d0c6d232e23d846b06c923261eb840a918f02bc1ed83f2918b06bc03b48c380c600e434186ff0cf5230602881fe917f1b2c346c0630cf21a3245ec19f036601da45dc2fd07d519be000866d8cde19b245cc2890fdd22de1ee8414916b030c12f48b380ce01a416448b1860a22be00083510cda1bf436848ad877e09342da4677800219e433b48ab8d061bfc35848a980c61a14335c66b0cd20002453c6290c560d92452c1a9033201da451c1ab05c9228629581cd03c90d861b08014913f11c42428364913b06fc2bb85029137034c44cc2a104bd225e29185191115) (q (ReplayFast.packedGroup 6 0xbc45354acd8c3a124c5594a978b4e168c1cf8a969597187415785790c952b0e3d08ac2959315b42854ac78aaa1b42562c29d0c992b0e004801300221bda560c29d153d2afe0fb89bd0296051c0538125001202f255ec5750bea192255dc0a701792ae6263859f0c9d2ade1e5844f07d12ad62b8854f0b452ace158864c8fab00243ea4ab182f603d2557c2e905c60af44de4a8790162a1a4b0c00912c12ab6012802301ed2aae1d686670dad2aa630e829d12692a9e2a28592954b1f64009800900221cc2551c45d07d12a8630e8934953f187453642198432164a54ec44f08b21b5254dc65b0a9a15b42d14a998cb2089432e439d874a0e745464a978ae21b7249ac5f7126929b62fa8a6c952b19d43648318931b00244c64a938736169a548c16902e2112a547c5630c752a36246849311b50fe61fc841495070f3406380a29287214c541894295171efc3e48561150300245404a89879a0fa2543c01300220024396479b8c72189c31d85670abe202c54180130f35281e3f98a06950b018c37c857e940f2a0c50346af873e236a2a0c40d081e00c41ee83df00260be20f6c5410003000435781ec950718e431d86250c4e159c0044a818022004c37748f7813e047447b80d49463004c0088704940f18e431d86250c4e159c4c6c013002223924b0c01300221bfa4a1c6390c76189431385670fab004c3ea492f93821dec14d84890cb922fe1c688bf063520f62fc825c907318042c68508906b17242ed83f283af06f413080c3021e075c08846df8d1a1bc2175c2eb0dbe22a2418c5cb125d20b611e898c905310342078607064120961c1837f07ed208627285c4903b123445748058b9e178c1fb450d8a1a174c28847d580221c7a3dcc2f507ed1e6e008872c8ef717fc51840158e82005239cc7390fa91d663a287b88e0b1c143ac47318e2a1e6a396c71d0ef51c7e39888248e131cd438f47018e7a1c0237fc7090dfd1bf63a486fc8def1c3437b46ef8e221bba371c7270dc51c8e1ca896086cb1cb41b246df8e561b7a360c0210d810bde01882f685d71c841754323872a0c8a18fc395063d0c861ca832086370e3418d4319871a0c6218bc38d062d0c6e177831a86330bbc18c431785de0c5a1b2c72306c9004e0098364801300241b2401180220d9200ac83500291f5641680148f7320e400a47598eb200523cdc7d500291dee40280148e3f20a400a47019062005237fc77b00291bf641e80148def1e6c00a46ef8f720052371c81d00291b7e41080148d831c7c00a435f86be005217bc2f700290bae175801485f30be400a435586aa005217ac2f500290bee17d80148d7b1b0435e46b58d821ad2354c6c10d511a6e360869a8d031b0434040638dde018a000c6ef000119c637b86708cff1bdc33f43d58dfa0f52352c6fd0d491b2637e86c88dbb1c044a146db8e021b8a341c6ff0d051a4e37f869287ab1b6c1ea468b8dbe0f52343c6dd07a9018e34580628d071a0c03146758d0e018a000c675000119c6338800092cb17ec4b2492184f224824fec9fd140d242e01289c4913717fc44d435187220d42188c90b0621230e01188c292bf181c4af489d8bfa22723f6c7f30fd925ce213897292c30bdc4b041c1804e07020e1c02703850f5617883d4875b0e2c1d6457f872215fa2c0c3910b01126e1c7849a89330e3c24c430785da0c1a01cc023007100de0118036863700a418d431980520c6218bc029062d0eae1c583aa81af009406b40d5804a03524f6c52b13d91b361cc86cc9317179c4c5404b8056012a1e1c39307850f061c983c0878b0e4c1e240eb805a03aa074c02d01d103b601680ec83a700bc0e945938732164a0e8c02f03a112ce1cb84b2861f0bd418745958732165225ac397096912c61cb84b086470bdc191431f85ee0c7a2cbc3990b2d0c8617b832092b30e5c4ac40a9805a02a2209c923094e197c20984da83fb07f45064a7f877601da53ec2bf05cd29ee2ba8a7989c6140a53bc7fb0a421fba53ac4a309b129a6303831d0a1128c61e480cd0801272e18e89ca8d131a240314669800219a434741fd8cc207f44f883e3142228c453482e494e70f342e24a6985760af45398a0a83fb19840fe49f7819a09820feca35146227c451689f7146227c450881fd05ca27c222ac0cd0fed07f61f18a75053618b422a81fd00aa01442f9825d148e06f44f3848909b2136c1e1833d067e078222ac5f307c6097c52386110c96279c24484d909b60ee421783fb051a0e442f98a69132212dc3f587530fde031c22a89a293ef27c41728a1113e228c44fb83e314eb248c16182c114e701440a3814b014e04b405e8363000e07d40fc49f793ee0a343fc845b14e313e41f64a6f80760772536c5750c9529ae17985c494d30ad412f815b13cd299e0f981fa93ef27dc22d828d12f22002532c4890cc5298e22d863094c30c0c1974a31946227c20fec147029607f40b480a7025a297e1ab83630ad107f60a381fd02d208741664905812e241252ec5d90a15296e072826c9227244c1394a5989460ee420e84d488ab115424c86cf8cde1baa11ac247046a01da0ddc1f3037519b608e80010cda1a5a1a8c3510afe1b3c38086f294af12242054a558c16039c1364a538bba1972528c02d005e1d243028272949f17741354a4d883e103a525c28d13e7) (ReplayFast.packedGroup 6 0x1c644b586d70ff223841cd83b1077a229c4008a210fee181c18e8a690a1a177c27481cb131a01dc255840b082a10640b081fd0fe9229e30088a71246196a510c611091e28840b984c6944324d414d82df105a09d43a98bb30f9d25ae125856d0b0616242c388010c221924325829b12d6122440087f30e3216dc172854d0aca22f44bc898d0ff2289422d8607063a0f7420584190fe925ae24485870b12160c3f9871907620ee41de82e5131a289403b81610c0e0c7445b46d7877216d21d5c5250fdd05fe5108bb912d505d629187fc826f0f243f9871913662a8c09a87f901ea1e5406180cd047a1f3c13a8901117a0ba2098c7f30e3204c431c87b309b6171c1dd8b3a8263188c3f9871902e622f40d8896f05821d4c3e7893d0fee033407a407b8f2a0a443f4823d16d21fd438b87eb0fe201ec3fe8a8f0ac611340fd83e907da07a42e085c3079a0f2c181830509f219dc36a87ef0243150c2978a4480f7148c5c881310cca19c433d86d70d322f1c1f483ed07960c1427c807b030205fc0ba83ab0ae6168203dc0fb01ea00e4065807b024204da5e3c13508ae03ec5878bc580722f0e04180850b4d04c61e680c715060fa409880f49783068c50d496f8c0a25bc38c8bbd14a52da62f38b68977f12144c64a53857e181417182e114a61b325dec2750f292eee25186589773161c300865902e2196a5dbc0850102131a596cb2d07fd0496092844a976703345d94bb5848216c25d9c5f9080a2d0c189856d04c206f427f850d0ff52ec618a8404975f062407c4bad8946102c20685db07be03a40b6865c97570a8c41e4ba98aea1ff25d3c4910916236a5d2c0c304dd294e0b0816514a52e8e18187ee974312542fb85750c912e7e2bc857111b52e7629c88ae92930e8c28f89489737014c0ff8b9983f2151c0fa4b97878e27225cac5170bea15d44dc4a7b8a2e29ea4ddc5f70aea26ea5c9c0c302e60452529ca5304d92e46293830316b70fac2e183cb16b52e3e1d184c6971b1044205816f014a03a25c5c4bd0b492e2653685bf0a01167e2cf86af0c32192a5c3c2d90c9e24d40be818d0af215c430d88db152e1abc1b984c093bf103420889df0bc605c452a4b7f8c322dfa5c2c3c907fd19460f281bd039a19443fd4b83854a08a416c4ac78a9e2b1a5c0c3d707dd2dfe30d88da96fb0c041974b7b818610325bcc22703b90fd605b83f50032044a5bbc46d07e52dd630d864892eb0c344ba46af87521aba5b9c3150a012d9e313846d0c712d9650387b296c31fcc5b2855b0ac22d845b3898c96e317045a14aa78bb618da060c2c1154d02ee05d800501812dbe0d38b6d84920ba25b5c2250b252da65b28a070abe2d825b3c6270c712d9631b863b0c4a2d863f9846d16c12d8e061848910512d8623f898c96bf1f3c30b87e482b329ac4c8826104ba19c40ac869101a92d762fc8b5c8473093411c4b5d8546097a5adcb0f09f52d6618b8b578d921b425aac54f115d2d4e0b080e896a30fbc5a7c3f3169b007c1874a7f89b2137c2538a7e96970f3c1e888ae9693128c4644b47891e13025a2c58f0cb52d0e2fb848f0c912d061f68ab705fe236a59fc4fb0b860f9a59ec0e507be245259dc9231676197229ec53d0b8923762d385a307520e7c46e4b3b894e2862209c9231606104a460c24311812ce61898332966f01440a54b3582a2056c2624b3389e61712598c4e509f52cbe06582aa965b170c2824b2b8b0a18a432c4aeb89462baa594c24503f92c9e30484eb039e142a592c2ad0c952c8e1568286964315c432545578aae18c258fc38b071e130258ec2f105da0f9a58bc9910e252c061c583910b412afe5568adf11b51ac63d68abf0f2a148c3584aeb883a1362358c7ad0d622afe3d58a8f0f211ac63d1874d0f5a1e84385879f0e1a0a243cb8aeb0bda18745658b170d620a2c31d87910ede159c2af8abf05ca0ba414d827f0c9a282c03c8ae495d71e8438687af051618ec3c8876f0ace157c55f8b008d6317b45668acb0f321c2c3cf8ab70d62062407d8083161e2a5a358cab70bda2b34565861d0d0a1a0c358822d15d61b742b885a50c920e8c25e8b1c928b181c4a24b1d8bda2b2c46180fa963715bc28044138826286258cc2890ffd2c5e2f68adc962b060407a42ab8556097a589c5550db92c4606280f4961f15542a784f90daa19dc586c3cd07d52c2e4338013001200443ac47d590a61f52518c6270c4a1d7c0048a30961318943138a86960f158c2b38b0590c6004c00480110029255e2f889569607089c172479b8f361ed2580c2e905ca0afc13f4aff856a0acc3424afd82b203d2518c75f0c4a189c5184afb8306132254bc5a7152e0ea43424adb95b60fa457ccae70dcd15ce335866f0d0a15cc3684af7889e131257ac025004603e2579c38b07221692578c36b06d20fb2577c2f905f61792576c38b071e131a575c39f08b2169c1b883ec95d30e7c22c84c095cf0fa41b783ea8dcf19cc373846295cb2b6c34186890dc21bb424c83c911d20fa41b7846295c719ac3514ae1826a0fa256fc2f105da0faa56ec61d15a62acc07a417982f2056c07a4adb879610dc1f44ad9891e035a21ec48d08792b5e1e483cd15ab19a406b4ad188762b42559c61d02b62aca569c15302aa19320c9c69d03252b4604f866c959f0e441c7864894d7))) (q (ReplayFast.packedGroup 6 0x19242cd84c0984711f4610c63f0c71307e2da83790b6130463e78c110f622a3c14687e4983b08740fc4c1b8a4a30661818158982f156c31d4c158c9a084c3244c11946a1f9423e8471090a304455287930f62092c0fd88c10a9216cc2d8852f078130461c18c10982728d43f24c1188e2156c5524c0f8d021b2a606c27704d9302e251841f09b11a7634e8190959306f45644c098aca15745854bfd8a46169240eca6b1039167e1c5859e95b72b7c56d4b5985de2d624ddc2f1137525a6305896897eb00bc018850c970f0e541cc850c903b0e3c40e4b41891e2e1a579cb1d16812b961c78ae491bb2bcc46e4adb871e2b6a2b9c3910ae50e761c7839c979317dc5fa4b9f87222e7a357c38b0d5d2e9e1c78ba694ff28dc53f42eb8d820baa546c38f1519174e13a85d296b30e3c5ac4ba184ea2ff25cdc2ed17912d2e0038b9a95af186c5d04a6f85e22d2a4ddc02515ad240e5f3890292d310844b4400f801a003a28bc517137525c63008970935708fc537451b8a3626aa5f2c60517c92eee3018bba917f00a445f4a8b960e2a2a4b0c60b12c12fee3058bfa943b14a450e4b078abe2c1a41cc4e910712a063df8a80931b1fcc4c6472380621c8a191c03106450c860188320980321ac0048c0096370f2c1e686770d961b5418b8b1a980f157c31b4c05819a2c52601c46708e6004a600c86b0026004437e4bd58abe18ea47cc24914dd174e2968609039a0c742e9850f049208dc600433b882a0cec2074041808207722e9c1cd0a5a174c47c4b59891e12345ac45d38bc2174c0e6852d17a92ff65fe8b6f141530062f08a54863f00c418f4a559416295403b4bff890a18ea5fec2e105c608dc36b48d989d6071c285400f801e23625fdc3df01ca10525fcc3a5031a13225fbc3a5098d2fd624789350b820ffa5f9c26f02da09aa5f8c17108292fbe308864897db030c2014beb85d20b8416086d697d3094c0754be7805a00bc1374be583920b1413548d984a22362369c2510da52f8e14687ca97ab2f5413581e5008e282a5f0c61114d92f7e226863897bb02144614bdb8ada14325ecc6b50da92f5e1568a9e97ab00ac01781e497a70b042c5865a97a317e457f8685179b124c3264a7b8bea29ea5e5c55314c5299e1cc83970cb1292627185170a05290e24f862b0cb9282627485830a25073e12881cf04dd26be0888017022925ee12882f692c3094c4d745d78f022582134c5d704d125be2f6897a8a23181c296831d0a2122de1ca83970732180c50484148e330d7c38482f7005a180c45b468786ca004400982f905ee1c242518603082a102c20f80e884ab004c12a43e187c2029c2254255802200241b2825515dd19462ae8a6682b30fac2e184fa826313e458783cb07d501ee14b87ff0f6605643a9813100f61f3a195c6d10d0e18642e2413182b21d4c09887f9030205d407d80330f2a0a443f487b3047a0a5c3ff827512de20042f686510fde1c643fd84e303ba079c0de85310a0a0cac547844d09911c660e681dc8ca30a443f482970f6625bc40085ed0f2a09d40ac875302621fe40c0817501f600cc11e87ff0fe61c645ea87fd0ca214b43fd84e317a525be3ff862312dd05663ca82910fd21ecc11e82970ffe1fcc38c827b02b22f2c0248bcd17a22f543fe86510a5a1fec2718a488ca3079432881cd14852f5611e85630a5e16dc1de8a0b05c1292613d8a49047a2f4e2ba8503037a07725e8c7ff100218fc4b74bcd8a2a14640f281cd0ff52f2e09887f9052e1ffc3f78bcb134a1fd20acc2970ffe1f3c5e685f30f2a0a443f4827b01de1ecc11e81310ff2117447889b306061fbc1f480490b820f340ee81bd02b12f1e1d184c0977f1394457427184f6092411b8a0b00ee03741384b9d81c2182c20d88d4949317ac2f785f10bda1fec3fb8801039a038452449518c022efa098cbc712a204c43a9495185221fa43ca87b3026f09ec11e895082631ecc5b487f5173a0a443f48b690fea04dc09887f6973b1fcc38b87eb0fe2113423c846907d20fb44c683cd07960c145ce413185221fa45b487f50fe61c5c3f587f1140e18ec54785c70b92159c2af87fd131a2e4424e87ef083a04c44c1880106260c745ca87fa979f153448bc44d0c75114e229848d098105fe3118bb90c02245c4b682c102fd2f363fa8bcb96d21eca5e4c6650d860c1a5e3c2970ffd2efe2c882c10cb5246e13c891a81e700cc0794bb384f2037408a4b6184f2228259dc209040a140a522c26f0bc623ea36bc1a70dad28762c184e914d10cfe2c184e90a1505d628a81750bde17c42f985ed0ff61fdc3e788010a461ff42c385250fde1e5418e81cd0a1905d628a81750ffe0cfc29185190ffa1fec3ca8291124e1dd42b18241143a28862c185b0943b158c31d88a78fe611c45df433f8f2a0cfc28c87fa867f05d419f81bd039607343e7825d04c20a6c3f487ff0fe61c6438b87eb0a461ff412582e505c222f413d87f90ea6031c45387f512d7179c5b048a789ee199447886b705310cfe3d987e9047a05d43ff851503be078413a827b00661f3c3a9833f04be03e41d5c29b14390cfe28a823d03be09ec3a982750f9e078406180cd0fee148c3fe891d0a4a1fbc19f895e82eb0eac0ba46d7832e01da1d5c3ab09570a4c3f443ab8756145428c87fb0f2a1ecc12582cf0fe6) (q (ReplayFast.packedGroup 6 0x11fc63749d38a46149442546db85121fe464089d305220a241eb85f107c617b42f5818b0ffa148c07a80c30fde0e8c4d88b8f091205e421b849b082a1ba418986db08ca0dbc19749d38316274c641439387c609941c94c83851217bc3fd49d387ae10644e98914990317c463fc2890fed31f60e4807698f717b43a489ad180631dc400828b10be1e3a63cc4710c7130b61eb8419185931de2f68c75933620624bdc25312f531ce4ff87ac980727fc2f687af129e17cc3c982bf0be21e942f787a90b7a17ac3d68623180619742548ac318e61e8c1f487910ace245a639c6230bce30aa638c28b00f521ae239841710d6002400882f71191300e3148c02975b0c745d6470980120044009870898df004400480130e7131b6145878c98d7316c3c34c6998762232633c87518c30a343fa4c1198221f8a62ec3ad0981316e14587f898a30d9461fc01100260bd261dc28d0ff530e614687f69863004400980090e0130be14587fe980716344874beb948e22525d0c5871775285e20e8a1697230a243fe4b8785221e225a6c5e70c4611d431c48d78bce235a57dc811155f0a243fc4a679392205a52ac0c301f1294e18683f0946f282c50cc9f1102d1b8e00986e294170a4c58c4a058ac20ec42d749df805a00c420849bd9016197432d84af0b1601da4bbca53121d25b6016802f04d124962de89cd10dd248e437847d0f052486238855f1585247e0de829b04d124162c3850a920711fc54348d78c46235a2e9c4c9086e126a035c06b0ba523fe03588fe918b01ac61748bd80d62faa452c06b143121ae0358c0284e301ac138468780d61a1a12ac06b04a9219e0358a5490bf01ac5d0485b80d6277a36bc06b0dad05fe035817e882701ac209423980d608e242bc06b155d00260358008802301ac008485380d626f22a0c06b0a81004e0358012908301ac505481f80d62412405c06b14091fce03589228fb301ac490423580d608d23dfc06b12051e86035896c8f0301ac462475f80d622f2394c06b124901de03580768cc301ac452463598621f92222c14302961114096460d80d61b5c50c4019923e1ed200bc1e10032005c1f844d38a5a0c744bb43f980320c3a1ccc3ef003e0fca1cbc3ef07e618d45a6439586c611b41c9436b898a0dac263439390ea1e34240846f16150996241846d08fe175a035c26500d61fca03ac22b05b101ae0358289101501ae330886700d621ac3118a670b8e180c42b807510a60e261e4863906a711341f440758cc2219c3f9862314ce171c330886711ae319a039c3a915f501ae035829b0cc2219c3d08353103e1ca41ca838900ea01cc1cc86410726215c3f982cd153e182c42f8c5d039a14b461f85131082172c1458b910f02235c429439387f21fcc3308867072e0e4c63443f980d60a6c42d8aa10fe501ae3df83f900d5076635e829880d71d7c1a98a3710d617442e3866110ce18dc31c854d03b2181c305885f0fb214742ba85a3044e0b9451b886b0cc2219c1a9807300d6134c0da8c390b8229b462d87f289a705cc3af8395072e134c4e9840c83b317442e38857170e216c51b886b10ae123c2e885c70cc2219c3d08395073218e422684c502e60b8c172827503b20754286860c970f28dc435866110ce0e4c1cb8c3b0f02314431c43f9946e21ac3df87a104f60fe4305860910ae217c5c383530aea147442d848f168616fc2e085030802315e0de8c4f818609a25c3c7a104f6315a51bc3970732197a1fcc7d90f420d4c3f98c5b189e18744a98a9f037a1934061885f07f22e1c29688571082123c42d8a37084a273c42947bf8f7e1fca524c6770d951efe6308a490fb20d4c1ca83970732316c3df875f1382097c42b80c3082a0fe42ed885f0cc62a7c43547bf8f420a2c3c087bf18cb068c4164c6194921f640de87f3189f316c12e4a498cc2219c3d08353189e09d44358c6110be15d463285dd149209aa632c3530cc2219c627886b0f4209d4630885f0aea3194524c1bd149131a661d8c6785161e02632c3530cc2219c627886b0f4209d4630885f0aea147413585cf06a619844338c65044e23342d14c658f42318e13a82e098c31e841ca8399039a09ac2f0851298bf08f40fe4c5d8f4207345c343f9872a0e5c1cc83f898b70e5c1cc829b055a197c4354c598516175a62bc1b105c5315622689b298a7068c16f4c51889a26cc429847510b6123c0c084c4989f0e5c1cc86230c0a198a626c0530166052a625c5c1157931260dc81d0988f060407d4c45818610124d0c0d904dd218e2df850286bb182c4d0435b88fa18ea1a9c35306b60d744318c4385122632620c18d0d19006e00d81fe987f0e541cc85d90ba2144a431c80b10c60e4c62083990b6609143df48b78b8e18da132c395072e0e642f585ed0bde17cc2f8886b10be1f6442b865f187e22dc2ec82650a252eb63018bac946f06c451b4c4190c60d6c3df8b0718120d4c1ae828d131930fe3028a66987b031c13043f98c0e0fe261dc1ab08fa136a61cc44d09060fa44294c379422203261ac3030fad30ce251831e94af2e5455e831314ad27be4f7864c98630a4c3e84c2f8ace157c0094c2d861212041f74c2b8c6e0e0c31c4059828a05240478058907b0ab441e4c2988da11fc5524a19828e014450c4c278b3615e426484c103122a32612c61b091a) (ReplayFast.packedGroup 6 0x28d415f8c87131e25b406e89ae8a83241413885f1003e17ac3a687a501c2128c20f840d11f6178c2ed87811226150415f8a36920b17cc4828969182524164e9896904e2007c5ce81cd120a0afc13a826901c2302a5cec96918e5274e4b485f1187125a62f989690bd609c4513801f0ea21e4c38a862313a61f444a8827b1776299c16188ff05d1299e4c789f598f619724e9c9690be617ac1388a270f26007c3a889810fae007c2f98751144e274c4fa87da93a7106c49d82910ee52606210831d009214b44e5883906960dd455284a9130125a613889ad14ce24164d682710be217bc00f85eb146a038464882c7129e09e40e6896104de17842e785e304a225a45ce890513a62034408872d100e000c01e83031016228403c88150746303a4e9c1cd04f209c416282c71925241628a890513a5324e14489ab8f6627cc4d588e4973b038420d8b9d07ea0bda648c9ad146a0384643894e935b09c400f874d135a1d5415f827513ba1d3a647c47f140d303e19783350636303c01b4c0b93f61daa533c2bf04ee25b42dc4a078012004c5334541894624942c685408f03164416286628a83128c47d840d07ba00c43c08c0b08f200242a047ed84e2188c2f985eb05220a2464784a30cb216342c887ed0e2a1dcc01d878109b11fb625182890522038447d89270fda17345034c8f8be21fda4fac30313e9323649d8096991731fc4074c7792821d524d6c01f128109c62f6801f0eda17c444089ad01c21d242f58c7704ee1ebc0e68271190e2104644c04303b9321e13c81cd04d109c60e6827098f712bc03b4be5849e16da5edc4150c4e12ca5ddc1ad033601da5dac52b17692eb631584a90cb12d360e5807694fb106c49d4a6780221c12527c111022e037c0218076943f068403b49f58b7a0faa343c0090d0d24863b789210f21228611c88a0935f073413c87d900ee17844bbc5910e45219e3c08a02903f16bc04dc09b0b6119e633c81908fb32f9c40587d8836f01a40db4045808a01da1dac81f021904a601e89af103e077208cc1bd06262f6a00fc5eb1806007c1da85ef0be631ec08c86db0fc2128c15f82750cba1b4c2ee812910cd04661da801f18f617cc60180ef0bd6293c25189771826128c4bb89f50e2a188c492893d12a216342c387f30f9e0464145877293eb2d344fa8a1f0fc9293e2f58a4f144d219e5f288670ebe092453e4a5d883a2eb2527c1cd057e09d44bb826904d6129c5f449f5882e06ac23b8a7492ef073415f8275149e1972492c6230cb122962c3852b11491c8e28987230a1521ae233886a914b29745dd43b5876a19862f78c84876b0ed42f98a50876b0ed451b44ab851a12aa1dac01f0bda03bc2f58c7514ce28d42518b4d127a19642c68587012e308c2e689f5058a046440540979266025a08cc47d0cc218ec26d83b5013602442b5814b028e2d2c55d401f980617ac63d85ef0be6007c08c87e1057e09d4369812918d216e631189768253002c00187008233007c2f985f1025231ec601811910f21f7c0e682bf04ea09a4016806b124a211a08cc01f0be604a463d8c030b7a17ac64387db023227243f24119825217cc2f58c0318f6007c64387db0e2a16f42dc862312a2322414d82c30fe623fc3e787b105161dcc36b805107d207e422681e9114a04641434c898c4625442f98715144e16f42f5865d095e23fc03b82e5034e2a8c3b94c87839a0afc13a826904d600b42ee8976987330e443f401f95f617bc63d8a67003e32164098c8185121fea533c623146d007e00f8129190216f45058a66990320341498874803f17cc528801f1853002c001800d0e5a013614488e4803f04a400f89db146a013463d880b1806073429684d3063a144402388390b0e30ac31b856b047e30a200fc5f3003e29463e880e785121f3a01dc471090a2a9200fcc03146a04a42f685eb039a276c026852d063a143c2f08a510bd6300c0e6852d063a143c2f0827301ce03942758c7b0a22164400f82fb00ee00ec614823f124e025e3f4828b0eed01362de804d139a201a026c5bd05122e8c1f5401f9806073463d85eb0a5a0c74288850f0b221784275827301ca039c17d807700760134614809701360d1c00f8444985307846014a358be2320440749db901a04e614487f4825331ec0948139180617cc2f787e104ea0afc4ee87c68db717bc2f8887a827317cc09c812918f61b6c51a8c03039a0afc13a8269018600b407388ff05be26f60b980f48db717cc63d86db0fca188c2f386390c6e1ec42af8c288db7300c63d81290272073415f827504d200b407388ff05c116ee0e681de827304a463d8c0301de17ac51381cd057e09d413582690bba094c075816f0cb904a609489f1052604a62f985f10bde31ec60185eb0db6204c40787d1102e07343118129102a14ac2c38bf5137904a636d8c0318f6205c40885eb0bde204c2f8880f07ae188c2f380ef0b7616e464288070746149c643863d0a9a169c27d85a1044e0bf42b689db0f6a159c2af8a870952112c1f08663023205a4094829b0fd204e414381e903f1321e2268483136206043bb4c858bce188c1eb8419063a14b42058839095230ac54346db98f6300c64286da937b26f412685b5012a0782642c5f30bde17ac14882890f9e1fec0e6852b0b0e0cfc28583930b96176431c87fe9907)))) (q (q (ReplayFast.packedGroup 6 0x240c18a87ee943f182c63f49d7816a275a4bdc957080a0c5442147bf8f7e24ca0dbc1b704d11efe4a7897b009209e408289ad12da1efc13c8049135a31fc2478aa90fea255c0618911022602cc472497b929e09e4082832110b609e463f848f15522e743f78a7712f5247e148891e92db09e4070811110b6244405982f6859701b403782cb12d926b606c80ad02252676290897b862a240a48fc78314ce25a2481cc45123d216e070885a906b11b448147bf8bce02d441a41118c16038442d811102260c8401f897a8223182c07081130222024c3df4835890620d431c49598116131a473c4e30a3214121dac959096610fc0a24105820a31d21bbc1dd046208fc03b41b782c606dc165433184f20134493826d800600f431a8149846207240ee410595f6253c13c83b5020a1c741368489091e203c30580e108361084488880d064210545fd85e3078e0be40a4833084db04141da881304da030c070880f06ee20342138bb1100d0dde4ab880e84db04141da8813129e09e41bb877704da203c473880d084e201c2908315123f0ffc2e085c30c9a247c28248e7935e203a136c41b04da20321bbc105076a204c4a7827906ee203420d8427101e201c3f48521062a2a8414d8269037a2cb21bbc105129e09e41f1826d101e10ac02483530536241c13481c90e3a18d439680ad06ed0d4e55087e884db0ed4409871b1012253c13c860b084224444038353053625b4134826d0fd20724129861d159a0abc39686490af618d43bb845d03062bca31ac03d01660dde3f6810d032a01da1a9c9ad0c990cc65518776820b28dc08283b50662030c07083530c6a2e741bb864d053a1fbc5d887f686ef170430e84010fed0cc6082833108420d4e213886d15521fd2198c10506620ddc2478353144d0dde1988489076a0c84082894f06ee18d61448a2486ef09e4305841b082a24442f1863506ed0cc61da8b9d066224ca3dcc64f0aea0a4431e878b0ac61dc21a9c41b14690cc61da8105129e09e41a9842b0bce02d424187ed0662094c473812317e20a6c326861d0fde1ee43fb433184f202d43f68331021a06541448bf10fde1fdc14d87b9862a2f22198c279006600ac01e87b9120e244414d85d50c9a0fdc30e82fd0fde1fdc53b831506611ee617c87b88fdb010c0d0810c86a7106c56287f4830b065450f416785261d120a4c0b306ed041651b8149020a10840618167091e31fa0b3c957158a1fda082c105029210841da8167144e2e1c0c282d304c7289c2478263098906161e4848f06a605f40c681850ef21c1c3bf864d0c9e15f44ce4353891e1314263845d17b2022c16c4167820a05242108167053a1fdc133c3c906a6274a0b3c1050292108419283b502ce20bc42e887b06d2098e22689d282cf253c0a48049084209e40b3810d015a02cc3f6804d038a078a0b3c105129e0524024842104f206840ca8bf104ce1fb45d44105829210844a7810502ce0944129894f009209e41318be70219098e4a78049084209e41da81a1032a2fc41318c8105361fb629787ed091e2894560887c97e325b463e826884c7098c5d4c2cb042e07923f6c52f0c9a193c30e8ba8820b1084024827904de07140828167944e123c0b387ec97b3123c3bc877f12ce193432782d906d6186430d857d17b208ba082c105021a02b45f3c0b3009905261da894f12660f8c21580e104f2052405680b317ce09440264be78c1609bc0e2804c82930f8c215832102912e763fd8ac58c3a2b121bbc0e10c1609e45f3826d04de04141bb81c50442043401e804305f22fc403b414981c2182c13c8c0d0bc6094c1288415009a249c4ac803d00a604340a4819517393036070860b04f209bc0828377038a043401e804c980702240c74bf785a613125d0c2ef05e2209c24783fe973b11c42594b6992ae1fd25abc0810d392a562428c0094cf1e2418a877c948b00940148404946b0a443c14a2785221e124e9c5c70ba218e24cecae716fd01160158044828711140b481429237123c4ab43b5929e09e448d881910220ed43bb899d131d26be22e89b2935b18743f4499d8836108440689a5100d0ed648d88111032253c13c83b5131f203c3f4861d13110ed613c81cd01c2258464381cf076a1cb248dc91b012d262624781cd0c1224d4324829b0ada09ac2f087229237253c14489891236276c51b8b69124d246e1f1842b009214b448d498984f207340708961190e073c47283b5800602cc01e83b503b9060e0c18bf69303176c31c4969891e2e12489c38d152924161778bc9104d219e012802908061cca1b4c48f126a2f2450a84c10c32186c18c836916ad1fb63c28aa90ee91b6e05a8634839f18240e7466182fa1312082c1050a8118d605680b30e3d15060d087be86ef0f7c07280ab12b22fea138c4a301c2107c20785db081a00c4492893d044a219c405401f84e21b6c2f785f30fc2007c3b380e1133a17ac1bb82bf04ee30344b685dd1806240453343778cc209c62f9801f0bd609c44828541144e1d443c987150946107c4c087810c6a09ec0d88a7509ba0ddc5b683c28f03107c25185870a562e8445288ad0cbe176c110898900ed18d62f985410fa2289c00f8751120a107c3f686348a83241413885eb0a8207343c084a3135a038413c841f14891e062a082710be2007c2f5876304f2) (q (ReplayFast.packedGroup 6 0x19b414343ad81aa1d5440888150e36200c1f48a890b8219342498797065a06043f487b511ea158c0fd81e9050e19bc34b86e4865b0fb426480fb010a2bc419683ad00721a0436c467f94e613cc58642ff81ae204440680d50eaa0bfc22c8ab70f2e1fa45508a9f101e204c33f81bd039a09743e842ff956e1c6c401880907d226cc1e385c1101e19343258a6d0912124c2bc857110260e84264818915e60bfc40380f70186251233fc71b1006187454f864d0c9619fc40984bb0ada144407d8035100d19fe325867f0c9922e61cf857290b72edc07c46e587960f3408e44638cde1b9423142ff87d20fb42e083cb0c9615e45cf82ff11851a7618283ec8d2311641cf84c88cff124c5cf4661956e22ba2cfc4850ace18f213ec66b0cfa00e206bcaaf0cd2035c4ed828901aa116422787530f2a062c07d80330b3e095c1518bab04fa0b640de8b788b3f062c57689a701f6198415389bb07d6167c2798bb70c8a1712330c18b15da269c07d895d0b3e17045e689ba8b3f27341f5803909e619f42e2822f8c321b72094cad9176d035e14480d50cd219842cf80d705462eac094818b0ea504a61178b1f0251035e06a822f05121d4c3fa818b01f6269c54489b3099202141f680d7065a1a4433f80388d17186c246864c8cd30bc417683eb1045198601289a70e05167e30d848d17ee193206ac0d518e910ae2ba8b888233071c0f040d595f6046406a8a1886a7179c1ec8b76820b14944ad40d58232041406a880f0fa21ee41a940d581aa106c64643518cee1a2a08cc119146d099e5a78b808233099c42d80d5020a025c49d811884cf216c06a81050836046614487f7091e0a8c4c88905175624fc48f889b1792193c0c682d709fe084413389130a4e2d0206aca3713b604644c487b901a90c3e28c89b881ab1c6c401880901de097412f80d5091e26bc4b4893501a6193c27f861904221a7454e82cb8d52070a06ac25f0e36200c40480ef01aa117416540d58e36200c404862d01aa0f345448b0d09e6171430e861905321af454e412985b204a4264422f89261982094c2050b3d04664c482a3020a2eac08c890518fe0a8c49f825b091e247c094889b12d2193c0c683150422240c133411993122d740618bab0546096c08c80ef07f619a42e385cd12da103c30e86190c361224327821108561fac327893f153a0d4435a830f0aea0b641b4822e86a31164327893f153a0d4418788f28cd30fec4c482a3023203bc215844d13a618e42ed860f12d910ae151893f16ba096c58e82cb95120352094c2a3091e04a4165411993b626244a78669117210ac40789690f72046245cc71b1006202407783fb0842201c1818b0d01aa254c3f440d58cee19c4335869101aa018402d8b3517a2186454e46698cd210ac192898905462644482893f18fe247c165889b031a2592334c42107f6262445c8b5d01de2b7c33483cd139919a61518669127f0e441c7864e8cd30a8c12d866900c2016c249817d166a25bc5c782d90c3208bc35a8a9c8cd319a406a4119891e0974327811909fe24fa08cc48f04ba193c08c84ff1025263e49387b4931304145284975891e2f1a4b6c9ef04bd259e5b1864c92b320dc3088a6a86ff0dfc2b5491f891e0a8c4b785c10c32186c12e889b07fe193c263821109fe0e86357857f06a21bec1d0868c822715d40894907973e2dfc32549038c9e19342bc8ae916fd23ce55c82d891cf0f241e680d4823309744b481190c9d1ace1898b7a8b3f022c031859f0d6608ba42dc10501cd1efe2368c82861f05f4620425b804a009c12d401d803a0c3a3dcc2ad0fd11a762628c0309811506524831887eb022434e4369810e2562165c3fb120a25a449a838d0632186430d83690d8e116436e426792de193c30c8b1707222a120dbc3030f7504a612e896909fe193a082c10518e9044e28185bf157904466258400820b2bec51b894f04f20414094871d02220fd44c741118e3a253c13c810510260444407848f133a201c0db87770226171c2ea89af101a25d416580490e3a09e408a88f30e5a241c14d816312ce099c40a411384f2123c4ce88070e3a26bc40681130597030c06e840104ce170455e88148227012413c8911022623cc05b872c836f09e4247899d100e06dc2e385d513ae20345078279091e26744038049022a06840ca8bf105360d4a0dbc049036e030c4ab8401101a0f1c131c5e713ad06de13c89ad1222044c059872c8223204c13c81050c16216c088832104f2182c0708105009204540db81bd10b60c4c4734129820a253c131827905960fd40e6860904f231fc24789891552170420080c3190e2444137812904a623921fac1cd0c1209e4070885b12c2321c488812905ed098e49982630b8e253c082811118fe123c2f3827915520fd4024854101862da22a0c5c70b9e150408a43f59552123c5ce82790a322892088c279022202b44b6426780921ee2131c2670f7e17442ea894f020a098c48f8b87091e09e428c8903062a0a443be804907ea030c01680dd0802170455e878b0f7314bc11c81e687eb012413c88f307ea045437f8173120e131414d844d0f71247e1338a1f0f7d098e1338a350f7e182c133894f04f2247c0248a27091e04141318b9312ad287e3058a26923f247c51342678f7e175408289d7143e2aa413387f4944b) (ReplayFast.packedGroup 6 0xb222d5c603127a128c57588b3124a136c2d583790785294e023834694a301e401c42b985721b7e494899a85730b4c15c8929141618fc14d82d1051203d44d980cd089a039c302892702ea2a3c3fe8a9b0c750ae61698c7f1252282c31f829b07c6180c52882d105122bd436f8a0f0cd22bb452981750ffa29241d482b9042604c42d14a538c06166432e865b091212a42c284c51516245a36fca5115ea0a24168829b1252282c31f893d0c060a7c1508a1901f62adc52981750ffa292436f83a91185294e3018599065a197432d844d09521614545863a94a30a6c4948a0b0c7e24f455746df971e00d436f4a4d87521322524c5a5098e15b453246df8dbe126a030cc2b0c6e15140304a358b3e0182513c549043e164a030c36500c1275e4eb865c944b0f2c1f440618022018250fc6890dda2adc07d849b171e230a50cc85903162bb234ec4590d3910ae31187fe848f0edc123842a941f054c57e4a03871a2e1442a4965847225924f7c5f11709275e244877a93a7020c07d49cb959e18444324967927e2b7c2f689ad15ca19324b2c047013925860198a54925317b41c2805d059e282c04b86f1924e11f41448a8f0ff90a9616789db12c2282c3788965052226e44b383b912521dbc152877093730c0c4c9cc1b0a9a18ec22683ec92df14940ac49678efa08bc3dd496580ba2e424b0ca0b00ba1bc43b482910e9611f4547874e92b714bc2da47058016000c382480d951e249a378c5ed0c820b3c06a83850ec11b6612e825f037e242a1ccc39907de0c24628409f813e03d2359c6250f7d1a7e054844a8cf300741fb44e789ce1402322c5f90db1167600f80d686630cc41f9442b8aca16da1fec0b101721ce21fac61d12ce254a1adc01d07e10cc61f7839901620bd2153c01d02950a96297891c853b02dc529422f8ac60d6a0c8c8c50c7905e601480270a09017602e829102f1017602e82a7054a0a743f587170fe20b44169817501f604c42d38c1917b9061e3f5861d14d505e602e8aad15be01742f68075127e0e1425b8a0b0c5a05e2030c00900262bba02ec5ed0a46061c1c284b7052224fc117805d00c208a45658b830af206443f5864b0b461a7c55a8678845f0e140c38941045e12dc4b483fd129a2eac0de893f04b60a243fd83f504560cc40ad80d30c9a193c3fb85bf0ada16742888ba309f50fd61c28187128208bc50584b7052225a41fe82890ff625343788bab037a24fc12d893308fa0b64322849707ea25942a685a50c7a15b42e585c70e46144c288831306661fba1fec575153e10ac32783fd09121fdc20f86b28de32eac0de89690186183c536864d0c9612242b682890ff617642ed85d1149a1c8a198c0630d1a1a9c3788331038519e630d8b128c8b125c1fa85a6845f08bc073449782a2097a0abc15704bd12562b8895a86db0c142aa8b3e866315d43228a6c845f25044a682790522282c3168385096e061c167809705121c5c291822f045608a41b687fb06621fdc4b0849715c90db63f587f10c5a25ba117c18705b20a243f587f10e2e282c1c282cf012e11f44a0894d04f20a4425b86790ff60cc43fb8961092e1254406805d0af206442d285a30c961a7c1b6822e901b264c4064961839a1824327856d0e46255c2f08ba486630734304827901c2258448883309327055432183f50b4920360e6860904f2192c569856d07ea169c2a689930c7a172c2e7880c9327073430482790bb21774406c9930e4519e649f857514da16942d1880d0c9e186430d836d0112055433c496f92de29b22dec3c90b791f6630287d8933b14b44ce42af963e0aba2dec5bd16351ace2fa86b2920f24fc48349b58ae2309a4b6c01f12d926b6308896e87430e441d043978bce0e5a1fac38b07e9044e2fa8112885717d4215497b8bf625ea4d3c2f3177d1e0630187808c6b000c31a4377801a0dda3ecc2790fb109c6302827092430e0c49048a58c0622924cec4211395264600f826081c7094c07148f3835e23ca489c02912252626311863892d3007c12f47bf88ea1efa28fc60317590e561f1839486bb158c604401d8702007210dc21b1891061e14e82a30f9e0a4450589690a460a743a98775070a069423e82a7054a0b44493898904f21c5c3f587f105361b941ae87fb0fee15d42d281870a3e0e6c55e87ef091210a426b498984a2094c62688e492d30a743ca417992de19340bc89688c8b193c215861b04be0ff424c41878aea0a6c2df86450a06315c0884075830e01d24b7c6190c360ac24b4c64b0c9a15e457242b18b820ac24b2c02316ad257630589928d6710ac359825e92b71b7435181c28dc7004400486e29277189431385d6923f11e42b3863a920b159c552490385da0bcc27d41238b6a16dc2ad859681c7038c09180aa91e710a4501480d85de0bcc280451f862a15d428f8ad70b4a168c280836d074e139c46d46e58c1226d236cc83d1592192a1c2c641059e0f8c06b42ff870a07fa158caf9138d04a62b0863a81af035c408880d0252205c22d861114e2298a157c68d151a1b6462e412985fe035406b8811101a1d5438d880310121fa430e82ad055e0ac433f866b0d1e1a140c480fb025203d2340c20f0a050eb62b38a8685ff035c408880d05fe0eb422e8ab7102a1c6c40187970fd2187456687b511ea158c0fd81e90cfe))) (q (q (ReplayFast.packedGroup 6 0x155444b839f0b4e1684104834f018221c458d878906e2217439d84c109920554043868d0df61604247864310f622fc31883d7111a179c49c83f708320bf4197884881832cdc4458897018211641b640c1966e225c4458183111a030455b885d105e1cec06b8159161a2d5206bcb1b0f120f8c00f84b70c82035c3d48b37112e0dc4445885d105e1cec18184f909e621243fd8ad708a60f243b383e110f5114e00f861d15962b3453988a9152e06244e943e1834609ec0248421022d03060608767111e2c6c3c483710e7a32140d1814b0c761f1c4f281f70fe60b92060c88f166e222c58d87890306223431f80c1092a1ea20c1c45b14710306447860300ea204c31f863b0f8e2f542b38c310952147c060865c82ef0e8c2298975091e1184263818302ee2e7c45285a4870b012413d81e686e32cdc44b87a9163e0dc4447870110e21f1c1f0887b07922724446863f092a0e143b3449590f61cf403a88130c72217c2e3892f0fc10f861b887010f8e0e14438876700ea204c11e888f0c061fec146888d0c7e18ec5ea8a710ace02f461884a907c10e166408813047a2f021b8c70110e2007c59b888b156e1f1c25b885d105e1cec32080d7169220b4247887b06e21a4457484c908ba1e243d483850fc22bbc3b38c650ff60a6c30e8acb107a12543254aef81f604c42d385a101062e7a1c2c7a9003e12dc1c28ab7166e222c42e882f0e7609d43fd8acb15de1d9c07d8131152e020c4554aef81c202b4059860b15dd2ba6380801f166e222c4388b49105a2174417873b075212e454487fb159622a21b8cae903121c04438801f166e222c41684bb07da12f45a484b7070a2adc42e882f0e761fec56588ab152e16941b889b495d31c04438801f166e222c41684bb07da2a2425e8b49096e0e1455b885d105e1cec58d87fb1596063c0438a970b4a14ec1b888ae905b2d24380801f096e190406b8871166e222c55b87c710ba20bc39d8ae9169a05cc5a781890ece1ea400f87fb0c3a193414d882c969f2e7c32488a5138e12fc2d24b4d966e222c3808871003e2ba45a48ab7105e1cec26383a9173e192430e87fa9693007c56687fa968b2e7c45285a2964b18e431d8af50ace1f1a380c7fb0e021d9c05a8b248e031fec145828d0f12223405c80b111ae1c0444787a9003e2cdc4458acb0f8e0a24409882f0e762d143f08ae3907a254c0e180c715c52d1611e873d038a09d447681df006614c407d804702e6210416f4b378f521fec59b88490a5e3204409824b05160a343c4888d0f8e2a3c2b18471090a16c46188b418a9207ea59bc7fb05160a343c4888d0f8e2a3c2268483134621c2596c46d14c927d630187f313e92c961458788963f1e2458dc28b0ff52c4e1eb841b07e5233e2f388ce8c2b1854228863091bf187446f407180d201c40da4b078a9a25e257ec0cb141e26fa57cc46918612bd6313862518612bce301865a95e30ba417182bd11fd2bbe48887008fb309e412881c519121f62460c85300ee01445cc88c08a8310041ff80c90a8128862948a2095d7037c08741e3809214b40f14ae583522cda330c52316b60c1454486609307007c1ee840b130612a406a416b888e05aa56cc0ad01661bda56bc01f159318742e245bb8a5616ea06dc3df01b6104253fc75f14fd28fe51f834293b3171c4ec40fd81fa02945a94ac5861a0c2461f4ac18c522d120b3c1670e392ae65068c6c955306f44844aa38ee20a2c3d943ad875a1ed22fbc4750bce3082088c5f702210fd615683f4953718745924a9389122ec2542c035175d0eb62af83ac94ef23d40f346138b3a20622a8c6130aa218c253ac3bd0b69296e24784048adf15bc31c4925924a290e5b58a428adf11b464744e78ade139a4bfc62b12fd249624f892494b3120c31d49c58c76271431c4a19890624ac31d89c58c4e23122b5c483012d0d8e1ab83630ad525de10782b692530f244ab83ff01a2150247dc40107fe034c48948a58c92193c1038b7e90d702e4058872c86ef07141bb46f1839625da15cc15b12d1049620b84a307ae23ec30189df024a2cac43582b914b213540b08321077e2d3445245ab971e2132163c25314b50b16034823f16950ae620b8a74824f030c4b44125882e2d2203ac92913360b3c04b8a0b00ea062c557892708fa247c3788bd50c76153414482d702e605d44c6849f1526136a03ac5ab1252282c15c80ef138a049c1448074818b12b40924075857224a438b87eb0fe21fe407a82d900ea03ec11480c4824f249c31f83e3184611f448f85cd17aa0a24302898d093e290c16c844b058a0b1c113812713e62d2c02881a9017a050a4e2c28914161bc449385ab04ae1fe43fe8a8f01ea11341f48b35137516ae4948a0b0c7e0b3c4e2818b14ee16ac55749c59252282c31f82cf143229dc2d5828905720b641148075138a1f3a2d5c47d0b5618ea53bc2b90512287e52087ce94330a2450589270de21fe43fe8a8f089a0cb2062ca19018a056c5c7827c94332bd43418a1f0cf6273c01c49c595ea0ae41f18a1912d219a44e24a7194ee29c432d4a7780a630745a54a7180a62d2c10f81f894cf17342e38031082a1cd2532cb071516156c3e44a6387ba12a42074a558736168250bc5cd0b8e285a459c3bd113d0ac630f8621056116ae301893d094616ac0b18925044a) (ReplayFast.packedGroup 6 0x145436c86770e7a1b2c295831b132a1d02175c26f00de01b403282eb055227ca175c26f00de01b403282eb0e920ab44f940398006002c00687390e0a060437f818b02f6062413785f3017e01bc036806504be0984107803908660bac3a4895313e50bae39580210c82235c1f082b680730034001800b0e721c140c4817b041e0c9439580210d0619ec01c80f6830709bc2f9800d0e0a02fc001800b0e721cac01083fb019a10c421681830dfa301457e80f50dfe06240c588d713821d14130828d12ed0b2e0c4885a85030c6416586ca830709bc066848f14b610042e08261168613fc2b6873d17ea14b438640bf86e2060c13785f3001a02fc382800300161ce43958021017a0c9c32083b50e6a033457e89c104c203dc07a820f0102062c15b82eb05020f4405143b58c061ab2193c18304de17cc00680bf0e0a000c00587390e920c9c2f5873486e3060c00680bf0e0a000c005873900da00c401683710e6a103424484c502e6060437f86ad0c060ed2356c031001a000c016800b11aa104438f83c707d10dc6032806f00da0dc4475800d017e1c1413781830006002c39c83270dfa301437f88d708251a1e357818909910c9e13785f313820334130820f0e4200842478a5b056a234c2608401031217041e78b4309fe0e84489832702090dc64d9818384de17cc00680bf0e0a000c005873906e2060c39a4371806200b41b885c70b9a10421b8c031005a1034244844d001a000c005873904de01bc03680650bd61c7c22d874513020dc44ef45eb806200b4206848904de01bc036806511aa0dc630185ea830709bc2f9800d0006002c0668afd01ee03d404084bb080226fc1e88261041e0baa0b3c0cb156102fe0068003001600ac016816706e2043c08a80bf08fe09ec0c1447f801a2b621b8c00d0016000c0b3871f0e7200c4015802d02e60dc426284c909120e6c2068735142a0bf41a283030e4d0dc6006800b0006059c38f873908ba1bfc0d18183892a1cb20b3c6870e6a0034001800b0e72059c3a4848f00da0194037826f0be60dc20b3c00d0006002c0b386ff05160a5c356874508561bbc23f846d0bce1b6a0b3c02b001a000c016800b016a043c0d1816704c60d4c31186ef0bc617540c146db980e0d92356c28b052e1d142f38b648d0f0f8c0068003001601bc0368065006200b446a840d0b8e180c259843f16261b6c321c6ff051627ca2f5c74906e3237c4f9426f8826190c110871504de18143a4861d0c161cd42f585d10b8e0034001800b0c6e18e4615847d08e21ce41b2848f0ab60dc43a0464384420034001800b0b7d18362e885c711f916fe14586fe84df088461484130e2a00bc0068003005a002c14586ef0dfe16fc13785cf0bba167c31c8c0708e20d922dfc2750e19147e241892b0c762f54313856706c91256006800300160132209c22107c30a343a24371806200bc0168abd0c9a192439e829b0ada182428985e104e50886036806500de27ca0e9c01303e9035606a855f0c521514487865b0cb20b04161822103a628cc3af885305d1074e2af86290a8a243c2a3822109460b0c160829b08260f8401781d30fe60dc413d849488270b6c14d853304f607e42098051092b2ae450f875288270b0c1608a4a87c3088416d83e115720a5c3ba43e187c200ac0f0870c87c30b0c16083710fe5088625182c305820a6c3a2887f0ebe214c11082e886e31834572834f814e05aa110c7e513821dac13d87ac81ab03540098009002208841a787590c46196c10c88a318b223921a7c0c101aa2c14110801306ca0044004851d052e1bfc0d588a30486104a110c0110012004c1b2829b0fe60afc16181b304861cc434382e90022002400989c10dee09ec50340d5948625fa060c7a901aa3204409827b0182220c0d8822105d1055612582e481ab03541a7887081ab31a41b883e101aa2a3c3e340d58182220c3b380751026055400f885d105e1cec44588970c7615340ac830509e61ea43e3827501aa247c3f085c7186210d4492888f08a60db44e38a8903d72ad42b8866f0c96081c54d85430d5a07aa229c3e50b8a18644d688af02662a0a1f0c3710c76157c3e343718182220c42e882f0e76113423c8469186214e41b6c3ed144a2a24458415582aa1ea206ac0c11106035448f8af482ab05541a7c0c1110631a42f38475164905560aa887081ab03044418c07123e035216ac4f307ca17120aac76700ea204c0aa8221847a1f1a0aac76700ea204c06088830e7a0ba417081730ebe03ec11080d78066077206acaf90c710306060844d166e222c42e882f0e7631a406a887116361e242388485186214e433040d5818231a42418b1e818330ec060887116361e2444680d511ae223a06ac0c110e2179c06b8b37112e2c6c3c4837102aa035417e898b100a0fdc2ea85db0f8e060e2f38a350abe233a0aacb1b0f12153452c40d5966e222c00f885d105e1cec59884fb0f5216fc2e187c701aa0e8c19a85a70b42020c1048a8d171e193456982d51155035632084b7003e20bc39d8849126e21ec24789350a820a6c3b38c6501a9035e0608871003e2cdc445889716361e241b8885d0e760d9c1cf85550b4e168410480d708be0dbc4468af50f8e233c2af8c3106a61fec14488d7111e2b34455808306d20cd42478849083221ea06bcb371116)) (q (ReplayFast.packedGroup 6 0xd041fc880488a7062c12885e4842f157c10b436d8bce158c54786b30c6d085e31288cf18d50486032822f024101c60388afa8243196c32c85b1103e05c410b86cd059101c63d3886f110e048403841eb81d205b40b082e48243092c39b882b10b21f145478563089a07ec1b683ed138e07a4272830309f2048442340718e7a21bc44388850e761f7c0f5807105360b0c35682c10ff201e4382801f0e6e20ac42c828b0f8a1e1c2918b5b06061b6442387210442011c08c41eb8fbe222439b882b10b2114c1f485c3138e2a2400f8523026207ac1b64453803e1cdc4158859089a18ec2918b5b0f8a0c14279855f0ace114c21a8c6e80e3188c03888791366113431c85c713ad01c631180ef0c062bcc32e84af09521c143a282e50b1e01c463789b70f891d163118737105621641728173026203ec07a8c1b019a031c43c866b0e4619f4528473b910a1cf443780ef059e1cec15f874518c51cee39d88888e7b1d943d3873d0e8b08f43e24741849e0b8415d87108e7b2f04635424f84ee0b8c174824f0db51cee4088765003e1cf407a80f70e76020456987f9003e1cdc42c828b1596064a39ec275003e1cdc06189010ff20a2c5658ab30f0e1f1436b823d05be0a6c36d807912cd1cee41588590b822b844d64735803e2a6a0f1c279039a078a395c0cd12a51c0616788f50e011ca6192891284e7062c139400380062ca2393c00315e11c8e00189f48e43000c460471f80062b120c2c00303091c760018a7e87eb000c1fa47198006317a198c00306611c5600189648b73000c2dc471180062eea386c003149d147e001851e8a27000c289406b800601aa382c00311fd1c0600188bc8dfb000c42f46d780061b5a0bfc00302fd08e600182388df7000c42b46f18006214a17ac00305e90bee00182fa86bf000c1af46ef800624321b0c00306c10be600182f886ab000c1aa46e5800620a20fec00303f91b6e00188408d9b000c40546ad80061fca11ac0030469191600186cc8c87000c3d0460980061ca203bc00300ed085610a81d08c0f000c251893d11e61fca300c1c7017d17ae0128ad48bc71f4460887728b7f124c56984c48b77106420545978a5e0ef45294593845e062c0e6806e89fb162c160865e843313f410c459189fa289a060ca210181163637880c083c7078c06045898b7603022c3ca170181160e32280c08a6b2d840604533930a0302091c4fd024514c646c80c08a5b1b940604119823203020e7c1cf018114ae52e80c08a532ed4060451f91420302289c781018114464ce80c08a1f1c8c06044d389a60302035c06b018114364a280c08a171444060450994120302283c951018113ae53480c089d325c40604495943a030219fc33f018111fe5dc80c082ff05fc0604445967a0302218cb270181104e41c80c0881b27b406043e193c203021dac95f01810dee48a80c08397072c06043718a0e03020e3c1c701810c7618e80c086cb162406043278b220302191c58d01810c862c180c085d713ac06041cd839a030213ec601018109be30380c0845f14ac06042218a5a03020fbc4fd0a69062e30480c0830714a4060413789fa164a06ac513018102fe28680c0810b142c060406f8a1e0302036c509018101962c380c0807313a4060403189fa0c8a017c4fd0b2d00b627e8532804313f4298400d89fa0c82005c2e505c608f413f4003801a000c00588e5092a1c742df802d004206ac006800300162394137825700de01b40328031005e0a3422287450dde015423e863b045e2f541b2814503ee189c22382e50c72136c26c82cd0b96171c01580d5067a143a016c02d001a000c00588e5004202f4144871d0dde04dc386402d801a000c00588e505161bfc14687450a3e1bba015c37b07850086006800b000600e438f87390056008405f89af0e6a10844d28726805730a4001800b001a1bfc010802b04f61c32015c021034600ac016810d03060214388418388fe0082042c02f005623ba01cca330e8a09bc2f980bf0042106c39a800d0006002c39c806f00da0194321826f00de01b403288d70e9227cc24788de8043060c39a826f0be6003438280bf0006002c39c803903161c7c219832501f603d413e8221010a116c0104085891209bc018802b0e421cac01684c907d20fb41cd8085078e170c17e8945068e030428a86d90c8e096428140218e8a09bc2f980f50442032c55b87210e56008400680030016113422c84b90dde2a3c3a0852315dd088613788df044109f613780fb01ea031c390802105d612245db827c85d71cd4006800300161bf43018031005a299c1758415172e1d12175c73500620034001802d00161bf431f86030e32105432c85e300c1062e0c18735017e106439383d700720034001800b0e72104c175854d03161d042b1871085d7179c0c1873507ae0034001800b00de01b403282eb0906190a175c06d006200b448c863d0ba22f6a0c5c031005a2e3c24484150c0e180c06089490e9100e600687050006002c39c818b0e3a06240b9826f0be602fc017802b007210cc175870d076a09bc390872b0a5a1b6406042eb85361c341b882e48073060c39a80bf08321c9c13785f3001a1c1401c80f1018e000c005873903021bfc0c5871d02f60624017802b05d61c3419383b583c20dc611e8710864f09bc390872b0042) (ReplayFast.packedGroup 6 0x14862908b728f5311a41d787d48f4f01e426b47a18db606cc26646e1863e01b210ec241113d023e0ff81fb011e058c10e4235846a16ca333c19f036601da232c4650cce1b823cfc1ab05c91e262b2855d0fa9087610e80768b0714bc2c147878c06108c32e4781808e07823bfc2390b691d9e23483af049d137e0d9819f09bd1d9643b863f125a24ac3c745bb84de0f5c2dd46c5860e1b14359475f83e6157c0fd475d940218da0c9c55f120905de0408192824b04940bb4749824a22a23a2c125158d198609286608e83049455546e7824a1b9a158c12505611cf609288ae89af049426b473b824a26b239cc12516fd1cde09289a6831f04940c745bd824a16f2098c12502611c9e09288aa865704941954721824a2a7238ec12514dd0ade09282b68e3304945874715824a2a5a0c9c12503251b760928afe8db3049446d46d5824a2afa333c1250ccd19ce09286728da3049436e46cd824a1b52346c1250d191a2609286888d0b04943424063824a018a341c1250d051ace09286d08ceb049433a4613824a242a303c125118517fe1d984a088ab20f413084550ea5093e6218a868337066c127434587760d12224c449025917f612582e08b3b0eec0d9801a824b04942ce426787ae099a2ddc31d0b7517de25280990945161e1d7863a8b070ee42db456b86960d241ba80088a5702dc289c38b0c7113a625184a102ca06cc26fc0770c860d942da44dd885206c42504125824a1e7a26dcb01168913662ff892889af17f436c44d58bfe23ea158c6170561000e1678002892f0b3c38c415382a6125a0abc5f902ad040e13d8102833709dc0cd44d180ce1c5206dc42101b5133e2fc88de899b09d439340b7862202da14ec427053912de1c58922886712dc219442d896e10b20dac4b70369121e25b8486878312dc1e043c5896e0f12259c4b7096512c625b84b08037137400d44cb89ae006a253c4db0035129626c801a8947135400d44a189be006a0d7c1af003506ce0d9801a8333066400d419d833a006a0cfc19f0035127624e801a88d711ac00d446988d2006a233c467003506c60d8801a882f105c00d441f883e006a20ec41d003510a6214801a893f133c00d447d89a2006a1dfc3bf00350eee1dd801a87730ee400d447b899a006a23cc4cb003511de252801a88eb129c00d44738942006a212c49f0035108e251801a87670ecc00d441388e6006a1f0c47b00350ebe23c801a87570ebc00d439188ee006a0d2c1a5003506a60d4801a871f11f400d438d884a006a1c5c475003506ae0d5801a8623108c00d41358642261a092c311026a006c2c18125107e1ef411e838b10c205fc1d5886887170e3c1c8838b0a4613045e785a086230f844044135803e1acc09a40b78bb6189431380b684e309bc18e806e826b17dc428838f071a04d413889ef10a909c6092883f0bee214440480750eba012421488690c46160c13e8221063a144425182711306104c188830b0b0e095209ac125107e17dc42888690c46160c1c7801f0a0e04d4501806b0a5504d62fb885110d2188c21486070e3a315442a4125824a1c844284125826a153439b8124826b0494293813500362c042a9886508ea18ea1f0c2890fe1049609a801b0f3e0c942c18861045e15ac4348065115a13a43568809024a0c7c1f080bf0bb2072c23f8076824b144c09286130eb913a603284e91866197a2b5c01f0d6504d63cf801f096e04d4320856b0d9a218412583ab927e0eac57646cd871e0e341c585270e6e15344e58acf065e1304307844d0c7a179c36647378a4e2c0209acaed071e0e2c26088690e42214409a877f11ae1672390c38d0716149453046cd86062142359cacf0c3a1fc2309c07510a1160e271801f0a32160a2cec865051a1fc22c1c38d072214022b5c4ab0b06205c309856b0b06184c25588170bce167435985db1612209431d46b38b0612ac40b86130bcb179c31c459d8b06184c2558817012e21ac50c87b48b13283c5e64583812e12ac58c899b0b3a15e624185e705122d9211fc2ad0b0508c611f823100ed040e38881c902062402229cbd30e450e66137831d1719006e3fc828d0035050e00280b300a6050a1c0c25313410db62b680d4835b06b4356433184ea092c2c442a784f6314a0cdc7410336190a06dc31d01b50a7e114829f05b1085e11780be820f10641bd40b78bce1efc1cc40af8c4a00e4190854a8037006c3e24071845e092c2ad83210b61006e5578811110e01c42f3836d0f4e08f410b87bf066209ec05b85db0c4e31bc2b382a707ee0fbc00d80af020e109c1aa88ed08a6079a153c23d070207fa05bc81106da1e9c13d82170f7e08f42f3863d0ace31bc1ec80b718b61e1c05a826312aa109c15340b787b2179c4c583ef015e041c05b842703ce077439c84538042071a198c071110e085c3df85e70eca18e4443862311121fe4198828b0f0d0ff6159857913c62422198c88700e22abc408836d110a085c3df87a7047a179c00f8737105626dc637862707b2233c2a68523066213ec17e898b07de0ff43fc8acb08a61f7c2c7cbd715c5114e13a81c503ba077c1a0802107f30bac2294331910e01c4557821710220db43d3823d136e31bc313888507b21efc2f3801f0e6e20ac27084e30ff22b2c57187df04ea07340c5845303ba077c2f283fd0662))))) (q (q (q (ReplayFast.packedGroup 6 0x15b438282e502e61b5c07a850704b229e2092c7870f82037c3a787e10f62202449387b5025e18b43db870f024a05cc0d586d712d2000410087cd0c060b0432e84890c262edc07d412581be1d3c40489270f6a1f843d881250b3a0e3c3e686390c761734532837f06f504963f087b1124e1ed43c387c10f222024097862d0be61edc38780010f9a09740de812509ae01e43568723046e0b92092c221076900062f9825f0d3a2adc063866f0e7a1ae430c82990c9a000432540df924e1ed40d180df0f2209ec08a812481bf249c3da80df0bfa202a408c7e112d21ec2405c9270f6a068c17487050f2120263f087b10bb61744307863f0f660ab44b6478795461f1c49585e70c4a189c6168a8082ff249c0bf87b48b3b107421187870b3a1ab2402cb9f09b612e42d0415782f60ad40ab464f8cce129425084750c9d1fee2cc88f50a5e16c20bfc5190a4605fc3e447f987ae09bc4b6453f87ae105c1f9451d8a3a237229ec53f0a791fce5d384d48fe32a243354493966a22620afc18d1499055e06581570926057a3f6c075054919e62ed80b70cf118261c786388bfb09ec3c84127824e043227fcbc10f2104560d187e10f6209ec024811508421f0c02d87cd16de18221cec5a104121c9a19ac6a50ce9006600c87b2820b08442928105073a0cd4197803509fe22fa00cc0190e9e1f843d8828b0ee21edc38788d70f9a179639a84cf000320f41088953018e17cc59780010af62b8a1cbc2ad0f650dfe2ba87ec84c70a6c32e40198f8e00643e686230bc9044627d8b3109c6160200cc26300321f0c3f087b102220e342f385130c76176c312837f07dd098e00c87c3064a1f843d885990f8e179c2fe87cd02220e341cb8a650c75006620d832504c61f2c3f883f1003a0a5c3b8899f0031098e20d83d704c62a8a3f8c0b511951f7e2d187df0b410b5616a81588fdb1cd43d94045879210a403488bb00891f864c787b305161dc437e8790835f073411081ae8dc314dc37047df81161c9a27ec4fd0cce129a3e3cbe30f6514160de8a7903990706280850504220702186c30d07e117f63118989165a18da251c489091e0e2c18883b90945134611085fc88db1a7439e439788da189c1ec839687bf11b44be4345814203341ea426d877a13420d7c275057a1b6c38289ea81c3109423484a6808b01dc02281af068a04541898bec81b30f7c3e382790c1603844888103012e1ed406c826d0e591f1e14482790c16038448889271266036413688e487bf040c64540d984a609e44ae83df0392036201ec03d03cd1f16496878e8f730a2c3c547398c3a2d0a092c04908520452081c4cd024a040a37ac43f096106760d7819d00ed0f6e1ed82f88d5f01d41f182a50c7d144e2f385128c9f0eec03b461b835e0eec00d430d87b60c3417c45fd85d6071c138457f953201da260c5e7054912de18883ff87721282194c3ff0e9603344a9877483b307643664081819a17cc1e483eb080603dc07a83290102181a230c38d0716231a1ffc2a30ede016c1ff878b012e10060d88a2287ff016c1ff8783096e0e3404b81b1094a1224267877487ff18b402d83c90eea133c39a857115b50e864998776854728343c6405b87420a5c02d82ad04c20ffc15181a30ee90a8e02d82a30f710ffe0888a3700b60a6c130831900b60ab43ca43d187a2034420043a180b60ab408887fe86df02240c784c4863309ec17142618be6095c58b811112b2016c1568753019a123c20083d1059619ac36e41758d921aca092c2370e21045e2268b068223016c156879500b60a8c15687e900b60a6c15182ad022e04443a9827b04c104462f98175022e044402d82b3056a0a8c24781250afa02241d4844d0b4e153431d42a78b8a034439b417580b60ab40ba42618f2a1fa42fe87fc811302242624125891e29141fd8ba1024a244c26a89e916e215c45cf86af06d61304230818e824b123c52283fb174204940c78b8e822f123c06685f300b6098408882b3056a2914165811380c61a9c0e14111891e17cc08880cd0802101413085c109fe2d0a088c05b055a0a8c14d848f022e044428e82590225045e3ca87530fd21ff412582a700f61dd203fc049084e045a02dc9c1091e0fec2f9825b174226fc49a864f01a6170430d86190ada09741ff81bd04220c4c27f80bf07421454260805b0d06135439c867b06de00dc19a405b891e17cc49a861b04b60fec5d0864f0c3226fc069825d042217041ff84ff074213040de856d062602fc28a80d100b62edc19a836f0e7901f603e807f098d022604484c080b7016c24783fb174224d4327857d0b82186c30c83ff07420c6426086c70d921b4437a83730b4e15fa2bec48f06d1147e2b6807904ea1c1c3bc84cd0132024c2d988e10a3e153429784e30afa15ec3be84fb06022a323dfc61d0bda24d43c2864d091a192c2b68acd0e0e1de453681cd159615c448388bf0742142c5be877c8f4309d426687a1033e1c1417047bd84ea092c3d082e082ef03d40bb80f68d2f1c642d388b90b45047631f811d0d2e24ac43b86bf8d7e18ea34bc5630f99047663a87cd109e04742ad82450f5e14bc5a085b088770ee40d284290941047608e8a8f0f9904762388a9481c711a460040d981b202b43f680e300ed02160de808480031874000866f16461a5c21d828b0239) (q (ReplayFast.packedGroup 6 0x1d2a1d5c63b06eb158c00c434188d20ebc5034329830613aa104c5a704121682187c5ef061d077e1dc81de859709142b1808f05c10b1e31b85c7067d0abe21484a484cb004c004801105ed091e17582fa841717bc43141df833a006a0eec451184a18520b0c45f0aad020e1d186d10db21b1c18d83330106058207ec41707ae295c55e85c70c162764244853f04ce1b941ba80fd099506d660a80890d0906b637d801882c3154c4fc4123848a0062072c247003101060448c15055d00862718303060a16f200acab9002a1dcc010878f00821d2c31185f30ef21c1c00c823d020a1e0c072815502e61df4172829b0d5a097403c81bd09ae08843c040e58a461c1c3bc81310c46039407d80f5018e19ac33e8bc4820b179c31c8c0704c903963bc870702aa1e0c28985e717be26c2020c27b003208f44ee81ad05d1008601080150ee60ca43c282ad0be62a7c39a856d04ba06f4285877d008e01043c1404787ae082a020c7790e0e0552010c0150ee60ab4194861d0be600845eb89531212133c5668acb0e6a12342b888f7050e1aac0e1402186521e14156861d0be61de43838a6d02ae254c12e84cf0e6a031c0de856d0ae2142c3be81050602207200ac1030e9609d400c823d0b721e843c7804105be011c00a8020808f09d408181cd031614b413486d304a6058437f88f903690106291829b0db601e43df402194f606f40ef40158246008419285150f420e942fa861d14d609d416784e315ae00641e3823d07561e2c0ee857b002a21f42478935079e0a6c16f8173032e069c1b584c717e21d0406182ca802b08f413a860b00820a6c15d82bd0db619345a5804709120ddc19d80e500290106305823d04ea0b7c36982c70dae00540e4804083bb138c28a85f50a0a14045a18649062621f4244860b08160d040ee43ab8bea138c0bc8acd0c3a15d45658b9507122d0c3ef83170d921d12091c3a50bea1e8413a85b90496133437e82e105360aec15e86db0132048c28a8c710eea1874326851f0c950e9613a85b9074a1bf43c743a584ea16e449643978a7a1b421b3c36709910e262468b7486ff2fe41d28367886e131a130c44f07cd09663d687a50e9a1dbc53e87a2847f0f9c1e683cb0e7908de1098680824311fc13e8065045e048438285b08417105c1fa4203978600da04dc09b078106de2f385db0c4a189c38f83f682ff1db41308762824b15d439c40598c3a08fa00cc0590f761f1c55181250f82120c00c41258f8e016409241558262306a092c7bb036e264a040c0350e4d01663e380590f8604943e08c550fc21ec402c87c3024a1f04101817f00b6249c3da86410c7615340aa87c906c60ff4105874f13820ad4040420b885206c425284a1096a0e6c0b88b030b4d055602c87c30fc21ec40bf805b124e1ed41dc815509ba1d3a0aac7e10f62249c3da89c1019a26f414d81550f21080e02c87c30fc21ec40bf805b124e1ed428a85230a321f243c883b90496137c17282e9053609ec4e0874e82ff01643e181250f823154101817f124e1ed43e681250f8218fc3f087b100b21f0c31c85c7125e1d3c21481b10942193c1d582c115822a02101c17f124e1ed43e68469084a18ec1b183b909f905fe49387b50f9a04943e0863f00b21f0c3f087b10406171c2e6817f135e1dc4497874f041618ec11b80c506c6190c27f42378a9a249c3da8a65046e15b42d1822709fd08de32c865b058612c2105c1250f82016462a87c2840704943e0863f00b20e243e1414f89161362092c0590f861f843d880df00b61f3446b8aa281bf179c295405980b22a8a052c18108ba055c4788ab715120cb426487190cde13dc1d483fd0ce90166097805908321f0451587cb08421d3c20e89270fc21ec43db870f014a04940bf80de824b1f843d88a2b0f96249c3da85f30f6e1c3c34e8ab7024a2a244e3866f0d720a64597866d00021f34301863f029d00061568000829f197414d86ad1212097c14380790416184a092c7e10f6217cc51587cb0f6e1c3c226863b0a9a056427983e50b8a080c04fc73d0d9a2a0c34d8285013e053c08f40a58fc21ec451587cb025e17cc3db870f091202941ab836717fe1534532852302ce2adc0ac84f3024a0f942e282030e7a1b34541869b050a047a101c61f0f650496291815909e62adc3308a89138e02242b986970e92080c2a140a594561f2c09787b70e1e029422684711502045629c8a25151211b2052ca2b0f96249c3f087b10f6e1c3c31d80a50952037e3e68397000102962a687e10f6228ac3e589270be61edc3878a8114ca14e4291866108b2113c39086bd02b21cf414c84f315060a1453940598f8e2a8c49387b50fc21ec440480df08e218ec1b18059053608dc3a787b303460ab417287cd0b5a2bca02cc0590186204202cc0df124e1ed4238863b06c61e1c31688090c72171c02c874f087604543c8405987ba0d5c09787c1124e1ed43f087b10f6e1c3c077879104960164531840f0f9a000424e4059924e1ed43f080a903d60014052805881bf1f843d885f301be1d3c11b88b5024908de49387b50f220a6c11b838f0356129417284770e0908de3c387c10fc21ec4493812f0c5a1edc38782370f9a0ab415a82990d721adc3498ab7023e2a0c337423785361f843d889270f6a1e4440485f30c0605fc32e8af3095e) (ReplayFast.packedGroup 6 0x2062093c42101b709bc06d40438086049a11fc01f0cde19dc33586750d961a8c150849311362424390831709ce070a0c6c523161a19dc0ac854f0aaa1c8411f40378a460c0c4e18b0d0cde19ac33e8037031a0dfc3a289628663200411e8bc10516000217fc4f904090b2e5f582ff05960c1e3b6881900ea1d92165c7af05961f9a17fc7af074a1f9a165c10318e90116214804900890ad61c8800085470c441fa83fe835706ac000429f8ed6270443f40018ede00043c5859d0741020e2b88082840f0ad43ef42058422168c102820712110446393868300c61f7c2d386c30df20e7c08840018eea0a343c680010f06179c14f86370c72156c1c9429f8f1a00043c1862512760e4c09441d58a5e29d20ddc55f03aa06ea109c5ed159504461838110820f0f5c08340db8442012426880db0ddd07f6109817303f9000600082a2829f053c39e412184522e2c14f401585fa1442000c0970eea167c2e4862d05961de438382cf0ede005411e878b07560dd428f807105fe04843a585d70f1e11a419880010ee516e630f88208b3f24cc3bb859f0f160eac091837505fe24ec31b459f9266167c3bb42cb8596025a229c48b15ed01165d9804500ed0b2e3ba8ab90b3e1e2c3b7845304ea0b2c0d644538b3e1e2c1d5859f0f160dd4226859f0f161dbc12585b90c460fb44d983030f0a15743be88b308a516e62cf878b0a3e1d2c3b9844d15121dd42f78b2f0ede092c27187790e0e1e3c30e85c5079618743368b2303d207ea28fc76f011f092c13d83750a3e023c174459f8ede167600a8774846709dc0d68711057608cc17041b5803e16fc39e848d0cd606d2001c28d0006068c3a9440d8642238a0adc15b093504765238895023a1f12133c41708ce127413384a50b8e199c464800d08190f561ea86b28ae71dac03a88748adf1c0c389871b02061c2a276c0bd0f5507ce27681f30a950aae59a82aa8acf062436e4565892e20d2186c30d07e5091631283fc8033091400c42cb859600620a4c14900310416082801885ff0bfc00c41938326006211ac2350031158e3c48018843b087400c455f8ebe0062047c08f003108c611880188287050c00c4003800600622aec60d003114a629480188017002c00c4557936e00621bbc377003106460c88018837706ec00c4543938a006229fc59f00310d761ae80188a73231400c452b8ca2006228fc9dd0031141e378801889ff250c00c41fd83fa006227ec9e5003113de476801889bf247400c404f809e00620f8c1f1003107be0f78018846708cc00c41f383e6006224bc55f0031014e0298018847b08f400c405580aa00620fdc1fb003107fe0ff801888ff157400c445b8aca0062120c2410031090e121801886c7107c25242c5844a04da05ec7fd017a1ee20ddc4ed037502f625787fd08fe1da405e889310661cfc37e85e50fc502f605e847f0ed20b1443980750e022052162c7fd11ae137a109c45b065902f623f8769025e12bc13a87e3042621cc3fe8a3d112202f416e86d703560d8c31182c50c7618e42e38ac10cba2a2c24484a90ef621f21b1c2cf10661cfc0008892817b1ff4257847f0ed209d43f188330e7e02f42f28892817b12bc23f801904ea002c2578a3d112211fc10988730d5a0b0c16280bd00a3014400c42c590661cfc226838f090a11c408a8b04817b18ec0a3814b014e02f409682c506c510ee22687f0813f170430c8ae7013d084e24b85e70876299410944df851a2242257cb911029125e51e889088ff2e4440a88f51781115e24b80188877189c63c421397fe18dc312862716090846108821312110ae60ae82b883f307e400c43cf84de036c18e8049044213444b986ee878f1f4406c8796872f1864590433b819a0ce426483670dd61ba422f845b068a0e5a071cc2b01c50ce62e984c6845b138c2ba85f9172a22741c483170d961b2435a87450b42168c1d4822c82ff10ec00c817f0bce0f3a0bfc019076a038419c87690ea217e4156861d0c9615b453687610c8205fc4b48909018606f419d85df078e035418e89cd0eb50cee2678489055a1874536896d0a1a10ca19cc3b50ea20ab430e80e10c8205fc21d85630c6e17344b684cf0912038421983b50ea20ab430e864102fe17e44a9864b018615b419d8415067223843a6443b803228c42b3874d047a251c4cb874a848b159c12282ff151d0db641e864b037a0db21e7cc070add0ed64a087550e9a1d4c37e828b0e9504ce36d82e081c31d5c21d85e70ec211fc3a880e10eda0f3c1da876302660f2400f873b166623a2099c7610792007c3818757136623a45738457026613cc2e286190e7a0f9e06880a2876b0ed43ad841d01c21db44a08755128e1d2c0d584a50912133c3a943b58876179c4dc876086830c0c2a6896e81c325043aa83e70ed210ec29185e70ec217342e485c7003e12bc32c865d044a0a6c333825f018603843b1859d082a1d6c189800d06060cbc191839b0682129a070c9410eaa10ec2e385c9095e197400c8659044a199c35685e707f60ed423480e10bee13761dd842e895f109400c83b5876a0e3c5ea863b0ace281a23fcc770876179c3d083b50c5a06ac1c786b0887710ec31d843b0c7228c423bc567003110ee1d7834114620ff6603801887bf179c1ef43f58772060c26f43e787560f3e1c783b5928e))) (q (ReplayFast.packedGroup 6 0x10441f2c16f05ad0e3e16c838e87c32e9c25c820887a301540ff42c580420b14161438f88e22a1a1c0c0b3015a1cb20ccc4a50bee066403b41a983520bfc25342398472256a11ac47f0469051e12682c0825f04bc2434057825e015a095c12f025502ee09780ba8003051c0004145828a00020ccc199000106a60d48000864f0e3c000432387c2000217fc46b000106560ca8000832f065c000405180a2000209fc13f000105060a0800080a7014c00040b38166000205cc0b9000104f609e8000834f069c00041a1834200020d1c1a300010bbe2418000815b02b400040b18162000202ac05500010bb6240800085b31214000413b82760002166c64105990b5e32084b2805f190401742d38c821652168c6410969008632c80208587197401042c18cb6008215fc65f00410ae623a8020854b0c8c01042a1895a0082149c2c300410a461608020851312a4010427d864e0082131c2bf0041098632a802084a3194c010424d8b160082120c585004101960328020847f195c010422b84fa0082114c62b00410836314802083db180c01041df8c0a00820eac41911a1073e31b863b088618941be80110012004c17a41c5948a15020c6c5c30b7905de5568176830b17b4324417d8bf211520afc5fb0a41050e29389c282730bb436241378852077a090c3cb04c104062f3867881cf09340ea40c58852186a05ac5e708c102be2ad80ae8057024401540758baa171c23c849f16a1019e1c582fe80c718e42898637092e0bfa026c20d03d900ee2128020806f282c1488001007615e409c8075006e038201dca0b05220004144806303420144033806901de0b3c01d88a709fa051c05980ad016a11240b5804d006e025c15280210c12171c25286590cba04240808137039e0b22031c0ef14160a4400082890076229c031802109822d92031ca0b05120a44000803b114e0a4c21583ab0ffa148c03180370bce29f405a88cf0a7e15344c683d91316031417e807709f6253427084e304fa1632031c8a70c12171c2e6854b131a0314212857e8077189424b88cf006e0e3c31d4027804a009c4c88712806f048409c803b028600dc073801f098a05f458b807505a60fa44b488e70fe21a3a01bc03b141604840a18139003e01d4167844d089e11641d584af05121f3c2918b17006e063427c84f307ca258c102823f07a2057c4848969019e1a3403186d90d961a9c29e83170a02070a0afc2d10542168c29e86d882872b7c09c4121941600ec4a6813900ea0ed400f80d907f629144ab82ef18aa030c14482cf02721b7c1488001075612bc03a83b504f2071401b87ef009205240c28635021a02b4472403b85260a243ff8289091204e41488001059e1b7c01d8605024212bc59588a71019048609c807500760ed400f8121004a00a4120870a824304e414486af0dbe00ec03a8605076a04840a184bd1512057c3f5848904561d24114826305b108ae09c807500760ed424880d91299050e291815f052200043f58605091213240b9817d05ae2ff42d3856d0a761554331814304562adc36c422b8c0a15dc4a68279038a07341c088e4824304e400f86df00ea18141da87eb0d5e116425d84b90a461e5406c83c9024208a41158ba70a9e14f42d0412185b20a6c524403b8512007c167803b095e1f3c58b87eb02721b7c32082b90522148c0c6812104a213e44b142518cea1a14344866f0d2a1fc437683cd089e126c08f83e682430844090403b82721b7c244801f052200ec15c8b1704a100ee09c86af00020dd41d5875d0b0a00ea128c2510dbe190417883cb0792126c374843b075509461f4844d0755090620180d8809f019c118804f03fd0716302827904a207143ec8bf3046100f6120822f0079155e4e087da8a9711dc5ff4423884600821e7c427079d147e2ee89d08137026c2d7414b82960002288c41d093a006a284c3bd17c9000e07780031419086e10d854a89cf0a5c43a447188e20002249c097109911be237800086db17542ef861d06d9011e2f9804686c712741b143fd90da03343ed43a18fda04e204bc09708d20eaa094c26f063d025e094855b074218ec1c7809682530e84127876702510e861fe83a087ff156c057821b0a110ff61fe8c7100010ff61c78c1687eb092c2c143a187420dd42c343a195860dd412585830dc618ec226838b13461ea21cfc1b114350bfe22682ff0f510dee14587e885ff26cc23483af0e1108fe18182ff047d0bbe17789ef104d0cc611084ea860f30dc40b42cb846207e202ec7d10fb601743f142b18a221f7206dc421009214bc24a826f063a036c4c1856a834b1e6c1d7846916120eb431b4153803e0ae40a98b8e82bb0694000411d847a0ba2088c23702ba1f7a071c0b50001008663880e30b9a0b2c198876d023a224c291801f060e1d1c41d813102b213cc0aa884f00ea20643d7823d022200043cf880105360ac44e089690b8a22040618021083a0dea071cbeb022218fc1fe80e30c710c1e3b28bea8223047444985230f8a0cc4523889502220b3c183411185960cc43b6811d112620ec3a3811106ff059c0aa8131040a0e44309860701ed044616583310eda04744498a47112a1ebc40c823d0aae0dfc0b3874710ee233c2a6820502220e460c48bc301f50446088872713f10dfe312862718010cc63d7899b0662) (q (ReplayFast.packedGroup 6 0x189c1fc835e835f0a6c54f81ae83eb11dc1e84007800e07d4165428783460f7414482c305362a4407989690a0e014406182e902960424207427788d206c41b141418542111c283842b01e60b9202cc537063e0164036803b0ada2954253413b824617342e7852b03f607fc0f8813f028204ec028805300ee0b94509836084e70c9c31d409381261282127c61108a21234020424985da01540a5417782ee2b4c07a404d809a0a1a11dc5f313ed06b662780f8826706b40cb81a70a0e04ca10dc1a700ed08560d98b6c826b0924079409b806e085404d89f1101e060c40b80970ab604d41cd8917168d085624a803701370c841ac89f1102e025c2ad809b045e1e5a020c5bf008107ce1de85b283d7098c0ef82c0832308ac03280f3009606420e8c4230585073e1cc81f883730c5c187419b84560a94106821b01a9064603282c082ff068c0b7417184c60b9a0b7c277035902ce02980b3029505b61eb86e4826f0ad420b81ab025f0d6c0a540c5818a0f6a094c38d0716179c08b85db07e5045e2f380e306a60642074c419079e05ba062c01d0295024e038801b0b6610fc168823e80e3024c038835c815f08bc10b8129067d01c608b8070812701c42a6844d12f20bfc04b8c2e80e3025c0578071049a031421f846705fe04dc04982950ae5024e05780c505fe119c04b83b9060e024c28884e7089a28444d9887e818b01c42d685450b5202bc1dc8383012e2c2c4fe831114221f52038c38300e205942ed8229041a03a2038c12f08ce05b40388c5513b501c6057812f088610fc15f80710182024c14980f30c860314516416d812e21fc508886c825f11fc09740938cce0a44049412f815e0e0c097852f158504be1dc85b50246093a074c01104ca108c0f6840b082a107c15f816d049e098c07440af870604bc28a85190a4a019402580af0f3904be23f8097025e066c1c1844d0a9a05c40bf86e28337025c226854d025e05c40dc8303033506e62a6844d167e066e2b1817f852e0bfa0b8c84d10ea14941818b3e82cb108c0f68020825f0ad4233829706b9024e23d80930ccd004e00482650026004417d80d4821708ac16040f385260a4403b40c18a5e0ee447040af845e08ac01082c108f205c43bf4093849a0afa038c1df004101be0ef82630585012e11585d904520834132806c807f0014032822b0c7e008401f843f075500fe0028065045618fc16082930c860a4403b803f04c6012c00482650022004c123806d01aa08bc0e8404b812e0014115863f00ca0b0414980210962098c321829100ee00fc02580710ab6305c1ff85b3025e101c204809501320ba413f810f016602b4030c1f306c1012e2f383570c6e156c12a403f8ac20edc2d9400586ea00146388162803305fc3a940058032060c030803f000a024c05780110762158450285090c76113c1b2837d068e012c0cd81d1018218dc2ec85d100dd03062e585c700dd02be312855b116e14ca049c0190306024c1b88a0504ca156c09180c08127018401f8019030607ac139801080c300640c18061015e07ac04940af830606e41b880af140a004a030c06105d600640c180f3017e01b40dc85c7015e30ac00940f38032060c190809380260ec410a406185d6001c00c81830bba17242e8860f0c4a004c1d88561087614240e7844f0b6e16bc11d856d00c20d0c1a3804b0e22042c171829b003e192a030c56d0032060c04b831d06e203ca01fc0930032060c0b2803f00c207ac139800881e703cc5a187dd00b21fda139c0190762060c10ac561024616da079c0190126060c04b819b0db60ed4139842d0302030c079834c83d718942ad82c680c3060c03083b100120c842ad81230b6101860c18097026a00242b0830b089e16dc2d7821506e2066c2168342807f00640c1809704de125418e80090762158421d830b0b5e0d1c2278365006600fc030827103a2311c1da40618b9617642f0806082cb00640c182f906c2091c17b82f506aa0d24137832904e20d941c981d10b2e092c093807703d610540b8816505c90e4e2c98ac28693024c00c8183012e1c2402d8aa50336164c216834306920ef40254107820e0f942dd409380320e4c04982ee87270d5c2f38183182e18ec31c871f0ac217642ed85d10c1e0fbc132806d083215b438484a303090d5e2f38b66803300642f3862d075609141c98093851625aa00cc375012600641ab8163075611340918097134a1e8c227839b0782132404c818105d209ec3b0416388e218ea049c79d0032210c235824b045e025c2cc835708c20b840b1809300d208941e088e081270b3c03b809314ed11ae04b881b0e4a09d413d87d70eb6029423883aa88c3210c40d8725086a133417282e90fae0a6c13d805b0eb610cc42280a507ba09bc04f896c88ab09ec0d182e880330064038879d003201c43d180190ab61afa227c22f1331006622780190dc5113e22780190fa9113e04b844f158608bc125837509be07fc04883c0889f025c2b089a508770b6431d4377830629d2143c61d050e2b4432640ff902a025c40b40dd81ba03fc1bb41d587ae105c0f6842303aa1b92215c051000110a624480c30a190fce1c680e3056a0fca212c0b101721cb21edc0e3056a0fc21ccc54703fd0b5e0c883da82df0f5c08385bb073205bc1a982d688231e6c2b2863687cf) (ReplayFast.packedGroup 6 0xa8410d40d9833605a415280d8817b03cc120881f017a07da031c2890d3e018a070c0650f5a2134125818281bb01940cb81a70c86064206dc7a302061f6a06cc2930dea0082068c24b0a5e039c2da80f30736130c15f40cf85c20ba40d380f281930adc12f40c382e605ec17282270a3902fe31f8291028d02f614980f30c8607ca03fc0e300fd029e0d1827b05c604d422a4091814e201a00ac0370029018e11583dd05120c7420a4015946e253c0038015017a0dd463888030e3618fc031863b13b6113408a838e802b28dc00a89db0c7e018a00ac007146e253c04880148147148c18183a30242050c1978035063622fc364874504110246401871b010e024422e89af162a2a2459a85ea81231c6c40180870d3a2adc00f85230122138c3f48155031a0fa42dc85c50e421b4439e82850d521b1c05181c101920c5a048c71b1006021c3e8869d156e007c29187e9026205541c888070122203c1e489b3038a16e425c849104121b52048c1cd0c7e134c28582a5071e18e2043c52306fd00560038a37129e1d5400a87d1078e077c1e489af139e201c02481e30fd2021c13c838101ba2442043c2ed09c617142dc88030e360a1404382790146030c08681490342065403b40878c4211b200ac5230eaa0bb400a84e3113a1c6c40180bb156e1a740c687e90b7217141f586730e7a1b4414284f90dda028c067851d01a2056c1b48684802b1c6c40187550176201c043845d135e0fb400a880e810f1c6c40187550176201c110822b0092021c1c084d10a620464407856d044e13644d984b917f9021e3aa87e90e36200c29182ed0176201c1108049012205cc04381e1044e08c40a680db101e0f242dc80bf0422169425e84d8817f148c0c783a917fa169c2b685810aaa02fc379831313d21b42043c1730e36200c291875505da02ec40381bd03ae264412e842102a20aa4407818f079203441d480870b72169c2aa814e81231c6c40187550176201c04887550e36200c17680bb100e0124118819501b2097c4c882a901b6203c140840281b7108457540d98eaa0bb4348871b100602ec40380c3021e108440783c901a216e40a7409185da1a4411080490b321c6c0fa81e1037a264412e80c30506024440783c908a60a9a048c421063a0d2c048810e8177148c1818b0d0242050c33786650e8a19ec10140ab873a169a053c0db101d027623b82e6813318dc4908638812302641e2406783da0b02031c5e7082101861c7863a809f122c3a2403b84d62fa4134401b84fa042a003c0070036036401d863f05c6067c15f82c108f624c201dc0d901e606cc00382e904860362003c01b01b2027413d863f0a2600ec21180a7052603cc14882dd009e18ec25384970122001c638842b1576052a027cc71064d00ee072863f0a2609ec0708275052603cc16e80ed02ca02ec01d812d04f618fc28980f305ba059405d8275052603b4234812b00ce018c24b85cf0b9a013c05581bb06c100ee0798293053600ec130823f0256018431d8477092e064c4e0870880c318fc1d780eb0b9e173431980ab009e01840334165864e0834096c5f709ba129a04ec09d01b2098c0968c710355027613f809d01b206c4096c01b0c7e0364172850705720b0c2e381ed00c5027613f80d900360b7414880f318e20272075c24504a902b629184ec813b0c9c056401b81b231cc00d826304ea03ac0b8824b0e0a0ae415f821900dd006e00d80d901ca31ca00dc0d918e6006c10a80f280370364639801b0fca0274072cc710125029e0f681d0813b31c406c82db05ba03cc14d801b18e609ec3b58051014e0efc4e0809d10fe076c211816501ca06a458540a781b20b6c16e80f30536006c639827b0ed617cc41b8743017a270443f8423025a0eec426825f02aa075200dc01b18e6036411d8093847a067200dc23b039e036407981b318e60a4c382805100360efc253807103fd006e06c8c7304c60a4c0798291039e024c0f6805103661c1405e85230aa6006c096839b08fa1684215814b0ada029c2248020825b0144253832303fe07e42a385688037066400d844d073618c42d0860f0391024e382839f00a206cc14d812d077e09b404984a7056a10ba096c0510e0a02f42a989fb04a218c4226842b0296029c0968a5f03fd094630b8a4116bd073e0e7823b851e01ea0e7c0d918e6098c1288261007603cc0d982930e0a01441068323056a17a40e78254841b0144215834f0295067e17182e1033e19120eac0c303aa21d20cec1ab05c905a6115820d054a0b02084c4130bfd02b6028814b085602b4084816b03310576032822f0b69036601b8168808b067406c8279008903160ae80c482d312ac40b82d10956205c4a789db18e2007c04b80bd0a4618fc19381a50c76171c2e6854d075a125c60d803b08960b144038021058605a4110827d0ada08c403b87810a0a0b2210bc01f138208ec066829b037a0afc549821685db17c42f983c685d7019429442e7892e2b0a0b2c20d04820592168c63f0a25094e070876a833700e418e819a839315b40b2418383060ddc0c8cc1f032103ae13182750206077c0cf866703922404135851f04a601bc21180ea8433177410682190a59010e14d804301e50b2e17182930a0d0b1e11e827505bd031615a838d01c6031214ac2ef0bce0f5c4ea81070172)))) (q (q (ReplayFast.packedGroup 6 0x23612280990c4e027421d8ac281132c34236406584f60192023c7ff055a011c14f407f8d0a19d433586a5038630f201cc22104e2142c01c822505a501f63c987e50fb603a43ee407785621e4a037c419088a0a52032c1a300fd018e2b686471552142a027c1ab056a12da025c0c706a1010e0c0845d065900c615684cf12a60db4214402d8ce61cf434c811f1505008661e80c703862a1419a401f94e619ac39e86c70af606e200ac107002a16ea00dc2b30c0d00562378447028900260bd8189097e02aa003c02d0042002400a80070036007c131828d0f2a0b1c0b98197034e01dc5f889610291007e02184ed059e009c00f401b801200541468bbd000e002401080150036013c167801f803e154c2918903051a1f3c10281670fbe00c40c483a917860cec07c40318c26032200dc4ed009e0a3400d8173032e069c16e8077049a0afc24484c707362ef40d3819700ee093409185b308b608d416e82bf01de0b3c2f1827f131a012c11c828900621fbc10b87f68037048c172829b04c603cc3ca87eb0f9e01e4028826d09ae1fbc0ae85250736006a027c70b04ea009a025c22f01b9010e09180ce805b0a5c004402180120a5c00a8021001227ec0048a2f0029008601080cf047a1d32010c0cf03460b2a005c22107090026004802d185e002a00dc167003626444b48a85041e044a00dc0cd018e19bc33586eb0d8e0ce418d80f10665002e00a8009005a1eb411e8043000e033c13a804f0456008444880ad001605cc0cb81a705ba01dc00d827d0396176415f850f0912142c2d5400b8ed61f9441b800b053603cc4b4807900a207fc309854d0409008611587ad047a0384032815d05d608bc192837906ba037402583c1072a0834010404f847a033c13a87e50ed620dc3a1851900c6002c0b98197034e01dc100804f1122019e07a80c70c2619bc1c883a906ce1d12027c23d09c614643b580cf04ea1f9441b80630016069c0cb807700ce05cc12682bf00de2134006821710fe0a24027406f859e1fec068854d06ba113427d822907b20bf416085c707ed019e05c80b1027a1d640f781f880870024016801501c61eb40d1810304f60c6402187e4805b18fc6388104801331c400a8007001200b43b58875106e1d0c3d6823d019e09d43f2808709da019c070834105d5019e3f2876b106e013c1148063001605cc0cb81a701ea01dc066824d00ce21fa031c29b0f4e03ca027c35d03fe07ec028805501e62c2c00581f1032e01da016c7ad002308f422a40098c7e0054003804f005a00fc27680ad00121e6438587a30e9a021c3c9826300de05a400d801108e20b6456140118c76039404e4009807e13b4115863f047a0e94067801f00121d843ed80e7002218cc23882d90faa03b40b440118c7e1cbc167863b0a9a11dc24b82050faa1fd459787df0ada0b0401082dd028100261d28011089a11c416c8b1d00121c4c08a8aa480130e94008844d163a0b64238863f007e13b400485cb006600fc276822b0c7e1c0c5038169054a02ec14980210eb60cc437a40118c7e00fc276801f0012173431d854d08ee125c48180110ea21c4c5528c1b07221a743eb87cf00c61f741e481c5136616e41f040118c761534481863f007e13b400485cd002200ce0138086802318ec24b84770a9a00fc276822b0c7e0b3c3818a07040a306c3ad80630ec60f240088489028213540b9807d07522edc1b4808c8023081401082c30ada0a6c3ef80d312d100261228637185618e423881930a72004400486c1017900b6003804f0c7e0054271851901121e6438587a301321d3455b80a709da00b404387190f26146c27d826303d601bc3ce82fd018615b424480fb098e0c3c0198a28814f171c1ba8123075602fc09d843b02c6074c0fd40898a3218fc1d2823d014e166406c87610fb6208c07385c701d61224085844d0112131426b81730536002a085c23d0c7e039c2e380eb09121d8406783a509c618ec2a68477092e13ec3ea82fd02820a240d38031085a0ff443683c5147e25ea073c245185618e423887d481b30e9405385990a3217bc2718179047a033c31f80e70fa61a7455b81f50e32146c27d87d7031a0bf41f4844d122e18e424b81930b8e036416240e7874a029c2cc85190bde138c0bc823d0c7e02f42e380e7089a18cc0758489098a05cc00580ed81e601440ff40eb8c7e0084161859101e601440fc40e78c7e14642f783a509c605e405380bd0b8e166431d854d08ee125c28d84fb12060b1417e8087047a033c503875b01b3050414481a7006210b41e28a3e817b09144668c2b0c72240c2388087140d029e11e84ed06ea0eac0ff8051027e03cc005404f8c7e005400380ef014e08cc3cc870b0f46026400f85c7009e00fc27680ad01761e7405e892108e20b6406c8ac2817b029c385879901de00fc27682330f2602ec31f80990b8e068c31d854d013a08140a082870f2a0b0c3d280f313660f2403c84590b721fca027c015014e08cc3c9863f0132171c003870b0f3203bc16784e30a3202f4276889d0176039c226804f00421e5424482ab06dd013e54484e30f2613b444e870b0f320b3c2b6830f0f2a1fc4155866f0d8e1f7c1b7804f062d039e31f80a70132171c0d1863b092e02740a082c4817b005405381a306ea048c21d816305ca02f456140e58282) (q (ReplayFast.packedGroup 6 0x31c40d5800d09da025c09187ad008a025c4d989a310fe005c20e83b90a5e128428889fc808b31c409181ab099a0b94003844d008a306c00b83b901820fd4253822506ba11cc1664045812e20dc3a1854d06e60fd4426830307d60f2c1e68462801b31c40d58001000e1664291804f0f5a0c9c31d808d0a9a02742e585c70d621e540238045001a2f5c267805909120aba027c7a118e206ac020804f04a5014663880070bda1cec16a404f800e148c63885ed00020e840c3804f0c3a2b2c02882730126153414d8a6d072e1934029805707d22b744dd817680af096c571405398e210dc373830502b1014600385ed1596061c3a1858f0fc9013e291800718e217b400083a10ffe09cc049854d08ee125c14c829b02b2263435d8397060a10d43394049800e2a2429185ed0079011e0d8816e808b06c43c9804184f60472006c7ad04ee0032005c23d001500f6003866f0cd61cf43a28571072e2ad42d0808b0db900d6003800107421e5c4ed85ed0fa20f1c13c89cf100e01240a48044805f001c2718575113a1f7a015ca0f16220e5c39e40178926212a000c00118e60e2c1ab800d813a18ea000c001001a00ac3168017146d00ae00b8037102e0e2c05a829d0e5a0dec094401798e20192006c00d002e12aa006c001002e001c01b8817016e0e2c2f3871b100600342918c7706221fa463882130c7a15341d683d906a60f7c21282fd09f6138c57183f90fa1005e00b802b001a154c16780010622001c1468979052e1c5c226800f005d00ae00680170aa6001c11e82cf00020c441468979052e1d4c38b87cf089a003c01582210ada00f401a8831061a13ac2e3808502f900f61108601023214c419b89d88057001c2a98523040a081c0154035816202e417d82f505ee2764036402b8aa6148c00385ed120625e412f89e71382031c06584370d9e126200bc00d000e08f400080df002e31c43ff8275035e06ac16f4017800e0c4406f87e50ffe0ab45eb861d0ff20a7a000c00118e20312000c0370002005c40b85e70349005e00680070bda094c63882b503561e840c380350bce144c01e8b65042600ac00b403d856a04040a54035808e1f9200bc027056a001c57187e5002e179c2a1402b800e18745eb80fd172a1f5c18a87dc800318b40008a36802f02c405c8730801f001c2f685230aa61844271857517c2044455e4001800e184400685ed052e06ac14685530a4625e4226862d0ea61fbc00b8001082e30e400787cf040a03340bb400f84ea062c16381cd001e0aec15e86db13560144058814a8003003400386110bda154c2918979089a0a343f780170ea61c5c14b81ab120618b42cc802f0f9e0814000801d0056014c1f889d9099602c42448177048e23940c280cb038e15b403f80d5006a0e9c59c40018bda052c00080b1015205dc0b580cd02da30e2017c1ab04ea0b1c0e686db041a132c04a84f6802f001c308862d0a2e03f461c400d801a27fc00684ab09da100400684ed13f60b3c00b87bd052e178a00bc0070bda0a5c15a809303560a3414d89e71382122425284170fed00362768097006e03fc3d68401012e001c3b587bd0fca005c006802f10fe1cac3ff402f845e105c01e8267005e0d74206403d88260ecc274402f812e099c585400d812e1dac3f280070bda2134271800d10fe033418a815f1382191c202400d87ae105c0068c71056a06ac09b8109094a128403a8b8c802f048c00383b9009e0c4429783f5018201c422d847f0546128401781b30446087c00b805703f100b600385ed09c61464016845108be18bc27d8139173615ec06389a917dd00b600386110bda138c2e289790aa2156412780410d662d641a2830f0c8e097a00fc00318c20012001c01f000a001c1d0800309da048c0fe89fa8007007c002800309d9007e255800589da001c00f887513b61e8c1ba83ab0aba0014226808f007a00342198091008621b402d802d11a5010e220804281231734553404387ce102a01ec9db075611341ba800707421fec10e856d07361fd42648735005b05cc26687da803f13b400383a1003e1eb44a5879707560dd404682d908e204ec561401f89da001c1d0801f005a2694048881706ea1afa016c01f000e0e8447a84ed005a00f404c80430123178c030c2750265013600386190c3a076201ec8f509da205c4038c7706ea010c026402d805a09ec08180a70fad00b60038817100e1f441e38375009214bc13c848f0ff614d40f2856d0a3206f41058184803f001c1d088f509da095c013801f060626940908b0d18361534016803d0cd207ec33781e90d7202640ab809f053219b4591403d934a0044016c6bf102d007e0038257004e016c1d088f50bda00f4334801f00c200fc04c887f109a02940ab831d0d3a2adc0188299005a027c35c84e514e619ba030c257000e009c40b8c7701360dd40528060803f001c12b802700b617b427180910132029434e8ab7013e007a04cc0070ed6157400c409184ae001c0138817100e31dc1ba80a5009b1fec31d838f0a9207ea01ec00700b60e84026809104f600fc01e887f024e2132026c00704ae009c1d088f50bda138c04c80ab0c3a0a2c39a82ad14d629cc4a98acd009902ae13d88f50fde029e024852f03cd026628c84e3000e17b41d08817100e0dd4024852f0ff615b428181bd03c1) (ReplayFast.packedGroup 6 0x18ea00ac2750a59004600685e705de2d92004c00b0002001c00682cf0006001429180090e5e1f6c0ab8011005e081457180070bda002c000800d000a148c00180090fb6004410282cf02ae1cbc0178019031201fa008c00b0006001c2f680010e5e15542a787f50c3a133c4a980c71039002600385ed0016000400680050a4618b41678009004e004400a861d04262b343ef85750ae22b8c00b81890d0a1c9c335871502360f4c21e4017800226c400d4015801a00140048011000e17b400580010a46009c1678019031205ec3e78205005e01fa008c0070bda002c0008027001a179c177862d059e15342aa854f184a18f4339860f0d7616fc14c82130d0e1b62004c0070bda002c000800d000a148c31682cf0022009c004801904262b343ef85750ae2005c00d83a3171e0d9c2d3848f0029006e00080070bda000c3eb807d091e0dac38e81c48033002c0068005004e1f3c00bc0010a460814033401581020092008c00d0bce0bbc00385ed000a18b4001854d06e6153c31e84650c1e10e427885c4800b18b4000800509da0bbc1d5400f85be065c01d400d801e003403087ac801f003403089fe801b002c00687e5000e000402d87430bda003c3ff84e30006000400382ad12a62b24345804a801f002c00687e5000e1d0c3ff873504222b8a006c0070c22002c00085ed059e009c00785e30a46154c00681dd02c216241c88804801f001c00086110bda000c02d81570022138c007802d0b8a0054228845f06a2031c61e80f5150a06fc25d86d90af6061200ac0070c2217b400084e30b8a000c016815712f2154400e8559018e30f41e98a85037e1b62008c0010022005c2288525000e00040ab805b0c2217b400184ef0b8a00541a84017800e13d44bc4011802e001c000815700b617b4001801100360074228845f0e6e19bc00c401d800e000430889790aa215640da401b8002001c0638021056625a2008c0070002055c00d845108be18bc008401b800e000430885ed12f215442ac81b5049e031c36880f50ace25a200bc0070002055c02d86110bda148c2a981dd02c2005c00840198ce20caa008c001000e004400ac0c701ea25a407b8189003500460018737173613ea005c00b00220ed412b8003003a036a008cc0b02fe002e00a8003000e002c00887610ea20bbc1d5876917ae1d4a008c015001600040038003003a1f6c00f8bd70fe9002e60580150016001c2fa80010346038c008805b00321eb443f827b0632106c14d86a08033001c30880010346038c2fa84e300b617141468019005204bc20d8c38805301943ca40198002001c02d81a3000611344bc85510ab21e5418c829b04be1a2c05083d48017000c0058760802b000c00a8019076a040c00e87a2803300540bf8c0a802b00040038015005200743a8805b0ec609bc00c401d8bce0bbc0d180e3029602cc015801d13160fdc2ed82d68057038c2f382ef084e06dc08b830c8053005401f80ad0002001c2f680030ec21f6c43981a300b621b43d1823d04f60c6414d83970d1624240de80391086035c012c00107460ccc0a1831b060205d200ac0151815005e00386110002154c1d181dd040a05840a980830b41005600a801180221e4a00ac0030002001c02d80150022096200ac0070002016c0058c390346038c1248001000e106c1eb826f002a04bc226846f00860a34132800d09da0c843ca80af04f6072c386400d9476001a005c00300221e8a001c00107c6000c00280070002148c00583e30cd200341d0869d0e3604c41c8802b0fd10036006800b000e17b40008017004a00a402f870b10ce246c5ca806b01461c92015c0070bda00042918acd15962adc1f183a10e4e2ad436c40178002148c0038ab7001617b41f183a102621a741c8815909e600ac5cf801715961f7a015c0070bda000434e8ab7001605ec01540178002001c2f6852318361fbc3ca8ab7001a0f8c1d084db173e123c3ef85a30fee2cec035400d8016000456f800d00661c4a006c00b0002021c00385ed0a4604c41c8815909e61f3c30e8acb159a29cc3a4400b800e17b4000800b08ba01cc58e8a8907c60e844e385bf001a095c2b78749159601ea006c5230016000400385ed08ba271c2df83ed05fa0fa42e1869d135e269455b8073163a2a240138b9f0e92192c11b82b30ea201dc3eb400b8016095c003800107c60e84006879718ee0f1c4e788070fd204940f1400d80160ed40bf800b800e17b400085230b320f8c1d080270016200c02e805b101e02ec403822d063a00c43f4400b800e17b40008027002e18745358ab7001a1d443c981a306320a6c54f8397001630d40444017804e1f3c006c001000e17b42918ab70d3a2b7c00183e3074200f4026867e8007001c30883e300022f2c0014001800200343d18c7113b606ac0208001001a1e8c3b08c6718e2000400689db0356001c04b83270f4218ec43984ff01261f6c23b84970b92173414d87d50aae2a443fa886d059a2f5c39a84cf093a01a403183c3094d003600684ab001a005c022803504a50116006800700020e8400b80ff0fd2001c00083a1001a148c63888030e761c6c2f68acb15ba04c40bb815913762cca00bc00700020e8400680ff000e148c00083a1001a1c6c401813102b201441828a250091003600689ff001a31c40d58456801b))) (q (q (ReplayFast.packedGroup 3 0x15418481b7070e0fbc05c80b1067a10c437b4017801a001400380110c3a00042f6800b05de0eac0098b430ae215b4550829b091e29141fd800903162b3410985e70c5a000c2a685550b3618f44da84c70bb217742328189002a27a439486e08027001c2f68001001a0bbc1d580ad00222b34002821300120b3c00b854d00261c2c04e87a50fbe10d403785710e2a1e743938bc30049004e0068011002e125c23b854d0012062c00385ed0016000417783ab015a2b340028213059e09d40e68019117e004c011873300de265439240138002001c3ef87270ada1c5421a8012803301e40c48bc30db606b200bc00d05de) (ReplayFast.packedGroup 2 0xe243ef85550a9e2d645468465031226c2007c0070bda002c000800d05de0eac0568011159a0014109861d001203bc167801307f6123c5508b43148a0a6c2b68017002a003c04e84350e2a15f4393400f831608f413a81cd001d0056004818b001a0bbc1d585e70c7a17642ee85db0c4a189c00a8ac30dc2)) (q (ReplayFast.packedGroup 1 0x1c56b87ea8003000c000800900c21e8a000c0070bda002c000800d05de0eac056862d059e000c00280110c3a084c566800f09c615d41878abd02f2) (ReplayFast.packedGroup 0 0x63880030002276c00282ef0bce00dc3cd4005946e000600082f305e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289809 : (runProg 6 (evenMask 217) (s2289809,get4 s2289809 0) p2289809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h26 h28 h30 h44 h50 h58 h60 h64 h90 h93 h128 h188
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u17 := (R u50 (R u26 (R u18 Z873 18) 26) 50)
  have u20 := (R u50 (R u26 (R u18 Z879 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have u2 := (R u50 (R u26 (R u18 Z884 18) 26) 50)
  have u25 := (R u30 (R u26 (R u18 Z1293 18) 26) 30)
  have u10 := (R u30 (R u26 (R u18 Z1305 18) 26) 30)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2289809 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R Z4064 u93 93),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17)⟩,Z1129,(R (R Z2193 u44 44) u171 171),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z339 7),Z4146,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1450 30),Z2373,Z3359⟩,⟨Z576,(R u50 Z1724 50),(R Z2615 u179 179),Z3868⟩,⟨Z771,(R u101 Z1938 101),Z2832,Z3970⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u71 Z1172 71),Z2258,(R u57 Z3124 57)⟩,⟨(R u1 Z402 1),Z1559,Z2412,Z3475⟩,⟨(R Z625 u5 5),Z1814,(R u60 Z2655 60),Z3913⟩,⟨Z795,Z2026,(R (R Z2880 u64 64) u184 184),(R Z3989 u20 20)⟩⟩,⟨⟨⟨Z183,Z4104,Z183,Z183⟩,Z1221,(R u101 Z2307 101),Z3211⟩,⟨(R Z492 u90 90),Z1588,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨Z696,Z1864,(R u37 Z2716 37),Z3932⟩,⟨(R (R Z938 u17 17) u20 20),Z2059,(R u57 Z2924 57),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4124,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1365 u25 25) u28 28) u155 155),Z2344,(R Z3262 u128 128)⟩,⟨Z529,(R (R Z1654 u94 94) u128 128),Z2488,Z3742⟩,⟨(R u71 Z736 71),(R u101 Z1899 101),Z2793,Z3951⟩,⟨(R Z1019 u82 82),(R u121 Z2109 121),(R u121 Z2943 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1139 7),Z2214,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 (R u26 Z1501 26) 30),Z2382,Z3386⟩,⟨Z588,Z1749,Z2641,Z3898⟩,⟨Z776,Z1958,Z2839,Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2267,(R u121 Z3142 121)⟩,⟨(R u65 Z424 65),Z1564,Z2420,Z3506⟩,⟨(R (R Z646 u69 69) u93 93),Z1822,Z2679,Z3918⟩,⟨Z799,Z2031,Z2886,(R Z3994 u20 20)⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,Z1225,(R u101 Z2322 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z497,(R Z1600 u93 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨(R Z703 u94 94),Z1868,(R u101 Z2742 101),Z3938⟩,⟨Z948,(R u57 Z2067 57),(R u121 Z2931 121),(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4130,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1388,Z2358,Z3319⟩,⟨Z540,(R (R Z1658 u94 94) u128 128),(R u121 Z2525 121),Z3752⟩,⟨(R u71 Z745 71),(R u37 Z1906 37),(R Z2800 u114 114),Z3956⟩,⟨Z1023,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z2998 u90 90) u114 114) u124 124),(R Z4050 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),Z2220,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z364 71),Z4163,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 (R u26 Z1512 26) 30),Z2389,Z3427⟩,⟨Z595,(R Z1763 u114 114),Z2645,(R Z3902 u22 22)⟩,⟨Z780,(R u37 (R u7 Z1974 7) 37),Z2850,(R (R Z3980 u20 20) u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4094,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1209,(R Z2274 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z473,Z1569,Z2430,Z3545⟩,⟨Z656,(R (R Z1842 u44 44) u164 164),(R (R Z2694 u114 114) u124 124),Z3922⟩,⟨Z803,Z2049,(R Z2907 u128 128),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,(R u121 Z1276 121),Z2332,(R (R Z3236 u64 64) u191 191)⟩,⟨Z509,(R u30 Z1608 30),Z2472,Z3665⟩,⟨(R u7 Z710 7),(R u37 (R Z1888 u5 5) 37),(R u50 Z2758 50),Z3943⟩,⟨Z964,(R u57 Z2080 57),(R u121 Z2935 121),Z4035⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4135,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1392,Z2365,Z3323⟩,⟨Z551,(R u37 (R u1 Z1677 1) 37),(R u50 (R u18 Z2548 18) 50),Z3757⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),Z2808,(R Z3961 u22 22)⟩,⟨Z1053,Z2165,(R u60 (R u57 Z3002 57) 60),(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1165 71),Z2251,(R u57 Z3116 57)⟩,⟨(R u71 Z369 71),(R u30 (R Z1524 u22 22) 30),Z2404,Z3446⟩,⟨Z599,Z1788,(R u60 (R u50 Z2649 50) 60),(R Z3908 u93 93)⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),Z2859,(R Z3985 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4100,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,Z1215,(R u37 Z2281 37),(R (R Z3207 u94 94) u128 128)⟩,⟨Z484,Z1579,Z2437,Z3601⟩,⟨Z683,Z1849,Z2700,Z3926⟩,⟨(R u65 Z849 65),Z2054,(R u57 Z2919 57),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4118,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1358,Z2340,(R Z3258 u128 128)⟩,⟨Z522,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2484 u128 128),Z3696⟩,⟨(R u7 Z722 7),(R u101 Z1892 101),(R u50 Z2770 50),Z3947⟩,⟨Z1014,(R u121 Z2096 121),(R u121 Z2939 121),Z4040⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,Z1428,Z2369,Z3328⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R u50 (R u18 Z2560 18) 50),Z3824⟩,⟨Z764,(R u101 Z1934 101),Z2815,Z3966⟩,⟨(R (R Z1123 u82 82) u94 94),Z2169,(R u57 Z3012 57),(R Z4058 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1132 7),(R (R Z2194 u44 44) u171 171),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1451 30),Z2374,Z3382⟩,⟨Z577,(R u50 Z1726 50),(R Z2616 u179 179),Z3895⟩,⟨Z773,(R u101 Z1939 101),Z2833,Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),Z2260,(R u121 Z3132 121)⟩,⟨(R (R (R Z410 u10 10) u25 25) u137 137),Z1560,Z2414,Z3500⟩,⟨Z626,Z1817,(R u60 (R u50 Z2658 50) 60),Z3914⟩,⟨Z796,Z2028,(R (R Z2881 u64 64) u184 184),(R Z3990 u20 20)⟩⟩,⟨⟨⟨Z184,Z4105,Z184,Z184⟩,Z1222,(R u101 Z2310 101),Z3225⟩,⟨Z493,Z1589,(R (R Z2457 u44 44) u176 176),Z3632⟩,⟨(R Z699 u94 94),Z1865,(R Z2722 u181 181),Z3935⟩,⟨(R (R Z940 u17 17) u20 20),Z2060,(R u57 Z2926 57),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4125,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1378,Z2353,Z3263⟩,⟨Z531,(R (R Z1655 u94 94) u128 128),(R u57 (R u50 Z2490 50) 57),Z3743⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),Z2794,Z3952⟩,⟨(R Z1020 u82 82),Z2117,(R u121 Z2944 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1141 7),Z2217,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z344 7),Z4158,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 (R u26 Z1506 26) 30),Z2383,Z3388⟩,⟨Z592,Z1751,Z2642,(R Z3899 u20 20)⟩,⟨Z777,(R u37 (R u7 Z1962 7) 37),Z2841,Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4089,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1202,(R Z2270 u124 124),(R u121 Z3143 121)⟩,⟨Z436,Z1565,Z2421,Z3519⟩,⟨(R (R Z649 u69 69) u93 93),Z1825,Z2680,Z3919⟩,⟨Z800,Z2033,Z2888,(R Z3995 u20 20)⟩⟩,⟨⟨⟨Z188,Z4110,Z188,Z188⟩,Z1226,Z2325,(R (R Z3233 u64 64) u191 191)⟩,⟨Z499,(R Z1603 u93 93),Z2463,Z3651⟩,⟨(R Z704 u94 94),Z1869,Z2748,Z3939⟩,⟨Z950,(R u57 Z2070 57),(R u121 Z2932 121),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4131,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1389,Z2359,Z3320⟩,⟨Z541,Z1659,(R u121 Z2529 121),Z3753⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),(R Z2802 u114 114),Z3958⟩,⟨(R (R (R Z1044 u5 5) u17 17) u22 22),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z2999,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1149 7),Z2221,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z365 71),Z4164,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 (R u26 Z1513 26) 30),Z2392,Z3441⟩,⟨Z596,Z1765,Z2646,Z3905⟩,⟨Z782,(R u101 (R u71 Z1988 71) 101),Z2855,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,Z1210,(R Z2275 u124 124),Z3201⟩,⟨Z477,Z1571,Z2432,Z3550⟩,⟨(R u30 Z662 30),(R (R Z1843 u44 44) u164 164),(R (R Z2695 u114 114) u124 124),Z3923⟩,⟨Z804,Z2051,(R Z2909 u128 128),(R (R Z4001 u22 22) u93 93)⟩⟩,⟨⟨⟨Z290,Z4115,Z290,Z290⟩,(R u121 Z1277 121),Z2333,Z3253⟩,⟨Z512,(R u30 Z1609 30),Z2474,Z3666⟩,⟨(R u7 Z713 7),(R u101 Z1889 101),(R u50 Z2764 50),(R Z3944 u93 93)⟩,⟨Z968,(R u57 Z2083 57),(R u121 Z2936 121),Z4036⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4136,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1393,Z2366,Z3324⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u37 (R u1 Z1678 1) 37),(R u50 (R u18 Z2551 18) 50),Z3820⟩,⟨Z758,(R u37 Z1913 37),Z2810,Z3963⟩,⟨Z1056,Z2166,(R u60 (R u57 Z3003 57) 60),(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4079,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1167 71),Z2253,(R u57 Z3117 57)⟩,⟨(R u71 Z370 71),Z1553,Z2408,Z3449⟩,⟨Z618,Z1791,(R u50 Z2650 50),Z3909⟩,⟨Z790,Z2011,Z2862,(R Z3986 u20 20)⟩⟩,⟨⟨⟨Z179,Z4101,Z179,Z179⟩,Z1217,(R u37 Z2291 37),(R (R Z3208 u94 94) u128 128)⟩,⟨(R Z489 u90 90),Z1584,Z2439,Z3602⟩,⟨Z687,Z1852,(R u37 Z2703 37),Z3929⟩,⟨(R Z859 u82 82),Z2055,(R u57 Z2920 57),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4119,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1362 u25 25) u28 28) u155 155),Z2341,(R Z3259 u128 128)⟩,⟨Z523,Z1637,(R Z2485 u128 128),Z3701⟩,⟨(R u7 Z723 7),(R u101 Z1895 101),Z2781,Z3948⟩,⟨Z1016,(R u121 Z2100 121),(R u121 Z2940 121),Z4041⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4142,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1437,Z2370,Z3351⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3825⟩,⟨Z765,(R u101 Z1935 101),Z2817,Z3967⟩,⟨(R (R Z1124 u82 82) u94 94),Z2170,(R u57 Z3013 57),(R Z4060 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1135 7),(R (R Z2195 u44 44) u171 171),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z341 7),Z4149,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1457 30),Z2375,Z3384⟩,⟨Z579,(R u50 Z1729 50),(R Z2618 u179 179),Z3896⟩,⟨Z774,(R u101 Z1940 101),Z2834,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2262,(R u121 Z3136 121)⟩,⟨(R u65 Z415 65),Z1562,Z2415,Z3501⟩,⟨Z629,Z1818,(R u60 (R u50 Z2661 50) 60),Z3915⟩,⟨Z797,Z2029,(R (R Z2884 u64 64) u184 184),(R Z3991 u20 20)⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,Z1223,(R u101 Z2311 101),Z3227⟩,⟨Z494,Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨(R Z701 u94 94),Z1866,(R u101 Z2729 101),Z3936⟩,⟨Z945,Z2061,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4128,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1384,Z2354,Z3317⟩,⟨Z535,(R (R Z1656 u94 94) u128 128),(R u57 (R u50 Z2493 50) 57),Z3745⟩,⟨(R u71 Z740 71),(R u101 (R Z1904 u69 69) 101),Z2795,Z3953⟩,⟨Z1021,Z2122,(R u121 Z2945 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1145 7),Z2218,(R Z3050 u124 124)⟩,⟨⟨(R Z360 u136 136),Z4160,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u30 (R u26 Z1507 26) 30),Z2385,Z3390⟩,⟨Z593,Z1753,Z2643,(R Z3900 u20 20)⟩,⟨Z778,(R u37 (R u7 Z1971 7) 37),Z2843,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4090,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1203 u20 20) u22 22),(R Z2272 u124 124),Z3158⟩,⟨Z467,Z1566,Z2424,Z3521⟩,⟨(R (R Z651 u69 69) u93 93),Z1831,Z2683,Z3920⟩,⟨Z801,Z2034,Z2889,(R Z3997 u20 20)⟩⟩,⟨⟨⟨Z284,Z4112,Z284,Z284⟩,Z1227,Z2329,(R (R Z3234 u64 64) u191 191)⟩,⟨Z503,(R Z1605 u93 93),Z2465,Z3661⟩,⟨Z705,Z1870,Z2753,(R Z3940 u20 20)⟩,⟨Z952,(R u57 Z2074 57),(R u121 Z2933 121),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4132,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1390,Z2361,Z3321⟩,⟨Z544,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3754⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),Z2806,Z3959⟩,⟨(R (R (R Z1046 u5 5) u17 17) u22 22),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60),(R Z4052 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4075,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1161 71),Z2222,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1516 30),Z2394,Z3443⟩,⟨Z597,Z1773,Z2647,Z3906⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),Z2856,(R (R Z3983 u20 20) u93 93)⟩⟩,⟨⟨⟨Z159,Z4096,Z159,Z159⟩,Z1212,Z2276,(R Z3205 u128 128)⟩,⟨Z479,Z1572,Z2434,Z3551⟩,⟨(R u30 Z668 30),(R (R Z1844 u44 44) u164 164),(R (R Z2697 u114 114) u124 124),Z3924⟩,⟨Z806,Z2052,(R Z2910 u128 128),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z293,Z4116,Z293,Z293⟩,(R (R Z1282 u90 90) u93 93),Z2335,Z3256⟩,⟨Z515,Z1614,(R Z2482 u128 128),Z3670⟩,⟨(R u7 Z714 7),(R u101 Z1890 101),(R u50 Z2765 50),Z3945⟩,⟨Z1001,Z2086,(R u121 Z2937 121),Z4037⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4138,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1425,Z2367,Z3325⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u50 (R u18 Z2554 18) 50),Z3821⟩,⟨Z759,(R u101 Z1932 101),Z2811,(R Z3964 u93 93)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2167,(R u57 Z3010 57),(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),Z2254,(R u57 Z3118 57)⟩,⟨Z386,Z1557,Z2409,Z3469⟩,⟨(R Z621 u5 5),Z1799,(R u60 Z2652 60),Z3910⟩,⟨Z791,Z2022,Z2863,(R Z3987 u20 20)⟩⟩,⟨⟨⟨Z181,Z4102,Z181,Z181⟩,Z1219,(R Z2299 u173 173),(R Z3209 u94 94)⟩,⟨(R Z490 u90 90),Z1585,Z2444,Z3604⟩,⟨Z689,Z1861,(R u37 Z2712 37),Z3930⟩,⟨Z917,Z2056,(R u57 Z2921 57),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4122,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2342,(R Z3260 u128 128)⟩,⟨Z525,Z1638,(R Z2486 u128 128),Z3703⟩,⟨(R u7 Z725 7),(R u101 Z1896 101),Z2783,Z3949⟩,⟨(R Z1017 u82 82),(R u121 Z2102 121),(R u121 Z2941 121),Z4042⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4143,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1443 u90 90) u124 124),Z2371,Z3352⟩,⟨Z573,Z1712,Z2594,Z3854⟩,⟨Z768,(R u101 Z1936 101),Z2824,Z3968⟩,⟨(R Z1126 u94 94),Z2188,(R u57 Z3014 57),(R Z4061 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4067,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1137 7),Z2201,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1473 u25 25) u157 157),Z2377,Z3385⟩,⟨Z587,(R Z1734 u2 2),Z2639,Z3897⟩,⟨Z775,Z1957,Z2837,Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2264,(R u121 Z3137 121)⟩,⟨(R u65 Z418 65),Z1563,Z2418,Z3505⟩,⟨Z632,Z1819,(R u60 Z2664 60),Z3916⟩,⟨Z798,Z2030,(R (R Z2885 u64 64) u184 184),(R Z3992 u20 20)⟩⟩,⟨⟨⟨Z186,Z4107,Z186,Z186⟩,Z1224,(R u101 Z2317 101),Z3231⟩,⟨Z496,Z1598,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z702 u94 94),Z1867,(R u101 Z2736 101),Z3937⟩,⟨Z947,Z2064,(R u121 Z2930 121),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4129,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1385,Z2356,Z3318⟩,⟨Z538,(R Z1657 u128 128),(R u57 Z2499 57),Z3746⟩,⟨(R u71 Z742 71),Z1905,Z2799,Z3955⟩,⟨(R Z1022 u82 82),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2978 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1146 7),Z2219,Z3105⟩,⟨⟨(R u71 Z362 71),Z4161,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1510 30),Z2388,Z3424⟩,⟨Z594,(R Z1761 u114 114),Z2644,(R Z3901 u22 22)⟩,⟨Z779,(R u37 (R u7 Z1973 7) 37),Z2847,Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1205 u20 20) u22 22),(R Z2273 u124 124),(R u30 Z3178 30)⟩,⟨Z470,Z1568,Z2427,Z3524⟩,⟨Z652,(R (R Z1839 u44 44) u164 164),Z2692,Z3921⟩,⟨Z802,Z2048,(R Z2906 u128 128),(R Z3998 u20 20)⟩⟩,⟨⟨⟨Z285,Z4113,Z285,Z285⟩,Z1228,Z2330,(R (R Z3235 u64 64) u191 191)⟩,⟨Z505,Z1606,Z2466,Z3663⟩,⟨(R u7 Z707 7),(R u37 Z1876 37),(R u50 Z2754 50),(R Z3941 u22 22)⟩,⟨Z958,(R u57 Z2076 57),(R u121 Z2934 121),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4133,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1391,Z2362,Z3322⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),(R u50 (R u18 Z2545 18) 50),Z3756⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),Z2807,(R Z3960 u20 20)⟩,⟨Z1050,Z2164,(R u60 (R u57 Z3001 57) 60),(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4077,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1163 71),Z2250,(R u57 Z3112 57)⟩,⟨(R u71 Z368 71),(R u30 (R u26 Z1519 26) 30),Z2401,Z3445⟩,⟨Z598,Z1787,(R u50 Z2648 50),(R Z3907 u93 93)⟩,⟨Z787,(R u101 (R u71 Z1999 71) 101),Z2858,(R Z3984 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z4099,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,Z1213,(R u37 Z2278 37),(R (R Z3206 u94 94) u128 128)⟩,⟨Z481,Z1577,Z2435,Z3598⟩,⟨(R (R Z674 u10 10) u142 142),Z1848,(R (R Z2699 u114 114) u124 124),Z3925⟩,⟨Z808,Z2053,(R Z2911 u128 128),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4117,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1341,Z2336,Z3257⟩,⟨Z519,(R u30 Z1620 30),Z2483,Z3689⟩,⟨(R u7 Z716 7),(R u101 Z1891 101),Z2767,Z3946⟩,⟨Z1004,(R u121 Z2093 121),(R u121 Z2938 121),Z4038⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4139,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1426,Z2368,Z3327⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u50 (R u18 Z2557 18) 50),Z3823⟩,⟨Z762,(R u101 Z1933 101),Z2813,Z3965⟩,⟨Z1118,Z2168,(R u57 Z3011 57),(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1171 71),Z2256,(R u57 Z3123 57)⟩,⟨(R u1 Z398 1),Z1558,Z2411,Z3470⟩,⟨(R Z623 u5 5),Z1813,Z2653,Z3912⟩,⟨Z794,Z2025,Z2869,(R Z3988 u20 20)⟩⟩,⟨⟨⟨Z182,Z4103,Z182,Z182⟩,Z1220,(R u101 Z2304 101),(R (R Z3210 u94 94) u128 128)⟩,⟨(R Z491 u90 90),Z1586,Z2450,Z3610⟩,⟨Z693,Z1862,(R u37 Z2714 37),Z3931⟩,⟨Z935,Z2057,(R u57 Z2923 57),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4123,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2343,(R Z3261 u128 128)⟩,⟨Z526,(R Z1653 u94 94),(R Z2487 u128 128),Z3706⟩,⟨(R Z728 u143 143),(R u101 Z1898 101),Z2788,Z3950⟩,⟨(R Z1018 u82 82),(R u121 Z2106 121),(R u121 Z2942 121),Z4043⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4145,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1444 u90 90) u124 124),Z2372,Z3355⟩,⟨Z574,Z1723,Z2613,Z3866⟩,⟨Z769,(R u101 Z1937 101),Z2829,Z3969⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z2191 u44 44) u171 171),(R u57 Z3015 57),(R Z4063 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289809 ok2289809)
