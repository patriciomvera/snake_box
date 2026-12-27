import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2470949 : Store4 := (node (node (node (node (node (lf 286739) (lf 15503515811) (lf 1925339) (lf 2056419)) (node (lf 1433735) (lf 11879702701) (lf 15101272265) (lf 3244301)) (node (lf 396334361072549896) (lf 12953526455) (lf 9445746397716005191888) (lf 12080701492)) (node (lf 87045020344130017658339344) (lf 106115691389105) (lf 8255283307) (lf 126456051843126))) (node (node (lf 4630683653) (lf 1044936280432214152) (lf 15906480269) (lf 2023607)) (node (lf 10805715081) (lf 1466419) (lf 16846119067) (lf 3326235)) (node (lf 10671579283) (lf 1126004373065187482) (lf 15504007331) (lf 13087473688)) (node (lf 123708011454617) (lf 55530505183301) (lf 15906726117) (lf 17047249022))) (node (node (lf 1188989885118226436) (lf 95119232770189) (lf 15101206733) (lf 884828)) (node (lf 97866870866067) (lf 29140480991253) (lf 1826911) (lf 3227973)) (node (lf 990895282853224588) (lf 35738356211759) (lf 1062977070777794724) (lf 123155772080156)) (node (lf 15235113123) (lf 8486430125394151096454) (lf 17114718439) (lf 126458870415456))) (node (node (lf 112711552868493) (lf 11879702695) (lf 14564253847) (lf 17249067233)) (node (lf 100615582834835) (lf 279253416822489110) (lf 53332690051153) (lf 3211615)) (node (lf 14966579351) (lf 140200686117039) (lf 7047274597) (lf 105565196386356)) (node (lf 12148121765) (lf 8560262142083443769480) (lf 1153052362330144976) (lf 12148121765)))) (node (node (node (lf 1335429) (lf 127005338427555) (lf 7315529805) (lf 2023543)) (node (lf 1187857) (lf 1450159) (lf 14564270233) (lf 3260687)) (node (lf 828750302635278472) (lf 106115288703129) (lf 9445746397715736690848) (lf 13422878792)) (node (lf 123705863954589) (lf 141300197695649) (lf 16846282987) (lf 12885549120))) (node (node (lf 13221568645) (lf 129204227498147) (lf 647239) (lf 1007707)) (node (lf 14027071633) (lf 3691405347) (lf 6241869853) (lf 3211559)) (node (lf 1286173) (lf 12953559221) (lf 59930162520101) (lf 123155503644696)) (node (lf 8265006124671624773776) (lf 125907840344261) (lf 15906676909) (lf 125357748158536))) (node (node (lf 13490004101) (lf 6936768500368374268044) (lf 14027399313) (lf 572024230805094462)) (node (lf 15944596496389) (lf 3557064724) (lf 12913288357382577569822) (lf 3162443)) (node (lf 2080595991) (lf 69823350956063) (lf 4353900032388126785574) (lf 98967589650476)) (node (lf 55528357404707) (lf 3837319124235667931144) (lf 140203773485231) (lf 139653412798566))) (node (node (lf 918828891648401540) (lf 12819226795) (lf 122060287819926) (lf 141304291655872)) (node (lf 12282175639) (lf 531458844581478422) (lf 436900847076114464) (lf 3178861)) (node (lf 35736342749213) (lf 17114325175) (lf 128108608659657) (lf 13893009460)) (node (lf 15369412773) (lf 745551) (lf 1153052362061512880) (lf 15369412773)))) (node (node (node (lf 1335443) (lf 15637880999) (lf 14027432133) (lf 8523800679)) (node (lf 5435957257) (lf 1450157) (lf 6241869907) (lf 3195157)) (node (lf 7969822190145161576584) (lf 16845889725) (lf 7181475939) (lf 15301927012)) (node (lf 88521223381137) (lf 9445602264933595545760) (lf 9224444023324234498218) (lf 126456722931776))) (node (node (lf 882795696314450053) (lf 15771984035) (lf 1695943) (lf 2089211)) (node (lf 1543675923) (lf 12148170915) (lf 12839366271999406604316) (lf 3178801)) (node (lf 414348759850500108) (lf 12685058205) (lf 486445941139456036) (lf 94568469331996)) (node (lf 6644080675) (lf 15369609413) (lf 1957999) (lf 15034081376))) (node (node (lf 13490135177) (lf 8707709976289488437388) (lf 14832836805) (lf 141304358756543)) (node (lf 10182728842672787832836) (lf 101167217918116) (lf 17114603743) (lf 3293515)) (node (lf 3468267126628559306774) (lf 11732696719070564040734) (lf 131407143297191) (lf 109962706092076)) (node (lf 55528357404677) (lf 119310502125765) (lf 16040960209) (lf 55528357404677))) (node (node (lf 647199) (lf 16040583343) (lf 1777753) (lf 3227907)) (node (lf 1253401) (lf 9076653869361651925158) (lf 141302345490653) (lf 3285391)) (node (lf 35736342732825) (lf 140200551833759) (lf 15638257865) (lf 139650057355316)) (node (lf 125905692565637) (lf 1695949) (lf 974899) (lf 125905692565637)))) (node (node (node (lf 1409359877) (lf 1044936280432230564) (lf 15906480325) (lf 2089207)) (node (lf 2951695242168969035784) (lf 12953460881) (lf 14967087323) (lf 3227927)) (node (lf 120407194837147) (lf 12013887643) (lf 15504023779) (lf 94568200896536)) (node (lf 123705863938193) (lf 1614019) (lf 7315693645) (lf 1695939))) (node (node (lf 1630343) (lf 59926672416805) (lf 53331750395977) (lf 8188166236)) (node (lf 5570224147) (lf 12282388627) (lf 15101305037) (lf 3244351)) (node (lf 846764701413228684) (lf 106115557073053) (lf 1062977070778040516) (lf 13087506460)) (node (lf 11476967587) (lf 1630279) (lf 13503584176538449985582) (lf 15436734566))) (node (node (lf 86321394720901) (lf 7449485359) (lf 1802436) (lf 9445881521099733975230)) (node (lf 30238650343447) (lf 34638307680295) (lf 140202699612319) (lf 3277139)) (node (lf 14966595743) (lf 17114341567) (lf 9076843046387410583718) (lf 125355869110316)) (node (lf 12148056227) (lf 128107668906181) (lf 17248919785) (lf 12148056227))) (node (node (lf 1302673) (lf 35737416605713) (lf 5973286937) (lf 3326211)) (node (lf 48930482233365) (lf 9076653868811560468630) (lf 123710025179297) (lf 3219847)) (node (lf 35736342700049) (lf 4362584112) (lf 1908937) (lf 12214460470)) (node (lf 56628540203047) (lf 1794255) (lf 549504032302579762) (lf 56628540203047))))) (node (node (node (node (lf 141839281831940) (lf 12282355879) (lf 1053962173398220994) (lf 2056371)) (node (lf 1695903) (lf 106114751783085) (lf 14564270233) (lf 3162383)) (node (lf 396334361072533512) (lf 106115288719513) (lf 8302034753247350751392) (lf 12214919222)) (node (lf 87046200935750735069642768) (lf 141300197744825) (lf 16040960235) (lf 139650191573046))) (node (node (lf 4630814725) (lf 1342130966160048171) (lf 8707854109071898083468) (lf 2056315)) (node (lf 11879456905) (lf 3691421747) (lf 1126021967399051418) (lf 3178785)) (node (lf 14698143899) (lf 1126004373065121946) (lf 15772442787) (lf 109961363914776)) (node (lf 123708011454609) (lf 55530236715013) (lf 15906726061) (lf 13422420040))) (node (node (lf 9731907717) (lf 130303739125925) (lf 123709085556881) (lf 2089087)) (node (lf 15944596496403) (lf 3557179428) (lf 69825498701915) (lf 3211591)) (node (lf 2214846487) (lf 35738356211743) (lf 1892455) (lf 125354795368476)) (node (lf 8338730055520019054755) (lf 1646665) (lf 16040911023) (lf 139653010145376))) (node (node (lf 95118293049477) (lf 12819243183) (lf 16577667223) (lf 17249067201)) (node (lf 10268893331) (lf 531458844581576742) (lf 53332690051105) (lf 3277151)) (node (lf 14966841503) (lf 140200686117023) (lf 7047274569) (lf 13087703092)) (node (lf 11611185285) (lf 8560262142083443753096) (lf 1153052362330144944) (lf 11611185285)))) (node (node (node (lf 1597573) (lf 127005875298467) (lf 5436448781) (lf 1040503)) (node (lf 3288473613) (lf 12953460911) (lf 123709622395033) (lf 3293455)) (node (lf 972865490711134344) (lf 12416622745) (lf 9445746396616225063072) (lf 1105999)) (node (lf 106113677910169) (lf 141300197630113) (lf 16040943787) (lf 13893107776))) (node (node (lf 11074117765) (lf 15772000427) (lf 778319) (lf 8523833435)) (node (lf 14027202705) (lf 3691405331) (lf 6510321741) (lf 3227943)) (node (lf 51129505521685) (lf 12953559213) (lf 59930430971941) (lf 125354526933016)) (node (lf 8265006124671624741008) (lf 112713432342661) (lf 15906480301) (lf 126457259802696))) (node (node (lf 10268844169) (lf 8707709976289488486564) (lf 15101206673) (lf 572024230804963390)) (node (lf 29139004497941) (lf 103916265447589) (lf 15101321435) (lf 3195211)) (node (lf 6375596059) (lf 69823216672815) (lf 4353927053985891008550) (lf 100067101294636)) (node (lf 55528894275619) (lf 3837319128084159971336) (lf 140203773452463) (lf 55528894275619))) (node (node (lf 253969) (lf 16040452267) (lf 135254830153878) (lf 3162371)) (node (lf 12282159251) (lf 101717107957927) (lf 436900846807679008) (lf 3244397)) (node (lf 35736342749209) (lf 17114325167) (lf 15638257893) (lf 123157382692916)) (node (lf 15369281669) (lf 876623) (lf 1153051262549885104) (lf 15369281669)))) (node (node (node (lf 1597587) (lf 15637880997) (lf 14832771277) (lf 8523800631)) (node (lf 3288604689) (lf 106114751766673) (lf 8255152219) (lf 3227925)) (node (lf 972878685320454280) (lf 16845873323) (lf 6778806307) (lf 15436144742)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 1941613) (lf 139650862661696))) (node (node (lf 1122439) (lf 1053937981860438178) (lf 1827023) (lf 2056427)) (node (lf 1812111379) (lf 12148170899) (lf 15101305051) (lf 3244337)) (node (lf 414348759850450956) (lf 12684992669) (lf 468429893160960036) (lf 98966515908636)) (node (lf 3422871587) (lf 13758931077) (lf 69826438324327) (lf 15301640271))) (node (node (lf 7379382255801213173892) (lf 1433647) (lf 14765719748) (lf 140204578824415)) (node (lf 10182836931262867980292) (lf 103366241173668) (lf 15101321375) (lf 3342667)) (node (lf 10805829787) (lf 12953575607) (lf 9076870068535266394310) (lf 11543371820)) (node (lf 55528894275589) (lf 110514274869385) (lf 17248936169) (lf 55528894275589))) (node (node (lf 647215) (lf 8781505959783715651750) (lf 6510288969) (lf 3252619)) (node (lf 18143619768341) (lf 9076653869361651925142) (lf 123710025212065) (lf 3309935)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 15638241481) (lf 105565330604086)) (node (lf 125906229436549) (lf 1679555) (lf 1007715) (lf 125906229436549)))) (node (node (node (lf 2483101701) (lf 1044931881714614408) (lf 13758931085) (lf 17114783927)) (node (lf 9731940489) (lf 1581233) (lf 16846135515) (lf 3326231)) (node (lf 10537361555) (lf 16845725851) (lf 15772459235) (lf 98966247473176)) (node (lf 123708011454621) (lf 1630403) (lf 7315693613) (lf 15033983072))) (node (node (lf 1122313) (lf 97318390292645) (lf 53331750363153) (lf 999532)) (node (lf 10403111059) (lf 1466531) (lf 15101304989) (lf 3277119)) (node (lf 990895282853224602) (lf 103915996946589) (lf 1062977070778040484) (lf 109961632350236)) (node (lf 15235063971) (lf 179225630408775) (lf 16040943847) (lf 17046683727))) (node (node (lf 95117487743109) (lf 4228243495) (lf 14765719748) (lf 9445881521099197104318)) (node (lf 1252017190694215698) (lf 34638307680279) (lf 17114587295) (lf 3178845)) (node (lf 10671579287) (lf 106115691372719) (lf 9076870068535266164902) (lf 126455380754476)) (node (lf 15369281699) (lf 128106595131529) (lf 15906709713) (lf 15369281699))) (node (node (lf 1433745) (lf 1369129474381430828) (lf 1843417) (lf 3350935)) (node (lf 144128933447761928) (lf 106115288719541) (lf 123709890896033) (lf 10201653272)) (node (lf 53328528744465) (lf 4362584096) (lf 1925227) (lf 13893025846)) (node (lf 1324087980348203042) (lf 1925327) (lf 2056439) (lf 1324087980348203042))))) (node (node (node (node (lf 1106053) (lf 15503581351) (lf 1679437) (lf 1859763)) (node (lf 1695919) (lf 11879702701) (lf 15101272265) (lf 3211535)) (node (lf 101715094462601) (lf 12416639129) (lf 9445746397716005191840) (lf 12886007872)) (node (lf 88521357631641) (lf 141300197744801) (lf 15906726059) (lf 13087801408))) (node (node (lf 9463472261) (lf 11745468587) (lf 1695823) (lf 1040507)) (node (lf 14026940553) (lf 3557187619) (lf 1810525) (lf 3178789)) (node (lf 14698111123) (lf 1126003272882405530) (lf 8634112179769926238370) (lf 10201194520)) (node (lf 7084274890716363292816) (lf 1459208065542299652) (lf 130307900350637) (lf 13893173320))) (node (node (lf 10268778629) (lf 130304812884139) (lf 14027432081) (lf 69826438225983)) (node (lf 29138736029715) (lf 3557179412) (lf 69825498701855) (lf 3227975)) (node (lf 4228128799) (lf 69823350956087) (lf 4353927054535982596166) (lf 126454307012636)) (node (lf 1351717) (lf 44535120453701) (lf 17114718383) (lf 126459138850916))) (node (node (lf 112711552966797) (lf 16040468655) (lf 14966907031) (lf 141304358772929)) (node (lf 100615985504407) (lf 531458844581576726) (lf 436900847076180048) (lf 3318163)) (node (lf 8191210140627843104918) (lf 12819292335) (lf 7047258185) (lf 109963242962996)) (node (lf 15369347237) (lf 647245) (lf 1071986469257216176) (lf 15369347237)))) (node (node (node (lf 1204359) (lf 8486322024707295297670) (lf 6241755205) (lf 974951)) (node (lf 2214731785) (lf 12953460909) (lf 1794139) (lf 3326223)) (node (lf 972878685320454294) (lf 12953526425) (lf 1859683) (lf 1695879)) (node (lf 123705863954585) (lf 7121298999747529801888) (lf 15772442795) (lf 123158187999296))) (node (node (lf 13221601413) (lf 11745452195) (lf 909391) (lf 17114816747)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 6510321693) (lf 3326247)) (node (lf 144131132739452940) (lf 12953559197) (lf 59930162274341) (lf 126454038577176)) (node (lf 1335331) (lf 15369576645) (lf 130307497500845) (lf 139651399532616))) (node (node (lf 110511187435657) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 141304358985967)) (node (lf 29138736029701) (lf 846777897163571364) (lf 140202833862875) (lf 3244363)) (node (lf 4228112407) (lf 69823216672799) (lf 131407143526599) (lf 105564659515436)) (node (lf 29140078338053) (lf 3837319128084159954952) (lf 9372022478413690945710) (lf 29140078338053))) (node (node (lf 647185) (lf 12819226791) (lf 135254427353238) (lf 3187075)) (node (lf 12282224791) (lf 105015642742935) (lf 436899747296051232) (lf 3211631)) (node (lf 53328528793625) (lf 17114325151) (lf 15638257865) (lf 125356405981236)) (node (lf 99517413499013) (lf 876635) (lf 1007735) (lf 99517413499013)))) (node (node (node (lf 1597603) (lf 15637880969) (lf 15906513101) (lf 7986798647)) (node (lf 5436088337) (lf 12953460909) (lf 6376087635) (lf 3277077)) (node (lf 1270064574955216914) (lf 12819194011) (lf 7181492323) (lf 17046757502)) (node (lf 123705863938201) (lf 9445602264933327044768) (lf 7315742821) (lf 13423370312))) (node (node (lf 1237127) (lf 1417261) (lf 1958095) (lf 2056411)) (node (lf 3422724115) (lf 1499315) (lf 123709890977949) (lf 3309873)) (node (lf 88521223397517) (lf 106115557138605) (lf 486445941139210276) (lf 100066027552796)) (node (lf 3615787041520735256611) (lf 15369543813) (lf 69826438291503) (lf 15302516836))) (node (node (lf 9887797121270329483268) (lf 3288719399) (lf 1802456) (lf 9445881521099734106334)) (node (lf 1237015) (lf 103366442524836) (lf 140202833862815) (lf 3178833)) (node (lf 10805829783) (lf 12953575599) (lf 9076870068535266394278) (lf 13892943916)) (node (lf 10773348923200854310916) (lf 119311039013063) (lf 17248936145) (lf 10773348923200854310916))) (node (node (lf 1216014783430770704) (lf 1450033) (lf 53332287234073) (lf 3260675)) (node (lf 48930482233367) (lf 9076626847213796245654) (lf 123710025179345) (lf 3252619)) (node (lf 35736342732817) (lf 1581121) (lf 1908965) (lf 13087719478)) (node (lf 1368103) (lf 1794253) (lf 1007667) (lf 1368103)))) (node (node (node (lf 4630585349) (lf 1044936279761125512) (lf 15906611405) (lf 2023655)) (node (lf 10805715085) (lf 1450129) (lf 14832853147) (lf 3195163)) (node (lf 120407060603027) (lf 855787295240175770) (lf 15369789603) (lf 100065759117336)) (node (lf 106113677861009) (lf 1859779) (lf 7315497005) (lf 15302418532))) (node (node (lf 40133852209157) (lf 130304007577771) (lf 12396576851988690042896) (lf 999516)) (node (lf 12013723795) (lf 1466515) (lf 14832738461) (lf 3350935)) (node (lf 8117414157133615939724) (lf 864795044384964764) (lf 1044961022799544484) (lf 10469629980)) (node (lf 11476983971) (lf 179227241070663) (lf 17114718443) (lf 17047347326))) (node (node (lf 95118293082253) (lf 7449468967) (lf 14967054535) (lf 9445881518900173848766)) (node (lf 1252030385236402194) (lf 30239992635415) (lf 9371954918371161129118) (lf 3244381)) (node (lf 12819095707) (lf 106115691372703) (lf 9076870067985174806694) (lf 139649520484396)) (node (lf 99517413499043) (lf 8560262142083443769540) (lf 17248919729) (lf 99517413499043))) (node (node (lf 1695889) (lf 1369121227842879504) (lf 1777865) (lf 3178761)) (node (lf 396334361072549908) (lf 12416639157) (lf 141302345474209) (lf 10470088732)) (node (lf 53330676293657) (lf 35738289045536) (lf 7449976939) (lf 123157516910646)) (node (lf 1324114368627269666) (lf 1794243) (lf 2023651) (lf 1324114368627269666))))) (node (node (node (node (lf 1204357) (lf 15503646887) (lf 6241787981) (lf 137455464104114)) (node (lf 927837191354318982) (lf 12953460911) (lf 15101272217) (lf 3244303)) (node (lf 119309428007049) (lf 12953526453) (lf 9445746397716005126304) (lf 1597575)) (node (lf 106113677910173) (lf 106115557171377) (lf 16040943843) (lf 109964048269376))) (node (node (lf 11074084997) (lf 11611234467) (lf 663631) (lf 1007723)) (node (lf 11879587985) (lf 3557187603) (lf 6510321755) (lf 3195173)) (node (lf 981871590655615122) (lf 1126004372394033306) (lf 1876069) (lf 13892780056)) (node (lf 8264866511433774596240) (lf 13758963909) (lf 15906676941) (lf 123158724870216))) (node (node (lf 110511187370117) (lf 130303739076749) (lf 15101206729) (lf 572024230805094494)) (node (lf 29139004465171) (lf 29140413874196) (lf 12913153249393756454942) (lf 3342663)) (node (lf 6375612447) (lf 69823350956079) (lf 4353927054535982596134) (lf 139648446742556)) (node (lf 29140078338083) (lf 3837319128084159971396) (lf 140203773485287) (lf 139653278580836))) (node (node (lf 918820095555379332) (lf 11745452199) (lf 135254830153926) (lf 17248821441)) (node (lf 10671562903) (lf 531454995955236886) (lf 436900847076180000) (lf 3342687)) (node (lf 1318945) (lf 12819292319) (lf 15638257893) (lf 12080242740)) (node (lf 12148056197) (lf 745549) (lf 1153052362329948336) (lf 12148056197)))) (node (node (node (lf 1335431) (lf 12416589991) (lf 7315628109) (lf 974903)) (node (lf 3288473609) (lf 11879686289) (lf 6376104027) (lf 3178773)) (node (lf 972878684850667656) (lf 864792845495992472) (lf 6913040483) (lf 15033491552)) (node (lf 123708011454623) (lf 9445602264933595545776) (lf 16846250155) (lf 125357211287616))) (node (node (lf 13221798021) (lf 15772016811) (lf 1712335) (lf 17114816731)) (node (lf 1204243) (lf 1482931) (lf 6241755165) (lf 3195179)) (node (lf 414348759850500116) (lf 12685058221) (lf 486445941139456068) (lf 139648178307096)) (node (lf 2617548835) (lf 13490495621) (lf 1067481769849749676) (lf 15033172047))) (node (node (lf 13490069641) (lf 8707709976289488486540) (lf 185823505571858) (lf 141304358887647)) (node (lf 29139004465157) (lf 103366442524850) (lf 123710025195679) (lf 3260747)) (node (lf 6375858207) (lf 11732417495893667069982) (lf 127008828350631) (lf 13087637548)) (node (lf 55528894341157) (lf 114912455614661) (lf 17248936173) (lf 55528894341157))) (node (node (lf 385055) (lf 16040452263) (lf 135254830006422) (lf 3195139)) (node (lf 6715326495144419672198) (lf 7010591510958326464662) (lf 123710025212113) (lf 3244399)) (node (lf 53330676293663) (lf 140200551833775) (lf 1908967) (lf 126455917625396)) (node (lf 125906229502117) (lf 1486246157188972620) (lf 974947) (lf 125906229502117)))) (node (node (node (lf 873787397950718084) (lf 828759099600830600) (lf 14832738501) (lf 17114783975)) (node (lf 5436219409) (lf 11879686289) (lf 8255168603) (lf 3211543)) (node (lf 10671595675) (lf 16845889691) (lf 6913024035) (lf 85772107743256)) (node (lf 106113677893777) (lf 9445602263833815416992) (lf 7315742765) (lf 1597519))) (node (node (lf 1368199) (lf 26941055082509) (lf 1712209) (lf 8255283293)) (node (lf 5570207763) (lf 12282388643) (lf 14832853149) (lf 3326257)) (node (lf 121506840682651) (lf 106115557138589) (lf 130307497681093) (lf 105563585773596)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 13503516619794991923246) (lf 15435874383))) (node (node (lf 9887797121271134789636) (lf 4228259887) (lf 1769668) (lf 9445881521099734106302)) (node (lf 30238247673875) (lf 1499191) (lf 17114587355) (lf 3227987)) (node (lf 12819112095) (lf 12953575583) (lf 8781695141208057757862) (lf 123156845821996)) (node (lf 11611185315) (lf 119311039013061) (lf 16040730801) (lf 11611185315))) (node (node (lf 1187975) (lf 35737416622125) (lf 6510288921) (lf 3285391)) (node (lf 18143619751945) (lf 9076653869361651826838) (lf 141302345490649) (lf 3187075)) (node (lf 53330676293661) (lf 35738356162593) (lf 15638241481) (lf 109963377180726)) (node (lf 56628540137507) (lf 1925325) (lf 811059) (lf 56628540137507)))) (node (node (node (lf 2483200005) (lf 1044936280432230536) (lf 14832738445) (lf 16577781943)) (node (lf 14026940557) (lf 12953460881) (lf 14967070875) (lf 3277083)) (node (lf 14698127515) (lf 1126004373065187498) (lf 15772475619) (lf 105563317338136)) (node (lf 123705863905425) (lf 1613893) (lf 13429720636300764741676) (lf 15436636262))) (node (node (lf 40133852274697) (lf 103915460059301) (lf 14027432137) (lf 8188166236)) (node (lf 12013756563) (lf 1482805) (lf 1008927827197264028) (lf 3178821)) (node (lf 990895282651873420) (lf 1564735) (lf 1062975421309026468) (lf 13892812828)) (node (lf 12013854883) (lf 15503794375) (lf 16040943791) (lf 125359358771296))) (node (node (lf 112710479126669) (lf 7449600047) (lf 14967054487) (lf 9408965512754617893054)) (node (lf 87421443301523) (lf 34638307581975) (lf 1843297) (lf 3277149)) (node (lf 14966579355) (lf 140200686117047) (lf 1908841) (lf 100067638165556)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 15638077617) (lf 125906229436579))) (node (node (lf 1302663) (lf 11215908654132681342992) (lf 1777817) (lf 3178765)) (node (lf 396330512580509704) (lf 101717107974297) (lf 141302345441441) (lf 11543830572)) (node (lf 53330676293649) (lf 4362469408) (lf 7315742819) (lf 125356540198966)) (node (lf 12282290339) (lf 1925315) (lf 2023603) (lf 12282290339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5a3e5c3ad08a5 0x62404343ff87fe 0xc5412747cd8332 0x1bdc35847cf8666) (w 0x1f4603a827d0d06 0x19e6001867b0cf1 0x87c11081b70419 0x1f562c9863a8fa7)) (q (w 0xfbc33886f50d99 0x35417247d78006 0x1f6e15182c48fb3 0x19c600186730ce1) (w 0x1d433786f90d09 0x6ec29246738006 0x88405285ea8fbb 0xdea3efc575053a))) (q (q (w 0x112c28347e182ee 0x1f960be837a8fc7 0x1f4a3f3c5a90a75 0xd8c14d80870096) (w 0x68c04347d3861a 0x129422a47e9831e 0x6f60de820c8fd7 0x2b23f6c1cf0585)) (q (w 0x71416147ef80ba 0x1fce25684e68fe3 0x19ee03a867b0d19 0x174128468d8d8e) (w 0x1fde052821a8feb 0x164c3fcc4a50c81 0x151c2fb82e68ff7 0xcc416947fd8c2a)))) (q (q (q (w 0x1a0c37b867c8fff 0xe52020c0750082 0x1f4a33ec29b0316 0x67c04347d386be) (w 0x17462e885069003 0xa5c128809f0bd5 0x5c41bf48038b52 0x56c05d80ee900b)) (q (w 0x14642b5855481df 0x202615982ce900f 0x115a405c4bb08a9 0x1be4365480d873e) (w 0x203e03a83ef0d0a 0x43a408c15f024d 0x15d43d448138912 0x205e2b9876c902b))) (q (q (w 0x20663c781a10f7d 0x14ca40dc4470a15 0xf8240ec50f0ac2 0xc343b0481f888e) (w 0x7843ac48218616 0x133e26784a29047 0x1d32357c6f90d5d 0x1a72412c2910536)) (q (w 0x1a7608a86970df2 0x11aa413c3bf0ab1 0x68408548298c32 0x20b60ec82cc9057) (w 0x87a417c287010d 0x21a418c2870406 0x98e131883382ae 0x21a17bc5ff05ed))))) (q (q (q (q (w 0x1084033483586ae 0xb8a210c2490496 0x20e630788378546 0x5c1cc839b07bd) (w 0xd7c30d86569077 0x20fe4128220907b 0x21060ff82b705e9 0x882421c3ad0a79)) (q (w 0xc82422c28d03c2 0x212617988478bf6 0x1894425c59b0c75 0xefc30e846c909b) (w 0x21463188326909f 0x214e0f082910441 0x140428581590349 0x215e1a2864890ab))) (q (q (w 0x5a42cc269010d 0x88242dc2bd0576 0x21a42ec29103ca 0xd4c179485f8406) (w 0x87c0db822090c3 0xd841b18086836f 0x21962cd864090c7 0x14ca433c36905e5)) (q (w 0x55c42c48698a1a 0x20d20abc321064a 0x89c192483586aa 0x134430c865890b3) (w 0xdac1b6808690d7 0x21be0f482d090db 0xfba438c365063d 0x147429d48738d96)))) (q (q (q (w 0x21de08d80c090eb 0x87a422c3071089 0x129422c487984da 0x21c6112887090f7) (w 0x21c08b83670641 0x17d431e487d90e2 0x171414485e890ff 0x17c42fa864a9103)) (q (w 0x57c24f84dc9107 0x2216312863a82bf 0x14c2443c6f90cdd 0x1b241f748898a1e) (w 0x112c284466d8cda 0xa7e14f882e9117 0x20be2e082070aa9 0x11e02383af07bd))) (q (q (w 0x22362d0851b0a71 0xde2447c289010d 0x6842854891868a 0x132c23348938cce) (w 0x16ec28f8552912b 0x7ac1da853c912f 0xeb42b4853c9133 0x1bdc34745698a32)) (q (w 0x1a3e00180d10cd6 0x1aee34486f10d75 0xe521a8c07506a2 0x226e0ce8299061a) (w 0xc8244ec49d024d 0x18ea44fc2b506a6 0xbd2450c5310be6 0x63440048a381d2)))))) (q (q (q (q (q (w 0x18fc2f985309003 0x229603282508c7f 0x19de1f786770d9d 0x15e42f546cf8dbe) (w 0x229e2b5853a8dbf 0x22a6074830505e5 0xbca455c60d0f91 0x3a423648ad81d2)) (q (w 0x22c60b8837a915f 0x1e0a366c6cd07dd 0x3ac17a48b38c1e 0x22de0bb837e916b) (w 0x30245cc20705e1 0x143c2a248bb81c6 0x1a163428074917b 0x22fe1498283010d))) (q (q (w 0x230606c80d70ce5 0xf7a461c2a30585 0x17ec17848c580a2 0x227e319889e918f) (w 0xbd4179826d1065 0xf2e21d83ca9067 0xb4a464c2a305cd 0x17a2465c2af065e)) (q (w 0x32c16248cd8b06 0x1b4e36983ee919f 0x18f2468c30705a9 0x148430348d3895a) (w 0x17042a948d58c2e 0x1bd436048d78c2e 0x1bdc33580028d83 0x236e312864a91b3)))) (q (q (q (w 0x70a46ec11b0275 0x89c12448df844e 0x162c11948e183ae 0x146428d85cc8b17) (w 0x239643f82c491c7 0x235a473c29b0729 0x189431e48d78a32 0x23ae2f882c491d3)) (q (w 0xb0a476c8c30ef9 0x172c2aa48ef90fe 0x129447748f1840a 0x10d421785e891df) (w 0x19742fd865a91e7 0xdbc1b880868cb7 0xe641cd83dc8cbb 0x135414f85e691eb))) (q (q (w 0x1cd247bc66509de 0xd6c04348f9865a 0x104c1ee435b86ba 0x182c45548fb882e) (w 0x23f624c84669157 0x17ac20e85830805 0x80c17848ff8bd2 0x240e2ba85409203)) (q (w 0xbcc17880e510bd 0x241625288e890bf 0x179a483c1c51185 0xe4a484c5bd0b46) (w 0x17042f4490b82ce 0xd641c9490d8ada 0x1d72488c32b121f 0x23d447f4913920a))))) (q (q (q (q (w 0x236c38a883491eb 0x11243f748ff867e 0x126c24e83208fdf 0x4e4031885a8937) (w 0x22ca24ec49d0936 0x180c18e485b8c16 0xc8e112831d8646 0x1d2344c6f10d11)) (q (w 0x1be435346bb8d76 0x22ce2e386568d4f 0x24562d481e50a81 0x1a8e34186f70d45) (w 0x1d20c0c0750302 0x162c32b46a38d46 0xc7419085ff0576 0xa2c331829f022e))) (q (q (w 0xa2e3188359065a 0x196a48bc5930bcd 0x17fc18f491986b2 0xcb4145890e9237) (w 0x24762d48540921f 0xc7a48fc5bd0cad 0xad4490c6330456 0xad419989209247)) (q (w 0x249e0748468924b 0x107e20e841f049d 0xbca494c6030cb1 0x44a495c62101da) (w 0x1be4376492d8096 0x1b2e1f785b70d96 0x1fba497c4c10c95 0x18cc18f47ef809a)))) (q (q (q (w 0x24ce113831e9263 0x24d614b8285010d 0x135428385d70cb5 0x111c24085008baf) (w 0x1ba42cf448189a2 0x1b261f786c90dee 0x75433586f70d49 0x189431c466b8006)) (q (w 0x24e62fb8530926f 0x98a49dc6010aa9 0x10c10b40a7814e 0x24f626088da84c7) (w 0x9ca337c66f0005 0x1aec1a74273840a 0x186c318865e8d77 0x24463318910927f))) (q (q (w 0x221e00188870d2d 0x2312344c68900e9 0xefc2a948c5877e 0x134428249418c3a) (w 0x251628785469287 0x251e1af86630729 0x57a077c03501dd 0x9ac2c5415f8866)) (q (w 0xf061cd83c08b17 0x14922e6c4350b99 0xe743ee4525873a 0xede1cc83b68fbb) (w 0x83226ec43309b9 0x99c0de420d806e 0x99e217844c837b 0x24fa029c03300a5))))))) (q (q (q (q (q (q (w 0x10d4471444d86d2 0x131e21584c691c7 0x16da264c42b0991 0x109c21e45b7885a) (w 0x16e621685b8887b 0x2172418c3011061 0xad4438485d8aea 0x22262b0888890e3)) (q (w 0x23c2023c489008d 0xa5448848f18c2e 0x19f6186867c9223 0x1b2a424c2b51091) (w 0xa5414546cb885a 0x21f615a887c8517 0x217a47ac8f311e9 0x2444487485f860a))) (q (q (w 0x23de21988f6921f 0xa24ec3fd0939 0x1a1c03a40038cea 0x1a0e34180748ceb) (w 0xfba03ac68b00e9 0x1b6422743ef8da2 0x113e36b844e8d0f 0x1a42341c6f70d05)) (q (w 0x1be4337468b8df2 0x1a4637c88728cdf 0x1a4a362c6f50d89 0x1bd434c46938dea) (w 0x1aae37a86aa8d33 0xa227c6f5089d 0x1b9403a40038de2 0xfbe37283ee80eb)))) (q (q (q (w 0x1a8234dc6bd0d35 0x1af435646a18d7a 0x1ade35e86b68d5b 0x5a1cec39d002d) (w 0xfcc00b43998732 0xe6e1cd801687e7 0x5a1fec3fd002d 0x1e6400b46bd8f2e)) (q (w 0x1b5e3ca80168da3 0x5a36cc74f002d 0x1e7400b46e58f42 0x1bd639c80168de3) (w 0x5a37bc79f002d 0x1e1400b46f98ec6 0x1d3e3ba80168e73 0x5a390c721002d))) (q (q (w 0x4c20140178f36 0x2e00584028027 0x100a00ac0150805 0x10a41dd44038e0e) (w 0xef621483bc8777 0xf02368c70d0da1 0xdc0de43c18862 0xe6e01c839a837b)) (q (w 0x100a35ec70b0d79 0x1c2436b44038e1a 0x1b6637f86d88daf 0x1bc2372c7150dc9) (w 0x1bf437a46f18e22 0x1bde38986f68deb 0x1ce237cc7010df1 0x1c0c3a746fd8e0a))))) (q (q (q (q (w 0x1c1e37d87208dff 0x21f200bc70f002d 0x198c48747218666 0x1276199849c8e73) (w 0x1bf23a7c3610fa5 0x1e2c113822b0026 0x1d8e3c5822b0016 0x1a94366859903a9)) (q (w 0x19a352c8d90ce2 0x1b440434775805a 0x11623c2c225044e 0x1e5e15d87958732) (w 0x156a3ccc12507f9 0xb922abc5570bfa 0xaec192479b8546 0x12bc31386cc8f3b))) (q (q (w 0x1e7e320863b0952 0x20d404381170639 0x37c09080c08f43 0xaf406040df857a) (w 0x19e428985f88243 0x130c36986770d0e 0x211e2ff88468fa7 0xcac14182930f41)) (q (w 0x48c25984ce8507 0x10c05644cf8c6a 0x21f6318831e90e7 0x243e31a87990641) (w 0x244620e841908b1 0x93c49fc41b08b1 0x19c24a4c911083e 0xff24a5c2a5054e)))) (q (q (q (w 0x21424a6c2bd0576 0x181a428c2b506d2 0x18741e0494f8a36 0x1c8a4a8c46908d6) (w 0x1e9a4a9c47708e6 0x25564a9872908f2 0x255e39784790f59 0x1c1a4acc6350945)) (q (w 0x1c724adc01708ee 0x1ec24aec77d08ee 0xc824afc7a508e6 0x12f408d80130c66) (w 0x4a24dc2bd0936 0x52490c2bd1242 0xe32498c2271262 0x140a4b0c28d061a))) (q (q (w 0x19ca328c50b0ca2 0xccc3fa49638d7a 0x112c33085ea92cb 0x25a63d7867292cf) (w 0x25ae199805d0491 0x171e30b85c70aa5 0x1a36214868d0779 0x1bd24b6c4c10cb1)) (q (w 0x1b624b7c0150026 0x1b9a4b8c013002a 0x2c37e46e78d42 0x1be24b9c0150026) (w 0x25d600a80130016 0x203a4b8c00b12e1 0x10e44bbc4c3098a 0x4c37f49798876)))))) (q (q (q (q (q (w 0x25ee3bd80150016 0x25f60be81710e81 0x25d24bfc1c505a1 0x19b436a49758ed2) (w 0xd2433a443d887a 0x2c4b7466d868e 0x25be3c589728dab 0x25ce216842b0c8d)) (q (w 0x51e0a281470c95 0x131a443c88701b9 0x10ac27544c78dc2 0xe743034981884e) (w 0xab417d82ce9307 0x261e0a680fc930b 0x26261a6834b0d09 0x16424c5c17d06fd))) (q (q (w 0x5ac1bd498d8b62 0x26460318030931f 0xa7a4c9c1790ce9 0x203a2ebc3930bae) (w 0x10ac27249958ea6 0x1b3c2584997884e 0x6c60d885f88d9f 0x26663df86610f8d)) (q (w 0x15524cdc17906fd 0x82e30f85210416 0x267636685130ce1 0x267e2de862d0ca9) (w 0x236a4d0c2590d95 0xa4c3fa49a3891e 0x26961df87a68feb 0x1f224d3c33f0cb5)))) (q (q (q (w 0xcec16949a991d2 0x26ae075884e8677 0x26b614a83390725 0x18941a286130c95) (w 0x26c62e48656935f 0x19841b4861b123d 0x134423349b38c66 0x26de30c8487136b)) (q (w 0x19ba4dcc3ad08ad 0xe624ddc2a90556 0x1b324dec2b70572 0x21824dfc3bb0d8a) (w 0xcbc1664861856a 0xb924e0c1e1055e 0x223a4e1c2a3068a 0x46c190488f853a))) (q (q (w 0xaec49949c5857a 0x271e0e982c69267 0xdea4e4c43f0845 0x27361a189cb82de) (w 0x23424e7c48908ad 0x14642ac49d183d2 0x2756204880e93a7 0x275e0cb8299072d)) (q (w 0x17324ecc17709d1 0x9962f585e104ca 0x191a4edc3af08ad 0x147c30349dd8c56) (w 0x27861d1894a93bf 0x14ba494c92905e5 0x17cc31c49e3873e 0x279e0b987f293cb))))) (q (q (q (q (w 0x27a6014802f0439 0x27ae1a38349101d 0x14ba4f6c5950d99 0x56449449e593ca) (w 0x24e4161492982aa 0x252c06282c49273 0x27be34286750cde 0xb0c4f8c0cd1295)) (q (w 0x32c16449f38592 0x27de2f9852e93eb 0x203a4fcc17f06fd 0xdfc4e6834102fe) (w 0x129c36649fb86f2 0x18f431d840f13fb 0x2806314863c93ff 0x14741064a03894e))) (q (q (w 0x71410c4a058a32 0x282650089fa940f 0x203a505c7eb0c79 0x167413e4a0d8956) (w 0x19043138629101e 0x283e34186b10c7a 0x284631385970c75 0x129c25586d304fa)) (q (w 0x19ec34186b1141e 0xb0a358c3410686 0xa442f14a0f835e 0x46608c84a29427) (w 0x236048808d09d5 0x185c32a81630cad 0x12ac4fd40918b82 0x16745044a15894e)))) (q (q (q (w 0x285431e86410c4e 0x198432a4a099422 0x27dc31d4a1589a2 0x235e2b388d693ef) (w 0x215a50bc47d08cd 0x61c04348578c4a 0x286e14888a49433 0x28762dd851f0aa9)) (q (w 0x25062dd851f1281 0x9f250cc1971431 0x72c3384a1f839e 0xb0c2fb85329443) (w 0x289606382c49447 0x72c0e9894b0cde 0x96412a8546944f 0x25c0a786749453))) (q (q (w 0x28ae12b84ed09ce 0x1afe46c86bf0749 0x236616185f50c75 0x27b2516c1cf0b36) (w 0x19c431d84a9095e 0x33c2fa82a510fe 0x27b616482c3018e 0x2392500c4a91401)) (q (w 0x1a92517c4ad0196 0x28c60e581d3018e 0x11fc2364a3391ca 0x267251ac0e90c42) (w 0xa8c3f645118a22 0x28de0e78938933b 0x165431d4a398b36 0x121440d4a3b8c4e)))))))) (q (q (q (q (q (q (q (w 0x28f630c846e9037 0x181a51fc4310866 0x70a520c62f0c32 0x156a136c26904da) (w 0x156e30e8571077e 0x1b52177c2f705dd 0xe6c2ac42f78e7e 0x1b5628c81eb03b6)) (q (w 0x234a39fc2b91169 0x28c10e48b58c4a 0xadc1cd40a38432 0xc4e18982509487) (w 0x2916266862f0cb1 0x291e066803d0205 0x882524c48908b5 0x160c2e64a4b809e))) (q (q (w 0x10d42198654949b 0x294615986fc949f 0xd84529c5c50cad 0xe541018a1894ab) (w 0x87a52bc35f05e2 0x8ca52cc033006e 0x1664369426984d2 0xf7a52dc67b0b2a)) (q (w 0x1adc3694a5d877e 0xcb450c838c94bf 0x298e19882ce94c3 0x1b92416c2b11059) (w 0x882532c1d903ce 0x29a60248a6783d6 0x18441a385b50c91 0x56c44f823294d7)))) (q (q (q (w 0xa3414c80870f42 0xbc410181ff14c2 0xad41a9832d05e6 0x87c027835a8f43) (w 0x19c244fca5905e2 0x81c17a4a6d838e 0x10c0f1822094df 0x9c10f4a71851e)) (q (w 0xacc1684a738432 0xd401b82f494eb 0x115420b83b694ef 0x278c22b4a7988ae) (w 0x12f425b800a93c7 0x22641da84590a36 0x1cd419c874a94f7 0x18c41b4865694fb))) (q (q (w 0x1054054826694ff 0x191a540c5e30bd2 0xe8c3eb4a838c4a 0x28ec4ff4a858742) (w 0xccc08d813e950f 0x10ec0bf84ec9513 0x2a36075846e9517 0x2a3e29082010aa9)) (q (w 0xe3c1c882871431 0xa6402182209523 0x80c1b282f09527 0x14c10e4a95856a) (w 0x24ac04340a38146 0x14c418492b86b6 0x9c10c4a9780f6 0x20c41018287152e))))) (q (q (q (q (w 0x2a66302892a952f 0x227a4e9c56b13a5 0x18142fe82070ae2 0x26fe26189be913f) (w 0x81c2b8889f104d 0xa641438a98904f 0x81c1df88270ab2 0x98a413c5710c3e)) (q (w 0xad4178426383c6 0x17f429d489f86a6 0xc941aa82328bfb 0x9a41924a99908e) (w 0x440038401121e 0x49a134c125057a 0xc840568423026e 0x9c11f823b0486))) (q (q (w 0x9e02d8007005e 0x1ef400a80130dc9 0xe8c0e985328477 0x12cc25c8014847f) (w 0x243e11583248a67 0x83254dc1e705a1 0x8ea130c22104c2 0x1b9211dc7bd0016)) (q (w 0x50409d80630236 0xe41e04a9d8666 0x1dd620d87748783 0x171a4b8c75512e1) (w 0x15b44a045c78a3e 0x2a363108a8c9283 0x1fd239fc6210e7d 0x146445347f58672)))) (q (q (q (w 0x2a7e31088ae914f 0x295250ac6191429 0x15dc5344a558cc6 0x98e147826294d3) (w 0x1e5a134c63504d1 0x16ac50d428f857a 0x24a61b889288f2f 0x1b5250dc301152d)) (q (w 0x29dc41946d58ad6 0x24c615d89309067 0x203a53bc73d101d 0xc043d04a978f76) (w 0x26fe21589be8f43 0x25da413c301104d 0x10ac4bc49778856 0x2a662ff8a9892f3))) (q (q (w 0x175a1e5c4750795 0x260451545d78cce 0x295e30d8a569457 0x155a3e9c42b0fa5) (w 0x9a2550c431086a 0x186c4944269801a 0x2a662fd8a989253 0x295a1e5c03f0795)) (q (w 0x12c0844a578602 0xeb44e74aa3861a 0x2a9608f8958939f 0x8ac2d185bb0b21) (w 0x2a9e08f813e8b77 0xc824e1c6131385 0x75c46f4aa98666 0x60a46fc2bb0a42)))))) (q (q (q (q (q (w 0x27c454341838d46 0x203a351c2c90586 0x221431e8599094e 0x19024f8c6251476) (w 0x372555c5990956 0x2ab608081030162 0x1660cb80590281 0xc82557c61914a9)) (q (w 0x922558c635023e 0x12dc4bd4ab3844a 0x168429d4ab5897a 0x1e76319879c956f) (w 0x1bfa55cc8e90f05 0x2aee4e2831f0462 0x8be41a822f0639 0x1dec39c89050f05))) (q (q (w 0x18b448f4abd8e06 0x2ae43168aae923f 0x1c0c3bd8abd1432 0x1bca557cab5094a) (w 0x97c3234ab980ea 0x18c1284abd8c96 0x2b062de865a957f 0xb422c4ac38cc6)) (q (w 0x1a45578141158b 0x502563caaf0282 0x2b1e5638aaf127e 0x86a564c1cf0591) (w 0x164c4424acb8aea 0x19243048606959b 0x164c28d85910b62 0x1894426863b0efe)))) (q (q (q (w 0x2b4619f88da959f 0xc5418b8acf12f5 0x2aea18bc33f023e 0x2aee08f897b0c66) (w 0x164381828f062e 0x4ec0a0805f155e 0x1665638aaf0e96 0x1dec02c87390f05)) (q (w 0x168c4bd40598e06 0x1f3c08f83178b56 0x1dec41a805d027a 0x16414a8aaf0e06) (w 0x2aee1478aba958f 0x50403280630276 0x2abc02c8ac70e06 0x4d418b824e80b3))) (q (q (w 0xc5e112831d023e 0x2aea563c3070ebd 0x1dfc22c83b1076a 0xb3a55dc703145a) (w 0x2aec3af8acf855e 0xa7c18b874b155e 0x1c0c3bd8a19030e 0x2aec5634ad380b2)) (q (w 0x286414f83170e96 0x2b4c0c387030ef6 0x178a55dcaaf00b2 0x295220ac5e9082a) (w 0x2b1409f4ad38c62 0x1dfa56ac9c50dfe 0x2b1c2af8a390aea 0x2b5431a897b082a))))) (q (q (q (q (w 0x8bc3a58aaf0712 0xc74116858b032e 0x2aec0c3829f062e 0x1c0c3bd80591432) (w 0xec40168068845f 0x4fc516877f08b2 0x2aec1178acf0ebe 0x286455783170e96)) (q (w 0x1c0c0c3829f032e 0x1162117c0590ef6 0x20d41174317876a 0x1c0c3bd8059032e) (w 0x8be1aa831c80b3 0x40a43ec35910f9 0x253442c497b811e 0x2166199811f0c6a))) (q (q (w 0x1162557c0cf1295 0x2740344abb956a 0x114a563c13b027e 0x21a56ac3a7097a) (w 0x148c3ce826d02ba 0x23844b58065002a 0x216419982bb03ae 0x25ae113800f0012)) (q (w 0x9b413882470b21 0x18cc0ae872106e6 0x20d443685230f3a 0xaec032805d002a) (w 0x3c00488590666 0x12f400a4247844e 0x2164199813d0f3a 0x9b6113800f0012)))) (q (q (q (w 0x574007893512d5 0x3c053896a8f3b 0x2b5e25e842292d7 0x91c4b5879d04d9) (w 0xccc49a8948848f 0x164c0e2853084db 0x24c23cec24f0492 0x3c004885904da)) (q (w 0xccc123831d022e 0x80446f4247844e 0xba42f882e084db 0x24d42d5824e85c3) (w 0x275c41a8a9085d3 0x22143de4859865a 0x18ec2fa82e291bf 0x18c430b865f067e))) (q (q (w 0x7d43078433086a 0x164c2b788df1542 0x237a498c77b0f72 0x10d42198949889a) (w 0x24c62c9893112d7 0x275e15580d705cd 0x237c21984351231 0x2a462c985d91233)) (q (w 0xde412a809304f9 0x1adc19f82e306f6 0x18a43de86d30cb6 0x18ec4428a3b0bea) (w 0x15e43d2852f0742 0x8d42128433086a 0x1e2c30a855f0a1e 0x17644b5877b1522))))))) (q (q (q (q (q (q (w 0x16a43da89310b26 0x116c083872692d7 0x6f406282190436 0x18a422682c5150a) (w 0xe7c3de84a50bea 0x190431d8a3b0396 0x10d4450852f110a 0xb4a548c4250866)) (q (w 0x2a441d24ad9855e 0x103431486cd0d82 0x190431d8a3b03a6 0x2b643b488a10a5e) (w 0x150c2c984250ac2 0x1ed428782450486 0x237a11ec23d0b52 0x25ac11e42438cc6))) (q (q (w 0x164c121423d9262 0x15d414d88f2848b 0x164c12289189263 0x198450487b0848b) (w 0x109421984350cb6 0x25ae19f83789233 0x246644887bd1232 0x19843d889cd1419)) (q (w 0x18ec50887bd0c52 0x9e42f488850c82 0x10d448c827504ee 0x24662ba8425085e) (w 0x246648c89490ef5 0x1d542d782450f16 0x10cc1f88435047a 0x2a8211ec59307f6)))) (q (q (q (w 0x186c52742458ade 0xb3617e82cc9293 0x221419f865b0f79 0x164c1218930941b) (w 0x10cc21a89188487 0x16bc121878b0b26 0x90e3aa83fb07e2 0x83e108820f11e5)) (q (w 0x8463dc82070ef5 0x1ac22d7c279101d 0x2c417348f384f2 0x113433c877b1233) (w 0xb1436981cb03a6 0x17d431484ab0586 0x1ec431d86411476 0x109421984350cc2))) (q (q (w 0x16a43da859311be 0x270246fc1f50486 0x18c41b9893185fa 0x2140418325063a) (w 0xcea042c32f055e 0x21219dc2af03c2 0x1c0128127108a 0xcbc124833b0842)) (q (w 0x7841fc808300fa 0x842012c5d90522 0x237c042c60d0c1e 0x84401287688423) (w 0x119a012c243047a 0x83c4e042118c42 0x1dec5068836841f 0x10d404281f50866))))) (q (q (q (q (w 0x18944a487bc810b 0x1da4042863b0c46 0x90c2c98025041e 0x189422687bc804b) (w 0x1162042c433086a 0x8f6252820f873e 0x143c2c9852f0c82 0x1ed412287b90ac2)) (q (w 0x9612180250b52 0x28fc30082ed0ab9 0x1ee43bd865b1292 0x182c306860f0f7a) (w 0x10c421984350c12 0x9162cd88888487 0x1a92176c1e111a1 0xb0c2fc81cb016e))) (q (q (w 0x2a1c51d863b1296 0x18342128a39047e 0x1b4219dc4a70a1e 0x2024468882d03ce) (w 0x1da419b8373860e 0x23a425682f70676 0x1e2c1fc83fb07e2 0x21343aa45d98c4a)) (q (w 0xb121b9c373066a 0x1b462128a871296 0x1b42422c1e3157d 0x17641b98769047e) (w 0x1ec4312850f0f16 0x179c33186670f7a 0xa6c3da87b90f4a 0x1e2c2ba856f0af2)))) (q (q (q (w 0x157c012842f086a 0x2134148875486e7 0x23462ba87b48bb3 0x190c33485e70bb2) (w 0xdd4012842f086a 0x11322ecc4df06e6 0x27ea46fc433086a 0x1664314880f1452)) (q (w 0x1094320863d1516 0x25264e68a3b0a1e 0x5fc04b84c909d5 0x1a4451486e10cf6) (w 0x129c25589fb0da6 0x109451d89cd1292 0x183446f877b0a1e 0x1ed43dc87a512be))) (q (q (w 0x157c2ba856f0af2 0x19ea46fc7bd09be 0x176446f494982fe 0x9d44b545d986e6) (w 0x10d433085e70cb6 0x237e012842f0866 0x182c12186610f79 0x1d540f082d08487)) (q (w 0x15d417e87b51096 0x203a425c085055a 0x103c24781470126 0x23a41bd857d04b2) (w 0x22443258649110a 0x237c3de8625068a 0x7bc46548df884a 0x212c46f877a92bf)))))) (q (q (q (q (q (w 0xdcc2ec87b10486 0x6bc05886a48bb3 0x7c21288370f36 0xcfc30c865e9097) (w 0x1ef4161877b1096 0x188c3148627010a 0x190431e88e910fe 0x212e219843511ca)) (q (w 0x212e42585ed0c79 0x143c11f833b0da1 0x15e43da87b90f4a 0x1ec442585750ade) (w 0xcee2af85d90ed2 0x2714068833f0fc9 0x9440318785015e 0x1a4c4fd82750496))) (q (q (w 0x1dec0e2801f0666 0x21416182c50d9a 0xcec2fa86230c4e 0x129c25584ad05ee) (w 0x1f41fd83f10f62 0x1c3421283f90106 0x1da411a884b004a 0x84203ec3730bb2)) (q (w 0x20e218843308f6 0x334081801b0591 0x20e041877a810b 0xdcc03e824311be) (w 0x1d5451688d080fb 0x1f62ec876900fa 0x203a108c27913f1 0x18844564243812e)))) (q (q (q (w 0xab417f82ce8677 0xa6c226866886e7 0x17921f8c433086a 0x9421784350522) (w 0x109450443f980fa 0xfee3aa87b104ea 0x1e2a212c7eb11d1 0xfe41fd84318536)) (q (w 0x17842f283f10ef6 0x10d4217802500fa 0xab417f82d087e3 0x12940b3850287f3) (w 0x10bc21988e906fe 0x121c3de878b04ea 0x17941f886670cc2 0x10bc012807d0bc2))) (q (q (w 0x224404143f1886a 0x199c330878b0f7a 0x1f42f085e504ea 0x20e21a842f004a) (w 0x1c9c21882751315 0x1f42f280830f62 0xfc421a842f004a 0x1f628981b4804b)) (q (w 0xbc2041caaf0591 0x12bc32041b58c42 0xfee0d7867287e3 0x19e2217c053042d) (w 0x22a2218c0c5019a 0x13aa219c621056a 0x1f2a203c4e7080e 0x18cc2dd443588fa))))) (q (q (q (q (w 0x2ac10f45138a3e 0x226405145bb814a 0x17662b585190daa 0x116a339c1cb0d49) (w 0x107c0a046d18766 0xaec46a441f80ca 0xeac52e470d8c62 0x943e643ab8092)) (q (w 0x21e01280868e4f 0x20d23a7c0250e9d 0x943904755804a 0x55e01281568e43) (w 0x20023b4c0250fd1 0x9414f477b804a 0x1e160128832853f 0x217a3c5c0251269))) (q (q (w 0x9447f47a5804a 0x1ce601287388f63 0x218a145c0250515 0x9443647b5804a) (w 0x1976012865c8f73 0xd6a053c025014d 0x9400a435b804a 0xa0e0128282802b)) (q (w 0x24823dec025117d 0x9424d47cd804a 0x4e01280128937 0x175a005c0250015) (w 0x9444745d7804a 0x20060128a188fd3 0x29ea419c02514ad 0x944954835804a)))) (q (q (q (w 0x1e8601287a09097 0x91a42fc02514c1 0x942994247804a 0x209e01288268a67) (w 0x2162174c02505d1 0x14643f34025804a 0xaf400b47e783ca 0x218e2f68a0a90b3)) (q (w 0x1552436c4a508b5 0x474251488f8b82 0x22b612b89ee9153 0x40245fc33f06f5) (w 0xdc17748d1829a 0x171404348df806a 0xd401c846c91ff 0x24ae23d88629243))) (q (q (w 0x181a49ac0cb0e89 0x1a341e4496b856a 0x1b5e00a86d68d1b 0x218a4b5c63112d5) (w 0x35408049c188fa 0x1a8c5108a8693f3 0xb1406680c51413 0x219e15a8866941b)) (q (w 0x28661d885ad0a81 0x1bda51fc0cb0e61 0x4c00a8a4f8016 0x198c2e0883c94af) (w 0x4c00a8398907b 0xed41d8840314bb 0x29ee517874494c3 0x5400b4a918f82))))))))) (q (q (q (q (q (q (q (q (w 0x115a550c0130016 0xe6c2334aaf876a 0x11ec299800b0026 0xae452145338972) (w 0x2afe31a8a609487 0x162407586d50a7a 0x226452186070aaa 0x216c10389d30ad6)) (q (w 0x2b6e30488ab0a32 0x2b6c45fc8bf05f1 0x1e4c0be88991486 0x216c103856b13a6) (w 0x182c45585190c12 0x2b5623e8ad495b7 0x1eec2f685f11419 0x1f0c3058adb0f8e))) (q (q (w 0x281c1614a0d8c16 0x159451c88250ade 0x3c42f885d90f8e 0x209c3d6873f06ea) (w 0x81c30483010e2a 0x182c42d8a0d1156 0x55404e81aa8bb3 0x14f2413c13b027e)) (q (w 0x28363178a0794c2 0x274e1038a4313a5 0x2b6e1b482b505f1 0x181a56ec11f1541) (w 0x15ac28c889913a6 0x11541e8845893a7 0x260c1d5800a87a3 0x135c32986050a42)))) (q (q (q (w 0x248423385590b8e 0x26ac1df85710ab6 0x22fa1d5c20708fa 0x18240be886308c2) (w 0x86c01d83c888c3 0xb0c31d81c50a5a 0x159451c87570522 0xee423087a70f7e)) (q (w 0x155c4aa86050a32 0x182410383ab0aaa 0x15bc07885ed0be2 0x11521dcc5d90b82) (w 0x118623e8941156a 0x156e31682bd129d 0x298422e862f1151 0x156c55a8abb08aa))) (q (q (w 0x20d42aa82010dfe 0x17042b7851911ae 0x3340628a090efe 0x1de4517873511d6) (w 0x17b430483b90efa 0x26e21dcc60f0bb2 0x18b44a7455b88fa 0x18f4252845914c2)) (q (w 0x182415c8a8d09ae 0x163c53048a98bda 0x70c29e86071482 0x7fc15b851d03b6) (w 0x15d441a88a90dee 0x3340628a090f8a 0x2a444e083c111d6 0xee43c087c10f6e))))) (q (q (q (q (w 0x18342ec85ed0c12 0x146444741c38c1e 0x1a921dcc2070ad6 0x28ec06281cb094e) (w 0xb14161863b0c7a 0x1e3c2b28a39047e 0x1dcc1d587870772 0x70c3c4878d0f22)) (q (w 0x17c4304860d0c1e 0x70e2ec85ef0bda 0x81c2ac8a731485 0xa44de43ab8c0a) (w 0x714252821708b2 0x3b414f82c30c7a 0xc0417782f1006a 0x17c4304820706be))) (q (q (w 0x200439c43b98bda 0x1c0c2b5851911e2 0x159451c456b8c1e 0x118453e87770b1f) (w 0x1cd42b5877f00b2 0x70c2ec8a2f0772 0x180c41e43b98c1e 0x81c1af830105e2)) (q (w 0x182430783b90efa 0x227a1dcc1c30bb2 0x118618087a1006e 0x15d452c8a1b1001) (w 0x2a442ad829b128e 0x1e0418085d901e2 0xee430681c30c1e 0xce43f6875a8ad7)))) (q (q (q (w 0x2a44331829b071e 0xd7c180856b0f8a 0xee4306860f0f02 0x24ac2ec85f10386) (w 0xee649d8a148387 0x15ae2b785c10aad 0xee2299c4b30a65 0x23d21dcc5c10ade)) (q (w 0x15f44d045d98966 0x1e86022810e8bdf 0xbd41d580a70211 0x114182820705de) (w 0x136026808685df 0x178a1d5c94f14c1 0x20f62f080ab8156 0x1fbe14b81910fdd))) (q (q (w 0x1bc224ec49d1549 0x227e0058013002a 0x21a454c191010d 0x43408980e70096) (w 0x23ae0098706917f 0x43a478c205010d 0x135c32a492b81c6 0x15bc509493b8c5e)) (q (w 0x26ae07488609343 0x26f60ce818b010d 0x27061da81f10a7d 0x197a504c6311389) (w 0x197a509c62f09ae 0x136c0434a1588ca 0x22ce31688b294b3 0x1cfc17a82b70dc9)))))) (q (q (q (q (q (w 0xc14103856f05de 0x216c30480e90e2a 0xade30581c30e5e 0xbbe005801511d5) (w 0x218a17ac0590e69 0x296432c485b88fe 0x197c23282f890c7 0x1554300860506d2)) (q (w 0x18242e0856f0aae 0x1c7215bc207056e 0x183c15b81c310b6 0xf04028810e856f) (w 0xc14074847f146a 0x183c304c7810aab 0x183415b81c30e5a 0xb440f38a788387))) (q (q (w 0x2af43658646856f 0x23ae2b2853090b7 0x272a041c0830585 0xa9c51249cb8692) (w 0x2966058868e944b 0x1d5a539c6250c91 0x189c4ea4a7d909a 0x136019804c93ab)) (q (w 0x4e2546c27906fd 0x6144544a91830a 0x12c0c881089153 0x4240c28086956b) (w 0x1bf255dc045156a 0x7ea56fc1d903ce 0x60a570c66f0d52 0xdec1bc809304ee)))) (q (q (q (w 0x2b9642687be95c7 0x5a573c1e90eae 0x16e2574c1d903ce 0x290c54f4aeb8dda) (w 0x2a7e21b84ec9487 0xc2576c3af1491 0x25c2754aef875e 0x13740ac810a95e3)) (q (w 0x115422b849907a6 0x188423683c108d6 0x2843c243d381d2 0x1884074810f021a) (w 0x2a4608b8a908143 0x43a579c0e1021d 0x1e841cd4af58066 0x3a4457873f1082))) (q (q (w 0x1cfe103861f060a 0x11fc39f847f07a5 0x11fc39f855487a7 0x7641cc84568e7f) (w 0x43c1688a9b006a 0xb440f48a789083 0x2102457c051008a 0xab418288af15e6)) (q (w 0x7c60f8899095e7 0x264653c802f08ad 0x21da578c09315e1 0x38c43b4af7857a) (w 0xb41db4877857a 0x2bee530845895f3 0x4a4a4c16f1291 0x243e15e811b121e))))) (q (q (q (q (w 0x49a57ec2af14c5 0x49e18f832502ba 0x14d257fc2bd0df9 0x1a6406d4535873e) (w 0x252c0e382c29603 0x7640f386fe9607 0xa061408ab2960b 0x13b2559c1e50bf9)) (q (w 0x5fc1be8b07812e 0x22f62b088bc86fb 0x18c0f1882504a1 0x102c11b80549613) (w 0x4540978131019e 0x1a24341869f0cfe 0x13b451580970106 0x19d4513808280ab))) (q (q (w 0x7a415b40838d0a 0x22bc420412f85a2 0x11fc21242378616 0x24c12a83fa856f) (w 0xfee1bc837b106e 0x71c33782110d09 0x202453282d48423 0x1a1233fc30b0817)) (q (w 0x27ec1a08377160e 0x11c422a46898d22 0x8e42ce89fa8d3f 0x1e6c05883fa906f) (w 0xed40f843fb803e 0x91c4e286e5008a 0x289402a837e83e3 0x7c4420c74702ee)))) (q (q (q (w 0x1d741fd833f0682 0x188c3138629106e 0x2734461863d0c82 0x1eb2513c7bb11ca) (w 0x1f0c23884731372 0x28442d789fa960f 0x18cc57d4b0b939a 0x1d740f88b0d8c6a)) (q (w 0xfec19f83411616 0x129c3a389cd1186 0x289c25284ad0956 0x1f0c3dd8b07058a) (w 0x166434441f18546 0x190451d83fb0c52 0xb144e688c30c7a 0x3543cd46898546))) (q (q (w 0x289e1bd81670216 0x24cc587c0af0dc9 0x72c31186290d4a 0x282c3208a3b03a6) (w 0x1fb43ae87bb1186 0x289c4ed833f0546 0x11c423987ad00a2 0x1f1c3e187bb0d12)) (q (w 0x1324578468983e2 0x1ac4370c6e11417 0x28ec1fd89fb0d22 0x1eec16289cd1186) (w 0x12ac253869f0546 0x7c43e38689094a 0xccc42041f18f86 0x18a41a088370eba))))))) (q (q (q (q (q (q (w 0x18f432083fb0c4e 0x1eec16289cd1186 0x280451846898546 0x239446186411476) (w 0xccc3a382a30fda 0x2c1c3e387ed0eba 0xa8c3e187bb0d12 0xccc3ae468983e2)) (q (w 0x230c1fd83411616 0xa8c3dd82c5139a 0x12b425584a70e8e 0x1e0c3e181f10d12) (w 0x7c615b879307a6 0x1a264fd82771615 0x18a44af875d0b3a 0x1eec31e86410c4e))) (q (q (w 0xcbc33f48378f86 0x1f1c320859b0eba 0x1dc41e98783106e 0xf4e15b879303e2) (w 0x12b43a383310cfd 0x1f0c0f8877107a6 0x130c32541f1856e 0x6c4f743d38c56)) (q (w 0x146c29d462b811e 0x20de22285e48cff 0x2106390829712c9 0x25964a5844f0bf1) (w 0x16ba046c08d0201 0x96c2a345af9422 0x47c4a68320944f 0x9ac2e64a318c6a)))) (q (q (q (w 0xab417e82ce960f 0x2c4e2ca86389623 0x30258ac5a90bd5 0x21d2413c11b104e) (w 0x5e4342487583be 0x2c664be837a962f 0x1b622d7c2770b5d 0x2c6e0f081d903ce)) (q (w 0x22e258ec32f0e31 0x67c08948b98c3e 0x237e46f87a50096 0xc7a58fc1e70de9) (w 0x15e440f4b21867a 0x98613089e8903f 0x15e43f48a4b010d 0x27a4101821893d3))) (q (q (w 0xfea4f4c5790fd2 0x18cc0094a4b8286 0x18d44e2490f921e 0x264e0b589929647) (w 0x1b5e009800b0dad 0x228a58bc16b162d 0x2c7438d48a38c42 0x1c9e1408726963b)) (q (w 0xdec3ed8a4b1185 0x3b404349c39386 0xa9c1624a4b806a 0x2be620d8af8964b) (w 0x22ca176c33505d9 0x186c43348b38c2e 0x2b6e30d8ada90cf 0x284a49dc6191275))))) (q (q (q (q (w 0x70c3cd4a138c32 0x2a8e0ce8aa28f37 0x25aa02cc33700b1 0x159c3f3496b8c36) (w 0x26ae18189aa8fcf 0x2322487c333121d 0x120c46248c98386 0xee630c83b8918b)) (q (w 0x2aea457c30b115d 0x91c54e4abb800a 0x274e30f89d2953b 0x237a593c30b025d) (w 0x1e401348df860a 0x15612b8054804f 0x23124d5c6211355 0xfd401345718ae2))) (q (q (w 0x8460e68210804f 0x52c0a4888305c9 0x52e0758af68293 0x220e00580151305) (w 0x1492462c1e11195 0x1bda4c1c58d0382 0x187c5374af78236 0xbf445c4a6f85fa)) (q (w 0x187c10382f89653 0x2cb60f982d09657 0x29e6028804514f1 0x2cbe25e84b7121d) (w 0x2ac41774827904e 0x2cc615a8333124a 0x18cc31a8a6108a5 0x2cd60e387d69667)))) (q (q (q (w 0x93259bc02f0731 0x2ce657c83b70832 0x116a55bc51b156d 0xa9c3524b3b95f2) (w 0xb144428a3b1402 0x2cfe2d585ea967b 0x72c0e981cf1679 0x2d0631a8606967b)) (q (w 0x298a5a1c5a70a71 0x253a531c2b505fa 0x112c281494f8c66 0x16742cb86d2968b) (w 0x284420786ce968f 0x2d1a5a4c88511d2 0x12f422c4b4b894e 0x1ffe15787fe969b))) (q (q (w 0x23a4207848f0bdd 0x169c2a045ef910a 0x11bc07784a2969f 0x2d4e0e282c896a3) (w 0x1cc25aac2bd0735 0x1d225abc331065e 0x2d665ab87330666 0x1bfa2ecc5d910a9)) (q (w 0x21563a58247121e 0x1d6c123890f0ded 0x7e40fb88c096b7 0xcea460c2e305ca) (w 0x216a5aec2ad05fe 0x131e4b98691098e 0x1c1a429c05110a5 0x17a25afc00d000a)))))) (q (q (q (q (q (w 0x15e44294b618af2 0x2c0c33848538616 0x2d8e0e682c89607 0x2d965448065121d) (w 0x19225b3c08f0fa1 0x264c5464b6984ba 0x18944b94b6b8cda 0x297e52f827c92e7)) (q (w 0x40a435c66110d5 0x25ec1bf4b6796ce 0x1f6111807c92f7 0x1d02111c5990c81) (w 0x21ae198874710d6 0x195a5b6c59d0c81 0x127c4084b6f8b16 0x2dc60be89809023))) (q (q (w 0x28442d7899b101d 0x195c26a88fe9337 0x261a47fc6610cb2 0x170432f4987828a) (w 0x111414b8b3e96e7 0x100c0098882852f 0x2cfe0f082d29107 0xb325bac6610ef9)) (q (w 0xbc2166c2ad03c2 0x1c843ad4b7786d2 0xf642f54b798e26 0x1206330848087b3) (w 0x1f8a5a8c4d716a1 0x1f6c3be4b7b8332 0x186c32e88fe96fb 0x1b7e22486de8cbb)))) (q (q (q (w 0x23fe04387b914a5 0xc2529c25506f1 0x2102018c04303c6 0x135c2354043804e) (w 0x4fc04e813a96ff 0x20de41b80869703 0x4625c1c1c51081 0x74c510411989b2)) (q (w 0x230c0e689ee9443 0x26d623d89b4970b 0x2e1646181c71709 0x2e1e1b582330649) (w 0x230a5c4c1e90ffd 0x12ac3eb4b8b838e 0x14742c54b8d8c52 0xb140628b02971f))) (q (q (w 0x17d425586cd1723 0x2e4e508863b0c82 0x47c4b58b8f10a1 0x1b34253863c971f) (w 0x2e5616189f30bea 0x27fa5c8c94b1721 0x2a825cbc6cd0c52 0x28325ccc4bd096e)) (q (w 0x76c10c4a0d8c02 0x15ae103856a9737 0x1f6a5a1ca611685 0xeb448e4b9d8196) (w 0x2bba5cfc57903ca 0x11ec4a14aef8092 0x19fe2d2867e9287 0x78c577c06315dd))))) (q (q (q (q (w 0x2a9e25b8aa69743 0x209e19982bd104d 0x1f925d1c11f0275 0x5f41bf82790d62) (w 0x18c45b78850974b 0x129c59a4b6f8c36 0x139c5ca80cd018a 0x5f40a78987080e)) (q (w 0x9dc3f28a1106a2 0x11dc0be837f04f2 0x112c47883b8880f 0x120428081550782) (w 0x26d44cf85331286 0x134441486191242 0x9dc1bc43b988f6 0xd0c3e844818682))) (q (q (w 0xdfc1bd808f0682 0x237458d45338202 0x2e1246ec7ff0662 0x9e413b837b0686) (w 0x7344f948f186fe 0x2e040ab49439722 0x2e243ee87fe966b 0x16f42e082af0c0e)) (q (w 0x2e5630c86310cae 0xc9a5a7c3ab169d 0x2e9e00881c11022 0x2e9c29281e9169d) (w 0x1704303855f172a 0x16f432c84d71106 0x18c415786190cae 0x1f043db8ba4969f)))) (q (q (q (w 0xb7c5a78546972b 0x143419f86570b62 0x186431882af0c0e 0x18a405b85f89753) (w 0x10a434285af0cde 0x1ff42a282d903ee 0x40407e8019169e 0x220c2028b951752)) (q (w 0x17042de84d70a1a 0x195c32c86070b62 0xcfc1a18631055e 0x18641bf837b04f2) (w 0x4ea16cc60f0902 0x1efc08d859b0ff2 0xcc43ff8b8915d2 0x59c0be897d0ffb))) (q (q (w 0x18c44b642d985b2 0x262c19f86b115e2 0x25b63ab87530fca 0x2e9a16cc61905b2) (w 0x16f43ee85250ffe 0x196430389b90b82 0xcfc31882af0cae 0x1fac32045258c32)) (q (w 0x1efc5a7c59b0fbb 0x1ee45044b899372 0x12dc47a8ae90892 0x9d422a83310ffe) (w 0x15e429283791632 0x11c423b89551242 0x18641dc80f105b2 0x1ffc5048ae885b3)))))))) (q (q (q (q (q (q (q (w 0x14960be897d0662 0x23c63b587af11e1 0x9e447889810d61 0x1ebc5c248f186fe) (w 0x23c40bc817d0ed6 0x264a478c4810686 0xdec3b587af1286 0x23c647884810fca)) (q (w 0xe9c1f1496d92da 0x21c550804f088a 0x16f42e284d709b6 0xcfc31886570cb2) (w 0x2e162bc86191242 0x3d61bd80f50f35 0x11dc4aa876b170a 0x1864078896d08e2))) (q (q (w 0x2a3216cc3b905b2 0x26045d2496d82f2 0x263e1a1898e951b 0xcc43ff8a091609) (w 0xd440a787f30e6a 0x5f419f87790c86 0x1f944c5827704f2 0x2574203875f160b)) (q (w 0xb643bc874b0efa 0xb661dc864301e2 0x1154441841708ad 0x181c2b7854f143a) (w 0x2dfc2368631055e 0x2a345c4454f8c32 0x10b455c85b8943b 0x153c50e83c09573)))) (q (q (q (w 0x220a2a7c61908da 0x115c2c584171426 0xc9c0e0858d08aa 0x181c078854f01de) (w 0x105e30c8631055e 0x14643df87b31749 0x153e2b18565172a 0x28763d387a31749)) (q (w 0x30c574886b05a5 0x3f400c8969015e 0x151c16f81f70202 0x20da061c2af067e) (w 0x155c44182051222 0x30c5ca856f0b8e 0x143430786430e1e 0x186431882af0c0e))) (q (q (w 0x193c26b84db151a 0x30e240861908de 0x186422e8b730781 0x16342e2823285bf) (w 0x117c193865f0382 0x153c16f80c301de 0x2ae420b847d143a 0x9d431882af0c0e)) (q (w 0x186432180f106fe 0x263c240896d0cc2 0xcfc292833f1422 0x59c3fe40c38cc2) (w 0x30c3f28b1906f6 0x23ec44140c38cc2 0x26942e384551426 0x278a0e0c6190b82))))) (q (q (q (q (w 0x7045ca84178ac2 0x26e428687bf0b36 0xcfc31882af0c0e 0x7062bc861906f6) (w 0x220c08d858d0649 0xcc425b860715d2 0x115415786310ffe 0x11e40e0897d15aa)) (q (w 0x30c238847712aa 0x30e330861901e2 0x1dac4ce89b91331 0x23c4238847712aa) (w 0x190c07886610186 0x11f416f40c385b2 0x18c4260882908de 0xcfc35880d515e2))) (q (q (w 0x11dc1bf87e50a66 0x1d4c330875702fa 0x30e30c82d90186 0x3c43be895d1609) (w 0x2dd20e0c74b0cc2 0x190c0e0875f080e 0xb64061874b0ef2 0xb6623d880a8383)) (q (w 0x8820a2c14511a1 0x18b44ef445d8aea 0x149623b872c88bf 0x14ce15682fd1535) (w 0x153e51d8a110eb1 0x1d6a2e3c59b1141 0x2bd2327c759103a 0xa4130470f806a)))) (q (q (q (w 0x271408d8b8684c3 0x24bc28447538c62 0x90a3fec60b0896 0x26042048627029e) (w 0x190431e89e709da 0x12b44c582571402 0x18f2121c17d08ee 0x2604276864113aa)) (q (w 0x5f423b84e7029e 0x186c2b7882e9053 0x20de2ba8b14905f 0x223a435ca1113fd) (w 0x8c418f48838c2e 0x13345bd865c911f 0x21ba25ac62f096a 0x8ba437c2ad05fa))) (q (q (w 0x8be1998801044a 0xa0e1158283049d 0x284432084ab0d99 0x23c63ff871691a3) (w 0x2dda19bc3370281 0xd144e148fb8c36 0x216c271837e925f 0x272c3058a110b5e)) (q (w 0x216e25384ab0c4a 0x236c32485ef06f1 0x181a2f7c6250c16 0x189c589495d8c66) (w 0x26963198abe92db 0x2c224e1c3310e6d 0xcfc41c49d5846a 0x278e15782d093bf)))))) (q (q (q (q (q (w 0x20fe0e281cf107d 0x287601f817b0201 0x4fc18d811705d1 0x20e2546c33300ca) (w 0x204418e4a9b83ea 0x26c631689b09573 0xebe1d783a714b9 0x36a097c2b3025d)) (q (w 0x36e17382e3029a 0xe5c1c7819d0ea9 0x38e071846c94bb 0x7c20f5c1eb1525) (w 0x70c233889509ae 0xc14074810e912b 0x28ca087c05108fe 0x166c31e86271402))) (q (q (w 0x12442fc4a338c82 0x2afe0628b249527 0x2bd615e811b1669 0x2922582c61708bd) (w 0xf62524c4bd074e 0xf5e22a845907ae 0xf6615881d905a5 0x20a584c08f06fd)) (q (w 0x20e065817112f6 0x1a8e5438a210d45 0x2c5655f8b138c4a 0x28844f94b358f6e) (w 0x191c2db86ef16e7 0x28ec2cc86cf091e 0x2cd4312888511d2 0x2afc0e187b70106)))) (q (q (q (w 0x2102041c3470692 0x1d6c2ba8915134a 0x167a420c7131286 0x12c41bf83ed0472) (w 0x210436e86eb1326 0x4a429387b7038a 0x2de2420c40f0b26 0x2241bf8b0d04f2)) (q (w 0x1edc4f9866d1326 0x2cd61a28781068e 0x137c47488851082 0xd143c083470976) (w 0x26e43d548418bde 0x2d9a5bac47108f2 0xdfc25784a91336 0xd241a38b7511d2))) (q (q (w 0x1d1406581711162 0x40a420c7b71082 0xd1c15282c90c56 0x22c4162837f0692) (w 0x18ea315c1710196 0x293a4cdc63d1696 0xad44928a091562 0x2496123833306d2)) (q (w 0x11cc527c9cf0f55 0x2d9e31287c89697 0x2dd631a863314ad 0x2dd42ba86011685) (w 0x18f25bbc6350c66 0x2ce25bdc62310f6 0xecc51181c50626 0xa445bd839f0836))))) (q (q (q (q (w 0x164c2cd875b0af2 0x1f14311855f0c76 0x1934583431396ee 0x7142f585e51672) (w 0x166c3ad8a230522 0xecc3d585650c76 0xe7c20c8411075e 0x2ddc3e286230e26)) (q (w 0x26a220cc3f707ea 0x8bc09e464d894a 0x106422c413d8666 0x24c43ad43138626) (w 0x17bc1a2884d0f02 0x1f040f885248833 0x18c0a045259156 0x7b40ee86f69157))) (q (q (w 0x7b61fd82c483bb 0x135c50985cf0cb1 0x18642d185ab14ae 0x1f1452d86408b9f) (w 0xf8c3a283ad095a 0xd0c1a080890fde 0xf043c08087009a 0x2dfc23380e901ce)) (q (w 0x18643db871308fe 0x284c2e284d7091a 0x19642e985d5067e 0x186419f84d71426) (w 0x260c42845d38c62 0x1bdc433896b0176 0xbf40f481d903ce 0x90e12187e08bab)))) (q (q (q (w 0xab417e85d505a1 0x1fbe238846a8bab 0x1f243e284190f21 0x27da2eac5d510de) (w 0x24f423749318b36 0x27de19482ce927b 0xbee2ea82fb055a 0xe5c1c8835d053d)) (q (w 0x175633387c086bb 0x1f2252dc6190cad 0xb5259cc62506b2 0x22020eec80903ba) (w 0xe540438167153e 0x1d3c331867d1136 0xca4567474f8536 0x2a7e2c989369103))) (q (q (w 0x21f2567c3071101 0x22d43e4487d855e 0x177c48584ea96f7 0x179c32d84c1086e) (w 0xe4c40085c50bc6 0x18a425386388bbf 0x77619781dc8c73 0x7a425688650f89)) (q (w 0x1d6c57e82d10e8a 0x77618582af03ba 0x1d6c0ee8ba50e59 0xbec3c087b7118a) (w 0x8da0eecacf0f22 0x121c18588af1256 0x30c1978b3e846f 0x5c41bd83450f92))))))) (q (q (q (q (q (q (w 0xabc3c082370e5a 0x1e440ee87c105f6 0x10643e440c3959e 0x2cfc0f481c10f8a) (w 0xbec157872d0ffe 0x1d141988acf0f22 0xabc11b40c38186 0x30e06181dd0f82)) (q (w 0x2a9c08f802b158d 0x168c52b402b87ea 0x1e2c0eec2510b56 0xccc3898aa71522) (w 0x2d6c3dc8a30846f 0x1c4c031805d00ca 0x8da17dc75b0666 0x1dbc3ad82fb0fe2))) (q (q (w 0x241c3b742378186 0x230c3b744198186 0x123446848af8186 0x14ec3558a610b26) (w 0xb9c28e81fd0a7a 0x84405780b10dee 0x15d455b8835058a 0x70c3db88af038e)) (q (w 0x2c6061876f0546 0x1064058899d0f89 0x273415182370902 0x772058c0c30ede) (w 0x1d6c17d8333154e 0x9d40e280c50422 0x262c16182c50682 0x1edc058872d0fca)))) (q (q (q (w 0x30c3b789cd0546 0x289450080548163 0x10fc25f4055895a 0x9343ba83e308b6) (w 0x144044821b037a 0x137c3db87d10af2 0x1d14121872d04ea 0x1d6c23987ab08e2)) (q (w 0x1d6c2e785d30fe2 0x1cb431882a305ae 0x1541a0833f0486 0x30c3b7874502ee) (w 0x22dc3f088f30f6e 0x27343db80b10e8a 0x1edc49740558f92 0x154061876f0386))) (q (q (w 0x11dc2aa872c80ab 0x22b2058c0550f02 0xdfc0a6808f0036 0x5f407e810306f6) (w 0x77616282a50592 0x1bda108c0550c11 0xba42d584450086 0x2494123833300f2)) (q (w 0x1d6c5bc82fb104e 0x101c31882b50e26 0x1dbc1ba84df0f6e 0x1cb43e487810186) (w 0xdec065833f0e8a 0x844396817d03ba 0x30c3b787b70162 0x2e0c3ad404380aa))))) (q (q (q (q (w 0x129442d8593166a 0x1c4c474888516ee 0x18ac3a280550f02 0x1f9404187c50f6e) (w 0x14940e181f10e5a 0x1dbc26f83750c86 0x2dea021c0430186 0x15602187910cc6)) (q (w 0x1f24396830d0e9d 0x1c4c45a84ad145e 0x10c3c880c30ede 0x1cb2041c57508e6) (w 0x20c52740b1945e 0x1f14061876f0162 0x2c614585de8107 0x2ce42c98663065a))) (q (q (w 0x23a431e86410f92 0x84602187910e26 0x10c3c887130161 0x1d14021879106b2) (w 0x1eac5238b908163 0x15f421a86c90d9a 0x1edc46d864909c6 0x1f14061876f0386)) (q (w 0x189425384ab094a 0xa2e0668b62846f 0x2592203c94310d5 0x9ec04c44198386) (w 0x1acc33a8057007e 0x1eac52384190d02 0x94c26284e1086a 0x15fc0b388011506)))) (q (q (q (w 0x1d6c36489ad0afa 0x221411b833f080e 0x1c4c05887c90c4a 0x1dbc55f81c30f6e) (w 0x129c25584a50186 0x1d1439684770422 0x10c3c887c50106 0x13045528afa80af)) (q (w 0x1b242bd857d1506 0x1f243128885080e 0x70c3db80570cc6 0x84425384ab094a) (w 0x30c3b7832d08ee 0x20c3a287c50e5a 0x234202bc0430f22 0x164c2d4875b1286))) (q (q (w 0x11dc10884a700ae 0x1d14061876f0f6e 0x15e39687c50106 0xc3404cc7130049) (w 0x842058c0430f22 0x8de23f8b4b0fd6 0x15a13dc47f08a9 0x20c3a287c5046e)) (q (w 0x89409a824e80af 0x2e6a041c801045e 0x11453341ff83fe 0x17a452686de846f) (w 0x1066224807b0af2 0x15543968a7b0edd 0xc0404c443f8186 0x13862b289388133)))))) (q (q (q (q (q (w 0x10c3c88099087d 0x10fe1a983948133 0x1f22292cabf0d45 0x1cb404c8663162a) (w 0x1dbc02b87b70aaa 0x26602187910186 0x16ac2d184b714ad 0x4ea2aac9d51156)) (q (w 0x1bdc2e7c11b165e 0x295a2aac2470aaa 0x8bc2d585a3023e 0xa6c38985550106) (w 0x15419587450f22 0x10c3c887ed0eb6 0x2643c082a300ae 0x297202ac0c30ede))) (q (q (w 0x1fb4186875b0656 0x15c3898a2f0e5a 0xa8c02187910536 0x1e04061876f00aa) (w 0x15405840438132 0x84202ac0430e8a 0x19c45438a3b171a 0xb140e981cb018a)) (q (w 0x15439684770586 0x15c3db80430e8a 0x1e04061876f0546 0x1ed443140438132) (w 0xc3452e40558c32 0x4ec4558af680af 0xa4c3aa4099848e 0x1b32058c3970722)))) (q (q (q (w 0xc3411042119442 0x47c563429380a2 0x26619980988aab 0x2a522e9c0430ba9) (w 0x1f0438987690c42 0x1dbc15187810086 0x1e041a988e70186 0x174c061876f0546)) (q (w 0x3b426987ee8bab 0x3b631080430f82 0x30c3b785d50589 0x32c012874489a7) (w 0x1dbc396871309a6 0x259a012c5d30186 0x1f2432e829d0faa 0x1c4c5bb85751082))) (q (q (w 0x1dbc39680430f82 0x1945ba44d38186 0x211437b8a8915ea 0x12ec12383330132) (w 0x174e02187c10e26 0x74c3eb84a911c9 0x2afc16282c9054a 0x175606585950b32)) (q (w 0x1d6c14885d30e8a 0x1edc31d85930b36 0x177e061876f0e5a 0x71419987270131) (w 0xb0c25d82fb0eb6 0xb1406587450fda 0x177c2fa86250f92 0x10c3e0872d0e26))))) (q (q (q (q (w 0xee217dc0c30ede 0x21043e485df8cc2 0x1e4439682fb0f8a 0x1dbc02187c1004a) (w 0xcb43a240258186 0x1826180878085f7 0x21c3ed81191269 0x1f8c30d85c50f02)) (q (w 0x18bc2668a450cb6 0x1cb402187c10e26 0x295a08cc0c30ede 0x199c56185070882) (w 0x2b2283c0430f82 0x1f6c30440ad842a 0x2b402f87450196 0x17ac2f385c5010e))) (q (q (w 0x1dbc39687130882 0x1f0433380250186 0x13d422a405f8086 0x17c52b85bd0bce) (w 0x199c08c850709aa 0x1f0438985d7070e 0x196a02fc0250086 0x73c27040ad8ba2)) (q (w 0x16ac08cc7c50eb6 0x164c061876f0b4e 0x16842d18118842b 0x2b4266821514ae) (w 0x206c3d5805f0b26 0x1f0433380c30ede 0x157c51b405f8086 0x168c2f487c50eb6)))) (q (q (q (w 0x23dc14f85930b42 0x16f456184ef09aa 0x1c4c25c84b314ae 0x1f0433380c30ede) (w 0x134432d40ad8086 0x2b402f87690b8a 0x10c3e086670e26 0x112c3aa405f86b2)) (q (w 0x199c389847b0a16 0xbea056c0430f82 0x1dbc39687db0196 0xa6c3c083930186) (w 0x199c01280ad0602 0x1932056c0430f82 0xc04012405f80be 0xa8c467872c8233))) (q (q (w 0x4643c080c30ede 0x17c056819b0e8a 0x2de202fc0430f82 0x174c0cc85ab16ea) (w 0xc3c11a82910132 0x12ec01280c300be 0x1dba04cc0430f82 0x1d6a056c0c3145a)) (q (w 0x295a04cc0ad0132 0xa744b389b30b4e 0x1f24330865d096a 0x1f145bb85751082) (w 0x10c3e087130132 0x1e44012830f0e5a 0x266061876f00be 0xc3c26985f50589)))))))))) (q (q (q (w 0x32c02f8791004a 0x1dbc39680990e8a 0x10642ec40ad8186 0x1eac3f484470af2) (w 0x1f24315847901da 0x9418787130772 0x1d1402187c108f6 0x1cb402f87910132)) (q (w 0x963db80c30ede 0x1f240658b3d0591 0x2b43e280250cc2 0x1f043db80990e8a) (w 0x30c3b7872d0086 0x17e0cf888a804b 0x1ee404cc5ef0f91 0x3b638980ad867e))) (q (w 0x1f04012848700be 0x227418e405f8086 0x63425982250f9a 0x121c28485010ef6) (w 0x233 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220454363217924),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(18,15436284006),(19,41542594117089027226949866251921531013),(21,8117553784116233937053),(24,882800644452352133),(32,23576710020813959689478148),(33,15435874401),(35,1044945627757355141),(38,905319193217540233),(41,900803498022609028),(42,77380661420819880445345926),(43,9445602263833278357638),(44,869294795788623926),(47,9445768915712194953281),(58,1824000733125787664),(62,6044420535703748113821091779346467),(65,584366036150264395977836437638),(66,396345906414428165),(67,95668115996806),(70,29319919509874975954878481),(72,1153061709118496927),(76,1144040756034936894),(80,972878686864162969),(81,70125077064031577861980292),(83,105015240040582),(85,9445804952208547651729),(86,8486362540609052131393),(88,77378373745326615694672006),(97,15436521574),(109,84024698142543592942665746),(111,10671562899),(113,1108004268877750419),(118,1035932927320178753),(119,100065961246871),(122,3283813213184631152665),(135,13490380953),(140,348486532767632414074661979760294565716102),(144,10335994003),(147,75565907353105058673950866),(151,972887483024318611),(158,66498041301226114029551750),(162,396351403905458184),(163,572024230804463647),(164,4686004453566807531547),(165,12282208403),(171,75564800503415292904472710),(175,139653010940059),(192,193137990638882247014594314256),(193,237708063293524588113074257936),(216,4501537023824492797987),(218,855785096552530086),(219,1044936280432205960),(222,126456052408487),(224,1148517972080861209),(225,974901),(238,29319698103928238987485204),(245,8560320680631121092741),(246,2393517471524357842078643907764254),(248,1144037463540572278),(255,8560320675683251912867),(261,1071984270166646947),(262,1035927981531652258),(263,1802309),(264,262473817026211143488928784402),(273,6778749005),(279,7121222423708645408902),(283,8560320675682781962373),(285,1144042962843959422),(286,761925),(287,3837377684774920298501),(289,53330676260889),(290,56631627194404),(291,11611168925),(304,574473698731890216170304061573),(305,828757450333233285),(306,77380624464303882124443856),(307,1008921229187940496),(308,120409141117075),(310,15503564963),(313,8781690615065086386346),(317,1802393),(320,846772948824260748),(321,584378730055891833516526239878),(325,29140078239749),(327,120958292639876),(329,8560194579841018003609),(331,1153049061714403473),(335,106114751643782),(347,1253503),(358,103366375415981),(364,1843357),(367,9408965496809148965054),(368,34088551759894),(372,61964385010237664622903430),(374,12953493677),(375,1053962173263577112),(378,869298094389772316),(379,1053962173263609884),(393,9261301473876527333429),(395,15369732229),(398,104466222497946),(401,855787295038873754),(411,8117436686676826235020),(413,855785096552530073),(424,38084041293692784118841360),(429,869299743725060230),(430,77378373745326616365760646),(441,103366375415961),(446,3579082729848245305361),(460,887298196832829572),(461,109412279795844),(462,1022406185653944452),(469,9224480048271821676722),(471,1053962173062619270),(475,1026932878649892996),(477,21878079559),(478,21878325319),(480,15436677319),(485,3837359656632313913361),(488,14765596871),(489,572022030372397118),(491,1153051261744521392),(492,12617949347),(503,1824016129241759820),(504,7248388125),(505,923326993851793540),(508,100617461989529),(509,2393517471524357842078643035291669),(510,986377388634980484),(511,1058434982672908420),(513,128657491853447),(515,4501442446033496154137),(517,1144017671794630782),(522,1153052362061488304),(523,972836900052967522),(527,61964385023750113577926813),(528,465518653890705178656339263620),(530,1769599),(535,495231632795855984555747049604),(536,1842001386934575125),(537,12752183449),(538,15369732297),(542,32039854998555396720361488),(543,9445602261634725052576),(550,140203706269879),(551,218259098591250),(558,1031425481550102664),(559,1148553160682168498),(560,135252883726493),(576,35737819275309),(589,995399983871271059),(590,67103463518295251674701958),(611,2576168112700570624423507968753694),(612,1576329145188302878),(615,15101288607),(622,1144037465621479582),(648,30529029805962833669799940),(649,15772475565),(658,4501460470879043887129),(665,12282404997),(666,887268507200036900),(679,15302230123),(682,66499000671546579013050500),(683,1071984270166769830),(685,1876169),(692,127008962584740),(693,140203236311223),(696,127007083495577),(709,131403183644834),(711,55530236583981),(727,27203708975713964217704478),(731,1648378493627318318),(732,1648386740300103726),(733,1044950024864448657),(739,57181383008292),(742,1144045712696983726),(743,846771848440160403),(746,4021845114515557163033),(751,2089185),(759,69825834000446),(766,1112518865903722660),(789,38386641751037957797814297),(796,7248552027),(799,486445941139406884),(807,8486529189183997968420),(808,77077323026176458423263392),(813,1153061708313116862),(821,3689546993468761587716),(822,14610393306415957008400),(823,216056316706820),(824,218255339962372),(825,18112881628078557489898244761689669636),(826,1783468336479453200),(827,1806001730732277836),(828,224852409729028),(829,1842015131635269648),(830,1153027620230914201),(831,1058473471150235812),(833,1751943139087859728),(834,1765453937969971216),(835,219908366032914),(836,262472608100391528860559532077),(837,3219733),(838,2109623165146849504093262435188744),(839,1254504710997364850692),(840,1769972933713313868),(841,3252501),(844,3252503),(845,3350807),(846,1256553776073105426),(847,1802329),(848,3350811),(850,2211045117290069408411910976716804),(851,3219749),(853,3252519),(854,3350823),(855,3219755),(856,29319329110498870263422992),(859,3350833),(861,23576414949483170154922000),(862,89070240825423),(863,2804229396312455528452),(864,3252549),(866,3252551),(868,32947139744651717431099436),(869,4095654622005155168302),(870,1783483732595425356),(871,32040076413534073967443996),(872,120960776249477),(873,1837526928123871308),(874,9076838541684244783250),(875,1053962173263970376),(876,774708206148550700),(880,970583075542129718987833196561),(882,1144003375592931454),(883,2875675),(888,1026909785281298532),(890,729668911339962396),(891,1035916984536039526),(892,810737003167514676),(894,864780198695960640),(895,819744202422255670),(899,729666712316706840),(902,17114652835),(903,118759605084295),(912,9224196290704877682822),(924,1148524018590261382),(927,1499289),(937,631420149132768903022609932435),(938,106115691053190),(945,8043699256026075586624),(954,108312365498509),(957,1013405584475758726),(962,74355727132375418508853392),(965,97318390186118),(970,990880988262350980),(971,923341289315139741),(972,986377389238960260),(973,34088551882774),(974,465518653890705165458709717090),(975,217710550695965),(976,972878684850667653),(978,74355948493304302486552710),(984,9371815289185559822430),(986,1148524020670529670),(988,140200551514246),(990,869292046472691846),(997,125908847100105),(998,8043699254927570608275),(999,71333670806227931066753164),(1000,2877912777172151681040),(1001,172883715516359266454637735780497504747524),(1003,32039854985043495507607556),(1004,680108419080183858),(1005,3691421716),(1006,1769580),(1007,9445795941157780619409),(1008,53330676531229),(1010,53330676531225),(1011,15504023725),(1012,11879563398),(1013,1769565),(1014,55528894382125),(1016,11073396786),(1017,436900846807285789),(1018,8707732492637753811089),(1019,8560230599291517042833),(1020,1810540),(1021,1941725),(1022,633893310161182119145451241534),(1023,12148048029),(1024,869290396399935622),(1025,77379812776014148785176721),(1026,35737349365785),(1027,1108016365720871078),(1028,103366442524819),(1029,15101264029),(1030,1769541),(1031,32039854985043496313012240),(1032,122606016749714),(1033,905324690440110216),(1034,128106527227976),(1035,1049449226176331828),(1036,8412440461270913384512),(1038,56631627382820),(1039,1013428676904665224),(1040,101715093749812),(1041,1026920231916568620),(1042,11878793260),(1043,8265006131268627398803),(1044,240188176235921611682650202128),(1045,8302007716801951219848),(1046,103366442524835),(1047,140203236540599),(1048,1044941228704391304),(1049,633902376256382602410282164358),(1050,127558718038149),(1051,1153047412648313005),(1052,34088551882790),(1053,574469467638996418572978274436),(1054,1153052362330144913),(1055,70124486552012696202944549),(1057,1044961022799585444),(1058,8707709976289488380037),(1059,135802438254746),(1060,7010609525906927206550),(1061,58337460022481582816362630),(1062,8523653165),(1063,127008090169494),(1064,140200014856346),(1065,110513066713241),(1066,65893984260320816221569068),(1067,572022031244599351),(1068,1008904733694394464),(1070,125906430828680),(1071,58337681387912967446831238),(1072,1107991623554752662),(1074,6778748973),(1075,140200082071702),(1076,1022374296796299300),(1078,14497120349),(1079,15369429173),(1080,1126003273217990829),(1081,7674638256168252833925),(1082,1062977070777671843),(1083,10537345171),(1084,8560149538896942063752),(1085,1605725),(1086,1148524020469506218),(1087,753715),(1088,12953518261),(1089,1148545463832297638),(1090,1040492),(1091,1992401498842180239364),(1092,59380540940324),(1094,129208187396292),(1095,9224430487233430438051),(1096,69823350890544),(1097,8302025743848535761049),(1098,74357018553090363077369909),(1099,1108014716520554694),(1100,127558718603397),(1101,1153027620230865041),(1102,995382389537726610),(1103,1053967671761666148),(1104,59380608049188),(1105,828762948696850585),(1106,71334187369106840803901597),(1107,129757876101284),(1108,783714856385847430),(1109,8117414164280642871429),(1112,35738288889881),(1113,1153061708111863998),(1114,8523620381),(1115,53330676416541),(1116,1040435979876753586),(1117,97866870890643),(1118,531485236082286662),(1119,7969822197842212757638),(1120,2393579372455331024838282736435204),(1121,3691421732),(1122,1482925),(1123,9261121310098747441318),(1124,30240126844950),(1125,12148121764),(1126,9445800448059164459184),(1128,14610307748470075277357),(1129,8188076061),(1130,1148555359436554403),(1131,140203236565190),(1132,7248191524),(1133,69826907979838),(1134,990891434562527276),(1135,74357239914014848941703321),(1136,846773498580066444),(1137,1144045712361414830),(1138,6174449684),(1140,1040476),(1141,486444291670482980),(1142,1008906378532003876),(1143,14831493156),(1144,815241702708314136),(1146,633895425966095133300089233584),(1148,869298644145586204),(1149,1148519072331612326),(1150,1108007019066622150),(1151,77380661420849016429740166),(1152,9076653869361651925167),(1153,129757741613220),(1154,1810559),(1155,11073413173),(1156,9445881512850846253229),(1158,9445881510651823202480),(1159,981896880563921043),(1160,1941709),(1161,139652809195564),(1162,127558718357677),(1163,1153052360450637933),(1164,4353679326865300561939),(1165,1126035709280878762),(1166,1044961020786090148),(1167,1153061708850094270),(1168,16510550151),(1169,1058450378654671021),(1171,999917877821104281),(1172,9445881484811621900447),(1174,972878685320454289),(1175,4686004462363571839029),(1176,57181383196717),(1177,1126004373065146531),(1179,8523710556),(1180,486445941139087396),(1181,140754603065563),(1182,9076689879463214628926),(1183,14765629581),(1184,15772475593),(1185,218256615251993),(1186,4353927054535982620710),(1187,9408708773487305949344),(1188,15089873544343584096289),(1189,218256615301124),(1190,120408536825988),(1191,135255702675634),(1192,999917877955051654),(1193,109961364119641),(1194,123158725328985),(1195,1144024266716463193),(1196,122060556427418),(1197,8264871011734195830873),(1198,135255702651058),(1199,15369412781),(1200,7121298999746791473305),(1201,3286111874179291240596150509764612),(1204,554626153516774707917492453380),(1205,17114611895),(1206,7181475932),(1207,1053962173263904832),(1208,1053962173263740972),(1209,8523792463),(1210,1053962173263806516),(1211,38387305919409498479771664),(1212,38387305919409498815537198),(1213,3246919708542524096529),(1214,1008892082800304153),(1215,101167217917989),(1216,53332220174368),(1217,126459139874987),(1218,106115490046133),(1219,396351403905458196),(1220,14462819353826146312208),(1221,53330676416537),(1222,9224435015574619504751),(1223,35737819144217),(1224,125358822719653),(1225,14610172622886114959385),(1226,425883413369146834369548369936),(1227,53332488683599),(1228,1157550457016320096),(1229,1837535724686655533),(1230,55529028624429),(1231,1153061708850094302),(1232,1153052362330136749),(1233,572022030103961662),(1234,16846201029),(1235,1153061708313116735),(1236,139653412601948),(1237,12953510041),(1238,9445602264932588716189),(1239,69825297129527),(1240,9445881518899972260015),(1241,140203504967863),(1242,140204243165382),(1243,140202833658009),(1244,15369699529),(1245,216057726263300),(1246,869290396399902854),(1247,38387305919409498479984711),(1248,1062975421308838021),(1249,864795044451188764),(1250,1126004373065015443),(1251,454892702778163205),(1252,8707854107422362206348),(1253,69825498456095),(1254,53330676473887),(1255,15369576601),(1256,125907034931381),(1257,137454457495735),(1259,531454995149824019),(1260,3579091739247529959453),(1261,14497161349),(1262,572022031244836955),(1263,105007051874342),(1264,14647169698224553762867),(1265,12349513892),(1266,486445941139406916),(1267,436900846807261209),(1268,7416419880578997010566),(1269,314468809833471633321965903888),(1270,454906446874968093),(1271,193134666092882810383789850628),(1272,38387121451959413522022416),(1273,218256615178265),(1274,29139474292761),(1275,106115221594290),(1276,680091924392255496),(1277,262472608100391528860559532080),(1278,14610298741271021862988),(1279,1783492529762345038),(1280,745501),(1281,794715),(1282,1031449121452834983),(1283,8634121187518869880996),(1284,1148522371201867923),(1285,866596112242157775896306761745),(1286,9408970009756772901028),(1287,29140413898787),(1288,876589),(1289,140203706245310),(1290,77078245480485828236394647),(1291,135254830031046),(1292,1044961021390069924),(1293,8560190076241860485272),(1294,3579064707200713932817),(1295,91882088771732427979923472),(1296,1787984580960362514),(1297,468429891147571236),(1298,3557007379),(1299,35667370430758769427734575),(1300,4353900032388126613551),(1301,119687235224578136406892576),(1302,6778429485),(1303,53329870954521),(1305,3726656676939558068253),(1306,13289054361),(1308,57181383073837),(1309,876645),(1310,140202632331414),(1311,6346382552037966684181),(1312,140202900938930),(1313,972878136839708804),(1315,3246955748884884955141),(1316,112713432015001),(1317,100616992120976),(1320,7084364974254185283648),(1321,35738289037351),(1322,1148555360443310255),(1323,1053968771273293926),(1324,1254504710997499092996),(1325,1153061709118554302),(1326,77378373745326615895941254),(1327,262470492037476323446537682960),(1328,128658230165701),(1329,12282405021),(1330,1144013822228578430),(1332,1031434827935907973),(1333,572024229798092847),(1334,14646953510047129419780),(1335,1040432131384688790),(1336,1044936280230731909),(1337,69826908110910),(1338,101167217803411),(1339,386269332112014665571836854288),(1340,125358822334601),(1342,1008900883054633056),(1343,1153061708850118839),(1344,77380034150473625203245217),(1345,69826908110942),(1346,262473817026211141840735059986),(1347,1783492529426800718),(1348,990887036314607756),(1349,3579082729848782200849),(1350,9261256429631769387142),(1351,1108016365787996323),(1352,846764151657406604),(1353,4501537032623471943730),(1354,135252279746735),(1355,628911625031406149845175746576),(1356,74659803306727941327831194),(1357,91813382119477),(1358,9371936876480968237182),(1359,15905841244),(1360,1053965472738410592),(1361,106113140965521),(1362,122060556427421),(1363,120409140994188),(1364,9224227818652122194074),(1365,6778789965),(1366,84023591333385674600685576),(1367,15369699461),(1368,986392784616702109),(1369,1112518865903722669),(1370,828748653367836817),(1371,129208187396260),(1372,8228103644169163210898),(1373,6789185531782209126533),(1374,572024230804963375),(1375,3556974611),(1376,1153061708111790270),(1378,14765105285),(1379,66498447197157976588894340),(1380,55528894341140),(1381,1031421082832502920),(1382,1941631),(1383,1581237),(1384,105011884245086),(1385,140204242903215),(1386,13758963869),(1387,8707800064226497896588),(1388,12617949348),(1389,140200014823574),(1390,8634085144973324542048),(1391,864790645331607616),(1392,1992455546986249207812),(1393,237708063994631475549702422552),(1394,1026943868866396205),(1395,8264956591123507175520),(1396,1008905833407463520),(1397,1765480330611736622),(1398,120959769190533),(1399,905318643864412293),(1400,436900846807425041),(1401,118759538204825),(1402,75565981140072006790832262),(1404,125357748953229),(1405,128658230182106),(1406,12349513885),(1407,864789545618538560),(1408,1787945546351304722),(1409,1787958192144269316),(1410,140203505017010),(1411,1144045712696983723),(1412,35736275525641),(1413,240187571330339487295050465325),(1414,16846201052),(1415,1144003374653358099),(1416,12617965749),(1417,38387121451959413991743506),(1419,14462598670296438546457),(1420,1008892082800541721),(1421,99516876472364),(1422,851263895946756120),(1423,6678464537692285845532),(1424,619028055092605133460583301276),(1425,986392784616530067),(1426,3556933651),(1427,972887482822967449),(1428,1040435979809628338),(1429,1040435979809603734),(1430,1031425481885761669),(1431,121507645989011),(1432,61662227387347947641569304),(1433,138004079018200),(1435,887299847174111366),(1436,1035934029986095206),(1437,1026941675816681613),(1439,103366241173677),(1440,135255098613938),(1441,8634121187518869881037),(1442,8302034753247350358161),(1443,1837528577391312941),(1444,4685905389769711788060),(1446,13758922909),(1447,14496342061),(1448,631424986976058851114905682072),(1449,11073396756),(1450,109413420777604),(1451,103915995889692),(1452,103907338846236),(1454,104465887043737),(1455,89070643503128),(1456,1153052360450842800),(1458,990911776400056467),(1459,139653412773990),(1460,4686022498752112484391),(1461,980486897386778786308576092185),(1462,6174646317),(1463,77380661150598405110907034),(1464,436897547668693017),(1465,1787984580960264210),(1466,138004145995878),(1467,138004146200678),(1470,1008906378532003860),(1472,990895282651873425),(1477,30240126902307),(1479,77077839575544566526607517),(1481,267424368257533037314429886468),(1483,1783483733065187404),(1484,1053965472939352160),(1486,30240126771225),(1487,15369576621),(1488,110512529711237),(1489,990912327162527901),(1490,3579019666808407171097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470949,get4 s2470949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0424384fb08a9 0x2d9a10ac0250086 0x12cc31e8a571582 0x46410a8505094a) (w 0x1f04243871300be 0x2ae202fc0250086 0x46652b87cd0456 0x133c24f8323010d)) (q (w 0x10c3e087130232 0x1c4c22580ad042b 0x2b602f80430f82 0x24243e48b670ff9) (w 0x67c28584b314ae 0xcfc0b1878b01da 0x10c3e084870e26 0x67c28540ed804a))) (q (q (w 0x3b408c82150966 0x1f04243805f015a 0x115202fc0250086 0x10c3e084f109ee) (w 0x198404c40ad80be 0x3b619f80430f82 0x46602186610f81 0x48c2598b45010d)) (q (w 0x248c190877b14ae 0xd143c082b510e2 0x121c08c87c90132 0x2dd402f80ad01da) (w 0x9402187c10e26 0x1f04243845480bf 0x42a056c0250086 0x2ec3bd80870096)))) (q (q (q (w 0xaf418f8321044a 0x24cc36886f701be 0x1c4c24384b90626 0x10c3e080c30ede) (w 0x110c328410b804a 0x12e404c87b9033e 0x17c085833f090e 0x9402187c10e26)) (q (w 0x15d43f88ab680bf 0xa8c3f687c50133 0x1f0425c84b314ae 0x42e061876f0086) (w 0x10c3e089b31351 0x12cc52b810b0f02 0x10c3e084a50972 0x17e02f875b015a))) (q (q (w 0x4415d88110641 0xc7415e88108217 0x1964085858b063e 0x237a085c6310cae) (w 0x1f0447487c90c36 0x2b208cc0250086 0xad42438119094a 0x46601280430f82)) (q (w 0x28cc0e584af0fad 0x1f6c46180cf018e 0x1edc091ca3b1402 0xeaa10ac0c30ede) (w 0x17f429d84b30c0a 0x16a45bb891d08aa 0x8543e281e50aea 0x9402187c1090e))))) (q (q (q (q (w 0x1d1408c8781042b 0xdd4061805f067a 0xcf410a87448233 0x17e02f83750186) (w 0x189407684870ff9 0xd9c3e4877b010e 0x17c3c0836906ca 0x1f043898119067e)) (q (w 0x2b202fc0250086 0x17c02187c10976 0x10c24387c080bf 0x2ce431e40ad804a) (w 0x1294186829b072a 0x1f0433380250342 0x30e02f87910086 0xc3414d87550729))) (q (q (w 0x2b4449844b0e26 0x1e440d086670186 0x9402187c100be 0x10e3108702804b) (w 0xbe419f860b1279 0xad456d87150086 0x1c0c01c8037006a 0x17e51087108087)) (q (w 0x20aa056c30b0e1d 0x30e2388033006a 0x1bf449789b70dc9 0x1400687010186) (w 0x183c01c870b001e 0x2b623880ad0086 0x2d7c23c881f0e11 0xe4019800f015a)))) (q (q (q (w 0x126413d40ad88e2 0x11b4234861909ba 0x3423880ad12b6 0xe40078005006a) (w 0xcac11940ad80fe 0xd143828847064e 0x10c040800f067e 0x100446d85fb0bfe)) (q (w 0x186438a84dd02be 0x11a4260807f08da 0x1962040c039006a 0x183c04040c38cc6) (w 0xc1c16740818086 0x5ec27640ed8bfe 0x57e06689c68233 0x2742046c17b0119))) (q (q (w 0x2b3c38242158652 0xbee00b829d82fa 0xc4e002800d001e 0x3340628a0f12c5) (w 0x1c040b6817b01fe 0xb94173825b0626 0x5c5af80430c1e 0x2b40078005001a)) (q (w 0xc8c07b87da8647 0x2d7c02183130e02 0x3cc3ed40f7801e 0x10c0078b5f01ee) (w 0x12f449f833681ef 0x1400682fa8627 0x3dc380800f16be 0x11644e883b681ef)))))) (q (q (q (q (q (w 0x20423e80050652 0x18645a842fb87ea 0x341a286e50c62 0xb5c01c800f000a) (w 0x7a438843238086 0xdea19bc565064f 0x3417d86fd0646 0xbee07b800f000a)) (q (w 0x1c141948b3f1531 0x1bd423782430bfe 0xbec25b889d0932 0x1fc01c80350802) (w 0x2d7c002800d002e 0x3b423742fb801e 0xd425284e70982 0x5c05683290072))) (q (q (w 0x3b60078005001a 0x7a458d82450e21 0x714006861d004a 0x71440e83268647) (w 0x15744348710864f 0xc9c38985c111ae 0x11bc26e8459073e 0xd40e283370646)) (q (w 0x1c2403f8039006e 0x3b6076808108fa 0xbec07b832915b2 0xd9612186f485f7) (w 0x3c002800d0ffe 0x1437e8b5f002e 0xd9e17d800f001a 0x186438a83450fc9)))) (q (q (q (w 0x129427384c108de 0x2d7c0218039006a 0x3c00680050dfa 0x2be40f78068870f) (w 0x1bd40a084590836 0xc8c23784c113ce 0x5c01c8035070e 0x3c5af8005001a)) (q (w 0x6ac040847d015a 0xd92034c07f00ee 0x1bf41b380690662 0x14006801705f6) (w 0x1fe07b800f16be 0x6ae03f87f10e01 0x1b6436685a900bd 0x19045c986270956))) (q (q (w 0x342c986390c76 0x2afc385800f000a 0x1c441488aca80bf 0x12ac36c86cd1442) (w 0x18ec3208b930c4e 0x3c002800d0c72 0x2afc01b80330e16 0x151c0fb8002806f)) (q (w 0x942fc85630d0e 0x1b24453857f0afa 0x129c31b85250e22 0x183c55f870b0956) (w 0x28f437241ef8086 0x3427388e90982 0xe40078005006a 0x101c0f742fb815a))))) (q (q (q (q (w 0x17c01b82fb0c6e 0x3400b870b0586 0x1fc3808a47000a 0x20423e8709015a) (w 0x6ac07b800f16be 0x1bd419387fe806f 0x1400680c90042 0x234c069405f801e)) (q (w 0x2d7c02f80030d2a 0x1c0415582a90bea 0x5c02180370546 0x940078005001a) (w 0x130401a846f0c3a 0x16d44b140038072 0xb6c01e803f0c92 0x1400680fd0206))) (q (q (w 0xaac15485f5001e 0x94001829d0086 0x11f423787090c3a 0xe401a84c1098a) (w 0x204002800d002e 0x183c056800f16be 0x10c01b82a30e02 0xf423e87088007)) (q (w 0xc9c346405f81fe 0x11f43ff8709066e 0x6406480210dea 0xb6c046896300be) (w 0xc55e864b069a 0x204002800d002e 0x183c056800f16be 0x1c0415582a90bea)))) (q (q (q (w 0xe02180370546 0xcc437e817d00d1 0x13044f386f50ffe 0x1b9430c803508de) (w 0x5c5af80030072 0x2b40078005001a 0x10c01b82a30e02 0x59c189840280bf)) (q (w 0x17c43e80ed0b1a 0x279c37a83310ffe 0x11bc30384c109ae 0xc37286190c62) (w 0xdc15082a30e02 0x10c01c803516be 0x140068017015a 0xe040847f001e))) (q (q (w 0x11a426089af0085 0x186438a8039006a 0xde001847b1242 0x1c143d88329108d) (w 0x18642608811006e 0xb6423d892108d2 0x183c01c8035001a 0xe603b80030086)) (q (w 0x20aa02fc14306f5 0xd406586fb090e 0x202c37a40338066 0x3c002800d0066) (w 0x10c15182c508f6 0x1c1400180390e02 0x1614683928007 0xa006c6191369))))))) (q (q (q (q (q (q (w 0x15d42f54003806e 0x18c452d400f8536 0x159c012403386b2 0xde2a183c0806b) (w 0x9201cc5430b99 0x147c01240438a32 0x1de2e0802480d3 0x9203fc5530049)) (q (w 0x155c01240818ab2 0x2b62ae8024811b 0x6f2064c5430419 0x15b401240ed8a86) (w 0x3fe30f802481ef 0x920d5c56f0049 0x185c01241bd8c3a 0x81e103802483df))) (q (q (w 0x92106c5210049 0x172c012429d8a9a 0xb6e2e1802485b3 0x9217dc3bf0049) (w 0x154401242018402 0x81610280248627 0x92104c2090049 0x15a40124323909e)) (q (w 0xcde46a8024864f 0x921b2c90d0049 0x82c012427384e6 0xd9e46b80248417) (w 0x92048c0910049 0x25040124387914e 0x9962a182648773 0x921dfc6d50049)))) (q (q (q (w 0x144c012426d84da 0x100e38680248783 0x9220cc5710049 0x22cc012444393a6) (w 0x11be3f3802488d3 0x9225ac9a10049 0x22e401244cf900e 0x1386594802489a7)) (q (w 0x92277ca6f0049 0x2cac01244f1951e 0x13de44b802489eb 0x98227dc56b0049) (w 0x220c01242618a86 0x144e2a1864e8a0f 0x9222fc45f0049 0x2c140124519905e))) (q (q (w 0x147e2a18982804b 0x101a290c543160d 0x12943ca44078c4a 0x702292c00311d2) (w 0xe744b58543918a 0x166c339454d8006 0x18a42c9853f0de2 0x190406681c50c4e)) (q (w 0x23944618abf0c7a 0x129437f854d0df2 0x1af41cc879512d6 0x153600186e5073a) (w 0xb0c0af86290ce5 0x28b443f863d0c82 0x15322a8ca3b157e 0x51c27345258a4a))))) (q (q (q (q (w 0xbd43b9454d898a 0x154e1d98ad685eb 0xc6c18c8027010d 0x107c12887cf044a) (w 0x18c08b81370f7a 0xc1998413083a 0xc6e2568640804f 0xc04344138b26)) (q (w 0x155e0018754810f 0x55a2acc0030e41 0xc14f41578006 0x1576001878a853f) (w 0x1ce22b3c0030f49 0xc3da45698006 0x15b600187b88ad7 0xd6a053c003014d))) (q (q (w 0xc4a8435b8006 0xfce00183f28adf 0x20ea1ffc00307fd 0xc1fe45718006) (w 0xe76001839c87fb 0xa3a1ccc0030731 0xc3de428f8006 0x1706001894c8aff)) (q (w 0x1fa22e1c0030f31 0xc40045cb8006 0x174600188328b9b 0x217a2e9c0031095) (w 0xc17445d78006 0x176600188be85d3 0x1272304c0031379 0xc4f4449d8006)))) (q (q (q (w 0x187600188fe8c2f 0x2cda30fc00314b9 0xc454464d8006 0xebe00183ae8c9f) (w 0x2bd2117c003045d 0xc14146518006 0x19760018a8c8507 0x20a09ec0030279)) (q (w 0xc02a40838006 0x15e001805680ab 0xd72058c0030161 0x6f430340038006) (w 0x89c123812686bb 0x62c2bf41278022 0xfea30fc0b10c3e 0x394043405f80be))) (q (q (w 0xfee19f8a9a81cb 0xc82339c2bb10b1 0xda421946818aae 0x1a5601b8a348d1b) (w 0x1a8e4048ae905a9 0x232368c47d0645 0x1dc32a46d58356 0x28623f80a08dbf)) (q (w 0x1bde17f82ad1659 0x5a37dc2fb01c5 0x195a380c2b10566 0x2d32381c1ef00ee) (w 0x1552382caa114c2 0x20d438283f5096e 0x1d041968575156e 0x1b2a2aac7290196)))))) (q (q (q (q (q (w 0x23a4442848f081e 0x189446d86491422 0x10c28346cb8386 0x1fb43df4709806a) (w 0x1c3615187090e17 0x18940e18b690d95 0x1b2e0fa870d0f86 0x26c42e284151541)) (q (w 0x2832386c5c51276 0x15ac38680550c5a 0x2a822b5c6630c32 0xa402983a9156e) (w 0x164c5a38541091a 0x2242b587c3110a 0x1ca406b88c10cf2 0x15d410c821b061a))) (q (q (w 0x7dc0fa87af0536 0x20e4365899d0f7e 0xa60e182a305ca 0x1e341bd814303d9) (w 0x230c0e281cd0052 0x1d5c0e187af05ca 0x14741ce40298546 0x1d5c151870a81af)) (q (w 0xea65208a6083db 0x226455b853d0ce6 0x10c2ba88c3038a 0x7142c983868ad7) (w 0x1f0c31288c30c76 0x29822b5c1ed0ad6 0x1f0c30c845711fa 0x7142528ab711d2)))) (q (q (q (w 0x26e401b88c304f6 0x16e2339c57508fe 0x241c2aa467984be 0xa8c1a2878d058a) (w 0xa40f6856b0ce6 0x30c26b87048aab 0x32c55b8a0d0e82 0xa8c46182c5038a)) (q (w 0x7043c686190e52 0x19cc39485550f86 0xcfc0f685750ad6 0x1d02014c2d70052) (w 0xb2415c80cb0ba2 0x185c53481c5002e 0x251c494857503fe 0x7b618086630536))) (q (q (w 0x214400b80bb10cd 0x2a04043858b03d6 0x7fc49481ed1436 0xc0414d8663128e) (w 0x15d439480290efa 0xdfc11c82c88177 0x1d044be80cb0f3e 0x284a0f5c9430f5e)) (q (w 0x253c3828369171e 0x2ec3c682b503d6 0xa43be87570c36 0xec41840bb8e52) (w 0xc0414d81450bae 0xcfc5b5878d069e 0x123c3a088db157a 0x28442ce86cd1402))))) (q (q (q (q (w 0x1f0c31288e9110a 0x15d44a186b90176 0x1df43ab81c30f5e 0x1efa05dc7290052) (w 0x2ee3ab80bb145a 0x13ea0f5c5cd0ad1 0x213444487c305f6 0x26e43df859b039e)) (q (w 0x1d5c05d847112aa 0x1df205dc0290efa 0x7b605d80290d1a 0x21820ffc6950ef9) (w 0x3a40ff830301fe 0x273c3be81c303e2 0x2b9401480bb03da 0xa63ab81ed0f86))) (q (q (w 0x1dac15682ff13ed 0xda45ae40bb8052 0x7c20f6c0290ed6 0x2ec0f687c30c16) (w 0x7c418489f68177 0x1dac05d877d0c1e 0x129413d41ed8052 0x1dac15781ec83ff)) (q (w 0x2b9c3b541ed8052 0x12bc5b643038052 0x1e9c0e288ea8613 0xabc2f9848905a2) (w 0x1dac31d830b0fba 0x674496434f8052 0x172c2ee80908aab 0x14f429d822104c2)))) (q (q (q (w 0xac438080450aea 0x7a416886050c06 0x1dac18581ed0176 0x166c1a740918052) (w 0x2463ab80910f7e 0x2ee0148acf0ed5 0x119c32d803700ed 0x76418382d083db)) (q (w 0x15cc42142618562 0x15ae18386a2869f 0x198c56981eb0215 0x17461a285ee83d7) (w 0x81c3be81c10f86 0x24439480bb0f1a 0x1e3443781c08baf 0x1dac04887290176))) (q (q (w 0x25fc44445dd8052 0x1efc15682fd0b36 0x1e343ab85dd0382 0x1dac04887290176) (w 0xb422ebc5d70052 0x2c6230bc2ad05fa 0x1ca4014876b0ffe 0x2ec3c683450122)) (q (w 0x185c3be85d70f86 0x1dac2eb87c30606 0xe441e43038052 0xeb41d8826700f6) (w 0x22142c9854104ca 0x2adc2ee87c30cd2 0x1dac05d81e90aea 0xbf447d42658052)))))))) (q (q (q (q (q (q (q (w 0x21343e181c1055a 0x1ca43ab82650f7e 0x1dac05d878d0122 0xe1a132c3030052) (w 0x1efc2ebc1e9159a 0x994014876b14fa 0xda417e82f08bbb 0x17743e181ef0382)) (q (w 0x1dac15782650606 0x1ca405d878d0052 0x255407e40298122 0x2ee46280288123) (w 0xb142fa85d50c75 0x2e7c04842658196 0x40a048c0f10052 0x1f440478b9f12aa))) (q (q (w 0xdfc1bd8257029a 0x2440788029046a 0x32c3d782650f7e 0x25f43a080bb0ed6) (w 0x16145538aa08123 0xa403188450492 0x91c41380168177 0x1e5c05d82f18052)) (q (w 0x3c404880290522 0x244014833306ea 0x2ec0f182f08177 0xdd401480f10122) (w 0x2ee07088668123 0x75c0f1801711da 0x1ca40f88029038a 0xbc60e183750122)))) (q (q (q (w 0x5c55d80630501 0x91c55a856d1412 0x5a181c0290666 0x7d45048217008a) (w 0x3543cd82e7067e 0x1d0412383330606 0xa43d782a30246 0xdd4048872903e2)) (q (w 0xcea10bc1c305e2 0x85c3be82b506d2 0x1ca40f880290522 0x85e0e183750122) (w 0x72c173812314b1 0x1ebc46182c5003e 0x1a3a173c2a30386 0x230c0e5801f0246))) (q (q (w 0x1df40fa82e685e3 0x1ca43df8217060a 0x193c43942e78122 0x2a4414085db010e) (w 0x11403188450436 0x91c1998a09002e 0x1ebc17381230e82 0xdd40f880290522)) (q (w 0x85c182877d0386 0x48e04887290f7e 0x230c162805f05c9 0xcfc02fc2a30386) (w 0xc143be87af0246 0x24439487bf042e 0x85c182877d120e 0x48e04887290f7e))))) (q (q (q (q (w 0x41c082803708d9 0x864384821b00a2 0x24439481f10522 0x16a42fe81c306ea) (w 0xa409181e50aea 0x89c3ba824c820b 0x1140258017048e 0x6b44b441078052)) (q (w 0x5c06380cf0112 0xccc01687410eea 0xb6014824b049a 0xb411383b5002d) (w 0x17c1a083430fb6 0x41c42e83050efa 0x24439482910f5e 0x7942ba891d0b52))) (q (q (w 0x2ea016c0290246 0xccc3ba4107860a 0x324125824d00f6 0x44237810701da) (w 0x1ca40f88291005a 0x24740e183750122 0x48c2d4857503ca 0x1daa008c1050052)) (q (w 0x460148011118a 0xb65c081570275 0x15d4125826b0bc5 0x2b72048c1e50b52) (w 0x20c11785ab0b46 0x2e8a041c0290672 0x16ac2d18aa11732 0x173c00b41058052)))) (q (q (q (w 0xa340418105108a 0xa4123878d0672 0x1f6455140178022 0xa8c0e180110f1a) (w 0x4165ce87288107 0x155c3be80830efa 0x443c6833f06a6 0x2df2041c0170e82)) (q (w 0xe3439483010196 0xcac146808312c2 0x1d04008878d0052 0x4143a04083802e) (w 0x1162082c77d002e 0x10843ba8007113a 0xa3416181c50502 0x1e3419582a3002e))) (q (q (w 0xc7401482250022 0x18240ce8385044a 0xa3408280570316 0x443c680290656) (w 0x94202bc77d0106 0xa34442859316a6 0x41601480110f1a 0x32c08286630f85)) (q (w 0x1d040ce809d0e52 0xa341a9838f002e 0x1e34014832b0602 0x54c424409d8022) (w 0x17ec438410582aa 0x4140d380870ace 0xd4c15a8301013a 0xcac00b808300ae)))))) (q (q (q (q (q (w 0x5e008878d0052 0xcac00b856b0ed5 0x46008878d0052 0x9fa00bca5500a9) (w 0x1bc035814506f6 0x187a014c101110e 0xa9c35f40558656 0xb0c1648021054a)) (q (w 0x15e46c85991446 0x1be1ea83cf08ad 0x1b22041c7f907a1 0x272c2d7409d8422) (w 0x41647484a70956 0x1e5c42285a30475 0x12ac27641078522 0x47c55441238872))) (q (q (w 0x9f40358a0a82af 0xfbc4a186e30d6a 0x12ac2538b970cee 0x26041bf87e504ae) (w 0x1b220c5c17d08ee 0x154431484091286 0x190431e84ed1456 0x26041bf87e50316)) (q (w 0x27f20c5c47702fa 0x6764c08a2b0956 0x69e214842d0a89 0x7c61d6848508ad) (w 0x45c26d80e702c9 0x84623b8b7082cb 0x59c0b985690e79 0x44215842709d6)))) (q (q (q (w 0x8443c487bb0e4a 0x444e7872508ee 0x158c3d1897303e2 0x69a10bc1c3034e) (w 0x70c10b87b30ac2 0x9fe0e18972842f 0x1f6c161801f03a9 0x1eec01b800c83ab)) (q (w 0x143c3d981f104fe 0x1fc41a7400d842e 0x143c3d985f70a1a 0x21ec27241f1842e) (w 0x11cc10bc42b084e 0x158c23983c7073e 0x3400881f10f46 0xb12006c429084e))) (q (q (w 0x25cc3dd412b8256 0x11fc43684e483e3 0x844392842b084e 0x4ac39e85690f12) (w 0x10ac21384e50f76 0x4ae239898102ce 0x13ec226846515b5 0x1dc1518779040e)) (q (w 0x4ae3dd812b001a 0x1de453089df1425 0x1c242d0851903ea 0x3403b812b0086) (w 0x109c1e342118f76 0x4ac1cf84730852 0xa8c3f883868257 0x10c10885190ef2))))) (q (q (q (q (w 0x3409585650f66 0x4ae0e189730f76 0x4413f85df0f75 0x7941c3412b8256) (w 0x6f417d80808423 0xa3614d839284ff 0x54009800b0d79 0x17342e2803285cf)) (q (w 0x42019c5690cc6 0x66c0084303890a 0xcee33280108337 0x421a7c4870021) (w 0x66400843cf8cce 0x6560ca80108333 0x421eac4bb0021 0x12e400843ef8cc2))) (q (q (w 0x10ae22080108843 0x42216c4d10021 0x13540084441899a 0x12162798010889b) (w 0x42223c4470021 0x122c008444b8896 0x122e27f8010890f 0x4223dc47b0021)) (q (w 0x68400844b989f2 0x12ce25980108343 0x4225dc4fd0021 0x63c00844cb8996) (w 0x6360c68010831f 0x420c4c1890021 0x67c00841a38346 0x13362858010833f)))) (q (q (q (w 0x42268c5010021 0x140c00844d58a0a 0x46284801089e7 0x99a26ec4df09b9) (w 0x137c25f426789be 0x6a626f81a8897f 0x245226fc4df0cd1 0x12dc55244f98aea)) (q (w 0xe180800289fb 0x155227fc4830df5 0xda45b74501861a 0x11d623a8a1c8a07) (w 0x5220f5c35903d5 0xfd45a141498c26 0xae25b802a87eb 0x2a282c6151181))) (q (q (w 0xf7e1f083df0822 0x267a208c4470bd5 0x1342284c619085a 0x285a285c4d50152) (w 0xc0c4dc451985f6 0x10ac21084d08aa3 0x15a630589728aab 0x267a2b5c4b308a9)) (q (w 0x1eec2b582e70c32 0xb9e23d85550ad2 0x15b6305842d0f75 0x69a2e7c42108a5) (w 0x10b40f841a78a1e 0xf720f8c2e70ada 0x132c17d83b9075e 0xea2173c4470606))))))) (q (q (q (q (q (q (w 0x1eea012c0250086 0x7c60f8856907de 0xace15982b10d79 0xeb43d185630049) (w 0x25cc3dd82b3078e 0xeb41da87a308e6 0x7c42148427073e 0x85e10b81f08567)) (q (w 0xea610b847108ad 0x265c0f842b38566 0xf74252843487bb 0xacc3b3812b0f46) (w 0x11dc20c872487bb 0xeb400681f107ba 0xacc3b3812b0f46 0x4ae2b081a6801b))) (q (q (w 0xbec1dc88fd075d 0x69e23e8455037a 0xea400687b30256 0x85c1cf83c68257) (w 0x4ac3d184730aca 0x10a4213800d0f66 0x234c53b400d83e2 0x183c3b3877914c6)) (q (w 0x1b400685ed0386 0xfa41f2807300e2 0x29d2006c1f107d6 0x7a4411406d83d2) (w 0x1ce250860680e3 0x1522095c05d0aad 0x133a0f8c5f705ba 0x10ac2664217840e)))) (q (q (q (w 0x10600680408567 0x1a9216ec00d06a1 0x3433a4351801a 0xf1e00686cc8753) (w 0x1d21eec00d0d05 0x343424075801a 0xfa6006867a87cb 0x1a421f5c00d0da5)) (q (w 0x3433b4419801a 0x10a600686ce884f 0x203a250c00d0d91 0x344c444cf801a) (w 0x15b6006866c8ad3 0x27ea2edc00d0d61 0x344f745dd801a 0x17b600689fe8bbf))) (q (q (w 0x2a122fdc00d13d9 0x345434615801a 0x198600689f08c3f 0x6020c1c00d0305) (w 0x3435d4181801a 0x199e00689488ccb 0x2b8a288c00d0a21 0x345854669801a)) (q (w 0x19ce00686888cdb 0x16ba33ac00d0fa1 0x344c945af801a 0x19ee0068b168cef) (w 0x1412341c00d13d5 0x345a44505801a 0x1a260068a5e8d0b 0x2d1a346c00d0fad))))) (q (q (q (q (w 0x345d24691801a 0x10f6006843c8d2b 0x772351c00d11a1 0x3420341dd801a) (w 0x1a960068b12880f 0x1752315c00d0c55 0x344cd45d5801a 0x99600682648d63)) (q (w 0x17a178c00d05e1 0x3404e405f801a 0x4160068104813b 0x269a006c00d172d) (w 0x9d42ae8379089a 0x1b041e346b587de 0x1aee25586b9874a 0x4fa28cc1bd0a31))) (q (q (w 0x1b7a35ecac7127e 0x3fc30346c983de 0x3dc17346cb855a 0xb9e0de82fb142e) (w 0x1b3621084b30475 0x1b3e1d68435111a 0x281a369c4b30f95 0x47c01646df956e)) (q (w 0x15f4250402d8c6a 0x3fc10b46e3881e 0x17e405b82c4842f 0x70c5108529054e) (w 0xe3c0d185568df7 0x1562380c32b0162 0x10b432c47058c62 0x15e4208470b8c32)))) (q (q (q (w 0xe403d82668823 0x3d61a280f48e1b 0x21a387c341099d 0x179a0c7c18f0346) (w 0x182c46d47118aba 0x6f417d88fc8e27 0x1c8603b84b48e2b 0x1962392c42d08cd)) (q (w 0x8621b8c371089a 0xbf410381ab0522 0x68c001472783c2 0x224282400386b6) (w 0xca40f541a3867e 0x141622086c883d7 0x14ec2f1826f11c5 0x1cb62ab831e8e53))) (q (q (w 0x1ce625584a70cd9 0x1b239ec199010d 0x84164406d8616 0xa2406447418046) (w 0x11411b86f7043a 0x260f4830b0012 0xc2c022c1e913c5 0x1bde2cd852e843b)) (q (w 0x2d3a3a2c30b13c5 0x1d140f0875d0912 0x171a3a7c21d0f8e 0x7143a787ad0aca) (w 0x1f1c3a281e10eba 0x106457545c7843a 0x15e422383e28e8b 0x1a441f88a9687c7)))))) (q (q (q (q (q (w 0x9e41f48a111402 0x5c41bf898f0902 0x1d3e3c185c70e5e 0x1d1a3aac7470eba) (w 0x1a543a7875787aa 0x1d743c185c70e5e 0x1d723adc793118a 0x1d3e3c9874f167e)) (q (w 0x79c532811b0d79 0x1d3c3a387ff118a 0xcc43aa474f855e 0x1e4c3ad874f065e) (w 0x1d560f48ab68e9f 0x102e18383290815 0x102c3c9474f8e9e 0x1d6e30b874e8817))) (q (q (w 0x18841ad89010ba5 0x2bf4458874686b7 0xbf444484e1067e 0x1cbc205874f055a) (w 0x1d742cd81c50b8e 0x1d6c0f487c703c2 0x116418183b68817 0x8ea003c00708aa)) (q (w 0x4f609e84b7097a 0x107c11d43b78f26 0xcac1db8315023e 0xd542e683570afe) (w 0xd563c9855700ba 0x1f1a141c5a30505 0x1f6c0638b9f05e2 0x17ec3e342f18eba)))) (q (q (q (w 0xc14110885d038a 0x3c402882f10f06 0xbc63ae82910af2 0x17d43e385d50c75) (w 0x1cbc06582c5173e 0xbc611a875d05e2 0xb1429780c70c29 0x17d42f986270c52)) (q (w 0x1eb21abc5650c76 0x23640e5835705e2 0x2804512809c85e3 0x17ec1abc5990b2a) (w 0xbc6516875d05e2 0x31c20686150d7d 0x18a4162852f0c82 0x18ec2fa85f30c4e))) (q (q (w 0xc0c36684cc876f 0x1b94591823a883f 0x94412580630456 0x1b922e3c247114a) (w 0x8ec123811b004e 0x90409e4027823e 0xd54013832b063a 0xa542e3413d86ea)) (q (w 0xcac09e87f50aae 0x12740958138827b 0x4f420e823b0932 0x9e1958027045e) (w 0x47c11282e90475 0x8bc0a985cd026a 0x9e013832b153a 0x243c37280630505))))) (q (q (q (q (w 0x91c01383f70802 0x278400640278656 0x23642ca82c31446 0x1d7c02c87348257) (w 0xe1e7800280b3 0xa6c00183cf071d 0xd1402f40038602 0xf3c0d083948273)) (q (w 0x54e2be863a827b 0x44a04ac09509c9 0x139a0d0c0510912 0xa6c1c64095812a) (w 0x8ee19489c2845f 0x139a120c30d045d 0xa320c0c0950302 0x111c2664283879e))) (q (q (w 0x50c33a428d8606 0xd5606a88c885d3 0x1076106820104fd 0xeda24cc2550ce9) (w 0xd3c22a435786ae 0x9e413b83a8893b 0x74c0e5835689cf 0x63404343578bf6)) (q (w 0x734346418d833e 0x186439245c79422 0x53c3f945cd88f6 0x4ac37d85ec829f) (w 0x1594255863b0b2a 0x121c08845d38c7a 0x15d43b6448780a2 0x1c9645a834e8d7f)))) (q (q (q (w 0xd3c07483050f41 0x12c0cf81108e9f 0x58c01b89268223 0x4443c28087090e) (w 0x290c4518203040e 0x3a4182834f0e9e 0x13ba088c4330c42 0x71429a4163855a)) (q (w 0x67e0cf892c890f 0x1152277c25b06f1 0x56c251453588f6 0xf3c0c7839482b7) (w 0x2e605c844e8e9f 0x25c2227c16109b9 0x2d640158ad508be 0x1d6e15782bf0252))) (q (q (w 0x11540b084dd07a9 0x11f417d832308ce 0x4a45ac802b0eb6 0x2034289475b857e) (w 0x11f43ad81c51372 0xe7c28981bc8eb7 0x1d6c23e89b908ae 0x7a44c8875b838a)) (q (w 0x25c43268b4c8ecf 0x7bc22f83370ea6 0x149219bc6310056 0xc943a6811b03ce) (w 0x181c28f81bb10fa 0xabc3188619066e 0x1c6415f812916b2 0x133c4bc81188377))))))))) (q (q (q (q (q (q (q (q (w 0x16542a684c30b6a 0x129431288db0c92 0x22241cf83a108b2 0x257208cc60b103a) (w 0x46c58d406980d2 0x12f422c802f0d7a 0x4640de806912e2 0x11ec38c81bb0eba)) (q (w 0xabc0e2875908fe 0xafc0948b590056 0x1d9c238875b0ea2 0x25c4231894e8233) (w 0x46c09086bd097a 0x4640ef81f30db2 0xabc5ac802b0ece 0x119a08cc129057e))) (q (q (w 0x6ee17d8323089e 0x2bca0efc3ef0e05 0x1c2a0f9c7490912 0x10844b8433787de) (w 0x113e3698435129e 0xebc28980ff00d1 0x115422b84b3073e 0xc0c4dc8617038a)) (q (w 0x2c445ac8243055a 0x1d340f987190e92 0x107607b841c83e7 0x2d5c22fc72508a9) (w 0x1d241b988e9094a 0x1d7405d8b1a86e7 0xab417f82d106e6 0xdc14e40bb8e92)))) (q (q (q (w 0x10b44b5865f08ce 0x1d7430d863108f6 0x90c0f988b1067e 0x1c643a48a630e62) (w 0x1ffa14ec74d0176 0x22c439882ff8232 0x25c10783cc86e7 0xdfc2b18675007e)) (q (w 0xd241a3817109c2 0x2c441b98b57067e 0x11e415688e9094a 0x1d4405d8719053a) (w 0x2ee3a6874903e6 0xcf451783ef0215 0x15d415f88350e62 0x90c0a5873083e7))) (q (q (w 0x52e3a6873f0e32 0x140c2c5811b1641 0xafc0a583ef14fe 0x7cc2928631056a) (w 0x2ec3ae861b06d2 0x52e39f87190e9a 0x1d740a5851d12d5 0x2b841528a0e8297)) (q (w 0xeac22c41f3957e 0x191c2608621154a 0xad40e184a70dc6 0x18ac39886250a4e) (w 0x1c6444288e9094a 0x1d3405d814b0e7e 0x52c47484a50a6a 0x18044d28538853b))))) (q (q (q (q (w 0x15d44428593053a 0x1884227414b8296 0x11c423b84790ea2 0x1cfc38c82b50296) (w 0xa7612e81fa8297 0x15221b9c47108b5 0xeec14ec545053a 0x2afc33786c30d52)) (q (w 0x70c40e81d30396 0x113e287856108f2 0x11dc1738373073e 0x2ec16b84790ea2) (w 0x1cfc38c814b0eb2 0xf54132873086e7 0x1c6405d837308ee 0x9960a587590e7e))) (q (q (w 0xdce0fd825b14a5 0x96612f825906f1 0x9d42c984470bc9 0x16e41bf88850d4a) (w 0x151c2d882590cee 0x72c33786a906e6 0x1584287805703a6 0x2dcc3778a3b0786)) (q (w 0xbe21b9c1c3157e 0x9f419f808f13f2 0x1d3433b837f06f6 0x99439f8719056a) (w 0xfbc1b242f98d66 0x17bc223875d06cb 0x118e13a82570fca 0x1d74281c63103bd)))) (q (q (q (w 0xde44c5833f068e 0x3fc10382f908c6 0x15e455f8b7306e6 0x1c643a680bb05ae) (w 0xdce0a587590e7e 0xa2229c47b08a5 0x291c04785f9054a 0x19dc2b6850f06fe)) (q (w 0x191c55e88db0b6e 0x1664258848f0922 0x189444288e90d4a 0x1acc51d856506ae) (w 0x2afc5b986ef0dba 0x9642dc40298386 0x7d44a2820688c7 0x151c51484ee8a27))) (q (q (w 0x1dc50a44ef8a1e 0x2b6c17c84ef09f6 0x28ec2b284630a26 0x70c55f8b730dde) (w 0x1d7431883690c36 0x9941b987510052 0x1cfc38c814b0eb2 0xa616b874d0176)) (q (w 0x29844b885a70a7d 0xa3205dc2310372 0x52e1e7819b07aa 0x11820ddc47d0375) (w 0x118439842318c42 0xa44d58719145e 0xbe654a874e84cb 0xa4180862104ca)))))) (q (q (q (q (q (w 0x9960148375104a 0x99613283530051 0x9943a489850051 0xa413287490652) (w 0x1c603889028053 0xf1a132c2ab1231 0x14d2194c6270c52 0xcc3a6437387aa)) (q (w 0x1c62230c0290382 0x1186230851384f6 0x1dc2aa893b12e1 0x186421683ef133e) (w 0x14fe25989708a3f 0x186423380370a3d 0x11cc23883c3085a 0x16e634f89130b4f))) (q (q (w 0x4e439884610eb9 0xa43a5874d06ae 0x1af645a875c8d4b 0x1c2236ec0c706a1) (w 0x9405f86d9037e 0x18642518b51006e 0xa413d83c309ae 0x191a012c62f076a)) (q (w 0x130431e863b0dc6 0x181c28e85c312b2 0x1d2c3078625134a 0x170424685270052) (w 0x2fe1da80250eba 0x132c2b780ef12b1 0x10ec4ca40ef88f6 0x191c275834d0b66)))) (q (q (q (w 0x13f426088db157a 0x183c09186bd0e62 0x16e43ae8625091a 0x2ac20dfc0290e96) (w 0x13f419684c115a2 0x5cc0be87310e9a 0xf0c30780ef037e 0x1d2c13d87190eba)) (q (w 0x2fc0de85ff0052 0x181a012ca61004a 0x116205fc51d0576 0x7043ae4025804a) (w 0x185401e83c881df 0xb8c1de82a90ce2 0x9742da86c513ae 0xd2c2618649078e))) (q (q (w 0x11cc2b2860f12ee 0x42406a879a837f 0x6e44ed86d88213 0x126c4b88633063e) (w 0x46419f8455097a 0xabc3ff8b590056 0x682015c7490252 0x29c00841198616)) (q (w 0x8400e81028373 0x13140a8401d874a 0x17a010c0d90292 0x288403e40d986ee) (w 0xf941d486af0cde 0xa8c4648839029a 0x52618186d280fb 0x100425980250ea2))))) (q (q (q (q (w 0x230c0388748829b 0x15cc1d68541038a 0x1c629380290e96 0x189c0bb81230941) (w 0x12dc31e86410e62 0x1d442dc8025094a 0x1234200852700e2 0x26e43a84071829a)) (q (w 0x1d420a6c47108e6 0x19042528025086a 0x9620080710b26 0x234c32086270941) (w 0x101425e87311402 0x12942b9888d12e2 0x9429383ad086a 0x5462ba888c80e3))) (q (q (w 0x5441da88770db1 0x146c2c887190176 0x25c425f817d0b7a 0x18a425084050246) (w 0x164c2c0875d0c46 0x149c32088e90c7a 0x12940388751004a 0x1f941a280ee80e3)) (q (w 0x1d2c038827b0e32 0x1422038c14d0052 0x25c43ae80bb87de 0x9ec252842111d2) (w 0xdca012c071004a 0x18c419b40ef80e2 0x22c419f83450eba 0x9438c80ef0e62)))) (q (q (q (w 0x96014874b00e2 0xfbc26088db0eb9 0xdec0b3828d09e6 0x111c18184a50c1e) (w 0x1c6014874b095a 0xcfc1a281df0eb9 0x1342077c0290e96 0x10b405d85550a7e)) (q (w 0x1c4474412387de 0x111c091875d068a 0x11c4014874b0e62 0x1b62038c5b90ea2) (w 0x13fc03b804709e2 0x18642af856105f6 0x204c0aa81a8829b 0x1d2402881190616))) (q (q (w 0xd0433a83570112 0x5341bd837f0686 0x90c38c88b50eba 0x16e43a8807102ee) (w 0x943ac873106ea 0x48a038c0290e96 0x10f2091c47d088e 0x19041bf8409012e)) (q (w 0x48c256817709da 0x1c42a78a010786 0x19d20a6c731004a 0xcdc25688b71516) (w 0x54619f83430682 0x147c216803708cd 0x1d440a887e108f6 0x1cc43188619029a))))))) (q (q (q (q (q (q (w 0x1c6014874b00e2 0x12bc0498169099d 0x23a42f7837b14d6 0x1d741a286251122) (w 0x1cc4500854f00e2 0x1c601280290e96 0xdec12a809305d1 0x1d2441c879b06f2)) (q (w 0x1d2c0a6c07105fe 0xd0c33a41518052 0xa43a581510682 0x1d740e0851282ab) (w 0xa43a58151068a 0x129427683d48353 0xddc0aa80970352 0x144a0aac15100e2))) (q (q (w 0x10642ee867b07aa 0x18f432086290b32 0x5441a080710eb2 0x5541bf80250a9e) (w 0x1d220d4c0290e96 0x3bc2b086a511ba 0x1c4012875906ea 0x5441a2875d0c62)) (q (w 0x1d2c0aa837f02ce 0x3be0d484a50052 0x3bc25584a70bb9 0x942a781550352) (w 0xaa077c0290e96 0x1c4014874b00be 0x3bc2d3875108e2 0x48c3a84151867e)))) (q (q (q (w 0x592091c0ef0b4e 0x86c14485cb0c9e 0x144347826503ea 0x7c0e281cb0af2) (w 0x1d2c30787db1186 0x4a401287590052 0xac23b871902a2 0x169c3a884710246)) (q (w 0x532012c07101de 0x1d2c012875d068a 0x2a4c1e340258052 0xb0c47486fb0a52) (w 0x189444285950b32 0x1c6151860f0057 0x19aa077c0290e96 0x2b1c08d86d9035a))) (q (q (w 0x32c0628731065a 0xec41da827b0e32 0x23a400f84a508b2 0x3bc3ac87db0586) (w 0x1d2c15180250e9a 0x6f40dd40ef8052 0x11fc26b81ec8247 0x27420284bf0c32)) (q (w 0x1cc406580c70e32 0x189c314803306b2 0xb0c3ed863d0c82 0x198c014874b0546) (w 0x943a680ef0eba 0x14244b8409d894a 0x198c04e84210966 0x943a680ef0eba))))) (q (q (q (q (w 0x118451f8718813b 0x3bc3ae809d04f6 0x276014874b0fb6 0x1c6406580330e61) (w 0x1d3441285790526 0x274077875d004a 0xa8c16181c5058a 0x178a014c0290e96)) (q (w 0x48a019c8250af2 0x15cc47a409d8e2a 0x3be2238149086a 0x1d240128acf0e99) (w 0xd3401040258052 0xaec447402182da 0x2ac13340298c66 0x48e0c4873c8157))) (q (q (w 0x2c0c2fa81cd0585 0x7ea0a6c6a30c76 0x97c513415184b6 0x143c2b286f682ab) (w 0x18e42a7874482cb 0x8d4293859b109a 0x5bc0bf83e482db 0x6b624784ea8353)) (q (w 0x5b60b283a102d9 0x13920ddc4c313b9 0x7ea0efc4970926 0x13920d9c1b31376) (w 0x10620f6c4950922 0x10620efc1df0c4e 0x6cc2fc81ed1422 0xf140ef85470746)))) (q (q (q (w 0x5941d0816d0a8a 0x11cc30685650a1e 0x6b60d684ec8367 0x6b40b7817f0751) (w 0x1aac3568a1107d6 0x15141e283a10366 0x11cc0b2850f02da 0x7ea0b7c60d0aca)) (q (w 0x166c450866d0392 0x5bc35481a9035a 0x5b42a28547078a 0x143c2b2860d08e6) (w 0xde20b2c1650742 0x59413b850f02aa 0x1dc20b2c60d0aca 0x163c3b8416d8816))) (q (q (w 0x119a0b7c84d0816 0x17340b741ad88f6 0x5be0b283c3006e 0xe441cb8363053d) (w 0x202458f82d48367 0xa1c1c741c9905a 0xc340d9860906c2 0x77e14b80248367)) (q (w 0x920f6c4ad13b1 0xa54012425b8656 0x18c41ac865684bb 0xd7415e86f8850f) (w 0xf92144c6310806 0x1a7a149cabd012a 0x2ec4ba4297920a 0x11c422a84b30842)))))) (q (q (q (q (q (w 0xa5c3b842e988ee 0x12944f242e985d2 0xbfe22b8455073e 0xcde33684ab16d9) (w 0xd36501834b8902 0xe463b685650ec9 0x50c1558b0109cd 0x141c0fa82e105c6)) (q (w 0x183c1bc837b0d7e 0xa220a1c0430a4e 0x18c41b382df155e 0x1dc40a1833f0086) (w 0x50e07887610ba2 0xe7c1d0867308a5 0x17cc31484a50a5e 0x166c2b2863b0c82))) (q (q (w 0x1c6a144c7611422 0x17443b881430382 0x1db43b082d7046a 0x16ba0a1c7650512) (w 0xdec0a3859d091e 0x2214389889111d2 0x51e30783450c4a 0x51c3b880370b99)) (q (w 0xcda0a1c7610286 0x1d8424081431406 0x4405385ea8287 0x111c181842d0cb2) (w 0x186440b866d07de 0x166c2ce86230c52 0x190431e87710b26 0x1342008c48111d2)))) (q (q (q (w 0x10d43b640a787de 0x111c05341478b36 0x22143b8842d014f 0x442528303028e) (w 0x12040a180110e72 0xfc41f540118ec2 0x19a41f48a010d22 0x50e1bc82791422)) (q (w 0x3220a3c1c511e1 0x1ec05281b7836e 0x1054144c2670b76 0x79401242df8bd2) (w 0x836106839c83cb 0x5400580130735 0xa54195839285c3 0xcae2ba8ab2852b))) (q (q (w 0x22f219bc73f0ebd 0x200c01243678c1a 0xe6e2e08606872f 0x14d21d0c5a90049) (w 0xe96312863d094a 0x9438d8b1d0599 0x29ac1a385ee859b 0x199c1bf43478c4a)) (q (w 0xd1c31281050d62 0x1a0c2be8a82820b 0xde41bf817f09c6 0x192a1e2c4ab0c16) (w 0xf26305837709c6 0x5042a980a90ab1 0x2d9403283f30cba 0x91c15a8ab11662))))) (q (q (q (q (w 0xcfc1a2871d0666 0x941e283c906f6 0x1c5c2528593020a 0x234c501863d110a) (w 0x1b22054c625074a 0x6e21e2c3ef085a 0x6e6216870b0606 0x245a1e4c0a90e3d)) (q (w 0xe7c1d7852f0b7e 0xace0c682b287d3 0x11521f8c95f0049 0xba438d443b87aa) (w 0x118639f8772887b 0x9224ac39908ad 0x112404342498492 0xf8403f808104de))) (q (q (w 0xc8c07381bd05f6 0x11dc38e84730eee 0x13fc10680f708e2 0x1c742398777037a) (w 0x3dc023408188ee 0xb6404e845a808f 0x82413f80ad07b6 0x1bfc1068081009a)) (q (w 0xc8c27f80e7008e 0x1c7423882fb037a 0x11e239877708ee 0x13652484b710a9) (w 0x1dfc51685fb0e6a 0x280436e4081939e 0x13439a83b711ca 0x2044b681cb03a6)))) (q (q (q (w 0x1dfc2b08a2d094a 0x74c36e404d939e 0x23943208a010396 0x28b425685fb12da) (w 0x11c402684548103 0x11cc3bb84770e3a 0x2bbc39a4047808e 0x28b4012808103c6)) (q (w 0x1ddc0238aaf0efe 0x15a023c47308e2 0x1d141b3404d8ac2 0x1bec0fc83bb0c52) (w 0xac00682650d8a 0x72c15185990d1e 0x11dc0268a3b03a6 0x1aea006c1c308e6))) (q (q (w 0x34320852f0c72 0x74c2b0850f1476 0x92006c473009a 0xd641c7402b844a) (w 0x2064628024809b 0x31421886910299 0xb0c50182c5038e 0x7d42dd409d8546)) (q (w 0x16745818328815b 0x1a425983ae81cf 0xd3c22b8b2708aa 0xda42694069855e) (w 0x82611a833c83f3 0x92106c3350049 0xce401242258666 0x7860f0802484df)))))))) (q (q (q (q (q (q (q (w 0x9213fc2910049 0x78c01241d783ae 0xa46197802483c7 0x9216cc5ab0049) (w 0x94401243238b46 0x92e125802484a3 0x92197c5ad0049 0x194012406180c2)) (q (w 0x93e127802480cb 0x8ca126c24d0049 0x89c0124233846a 0x18e0318024844f) (w 0x92199c5a50049 0x8ac01242298452 0xa1614280248457 0x9202dc05b0049))) (q (q (w 0x21c4012405d80ba 0xce64658024866b 0x9219ec9230049 0x8d42c543b78aba) (w 0xf86470802487b7 0x92218c57f0049 0x1d8c01244498f9a 0x126e3fa8024892f)) (q (w 0x92262c9ad0049 0x2a2401244eb8f2e 0x13f6538802489e7 0x92134c23504d1) (w 0x24cc012426384c6 0x142654e80248a0f 0x92289c79d0049 0x91c01242ed85da)))) (q (q (q (w 0x11be2378024848f 0x9228fca190049 0x2114012453f90a6 0x154e5cf80248a9f) (w 0x9227cc4f90049 0x2cbc01245598cfe 0xa0614080248abb 0x92018c0310049)) (q (w 0x8d40e0457d967e 0x15fe41b80248383 0x92085c2350215 0x22ac01240b18162) (w 0x1600280248b03 0x9225ac4b50049 0x9b401243c18782 0x846108802484db))) (q (q (w 0x92048c0910049 0x49c012415782ae 0x41e0838024824f 0x9202ac0550049) (w 0x1c84012458b8e0a 0x7ae11a81ea8b47 0x9211ac6b50049 0x2d9401245a58e4e)) (q (w 0x16a65d080248b4f 0x922d5c9c10049 0x1c4401245ad8e02 0x9e01380248b67) (w 0x9214ac2950049 0xb42d340258656 0xcae2928706805b 0x9322d3c0130016))))) (q (q (q (q (w 0x15d455b406780ce 0x148c1148590849b 0x148e00a85a68453 0x118c27781f30a8d) (w 0x252c1ab86ef0d1e 0xb0c3a082a5016a 0x28b4461881d0592 0x70c2b08a3b0a1e)) (q (w 0x19e40a88546816b 0x28a40498a1e82a3 0x5441abc37906f6 0x19bc35986ef0d52) (w 0x15840e182a71296 0x118e0e581d30a1e 0x70c2b0850f06ad 0x18ec206832886af))) (q (q (w 0x1584287852f0c82 0x2de05b868689df 0x14f20dbc1b7043d 0x136404345a78732) (w 0x195c32c85230b8a 0x4941d544d9923e 0x4864d282bd0242 0xca2092c8e30bc9)) (q (w 0xbd22dac61f1556 0x16e61ba82a311f2 0x16ee55f8b730b69 0x113c2fa852d0c75) (w 0x1f1c05a87db058a 0x255c17385790d9e 0x11dc1e7879301e2 0x32c21d87468b7f)))) (q (q (q (w 0x16fe23b84710b7e 0x48c265827507d1 0xa34268845b06fe 0x1d1c0a583d50f26) (w 0x16fc22384710196 0x11dc173850f0ac2 0x118a1f4c0f112ae 0x52c3c982c91476)) (q (w 0xbc43ed82c50e8e 0x1e0c18085ac8297 0x132e3e387db1592 0x11dc173814b0f8d) (w 0x1f1c1f480f112ae 0xfa62b986ce8297 0x3c423b89570296 0x32c3ab845a8297))) (q (q (w 0x8641e7830e8ae7 0x16c40fa82d70bd2 0xeec2a28549053a 0x19bc13f86c30d52) (w 0x7140e581d3039e 0x15842878abf00ae 0xfa43e3857905ce 0xafc07883c3088e)) (q (w 0xe7c2b9429d8386 0x23c1e6810305cf 0xdec12b827d012e 0x1acc0e7856506fe) (w 0xb221f4cabf1442 0x132a173ca2305ce 0x9bc0a04545879e 0x2be40cd83d50a93)))))) (q (q (q (q (q (w 0x151406585730e8e 0x73c1f4827f0f26 0x1594293814b05ce 0x1522173c29d0f5a) (w 0x41c1cc43e98336 0x89412384f3154e 0x175429744f38e8e 0x13cc06582c50bee)) (q (w 0x114451181c5039e 0x1594293839f15f2 0xfc33a44f38f5a 0xfe12b8103130e) (w 0x32c3a383d508b1 0xdfc1bd8a39007e 0x13cc3d685650296 0x132a173c29d05ce))) (q (q (w 0x9c3a344cb8196 0xf3c2c7825d0996 0x1eb429382e70f26 0x24404342e7853a) (w 0xfa409d805d02ba 0x9741e7826f098a 0x92a048c3d50336 0xa540c7825b0056)) (q (w 0xb243c181c506a6 0x2443a380cb0fb6 0x1f1c1d083cf04ba 0x18c127409185ce) (w 0x48c328802b0656 0xf541238509161a 0xfc0658747044a 0x1e4c1bf827506f6)))) (q (q (q (w 0x52c07883a10122 0xb9c3e3829d0f5a 0x32c1b987468123 0x177a0c7c98702bb) (w 0x291c0c782dd1716 0xdfc13c827706f6 0x24414e87ad0296 0xec180845c8123)) (q (w 0xb243c181c50206 0x1f1c14d814b0fb6 0x574048879305ce 0x2c0c07385ec8123) (w 0x9c073c14d1422 0x2844581819c82bb 0x1ca43fb8266831f 0x7942bf83a10762))) (q (q (w 0x15d40c7855309f2 0x137c13a87c7019a 0xdfc3f285bb03ba 0x52c0488abf06ea) (w 0x99c29085e4852b 0xec4126849b0496 0x79413783a108de 0xa762ba829b09f2)) (q (w 0x1e4c0428a0302b9 0x28bc3a38abf052a 0x2160b6814b0122 0x32c16481c50499) (w 0x2461ea86cd0e8e 0x5b20a5c1710ead 0x10fa048c5350122 0xf3c04281670602))))) (q (q (q (q (w 0x163c12d415d8536 0x3cc2a2416d8f5a 0x244042833f05ca 0x1e0c151829b0386) (w 0x576205877102ba 0x15e42f48583083d 0xa0c0b684470822 0x59c1e7829b02ba)) (q (w 0x1dc404887c7010a 0x28b4284415d8816 0x1e4c0b8814b0e8e 0x59c205877102ba) (w 0x24604887c7010a 0x102c3b88a2d004d 0x5cc3a3817d0f26 0xa720a5c0850122))) (q (q (w 0x8c43c1415d8aa6 0x102c3b8815d013a 0x5cc3a3817d0f26 0x52c3e380850122) (w 0x13612d804c810b 0x153420c87d30525 0xf1c4a581c308ee 0x1f40fb85b68123)) (q (w 0x1d433786650de6 0x6ec12f8293012a 0x153404883d30986 0xdc203ec1c308ee) (w 0x9fc20840918c36 0xb6421585b2812b 0x196c31782f7089a 0xfbc03b870308d2)))) (q (q (q (w 0xb6c01582728297 0x107427f857082bb 0x1d0a07bc0f700a2 0x1d1c1888443109a) (w 0xabc14881f909a6 0x2aac339416d8392 0x1a40228a030e86 0x1d1c50885430e2e)) (q (w 0x5b439a81bd0ba2 0x11639b81c90522 0x1cd40e085d10e8d 0x11418582fd0e2e) (w 0x16dc32340458e6e 0x1a0c03a848f0de6 0x182c1a388e90692 0x11404040698c4a))) (q (q (w 0x100c09c8746808b 0x5b6247864680eb 0x41434288e90c4a 0x100c3a381c304da) (w 0x1d439a820b0b62 0x6ac39b80450e66 0x5ce1d0838680eb 0x1d1c31181ef0735)) (q (w 0x164c17b88850c76 0x8442ac88990a3e 0x9920fcc043006a 0x82e3558a2103fa) (w 0x23a42db816d06a1 0x70c3128347110a 0x1d1c1b4850282db 0x72c51d85bb02da))))))) (q (q (w 0x2afc51086ef03a6 0x9fc10c83050e2e 0x1d0c10381c50356 0x1cdc022873302e6) (w 0x82c2da416d838a 0xcfc1a081cb0296 0x7e402f87470e86 0x1f6c0e281c30ba2)) (q (w 0x1cd402287330e6e 0x2c34303414b82da 0xa8443f84a502db 0x52c0de80430586) (w 0xfcc0450e66 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,106115490046048),(2,9445602264933595349036),(3,1026941675010941024),(4,8560320674031970852967),(5,128657491853445),(6,255046177048802806922496671765),(7,1153051262348558529),(8,864790088193048621),(9,128657491853459),(10,128657491853475),(11,9445881521099733737616),(14,97926238358055094761816089),(16,572010482681241625),(18,135805525598252),(19,1144020418761310252),(20,129205368488099),(21,11745452076),(22,8117414167029220532268),(24,882785250953961516),(25,9445804952206466089004),(26,15638241382),(27,13423403111),(28,1144045712696524903),(31,217899512134945349225232408596),(32,2656538328690782707716),(33,15369789542),(34,864790644727267356),(35,819708464468508725),(38,9445881489759491457068),(41,900803498022609028),(42,1153027619828211756),(43,468429891416006692),(44,869294787264938012),(45,79724056453164),(46,86321394720812),(47,35738289102901),(48,112709673787436),(49,86321126219820),(50,112710479093804),(51,4787153799196831349908565541290028),(52,38387305941917050518102032),(54,125906229338259),(55,14027399367),(56,69825766809653),(57,1108009767845380251),(58,864780749122617372),(59,17114718310),(62,11602029736067659326799610603258907861601730314244),(63,9076870068534930620518),(64,1482796),(65,13490511980),(66,17046683673),(67,11678236816),(70,1071984267951915110),(72,9445881521095505600608),(74,1153051260468592684),(76,129207984627762),(78,436879403981840409),(80,101167352135833),(81,70125077064031577861980292),(83,9408839397669923790944),(84,83571407069208),(85,633897239908289924001361887329),(86,1044950024864276519),(88,9445602263833815285804),(90,4649043432866125881380),(91,219908366032917),(92,218259098591255),(93,17114685536),(95,137455464128675),(97,9408965512753543913662),(100,819750800901554279),(107,125909316288644),(108,292764215906017313),(109,84024698142543592942665746),(111,10671562899),(113,1108004268877750419),(114,824254399589310608),(115,3579073703406194540548),(118,100067035111527),(119,9445764408814704394336),(122,4685873850826881409049),(123,9076770972295798751334),(127,16577388646),(130,69825498456109),(131,628939433350856625313046052908),(132,55616491349502043032576053),(133,77380661402803833608044589),(135,13490380953),(136,12282175584),(140,110513066606745),(144,1108011415636197523),(145,95668317429856),(146,628944875140651142094492401838),(147,9224353924939582300204),(149,31435797989174198067961892),(151,972887483024318611),(156,69823350890549),(158,7121298997547969486944),(161,29016618026729151119212568),(162,396351403905458184),(163,815235097921028120),(164,125908779868256),(165,7084252341924383727644),(166,3984933618566698475538),(167,3579064701703625629725),(168,498222236856974802118463069831450453262370),(169,8188190827),(170,4353900032388126728239),(171,9224358429638721249324),(173,9224371956933029257367),(174,855780697968525356),(175,454892702778204165),(177,100617461874790),(178,3800484196077745479725),(182,1108011417582928050),(183,463926291855843373),(185,125905088069676),(192,1967626492090138448963675242070040),(193,29015916919841163728584720),(196,88521357631584),(197,4649056941465984737305),(198,95668317397088),(199,1967611628043663492554611235110916),(202,88521223381088),(204,88521223315552),(205,106113677893728),(206,119687567288489461315674144),(207,972878684850626656),(208,110513267933337),(209,57731557906280920406761476),(211,13490495590),(212,1765464384605634593),(213,1908838),(214,135254830006368),(216,4501537023824492797987),(217,1153061705292939417),(218,855785096552530086),(219,70124486759219518130684007),(220,77380661420828128594763872),(221,572022031244861531),(222,2023526),(223,172883715272957970601425144729415633281040),(224,1148517964900048921),(225,974901),(228,846777897163391004),(234,88255274428409791583191074),(235,11074297900),(238,3579064702804546494484),(239,1153049061714173996),(240,12148056108),(241,11074052140),(242,15369281580),(245,1148553157863186477),(246,436900846270685213),(247,17114783846),(248,35667149065308140458106903),(249,1992487076032267100164),(252,8449473562656182206492),(255,1253469),(256,11208515686),(258,11745419366),(259,12282290278),(260,864795044384833581),(262,106115557138476),(263,1802309),(266,15369511093),(267,130857253134438),(270,15369412761),(273,6778749005),(274,12684861484),(275,11476951084),(276,9224444023324233981996),(277,15771983916),(279,869299194305118368),(281,1053937981793255469),(282,9408911431616407543852),(283,8560320675682781962373),(285,103915996053532),(286,761925),(287,3837377684774920298501),(288,869299194304921753),(289,53330676260889),(290,56631627194404),(291,10940031020),(292,6936768498718703976492),(293,8707709976289287110700),(294,15772459172),(295,8707709976289286914092),(296,8707709976288884260908),(300,7449616431),(301,12953559084),(302,12953460780),(304,12953493667),(305,828753600633151532),(306,531454995149791251),(307,941364485729419361),(308,120409140912173),(310,10939580460),(311,106115556941868),(317,1802393),(319,1450028),(320,846772948220084268),(321,869299194304921696),(322,11879702572),(323,1153061708850118849),(324,4706036548646205154048640669245537),(325,29140078239749),(326,1153042464376094816),(327,14765416580),(331,1040473),(334,76775239055140750451548204),(335,12953460894),(345,77379369995618930515976288),(347,1253503),(358,824242298182533144),(364,15906480172),(365,16040452198),(366,4648863263041232551952),(367,5192886188118604533581723072258145),(368,128657491853511),(372,98962019614745),(374,12953493548),(375,1053962173263577112),(376,1143983581363085341),(378,846776789799190556),(379,1053962173263609884),(380,74356059205297242683867232),(381,13490511974),(383,118754504409189),(385,14564270176),(388,5167751197),(393,131404995551334),(395,15369732229),(397,7248551965),(398,104466222497946),(401,15906725932),(403,125907571605606),(404,26576117836),(405,729666712316706881),(407,130307497500716),(409,130307900350508),(410,1126003273217990700),(411,98966314598452),(412,12148047916),(413,141304358510688),(414,1058450378654670892),(419,8523358255),(421,436898646240714797),(422,53330676473901),(423,14563876960),(424,269902968419044799595709349892),(426,83016819318822),(427,91882162774890302098808869),(429,869295895434641552),(430,137454121533542),(434,9408776336827094974560),(435,60480052568134),(446,3579082729848245305361),(451,129757741351014),(456,1026930678283706420),(459,77379812776014148181041196),(460,108312768168068),(462,124805442584708),(464,15906676780),(466,1040480),(468,217706389553168),(469,9224480048271821676722),(471,128657491828933),(475,11879563308),(476,15772229734),(477,21878079559),(478,21878325319),(479,9076829499850306502758),(480,15771418668),(482,140204510593120),(483,217710416576588),(484,105563317854232),(485,3837359656632313913361),(488,14765596871),(489,572022030372397118),(490,14832345184),(491,1153051261744521392),(492,12617949347),(493,131403116462125),(494,213858098855952),(495,579426064126848921316006887557),(496,846773497908789292),(497,972888033585070176),(498,215507366297616),(501,224307486343244),(503,17249067104),(504,15369412652),(505,112710814679172),(506,1053969871523299533),(508,100617461989529),(509,105014568083509),(510,120407396073604),(511,129203489095812),(515,572010482547138585),(517,17047134334),(521,15905595421),(522,1153052362061488304),(523,972836900052967522),(524,216061149134924),(528,14832738400),(530,1769599),(531,220459195646028),(532,3911142140323983622172),(533,14027432032),(534,17114587232),(535,495231632795855984555747049604),(536,106114751643692),(537,12752183449),(538,15369732297),(541,14496800864),(542,98966247776308),(544,140202699612256),(545,137454322901094),(547,14027399264),(548,8043699254927570395180),(549,14026940512),(550,140202699120736),(551,31133566498237344433741849),(553,14765555808),(559,120956547751965),(560,105563384447030),(561,2555846084482005364178889004703781),(567,15368765484),(570,436889297707253777),(573,1777760),(576,35737819275309),(578,122610378874976),(579,887299843549888613),(581,141301808111712),(586,118758128631940),(587,8043699256025940492332),(588,220700573614456848),(590,14765203552),(592,4021867644610805334060),(601,14832853088),(602,1153052362329079852),(604,122610110439520),(605,141302076547168),(607,995415378107793505),(611,2576168112700570624423507968753694),(612,1576329145188302878),(614,9445723876418527690848),(615,3911115109377417396240),(616,9445732885817342951520),(618,9445732885817342558304),(620,5192928283521803615308071191052353),(622,1144036915529629793),(623,141304291393633),(624,855784546662498406),(627,1783461189855322142),(629,923341288711102508),(631,217710550900837),(632,1108016365787439206),(634,855784546460942438),(635,1108014716520284262),(636,15369535532),(637,140201021595750),(638,1044936278351585324),(640,118760209064081),(642,9445881521097921052768),(643,1126004373065064492),(644,9371936869333941076012),(645,9445732885817342435424),(648,3726688208735562776580),(649,465518653779889573236220641324),(652,14899814502),(655,1044961021389996076),(657,1053962173263577153),(658,729663412841750553),(665,12282404997),(666,1802336),(671,110513066549292),(678,38387896309796549945917471),(679,8707709976288414441516),(680,15369576544),(681,15369576492),(682,1153043564894724192),(683,12953575568),(684,1058473471150161964),(685,1876169),(686,121506572165164),(691,9076653868811560362128),(692,1765480877145907216),(693,14698610784),(694,1783495275789672464),(695,122060287836310),(696,70125667436400930001584260),(702,103366241173548),(703,1153047412648312876),(704,8117414157133615767596),(709,1148518520830689324),(721,1153061708177915948),(722,100617461481516),(723,70126147164337937719640196),(724,110511455772716),(725,1062975421308510252),(727,3320756242576816054302),(730,26575937633),(731,1648378493627318318),(732,869294787197820956),(733,55531847196697),(737,120407396147332),(739,27203635085143882028302354),(741,1450142),(742,17114382432),(743,118761014722656),(744,69825834000439),(745,549494686386561077),(747,125906229125222),(748,972878686260035737),(749,3578961118913739759632),(750,32040113293503725050454064),(751,16019964363487499526471684),(758,217711490449505),(759,69825834000446),(765,55528894267421),(766,1112518865903722660),(772,106114550341785),(779,12282405028),(782,9445881521099733450896),(789,4685869347227119624217),(796,7248552027),(799,486445941139406884),(806,108312969625746),(813,1153061708313116862),(816,4685927911613991731216),(819,1842025578270933025),(821,3689546993468761587716),(823,216056316706820),(824,218255339962372),(825,32040113293503725050454061),(826,220701673461628944),(827,1783461189653897241),(830,1153027620230914201),(832,9224241334948897964176),(833,38387305887873854989656080),(836,32039854976021453651410960),(837,3219733),(838,3911115109376611991556),(839,1254504710997364850692),(841,3252501),(842,436884901674197017),(844,3252503),(845,3350807),(846,1256553776073105426),(847,1802329),(848,3350811),(851,3219749),(853,3252519),(859,3350833),(860,3911115109379162546180),(863,128105185050676),(864,3252549),(866,3252551),(869,1126024163938967654),(870,1144042963044647008),(872,13490110566),(874,130855172620390),(875,1053962173263970376),(879,1044961022799724708),(880,970583075542129718987833196561),(881,4095668131704727093292),(882,1144003375592931454),(883,2875675),(888,1026909785281298532),(890,729668911339962396),(892,810737003167514676),(893,14647264293610085326885),(894,864780198695960640),(895,819744202422255670),(899,729666712316706840),(901,1153061709118160992),(902,628945781908712744723743039585),(903,262470491963639815252983660560),(905,8523595838),(918,9224241334948898095248),(927,1499289),(935,7121298997547969658976),(938,129208187396277),(954,108312365498509),(973,34088551882774),(1005,3691421716),(1007,9445795941157780619409),(1008,53330676531229),(1010,53330676531225),(1013,1769565),(1016,11073396786),(1019,8560230599291517042833),(1021,1941725),(1023,12148048029),(1026,35737349365785),(1034,128106527227976),(1036,8412440461270913384512),(1038,56631627382820),(1040,101715093749812),(1042,11878793260),(1044,240188176235921611682650202128),(1052,34088551882790),(1055,70124486552012696202944549),(1059,135802438254746),(1062,8523653165),(1067,572022031244599351),(1074,6778748973),(1078,14497120349),(1079,15369429173),(1082,1062977070777671843),(1084,8560149538896942063752),(1085,1605725),(1087,753715),(1088,12953518261),(1090,1040492),(1091,1992401498842180239364),(1092,59380540940324),(1094,129208187396292),(1098,74357018553090363077369909),(1100,127558718603397),(1101,1153027620230865041),(1103,1053967671761666148),(1104,59380608049188),(1112,35738288889881),(1114,8523620381),(1115,53330676416541),(1117,97866870890643),(1121,3691421732),(1123,9261121310098747441318),(1126,9445800448059164459184),(1129,8188076061),(1132,7248191524),(1133,69826907979838),(1138,6174449684),(1140,1040476),(1143,14831493156),(1144,815241702708314136),(1150,1108007019066622150),(1154,1810559),(1155,11073413173),(1160,1941709),(1165,1126035709280878762),(1167,1153061708850094270),(1176,57181383196717),(1179,8523710556),(1180,486445941139087396),(1185,218256615251993),(1191,135255702675634),(1193,109961364119641),(1206,7181475932),(1207,1053962173263904832),(1210,1053962173263806516),(1212,38387305919409498815537198),(1213,3246919708542524096529),(1219,396351403905458196),(1221,53330676416537),(1222,9224435015574619504751),(1223,35737819144217),(1228,1157550457016320096),(1230,55529028624429),(1233,572022030103961662),(1237,12953510041),(1244,15369699529),(1245,216057726263300),(1247,38387305919409498479984711),(1250,1126004373065015443),(1252,8707854107422362206348),(1253,69825498456095),(1254,53330676473887),(1255,15369576601),(1256,125907034931381),(1259,531454995149824019),(1266,486445941139406916),(1267,436900846807261209),(1273,218256615178265),(1274,29139474292761),(1280,745501),(1281,794715),(1282,1031449121452834983),(1284,1148522371201867923),(1288,876589),(1296,1787984580960362514),(1297,468429891147571236),(1298,3557007379),(1301,119687235224578136406892576),(1302,6778429485),(1303,53329870954521),(1308,57181383073837),(1309,876645),(1315,3246955748884884955141),(1317,100616992120976),(1320,7084364974254185283648),(1328,128658230165701),(1333,572024229798092847),(1334,14646953510047129419780),(1337,69826908110910),(1338,101167217803411),(1340,125358822334601),(1345,69826908110942),(1349,3579082729848782200849),(1353,4501537032623471943730),(1354,135252279746735),(1359,15905841244),(1363,120409140994188),(1365,6778789965),(1366,84023591333385674600685576),(1367,15369699461),(1371,129208187396260),(1375,3556974611),(1378,14765105285),(1382,1941631),(1383,1581237),(1388,12617949348),(1391,864790645331607616),(1392,1992455546986249207812),(1398,120959769190533),(1400,436900846807425041),(1404,125357748953229),(1405,128658230182106),(1407,864789545618538560),(1412,35736275525641),(1414,16846201052),(1415,1144003374653358099),(1416,12617965749),(1426,3556933651),(1433,138004079018200),(1437,1026941675816681613),(1440,135255098613938),(1450,109413420777604),(1451,103915995889692),(1452,103907338846236),(1456,1153052360450842800),(1465,1787984580960264210),(1486,30240126771225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470949 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c18184fb09bd 0x159439d827f07a2 0x115422c839f1446 0x1cd431d84a50b26) (w 0xb0c46185f510fe 0x1d0c02287330296 0x10c0b6414b83f2 0x28b443f8743094a)) (q (w 0x1ccc16182a1037a 0x1b7c104826882db 0xd444c86f5038a 0x5b40e787430086) (w 0x114399814b00ea 0x16740aa84ce808b 0x18f432085f30c52 0x250c0a140759422))) (q (q (w 0x1c5a0a5c27709ce 0x1cd40a5816b0222 0x36639b80d906ee 0x1d1c1f7861b0215) (w 0xd0c1a481118e6a 0x127438b414b867e 0x139c03a8943094a 0xdec1bf814b04f2)) (q (w 0x82439b80450c1a 0x250c1d44075857e 0xbda0b6c1830297 0x1084259887f0132) (w 0x1c5c1a78455094a 0x15b424081108133 0x2644a181790cee 0x1d406c8379067e)))) (q (q (q (w 0x1d615f82090e6e 0x223417b84210869 0x158c39d83ad0292 0x1d602280750abe) (w 0xdfc0ee80cd031d 0x2afc0be847706f6 0x1cec4e787170133 0x1d439b80450ac6)) (q (w 0x44613d871681b3 0x1d450881050316 0x5540d441498e6e 0x8e420c837906fe) (w 0x19042f982c30b3a 0x2844501863d10fe 0x129439b80450c1a 0x1d603a80d90292))) (q (q (w 0x18b431e8a6110f5 0x3ba06cc6230c5e 0x11ec01b84470372 0x1d1c06c83ef0b9a) (w 0x1cca077c045074a 0x3ba0a4c07510de 0x52439a87370d2a 0x3bc10e871681df)) (q (w 0xfc403ac0750e66 0x600080d081df 0x19ac09081f706a9 0x7c28e839d015e) (w 0x230c3ed853b076a 0xe842ba84f9004a 0x1d40f28527008a 0x482077c0ef0e66))))) (q (q (q (q (w 0xed428e839d01d6 0x15d427c80250a76 0x1cd403a81e50742 0x123c371407581de) (w 0x221431286490e26 0x48633b897a81df 0xd1c31d852d089e 0x288435983570ada)) (q (w 0x28ec2fa8463054e 0x1cdc3ed82c9058a 0x52602280750e86 0xcfc0a484330e2d) (w 0xa9c51086b306ae 0x1f6c16282c90e6a 0x1cdc03a8743008a 0x60e1cf84528293))) (q (q (w 0x12442fc82c1103a 0x1834314863d094a 0x1d43a180450a1e 0xcfc385418f8292) (w 0x2d4311835707de 0x23a431e86b70e8e 0x1142cc842907d6 0x1d43a187371476)) (q (w 0x10a20dcc733031e 0x14bc32081f9881a 0x143c2b0818f0372 0x1d0c3998a3b008a) (w 0x11fc22d418f80ea 0x143c2b0852f073e 0x6e603a8743008a 0x174c105c6fb00ad)))) (q (q (q (w 0x158425281b90c6e 0x16ec38b85b5008a 0x176a0dcc0750e86 0x177400684ed012e) (w 0xd5c0aa81510cce 0x23a443f82c30396 0x106435b86ed0372 0x280c55586ab07d6)) (q (w 0x52451d818f0b6a 0x158430687370e66 0x1d43a180450a1e 0x78430b41498102) (w 0x1d42cd874282a3 0x124c31d81558292 0x103450886b8831f 0x594298852f03a2))) (q (q (w 0x11428785610e6e 0x5960a480750e86 0x143c2b081830a5d 0x129403a8743008a) (w 0x1160c7815502ca 0x52403a88650e85 0xa2c0734045808a 0x8ec4e84075957e)) (q (w 0x3e21b800e8293 0x7ac3998abf0299 0x129430c827b0e2e 0x11444286410e8e) (w 0x3c272414d9406 0x18dc1ac86590982 0x11433185930c46 0x196426b8afa801f)))))) (q (q (q (q (q (w 0x18643318359123e 0x18f425280d9008a 0x3e0a68619001e 0x52206cc4070221) (w 0x364399804506ea 0x3c3a388e9094a 0x11cc4dc873a801f 0x794007c00f08e2)) (q (w 0x27c331812481b3 0x15d43ba83970a76 0xac12e825109f2 0x96c12e80d90496) (w 0x3c1d0800f008a 0x23a42528535001f 0x18c41ac870a813f 0x11404f87470676))) (q (q (w 0x18c4061400f801e 0x30e18381c8813f 0x11206cc3590089 0x112088c619050e) (w 0x7ac399409f813e 0x3c3a18045145a 0x1841098250824b 0x96c02682d903be)) (q (w 0x135c00b82f7024a 0x247c088809f0ca6 0xa6c30c866301b2 0x30c0224017808a) (w 0x114426825a809b 0x5c3a3800f0e86 0x5c1d28746808b 0x5c2128746813f)))) (q (q (q (w 0x11f42e9873a8187 0x3c3a1809f0186 0x1ccc00b87470c4a 0x17a2007c045009a) (w 0x157c2b0844b00ee 0x1162b08076802f 0x3a026c0850e5d 0xf54284409f8336)) (q (w 0x3a061c00f032a 0x12c07240d98196 0x3960c68113021a 0x30a086c3d5001d) (w 0x1cba061c2f1145a 0x2163c180850e7e 0xe8428f80ed00cd 0x994073846f053a))) (q (q (w 0x88410c804b03ea 0xb5c186829b046e 0x273c162801f1406 0x70c16181c50aea) (w 0x102c3b880850546 0x1c342f140678f8e 0x9fc1d0851f0afe 0xd2c126857508de)) (q (w 0x273c033879309be 0x1f1c50182c3038a 0x102c3b880850546 0x102c516877080cf) (w 0x2a9c083411180ce 0xcfc4e286e500c6 0x188c1128247038a 0x3c2e988c300be))))) (q (q (q (q (w 0x214205877105e2 0x1a3c1238b0e820f 0x230c16281d30396 0x1dc4178800f0546) (w 0x1eb42d480850816 0xbc400780f1020e 0x444205877100ce 0x159451c8026820f)) (q (w 0xc340c981a10f5a 0xbc400781070f26 0x9e205877100ce 0x3da033c04b0211) (w 0x9c06140f7837a 0x1152061c40b0ee2 0x7141a7824d0d9a 0x9c04282a30586))) (q (q (w 0x30c3e3840b0ee2 0x9bc0074027809a 0x2160ca800e809b 0xbec07b889507bd) (w 0x1442bc83b9037a 0x141401340c38906 0x22c40b4814281ef 0xd92083c48106f6)) (q (w 0xd242d74109888e 0x280418485ae8223 0x496083834306fe 0xc720a1c6b90a5d) (w 0x157401641498aae 0x5360f18280805b 0x1dfa0aac0110ebd 0xd3c2ec4165869a)))) (q (q (q (w 0x6f42784183831a 0x6561a782b2831f 0x66e22581990999 0x14d20d0c10d0a69) (w 0xd6a0dcc4770842 0x11dc05d41c98602 0x12cc36b8297004e 0x6e623b869f0372)) (q (w 0x2d020efc4b7001d 0x1ffc00741eb856a 0x3ac03980c08423 0x3060a0800e80e7) (w 0x17820a0c34f0ad5 0x180c46340ab8156 0x9c33181b28427 0x10b401341b3856e))) (q (q (w 0x19dc5848100843b 0x3140668b730bbe 0xb0c0e5898f058a 0x8c63cd83410546) (w 0x13ac1f7861909b1 0xea411286310112 0xdec5b98257067e 0x71411880f306fe)) (q (w 0xb14062898f0586 0x1962079c2a301e2 0x122c25c802b1236 0x282419585810246) (w 0x91c112843b0c62 0x2a4c214423187aa 0x18f431d85990a52 0x72c1a842379476))))))) (q (q (q (q (q (q (w 0x3cc2c5877684bf 0x8d41f78109002e 0x14bc2b28561008a 0x97c3208429081a) (w 0x17cc3128629004e 0x4a4161815f046e 0x70c51d8a2d157e 0xfbc23185a2802f)) (q (w 0xa8c51d8a2d0c86 0x1162fa863b0b26 0xd1c38981210ad9 0xd442478045004e) (w 0x2afc0e982c116e6 0x21fc1528a3b145a 0x402022c5f50c76 0x19dc1bf808f110e))) (q (q (w 0x33455f8b730bbe 0x1c4c1a483470592 0x10ac1e0852281e7 0xfbc03b82350bce) (w 0x123c0798027016a 0xb240658429091a 0x18ec2c98599008a 0x17d415282a310fe)) (q (w 0x11651d8a2d01e2 0x114162801701b1 0x123c2a384c6802f 0x23a4323834915c2) (w 0x18941a380f50c92 0x17941f785b1004e 0x73c13f8579012a 0x6e422381cb03a6)))) (q (q (q (w 0x16642c9801708f2 0x14ac55f85290b2a 0x2dcc27740458386 0x18ec2fa82c5018a) (w 0x3ce12c85b6816b 0x188c31283c5004d 0x2d62dd80b50c76 0x191c13a8109004d)) (q (w 0x1584079848f06fe 0x1bbc19483c701f2 0xb24161805710fe 0x16542cc8abf16e6) (w 0x11e40dc80b5008a 0x5e0e185bb002e 0x13d2022c14b0ce9 0xfb42cf40b5856a))) (q (q (w 0x12440d840f387ce 0x18a4375863d0ce2 0x9a07cc4a10b3e 0x5ac0b6410987de) (w 0x18f41bd80ef1162 0x12c2090c6250c16 0x1ba41bf80f302e2 0xf7402289430db6)) (q (w 0x103c09083490ada 0x3ce312863b0c7a 0x189430580ef0c79 0x486198800e81df) (w 0x139a0a5c225001d 0x9540d4416b94da 0x78c128416d85c6 0x1e603c83b700b6))))) (q (q (q (q (w 0x184211848704a1 0x6c61fb83f480c3 0x42e30d83690215 0x73e06780c70d19) (w 0x148a016c2bd0059 0x148a11ac32f0666 0xfbc05385550966 0x6e4053c42d0176)) (q (w 0x19d205dc47108f2 0x3be1a380ef0692 0x4b406e84a90d39 0x32c55f80fb0266) (w 0x95c33a808b011e 0x9c0b8837b0692 0x266408540fb86fe 0x1f6c315877f004e))) (q (q (w 0xafc1ba82090196 0x42e00b8a2f0252 0x2afc1a481cd02d5 0x9c1bd837f0592) (w 0x11c423c81b9014e 0x32c0788a2f0216 0x23c02040a782e2 0x40c01f89870036)) (q (w 0xdfc45882570592 0x32c0788a2f0176 0x3ea01fc0a702e2 0x9c31580f502e2) (w 0x48a01fc0a7007e 0x1bc40318581029a 0xf541128247005a 0x29e01f8041801e)))) (q (q (q (w 0xb42c9854f0de1 0x9d41128247110a 0x3c053817d06fe 0x29e00b8027007e) (w 0x1604091836b0461 0x2a9c56286f08177 0x12dc11282471412 0x161416c889e81eb)) (q (w 0x18c112824904a2 0x282407a86f103c6 0xcfc13a8225048e 0x3c0be87e506fe) (w 0x3d60538017007e 0x91c01680bb0de1 0x3d41ea80f1044a 0xfc00780a7002e))) (q (q (w 0x66c30d861c805b 0x1dfc31880918122 0x15b424080271332 0xf541bf81790cee) (w 0xb401f800f1286 0x9e407940a786f2 0x29e01680a704ee 0x266431880910381)) (q (w 0xf5401680a7004e 0x26423d803f001e 0x6e200bc017005a 0x5c23c84770aa2) (w 0xf5406c88e4805b 0x1104013403f894a 0x11ec01f84548123 0x151c3138152807f)))))) (q (q (q (q (q (w 0x3bc1a181f30316 0x1f9412b8527008a 0x5c0e281731316 0x280c0ee80cd01ce) (w 0xfc0e1802d157e 0x18ec313818a808b 0x6bc2a386e30c8a 0x25c578866b09da)) (q (w 0x262c3f28527008a 0x39c00b81c502e6 0x5f450181dd019a 0xfc0e1802d157e) (w 0x145433885ec808b 0x5cc02285f30a2e 0x3340738017038a 0xb455f8a0303ba))) (q (q (w 0x7ec2a34045807e 0x1b8c2fb88c304ae 0x27cc51585f50c76 0x280c07387e51316) (w 0x19bc35480170a4e 0x33402282c3054a 0x2afc01f817d03ba 0x39c23781c3005a)) (q (w 0x2afc50181dd019a 0x11600b803f005a 0x23c34b80dd0201 0xa9413e866f00d6) (w 0x27cc46182c30d66 0x39c4c587e504ae 0x5f450181dd019a 0x1ae01f802d157e)))) (q (q (q (w 0x2984300860502ad 0x7142a08ab70a76 0xe84022855f00d6 0xcfc517800f002e) (w 0x77406680e70fca 0xfc0168abf1406 0x3c411a85aa802f 0xfe115831c805b)) (q (w 0x1162ff830b05a1 0x1382035c4790371 0xe840124099855a 0xc602d8030804b) (w 0x2c202dc27f0afd 0x15d43aa40a784b6 0x2ee15d81268163 0x22066c5f103e1))) (q (q (w 0xc1407240098aea 0x376305864681b3 0x752039c2b900e5 0x11f423540e58546) (w 0x3ce318802681df 0x9a07ac61b004d 0x18b401340fb8c32 0x48e31780268217)) (q (w 0x9a093c1ef004d 0xda4013412d8cc6 0x1de03b802682a7 0x9a0abc5bd004d) (w 0xd7c013416b8b8a 0x62e1ac802682f3 0x9a0cdc4db004d 0xdbc01341af89ae))))) (q (q (q (q (w 0x7061b080268373 0x9a0eac363004d 0xdac01341dd86da 0x7c62e4802683df) (w 0x9a0f9c33b004d 0x196c01341fb889a 0x89632b80268413 0x9a118c659004d)) (q (w 0x197c01342358caa 0xe63218038804f 0x137a11bc64309b9 0x46c00742478c86) (w 0x47608e800e8237 0x3a09ac135001d 0x4dc0074117822e 0x47e08f800e826f))) (q (q (w 0x3a12ac4bd001d 0xcb4007406580ca 0x64e0c9800e84b3 0x3a0c8c191001d) (w 0x18c0074197832e 0x17602e800e80c7 0x3a0c3c187001d 0x6640074185830a)) (q (w 0x6260c4800e8333 0x3a09dc13b001d 0x4a40d2400f827e 0x4a609484be827f) (w 0x2442e588cd075d 0xa342bc84d102b2 0x5ac1124091888e 0x97e2e58b60834b)))) (q (q (q (w 0x4ea134c1f10469 0x89c37e426f823e 0x8de0b0823684e7 0x54c013427588da) (w 0x45c18e427d81e6 0x2ec08f83248503 0x116a143c14b044e 0x54c112428b821a)) (q (w 0xa4e0ef84548523 0xa561a7810d08a9 0x15ba14ec05d0181 0x11ec07d821d01de) (w 0xace03b86d481df 0x8de36882370a31 0x1fa0adc16102b5 0x48c085816185c2))) (q (q (w 0x1b2a15cc1270c02 0x42c44f42c18086 0x148c4b742e58246 0x3dc093816085cf) (w 0x21a0b0c1090572 0x12c0e0c1d50382 0x12e1388039036e 0x2c00a80130929)) (q (w 0xa42009c4b3069e 0x3ec0d6401581ea 0x3ec11a41ad843a 0x67c2ab41d5843a) (w 0x484169413d827a 0x8d657c80c0833f 0xcfc1a280b50ebd 0x8d611a828a816b)))))))) (q (q (q (q (q (q (q (w 0x6d2138cb3b0181 0xc820dac2b50406 0xac18f428b8236 0x1dc09682248523) (w 0x3044988b5885e3 0xc0c1cf8af90722 0xc5c22a84590eda 0xdec3f28167021a)) (q (w 0x133a17bc0171162 0x28ec55584190dc2 0xb40ef831685f7 0x280c4c582fb0eda) (w 0xdd40aa86050486 0xd041a282e9131e 0x5c17b82b50ebe 0x21c0448674805b))) (q (q (w 0x894118816b03f6 0x17fc0b8837f0212 0xdd40aa833f0c06 0xd140168341131e) (w 0x5c17b82b50ebe 0x122c25c823083f7 0x18c08680c108aa 0xd1401681fb0296)) (q (w 0xcfc15a875f02aa 0xdd430185ff05ee 0xaec37c402d802e 0x77c00741fb857a) (w 0x244419183190016 0x78c13f82510492 0xb40fd400b80c6 0xbc2016c2af002e)))) (q (q (q (w 0x49c03b81c10572 0x26ec34d80da85d3 0x21a06dc6c30d8e 0x12641bc42f180ba) (w 0x22dc00042f79072 0x7c00b85db01ca 0x1a9c34587db1186 0x64e6834107ca)) (q (w 0x2bc427484710fd5 0x1dc09380270982 0x11242b840e5812e 0x1445768579035e) (w 0x21b43d48507074e 0x11c4239814b094a 0x130457881ed09d2 0x7b604b817f01e6))) (q (q (w 0xbee0a581170641 0x7dc2a580db0775 0x13b433585f308e6 0x70c25680c70c7a) (w 0x1f6c461801f002e 0x141c00586f0818f 0x37c063814b05f6 0x9c2d8816b010e)) (q (w 0x25c07281ed01f6 0x4044817f06fe 0x3cc00b872b067e 0x24c17b40018272) (w 0x2734000837906f6 0x8ac031824e8003 0x47c08d889f0de2 0x7bc14840938296))))) (q (q (q (q (w 0x77417d40c781e6 0x48416740db81e6 0x37a072c2af01bf 0x1bc206fc2af0616) (w 0x3a0bfc1e703b2 0x1164003811b0836 0x1dfc0408695021a 0x39416580df0e56)) (q (w 0x1e157819f02fe 0x1e00381211621 0xbca072c34d0101 0x22d4090c0f502a6) (w 0xab430b817f01c2 0x1c18580e50efe 0x394121872a81cb 0x26640ea40e5800e))) (q (q (w 0x3ec15786070b0e 0x108417284b3113e 0x39625288e901ca 0x12bc25481111161) (w 0x204003880511d2 0x44422f872a8223 0x482088c0e5000e 0xab41fc817f01c2)) (q (w 0x11541a781650616 0x38607281110102 0x1cac07282430a69 0x21a003c00701c2) (w 0x112c17440e1832e 0x39603b85e9082a 0x4463408117010d 0x48600388810f1d)))) (q (q (q (w 0x3020bfc0630de1 0x892032c25500ca 0x4820f3c0f301f6 0x1e003878f060e) (w 0x892090c18b0461 0xaec14341ed8316 0x4341a7823483ef 0x30408d817e844b)) (q (w 0x155a0bfc14b0276 0xe3211ac04d053a 0xfa143c25d0602 0x954218889f022e) (w 0x1341c9817f03be 0xbc124403f8f1e 0x4dc09a86f108b2 0xac063831d057a))) (q (q (w 0x65c0c38431010e 0x3cc0c58507007e 0x922017c78f009a 0x4dc09a84590c9a) (w 0xac063831d057a 0xba09bc0f30a0e 0xa02017c78f025a 0xe4c01f8431044e)) (q (w 0x93a01fc78f009a 0x227c02e822b153e 0xe0425281df04aa 0x29c01f82350aae) (w 0xbe017878f009a 0x4d40a683e10de1 0xfe015831d0236 0x21c218804d0aae)))))) (q (q (q (q (q (w 0x1e3c0178197030e 0x24c02e8148805f 0x8ac19180bb049e 0x974026889f0c66) (w 0x24c0ef826e8127 0x24e3c7804d00ca 0x65c0c3803f010d 0x13404983850716)) (q (w 0xcf2017c02f0f1e 0xcfc02f403f82a6 0x1dfa049c0070eda 0x227c01f80018002) (w 0x1040bf806503be 0x52c003876d005e 0x4da053c0f303ee 0x61404381ef050a))) (q (q (w 0x1cac0a580a70322 0xbc003876d002e 0x23a450186e2814f 0x11ac26088851506) (w 0x1dfc310847f01d2 0x1040e180a70272 0x1db401780170e56 0x19c0e0402f800e)) (q (w 0xc3414d8395067e 0x1c3b68193025a 0x266410e84d48083 0x594042834f021a) (w 0x1dfc01780410f1e 0x19e0f980e48083 0x27c0c582590505 0xa6c0d58066814f)))) (q (q (q (w 0x5c053878e80cf 0x274003876d0e56 0x1db401780410e56 0x1e3a020c77f000e) (w 0x29e003876d0272 0x1dfc05382590365 0x268c21440e58082 0xa0c2078597067e)) (q (w 0x27c12c88e9110a 0x39439580170f1e 0x1c3b6802f0386 0x27439540418082) (w 0xbc003876d01ca 0x1caa020c0410efe 0x1e3c04fc0170e7e 0x39602080070eda))) (q (q (w 0x4440cb82990719 0x3cc15a8a9504b2 0x3d407281790602 0x101c39540e98082) (w 0x39412c8002826f 0x41401740038082 0x4da072c00301d2 0xc072878f1356)) (q (w 0xbc003876d01d2 0x87411840038082 0x3cc049802f81f6 0x1fec04883e28083) (w 0x102028c09500a2 0x14040e040419332 0xc3440c834f072a 0x1c3b680cb0e56))))) (q (q (q (q (w 0x1f6c3c781f30006 0x1e3c003876d0536 0x1db2020c77f0082 0x104048c007013e) (w 0x5e414d82f88127 0x3d4049878f0602 0x2e7439540418082 0xc341a7813c8127)) (q (w 0x1dfc02080a70536 0xc003876d0126 0x24604880938efe 0x19ac1438167148d) (w 0xb242e3835304b6 0xb1425784a9054a 0x32c03588e9144a 0x2443c789ab0e56))) (q (q (w 0x1c3b680030f52 0x1caa020c0930082 0x1db43c78017021e 0x1060208093000e) (w 0xa6c3a7807b0391 0x10418082b506a6 0x4b402a40418126 0x39c07c864080ab)) (q (w 0x189c06784390586 0x18f447284ed0bea 0x70c2398a03144a 0x692035c177095a) (w 0x102048c0f303de 0x1c3b6878f0002 0x1f8413c85da8003 0xc3bf8001116e)))) (q (q (q (w 0x1a22000c78f0082 0x1cfc000409384ae 0x1db43c780170e56 0x3ec0484001800e) (w 0x62c44d867d010e 0xc517872b025a 0x402080070eda 0x60018041116a)) (q (w 0x36c06382f10181 0x7dc08d86f88007 0x3cc0fb400781e6 0x5607980148083) (w 0x424146814b0449 0x302042c10d010a 0x36c043805d0332 0x27e0a580c7012b))) (q (q (w 0x752053c0c7010d 0x4fa065c10b02ae 0x12cc0ad84d50a16 0x155406582e70246) (w 0x32e10e80ef08f6 0x4a072c2d90845 0x10840ca40138842 0x3dc1e0809112ea)) (q (w 0x88a074c0f3024e 0xebc2e740f7895e 0x3e6181856b0a46 0x43e091810b0a45) (w 0x28ec34681cf1649 0x17ec0e581d31402 0x83c4f2413781ee 0xa3c14586fc827b))))))) (q (q (q (q (q (q (w 0x4fe0fb814b03c6 0x43419a82b50129 0x68204ac0f30296 0x43b08149826e) (w 0x12ec134414d8102 0x44c009821d0306 0xb4453c84550c06 0x992022c34f008a)) (q (w 0x2b7c022415b83ea 0x26743b08821025e 0x1dcc1a7814d0002 0x4be4ce8772808b) (w 0x12140f781f10411 0x9ec0c6801302cb 0x42409787610232 0x1160a68001008a))) (q (q (w 0x44c24284bb0461 0x6e41098a7908aa 0x3d418280d90406 0x684065834f008a) (w 0x2d5c16a40458212 0x29a06cc1e10616 0x552053c14b01b6 0x2d5c2be40db933a)) (q (w 0x1461a780508233 0x21600081370109 0x3a4097c0370359 0x146084808500a2) (w 0x142074c99d0001 0x14616b800101b6 0x4c0c684bb02c9 0xc2c53c84550226)))) (q (q (q (w 0x21419b4013869e 0xcdc516801300a2 0x4e000801300a2 0x1c6a028c1490001) (w 0x14600980510102 0x1c8c2b281471141 0x55c12f40858b36 0x111c14680f90312)) (q (w 0x424086808501b7 0x5d40b4870e810b 0x49408384a90c4e 0x166c32080f70c76) (w 0x1440748155010a 0x4c000804505ae 0xb3409b809480a3 0x14438e8a2d010b))) (q (q (w 0x26204ac0010026 0x1c6c0d6803702a6 0x4c028871d012a 0x264286841681d3) (w 0xc0c07981530c0e 0x25438d82ad01d2 0x1c7407a80850b36 0x4e000801300a2)) (q (w 0x146016810d013d 0x3c4042c1090195 0x24c204cc051012b 0x18a44328a1103f2) (w 0x49204fc59b0c76 0x4c04c81a102e2 0x1440094099808a 0x543bb4051808a))))) (q (q (q (q (w 0x27c2b0856500ee 0x43406d40158212 0x402880150212 0x26400980f1008a) (w 0x5404a8012802b 0x5607981208027 0x8c2022c18b0025 0x3cc017405181f6)) (q (w 0x4e022801303e6 0x25d2017c191014d 0x83c2974045823e 0x190431d84a50be6) (w 0x26608f8320812b 0x262001c02f0005 0x122417f402f82a6 0xc005828e8133))) (q (q (w 0x1814053409f8296 0x32e127859100ba 0x25bc24b832302ae 0x52c04f825503be) (w 0x4dc38f882501e6 0xb4a06dc0810ec2 0x92a074c3d914a2 0x77c4b784970646)) (q (w 0x18fc09e81c504aa 0x2b404340f78296 0xcfc0ee81ef05c6 0x10dc27284c1004e) (w 0x49c0d580770bca 0x3b421740ad81e6 0x944125805d00c6 0x29c0d1832081f3)))) (q (q (q (w 0x78c37e82bd0236 0xa8c0af80ad01f2 0x70c23b8773061e 0x10407980f10ec2) (w 0x1e41f941078296 0xc84053896f0236 0x54c01f82b5005e 0x3cc07b8593020e)) (q (w 0x1d84517814b0082 0x29407240f78786 0xe7c043896f00ba 0x9c297819b035e) (w 0x20e44eb833f0a22 0x88410c81f5040a 0x1dc0d581270386 0x128a013c0f30782))) (q (q (w 0xb9c08f80a5835e 0x9c07c82d90646 0x52c0798939038a 0xa8c0af83c3145e) (w 0x174a013c0f10ee6 0xc3c01340e58c6e 0x39425384ab094a 0x9e3b080f101ee)) (q (w 0x25bc16c844500c1 0xfc15a802f014e 0x3dc25280e5004e 0x1d84517814b01e6) (w 0x12457f80a6804f 0xb9a024c041009e 0x1014175803f005e 0x20fc35c821b061e)))))) (q (q (q (q (q (w 0x279431f8023038a 0x52c07988250c72 0x25b43c380490af2 0xaf406340238ec2) (w 0x2b40f180c90dfa 0xc3c1518221043e 0x13e3b081c30ee6 0xebc02e82551391)) (q (w 0xad401780a712de 0x8c2c9804f007e 0x52c02080f3104a 0x8e3c380490af2) (w 0xebc02e82d91391 0xad401780a712de 0x13e0a580f3007e 0xc3c151883f0585))) (q (q (w 0x8c252804f0ee6 0x9c3c385790092 0x28bc078882508ee 0xfec09f40238ec2) (w 0x1dcc1878221043e 0x1240798761009e 0x9540ef82e6804f 0x15941e08787004e)) (q (w 0x28bc011855f0ac2 0x209406d80f10ec2 0x8e00980010102 0x9e06c80990ec9) (w 0x7ea024c37702d9 0xe0a580030016 0x2e38d81e111e1 0x280c4e6870f05ed)))) (q (q (q (w 0x29c15a86fe809f 0x52c128805d00c6 0x34405780618082 0x13c2da827f0d26) (w 0x17cc161823f038a 0x164c472863d10fe 0x11cc54585990b2a 0x2b602e80a68133)) (q (w 0x25d40ab822b0195 0x3cc0a5825503be 0x262065c27f0006 0x2542c980cb01ca) (w 0x2a2c50180928133 0x11cc25688b70fc2 0x24c06c80988127 0x26604a85950b32))) (q (q (w 0x714057804f00c1 0x16d40958a8b1442 0x24c2c9847301ca 0x26400585950b32) (w 0x2542ca85990126 0x189c0a1404f84fe 0x74c25584a70be6 0x24e46c86410c76)) (q (w 0x9e049831b004d 0x1c6c0f0831b11e1 0x13b2013c093004e 0x1240fe8097001a) (w 0x1aac13283410bb6 0x1064347805f0bba 0x74c4728a030b6a 0x70c43f82c30396))))) (q (q (q (q (w 0x32c2cc8595001b 0x126013859301b2 0x18412882bd0159 0xb0c0e280490296) (w 0x364065827f10fe 0x16d2024c0270b26 0x32c02486370416 0x126013859301b2)) (q (w 0x2cc08a86e70991 0x22c27481330262 0x27345018689012e 0xdfc3f08257095a) (w 0xfe43bb405f82ee 0x24e19b81e10a7e 0x1654024813700be 0x12602780270b32))) (q (q (w 0x2bc31b800d00c1 0x280c2da868d0df6 0x15c0e281d30396 0x2c2cc85950b26) (w 0x4dc166871c8017 0x1664024800b00be 0x9fc02780270b2a 0x3624484548017)) (q (w 0x9e32084a5013d 0x282006c00d0eed 0x21fc252800d060a 0x14ac46182c30542) (w 0x25d2006c565004e 0xc12a81df0782 0xe2b080d9001a 0xc6c43f852b0585)))) (q (q (q (w 0x2cc08a400d895a 0x176c04581330262 0x12b43f089cd06fe 0xfac3508a0302ee) (w 0xc6c2ca85991406 0x1594001800d0126 0x28840ad82188007 0x70c3ed88c3038a)) (q (w 0x9fc16b830f0b6a 0x1bc2f2400d857e 0x81c15980830b26 0x157c13f800d0e3a) (w 0xc391856100ee 0xc040871b0aca 0x8c00980010016 0x9540ef85228007))) (q (q (w 0x13f4005c007001e 0x1740a581ab0782 0x98c115800a801b 0x143c2b080c90a26) (w 0x29c063805d001a 0xb5c18780410296 0xb4078811904fe 0x119427a400b802e)) (q (w 0xb407a815304fa 0x6ac03b8207011a 0x1c1d98030801b 0xbc01f832112ea) (w 0x3cc0a580a702a6 0x2c3af802d002e 0x5c00082430232 0x8c0018013005a))))))))) (q (q (q (q (q (q (q (q (w 0x7bc2c682328007 0x46c3038321064a 0x1cfc0aa400781e6 0x222409380068017) (w 0xf6416981c515be 0x1d842cd823b055e 0x1e0018001145a 0xc06f8a2d0015)) (q (w 0x2674008400f8002 0x9e516871a8047 0x5543b2816f0019 0x9a017c027002e) (w 0x5c3af400d801a 0x12ac0a140278e3a 0x19040e886290c4e 0x143c2b082450c76))) (q (q (w 0xbc1e18027001a 0x115a006c59b0046 0x19ca011c47d034e 0xbe5018aab1476) (w 0x1594432823d1261 0x149407581628063 0x185c0e281d9048a 0xc439187770a66)) (q (w 0x12ac35c89308063 0x19040e886290c4e 0x15842cd82450c76 0xbc01883c30046) (w 0x4003800f001a 0x6da003c0030026 0x166c18d400d90f2 0x1c0018013001f)))) (q (q (q (w 0xac41cc40038002 0x8c40ac80e0800f 0x62c12c80910726 0xf6a011c12d01e6) (w 0xc7c0f38111045a 0x8c1c985ff032e 0x4b40c580f304b2 0x4007802f8536)) (q (w 0xb0a007c0030026 0x3cc0f640318b72 0x1060c380e0807f 0x49c0968077007d) (w 0x17fc0cb80a6807f 0x1340968023000a 0xc007825d0316 0x8e09b871a800b))) (q (q (w 0x140018001061a 0xc00780548093 0x400280490046 0x12609a831c8047) (w 0x8c0028a2f0025 0x3cc0c58050809f 0x3c421e89e70982 0x4c002804f0046)) (q (w 0xe3a002c003025a 0x834096825d0316 0xc0078005060e 0x1607d86068007) (w 0x3e0ef849f0275 0xe4c1908117053d 0x8dc00785188027 0x8e4428002801f))))) (q (q (q (q (w 0x102027c0010b36 0x15a446d4051836a 0x9d423340558c26 0x23a4001405791fa) (w 0xc038800080bf 0x1be1d2800280c3 0x73a038c0610ee5 0x18cc05d4083854a)) (q (w 0x9540ef82ee8117 0x24608f82ee811b 0x77c02b83c105c1 0x11fc0de800f04e2) (w 0x134032806f0006 0x4ea007c04f0326 0x15e04680650122 0x65c043855702b9))) (q (q (w 0x1341e08057030e 0x3e007804f04ba 0xc3423f8a790225 0xaf439640918326) (w 0x93c0f1805d0e0e 0x18cc115808b0496 0x97402684010646 0xc7409a85128117)) (q (w 0x65c04385570056 0x9740458057030e 0x13c02680910ac2 0x3e00780010a1e) (w 0x21c0158049049d 0x61c0cb84310aae 0x18417a402b809a 0x126027804d06ea)))) (q (q (q (w 0x15200fc01f0205 0x1bc001817b09c6 0x2e405b80fc80ab 0x4ec176804480af) (w 0x1341e0802b00ca 0x17c25280230b26 0x402015c049009e 0x74066881d0036)) (q (w 0x158403784770776 0x7c40e401b8002 0x19c400d83a3007a 0x15c2fc82a90556) (w 0x106436086c500aa 0x11dc3058427078e 0x428780030c4a 0x6e03784ab094e))) (q (q (w 0x17a00eca3b0001 0x3c015801d0036 0xa1a007c04900b2 0xc04026835300a2) (w 0xf1a007c00f009e 0x42ca80e50416 0x12ac25380030c4a 0x14643b2401d80de)) (q (w 0x16c454184c10102 0xc305804f096a 0x1c2015c593003f 0x1a0c3b9403d802e) (w 0x1b141de83cb037e 0x29cc06e81bb078e 0x182c02784b50b62 0x1594001862500de)))))) (q (q (q (q (q (w 0x166401e802b0002 0x164c00780010b2a 0x1d8442b875e8057 0x13c25a80d90b62) (w 0xc03782470c16 0x30c3bb4045801e 0x42b2852b1186 0x14600e88e88093)) (q (w 0xac1e480450092 0xc03782470b26 0x942015c023001e 0x2d5c0f080e900c6) (w 0x164c0278761104a 0xdf433a4045801e 0xd1400d802106f2 0x29ac01681190ebe))) (q (q (w 0x13c23b803d008a 0xac001862500de 0x6e000800f0b2a 0x29ac20c81a906f5) (w 0x3643af834507a6 0x1bc305804f008a 0x16642ca802b0c4a 0x3c00d83c90002)) (q (w 0x26fc541401b8006 0x1e1c01985b106ce 0xc305806f009e 0x42cc85950b26) (w 0xc028801a8043 0x8c000802b0ac2 0x2d406a84748037 0x16c453981bb0d06)))) (q (q (q (w 0x91c02784b5003e 0x3c2cc85950b26 0xc05480010c16 0x13c2d2806f008a) (w 0x54419b401f8036 0xb5c027801f0057 0x23c556401f8036 0x262c4e586610d32)) (q (w 0x16642ca84a7078e 0x1bc001847702fa 0x2a453588e90002 0xc312801b05ae) (w 0x13c015801f008a 0x1bf200fc01b05ae 0x13d452580eb00f2 0xad41368a73067e))) (q (q (w 0xc305804f0296 0x12d42d882db001e 0x3c0378003048e 0x18c139402b809e) (w 0xb1c0e282510496 0x1f405782a7018a 0x164c03780030002 0xce027814b001e)) (q (w 0x8fc01984610791 0x91c16b8021003a 0x16642ca80030c4a 0x143c027806f04fe) (w 0x7c007802b0ac2 0x76000801b0b26 0xb0c04482a10acd 0xc2f7833f00d2))))) (q (q (q (q (w 0x3fc00085990b2a 0xa010c0010a56 0x1584010402b80a2 0x7400b83c90056) (w 0x6c0018001003e 0x17a000c023001e 0x6000806f095a 0x11bc00040038a4e)) (q (w 0x181c31a8974801f 0x226410a81fb129e 0x6c40de801b8002 0x760008043006a) (w 0x10c23d8b3306b9 0x3cc1ae401f8002 0x402182af0043 0x1d842e8875e8047))) (q (q (w 0x10c3b0802d0042 0x175c00040218002 0x582015c01d0042 0xd40d8807709ee) (w 0xce00081270086 0x74010802b0045 0x6c415c835c8043 0x4021803500ee)) (q (w 0xf615b803e8057 0x1c6c01e8155001d 0x29d4383403d8042 0x7a418380a30402) (w 0x402180351132 0x1b413085a6807f 0x10c01a889903d2 0xc9c01f40458002)))) (q (q (q (w 0x84022800103d2 0xf24011403f807a 0x1e00382d08047 0xc2c0f4806d0a7a) (w 0x402180351132 0xf4010803f0046 0x414482801e8043 0x3c3b0871b005a)) (q (w 0x403b8216803f 0x7439f801f0047 0x1f7c000401d8042 0xd62bb8000803f) (w 0x201ec3ad0001 0x15d4000403f83d2 0x1261d08000808b 0x2027c51b0001))) (q (q (w 0x150400040518a3a 0x15e29d800080ab 0x202cc5390001 0xec4000405f876a) (w 0x18e29b800080c3 0x2032c1db0001 0x168400040698a7a 0x1c6001881480df)) (q (w 0x203cc8990001 0x17f4000407d877e 0x2265308000810f 0x2045caaf0001) (w 0x154c000408f90ea 0x24e27c80008123 0x204ac5590001 0x16c00040998756))))))) (q (q (q (q (q (q (w 0x27e586800080b7 0x2050c3870001 0x10c00040a7864e 0x2a64a780008087) (w 0x2056c88d0001 0xc35f40b3939e 0x1b60368000816b 0x2058c0b10001)) (q (w 0x85c00040b78dbe 0x2600480008173 0x205dc0bf0001 0x9400040bf8a3e) (w 0x30e0f28000804b 0x2062c55b0001 0x5cc00040c78886 0x32e12680008193))) (q (q (w 0x2001c00300d5 0x35c000406b8582 0x65028000819b 0xac0358905013d) (w 0x76010801d055a 0x861648a010105 0xae44285930141 0xc446189f50e39)) (q (w 0xc600e802b038a 0xaa035c25904dd 0x1fc40504083920e 0x22d444285b90b26) (w 0x165c01082c28143 0x71414a88850b3a 0x7400780a10056 0x46c42340218062)))) (q (q (q (w 0x5c04187728063 0x8600e80210792 0x189401081ff0c79 0x1c1c03b818e8043) (w 0x39c0d58079015e 0x230c04e81cd1406 0x7401080430192 0xff408e80a48107)) (q (w 0x20a04ec12303be 0x1d2041c01d120e 0x1c7400780759406 0x19a007c01d0106) (w 0x181a041c00f0042 0xc4c07782b9017a 0x80403083990066 0x6ac03c80a300d2))) (q (q (w 0xc3c05381270086 0x8400e82bf0106 0x19c3b94033801e 0x3c0198907004e) (w 0x3e00e82bf0042 0x116200ec0730111 0x7402c402780be 0x162456680ff0086)) (q (w 0x6ac01580c700fa 0x3c07f82070172 0x74011800e803b 0xd72007c0210e7e) (w 0x1fc03c84f116aa 0x49c03b81ab0086 0x8ba007c00f01e6 0x96418081b50082))))) (q (q (q (q (w 0x14c10d401d86a6 0x17c125805d01da 0x12404980c304a2 0x3c14d80c5009a) (w 0x46c01483fe8043 0x1ac09d806112ea 0x8e12c8459004e 0xa400d80310c99)) (q (w 0x25d4056804f0196 0xe24011825503be 0x6e12c80b50706 0x304006809b0aad) (w 0x3c12c829b045e 0x1cb4076821e801b 0x27c006819700a6 0xa6c0628027051e))) (q (q (w 0xc92006c00f04b2 0x19341ed81fb0236 0x1794011c07900ca 0x13c06580ad0c66) (w 0x24dc14489750b26 0x34252825503be 0x8412c829b0036 0x3600780c5016a)) (q (w 0x29cc027806f1319 0x4ec19f8975062a 0x964308801300d6 0x17a2009c00f013e) (w 0x104133872d04d6 0x27c0308013032e 0x31422c8027051e 0x8c055401384b2)))) (q (q (q (w 0x13c06580ad0c66 0x77c49b89750b26 0x4c05a84a504aa 0x3140108259001a) (w 0x1894469829b016a 0xf344bc8180801b 0xec129854d0af6 0x129412a8975073e)) (q (w 0xa4c22b81130bb2 0x18441ba819304f6 0x3c406287650ac6 0x22d4007847f061a) (w 0x3614b8625001a 0x15c05780270199 0xb142c9868f094a 0x7140e681c711d2))) (q (q (w 0x16e403a82c3110a 0x22d400680450042 0x7d448382188027 0xbd4120833f1072) (w 0x1140c9830d06ea 0x4c00682590536 0x3645a801d116a 0x4e02881d700ad)) (q (w 0x99c0b580010fed 0x16c05f85e300ae 0x97402480450186 0x6062800d025a) (w 0x4b44f384c10029 0x2fc13340158e36 0x114061805b003e 0x4b402480c50602)))))) (q (q (q (q (q (w 0xba000c00d0002 0x5200dc001001a 0x33c073401581f6 0x12b45018a2511ca) (w 0x3400d8015003b 0x600080c512a6 0xe5416f81570095 0x31418680450536)) (q (w 0x182200ac00f025a 0xa6c00a82df02d6 0x4b4062830d008a 0x26ac0068001001e) (w 0x19405b40018002 0x5600083a4801b 0x3c00dc0c5025d 0x1a2000c001002a))) (q (q (w 0x2003c0cd000e 0x1ec01c4001959e 0x18406585e304ce 0x24c061827f0122) (w 0x3c022804900b6 0x403a8760802b 0x91c00a8105003f 0x561d280010792)) (q (w 0x22d401f823b15b1 0xfc0cf4021802a 0x540108243005a 0x561d280010792) (w 0x8602f809d0111 0x30c04980950026 0x8e0248015008a 0x451783390ec1)))) (q (q (q (w 0x540488037035a 0x3c06180230e3e 0x8402a40298002 0x842010c015011e) (w 0x438f801f007e 0x1144233402b8052 0x22401b85c30946 0x154043803d00be)) (q (w 0x279c2c984c1011e 0x2c401f86230c82 0x11dc00f84ad11a6 0x1c7c015800f008a) (w 0x5400d80010052 0x244391401f801e 0x7c121871b0006 0xd402a40298046))) (q (q (w 0x54042402b807a 0xa600080230052 0x2bc04480cd03d5 0x1a4c0698459004e) (w 0x261c252819d0032 0xb744148a11028a 0x3d413b82790152 0x5540088a0306fe)) (q (w 0xb423b817d0fca 0xa400f8015002e 0x27404c40118002 0x2ec22c8027051e) (w 0x5e00a80fb01e6 0x23443f87f10195 0x4438d8017094a 0xc06287228023))))) (q (q (q (q (w 0x7c00882430e36 0x4600a801a8007 0x12001c00f0006 0x114058802100c6) (w 0x1840878003007e 0x129422c8015003e 0xdfc13b82791052 0x5f401187e51406)) (q (w 0x23c2002c01f005a 0x160028003007e 0x560028243003d 0xaa00bc0810005) (w 0xc002803f0826 0x10e40a784ce8007 0x1f84313827704f2 0x234c501837f09da))) (q (q (w 0x12b400189530e46 0x1400b801502ee 0xe0078011003e 0x170c45d4005856e) (w 0x15c4b786fd0c0a 0x2fc04a801300be 0x11402480930186 0x2da008c0030002)) (q (w 0xa4c46180cd038a 0x11fc230808b01c6 0xc059803701f6 0x4400e800f0002) (w 0x40028761008a 0x55c08582288023 0xa4c22b83990112 0x3ec23f808b01c6)))) (q (q (q (w 0xc05980370092 0x1a2200ac005001e 0x25c12b831b0812 0x1f841bf84ed0c4e) (w 0x12b40bb8a0311a6 0xe6200ac011002a 0xa4c22b80cd001a 0x3ec23f808b01c6)) (q (w 0x3c00180b3006e 0x160028045001b 0x2e000800b0005 0x17d416182390635) (w 0x1400588d3116e 0xe62002c011002a 0x115c009802501c6 0x124238847300e2))) (q (q (w 0x3c00180b3006e 0x1e1a008c4710116 0x4e00080030166 0x3403088950251) (w 0x9ec09c845701f6 0x2cc39f8037008e 0xc0008471008a 0x11cc009800b001e)) (q (w 0x1a000c0050022 0x2401f80450616 0x16007800300da 0x32c04440018002) (w 0x41a784570186 0x22422b40078006 0x40a0834f0196 0x23bc22a40098006)))))))) (w 0x2400381c50016 0xc0008141069e 0xa 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h106 h107 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470949 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z947 84),(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨(R u71 Z328 71),(R u84 Z1209 84),(R u107 Z2254 107),Z3375⟩,⟨(R (R Z571 u28 28) u140 140),(R u84 Z1425 84),Z2482,Z3904⟩,⟨Z779,Z1637,(R u37 Z2708 37),Z4045⟩⟩,⟨⟨(R u1 Z44 1),(R u84 Z1022 84),(R u101 Z1941 101),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u71 Z365 71),Z1235,(R u101 Z2322 101),Z3449⟩,⟨(R u93 Z637 93),(R u93 Z1496 93),(R u121 Z2529 121),Z3947⟩,⟨Z803,Z1724,(R u120 Z2780 120),Z4102⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1108,(R u120 Z2051 120),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z436 u74 74) u105 105),Z1296,Z2382,Z3635⟩,⟨(R Z704 u74 74),Z1558,(R Z2593 u122 122),Z3973⟩,⟨(R u65 Z856 65),Z1814,(R u120 Z2837 120),Z4148⟩⟩,⟨⟨Z289,(R u71 Z1161 71),(R u107 Z2205 107),(R u120 Z3298 120)⟩,⟨Z522,(R (R Z1362 u28 28) u155 155),Z2437,Z3752⟩,⟨(R u71 Z749 71),Z1588,(R u60 Z2649 60),Z4019⟩,⟨(R u84 Z901 84),Z1869,(R u120 Z2906 120),(R u84 Z901 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z956,(R u37 Z1908 37),Z2999⟩,⟨Z334,(R u120 (R u84 Z1215 84) 120),(R u106 Z2264 106),Z3386⟩,⟨(R Z593 u74 74),Z1432,Z2486,Z3916⟩,⟨Z788,Z1651,(R u101 Z2740 101),Z4068⟩⟩,⟨⟨(R u65 Z65 65),Z1056,(R u37 (R u7 Z1971 7) 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z369 71),(R u57 Z1250 57),(R u62 Z2339 62),Z3500⟩,⟨Z652,(R u93 Z1527 93),Z2548,Z3953⟩,⟨Z808,Z1750,(R u120 Z2792 120),Z4108⟩⟩,⟨⟨(R u84 Z183 84),Z1123,(R u120 Z2056 120),(R (R Z3233 u64 64) u191 191)⟩,⟨Z451,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2408 u43 43),Z3661⟩,⟨(R u7 Z716 7),Z1563,(R Z2618 u179 179),Z3999⟩,⟨Z871,(R Z1842 u164 164),Z2847,Z4161⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1169 71),(R u107 (R Z2218 u105 105) 107),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u107 Z529 107),(R (R Z1366 u28 28) u155 155),(R (R Z2459 u64 64) u176 176),Z3810⟩,⟨Z761,(R u93 Z1592 93),Z2676,Z4024⟩,⟨(R u84 Z905 84),(R u37 Z1879 37),(R u120 Z2910 120),(R u84 Z905 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1005 84),(R u101 Z1932 101),(R u57 Z3010 57)⟩,⟨(R u7 Z341 7),(R u120 (R u84 Z1221 84) 120),(R u37 Z2281 37),Z3413⟩,⟨Z597,(R u93 Z1477 93),(R u57 Z2493 57),Z3928⟩,⟨Z795,Z1655,Z2748,Z4074⟩⟩,⟨⟨(R Z87 u74 74),(R u93 Z1067 93),(R u101 (R u71 Z1997 71) 101),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u1 Z389 1),(R u121 Z1270 121),(R Z2351 u42 42),Z3545⟩,⟨(R (R Z676 u30 30) u142 142),(R u93 Z1532 93),(R (R Z2563 u58 58) u178 178),Z3961⟩,⟨(R u1 Z821 1),(R u106 Z1755 106),Z2806,Z4119⟩⟩,⟨⟨(R u84 Z187 84),Z1128,(R u106 Z2154 106),Z3247⟩,⟨(R Z462 u42 42),(R (R Z1338 u74 74) u122 122),(R u107 Z2414 107),Z3668⟩,⟨(R Z728 u143 143),(R Z1579 u29 29),Z2639,Z4005⟩,⟨Z883,Z1846,(R u120 Z2888 120),Z883⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1175 71),Z2223,Z3321⟩,⟨Z546,Z1389,Z2464,Z3823⟩,⟨Z770,Z1598,(R u84 Z2683 84),Z4033⟩,⟨Z909,(R u101 Z1889 101),(R u57 Z2922 57),Z909⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z1018 84),(R u101 Z1937 101),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R Z360 u136 136),(R u84 Z1225 84),(R u101 Z2304 101),Z3425⟩,⟨Z629,(R u93 Z1490 93),(R u121 Z2516 121),Z3941⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),(R u62 Z2770 62),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1089,Z2022,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z402 1),(R u121 Z1277 121),(R u106 Z2366 106),Z3609⟩,⟨(R Z699 u74 74),Z1540,(R Z2588 u122 122),Z3967⟩,⟨(R u65 Z843 65),Z1765,(R Z2830 u56 56),Z4123⟩⟩,⟨⟨Z284,(R u7 Z1139 7),(R (R u106 (R (R Z2168 u74 74) u105 105) 106) u122 122),Z3260⟩,⟨Z499,Z1352,Z2424,Z3703⟩,⟨(R u71 Z740 71),(R u93 Z1583 93),Z2644,Z4011⟩,⟨(R u84 Z892 84),Z1858,(R u120 Z2896 120),(R u84 Z892 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1196,(R u60 Z2243 60),Z3327⟩,⟨Z559,Z1393,Z2468,Z3868⟩,⟨Z775,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 (R u84 Z2692 84) 120),Z4039⟩,⟨Z935,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z948 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨(R u71 Z331 71),Z1210,(R u107 Z2258 107),Z3382⟩,⟨(R (R Z572 u28 28) u140 140),Z1426,Z2483,Z3906⟩,⟨Z780,Z1639,(R u101 Z2729 101),Z4049⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1047 u5 5) u29 29),Z1957,Z3105⟩,⟨(R u71 Z366 71),(R u57 Z1239 57),(R Z2325 u105 105),Z3469⟩,⟨(R u93 Z641 93),(R u93 Z1497 93),(R u121 Z2532 121),Z3948⟩,⟨Z804,Z1728,(R u120 Z2783 120),Z4103⟩⟩,⟨⟨(R u84 Z179 84),Z1109,Z2052,Z3211⟩,⟨Z441,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2385,Z3644⟩,⟨(R u7 Z710 7),Z1559,Z2594,Z3974⟩,⟨Z859,Z1818,(R u120 Z2839 120),Z4152⟩⟩,⟨⟨Z290,(R u71 Z1163 71),(R u107 Z2206 107),(R u120 Z3299 120)⟩,⟨(R u107 Z523 107),(R (R Z1363 u28 28) u155 155),Z2439,Z3754⟩,⟨(R u71 Z751 71),Z1589,(R u60 Z2655 60),Z4021⟩,⟨(R u84 Z902 84),Z1870,(R u120 Z2907 120),(R u84 Z902 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z958,(R u37 Z1909 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z337 7),(R u120 Z1217 120),Z2267,Z3388⟩,⟨(R Z594 u74 74),(R u84 Z1434 84),Z2487,Z3919⟩,⟨Z790,Z1652,(R u101 Z2742 101),Z4069⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1058 93),(R u37 (R u7 Z1973 7) 37),(R u57 Z3117 57)⟩,⟨(R u71 Z370 71),(R u57 Z1251 57),(R u62 Z2343 62),Z3501⟩,⟨Z665,(R u93 Z1528 93),Z2554,Z3954⟩,⟨Z809,Z1751,(R u120 Z2795 120),Z4109⟩⟩,⟨⟨(R u84 Z184 84),Z1124,(R u120 Z2057 120),(R (R Z3234 u64 64) u191 191)⟩,⟨Z452,Z1325,(R u107 Z2409 107),Z3663⟩,⟨(R u7 Z720 7),Z1571,(R Z2620 u179 179),Z4000⟩,⟨Z873,(R Z1843 u164 164),Z2850,Z873⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1171 71),(R u107 (R Z2219 u105 105) 107),Z3317⟩,⟨(R u107 Z535 107),Z1369,(R (R Z2460 u64 64) u176 176),Z3813⟩,⟨Z764,(R u93 Z1594 93),(R u84 Z2677 84),Z4027⟩,⟨(R u84 Z906 84),(R u37 Z1880 37),(R u120 Z2911 120),(R u84 Z906 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1011 84),(R u101 Z1933 101),(R u57 Z3012 57)⟩,⟨(R u7 Z342 7),Z1222,(R u37 Z2284 37),Z3415⟩,⟨(R Z598 u74 74),(R u93 Z1482 93),(R u57 Z2497 57),Z3930⟩,⟨Z796,Z1656,Z2753,Z4078⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u1 Z392 1),(R u121 Z1271 121),(R u106 Z2356 106),Z3547⟩,⟨(R (R Z678 u30 30) u142 142),(R u93 Z1534 93),(R (R Z2565 u58 58) u178 178),Z3962⟩,⟨(R u1 Z825 1),(R u106 Z1756 106),Z2817,Z4120⟩⟩,⟨⟨Z189,Z1129,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3251⟩,⟨(R Z465 u42 42),(R (R Z1339 u74 74) u122 122),(R u107 Z2415 107),Z3670⟩,⟨(R u71 Z733 71),(R u93 Z1580 93),Z2641,Z4006⟩,⟨Z884,Z1848,(R u120 Z2890 120),Z884⟩⟩,⟨⟨(R u7 Z316 7),Z1177,(R u60 Z2240 60),Z3322⟩,⟨Z547,Z1390,Z2465,Z3824⟩,⟨Z771,Z1604,(R u120 Z2685 120),Z4035⟩,⟨Z910,(R u101 Z1890 101),(R u57 Z2923 57),Z910⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1019 84),(R u101 Z1938 101),(R u121 Z3038 121)⟩,⟨(R u71 Z361 71),(R u120 (R u84 Z1226 84) 120),(R u101 Z2310 101),Z3430⟩,⟨(R u93 Z631 93),(R u93 Z1493 93),(R u121 Z2519 121),Z3942⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),(R u62 Z2771 62),Z4090⟩⟩,⟨⟨Z141,Z1103,Z2029,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1279 93) 121),(R u106 Z2368 106),Z3610⟩,⟨(R Z701 u74 74),Z1543,(R Z2589 u122 122),Z3968⟩,⟨(R u65 Z847 65),(R (R (R Z1787 u3 3) u33 33) u43 43),(R u120 Z2833 120),Z4130⟩⟩,⟨⟨Z285,(R u7 Z1146 7),(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3261⟩,⟨(R (R Z515 u3 3) u43 43),Z1353,(R u107 Z2427 107),Z3742⟩,⟨(R u71 Z742 71),Z1584,Z2645,Z4012⟩,⟨(R u84 Z894 84),Z1860,(R u120 Z2897 120),(R u84 Z894 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1204 u20 20) u56 56),(R u107 (R u106 Z2250 106) 107),Z3328⟩,⟨(R (R Z567 u28 28) u140 140),Z1421,Z2476,Z3896⟩,⟨Z776,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2700,Z4040⟩,⟨(R (R Z938 u3 3) u20 20),(R u101 Z1896 101),(R u121 Z2935 121),(R (R Z938 u3 3) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z950 84),Z1905,(R u121 Z2943 121)⟩,⟨(R u71 Z332 71),(R u120 Z1212 120),(R u106 Z2260 106),Z3384⟩,⟨Z580,(R u84 Z1428 84),Z2484,Z3910⟩,⟨Z785,Z1642,(R u101 Z2736 101),Z4066⟩⟩,⟨⟨(R u65 Z62 65),(R u93 Z1051 93),Z1958,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z367 71),(R u57 Z1244 57),Z2329,Z3488⟩,⟨(R u93 Z644 93),(R u93 Z1498 93),Z2537,Z3949⟩,⟨Z805,(R (R Z1734 u33 33) u42 42),Z2786,Z4104⟩⟩,⟨⟨(R u84 Z181 84),Z1111,(R u120 Z2053 120),Z3231⟩,⟨Z443,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2392,Z3645⟩,⟨(R u7 Z713 7),Z1560,(R Z2615 u179 179),Z3975⟩,⟨Z864,Z1819,(R u120 Z2841 120),Z4153⟩⟩,⟨⟨Z293,(R u71 Z1165 71),(R u107 Z2214 107),Z3300⟩,⟨Z525,(R (R Z1364 u28 28) u155 155),(R (R Z2456 u64 64) u176 176),Z3756⟩,⟨Z754,(R u93 Z1590 93),(R u60 Z2661 60),Z4022⟩,⟨(R u84 Z903 84),(R u37 Z1873 37),(R u120 Z2908 120),(R u84 Z903 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z969,(R u37 Z1910 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z339 7),(R u84 Z1219 84),Z2276,Z3390⟩,⟨(R Z595 u74 74),(R u84 Z1437 84),Z2488,Z3920⟩,⟨Z791,Z1653,(R u101 Z2745 101),Z4072⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1060 93),(R u37 (R u7 Z1974 7) 37),(R u121 Z3142 121)⟩,⟨Z386,(R u121 Z1265 121),(R u62 Z2345 62),Z3506⟩,⟨(R (R Z673 u30 30) u142 142),(R u93 Z1529 93),Z2560,Z3955⟩,⟨Z811,(R u106 Z1752 106),Z2798,Z4113⟩⟩,⟨⟨Z185,Z1125,Z2059,Z3239⟩,⟨Z454,(R Z1336 u122 122),Z2411,Z3665⟩,⟨(R u7 Z722 7),Z1572,Z2632,Z4002⟩,⟨Z881,(R Z1844 u164 164),Z2858,Z881⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1172 71),(R u107 (R Z2220 u105 105) 107),Z3318⟩,⟨(R u107 Z538 107),Z1384,(R (R Z2461 u64 64) u176 176),Z3820⟩,⟨Z765,(R u93 Z1595 93),(R u120 Z2679 120),Z4028⟩,⟨Z907,(R u37 Z1885 37),(R u57 Z2919 57),Z907⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1016 84),(R u101 Z1934 101),(R u57 Z3014 57)⟩,⟨(R u7 Z343 7),(R u120 Z1223 120),(R u37 Z2287 37),Z3417⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1487 93),(R u57 Z2499 57),Z3938⟩,⟨Z797,Z1657,(R u62 Z2758 62),Z4080⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1076,(R u101 (R u71 Z2000 71) 101),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u1 Z395 1),(R u121 (R u93 Z1274 93) 121),Z2359,Z3550⟩,⟨Z680,Z1537,(R (R Z2567 u58 58) u178 178),Z3963⟩,⟨(R Z833 u145 145),(R u106 Z1758 106),Z2824,Z4121⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1135 7),(R (R u106 (R (R Z2166 u74 74) u105 105) 106) u122 122),Z3258⟩,⟨Z493,(R (R Z1340 u74 74) u122 122),Z2418,Z3689⟩,⟨(R u71 Z736 71),(R u93 Z1581 93),Z2642,Z4007⟩,⟨(R Z887 u20 20),Z1849,(R u120 Z2893 120),(R Z887 u20 20)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1182,Z2241,Z3323⟩,⟨Z553,Z1391,Z2466,Z3854⟩,⟨Z772,Z1606,(R u120 (R u84 Z2686 84) 120),Z4037⟩,⟨Z917,(R u101 Z1891 101),(R u57 Z2925 57),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1020 84),(R u101 Z1939 101),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u71 Z362 71),(R u120 (R u84 Z1227 84) 120),(R u101 Z2311 101),Z3443⟩,⟨Z632,(R u93 Z1494 93),(R u121 Z2523 121),Z3943⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),(R u62 Z2773 62),Z4092⟩⟩,⟨⟨Z156,Z1106,(R Z2034 u56 56),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z427 65),(R u121 (R u93 Z1280 93) 121),(R u106 Z2373 106),Z3613⟩,⟨Z702,(R Z1552 u126 126),(R Z2591 u122 122),Z3969⟩,⟨(R u65 Z849 65),(R (R (R Z1791 u3 3) u33 33) u43 43),(R u120 Z2834 120),Z4131⟩⟩,⟨⟨Z287,(R u7 Z1148 7),(R u107 Z2201 107),Z3262⟩,⟨(R (R Z519 u3 3) u43 43),Z1355,Z2432,Z3745⟩,⟨(R u71 Z745 71),Z1585,Z2646,Z4016⟩,⟨Z895,Z1865,(R u120 Z2900 120),Z895⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1205 u20 20) u56 56),(R u107 (R u106 Z2251 106) 107),Z3351⟩,⟨(R (R Z569 u28 28) u140 140),(R u84 Z1422 84),Z2477,Z3898⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2703 37),Z4043⟩,⟨(R (R Z940 u3 3) u20 20),(R u101 Z1898 101),(R u121 Z2936 121),(R (R Z940 u3 3) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z952 84),(R u37 Z1907 37),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u84 Z1213 84),(R u106 Z2262 106),Z3385⟩,⟨Z592,(R u84 Z1431 84),Z2485,Z3914⟩,⟨Z787,Z1643,(R u101 Z2738 101),Z4067⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1054 93),(R u37 (R u7 Z1962 7) 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z368 71),(R u57 Z1245 57),(R u62 Z2332 62),Z3489⟩,⟨(R Z647 u69 69),(R u93 Z1499 93),Z2541,Z3950⟩,⟨Z806,(R u106 Z1749 106),(R u120 Z2791 120),Z4107⟩⟩,⟨⟨Z182,Z1121,(R u120 Z2054 120),(R (R Z3232 u64 64) u191 191)⟩,⟨Z446,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2404 u43 43),Z3651⟩,⟨(R u7 Z714 7),Z1562,(R Z2616 u179 179),Z3979⟩,⟨Z869,(R Z1839 u164 164),Z2843,Z4157⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1167 71),(R u107 (R Z2217 u105 105) 107),(R u120 Z3310 120)⟩,⟨(R u107 Z526 107),(R (R Z1365 u28 28) u155 155),(R (R Z2458 u64 64) u176 176),Z3757⟩,⟨Z758,(R u93 Z1591 93),(R u120 Z2674 120),Z4023⟩,⟨(R u84 Z904 84),(R u37 Z1875 37),(R u120 Z2909 120),(R u84 Z904 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1001 84),(R u37 Z1913 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z340 7),(R u84 Z1220 84),(R u37 Z2278 37),Z3412⟩,⟨(R Z596 u74 74),(R Z1443 u124 124),(R u57 Z2490 57),Z3926⟩,⟨Z794,Z1654,(R u101 Z2746 101),Z4073⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1064 93),(R u101 (R u71 Z1988 71) 101),(R u121 Z3143 121)⟩,⟨Z387,(R u121 (R u93 Z1268 93) 121),(R u62 Z2349 62),Z3519⟩,⟨(R (R Z675 u30 30) u142 142),(R u93 Z1531 93),(R (R Z2562 u58 58) u178 178),Z3959⟩,⟨(R u1 Z814 1),(R u106 Z1753 106),(R Z2804 u126 126),Z4118⟩⟩,⟨⟨(R u84 Z186 84),Z1126,(R (R (R Z2086 u33 33) u42 42) u43 43),Z3245⟩,⟨Z457,(R (R Z1337 u74 74) u122 122),Z2412,Z3666⟩,⟨(R u7 Z725 7),(R Z1574 u29 29),Z2636,Z4004⟩,⟨Z882,Z1845,(R u120 Z2887 120),Z882⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1174 71),(R u107 (R Z2222 u105 105) 107),Z3319⟩,⟨Z540,Z1388,Z2463,Z3821⟩,⟨Z768,Z1597,(R u120 (R u84 Z2680 84) 120),Z4029⟩,⟨Z908,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2920 57),Z908⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1017 84),(R u101 Z1936 101),(R u121 Z3036 121)⟩,⟨(R u7 Z344 7),(R u120 Z1224 120),(R u37 Z2290 37),Z3424⟩,⟨(R u93 Z628 93),(R u93 Z1489 93),(R u57 Z2503 57),Z3939⟩,⟨Z798,Z1658,(R u62 Z2762 62),Z4083⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1088,Z2011,(R u62 Z3166 62)⟩,⟨(R u1 Z396 1),(R u121 Z1276 121),(R u106 Z2362 106),Z3551⟩,⟨Z682,Z1538,Z2573,Z3965⟩,⟨(R u65 Z840 65),Z1761,(R Z2829 u56 56),Z4122⟩⟩,⟨⟨(R Z272 u5 5),(R u7 Z1137 7),(R (R u106 (R (R Z2167 u74 74) u105 105) 106) u122 122),Z3259⟩,⟨Z496,Z1341,(R u107 Z2420 107),Z3701⟩,⟨(R u71 Z739 71),(R u93 Z1582 93),Z2643,Z4010⟩,⟨(R u84 Z891 84),Z1855,(R u120 Z2895 120),(R u84 Z891 84)⟩⟩,⟨⟨(R u71 Z319 71),Z1184,(R u60 Z2242 60),Z3324⟩,⟨Z557,Z1392,Z2467,Z3866⟩,⟨Z774,Z1614,(R u84 Z2689 84),Z4038⟩,⟨Z932,(R u101 Z1892 101),(R u57 Z2927 57),Z932⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z1021 84),(R u101 Z1940 101),(R u121 Z3040 121)⟩,⟨(R u71 Z364 71),(R u120 Z1228 120),(R u101 Z2317 101),Z3446⟩,⟨(R u93 Z635 93),(R u93 Z1495 93),(R u121 Z2525 121),Z3945⟩,⟨Z802,Z1712,(R Z2776 u56 56),Z4094⟩⟩,⟨⟨Z159,Z1107,(R u120 Z2049 120),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u65 Z430 65),Z1288,(R Z2379 u126 126),Z3632⟩,⟨(R Z703 u74 74),Z1553,(R Z2592 u122 122),Z3970⟩,⟨(R u65 Z851 65),(R u107 Z1799 107),(R u120 Z2836 120),Z4147⟩⟩,⟨⟨Z288,(R u7 Z1149 7),(R u107 Z2203 107),Z3263⟩,⟨Z520,Z1358,Z2435,Z3746⟩,⟨(R u71 Z746 71),Z1586,Z2647,Z4017⟩,⟨Z899,Z1868,(R u120 Z2904 120),Z899⟩⟩,⟨⟨(R u71 Z327 71),(R Z1206 u56 56),(R u107 (R u106 Z2253 106) 107),Z3372⟩,⟨(R (R Z570 u28 28) u140 140),Z1423,Z2480,Z3902⟩,⟨Z778,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2706 37),Z4044⟩,⟨(R u84 Z945 84),(R u101 Z1899 101),(R u121 Z2938 121),(R u84 Z945 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
